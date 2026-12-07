import subprocess, time
from collections import Counter

import os
import shutil
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")

def fmt_mon(tup):
    if not tup: return "1"
    cnt = Counter(tup)
    parts = []
    for v in sorted(cnt.keys()):
        e = cnt[v]
        parts.append(f"{v}^{e}" if e > 1 else v)
    return "*".join(parts)

def run_msolve(vars_list, eqs, fname, timeout_s=30):
    t0 = time.time()
    with open(fname + ".ms", "w") as f:
        f.write(", ".join(vars_list) + "\n2\n" + ",\n".join(eqs) + "\n")
    res = subprocess.run(["timeout", str(timeout_s), MSOLVE, "-t", "2", "-g", "2", "-f", fname + ".ms", "-o", fname + ".out"], capture_output=True, text=True)
    if res.returncode == 124:
        return "TIMEOUT", time.time() - t0, []
    with open(fname + ".out") as f:
        out_lines = [ln.strip() for ln in f if not ln.startswith("#") and ln.strip()]
    killed = bool(out_lines and out_lines[0].startswith("[1]"))
    return ("KILLED [1]!" if killed else f"SURVIVED ({len(out_lines)} gens)"), time.time() - t0, out_lines[:4]

with open("_pi3_C3_1.ms") as f:
    lines = [ln.strip().rstrip(",") for ln in f if ln.strip()]
cub_eqs = lines[2 + 21:]

def parse_eq(eq_str):
    terms = []
    for t in eq_str.split("+"):
        t = t.strip()
        if t == "1": terms.append(())
        else: terms.append(tuple(sorted(int(x.strip()[1:]) for x in t.split("*"))))
    return terms

parsed_cub = [parse_eq(e) for e in cub_eqs]
other12 = [0,1,2, 15,16,17, 26,27,28, 33,34,35]

# Helper: multiply polynomials represented as frozenset of sorted var-name tuples
def p_add(a, b): return a ^ b
def p_mul(a, b):
    res = set()
    for t1 in a:
        for t2 in b:
            nt = tuple(sorted(t1 + t2))
            if nt in res: res.remove(nt)
            else: res.add(nt)
    return frozenset(res)

def eval_cub_with_map(vmap):
    eqs = []
    for terms in parsed_cub:
        acc = frozenset()
        for tup in terms:
            p = frozenset({()})
            for idx in tup:
                p = p_mul(p, vmap[idx])
                if not p: break
            if p:
                acc = p_add(acc, p)
        if not acc: continue
        eqs.append(" + ".join(fmt_mon(t) for t in sorted(acc)))
    return eqs

def q_str(vs):
    terms = []
    for i in range(4):
        for j in range(i, 4):
            terms.append(fmt_mon(tuple(sorted((vs[i], vs[j])))))
    return " + ".join(terms)

def B_str(u, v):
    terms = []
    for i in range(4):
        for j in range(4):
            if i != j:
                terms.append(fmt_mon(tuple(sorted((u[i], v[j])))))
    return " + ".join(terms)

# Case 0: v_2 = 0
vmap0 = {i: frozenset() for i in range(36)}
for k, idx in enumerate([11,12,13,14]): vmap0[idx] = frozenset({(f"a{k}",)})
for k, idx in enumerate([29,30,31,32]): vmap0[idx] = frozenset({(f"a{k}",)})
for idx in other12: vmap0[idx] = frozenset({(f"y{idx}",)})
vars0 = [f"a{k}" for k in range(4)] + [f"y{idx}" for idx in other12]
eqs0 = [q_str(["a0","a1","a2","a3"]) + " + 1"] + eval_cub_with_map(vmap0)
st, dt, preview = run_msolve(vars0, eqs0, "_symp_v2_c0")
print(f"Case 0 (v_2=0): {st} ({dt:.2f}s) {preview}")

# Cases 1..4: v_2 != 0, normalize first nonzero entry of v_2 = (b0, b1, b2, b3) to 1!
# Wait: w1 = l1*v2, w2 = l2*v2, w3 = v1, w4 = l4*v2, w5 = l5*v2, w6 = v1 + l6*v2
# Note: in Case k (k=0,1,2,3), b_0=...=b_{k-1}=0, b_k=1, b_{k+1}..b_3 free!
# Let's run all 4 cases!
for lead in range(4):
    b_exprs = []
    b_vars = []
    for j in range(4):
        if j < lead: b_exprs.append(frozenset())
        elif j == lead: b_exprs.append(frozenset({()}))
        else:
            b_vars.append(f"b{j}")
            b_exprs.append(frozenset({(f"b{j}",)}))
    vmap = {i: frozenset() for i in range(36)}
    l_vars = ["l1", "l2", "l4", "l5", "l6"]
    for k, idx in enumerate([3,4,5,6]):    vmap[idx] = p_mul(frozenset({("l1",)}), b_exprs[k])
    for k, idx in enumerate([7,8,9,10]):   vmap[idx] = p_mul(frozenset({("l2",)}), b_exprs[k])
    for k, idx in enumerate([11,12,13,14]): vmap[idx] = frozenset({(f"a{k}",)})
    for k, idx in enumerate([18,19,20,21]): vmap[idx] = p_mul(frozenset({("l4",)}), b_exprs[k])
    for k, idx in enumerate([22,23,24,25]): vmap[idx] = p_mul(frozenset({("l5",)}), b_exprs[k])
    for k, idx in enumerate([29,30,31,32]): vmap[idx] = p_add(frozenset({(f"a{k}",)}), p_mul(frozenset({("l6",)}), b_exprs[k]))
    for idx in other12: vmap[idx] = frozenset({(f"y{idx}",)})

    # Build q(v1)=1, q(v2)=0, B(v1, v2)=0
    eq_qv1 = q_str(["a0","a1","a2","a3"]) + " + 1"
    # q(v2) = sum_{i<=j} b_i b_j
    acc_qv2 = frozenset()
    for i in range(4):
        for j in range(i, 4):
            acc_qv2 = p_add(acc_qv2, p_mul(b_exprs[i], b_exprs[j]))
    eq_qv2 = " + ".join(fmt_mon(t) for t in sorted(acc_qv2))
    # B(v1, v2) = sum_{i != j} a_i b_j
    acc_B = frozenset()
    for i in range(4):
        for j in range(4):
            if i != j:
                acc_B = p_add(acc_B, p_mul(frozenset({(f"a{i}",)}), b_exprs[j]))
    eq_B = " + ".join(fmt_mon(t) for t in sorted(acc_B))

    vars_k = [f"a{k}" for k in range(4)] + b_vars + l_vars + [f"y{idx}" for idx in other12]
    eqs_k = [eq_qv1, eq_qv2, eq_B] + eval_cub_with_map(vmap)
    st, dt, preview = run_msolve(vars_k, eqs_k, f"_symp_v2_lead{lead}", timeout_s=45)
    print(f"Case lead={lead} ({len(vars_k)} vars, {len(eqs_k)} eqs): {st} ({dt:.2f}s) {preview}")
