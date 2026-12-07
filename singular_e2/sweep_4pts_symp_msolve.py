import subprocess, time
from collections import Counter
from itertools import combinations_with_replacement, permutations

import os
import shutil
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")

def fmt_mon(tup):
    if not tup: return "1"
    cnt = Counter(tup)
    return "*".join(f"{v}^{cnt[v]}" if cnt[v] > 1 else v for v in sorted(cnt.keys()))

def p_add(a, b): return a ^ b
def p_mul(a, b):
    res = set()
    for t1 in a:
        for t2 in b:
            nt = tuple(sorted(t1 + t2))
            if nt in res: res.remove(nt)
            else: res.add(nt)
    return frozenset(res)

def run_msolve(vars_list, eqs, fname, timeout_s=25):
    t0 = time.time()
    with open(fname + ".ms", "w") as f:
        f.write(", ".join(vars_list) + "\n2\n" + ",\n".join(eqs) + "\n")
    res = subprocess.run(["timeout", str(timeout_s), MSOLVE, "-t", "2", "-g", "2", "-f", fname + ".ms", "-o", fname + ".out"], capture_output=True, text=True)
    if res.returncode == 124:
        return "TIMEOUT", time.time() - t0, []
    with open(fname + ".out") as f:
        out_lines = [ln.strip() for ln in f if not ln.startswith("#") and ln.strip()]
    killed = bool(out_lines and out_lines[0].startswith("[1]"))
    return ("KILLED [1]!" if killed else f"SURVIVED ({len(out_lines)} gens)"), time.time() - t0, out_lines[:3]

def parse_eq(eq_str):
    terms = []
    for t in eq_str.split("+"):
        t = t.strip()
        if t == "1": terms.append(())
        else: terms.append(tuple(sorted(int(x.strip()[1:]) for x in t.split("*"))))
    return terms

def q_str(vs):
    return " + ".join(fmt_mon(tuple(sorted((vs[i], vs[j])))) for i in range(4) for j in range(i, 4))

# Inspect the 21 quadratic equations of each of the 4 points (from _pi3_{name}.ms)!
# Note: in kill_pi3_msolve.py, _pi3_C3_1.ms, _pi3_C3_2.ms, _pi3_C2_5.ms, _pi3_C2_6.ms were ALREADY generated!
other12 = [0,1,2, 15,16,17, 26,27,28, 33,34,35]
blocks6 = [
    [3,4,5,6],
    [7,8,9,10],
    [11,12,13,14],
    [18,19,20,21],
    [22,23,24,25],
    [29,30,31,32],
]

for name in ["C3_1", "C3_2", "C2_5", "C2_6"]:
    with open(f"_pi3_{name}.ms") as f:
        lines = [ln.strip().rstrip(",") for ln in f if ln.strip()]
    q_eqs = lines[2:2+21]
    c_eqs = [parse_eq(e) for e in lines[2+21:]]
    # Detect which of the 6 blocks have q(w_b) = 1 vs 0!
    q_vals = []
    for b_idx, blk in enumerate(blocks6):
        # find the equation involving ONLY blk
        found = None
        for qe in q_eqs:
            pts = parse_eq(qe)
            vs = set(v for t in pts for v in t)
            if vs == set(blk):
                found = 1 if () in pts else 0
                break
        q_vals.append(found)
    print(f"\n================ {name}: q(w_0..w_5) = {q_vals} ================")
    # Pick first block with q=1 as v_1
    piv_b = q_vals.index(1)

    def eval_cub(vmap):
        eqs = []
        for terms in c_eqs:
            acc = frozenset()
            for tup in terms:
                p = frozenset({()})
                for idx in tup:
                    p = p_mul(p, vmap[idx])
                    if not p: break
                if p: acc = p_add(acc, p)
            if not acc: continue
            eqs.append(" + ".join(fmt_mon(t) for t in sorted(acc)))
        return eqs

    # Case 0: v_2 = 0 (each block b is q_vals[b] * v_1)
    vmap0 = {i: frozenset() for i in range(36)}
    for b_idx, blk in enumerate(blocks6):
        if q_vals[b_idx] == 1:
            for k, idx in enumerate(blk): vmap0[idx] = frozenset({(f"a{k}",)})
    for idx in other12: vmap0[idx] = frozenset({(f"y{idx}",)})
    vars0 = [f"a{k}" for k in range(4)] + [f"y{idx}" for idx in other12]
    eqs0 = [q_str(["a0","a1","a2","a3"]) + " + 1"] + eval_cub(vmap0)
    st, dt, prev = run_msolve(vars0, eqs0, f"_sw_{name}_c0", timeout_s=15)
    print(f"  Case v2=0   : {st} ({dt:.2f}s) {prev}")

    # Cases lead=0..3 for v_2 != 0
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
        l_vars = []
        for b_idx, blk in enumerate(blocks6):
            if b_idx == piv_b:
                for k, idx in enumerate(blk): vmap[idx] = frozenset({(f"a{k}",)})
            else:
                lv = f"l{b_idx}"
                l_vars.append(lv)
                for k, idx in enumerate(blk):
                    term_l = p_mul(frozenset({(lv,)}), b_exprs[k])
                    if q_vals[b_idx] == 1:
                        vmap[idx] = p_add(frozenset({(f"a{k}",)}), term_l)
                    else:
                        vmap[idx] = term_l
        for idx in other12: vmap[idx] = frozenset({(f"y{idx}",)})

        eq_qv1 = q_str(["a0","a1","a2","a3"]) + " + 1"
        acc_qv2 = frozenset()
        for i in range(4):
            for j in range(i, 4):
                acc_qv2 = p_add(acc_qv2, p_mul(b_exprs[i], b_exprs[j]))
        eq_qv2 = " + ".join(fmt_mon(t) for t in sorted(acc_qv2))
        acc_B = frozenset()
        for i in range(4):
            for j in range(4):
                if i != j:
                    acc_B = p_add(acc_B, p_mul(frozenset({(f"a{i}",)}), b_exprs[j]))
        eq_B = " + ".join(fmt_mon(t) for t in sorted(acc_B))

        vars_k = [f"a{k}" for k in range(4)] + b_vars + l_vars + [f"y{idx}" for idx in other12]
        eqs_k = [eq_qv1, eq_qv2, eq_B] + eval_cub(vmap)
        st, dt, prev = run_msolve(vars_k, eqs_k, f"_sw_{name}_l{lead}", timeout_s=15)
        print(f"  Case lead={lead} : {st} ({dt:.2f}s) {prev}")
