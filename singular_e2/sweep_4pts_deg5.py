import subprocess, time
from collections import Counter
from itertools import combinations_with_replacement, permutations

import os
import shutil
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")
n = 5
edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
edge_idx = {e: idx for idx, e in enumerate(edges)}
num_edges = len(edges)
pairs_le = [(u, v) for u in range(n) for v in range(u, n)]
num_pairs = len(pairs_le)

mons5 = [()]
for d in range(1, 6):
    mons5.extend(combinations_with_replacement(range(num_edges), d))
mon_to_id = {m: i for i, m in enumerate(mons5)}
def set_to_mask(s):
    v = 0
    for m in s:
        idx = mon_to_id.get(m)
        if idx is not None: v ^= (1 << idx)
    return v

P_mat = [[[] for _ in range(n)] for _ in range(n)]
for u in range(n): P_mat[u][u] = [()]
for r in range(1, n):
    for u in range(n):
        for v in range(u + r, n):
            def paths(curr, target, steps):
                if steps == 1: return [(edge_idx[(curr, target)],)]
                res = []
                for nxt in range(curr + 1, target - steps + 2):
                    e = edge_idx[(curr, nxt)]
                    for rest in paths(nxt, target, steps - 1):
                        res.append((e,) + rest)
                return res
            P_mat[u][v].extend([tuple(sorted(p)) for p in paths(u, v, r)])

L_masks = [set_to_mask(set(tuple(sorted((e,) + m)) for m in P_mat[u][v_end])) for e in range(num_edges) for (u, v_end) in pairs_le]
piv_L, ker49 = {}, []
for i, vec in enumerate(L_masks):
    v, c = vec, 1 << i
    while v:
        lsb = v & -v; col = lsb.bit_length() - 1
        if col in piv_L: v ^= piv_L[col][0]; c ^= piv_L[col][1]
        else: piv_L[col] = (v, c); break
    if v == 0: ker49.append(c)
for c in sorted(piv_L.keys(), reverse=True):
    pv, pc = piv_L[c]
    for c2 in list(piv_L.keys()):
        if c2 < c and ((piv_L[c2][0] >> c) & 1):
            piv_L[c2] = (piv_L[c2][0] ^ pv, piv_L[c2][1] ^ pc)

def solve_L_full(s):
    v = set_to_mask(s); y = 0
    for col in sorted(piv_L.keys()):
        if (v >> col) & 1: v ^= piv_L[col][0]; y ^= piv_L[col][1]
    return v, y

def rref_masks(rows):
    pivs = {}
    for r in rows:
        v = r
        while v:
            lsb = v & -v; col = lsb.bit_length() - 1
            if col in pivs: v ^= pivs[col]
            else: pivs[col] = v; break
    for c in sorted(pivs.keys(), reverse=True):
        for c2 in pivs:
            if c2 < c and ((pivs[c2] >> c) & 1): pivs[c2] ^= pivs[c]
    return pivs

gauge10 = []
for a in range(n):
    for b in range(a):
        cm = 0
        for r in range(b, a): cm ^= (1 << (edge_idx[(r, a)] * num_pairs + pairs_le.index((b, r))))
        for c in range(b + 1, a + 1): cm ^= (1 << (edge_idx[(b, c)] * num_pairs + pairs_le.index((c, a))))
        gauge10.append(cm)
piv_gt = rref_masks(gauge10)
trans39 = []
for kb in ker49:
    v = kb
    while v:
        lsb = v & -v; col = lsb.bit_length() - 1
        if col in piv_gt: v ^= piv_gt[col]
        else: piv_gt[col] = v; trans39.append(kb); break
diag36 = [trans39[i] for i in range(39) if i not in (26, 34, 36)]

def poly_mul_s(s1, s2, max_deg=5):
    res = set()
    for m1 in s1:
        l1 = len(m1)
        for m2 in s2:
            if l1 + len(m2) <= max_deg:
                mm = tuple(sorted(m1 + m2))
                if mm in res: res.remove(mm)
                else: res.add(mm)
    return res

def compute_Z(c_mask, max_deg=5):
    Y = [[[] for _ in range(n)] for _ in range(n)]
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // num_pairs; u, v = pairs_le[idx % num_pairs]
            Y[v][u].append(e)
    Z = [[set() for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            acc = set()
            for w in range(a, n):
                if not Y[w][b]: continue
                for mp in P_mat[a][w]:
                    if len(mp) + 1 > max_deg: continue
                    for e in Y[w][b]:
                        mm = tuple(sorted(mp + (e,)))
                        if mm in acc: acc.remove(mm)
                        else: acc.add(mm)
            Z[a][b] = acc
    return Z

def e2_s(Z, max_deg=5):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z[a][a], Z[b][b], max_deg)
            acc ^= poly_mul_s(Z[a][b], Z[b][a], max_deg)
    return acc

def B2_s(Z1, Z2, max_deg=5):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z1[a][a], Z2[b][b], max_deg)
            acc ^= poly_mul_s(Z2[a][a], Z1[b][b], max_deg)
            acc ^= poly_mul_s(Z1[a][b], Z2[b][a], max_deg)
            acc ^= poly_mul_s(Z2[a][b], Z1[b][a], max_deg)
    return acc

Z39 = [compute_Z(c, 5) for c in trans39]
Zd36 = [compute_Z(c, 5) for c in diag36]
Dd36 = [[Zd36[i][a][a] for a in range(n)] for i in range(36)]

# Universal bad space (147 dim)
bad_univ = [1] + L_masks + [set_to_mask(B2_s(Zd36[i], Z39[j], 5)) for i in range(36) for j in range(39)]
piv_univ = rref_masks(bad_univ)

# Precompute cubic terms on diag36 mod piv_univ!
def red_piv(pivs, mask):
    v = mask
    for col in sorted(pivs.keys()):
        if (v >> col) & 1: v ^= pivs[col]
    return v

t0 = time.time()
Z_y2q = {}
for i in range(36):
    _, y2p = solve_L_full(e2_s(Zd36[i], 5))
    if y2p: Z_y2q[(i, i)] = compute_Z(y2p, 5)
    for j in range(i + 1, 36):
        _, y2p = solve_L_full(B2_s(Zd36[i], Zd36[j], 5))
        if y2p: Z_y2q[(i, j)] = compute_Z(y2p, 5)

cub36_raw = {}
def add_c(i, j, k, m):
    if not m: return
    key = tuple(sorted((i, j, k)))
    cub36_raw[key] = cub36_raw.get(key, 0) ^ m

for a in range(n):
    ia = [i for i in range(36) if Dd36[i][a]]
    for b in range(a + 1, n):
        ib = [j for j in range(36) if Dd36[j][b]]
        for c in range(b + 1, n):
            ic = [k for k in range(36) if Dd36[k][c]]
            for i in ia:
                for j in ib:
                    sab = poly_mul_s(Dd36[i][a], Dd36[j][b], 5)
                    for k in ic:
                        add_c(i, j, k, red_piv(piv_univ, set_to_mask(poly_mul_s(sab, Dd36[k][c], 5))))
for (i, j), Zy in Z_y2q.items():
    for k in range(36):
        s = B2_s(Zd36[k], Zy, 5)
        if s: add_c(i, j, k, red_piv(piv_univ, set_to_mask(s)))
cub36_raw = {k: v for k, v in cub36_raw.items() if v}
print(f"Precomputed full deg<=5 cub36_raw ({len(cub36_raw)} nonzero triples) in {time.time()-t0:.2f}s")

A0 = [[0 if (r == c and r < 4) else 1 for c in range(n)] for r in range(n)]
odd_perms = [p for p in permutations(range(n)) if sum(1 for i in range(n) for j in range(i+1, n) if p[i] > p[j]) % 2 == 1]

def inv_gf2(M):
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] == 1)
        A[col], A[piv] = A[piv], A[col]
        for r in range(n):
            if r != col and A[r][col] == 1:
                A[r] = [A[r][k] ^ A[col][k] for k in range(2*n)]
    return [row[n:] for row in A]

def build_P_point(kstar, vals):
    P = [[0]*n for _ in range(n)]
    other_cols = [c for c in range(n) if c != kstar]
    for r in range(4):
        P[r][other_cols[r]] = 1
        for c_idx in range(r): P[r][other_cols[c_idx]] = vals[f"l{r}{c_idx}"]
    for r in range(kstar, 4): P[r][kstar] = vals[f"c{r}"]
    P[4][kstar] = 1
    return P

def delta5_and_C0(P):
    Pinv = inv_gf2(P)
    AP = [[sum(A0[r][k]*P[k][c] for k in range(n)) % 2 for c in range(n)] for r in range(n)]
    M0 = [[set() for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if A0[r][c]: M0[r][c].add(())
            for e_idx, (i, j) in enumerate(edges):
                if AP[r][i] & Pinv[j][c]: M0[r][c].add((e_idx,))
    ds = set()
    C0 = [[set() for _ in range(n)] for _ in range(n)]
    for p in odd_perms:
        cur = {()}
        for c in range(n):
            cur = poly_mul_s(cur, M0[p[c]][c], 5)
            if not cur: break
        ds ^= cur
        for c in range(n):
            cur = {()}
            for k in range(n):
                if k == c: continue
                cur = poly_mul_s(cur, M0[p[k]][k], 4)
                if not cur: break
            if cur: C0[p[c]][c] ^= cur
    ds.discard(())
    return ds, AP, Pinv, C0

def compute_dir_deriv(AP, Pinv, C0, basis_list):
    out = []
    for c_mask in basis_list:
        acc = set()
        for idx in range(150):
            if (c_mask >> idx) & 1:
                e = idx // num_pairs; u, v = pairs_le[idx % num_pairs]
                s_uv = set()
                for r in range(n):
                    if not AP[r][v]: continue
                    for c in range(n):
                        if Pinv[u][c] and C0[r][c]: s_uv ^= C0[r][c]
                for m in s_uv:
                    if len(m) + 1 <= 5:
                        mm = tuple(sorted(m + (e,)))
                        if mm in acc: acc.remove(mm)
                        else: acc.add(mm)
        out.append(set_to_mask(acc))
    return out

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

def q_str(vs):
    return " + ".join(fmt_mon(tuple(sorted((vs[i], vs[j])))) for i in range(4) for j in range(i, 4))

def frobenius_roots(gb_lines):
    roots = []
    for ln in gb_lines:
        s = ln.lstrip("[").rstrip("]:,")
        terms = [t.strip() for t in s.split("+")]
        all_even = True; new_terms = []
        for t in terms:
            if t == "1": new_terms.append("1"); continue
            nt = []
            for p in t.split("*"):
                if p == "1": continue
                v, exp = p.split("^"); exp = int(exp)
                if exp % 2 != 0: all_even = False; break
                e2 = exp // 2
                nt.append(f"{v}^{e2}" if e2 > 1 else v)
            if not all_even: break
            new_terms.append("*".join(nt) if nt else "1")
        if all_even and new_terms:
            roots.append(" + ".join(new_terms))
    return roots

def run_msolve_frob(vlist, eqs, fname, timeout_s=15):
    t0 = time.time()
    cur_eqs = list(eqs)
    for rnd in range(3):
        with open(fname + ".ms", "w") as f:
            f.write(", ".join(vlist) + "\n2\n" + ",\n".join(cur_eqs) + "\n")
        res = subprocess.run(["timeout", str(timeout_s), MSOLVE, "-t", "2", "-g", "2", "-f", fname + ".ms", "-o", fname + ".out"], capture_output=True, text=True)
        if res.returncode == 124:
            return f"TIMEOUT(r{rnd})", time.time() - t0
        with open(fname + ".out") as f:
            ol = [ln.strip() for ln in f if not ln.startswith("#") and ln.strip()]
        if ol and ol[0].startswith("[1]"):
            return f"KILLED [1]!!(r{rnd})", time.time() - t0
        roots = frobenius_roots(ol)
        if not roots or rnd == 2:
            return f"SURV({len(ol)}g,r{rnd}): {ol[:2]}", time.time() - t0
        cur_eqs.extend(roots)
    return "DONE", time.time() - t0

blocks6 = [[3,4,5,6],[7,8,9,10],[11,12,13,14],[18,19,20,21],[22,23,24,25],[29,30,31,32]]
other12 = [0,1,2, 15,16,17, 26,27,28, 33,34,35]

pts_cfg = [
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0), [0,0,1,1,0,0], [0, 1]),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0), [0,0,1,1,0,1], [0, 1]),
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0), [0,0,1,0,0,1], [0, 1]),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0), [0,0,1,0,1,1], [2, 1, 0]),
]

for name, ks, vals, q_vals, leads_to_run in pts_cfg:
    P = build_P_point(ks, vals)
    ds, AP, Pinv, C0 = delta5_and_C0(P)
    _, y2_const = solve_L_full(ds)
    Z_y2c = compute_Z(y2_const, 5)
    piv_bad = rref_masks(list(piv_univ.values()) + [set_to_mask(ds)])

    dd36 = compute_dir_deriv(AP, Pinv, C0, diag36)
    dd_g = [red_piv(piv_bad, m) for m in compute_dir_deriv(AP, Pinv, C0, gauge10)]
    lin36 = [red_piv(piv_bad, set_to_mask(B2_s(Zd36[i], Z_y2c, 5)) ^ dd36[i]) for i in range(36)]
    cub36 = {k: red_piv(piv_bad, v) for k, v in cub36_raw.items()}
    cub36 = {k: v for k, v in cub36.items() if v}

    all_bits = 0
    for m in dd_g: all_bits |= m
    for m in lin36: all_bits |= m
    for m in cub36.values(): all_bits |= m

    piv_g = {}
    pure_eqs = []
    b = all_bits
    while b:
        lsb = b & -b; bit = lsb.bit_length() - 1; b ^= lsb
        gm = sum((1 << g) for g in range(10) if (dd_g[g] >> bit) & 1)
        lm = sum((1 << i) for i in range(36) if (lin36[i] >> bit) & 1)
        cs = {key for key, m in cub36.items() if (m >> bit) & 1}
        while gm:
            gl = gm & -gm; gc = gl.bit_length() - 1
            if gc in piv_g: gm ^= piv_g[gc][0]; lm ^= piv_g[gc][1]; cs ^= piv_g[gc][2]
            else: piv_g[gc] = (gm, lm, cs); break
        if gm == 0 and (lm or cs):
            pure_eqs.append((lm, cs))

    print(f"\n=== {name}: total deg<=5 universal pure_eqs = {len(pure_eqs)} ===")
    piv_b = q_vals.index(1)

    for lead in leads_to_run:
        b_exprs, b_vars = [], []
        for j in range(4):
            if j < lead: b_exprs.append(frozenset())
            elif j == lead: b_exprs.append(frozenset({()}))
            else: b_vars.append(f"b{j}"); b_exprs.append(frozenset({(f"b{j}",)}))
        vmap = {i: frozenset() for i in range(36)}
        l_vars = []
        for b_idx, blk in enumerate(blocks6):
            if b_idx == piv_b:
                for k, idx in enumerate(blk): vmap[idx] = frozenset({(f"a{k}",)})
            else:
                lv = f"l{b_idx}"; l_vars.append(lv)
                for k, idx in enumerate(blk):
                    tl = p_mul(frozenset({(lv,)}), b_exprs[k])
                    vmap[idx] = p_add(frozenset({(f"a{k}",)}), tl) if q_vals[b_idx] == 1 else tl
        for idx in other12: vmap[idx] = frozenset({(f"y{idx}",)})

        eq_qv1 = q_str(["a0","a1","a2","a3"]) + " + 1"
        acc_qv2 = frozenset()
        for i in range(4):
            for j in range(i, 4): acc_qv2 = p_add(acc_qv2, p_mul(b_exprs[i], b_exprs[j]))
        eq_qv2 = " + ".join(fmt_mon(t) for t in sorted(acc_qv2))
        acc_B = frozenset()
        for i in range(4):
            for j in range(4):
                if i != j: acc_B = p_add(acc_B, p_mul(frozenset({(f"a{i}",)}), b_exprs[j]))
        eq_B = " + ".join(fmt_mon(t) for t in sorted(acc_B))

        eqs = [eq_qv1, eq_qv2, eq_B]
        for lm, cs in pure_eqs:
            acc = frozenset()
            for i in range(36):
                if (lm >> i) & 1: acc = p_add(acc, vmap[i])
            for (i, j, k) in cs:
                p = p_mul(p_mul(vmap[i], vmap[j]), vmap[k])
                if p: acc = p_add(acc, p)
            if acc:
                eqs.append(" + ".join(fmt_mon(t) for t in sorted(acc)))
        vlist = [f"a{k}" for k in range(4)] + b_vars + l_vars + [f"y{idx}" for idx in other12]
        st, dt = run_msolve_frob(vlist, eqs, f"_d5_{name}_l{lead}", timeout_s=12)
        print(f"  {name} lead={lead} ({len(vlist)} vars, {len(eqs)} eqs): {st} ({dt:.2f}s)")
