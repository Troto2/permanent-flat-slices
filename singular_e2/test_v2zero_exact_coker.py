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

mons3 = [()]
for d in range(1, 4):
    mons3.extend(combinations_with_replacement(range(num_edges), d))
mon_to_id = {m: i for i, m in enumerate(mons3)}
def get_id(m):
    if m not in mon_to_id: mon_to_id[m] = len(mon_to_id)
    return mon_to_id[m]
def set_to_mask(s):
    v = 0
    for m in s: v ^= (1 << get_id(m))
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

def poly_mul_s(s1, s2, max_deg=10):
    res = set()
    for m1 in s1:
        l1 = len(m1)
        for m2 in s2:
            if l1 + len(m2) <= max_deg:
                mm = tuple(sorted(m1 + m2))
                if mm in res: res.remove(mm)
                else: res.add(mm)
    return res

def compute_Z(c_mask, max_deg=10):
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

def e2_s(Z, max_deg=10):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z[a][a], Z[b][b], max_deg)
            acc ^= poly_mul_s(Z[a][b], Z[b][a], max_deg)
    return acc

def B2_s(Z1, Z2, max_deg=10):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z1[a][a], Z2[b][b], max_deg)
            acc ^= poly_mul_s(Z2[a][a], Z1[b][b], max_deg)
            acc ^= poly_mul_s(Z1[a][b], Z2[b][a], max_deg)
            acc ^= poly_mul_s(Z2[a][b], Z1[b][a], max_deg)
    return acc

Z39_d2 = [compute_Z(c, 2) for c in trans39]
Z36 = [compute_Z(c, 10) for c in diag36]
Z36_d2 = [compute_Z(c, 2) for c in diag36]
mask3 = (1 << len(mons3)) - 1

# Helpers for P, Delta5, dir_deriv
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

def delta5_full_set(P):
    Pinv = inv_gf2(P)
    AP = [[sum(A0[r][k]*P[k][c] for k in range(n)) % 2 for c in range(n)] for r in range(n)]
    M_terms = [[[] for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if A0[r][c]: M_terms[r][c].append(-1)
            for e_idx, (i, j) in enumerate(edges):
                if AP[r][i] & Pinv[j][c]: M_terms[r][c].append(e_idx)
    res = set()
    for p in odd_perms:
        cur = {()}
        for c in range(n):
            nxt = set()
            for t in M_terms[p[c]][c]:
                for m in cur:
                    mm = m if t == -1 else tuple(sorted(m + (t,)))
                    if mm in nxt: nxt.remove(mm)
                    else: nxt.add(mm)
            cur = nxt
            if not cur: break
        res ^= cur
    res.discard(())
    return res

def compute_dir_deriv_deg3(P, basis_list):
    Pinv = inv_gf2(P)
    AP = [[sum(A0[r][k]*P[k][c] for k in range(n)) % 2 for c in range(n)] for r in range(n)]
    M0 = [[set() for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if A0[r][c]: M0[r][c].add(())
            for e_idx, (i, j) in enumerate(edges):
                if AP[r][i] & Pinv[j][c]: M0[r][c].add((e_idx,))
    C0 = [[set() for _ in range(n)] for _ in range(n)]
    for p in odd_perms:
        for c in range(n):
            cur = {()}
            for k in range(n):
                if k == c: continue
                cur = poly_mul_s(cur, M0[p[k]][k], 2)
                if not cur: break
            if cur: C0[p[c]][c] ^= cur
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
                    mm = tuple(sorted(m + (e,)))
                    if mm in acc: acc.remove(mm)
                    else: acc.add(mm)
        out.append(set_to_mask(acc) & mask3)
    return out

def fmt_mon(tup):
    if not tup: return "1"
    cnt = Counter(tup)
    return "*".join(f"{v}^{cnt[v]}" if cnt[v] > 1 else v for v in sorted(cnt.keys()))

blocks6 = [[3,4,5,6],[7,8,9,10],[11,12,13,14],[18,19,20,21],[22,23,24,25],[29,30,31,32]]
other12 = [0,1,2, 15,16,17, 26,27,28, 33,34,35]

pts_cfg = [
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0), [0,0,1,0,0,1]),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0), [0,0,1,0,1,1]),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0), [0,0,1,1,0,0]),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0), [0,0,1,1,0,1]),
]

for name, ks, vals, q_vals in pts_cfg:
    t0 = time.time()
    P = build_P_point(ks, vals)
    ds = delta5_full_set(P)
    rem, y2_const = solve_L_full(ds)
    Z_y2c = compute_Z(y2_const, 2)

    # In Case v2=0, Y_1 is a linear combination of 16 basis elements:
    #   b_a (a=0..3) = sum_{b: q_vals[b]==1} diag36[blocks6[b][a]]
    #   b_{4+k} (k=0..11) = diag36[other12[k]]
    b16 = []
    for a in range(4):
        cm = 0
        for b_idx, qv in enumerate(q_vals):
            if qv == 1: cm ^= diag36[blocks6[b_idx][a]]
        b16.append(cm)
    for idx in other12:
        b16.append(diag36[idx])
    Z16 = [compute_Z(c, 10) for c in b16]
    Z16_d2 = [compute_Z(c, 2) for c in b16]
    D16 = [[Z16_d2[i][a][a] for a in range(n)] for i in range(16)]

    # Compute EXACT subspace W_bad = im(L_eff) + Delta5 + B_2(span(b16), trans39) in deg <= 3!!
    # Note: Delta5 is included to kill gamma * Delta5!
    bad_rows = [1, set_to_mask(ds) & mask3] + [m & mask3 for m in L_masks]
    for i in range(16):
        for j in range(39):
            bad_rows.append(set_to_mask(B2_s(Z16_d2[i], Z39_d2[j], 3)) & mask3)
    piv_bad = rref_masks(bad_rows)
    free_w = [c for c in range(len(mons3)) if c not in piv_bad]
    W_masks = []
    for f in free_w:
        wm = 1 << f
        for p, row in piv_bad.items():
            if (row >> f) & 1: wm |= (1 << p)
        W_masks.append(wm)

    # Compute Y2_quad for pairs in b16 (only 16*17/2 = 136 pairs!)
    Z_y2q = {}
    for i in range(16):
        _, y2p = solve_L_full(e2_s(Z16[i]))
        if y2p: Z_y2q[(i, i)] = compute_Z(y2p, 2)
        for j in range(i + 1, 16):
            _, y2p = solve_L_full(B2_s(Z16[i], Z16[j]))
            if y2p: Z_y2q[(i, j)] = compute_Z(y2p, 2)

    # Cubic tensor on 16 vars
    cub16 = {}
    def add_c(i, j, k, m):
        if not m: return
        key = tuple(sorted((i, j, k)))
        cub16[key] = cub16.get(key, 0) ^ m
    for a in range(n):
        ia = [i for i in range(16) if D16[i][a]]
        for b in range(a + 1, n):
            ib = [j for j in range(16) if D16[j][b]]
            for c in range(b + 1, n):
                ic = [k for k in range(16) if D16[k][c]]
                for i in ia:
                    for j in ib:
                        sab = poly_mul_s(D16[i][a], D16[j][b], 3)
                        for k in ic:
                            add_c(i, j, k, set_to_mask(poly_mul_s(sab, D16[k][c], 3)) & mask3)
    for (i, j), Zy in Z_y2q.items():
        for k in range(16):
            s = B2_s(Z16_d2[k], Zy, 3)
            if s: add_c(i, j, k, set_to_mask(s) & mask3)

    dd16 = compute_dir_deriv_deg3(P, b16)
    dd_g = compute_dir_deriv_deg3(P, gauge10)
    lin16 = [(set_to_mask(B2_s(Z16_d2[i], Z_y2c, 3)) & mask3) ^ dd16[i] for i in range(16)]

    # Project onto W_masks and eliminate gauge10!
    piv_g = {}
    pure_eqs = []
    for wm in W_masks:
        gm = sum((1 << g) for g in range(10) if (wm & dd_g[g]).bit_count() & 1)
        lm = sum((1 << i) for i in range(16) if (wm & lin16[i]).bit_count() & 1)
        cs = {key for key, m in cub16.items() if (wm & m).bit_count() & 1}
        while gm:
            lsb = gm & -gm; col = lsb.bit_length() - 1
            if col in piv_g:
                gm ^= piv_g[col][0]; lm ^= piv_g[col][1]; cs ^= piv_g[col][2]
            else:
                piv_g[col] = (gm, lm, cs); break
        if gm == 0 and (lm or cs):
            pure_eqs.append((lm, cs))

    vnames = [f"a{i}" for i in range(4)] + [f"y{i}" for i in range(12)]
    eqs = ["a0^2 + a0*a1 + a0*a2 + a0*a3 + a1^2 + a1*a2 + a1*a3 + a2^2 + a2*a3 + a3^2 + 1"]
    for lm, cs in pure_eqs:
        terms = [vnames[i] for i in range(16) if (lm >> i) & 1]
        for (i, j, k) in cs:
            terms.append(fmt_mon((vnames[i], vnames[j], vnames[k])))
        eqs.append(" + ".join(terms))

    fn = f"_ex_v2zero_{name}"
    with open(fn + ".ms", "w") as f:
        f.write(", ".join(vnames) + "\n2\n" + ",\n".join(eqs) + "\n")
    res = subprocess.run(["timeout", "20", MSOLVE, "-t", "2", "-g", "2", "-f", fn + ".ms", "-o", fn + ".out"], capture_output=True, text=True)
    if res.returncode == 124:
        st = "TIMEOUT"
    else:
        with open(fn + ".out") as f:
            ol = [ln.strip() for ln in f if not ln.startswith("#") and ln.strip()]
        st = "KILLED [1]!!" if (ol and ol[0].startswith("[1]")) else f"SURVIVED ({len(ol)} gens): {ol[:3]}"
    print(f"{name} (Case v2=0): W_masks={len(W_masks)} (was 140!), pure_eqs={len(pure_eqs)} -> {st} ({time.time()-t0:.2f}s)")
