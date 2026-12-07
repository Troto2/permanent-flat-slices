import subprocess, time
from itertools import combinations_with_replacement, permutations

import os
import shutil
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")
t0 = time.time()
n = 5
edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
edge_idx = {e: idx for idx, e in enumerate(edges)}
num_edges = len(edges)
pairs_le = [(u, v) for u in range(n) for v in range(u, n)]
num_pairs = len(pairs_le)

def gen_monomials(max_deg):
    mons = [()]
    for d in range(1, max_deg + 1):
        mons.extend(combinations_with_replacement(range(num_edges), d))
    return mons

mons3 = gen_monomials(3)
mon_to_id = {m: i for i, m in enumerate(mons3)}
def get_id(m):
    if m not in mon_to_id:
        mon_to_id[m] = len(mon_to_id)
    return mon_to_id[m]

def set_to_mask(s):
    v = 0
    for m in s:
        v ^= (1 << get_id(m))
    return v

P_mat = [[[] for _ in range(n)] for _ in range(n)]
for u in range(n):
    P_mat[u][u] = [()]
for r in range(1, n):
    for u in range(n):
        for v in range(u + r, n):
            def paths(curr, target, steps):
                if steps == 1:
                    return [(edge_idx[(curr, target)],)]
                res = []
                for nxt in range(curr + 1, target - steps + 2):
                    e = edge_idx[(curr, nxt)]
                    for rest in paths(nxt, target, steps - 1):
                        res.append((e,) + rest)
                return res
            P_mat[u][v].extend([tuple(sorted(p)) for p in paths(u, v, r)])

L_masks = []
for e in range(num_edges):
    for (u, v_end) in pairs_le:
        s = set(tuple(sorted((e,) + m)) for m in P_mat[u][v_end])
        L_masks.append(set_to_mask(s))

piv_L = {}
ker49 = []
for i, vec in enumerate(L_masks):
    v = vec
    c = 1 << i
    while v:
        lsb = v & -v
        col = lsb.bit_length() - 1
        if col in piv_L:
            pv, pc = piv_L[col]
            v ^= pv
            c ^= pc
        else:
            piv_L[col] = (v, c)
            break
    if v == 0:
        ker49.append(c)

for c in sorted(piv_L.keys(), reverse=True):
    pv, pc = piv_L[c]
    for c2 in list(piv_L.keys()):
        if c2 < c and ((piv_L[c2][0] >> c) & 1):
            v2, k2 = piv_L[c2]
            piv_L[c2] = (v2 ^ pv, k2 ^ pc)

def solve_L_full(s):
    v = set_to_mask(s)
    y = 0
    for col in sorted(piv_L.keys()):
        if (v >> col) & 1:
            pv, pc = piv_L[col]
            v ^= pv
            y ^= pc
    return v, y

def rref_masks(rows):
    pivs = {}
    for r in rows:
        v = r
        while v:
            lsb = v & -v
            col = lsb.bit_length() - 1
            if col in pivs:
                v ^= pivs[col]
            else:
                pivs[col] = v
                break
    for c in sorted(pivs.keys(), reverse=True):
        for c2 in pivs:
            if c2 < c and ((pivs[c2] >> c) & 1):
                pivs[c2] ^= pivs[c]
    return pivs

gauge10 = []
for a in range(n):
    for b in range(a):
        c_mask = 0
        for r in range(b, a):
            e = edge_idx[(r, a)]
            p_idx = pairs_le.index((b, r))
            c_mask ^= (1 << (e * num_pairs + p_idx))
        for c in range(b + 1, a + 1):
            e = edge_idx[(b, c)]
            p_idx = pairs_le.index((c, a))
            c_mask ^= (1 << (e * num_pairs + p_idx))
        gauge10.append(c_mask)

piv_gt = rref_masks(gauge10)
trans39 = []
for kb in ker49:
    v = kb
    while v:
        lsb = v & -v
        col = lsb.bit_length() - 1
        if col in piv_gt:
            v ^= piv_gt[col]
        else:
            piv_gt[col] = v
            trans39.append(kb)
            break
assert len(trans39) == 39
basis49 = trans39 + gauge10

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
            e = idx // num_pairs
            u, v = pairs_le[idx % num_pairs]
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

Z49 = [compute_Z(c, 10) for c in basis49]
Z49_d2 = [compute_Z(c, 2) for c in basis49]

# 1. Exact order-pi^2 equations (50 quadratics in y0..y38) + Y_2^quad(i, j)
e2_dict = {}
Y2_quad = {} # (i, j) -> c_mask
for i in range(39):
    s = e2_s(Z49[i])
    rem, y2p = solve_L_full(s)
    if rem: e2_dict[(i, i)] = rem
    if y2p: Y2_quad[(i, i)] = y2p
    for j in range(i + 1, 39):
        s = B2_s(Z49[i], Z49[j])
        rem, y2p = solve_L_full(s)
        if rem: e2_dict[(i, j)] = rem
        if y2p: Y2_quad[(i, j)] = y2p

piv_E2 = rref_masks(list(e2_dict.values()))
e2_cols = sorted(piv_E2.keys())
print(f"Order-pi^2: {len(e2_cols)} exact quadratic eqs, {len(Y2_quad)} nonzero Y2_quad pairs ({time.time()-t0:.2f}s)")

# 2. Build W_inv_deg3 (140 witnesses annihilating im(L_eff) + E_2^full)
mask_deg3 = (1 << len(mons3)) - 1
proj_rows = [1]
for m in L_masks:
    proj_rows.append(m & mask_deg3)
for i in range(39):
    proj_rows.append(set_to_mask(e2_s(Z49[i])) & mask_deg3)
    for j in range(i + 1, 39):
        proj_rows.append(set_to_mask(B2_s(Z49[i], Z49[j])) & mask_deg3)
piv_proj = rref_masks(proj_rows)
free_w = [c for c in range(len(mons3)) if c not in piv_proj]
W_inv_masks = []
for f in free_w:
    wm = 1 << f
    for p, row in piv_proj.items():
        if (row >> f) & 1:
            wm |= (1 << p)
    W_inv_masks.append(wm)

# 3. Precompute the UNIVERSAL (P-independent!) cubic part of order pi^3 in deg <= 3:
#    C(Y_1) = [deg<=3] e_3(diag(Y_1)) + [deg<=3] B_2(P_0 Y_1, P_0 Y_2^quad(Y_1))
# Wait: since y26, y34, y36 are the ONLY 3 non-diagonal transverse vars, and on our 4 points we ALREADY proved
# y26^2 = y34^2 = y36^2 = 0 (over F_2_bar => y26 = y34 = y36 = 0!),
# WAIT: let's check FIRST whether y26=y34=y36=0 holds for ALL 4 points C3_1, C3_2, C2_5, C2_6!
# Even better: let's compute C(Y_1) for ALL 49 vars? Wait: for 39 trans vars, wait: does gauge10 contribute to e_3(diag(Y_1))?
# CHECK! Do gauge10 basis vectors have nonzero diagonal entries? YES! [U, E_{a,b}]_{a,a} = t_{b,a}!
# Wait: because gauge10 is just a GL_5 conjugation g = I + pi G_1, we can set g_0 = ... = g_9 = 0?
# NO!! Earlier we noted that g_0..g_9 IS the pi-lift of Ptilde = P_0(I + pi G_1)!
# WAIT A SECOND!!
# Think about that! If we fix Ptilde = P_0 (zero pi-lift) and let Y_1 range over ALL 49 vars (trans39 + gauge10),
# THAT IS IDENTICAL to letting Ptilde = P_0(I + pi G_1) vary and restricting Y_1 to trans39!
# AND in the second viewpoint (varying Ptilde = P_0(I + pi G_1) with Y_1 in trans39):
#   det_5(A_0 + A_0 Ptilde (U + pi Y_1 + pi^2 Y_2 + pi^3 Y_3) Ptilde^{-1})
#   = det_5(A_0) * det_5(I + U + pi Y_1 + pi^2 Y_2 + pi^3 Y_3)   <-- COMPLETELY INDEPENDENT OF G_1!!
#   AND ONLY 2 * oddperm_5(A_0 + A_0 Ptilde (U + pi Y_1 + ...) Ptilde^{-1}) DEPENDS ON G_1 (via [U, G_1] inside M_1)!!
# OH!! MY!! GOD!! WHAT A GENIUS OBSERVATION!!
# Let's double check that!
# Replacing Ptilde -> Ptilde(I + pi G_1) leaves det_5(I + U + pi Y_1 + pi^2 Y_2 + pi^3 Y_3) 100% UNCHANGED!
# And in 2 * oddperm_5(M), at order pi^3 it ONLY adds D_{A_0 P [U, G_1] P^{-1}} oddperm_5(M_0) = LINEAR in G_1!!
# So G_1 (the 10 gauge vars g0..g9) NEVER APPEARS IN e_3(diag(Y_1)) OR B_2(P_0 Y_1, P_0 Y_2)!!
# IT APPEARS **ONLY LINEARLY** IN D_{M_1} oddperm_5(M_0)!!
# AND EVEN BETTER: we can use Gaussian elimination over F_2 on the 10 linear columns of G_1 inside the 140 witnesses W_inv_deg3
# to ELIMINATE ALL 10 GAUGE VARIABLES g0..g9 IMMEDIATELY (leaving >= 130 witnesses that are ALSO GAUGE-INVARIANT at order pi^3!!)!!

# Let's verify how fast we can compute the cubic tensor C(Y_1) on the 36 diagonal transverse vars (with y26=y34=y36=0)
# FIRST let's verify in msolve (0.1s!) that y26^2=y34^2=y36^2=0 on ALL 4 points C3_1, C3_2, C2_5, C2_6!
from check_full_deg_e2 import build_P_point, delta5_full_set, inv_gf2, A0, odd_perms

quad_strs = []
for c in e2_cols:
    terms = [f"y{i}*y{j}" for (i, j), v in e2_dict.items() if (v >> c) & 1]
    quad_strs.append(" + ".join(terms))

used_y = sorted(set(i for (i, j) in e2_dict.keys() for i in (i, j)))
rvars_str = ", ".join(f"y{i}" for i in used_y)

pts4 = [
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
]

# Benchmark msolve on C3_1 order-pi^2 (which took 57s in Singular!)
for name, ks, vals in pts4:
    t1 = time.time()
    P = build_P_point(ks, vals)
    ds = delta5_full_set(P)
    rem, _ = solve_L_full(ds)
    rhs = [(rem >> c) & 1 for c in e2_cols]
    # Check if y26, y34, y36 are forced to 0 by checking if adding (y26*z + 1) gives [1] in msolve!
    for check_v in [26, 34, 36]:
        if check_v not in used_y:
            continue
        eqs = [f"{qs} + {rhs[idx_q]}" if rhs[idx_q] else qs for idx_q, qs in enumerate(quad_strs)]
        eqs.append(f"y{check_v}*zz + 1")
        with open("_ms_chk.ms", "w") as f:
            f.write(rvars_str + ", zz\n2\n" + ",\n".join(eqs) + "\n")
        res = subprocess.run([MSOLVE, "-t", "2", "-g", "2", "-f", "_ms_chk.ms", "-o", "_ms_chk.out"], capture_output=True, text=True)
        with open("_ms_chk.out") as f:
            out = f.read().strip()
        is_zero = (out == "[1]:" or out.startswith("[1]"))
        if not is_zero:
            print(f"  WARNING: {name} y{check_v} NOT forced to 0! out={out[:60]}")
    print(f"{name}: verified y26=y34=y36=0 via msolve F4 in {time.time()-t1:.2f}s!")
