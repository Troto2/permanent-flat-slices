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

# Keep only the 36 diagonal transverse vars (we already proved y26=y34=y36=0 on all 4 points!)
diag_idx = [i for i in range(39) if i not in (26, 34, 36)]
assert len(diag_idx) == 36
diag36 = [trans39[i] for i in diag_idx]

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

Z36 = [compute_Z(c, 10) for c in diag36]
Z36_d2 = [compute_Z(c, 2) for c in diag36]

# Order-pi^2 quadratic equations on the 36 diagonal vars (and Y2_quad)
e2_dict = {}
Y2_quad = {}
for i in range(36):
    s = e2_s(Z36[i])
    rem, y2p = solve_L_full(s)
    if rem: e2_dict[(i, i)] = rem
    if y2p: Y2_quad[(i, i)] = y2p
    for j in range(i + 1, 36):
        s = B2_s(Z36[i], Z36[j])
        rem, y2p = solve_L_full(s)
        if rem: e2_dict[(i, j)] = rem
        if y2p: Y2_quad[(i, j)] = y2p

piv_E2 = rref_masks(list(e2_dict.values()))
e2_cols = sorted(piv_E2.keys())
print(f"On 36 diag vars: {len(e2_cols)} order-pi^2 eqs, {len(Y2_quad)} nonzero Y2_quad pairs")

# Build W_inv_deg3 (annihilating ALL of im(L_eff) + full 39-var E_2^full)
Z39_all = [compute_Z(c, 10) for c in trans39]
mask_deg3 = (1 << len(mons3)) - 1
proj_rows = [1] + [m & mask_deg3 for m in L_masks]
for i in range(39):
    proj_rows.append(set_to_mask(e2_s(Z39_all[i])) & mask_deg3)
    for j in range(i + 1, 39):
        proj_rows.append(set_to_mask(B2_s(Z39_all[i], Z39_all[j])) & mask_deg3)
piv_proj = rref_masks(proj_rows)
free_w = [c for c in range(len(mons3)) if c not in piv_proj]
W_inv_masks = []
for f in free_w:
    wm = 1 << f
    for p, row in piv_proj.items():
        if (row >> f) & 1:
            wm |= (1 << p)
    W_inv_masks.append(wm)
print(f"W_inv_deg3: {len(W_inv_masks)} witnesses ({time.time()-t0:.2f}s)")

# Precompute the UNIVERSAL cubic tensor in deg<=3 on the 36 diag vars:
# For each triple (i <= j <= k) in 0..35, compute [deg<=3] contribution to e_3(diag(Y_1)) + B_2(P_0 Y_1, P_0 Y_2^quad(Y_1))!
# Note: Y_1 = sum_{i=0}^{35} y_i diag36[i] is purely diagonal!
# Let D[i][a] = set of deg-1 monomials (e,) at entry (a, a) of diag36[i].
D36 = [[Z36_d2[i][a][a] for a in range(n)] for i in range(36)]
# Wait: since diag36[i] is purely diagonal, Z36[i][a][a] = Y[a][a] (deg 1), and Z36[i][a][b] = P[a][b]*Y[b][b] (zero if a > b)!
# Precompute Z_Y2q[(i, j)] = compute_Z(Y2_quad[(i, j)], 2)
Z_Y2q = {pair: compute_Z(cm, 2) for pair, cm in Y2_quad.items()}

# Accumulate cubic_map[(i, j, k)] -> bitmask in 0..285
cubic_map = {}
def add_cubic(i, j, k, mask):
    if not mask: return
    key = tuple(sorted((i, j, k)))
    cubic_map[key] = cubic_map.get(key, 0) ^ mask

# Part A: e_3(diag(Y_1)) = sum_{a < b < c} Y[a,a]*Y[b,b]*Y[c,c]
# For each a < b < c, sum over i, j, k in 0..35 where D36[i][a], D36[j][b], D36[k][c] are nonempty!
for a in range(n):
    ia_list = [i for i in range(36) if D36[i][a]]
    for b in range(a + 1, n):
        ib_list = [j for j in range(36) if D36[j][b]]
        for c in range(b + 1, n):
            ic_list = [k for k in range(36) if D36[k][c]]
            for i in ia_list:
                for j in ib_list:
                    s_ab = poly_mul_s(D36[i][a], D36[j][b], 3)
                    for k in ic_list:
                        s_abc = poly_mul_s(s_ab, D36[k][c], 3)
                        add_cubic(i, j, k, set_to_mask(s_abc) & mask_deg3)

# Part B: B_2(P_0 Y_1, P_0 Y_2^quad(Y_1))
for (i, j), Zy in Z_Y2q.items():
    for k in range(36):
        s = B2_s(Z36_d2[k], Zy, 3)
        if s:
            add_cubic(i, j, k, set_to_mask(s) & mask_deg3)

cubic_map = {k: v for k, v in cubic_map.items() if v}
print(f"Precomputed universal cubic tensor: {len(cubic_map)} nonzero (i,j,k) triples ({time.time()-t0:.2f}s)")

# Helper: compute directional derivative D_{A_0 P b P^{-1}} oddperm_5(M_0) truncated to deg <= 3!
# For concrete F_2 matrix P and basis mask b (linear in t):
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
        for c_idx in range(r):
            P[r][other_cols[c_idx]] = vals[f"l{r}{c_idx}"]
    for r in range(kstar, 4):
        P[r][kstar] = vals[f"c{r}"]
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
                if t == -1:
                    for m in cur:
                        if m in nxt: nxt.remove(m)
                        else: nxt.add(m)
                else:
                    for m in cur:
                        mm = tuple(sorted(m + (t,)))
                        if mm in nxt: nxt.remove(mm)
                        else: nxt.add(mm)
            cur = nxt
            if not cur: break
        res ^= cur
    res.discard(())
    return res

def compute_dir_deriv_deg3(P, basis_list):
    """Returns list of deg<=3 bitmasks for D_{A0 P b P^{-1}} oddperm_5(M_0) for each b in basis_list."""
    Pinv = inv_gf2(P)
    AP = [[sum(A0[r][k]*P[k][c] for k in range(n)) % 2 for c in range(n)] for r in range(n)]
    # Precompute M_0[r][c] as set of monomials (deg <= 1: () or (e,))
    M0 = [[set() for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if A0[r][c]: M0[r][c].add(())
            for e_idx, (i, j) in enumerate(edges):
                if AP[r][i] & Pinv[j][c]: M0[r][c].add((e_idx,))
    # Precompute cofactors C0[r][c] = sum_{sigma odd, sigma(c)=r} prod_{k != c} M0[sigma(k)][k] truncated to deg <= 2!
    # WAIT A SECOND!! Since H(t) is purely deg 1, for D_H oddperm_5(M_0) truncated to deg <= 3,
    # we ONLY need C0[r][c] truncated to deg <= 2!!
    # And C0[r][c] is computed ONCE per point P!!
    C0 = [[set() for _ in range(n)] for _ in range(n)]
    for p in odd_perms:
        for c in range(n):
            cur = {()}
            for k in range(n):
                if k == c: continue
                cur = poly_mul_s(cur, M0[p[k]][k], 2)
                if not cur: break
            if cur:
                C0[p[c]][c] ^= cur
    # Now for each b in basis_list, H = AP * b(t) * Pinv is linear in t, and D_H = sum_{r, c} H[r][c] * C0[r][c]!
    out = []
    for c_mask in basis_list:
        # Collect b entries: list of (e, v, u) meaning t_e E_{v, u}
        # Contribution of t_e E_{v, u} to H[r][c] is t_e * AP[r][v] * Pinv[u][c]
        acc = set()
        for idx in range(150):
            if (c_mask >> idx) & 1:
                e = idx // num_pairs
                u, v = pairs_le[idx % num_pairs]
                # sum_{r, c} AP[r][v] * Pinv[u][c] * (e,) * C0[r][c]
                s_uv = set()
                for r in range(n):
                    if not AP[r][v]: continue
                    for c in range(n):
                        if Pinv[u][c] and C0[r][c]:
                            s_uv ^= C0[r][c]
                for m in s_uv:
                    mm = tuple(sorted(m + (e,)))
                    if mm in acc: acc.remove(mm)
                    else: acc.add(mm)
        out.append(set_to_mask(acc) & mask_deg3)
    return out

# Test all 4 surviving isolated points!
pts4 = [
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
]

# Precompute W_inv_masks projections of cubic_map: for each w_idx, list of (i, j, k)
w_cubic = [[] for _ in range(len(W_inv_masks))]
for key, mask in cubic_map.items():
    for wi, wm in enumerate(W_inv_masks):
        if (wm & mask).bit_count() & 1:
            w_cubic[wi].append(key)

quad_strs = []
for c in e2_cols:
    terms = [f"y{i}*y{j}" for (i, j), v in e2_dict.items() if (v >> c) & 1]
    quad_strs.append(" + ".join(terms))

for name, ks, vals in pts4:
    tp = time.time()
    P = build_P_point(ks, vals)
    ds = delta5_full_set(P)
    rem, y2_const = solve_L_full(ds)
    rhs = [(rem >> c) & 1 for c in e2_cols]
    Z_y2c = compute_Z(y2_const, 2)

    # Linear part of order pi^3 in y0..y35: B_2(P_0 Y_1, P_0 Y_2^const) + D_{A0 P Y_1 P^{-1}} oddperm_5(M_0)
    # Linear part in gauge g0..g9: D_{A0 P [U, G_1] P^{-1}} oddperm_5(M_0)
    dd_diag = compute_dir_deriv_deg3(P, diag36)
    dd_gauge = compute_dir_deriv_deg3(P, gauge10)
    lin_diag = []
    for i in range(36):
        b2c = set_to_mask(B2_s(Z36_d2[i], Z_y2c, 3)) & mask_deg3
        lin_diag.append(b2c ^ dd_diag[i])

    # Build msolve equations: 50 order-pi^2 + 140 order-pi^3 in 46 vars (y0..y35, g0..g9)!
    # Wait: even better! First eliminate the 10 linear gauge vars g0..g9 over F_2 from the 140 order-pi^3 eqs!
    # That leaves >= 130 pure equations in y0..y35 ONLY!!
    # Represent each of the 140 witness rows as (gauge_10bit_mask, linear_36bit_mask, cubic_set_of_triples)
    rows_pi3 = []
    for wi, wm in enumerate(W_inv_masks):
        gmask = 0
        for g in range(10):
            if (wm & dd_gauge[g]).bit_count() & 1:
                gmask |= (1 << g)
        lmask = 0
        for i in range(36):
            if (wm & lin_diag[i]).bit_count() & 1:
                lmask |= (1 << i)
        rows_pi3.append((gmask, lmask, set(w_cubic[wi])))

    # Gaussian elimination on gmask (10 bits) to keep ONLY gauge-free equations in y0..y35!
    piv_g = {}
    pure_pi3 = []
    for gm, lm, cs in rows_pi3:
        while gm:
            lsb = gm & -gm
            col = lsb.bit_length() - 1
            if col in piv_g:
                pgm, plm, pcs = piv_g[col]
                gm ^= pgm
                lm ^= plm
                cs ^= pcs
            else:
                piv_g[col] = (gm, lm, cs)
                break
        if gm == 0 and (lm != 0 or len(cs) > 0):
            pure_pi3.append((lm, cs))

    # Write msolve input in y0..y35!
    rvars = ", ".join(f"y{i}" for i in range(36))
    eqs = [f"{qs} + {rhs[idx_q]}" if rhs[idx_q] else qs for idx_q, qs in enumerate(quad_strs)]
    for lm, cs in pure_pi3:
        terms = [f"y{i}" for i in range(36) if (lm >> i) & 1]
        for (i, j, k) in cs:
            terms.append(f"y{i}*y{j}*y{k}")
        eqs.append(" + ".join(terms))

    ms_in = f"_pi3_{name}.ms"
    ms_out = f"_pi3_{name}.out"
    with open(ms_in, "w") as f:
        f.write(rvars + "\n2\n" + ",\n".join(eqs) + "\n")
    res = subprocess.run([MSOLVE, "-t", "2", "-g", "2", "-f", ms_in, "-o", ms_out], capture_output=True, text=True)
    with open(ms_out) as f:
        out_txt = f.read().strip()
    last_lines = [ln for ln in out_txt.splitlines() if not ln.startswith("#")]
    status = "KILLED [1]!" if (last_lines and last_lines[0].startswith("[1]")) else f"SURVIVED! {last_lines[:2]}"
    print(f"{name}: {len(pure_pi3)} gauge-free pi^3 eqs (rank gauge={len(piv_g)}) -> {status} ({time.time()-tp:.2f}s)")
