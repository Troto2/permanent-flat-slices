import subprocess, time
from itertools import permutations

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

mon_to_id = {}
def get_id(m):
    if m not in mon_to_id:
        mon_to_id[m] = len(mon_to_id)
    return mon_to_id[m]

def set_to_mask(s):
    v = 0
    for m in s:
        v ^= (1 << get_id(m))
    return v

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
diag36 = [trans39[i] for i in range(39) if i not in (26, 34, 36)]

def poly_mul_s(s1, s2):
    res = set()
    for m1 in s1:
        for m2 in s2:
            mm = tuple(sorted(m1 + m2))
            if mm in res: res.remove(mm)
            else: res.add(mm)
    return res

def compute_Z(c_mask):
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
                    for e in Y[w][b]:
                        mm = tuple(sorted(mp + (e,)))
                        if mm in acc: acc.remove(mm)
                        else: acc.add(mm)
            Z[a][b] = acc
    return Z

def e2_s(Z):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z[a][a], Z[b][b])
            acc ^= poly_mul_s(Z[a][b], Z[b][a])
    return acc

def B2_s(Z1, Z2):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z1[a][a], Z2[b][b])
            acc ^= poly_mul_s(Z2[a][a], Z1[b][b])
            acc ^= poly_mul_s(Z1[a][b], Z2[b][a])
            acc ^= poly_mul_s(Z2[a][b], Z1[b][a])
    return acc

Z36 = [compute_Z(c) for c in diag36]
Z39 = [compute_Z(c) for c in trans39]

# Order-pi^2 eqs + Y2_quad
e2_dict = {}
Y2_quad = {}
for i in range(36):
    rem, y2p = solve_L_full(e2_s(Z36[i]))
    if rem: e2_dict[(i, i)] = rem
    if y2p: Y2_quad[(i, i)] = y2p
    for j in range(i + 1, 36):
        rem, y2p = solve_L_full(B2_s(Z36[i], Z36[j]))
        if rem: e2_dict[(i, j)] = rem
        if y2p: Y2_quad[(i, j)] = y2p

piv_E2 = rref_masks(list(e2_dict.values()))
e2_cols = sorted(piv_E2.keys())
Z_Y2q = {pair: compute_Z(cm) for pair, cm in Y2_quad.items()}

# Collect ALL deg >= 4 monomials in im(L_eff) + E_2^full + B_2(P_0 Y_1, P_0 Y_2^quad)
# Note: e_3(diag(Y_1)) is purely deg 3, so ZERO in deg >= 4!
all_bad_rows = list(L_masks)
for i in range(39):
    all_bad_rows.append(set_to_mask(e2_s(Z39[i])))
    for j in range(i + 1, 39):
        all_bad_rows.append(set_to_mask(B2_s(Z39[i], Z39[j])))
for (i, j), Zy in Z_Y2q.items():
    for k in range(36):
        s = B2_s(Z36[k], Zy)
        if s:
            all_bad_rows.append(set_to_mask(s))

id_to_mon = {v: k for k, v in mon_to_id.items()}
deg45_mask = sum(1 << idx for idx, m in id_to_mon.items() if len(m) >= 4)
piv_bad_45 = rref_masks([r & deg45_mask for r in all_bad_rows])
print(f"Total span of (im L_eff + E_2 + B_2^quad) in deg >= 4: {len(piv_bad_45)} dims ({time.time()-t0:.2f}s)")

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

def compute_dir_deriv_full(P, basis_list):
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
                cur = poly_mul_s(cur, M0[p[k]][k])
                if not cur: break
            if cur:
                C0[p[c]][c] ^= cur
    out = []
    for c_mask in basis_list:
        acc = set()
        for idx in range(150):
            if (c_mask >> idx) & 1:
                e = idx // num_pairs
                u, v = pairs_le[idx % num_pairs]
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
        out.append(acc)
    return out

pts4 = [
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
]

for name, ks, vals in pts4:
    tp = time.time()
    P = build_P_point(ks, vals)
    ds = delta5_full_set(P)
    rem, y2_const = solve_L_full(ds)
    rhs = [(rem >> c) & 1 for c in e2_cols]
    Z_y2c = compute_Z(y2_const)
    dd_diag = compute_dir_deriv_full(P, diag36)
    dd_gauge = compute_dir_deriv_full(P, gauge10)
    cols = []
    for g in range(10):
        s45 = {m for m in dd_gauge[g] if len(m) >= 4}
        v = set_to_mask(s45)
        for col in sorted(piv_bad_45.keys()):
            if (v >> col) & 1: v ^= piv_bad_45[col]
        cols.append(v)
    for i in range(36):
        s_tot = dd_diag[i] ^ B2_s(Z36[i], Z_y2c)
        s45 = {m for m in s_tot if len(m) >= 4}
        v = set_to_mask(s45)
        for col in sorted(piv_bad_45.keys()):
            if (v >> col) & 1: v ^= piv_bad_45[col]
        cols.append(v)
    all_bits = 0
    for v in cols: all_bits |= v
    eq_rows = []
    b = all_bits
    while b:
        lsb = b & -b
        bit = lsb.bit_length() - 1
        b ^= lsb
        gm = 0
        ym = 0
        for g in range(10):
            if (cols[g] >> bit) & 1: gm |= (1 << g)
        for i in range(36):
            if (cols[10 + i] >> bit) & 1: ym |= (1 << i)
        eq_rows.append((gm, ym))
    piv_g = {}
    pure_y_lin = []
    for gm, ym in eq_rows:
        while gm:
            lsb = gm & -gm
            col = lsb.bit_length() - 1
            if col in piv_g:
                gm ^= piv_g[col][0]
                ym ^= piv_g[col][1]
            else:
                piv_g[col] = (gm, ym)
                break
        if gm == 0 and ym != 0:
            pure_y_lin.append(ym)
    piv_lin = rref_masks(pure_y_lin)

    # NOW IMMEDIATELY TEST: DO THESE PURE LINEAR EQUATIONS + THE 21 ORDER-pi^2 QUADRATICS ALREADY KILL IT IN msolve (0.01s)?!
    # Substitute piv_lin into the 21 quadratics and run msolve!
    free_vars = [i for i in range(36) if i not in piv_lin]
    # Express each y_i as linear comb of free_vars
    sub_expr = {}
    for i in range(36):
        if i in piv_lin:
            row = piv_lin[i] ^ (1 << i)
            sub_expr[i] = [j for j in free_vars if (row >> j) & 1]
        else:
            sub_expr[i] = [i]

    # Build substituted 21 quadratics in free_vars!
    q_eqs = []
    for idx_q, c in enumerate(e2_cols):
        acc = set()
        if rhs[idx_q]: acc.add(())
        for (i, j), v in e2_dict.items():
            if (v >> c) & 1:
                for a in sub_expr[i]:
                    for b in sub_expr[j]:
                        mm = (a, b) if a <= b else (b, a)
                        if mm in acc: acc.remove(mm)
                        else: acc.add(mm)
        if not acc:
            continue
        if acc == {()}:
            q_eqs = ["1"]
            break
        terms = ["1" if m == () else f"y{m[0]}*y{m[1]}" for m in sorted(acc)]
        q_eqs.append(" + ".join(terms))

    if q_eqs == ["1"]:
        status = "INSTANTLY KILLED BY PURE LINEAR + pi^2 (0=1)!!"
    elif not free_vars:
        status = "ALL 36 VARS FORCED TO 0 -> CONTRADICTS e_2=1 -> KILLED!!"
    else:
        rvars = ", ".join(f"y{i}" for i in free_vars)
        with open(f"_fast_{name}.ms", "w") as f:
            f.write(rvars + "\n2\n" + ",\n".join(q_eqs) + "\n")
        subprocess.run([MSOLVE, "-t", "2", "-g", "2", "-f", f"_fast_{name}.ms", "-o", f"_fast_{name}.out"], capture_output=True)
        with open(f"_fast_{name}.out") as f:
            lines = [ln.strip() for ln in f if not ln.startswith("#") and ln.strip()]
        status = "KILLED [1] IN msolve!!" if (lines and lines[0].startswith("[1]")) else f"SURVIVED ({len(free_vars)} vars, {len(q_eqs)} eqs): {lines[:2]}"
    print(f"{name}: deg>=4 linear elim = {len(piv_lin)}/36 (gauge={len(piv_g)}, left={len(free_vars)} vars) -> {status} ({time.time()-tp:.2f}s)")
