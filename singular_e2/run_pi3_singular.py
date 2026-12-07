import subprocess, time
from itertools import combinations_with_replacement, permutations

# Directly generate a Singular script for order pi^2 + pi^3 on C3_1, C3_2, C2_5, C2_6!
# To keep it blazingly fast and 100% exact:
# We work in deg <= 3 of t (where W_inv has 140 witnesses, and im(L_eff) + E_2^full has exact deg<=3 projection).
# WAIT: Let's be 100% careful!
# For omega in W_inv = (im(L_eff) + E_2^full)^perp, we can pick a basis of W_inv supported ONLY on deg <= 3 monomials!
# Since dim(im(L_eff) + E_2^full) in deg<=3 is <= 151 (out of 286 deg<=3 monomials),
# there are at least 135 witnesses in (im(L_eff) + E_2^full)^perp supported ONLY on deg <= 3!
# Let's check exact count of deg<=3 witnesses in (im(L_eff) + E_2^full)^perp!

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
mon3_set = set(mons3)
mon3_idx = {m: i for i, m in enumerate(mons3)}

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

# Exact 49-dim kernel of L_eff + exact right-inverse of L_eff
mon_to_id = {m: i for i, m in enumerate(mons3)} # puts deg <= 3 FIRST (0..285)!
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

def poly_mul_s(s1, s2):
    res = set()
    for m1 in s1:
        for m2 in s2:
            mm = tuple(sorted(m1 + m2))
            if mm in res: res.remove(mm)
            else: res.add(mm)
    return res

def compute_Z_full(c_mask):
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

def e2_full(Z):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z[a][a], Z[b][b])
            acc ^= poly_mul_s(Z[a][b], Z[b][a])
    return acc

def B2_full(Z1, Z2):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z1[a][a], Z2[b][b])
            acc ^= poly_mul_s(Z2[a][a], Z1[b][b])
            acc ^= poly_mul_s(Z1[a][b], Z2[b][a])
            acc ^= poly_mul_s(Z2[a][b], Z1[b][a])
    return acc

# Separate ker49 cleanly into 10 gauge + 39 transverse!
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

piv_g = rref_masks(gauge10)
trans39 = []
piv_gt = dict(piv_g)
for kb in ker49:
    v = kb
    while v:
        lsb = v & -v
        col = lsb.bit_length() - 1
        if col in piv_gt:
            v ^= piv_gt[col]
        else:
            piv_gt[col] = v
            trans39.append(kb) # keep original sparse kb!
            break
assert len(trans39) == 39

# All 49 basis elements: y0..y38 = trans39, y39..y48 = gauge10
basis49 = trans39 + gauge10
Z49 = [compute_Z_full(c) for c in basis49]

# Build W_inv_deg3: witnesses supported ONLY on deg <= 3 (bits 0..285) that annihilate ALL of (im(L_eff) + E_2^full) truncated to deg <= 3?
# CAREFUL! A witness supported on deg <= 3 annihilates ALL of V := im(L_eff) + E_2^full
# iff it annihilates the PROJECTION of V onto deg <= 3!
# Let's compute the exact projection of (L_masks + E_2^full) onto bits 0..285!
mask_deg3 = (1 << len(mons3)) - 1
proj_rows = [1] # const ()
for m in L_masks:
    proj_rows.append(m & mask_deg3)
for i in range(39):
    proj_rows.append(set_to_mask(e2_full(Z49[i])) & mask_deg3)
    for j in range(i + 1, 39):
        proj_rows.append(set_to_mask(B2_full(Z49[i], Z49[j])) & mask_deg3)

piv_proj = rref_masks(proj_rows)
free_w = [c for c in range(len(mons3)) if c not in piv_proj]
print(f"Exact deg<=3 witnesses annihilating ALL of (im(L_eff) + E_2^full): {len(free_w)}")

# Build those witnesses as bitmasks on 0..285
W_inv_masks = []
for f in free_w:
    wm = 1 << f
    for p, row in piv_proj.items():
        if (row >> f) & 1:
            wm |= (1 << p)
    W_inv_masks.append(wm)

# Verify every witness annihilates ALL of L_masks and ALL of E_2^full!
for wm in W_inv_masks:
    for v in proj_rows:
        assert (wm & v).bit_count() % 2 == 0

# WAIT A SECOND!
# Look at the 3 terms of the order-pi^3 equation:
#   T1(Y_1) = e_3(P_0 Y_1)                           [cubic in Y_1, deg >= 3 in t -> ONLY deg 3 in t matters for W_inv_deg3!]
#   T2(Y_1) = B_2(P_0 Y_1, P_0 Y_2^part(Y_1, P))     [cubic + linear in Y_1, deg >= 2 in t]
#   T3(Y_1) = D_{A0 P Y_1 P^{-1}} oddperm_5(M_0)     [LINEAR in Y_1, deg 1..3 in t!]
# HOLD ON!!
# Look at DEGREE 1 and DEGREE 2 of W_inv_masks! Are ANY witnesses in W_inv_masks supported on deg <= 2?
# No, earlier we saw all 140 witnesses have max deg 3 (since im(L_eff) covers deg 1 & 2, so any witness uses deg 3).
# STILL, wait: for ANY witness w in W_inv_masks:
#   w(T1(Y_1)) is a CUBIC form in the 39 trans vars y0..y38 (since gauge vars have e_3 = 0? Wait: check!)
#   w(T2(Y_1)) is a CUBIC + LINEAR form in y0..y38 (since Y_2^part = L^{-1}(e_2(Y_1) + Delta_5)!)
#   w(T3(Y_1)) is a LINEAR form in ALL 49 vars y0..y48 (including the 10 gauge vars!)
#
# EVEN BETTER!! Before computing all 140 cubic forms on 49 vars,
# LET'S FIRST INSPECT THE ORDER-pi^2 SOLUTION SPACE FOR C3_1, C3_2, C2_5, C2_6 IN SINGULAR!
# Why? Because at order pi^2, many of the 39 variables are IMMEDIATELY forced to 0 or simple expressions!
# Let's print the exact order-pi^2 ideal G (and its minAssGTZ prime decomposition!) for C3_1, C3_2, C2_5, C2_6!

def solve_L_full(s):
    v = set_to_mask(s)
    y = 0
    for col in sorted(piv_L.keys()):
        if (v >> col) & 1:
            pv, pc = piv_L[col]
            v ^= pv
            y ^= pc
    return v, y

# Build the exact 50 full-degree order-pi^2 quadratic equations in y0..y38!
e2_dict = {}
for i in range(39):
    rem, _ = solve_L_full(e2_full(Z49[i]))
    if rem: e2_dict[(i, i)] = rem
    for j in range(i + 1, 39):
        rem, _ = solve_L_full(B2_full(Z49[i], Z49[j]))
        if rem: e2_dict[(i, j)] = rem

piv_E2 = rref_masks(list(e2_dict.values()))
e2_cols = sorted(piv_E2.keys())
print(f"Exact full-degree E_2 dim (39 trans vars): {len(e2_cols)}")

quad_strs = []
for c in e2_cols:
    terms = [f"y{i}*y{j}" for (i, j), v in e2_dict.items() if (v >> c) & 1]
    quad_strs.append(" + ".join(terms))

# Find which y0..y38 actually appear in quad_strs
used_y = sorted(set(i for (i, j) in e2_dict.keys() for i in (i, j)))
print(f"Active trans vars in full-deg E_2: {len(used_y)} / 39")

from check_full_deg_e2 import build_P_point, delta5_full_set

for name, ks, vals in [
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
]:
    P = build_P_point(ks, vals)
    ds = delta5_full_set(P)
    rem, _ = solve_L_full(ds)
    rhs = [(rem >> c) & 1 for c in e2_cols]
    rvars = ",".join(f"y{i}" for i in used_y)
    s_lines = ['LIB "primdec.lib";', f"ring R = 2, ({rvars}), dp;", "ideal I = 0;"]
    for idx_q, qs in enumerate(quad_strs):
        s_lines.append(f"I = I, ({qs} + {rhs[idx_q]});")
    s_lines.append("ideal G = slimgb(I);")
    s_lines.append(f'printf("{name}: ncols(G)=%s, dim=%s, G[1]=%s", ncols(G), dim(G), G[1]);')
    s_lines.append("if (dim(G) >= 0) { list L = minAssGTZ(G); printf('  minAss count = %s', size(L)); int ii; for (ii=1; ii<=size(L); ii++) { ideal Pr = std(L[ii]); printf('  Comp %s: dim=%s, gens=%s', ii, dim(Pr), ncols(Pr)); if (ncols(Pr) <= 40) { Pr; } } }")
    s_lines.append("quit;")
    with open(f"_pi2_decomp_{name}.sing", "w") as f:
        f.write("\n".join(s_lines) + "\n")
    res = subprocess.run(["Singular", "-q", f"_pi2_decomp_{name}.sing"], capture_output=True, text=True)
    # Filter out redefining warnings
    clean = [ln for ln in res.stdout.splitlines() if not ln.startswith("// ** redefining")]
    print("\n".join(clean))
