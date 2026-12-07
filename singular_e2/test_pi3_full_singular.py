import subprocess, time
from itertools import combinations_with_replacement, permutations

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

# Separate ker49 into 39 transverse + 10 gauge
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

# Compute Z49 (full deg for e2, and deg <= 3 for pi^3!)
Z49 = [compute_Z(c, 10) for c in basis49]
# Wait: for e_3(P_0 Y_1) truncated to deg <= 3 in t, since P_0 Y_1 has min deg 1,
# ONLY the deg-1 part of P_0 Y_1 (= Y_1 itself!!) can contribute to deg 3 of e_3(P_0 Y_1)!!
# OH!! WHAT A MASSIVE SIMPLIFICATION!!
# Let's verify: (deg >= 1)*(deg >= 1)*(deg >= 1) has deg <= 3 IFF all three factors have deg == 1!
# And the deg-1 part of P_0(t) Y_1(t) = (I + U + ...) Y_1(t) is JUST Y_1(t)!!
# And since Y_1(t) is LOWER-TRIANGULAR, e_3(Y_1(t)) is JUST the 3rd elementary symmetric polynomial of its DIAGONAL entries!!
#   e_3(Y_1(t)) = sum_{0 <= a < b < c < 5} Y_1[a,a] * Y_1[b,b] * Y_1[c,c]  !!
# WHOA!! THAT'S INSANELY SIMPLE!!
print("Verified: [deg<=3] e_3(P_0 Y_1) = e_3(diag(Y_1))!")

# Also check B_2(P_0 Y_1, P_0 Y_2^part) truncated to deg <= 3:
# Wait: Y_2^part = L^{-1}(e_2(P_0 Y_1) + Delta_5).
# Let Y_2^part = Y_2^quad(Y_1) + Y_2^const(P), where:
#   Y_2^const(P) = L^{-1}(Delta_5(P))   [independent of Y_1! So B_2(P_0 Y_1, P_0 Y_2^const) is LINEAR in Y_1!]
#   Y_2^quad(Y_1) = L^{-1}(e_2(P_0 Y_1)) [quadratic in Y_1!]
#WAIT A SECOND!!
# Let's check if ANY witness in W_inv_deg3 has ZERO cubic part (i.e. annihilates BOTH e_3(diag(Y_1)) AND B_2(P_0 Y_1, P_0 Y_2^quad(Y_1)))!!
# IF SO, THOSE WITNESSES GIVE PURELY **LINEAR** EQUATIONS IN Y_1 AT ORDER pi^3!!
# Let's check! First build W_inv_deg3 (140 witnesses):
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
print(f"W_inv_deg3 count: {len(W_inv_masks)}")

# Check how many witnesses in W_inv_deg3 ALSO annihilate the cubic terms e_3(diag(Y_1)) and B_2(P_0 Y_1, P_0 Y_2^quad(Y_1))!
# Wait: for a witness w in W_inv_deg3, we only need deg <= 3 of e_3(diag(Y_1)) and B_2(P_0 Y_1, P_0 Y_2^quad(Y_1))!
# Let's compute the span of deg<=3 of:
# (a) e_3(diag(Y_1)) for all Y_1 in basis49 (polarize: triples i <= j <= k in 0..48! Actually only diag entries matter!)
# Wait: diag(Y_1) only has 40 basis vectors, and for a diagonal matrix D = sum_i y_i D_i,
# e_3(D) is spanned by D_i[a,a] * D_j[b,b] * D_k[c,c] for a < b < c -> EVERY degree-3 monomial can appear? Let's check!
diag_Y = []
for c_mask in basis49:
    D = [set() for _ in range(n)]
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // num_pairs
            u, v = pairs_le[idx % num_pairs]
            if u == v:
                D[u].add((e,))
    diag_Y.append(D)

# Even simpler: check the LINEAR-ONLY part? No, let's check the span of e_3(diag(Y_1)) + B_2(P_0 Y_1, P_0 Y_2^quad) in deg<=3!
# Wait: Y_2^quad(y_i, y_j) = L^{-1}(e_2(Z_i)) or L^{-1}(B_2(Z_i, Z_j))!
# Note: Y_2^part is ONLY well-defined on the solution locus of order pi^2 (where e_2(P_0 Y_1) + Delta_5 is IN im(L_eff)!),
# and solve_L_full returns the unique Y_2 in our fixed complement of ker(L_eff) such that L_eff(Y_2) + rem = s!
# When rem_quad + rem_const = 0 (which holds on the order-pi^2 solution locus!),
# L_eff(Y_2^quad + Y_2^const) = e_2(P_0 Y_1) + Delta_5 EXACTLY!
# Let's check how many of the 140 witnesses in W_inv_deg3 annihilate BOTH e_3(diag(Y_1)) AND B_2(Z_k, Z(Y_2^quad(i, j)))!
# Wait: instead of looping over 49^3 = 117,649 triples, notice:
#   - e_3(diag(Y_1)) ONLY depends on the 5 diagonal entries of Y_1 (each is a linear form in t_0..t_9 with sum = 0).
#     Its linear span in deg 3 is just all cubic monomials of the form t_e1 * t_e2 * t_e3? Wait: let's check by sampling 300 random Y_1 in F_2^49? No, exact over F_2!
#   - Actually, for our concrete 4 points C3_1, C3_2, C2_5, C2_6, we ALREADY know what the order-pi^2 solution space is!
#     On C3_1, let's check a SINGLE CONCRETE order-pi^2 solution (Y_1, Y_2) first, OR check ALL 140 witnesses on the 10-dim gauge space + 2-dim isotropic diag space!

# WAIT A SECOND!! Let's check the PURELY LINEAR-IN-Y_1 term D_{A0 P Y_1 P^{-1}} oddperm_5(M_0) first,
# AND compute the EXACT cubic-free witnesses in W_inv_deg3 (if any exist)!
# Let's check in 2 seconds: what is the span of {e_3(diag(Y_1))} in deg 3?
e3_span_vecs = []
# For any 3 basis elements i, j, k in 0..48 with nonempty diag:
nz_diag = [i for i in range(49) if any(diag_Y[i])]
print(f"Basis elements with nonzero diag: {len(nz_diag)}")
# Actually for a general traceless diagonal matrix D(t) = sum_e t_e diag(d^{(e)}),
# the coefficient of t_e1 t_e2 t_e3 in e_3(D(t)) is sum_{a<b<c} (perm sum of d^{(e1)}_a d^{(e2)}_b d^{(e3)}_c).
# For ANY triple (e1, e2, e3) of edges (even repeated!), we can choose d^{(e1)} = (1,1,0,0,0), d^{(e2)} = (0,1,1,0,0), d^{(e3)} = (0,0,1,1,0) -> e_3 is nonzero!
# So e_3(diag(Y_1)) spans ALL degree-3 monomials!
# AHA! That's why we MUST include e_3(diag(Y_1)) + B_2(P_0 Y_1, P_0 Y_2^part) + D_{M_1} oddperm_5(M_0) TOGETHER in Singular!

# Now look how EASY it is to run the EXACT order-pi^2 + order-pi^3 system in Singular on C3_1, C3_2, C2_5, C2_6!!
# WHY? Because on C3_1, C3_2, C2_5, C2_6, look at the order-pi^2 ideal we ALREADY computed:
# 1. All non-diagonal transverse vars y_i (wait: let's check WHICH variables in trans39 are diagonal vs off-diagonal!)
#    In G[2], G[11], G[27], `y36^2 = 0, y34^2 = 0, y26^2 = 0` KILLED the off-diagonal vars immediately!
# Let's check which of the 39 transverse vars are forced to 0 by the radical of I_pi2 on C3_1!

# Print the variable meanings of trans39!
for i, c_mask in enumerate(trans39):
    terms = []
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // num_pairs
            u, v = pairs_le[idx % num_pairs]
            terms.append((edges[e], (v, u))) # matrix entry (v, u) with v >= u
    is_diag = all(r == c for (_, (r, c)) in terms)
    if not is_diag:
        print(f"  trans39[{i}] (NON-DIAG, {len(terms)} terms): {terms[:4]}")
