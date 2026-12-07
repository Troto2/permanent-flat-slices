import subprocess, time
from itertools import permutations

# Let's first inspect the EXACT Delta_5(P) mod im(L_eff) for C3_1, C3_2, C2_5, C2_6, C2_comp7, and C1_comp1!
# Wait: earlier we saw C3_1, C3_2, C2_5, C2_6 ALL have nz_rhs = 2 or 3!
# Let's print the EXACT polynomials Delta_5(P) mod im(L_eff) on C3_1, C3_2, C2_5, C2_6,
# AND compute the EXACT order-pi^3 equation using ALL 49 kernel variables of Y_1 (including the 10 gauge vars!)
# projected onto W_inv = (im(L_eff) + E_2^full)^perp!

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

# Use Proposition 3's EXPLICIT 49-dim basis of ker(L_eff) (characteristic-free! Super sparse!)
# Wait: let's build the exact 49-dim basis of ker(L_eff) by RREF (already verified dim = 49)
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

L_sets = []
L_masks = []
for e in range(num_edges):
    for (u, v_end) in pairs_le:
        s = set(tuple(sorted((e,) + m)) for m in P_mat[u][v_end])
        L_sets.append(s)
        L_masks.append(set_to_mask(s))

# Find exact 49-dim kernel AND a right-inverse of L_eff (for computing Y_2^part!)
piv_L = {} # col -> (img_mask, input_mask)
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
assert len(ker49) == 49
assert len(piv_L) == 101

# Back-substitute piv_L to RREF (tracking input_mask too!)
for c in sorted(piv_L.keys(), reverse=True):
    pv, pc = piv_L[c]
    for c2 in list(piv_L.keys()):
        if c2 < c and ((piv_L[c2][0] >> c) & 1):
            v2, k2 = piv_L[c2]
            piv_L[c2] = (v2 ^ pv, k2 ^ pc)

def solve_L(s):
    """Given poly set s, returns (rem_mask, Y2_part_mask) such that L_eff(Y2_part) + s = rem."""
    v = set_to_mask(s)
    y = 0
    for col in sorted(piv_L.keys()):
        if (v >> col) & 1:
            pv, pc = piv_L[col]
            v ^= pv
            y ^= pc
    return v, y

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

# Check how sparse the 49 kernel elements are and inspect what Delta_5(P) looks like on C3_2!
from check_full_deg_e2 import build_P_point, delta5_full_set

for name, ks, vals in [
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
]:
    P = build_P_point(ks, vals)
    ds = delta5_full_set(P)
    rem, y2p = solve_L(ds)
    id_to_mon = {v: k for k, v in mon_to_id.items()}
    rem_mons = [id_to_mon[c] for c in range(len(mon_to_id)) if (rem >> c) & 1]
    print(f"{name}: Delta5 = {sorted([tuple(edges[e] for e in m) for m in ds])}")
    print(f"      rem mod L_eff ({len(rem_mons)} mons): {[tuple(edges[e] for e in m) for m in rem_mons]}")
