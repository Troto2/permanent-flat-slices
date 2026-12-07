import time
from itertools import combinations_with_replacement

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
mon_idx = {m: i for i, m in enumerate(mons3)}
mons5 = gen_monomials(5)
mon5_idx = {m: i for i, m in enumerate(mons5)}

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

def gf2_rref(rows):
    pivots = {}
    for r in rows:
        v = r
        while v:
            lsb = v & -v
            col = lsb.bit_length() - 1
            if col in pivots:
                v ^= pivots[col]
            else:
                pivots[col] = v
                break
    piv_cols = sorted(pivots.keys(), reverse=True)
    for c in piv_cols:
        for c2 in piv_cols:
            if c2 < c and ((pivots[c2] >> c) & 1):
                pivots[c2] ^= pivots[c]
    return pivots

# Build explicit 49-dim kernel basis of L_eff AND identify the 10-dim gauge orbit [U, G]^<=!
# Gauge orbit: for each strictly lower-triangular E_{a,b} (a > b), [U, E_{a,b}] = U E_{a,b} - E_{a,b} U
# Wait: [U, G] for G in gl_5 has entries in M_5^<=:
# For each (a, b) with a > b (10 strictly lower-triangular matrices):
# ([U, E_{a,b}])_{r, c} = U_{r, a} delta_{b, c} + delta_{r, a} U_{b, c} (mod 2).
# Keep only entries with r >= c (i.e. PairLE (c, r))!
gauge_vecs = []
for a in range(n):
    for b in range(a): # a > b
        c_mask = 0
        # Term 1: U_{r, a} at (r, b), nonzero for r < a. Lower-triangular iff r >= b!
        for r in range(b, a):
            e = edge_idx[(r, a)]
            p_idx = pairs_le.index((b, r))
            c_mask ^= (1 << (e * num_pairs + p_idx))
        # Term 2: U_{b, c} at (a, c), nonzero for c > b. Lower-triangular iff a >= c!
        for c in range(b + 1, a + 1):
            e = edge_idx[(b, c)]
            p_idx = pairs_le.index((c, a))
            c_mask ^= (1 << (e * num_pairs + p_idx))
        gauge_vecs.append(c_mask)

# Check that all 10 gauge_vecs are in ker(L_eff) and linearly independent!
def eval_L_full(c_mask):
    vec = 0
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // num_pairs
            u, v = pairs_le[idx % num_pairs]
            for m in P_mat[u][v]:
                mm = tuple(sorted((e,) + m))
                vec ^= (1 << mon5_idx[mm])
    return vec

for gv in gauge_vecs:
    assert eval_L_full(gv) == 0
piv_gauge = gf2_rref(gauge_vecs)
print(f"Gauge orbit dim: {len(piv_gauge)} (expected 10)")

# Now build the 39-dim transverse kernel basis (complement to gauge_vecs inside ker(L_eff))
piv_full = {}
ker_all = []
for i, (e, (u, v_end)) in enumerate([(e, p) for e in range(num_edges) for p in pairs_le]):
    vec = 0
    for m in P_mat[u][v_end]:
        mm = tuple(sorted((e,) + m))
        vec ^= (1 << mon5_idx[mm])
    c = 1 << i
    while vec:
        lsb = vec & -vec
        col = lsb.bit_length() - 1
        if col in piv_full:
            pv, pc = piv_full[col]
            vec ^= pv
            c ^= pc
        else:
            piv_full[col] = (vec, c)
            break
    if vec == 0:
        ker_all.append(c)

# Quotient ker_all by piv_gauge
piv_q = dict(piv_gauge)
trans_basis = []
for kb in ker_all:
    v = kb
    for col in sorted(piv_q.keys()):
        if (v >> col) & 1:
            v ^= piv_q[col]
    if v != 0:
        trans_basis.append(v)
        # insert into piv_q
        lsb = v & -v
        col = lsb.bit_length() - 1
        piv_q[col] = v
print(f"Transverse kernel basis dim: {len(trans_basis)} (expected 39)")

# Compute Z = P Y_1 (deg <= 2) for each of the 39 transverse basis elements
def compute_Z_deg2(c_mask):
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
                if not Y[w][b]:
                    continue
                for mp in P_mat[a][w]:
                    if len(mp) > 1:
                        continue
                    for e in Y[w][b]:
                        mm = tuple(sorted(mp + (e,)))
                        if mm in acc:
                            acc.remove(mm)
                        else:
                            acc.add(mm)
            Z[a][b] = acc
    return Z

def mul_sets_deg3(s1, s2):
    vec = 0
    for m1 in s1:
        for m2 in s2:
            if len(m1) + len(m2) <= 3:
                mm = tuple(sorted(m1 + m2))
                vec ^= (1 << mon_idx[mm])
    return vec

def e2_deg3(Z):
    vec = 0
    for a in range(n):
        for b in range(a + 1, n):
            vec ^= mul_sets_deg3(Z[a][a], Z[b][b])
            vec ^= mul_sets_deg3(Z[a][b], Z[b][a])
    return vec

def B2_deg3(Z1, Z2):
    vec = 0
    for a in range(n):
        for b in range(a + 1, n):
            vec ^= mul_sets_deg3(Z1[a][a], Z2[b][b])
            vec ^= mul_sets_deg3(Z2[a][a], Z1[b][b])
            vec ^= mul_sets_deg3(Z1[a][b], Z2[b][a])
            vec ^= mul_sets_deg3(Z2[a][b], Z1[b][a])
    return vec

L_rows = []
for e in range(num_edges):
    for (u, v) in pairs_le:
        vec = 0
        for m in P_mat[u][v]:
            if 1 + len(m) <= 3:
                mm = tuple(sorted((e,) + m))
                vec ^= (1 << mon_idx[mm])
        L_rows.append(vec)
piv_L = gf2_rref(L_rows + [1])

def reduce_mod_L(v):
    for col in sorted(piv_L.keys()):
        if (v >> col) & 1:
            v ^= piv_L[col]
    return v

# Check: do gauge_vecs contribute ANYTHING to e2_deg3 mod im(L_eff)?
Zg = [compute_Z_deg2(g) for g in gauge_vecs]
Zt = [compute_Z_deg2(t) for t in trans_basis]
gauge_e2_nz = sum(1 for z in Zg if reduce_mod_L(e2_deg3(z)) != 0)
gauge_b2_nz = sum(1 for i in range(len(Zg)) for j in range(len(Zt)) if reduce_mod_L(B2_deg3(Zg[i], Zt[j])) != 0)
print(f"Gauge e2 nonzero mod L: {gauge_e2_nz}, Gauge x Trans B2 nonzero mod L: {gauge_b2_nz}")

# Check which of the 39 transverse variables ACTUALLY appear in e_2(P Y_1) mod im(L_eff)!
active_vars = []
for i in range(len(Zt)):
    nz = (reduce_mod_L(e2_deg3(Zt[i])) != 0) or any(reduce_mod_L(B2_deg3(Zt[i], Zt[j])) != 0 for j in range(len(Zt)) if j != i)
    if nz:
        active_vars.append(i)
print(f"Active transverse variables in e_2(P Y_1) mod im(L_eff): {len(active_vars)} / 39")

# Also check degree-2 part vs degree-3 part of e_2(P Y_1) mod im(L_eff)!
deg2_mask = sum(1 << i for i, m in enumerate(mons3) if len(m) == 2)
deg3_mask = sum(1 << i for i, m in enumerate(mons3) if len(m) == 3)
e2_t_vecs = []
for i in range(len(Zt)):
    v = reduce_mod_L(e2_deg3(Zt[i]))
    if v: e2_t_vecs.append(v)
    for j in range(i + 1, len(Zt)):
        v = reduce_mod_L(B2_deg3(Zt[i], Zt[j]))
        if v: e2_t_vecs.append(v)
piv_e2_t = gf2_rref(e2_t_vecs)
print(f"Span of e_2(P Y_1_trans) mod im(L_eff) in deg <= 3: {len(piv_e2_t)}")

# Check how many of the 46 span dimensions are pure squares (e_2(Zt[i])) vs cross-terms (B_2)!
sq_vecs = [reduce_mod_L(e2_deg3(z)) for z in Zt]
piv_sq = gf2_rref(sq_vecs)
print(f"  of which diagonal squares e_2(b_i) span: {len(piv_sq)}")
# Check if B2_deg3(Zt[i], Zt[j]) is EVER nonzero for i != j!
b2_vecs = [reduce_mod_L(B2_deg3(Zt[i], Zt[j])) for i in range(len(Zt)) for j in range(i+1, len(Zt))]
piv_b2 = gf2_rref(b2_vecs)
print(f"  of which cross-terms B_2(b_i, b_j) span: {len(piv_b2)}")
