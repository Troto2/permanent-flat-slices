import subprocess, time
from itertools import combinations_with_replacement, permutations

# First let's inspect the 46 quadratic forms in the 35 active transverse variables
# AND evaluate Delta_5 mod im(L_eff) on the 23 isolated F_2-points!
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

# Build explicit clean 39-dim transverse basis using Theorem 3.2 (Proposition 3)!
# Wait: using our RREF basis is fine, or even cleaner: let's check sparsity of the 46 quadratic forms!
gauge_vecs = []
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
        gauge_vecs.append(c_mask)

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

piv_q = gf2_rref(gauge_vecs)
trans_basis = []
for kb in ker_all:
    v = kb
    for col in sorted(piv_q.keys()):
        if (v >> col) & 1:
            v ^= piv_q[col]
    if v != 0:
        trans_basis.append(v)
        lsb = v & -v
        piv_q[lsb.bit_length() - 1] = v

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

Zt = [compute_Z_deg2(t) for t in trans_basis]
active = [i for i in range(len(Zt)) if reduce_mod_L(e2_deg3(Zt[i])) != 0 or any(reduce_mod_L(B2_deg3(Zt[i], Zt[j])) != 0 for j in range(len(Zt)) if j != i)]
Za = [Zt[i] for i in active]
m_act = len(active)

# Build the 46 coordinate functionals on E_2 (pivot columns of piv_E2!)
e2_dict = {}
for i in range(m_act):
    v = reduce_mod_L(e2_deg3(Za[i]))
    if v: e2_dict[(i, i)] = v
    for j in range(i + 1, m_act):
        v = reduce_mod_L(B2_deg3(Za[i], Za[j]))
        if v: e2_dict[(i, j)] = v

piv_E2 = gf2_rref(list(e2_dict.values()))
e2_piv_cols = sorted(piv_E2.keys())
assert len(e2_piv_cols) == 46

# For each of the 46 pivot columns c, construct the exact quadratic form q_c(y_0..y_34)
# Wait: since piv_E2 is in RREF, for any vector v in span(E_2), its coordinate on piv_E2[c] is simply bit c of v!
quad_forms = []
for c in e2_piv_cols:
    terms = [pair for pair, v in e2_dict.items() if (v >> c) & 1]
    quad_forms.append(terms)

term_counts = sorted(len(qf) for qf in quad_forms)
print(f"46 quadratic forms term counts: min={term_counts[0]}, median={term_counts[23]}, max={term_counts[-1]}")
print("Smallest 15 quadratic form term counts:", term_counts[:15])
print("Check degrees of the 46 pivot monomials:", {d: sum(1 for c in e2_piv_cols if len(mons3[c]) == d) for d in [1,2,3]})

# Now check ALL 23 isolated F_2 points from C_3, C_2, C_1, C_0!
# Build P matrix for a cell point given kstar and dict of var values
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

def inv_gf2(M):
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] == 1)
        A[col], A[piv] = A[piv], A[col]
        for r in range(n):
            if r != col and A[r][col] == 1:
                A[r] = [A[r][k] ^ A[col][k] for k in range(2*n)]
    return [row[n:] for row in A]

A0 = [[0 if (r == c and r < 4) else 1 for c in range(n)] for r in range(n)]
odd_perms = [p for p in permutations(range(n)) if sum(1 for i in range(n) for j in range(i+1, n) if p[i] > p[j]) % 2 == 1]

def delta5_deg3_vec(P):
    Pinv = inv_gf2(P)
    # AP = A0 * P mod 2
    AP = [[sum(A0[r][k]*P[k][c] for k in range(n)) % 2 for c in range(n)] for r in range(n)]
    # B_e[r][c] = AP[r][i] * Pinv[j][c]
    Bs = []
    for (i, j) in edges:
        Bs.append([[AP[r][i] & Pinv[j][c] for c in range(n)] for r in range(n)])
    vec = 0
    for idx_m, m in enumerate(mons3):
        d = len(m)
        if d == 0:
            continue
        if len(set(m)) < d: # repeated var -> 0 mod 2!
            continue
        res = 0
        if d == 1:
            M1 = Bs[m[0]]
            for p in odd_perms:
                for c in range(n):
                    if all(A0[p[k]][k] == 1 for k in range(n) if k != c):
                        res ^= M1[p[c]][c]
        elif d == 2:
            M1, M2 = Bs[m[0]], Bs[m[1]]
            for p in odd_perms:
                for c1 in range(n):
                    for c2 in range(c1+1, n):
                        if all(A0[p[k]][k] == 1 for k in range(n) if k != c1 and k != c2):
                            res ^= (M1[p[c1]][c1] & M2[p[c2]][c2]) ^ (M2[p[c1]][c1] & M1[p[c2]][c2])
        elif d == 3:
            M1, M2, M3 = Bs[m[0]], Bs[m[1]], Bs[m[2]]
            for p in odd_perms:
                for c1 in range(n):
                    for c2 in range(c1+1, n):
                        for c3 in range(c2+1, n):
                            if all(A0[p[k]][k] == 1 for k in range(n) if k not in (c1, c2, c3)):
                                res ^= (M1[p[c1]][c1] & M2[p[c2]][c2] & M3[p[c3]][c3])
                                res ^= (M1[p[c1]][c1] & M3[p[c2]][c2] & M2[p[c3]][c3])
                                res ^= (M2[p[c1]][c1] & M1[p[c2]][c2] & M3[p[c3]][c3])
                                res ^= (M2[p[c1]][c1] & M3[p[c2]][c2] & M1[p[c3]][c3])
                                res ^= (M3[p[c1]][c1] & M1[p[c2]][c2] & M2[p[c3]][c3])
                                res ^= (M3[p[c1]][c1] & M2[p[c2]][c2] & M1[p[c3]][c3])
        if res:
            vec |= (1 << idx_m)
    return vec

# List the 23 isolated F_2 points from decomp_C{3,2,1,0}:
pts = [
    # C_3 (4 pts)
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C3_3", 3, dict(c3=0,l32=1,l31=0,l30=0,l21=0,l20=0,l10=1)),
    ("C3_4", 3, dict(c3=0,l32=0,l31=0,l30=0,l21=0,l20=0,l10=1)),
    # C_2 (6 pts)
    ("C2_1", 2, dict(c3=0,c2=1,l32=1,l31=1,l30=0,l21=0,l20=0,l10=0)),
    ("C2_2", 2, dict(c3=1,c2=0,l32=1,l31=0,l30=0,l21=1,l20=0,l10=0)),
    ("C2_3", 2, dict(c3=0,c2=1,l32=0,l31=1,l30=0,l21=0,l20=1,l10=0)),
    ("C2_4", 2, dict(c3=0,c2=0,l32=0,l31=1,l30=0,l21=0,l20=1,l10=0)),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    # C_1 (6 pts)
    ("C1_2", 1, dict(c3=0,c2=0,c1=0,l32=0,l31=1,l30=0,l21=0,l20=1,l10=0)),
    ("C1_3", 1, dict(c3=1,c2=1,c1=0,l32=1,l31=1,l30=0,l21=1,l20=0,l10=1)),
    ("C1_4", 1, dict(c3=1,c2=0,c1=1,l32=0,l31=1,l30=0,l21=1,l20=1,l10=0)),
    ("C1_5", 1, dict(c3=0,c2=0,c1=1,l32=0,l31=0,l30=0,l21=0,l20=1,l10=0)),
    ("C1_6", 1, dict(c3=0,c2=0,c1=1,l32=0,l31=0,l30=0,l21=1,l20=1,l10=0)),
    ("C1_11", 1, dict(c3=0,c2=1,c1=0,l32=0,l31=0,l30=0,l21=1,l20=0,l10=1)),
    # C_0 (7 pts)
    ("C0_1", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=0,l31=0,l30=1,l21=1,l20=1,l10=0)),
    ("C0_2", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C0_3", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=0,l31=0,l30=0,l21=0,l20=1,l10=0)),
    ("C0_4", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=1,l31=1,l30=1,l21=1,l20=1,l10=0)),
    ("C0_5", 0, dict(c3=0,c2=0,c1=0,c0=1,l32=0,l31=1,l30=0,l21=0,l20=0,l10=0)),
    ("C0_7", 0, dict(c3=0,c2=1,c1=0,c0=0,l32=0,l31=1,l30=1,l21=1,l20=0,l10=1)),
    ("C0_8", 0, dict(c3=0,c2=1,c1=0,c0=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=1)),
]

# Test solvability of the 46 quadratic equations in Singular for each of the 23 points!
ring_vars = ",".join(f"y{i}" for i in range(m_act))
q_strs = []
for qf in quad_forms:
    q_strs.append(" + ".join(f"y{i}*y{j}" for (i, j) in qf))

survivors = []
killed = []
for name, ks, vals in pts:
    P = build_P_point(ks, vals)
    dv = reduce_mod_L(delta5_deg3_vec(P))
    # Verify dv is in span(E_2)
    tmp = dv
    for col in sorted(piv_E2.keys()):
        if (tmp >> col) & 1:
            tmp ^= piv_E2[col]
    assert tmp == 0, f"{name} not in E_2!"
    rhs = [(dv >> col) & 1 for col in e2_piv_cols]
    # Build Singular script
    s_lines = [f"ring R = 2, ({ring_vars}), dp;", "ideal I = 0;"]
    for idx_q, qs in enumerate(q_strs):
        if rhs[idx_q] == 1:
            s_lines.append(f"I = I, ({qs} + 1);")
        else:
            s_lines.append(f"I = I, ({qs});")
    s_lines.append("ideal G = slimgb(I);")
    s_lines.append('printf("%s: G[1]=%s, dim=%s", "' + name + '", G[1], dim(G));')
    s_lines.append("quit;")
    with open("_tmp_pt.sing", "w") as f:
        f.write("\n".join(s_lines) + "\n")
    res = subprocess.run(["Singular", "-q", "_tmp_pt.sing"], capture_output=True, text=True)
    out = res.stdout.strip()
    if "G[1]=1," in out:
        killed.append(name)
    else:
        survivors.append((name, out))
    print(out)

print(f"\nSUMMARY OF 23 ISOLATED POINTS AT ORDER pi^2: KILLED = {len(killed)}, SURVIVORS = {len(survivors)}")
