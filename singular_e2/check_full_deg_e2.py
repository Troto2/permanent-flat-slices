from itertools import permutations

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

# Compute exact full-degree Delta_5(A0, P) over F_2 (all 1024 subsets of edges -> wait, deg <= 5 multilinear!)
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

# Fast full oddperm_5(A0 + sum t_e B_e) as set of multilinear monomials (tuples of edge indices)
# Wait: for a concrete F_2 matrix P, each entry M[r][c] is a linear poly in t_0..t_9 (a 11-bit mask: bit 10 = const A0[r][c], bit e = B_e[r][c])!
# Multiplying 5 linear polys over F_2 for 60 odd perms is SUPER FAST!
def delta5_full_set(P):
    Pinv = inv_gf2(P)
    AP = [[sum(A0[r][k]*P[k][c] for k in range(n)) % 2 for c in range(n)] for r in range(n)]
    # M_terms[r][c] = list of edge indices (or -1 for constant 1)
    M_terms = [[[] for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if A0[r][c]:
                M_terms[r][c].append(-1)
            for e_idx, (i, j) in enumerate(edges):
                if AP[r][i] & Pinv[j][c]:
                    M_terms[r][c].append(e_idx)
    res = set()
    for p in odd_perms:
        # product of M_terms[p[c]][c] for c = 0..4
        # accumulate dict/set of tuples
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
            if not cur:
                break
        res ^= cur
    res.discard(()) # subtract oddperm(A0)
    return res

# Build full-degree span of im(L_eff) + E_2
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

L_masks = []
for e in range(num_edges):
    for (u, v_end) in pairs_le:
        s = set(tuple(sorted((e,) + m)) for m in P_mat[u][v_end])
        L_masks.append(set_to_mask(s))

piv_full = {}
ker_all = []
for i, vec in enumerate(L_masks):
    v = vec
    c = 1 << i
    while v:
        lsb = v & -v
        col = lsb.bit_length() - 1
        if col in piv_full:
            pv, pc = piv_full[col]
            v ^= pv
            c ^= pc
        else:
            piv_full[col] = (v, c)
            break
    if v == 0:
        ker_all.append(c)

def poly_mul(s1, s2):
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
            acc ^= poly_mul(Z[a][a], Z[b][b])
            acc ^= poly_mul(Z[a][b], Z[b][a])
    return acc

def B2_full(Z1, Z2):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul(Z1[a][a], Z2[b][b])
            acc ^= poly_mul(Z2[a][a], Z1[b][b])
            acc ^= poly_mul(Z1[a][b], Z2[b][a])
            acc ^= poly_mul(Z2[a][b], Z1[b][a])
    return acc

Zfull = [compute_Z_full(t) for t in ker_all]
all_span = list(L_masks)
for i in range(len(Zfull)):
    all_span.append(set_to_mask(e2_full(Zfull[i])))
    for j in range(i + 1, len(Zfull)):
        all_span.append(set_to_mask(B2_full(Zfull[i], Zfull[j])))
piv_span = rref_masks(all_span)

def in_span(s):
    # Check if every monomial in s is even in mon_to_id, and reduces to 0 mod piv_span
    v = 0
    for m in s:
        if m not in mon_to_id:
            return False, f"unseen_mon_deg{len(m)}"
        v ^= (1 << mon_to_id[m])
    for col in sorted(piv_span.keys()):
        if (v >> col) & 1:
            v ^= piv_span[col]
    return (v == 0), ("OK" if v == 0 else "nonzero_rem")

pts = [
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C3_3", 3, dict(c3=0,l32=1,l31=0,l30=0,l21=0,l20=0,l10=1)),
    ("C3_4", 3, dict(c3=0,l32=0,l31=0,l30=0,l21=0,l20=0,l10=1)),
    ("C2_1", 2, dict(c3=0,c2=1,l32=1,l31=1,l30=0,l21=0,l20=0,l10=0)),
    ("C2_2", 2, dict(c3=1,c2=0,l32=1,l31=0,l30=0,l21=1,l20=0,l10=0)),
    ("C2_3", 2, dict(c3=0,c2=1,l32=0,l31=1,l30=0,l21=0,l20=1,l10=0)),
    ("C2_4", 2, dict(c3=0,c2=0,l32=0,l31=1,l30=0,l21=0,l20=1,l10=0)),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C1_2", 1, dict(c3=0,c2=0,c1=0,l32=0,l31=1,l30=0,l21=0,l20=1,l10=0)),
    ("C1_3", 1, dict(c3=1,c2=1,c1=0,l32=1,l31=1,l30=0,l21=1,l20=0,l10=1)),
    ("C1_4", 1, dict(c3=1,c2=0,c1=1,l32=0,l31=1,l30=0,l21=1,l20=1,l10=0)),
    ("C1_5", 1, dict(c3=0,c2=0,c1=1,l32=0,l31=0,l30=0,l21=0,l20=1,l10=0)),
    ("C1_6", 1, dict(c3=0,c2=0,c1=1,l32=0,l31=0,l30=0,l21=1,l20=1,l10=0)),
    ("C1_11", 1, dict(c3=0,c2=1,c1=0,l32=0,l31=0,l30=0,l21=1,l20=0,l10=1)),
    ("C0_1", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=0,l31=0,l30=1,l21=1,l20=1,l10=0)),
    ("C0_2", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C0_3", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=0,l31=0,l30=0,l21=0,l20=1,l10=0)),
    ("C0_4", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=1,l31=1,l30=1,l21=1,l20=1,l10=0)),
    ("C0_5", 0, dict(c3=0,c2=0,c1=0,c0=1,l32=0,l31=1,l30=0,l21=0,l20=0,l10=0)),
    ("C0_7", 0, dict(c3=0,c2=1,c1=0,c0=0,l32=0,l31=1,l30=1,l21=1,l20=0,l10=1)),
    ("C0_8", 0, dict(c3=0,c2=1,c1=0,c0=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=1)),
]

ok_cnt = 0
for name, ks, vals in pts:
    P = build_P_point(ks, vals)
    ds = delta5_full_set(P)
    degs = sorted(set(len(m) for m in ds))
    ok, msg = in_span(ds)
    if ok: ok_cnt += 1
    print(f"{name:6s}: |Delta5|={len(ds):3d}, degs={degs}, in_span={ok} ({msg})")
print(f"\nFULL-DEGREE ORDER-pi^2 SURVIVORS AMONG 23 POINTS: {ok_cnt} / 23")
