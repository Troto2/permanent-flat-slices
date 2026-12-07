# Exact verification of the F_4 candidate solution on C3_1:
#   a0 = a1 = a2 = 1, a3 = w (w^2 + w + 1 = 0), y33 = 0, y34 = 0, y35 = w, all other y_i = 0!
# Check:
#   (1) Exact order-pi^2 over F_4[t] (ALL degrees!) -> find exact Y_2^part over F_4!
#   (2) Exact order-pi^3 over F_4[t] (ALL degrees 1..10!):
#       Does there exist (G_1 in F_4^10, Y_2^hom in ker(L_eff) over F_4, gamma in F_4, Y_3 in M_5^<= over F_4)
#       such that the FULL-DEGREE order-pi^3 equation vanishes IDENTICALLY?!
# Notice: for FIXED Y_1 over F_4, ALL unknowns at order pi^3 (G_1, Y_2^hom, gamma, Y_3) appear **PURELY LINEARLY**!!
# So this is a 0.1-second EXACT linear algebra check over F_4!!

from itertools import permutations

n = 5
edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
edge_idx = {e: idx for idx, e in enumerate(edges)}
num_edges = len(edges)
pairs_le = [(u, v) for u in range(n) for v in range(u, n)]
num_pairs = len(pairs_le)

# F_4 arithmetic (0, 1, 2=w, 3=w+1)
F4_MUL = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
F4_INV = [0, 1, 3, 2]

def p_add(a, b):
    res = dict(a)
    for m, c in b.items():
        nv = res.get(m, 0) ^ c
        if nv: res[m] = nv
        elif m in res: del res[m]
    return res

def p_mul(a, b):
    res = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            mm = tuple(sorted(m1 + m2))
            nv = res.get(mm, 0) ^ F4_MUL[c1][c2]
            if nv: res[mm] = nv
            elif mm in res: del res[mm]
    return res

def p_scale(a, s):
    if s == 0: return {}
    if s == 1: return dict(a)
    return {m: F4_MUL[c][s] for m, c in a.items()}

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

# Reconstruct exact diag36 and gauge10 over F_2 (identical to kill_pi3_msolve.py)
mon_to_id = {}
def get_id(m):
    if m not in mon_to_id: mon_to_id[m] = len(mon_to_id)
    return mon_to_id[m]
def set_to_mask(s):
    v = 0
    for m in s: v ^= (1 << get_id(m))
    return v

L_masks = []
for e in range(num_edges):
    for (u, v_end) in pairs_le:
        s = set(tuple(sorted((e,) + m)) for m in P_mat[u][v_end])
        L_masks.append(set_to_mask(s))

piv_L = {}
ker49 = []
for i, vec in enumerate(L_masks):
    v, c = vec, 1 << i
    while v:
        lsb = v & -v
        col = lsb.bit_length() - 1
        if col in piv_L:
            v ^= piv_L[col][0]; c ^= piv_L[col][1]
        else:
            piv_L[col] = (v, c); break
    if v == 0: ker49.append(c)

def rref_masks(rows):
    pivs = {}
    for r in rows:
        v = r
        while v:
            lsb = v & -v
            col = lsb.bit_length() - 1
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
        for r in range(b, a):
            cm ^= (1 << (edge_idx[(r, a)] * num_pairs + pairs_le.index((b, r))))
        for c in range(b + 1, a + 1):
            cm ^= (1 << (edge_idx[(b, c)] * num_pairs + pairs_le.index((c, a))))
        gauge10.append(cm)

piv_gt = rref_masks(gauge10)
trans39 = []
for kb in ker49:
    v = kb
    while v:
        lsb = v & -v
        col = lsb.bit_length() - 1
        if col in piv_gt: v ^= piv_gt[col]
        else: piv_gt[col] = v; trans39.append(kb); break
diag36 = [trans39[i] for i in range(39) if i not in (26, 34, 36)]

# Build Y_1 over F_4 for our explicit solution:
# y11=y12=y13=1, y14=w(2), y29=y30=y31=1, y32=w(2), y35=w(2)
y_vals = {11:1, 12:1, 13:1, 14:2, 29:1, 30:1, 31:1, 32:2, 35:2}

def mask_to_Y_f4(c_mask, coeff=1):
    Y = [[{} for _ in range(n)] for _ in range(n)]
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // num_pairs
            u, v = pairs_le[idx % num_pairs]
            Y[v][u] = p_add(Y[v][u], {(e,): coeff})
    return Y

def add_mat(A, B):
    return [[p_add(A[r][c], B[r][c]) for c in range(n)] for r in range(n)]

Y1 = [[{} for _ in range(n)] for _ in range(n)]
for yi, val in y_vals.items():
    Y1 = add_mat(Y1, mask_to_Y_f4(diag36[yi], val))

# Compute Z1 = P_0 * Y1 over F_4
def compute_Z_f4(Y):
    Z = [[{} for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            acc = {}
            for w in range(a, n):
                if not Y[w][b]: continue
                pw = {m: 1 for m in P_mat[a][w]}
                acc = p_add(acc, p_mul(pw, Y[w][b]))
            Z[a][b] = acc
    return Z

def e2_f4(Z):
    acc = {}
    for a in range(n):
        for b in range(a + 1, n):
            acc = p_add(acc, p_mul(Z[a][a], Z[b][b]))
            acc = p_add(acc, p_mul(Z[a][b], Z[b][a]))
    return acc

def B2_f4(Z1, Z2):
    acc = {}
    for a in range(n):
        for b in range(a + 1, n):
            acc = p_add(acc, p_mul(Z1[a][a], Z2[b][b]))
            acc = p_add(acc, p_mul(Z2[a][a], Z1[b][b]))
            acc = p_add(acc, p_mul(Z1[a][b], Z2[b][a]))
            acc = p_add(acc, p_mul(Z2[a][b], Z1[b][a]))
    return acc

def e3_f4(Z):
    # Full e_3(Z) = sum_{a<b<c} det_3(Z[{a,b,c},{a,b,c}]) over F_4 (char 2 so det=perm!)
    acc = {}
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                idx = [a, b, c]
                for p in permutations(range(3)):
                    prod = p_mul(p_mul(Z[idx[0]][idx[p[0]]], Z[idx[1]][idx[p[1]]]), Z[idx[2]][idx[p[2]]])
                    acc = p_add(acc, prod)
    return acc

Z1 = compute_Z_f4(Y1)
# Check tr(Z1) == 0
trZ1 = {}
for a in range(n): trZ1 = p_add(trZ1, Z1[a][a])
assert trZ1 == {}, f"tr(Z1) != 0!"
print("CHECK 1 PASSED: tr(P_0 Y_1) = 0 identically over F_4!")

# Compute Delta_5(C3_1) over F_4 (actually F_2!)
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

# C3_1 matrix P
P_C3_1 = [
    [1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [0, 1, 1, 0, 0],
    [1, 0, 0, 0, 1],
    [0, 0, 0, 1, 0],
]
Pinv = inv_gf2(P_C3_1)
AP = [[sum(A0[r][k]*P_C3_1[k][c] for k in range(n)) % 2 for c in range(n)] for r in range(n)]

# M0[r][c] over F_4
M0 = [[{} for _ in range(n)] for _ in range(n)]
for r in range(n):
    for c in range(n):
        if A0[r][c]: M0[r][c][()] = 1
        for e_idx, (i, j) in enumerate(edges):
            if AP[r][i] & Pinv[j][c]: M0[r][c][(e_idx,)] = 1

Delta5 = {}
for p in odd_perms:
    cur = {(): 1}
    for c in range(n):
        cur = p_mul(cur, M0[p[c]][c])
        if not cur: break
    Delta5 = p_add(Delta5, cur)
Delta5.pop((), None)

# Solve L_eff(Y2_part) = e2_f4(Z1) + Delta5 over F_4!
rhs2 = p_add(e2_f4(Z1), Delta5)
# Build L_eff linear system over F_4 (150 cols)
# Since L_eff has F_2 coefficients, we can solve separately for the 1-component and w-component of rhs2!
# Solve over F_2 for bit 0 and bit 1!
for c in sorted(piv_L.keys(), reverse=True):
    pv, pc = piv_L[c]
    for c2 in list(piv_L.keys()):
        if c2 < c and ((piv_L[c2][0] >> c) & 1):
            piv_L[c2] = (piv_L[c2][0] ^ pv, piv_L[c2][1] ^ pc)

def solve_L_f4(poly_f4):
    # split into bit 0 (1) and bit 1 (w)
    s0 = {m for m, c in poly_f4.items() if c & 1}
    s1 = {m for m, c in poly_f4.items() if c & 2}
    def solve_s(s):
        v = 0
        for m in s:
            if m not in mon_to_id: return None, None
            v ^= (1 << mon_to_id[m])
        y = 0
        for col in sorted(piv_L.keys()):
            if (v >> col) & 1:
                v ^= piv_L[col][0]; y ^= piv_L[col][1]
        return v, y
    r0, y0 = solve_s(s0)
    r1, y1 = solve_s(s1)
    assert r0 == 0 and r1 == 0, f"Order pi^2 NOT solvable! r0={r0}, r1={r1}"
    return add_mat(mask_to_Y_f4(y0, 1), mask_to_Y_f4(y1, 2))

Y2_part = solve_L_f4(rhs2)
print("CHECK 2 PASSED: Exact full-degree order-pi^2 solved identically over F_4!")

# Now compute FULL-DEGREE order-pi^3 target:
#   RHS3 = e3_f4(Z1) + B2_f4(Z1, compute_Z_f4(Y2_part)) + D_{AP * Y1 * Pinv} oddperm_5(M0)
# And check if RHS3 lies in the F_4-span of:
#   - im(L_eff) [150 generators]
#   - B2_f4(Z1, compute_Z_f4(ker49[i])) [49 generators for Y2_hom]
#   - D_{AP * gauge10[g] * Pinv} oddperm_5(M0) [10 generators for G_1]
#   - Delta5 [1 generator for gamma]

# Precompute cofactors C0[r][c] of oddperm_5(M0) in FULL degree!
C0 = [[{} for _ in range(n)] for _ in range(n)]
for p in odd_perms:
    for c in range(n):
        cur = {(): 1}
        for k in range(n):
            if k == c: continue
            cur = p_mul(cur, M0[p[k]][k])
            if not cur: break
        if cur:
            C0[p[c]][c] = p_add(C0[p[c]][c], cur)

def dir_deriv_f4(Y):
    # H = AP * Y * Pinv
    acc = {}
    for r in range(n):
        for c in range(n):
            if not C0[r][c]: continue
            h_rc = {}
            for v in range(n):
                if not AP[r][v]: continue
                for u in range(n):
                    if Pinv[u][c] and Y[v][u]:
                        h_rc = p_add(h_rc, Y[v][u])
            if h_rc:
                acc = p_add(acc, p_mul(h_rc, C0[r][c]))
    return acc

RHS3 = p_add(p_add(e3_f4(Z1), B2_f4(Z1, compute_Z_f4(Y2_part))), dir_deriv_f4(Y1))
print(f"RHS3 has {len(RHS3)} nonzero monomials (max deg = {max(len(m) for m in RHS3)})")

# Collect all linear generators over F_4!
gens_f4 = []
# 1) im(L_eff)
for e in range(num_edges):
    for (u, v_end) in pairs_le:
        gens_f4.append({tuple(sorted((e,) + m)): 1 for m in P_mat[u][v_end]})
# 2) B2_f4(Z1, Z(ker49[i]))
for kb in ker49:
    Zk = compute_Z_f4(mask_to_Y_f4(kb, 1))
    b2 = B2_f4(Z1, Zk)
    if b2: gens_f4.append(b2)
# 3) gauge10 dir deriv
for g in gauge10:
    dd = dir_deriv_f4(mask_to_Y_f4(g, 1))
    if dd: gens_f4.append(dd)
# 4) gamma * Delta5
gens_f4.append(Delta5)

# Gaussian elimination over F_4 to test if RHS3 is in span_{F_4}(gens_f4)!
all_mons = sorted(set(RHS3.keys()) | set(m for g in gens_f4 for m in g.keys()))
m_idx = {m: i for i, m in enumerate(all_mons)}

piv_f4 = {} # col -> dict {col: val in F_4}
def insert_f4(vec_dict):
    v = dict(vec_dict)
    while v:
        col = min(v.keys())
        val = v[col]
        if col in piv_f4:
            # v = v + val * piv_f4[col] (piv_f4[col][col] == 1)
            for k, pv in piv_f4[col].items():
                nv = v.get(k, 0) ^ F4_MUL[val][pv]
                if nv: v[k] = nv
                elif k in v: del v[k]
        else:
            inv = F4_INV[val]
            piv_f4[col] = {k: F4_MUL[inv][pv] for k, pv in v.items()}
            return True
    return False

for g in gens_f4:
    insert_f4({m_idx[m]: c for m, c in g.items()})

# Reduce RHS3 mod piv_f4
v = {m_idx[m]: c for m, c in RHS3.items()}
while v:
    col = min(v.keys())
    val = v[col]
    if col in piv_f4:
        for k, pv in piv_f4[col].items():
            nv = v.get(k, 0) ^ F4_MUL[val][pv]
            if nv: v[k] = nv
            elif k in v: del v[k]
    else:
        break

if not v:
    print("!!! MIND BLOWN: FULL-DEGREE ORDER-pi^3 SOLUTION EXISTS OVER F_4[sqrt(2)]/(4) AT C3_1 !!!")
else:
    rem_mons = [(all_mons[k], c) for k, c in sorted(v.items())]
    degs = sorted(set(len(m) for m, _ in rem_mons))
    print(f"OBSTRUCTED AT FULL-DEGREE ORDER-pi^3! Residual = {len(rem_mons)} monomials, degs = {degs}")
    print("First 5 residual monomials:", [([edges[e] for e in m], c) for m, c in rem_mons[:5]])
