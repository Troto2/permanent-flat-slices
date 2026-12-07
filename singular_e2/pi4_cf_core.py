"""Core carry-free pi^4 (mod pi^5) obstruction engine for e = 2 over F_2_bar.

Mathematical basis (valid over ALL e=2 ramified rings R / (pi^5) with residue field F_2_bar,
i.e., 2 = pi^2 + u_1 pi^3 + u_2 pi^4 mod pi^5 for arbitrary u_1, u_2 in F_2_bar):

We expand M(t) = A_0 + A_0 P (U(t) + pi Y_1(t) + pi^2 Y_2(t) + pi^3 Y_3(t) + pi^4 Y_4(t)) P^{-1}
with P = P_0 + pi P_1 + pi^2 P_2 + ... (note: conjugation by P_0 + pi Q can be absorbed into
the gauge group + Y_k, and in addition any lift of P_0 mod 2 to P_0 + 2 Q_2 = P_0 + pi^2 Q_2
mod pi^4 perturbs M_0 by pi^2 * (A_0 Q_2 U P_0^{-1} + A_0 P_0 U P_0^{-1} Q_2 P_0^{-1})).

Let perm(M(t)) - det(M(t)) = 2 * oddperm(M(t)).
Since 2 = pi^2 (1 + u_1 pi + u_2 pi^2) mod pi^5:
  - Order pi^0: det(M_0) = 1.
  - Order pi^1: L_eff(Y_1) = 0  =>  Y_1 in ker(L_eff) = ker49 (39 transverse + 10 gauge;
    furthermore, pi^2-solvability forces Y_1's transverse part into diag36!).
  - Order pi^2: L_eff(Y_2) + e_2(Z_1) + Delta_5(P_0) = 0 (mod 2).
    Note: ALL monomials occurring in im(L_eff), e_2(diag36), B_2(diag36, diag36), and Delta_5(P_0)
    lie in a TINY subset `pi2_supp` (~228 of 3003 monomials of deg <= 5)!
  - Carry-free monomials `cf_mask`: the remaining ~2775 monomials of deg <= 5 that NEVER
    appear in ANY pi^2 term (for ANY Y_2, ANY Z_1 in diag36, and the given P_0)!
    On `cf_mask`:
      * Every pi^2-equation carry (`carry_2` from Witt addition at order pi^2 -> pi^4) is IDENTICALLY 0!
      * L_eff(Y_4) is IDENTICALLY 0!
      * B_2(Z_1, Z_3) for Z_3 in ker49? Wait: Z_3 can be ANY of the 150 Y_3 basis matrices (not just ker49),
        so we include ALL B_2(Z_1, 150 Y_3) in the bad space!
      * u_2 * Delta_5(P_0) is IDENTICALLY 0 on `cf_mask`!
      * What CAN appear at order pi^4 on `cf_mask`?
        1. Delta_5^(2)(P_0) = floor(oddperm^Z(M_0(P_0)) / 2) mod 2  [pure constant in Y!]
        2. u_1 * D^1(Y_1)  [order-pi^1 derivative of oddperm, shifted by u_1*pi^3 * pi = u_1*pi^4]
        3. D^1(Y_2)  [order-pi^2 derivative of oddperm, 150 basis matrices]
        4. D^1(Q_2)  [any lift P_0 -> P_0 + pi^2 Q_2, 25 basis matrices in M_5(F_2)]
        5. D^2(Y_1, Y_1)  [second directional derivative of oddperm on Y_1 in ker49 (incl. gauge!)]
        6. e_4(Z_1)  [4th elementary symmetric polynomial of Z_1]
        7. e_2(Z_2)  [2nd elementary symmetric polynomial of Z_2, for ALL 150 Y_2]
        8. B_2(Z_1, Z_3)  [for Z_1 in active subspace and ALL 150 Y_3]
        9. B_3(Z_1, Z_1, Z_2)  [cubic polarization of e_3, for Z_1 in active subspace and Z_2]
       10. Note: D^1(Q_1) at order pi^1 -> pi^3 (and its square D^2(Q_1, Q_1) at order pi^4) is
           already identical to gauge transformations of Y_1 (since P_0 + pi Q_1 = P_0(I + pi P_0^{-1} Q_1)
           only conjugates U(t) by I + pi R, which is an element of ker(L_eff) = ker49? Wait:
           we can ALSO include ALL 25 matrices Q_1 in M_5(F_2) explicitly if needed, or note that
           det(A_0 P (I+pi R) U (I+pi R)^{-1} P^{-1}) is invariant under R, while M_0 + pi [R, U]
           is a gauge-like perturbation of Y_1 in ker49!).
       11. Wait: what about u_1 * (pi^3-equation carry)? Since 2 = pi^2 + u_1 pi^3 + u_2 pi^4,
           in oddperm(M), the pi^4 coefficient of 2*oddperm(M) is:
           [pi^2] oddperm(M) + u_1 * [pi^1] oddperm(M) + u_2 * [pi^0] oddperm(M),
           PLUS the carry from 2 * ([pi^0] oddperm^Z(M_0)) = 2 * (Delta_5(P_0) + 2 Delta_5^(2)(P_0))
           = pi^2 Delta_5 + u_1 pi^3 Delta_5 + u_2 pi^4 Delta_5 + pi^4 Delta_5^(2)(P_0) (mod pi^5)!
           Wait: what about carries from det(M) itself?
           det(M_0 + pi M_1 + pi^2 M_2 + ...) has NO factor of 2, so in a ring where 2 = pi^2 + ...,
           a sign (-1) = 1 - 2 = 1 - pi^2 - u_1 pi^3 - u_2 pi^4, and any sum of two equal terms
           x + x = 2x = pi^2 x + u_1 pi^3 x + u_2 pi^4 x!
           Specifically, in det(M) = det(A_0) det(I + U + pi Y_1 + ...):
           det(M) = det(A_0) * (1 + e_1(Z) + e_2(Z) + e_3(Z) + e_4(Z) + e_5(Z))
           where Z = (I+U)^{-1} (pi Y_1 + pi^2 Y_2 + pi^3 Y_3 + pi^4 Y_4).
           Wait: det(A_0) = -3 = 1 - 4 = 1 - pi^4 (mod pi^5) over Z, so det(A_0) * 1 = 1 - pi^4 (const, deg 0!).
           And inside e_k(Z), the ONLY carries from order pi^2 -> pi^4 come from terms that appear
           in the pi^2 equation (which is 0 on `cf_mask`)!
           Let's verify this bit-for-bit against 120-perm brute force on Z[sqrt(2)]/(pi^5)!
"""
import time
from itertools import combinations_with_replacement, permutations

n = 5
edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
edge_idx = {e: idx for idx, e in enumerate(edges)}
num_edges = len(edges)
pairs_le = [(u, v) for u in range(n) for v in range(u, n)]
num_pairs = len(pairs_le)

mons5 = [()]
for d in range(1, 6):
    mons5.extend(combinations_with_replacement(range(num_edges), d))
mon_to_id = {m: i for i, m in enumerate(mons5)}
NUM_MONS = len(mons5)  # 3003

def set_to_mask(s):
    v = 0
    for m in s:
        idx = mon_to_id.get(m)
        if idx is not None:
            v ^= (1 << idx)
    return v

P_mat = [[[] for _ in range(n)] for _ in range(n)]
for u in range(n):
    P_mat[u][u] = [()]
for r in range(1, n):
    for u in range(n):
        for v in range(u + r, n):
            def _paths(curr, target, steps):
                if steps == 1:
                    return [(edge_idx[(curr, target)],)]
                res = []
                for nxt in range(curr + 1, target - steps + 2):
                    e = edge_idx[(curr, nxt)]
                    for rest in _paths(nxt, target, steps - 1):
                        res.append((e,) + rest)
                return res
            P_mat[u][v].extend([tuple(sorted(p)) for p in _paths(u, v, r)])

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

def red_piv(pivs, mask):
    v = mask
    for col in sorted(pivs.keys()):
        if (v >> col) & 1:
            v ^= pivs[col]
    return v

L_masks = [
    set_to_mask(set(tuple(sorted((e,) + m)) for m in P_mat[u][v_end]))
    for e in range(num_edges) for (u, v_end) in pairs_le
]

piv_L, ker49 = {}, []
for i, vec in enumerate(L_masks):
    v, c = vec, 1 << i
    while v:
        lsb = v & -v
        col = lsb.bit_length() - 1
        if col in piv_L:
            v ^= piv_L[col][0]; c ^= piv_L[col][1]
        else:
            piv_L[col] = (v, c); break
    if v == 0:
        ker49.append(c)
for c in sorted(piv_L.keys(), reverse=True):
    pv, pc = piv_L[c]
    for c2 in list(piv_L.keys()):
        if c2 < c and ((piv_L[c2][0] >> c) & 1):
            piv_L[c2] = (piv_L[c2][0] ^ pv, piv_L[c2][1] ^ pc)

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
        if col in piv_gt:
            v ^= piv_gt[col]
        else:
            piv_gt[col] = v; trans39.append(kb); break
diag36 = [trans39[i] for i in range(39) if i not in (26, 34, 36)]

def poly_mul_s(s1, s2, max_deg=5):
    res = set()
    for m1 in s1:
        l1 = len(m1)
        for m2 in s2:
            if l1 + len(m2) <= max_deg:
                mm = tuple(sorted(m1 + m2))
                if mm in res:
                    res.remove(mm)
                else:
                    res.add(mm)
    return res

def compute_Z(c_mask, max_deg=5):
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
                    if len(mp) + 1 > max_deg:
                        continue
                    for e in Y[w][b]:
                        mm = tuple(sorted(mp + (e,)))
                        if mm in acc:
                            acc.remove(mm)
                        else:
                            acc.add(mm)
            Z[a][b] = acc
    return Z

def e2_s(Z, max_deg=5):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z[a][a], Z[b][b], max_deg)
            acc ^= poly_mul_s(Z[a][b], Z[b][a], max_deg)
    return acc

def B2_s(Z1, Z2, max_deg=5):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z1[a][a], Z2[b][b], max_deg)
            acc ^= poly_mul_s(Z2[a][a], Z1[b][b], max_deg)
            acc ^= poly_mul_s(Z1[a][b], Z2[b][a], max_deg)
            acc ^= poly_mul_s(Z2[a][b], Z1[b][a], max_deg)
    return acc

def e4_s(Z, max_deg=5):
    # Sum of 4x4 principal minors of Z over F_2 (in char 2, det = perm!)
    acc = set()
    for skip in range(n):
        idxs = [i for i in range(n) if i != skip]
        for p in permutations(idxs):
            cur = {()}
            for r, c in zip(idxs, p):
                if not Z[r][c]:
                    cur = set(); break
                cur = poly_mul_s(cur, Z[r][c], max_deg)
                if not cur:
                    break
            acc ^= cur
    return acc

def B3_s(Z1, Z2, Z3, max_deg=5):
    # Trilinear part of e_3(x1 Z1 + x2 Z2 + x3 Z3) in char 2:
    # For each 3-subset {a,b,c}, sum over perms p of {a,b,c} and perms q of (1,2,3) of Z_{q0}[a,p0] Z_{q1}[b,p1] Z_{q2}[c,p2]
    # Note: for Z1 = Z2 (which is B3(Z1, Z1, Z3)), in char 2, Z1[a,p0]Z1[b,p1]Z3[c,p2] + ...
    # Here we compute the coefficient of x1*x2*x3 in e_3(x1 Z1 + x2 Z2 + x3 Z3) (if Z1!=Z2),
    # or coefficient of x1^2*x3 in e_3(x1 Z1 + x3 Z3) if Z1 is Z2!
    # Wait: let's implement coeff of x^2 * y in e_3(x Z_a + y Z_b) directly as B3_quad(Z_a, Z_b),
    # and coeff of x*y*z in e_3(x Z1 + y Z2 + z Z3) as B3_tri(Z1, Z2, Z3)!
    Zs = [Z1, Z2, Z3]
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                tri = (a, b, c)
                for p in permutations(tri):
                    # 6 assignments of (Z1,Z2,Z3) to rows (a,b,c)
                    for q in permutations((0, 1, 2)):
                        s0 = Zs[q[0]][a][p[0]]
                        if not s0: continue
                        s1 = Zs[q[1]][b][p[1]]
                        if not s1: continue
                        s2 = Zs[q[2]][c][p[2]]
                        if not s2: continue
                        acc ^= poly_mul_s(poly_mul_s(s0, s1, max_deg), s2, max_deg)
    return acc

def B3_quad(Za, Zb, max_deg=5):
    # Coefficient of x^2 * y in e_3(x Za + y Zb) over F_2
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                tri = (a, b, c)
                for p in permutations(tri):
                    # 3 choices for which row gets Zb (other two get Za)
                    for yrow in range(3):
                        s0 = (Zb if yrow == 0 else Za)[a][p[0]]
                        if not s0: continue
                        s1 = (Zb if yrow == 1 else Za)[b][p[1]]
                        if not s1: continue
                        s2 = (Zb if yrow == 2 else Za)[c][p[2]]
                        if not s2: continue
                        acc ^= poly_mul_s(poly_mul_s(s0, s1, max_deg), s2, max_deg)
    return acc

# Precompute Z for all 150 basis elements, diag36, ker49
Z150 = [compute_Z(1 << i, 5) for i in range(150)]
Zd36 = [compute_Z(c, 5) for c in diag36]
Zker49 = [compute_Z(c, 5) for c in ker49]

# Universal pi^2 support mask (ALL monomials appearing in im(L_eff), e2(diag36), B2(diag36, diag36))
pi2_univ_mask = 1  # include constant monomial ()
for m in L_masks:
    pi2_univ_mask |= m
for i in range(36):
    pi2_univ_mask |= set_to_mask(e2_s(Zd36[i], 5))
    for j in range(i + 1, 36):
        pi2_univ_mask |= set_to_mask(B2_s(Zd36[i], Zd36[j], 5))

ALL_MASK = (1 << NUM_MONS) - 1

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

def oddperm_Z_and_derivs(P):
    """For a 0-1 matrix P (det P = 1 mod 2), compute:
       - delta5_mask: oddperm^Z(M0) mod 2 (excluding const)
       - delta5_2_mask: floor(oddperm^Z(M0)/2) mod 2 (excluding const)
       - C0: first cofactor table of oddperm(M0) mod 2
       - C0_2: second cofactor table of oddperm(M0) mod 2: dict (r1,c1,r2,c2) -> set of mons (deg<=3)
       - AP, Pinv (mod 2)
    """
    Pinv = inv_gf2(P)
    AP = [[sum(A0[r][k]*P[k][c] for k in range(n)) % 2 for c in range(n)] for r in range(n)]
    M0 = [[set() for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if A0[r][c]:
                M0[r][c].add(())
            for e_idx, (i, j) in enumerate(edges):
                if AP[r][i] & Pinv[j][c]:
                    M0[r][c].add((e_idx,))

    # Exact integer oddperm(M0) (only need mod 4!)
    odd_mod4 = {}
    C0 = [[set() for _ in range(n)] for _ in range(n)]
    C0_2 = {}
    for p in odd_perms:
        # Exact mod 4 product
        cur4 = {(): 1}
        for c in range(n):
            nxt4 = {}
            for m1, v1 in cur4.items():
                for m2 in M0[p[c]][c]:
                    if len(m1) + len(m2) <= 5:
                        mm = tuple(sorted(m1 + m2))
                        nxt4[mm] = (nxt4.get(mm, 0) + v1) & 3
            cur4 = {k: v for k, v in nxt4.items() if v}
            if not cur4:
                break
        for m, v in cur4.items():
            odd_mod4[m] = (odd_mod4.get(m, 0) + v) & 3

        # C0 (first derivatives mod 2)
        for c in range(n):
            cur = {()}
            for k in range(n):
                if k == c: continue
                cur = poly_mul_s(cur, M0[p[k]][k], 4)
                if not cur: break
            if cur:
                C0[p[c]][c] ^= cur

        # C0_2 (second derivatives mod 2, for c1 < c2)
        for c1 in range(n):
            for c2 in range(c1 + 1, n):
                cur = {()}
                for k in range(n):
                    if k == c1 or k == c2: continue
                    cur = poly_mul_s(cur, M0[p[k]][k], 3)
                    if not cur: break
                if cur:
                    key = (p[c1], c1, p[c2], c2)
                    if key in C0_2:
                        C0_2[key] ^= cur
                    else:
                        C0_2[key] = set(cur)

    d1_mask = 0
    d2_mask = 0
    for m, v in odd_mod4.items():
        if m == (): continue
        idx = mon_to_id.get(m)
        if idx is None: continue
        if v & 1:
            d1_mask |= (1 << idx)
        if (v >> 1) & 1:
            d2_mask |= (1 << idx)
    return d1_mask, d2_mask, AP, Pinv, C0, C0_2

def dir_deriv_1(AP, Pinv, C0, c_mask, cf_mask):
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
                if len(m) + 1 <= 5:
                    mm = tuple(sorted(m + (e,)))
                    if mm in acc: acc.remove(mm)
                    else: acc.add(mm)
    return set_to_mask(acc) & cf_mask

def dir_deriv_Q2(AP, Pinv, C0, cf_mask):
    """All 25 perturbations M0 -> M0 + pi^2 (A0 Q2 U Pinv + A0 P U Pinv Q2 Pinv)."""
    # Compute A0_Q_U_Pinv + AP_U_Pinv_Q_Pinv for each elementary matrix E_{ab}
    rows = []
    for a in range(n):
        for b in range(n):
            # Delta_M[r][c] = sum_{e=(i,j)} (A0[r][a]*delta(b,i)*Pinv[j][c] + AP[r][i]*Pinv[j][a]*Pinv[b][c]) t_e
            acc = set()
            for e_idx, (i, j) in enumerate(edges):
                for r in range(n):
                    for c in range(n):
                        if not C0[r][c]: continue
                        coeff = (A0[r][a] & (1 if b == i else 0) & Pinv[j][c]) ^ (AP[r][i] & Pinv[j][a] & Pinv[b][c])
                        if coeff:
                            for m in C0[r][c]:
                                if len(m) + 1 <= 5:
                                    mm = tuple(sorted(m + (e_idx,)))
                                    if mm in acc: acc.remove(mm)
                                    else: acc.add(mm)
            rows.append(set_to_mask(acc) & cf_mask)
    return rows

def Y_to_dM(AP, Pinv, c_mask):
    # Returns dict (r, c) -> set of edge_ids (as 1-tuples)
    dM = [[set() for _ in range(n)] for _ in range(n)]
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // num_pairs
            u, v = pairs_le[idx % num_pairs]
            for r in range(n):
                if not AP[r][v]: continue
                for c in range(n):
                    if Pinv[u][c]:
                        if (e,) in dM[r][c]: dM[r][c].remove((e,))
                        else: dM[r][c].add((e,))
    return dM

def dir_deriv_2(C0_2, dM1, dM2, cf_mask):
    """If dM1 is dM2: coefficient of x^2 in oddperm(M0 + x dM1).
       Else: coefficient of x*y in oddperm(M0 + x dM1 + y dM2)."""
    acc = set()
    same = (dM1 is dM2)
    for (r1, c1, r2, c2), cof in C0_2.items():
        if not cof: continue
        if same:
            if dM1[r1][c1] and dM1[r2][c2]:
                p12 = poly_mul_s(dM1[r1][c1], dM1[r2][c2], 2)
                if p12:
                    acc ^= poly_mul_s(p12, cof, 5)
        else:
            p12 = set()
            if dM1[r1][c1] and dM2[r2][c2]:
                p12 ^= poly_mul_s(dM1[r1][c1], dM2[r2][c2], 2)
            if dM2[r1][c1] and dM1[r2][c2]:
                p12 ^= poly_mul_s(dM2[r1][c1], dM1[r2][c2], 2)
            if p12:
                acc ^= poly_mul_s(p12, cof, 5)
    return set_to_mask(acc) & cf_mask

def test_point_linear_pi4(name, P, active_diag_indices, include_B3_mode="ker49"):
    """Pure linear-algebra carry-free pi^4 obstruction test for a point P and
    active subspace of diag36 (plus ALL gauge10 in Y1, ALL 150 in Y2/Y3, ALL 25 in Q2).
    include_B3_mode:
      - 'none': no B3
      - 'ker49': B3(Z1, Z1, Z2) for Z1 in active_diag_indices and Z2 in ker49 + Y2_part
      - 'full150': B3(Z1, Z1, Z2) for Z1 in active_diag_indices and ALL 150 Z2
    """
    t0 = time.time()
    d1_mask, d2_mask, AP, Pinv, C0, C0_2 = oddperm_Z_and_derivs(P)
    cf_mask = ALL_MASK ^ (pi2_univ_mask | d1_mask)
    target = d2_mask & cf_mask

    bad = []
    # 1. D^1(150 Y_2) (also covers u_1 * D^1(Y_1)!)
    for i in range(150):
        m = dir_deriv_1(AP, Pinv, C0, 1 << i, cf_mask)
        if m: bad.append(m)
    # 2. D^1(25 Q_2)
    for m in dir_deriv_Q2(AP, Pinv, C0, cf_mask):
        if m: bad.append(m)
    # 3. D^2(Y_1, Y_1) for Y_1 in active_diag + gauge10
    act_Y1 = [diag36[i] for i in active_diag_indices] + gauge10
    dMs = [Y_to_dM(AP, Pinv, c) for c in act_Y1]
    for i in range(len(dMs)):
        m = dir_deriv_2(C0_2, dMs[i], dMs[i], cf_mask)
        if m: bad.append(m)
        for j in range(i + 1, len(dMs)):
            m = dir_deriv_2(C0_2, dMs[i], dMs[j], cf_mask)
            if m: bad.append(m)
    # 4. e_2(Z_2) and B_2(Z_2, Z_2) for ALL 150 Y_2? Wait: e_2(sum c_i Z_i) = sum c_i^2 e_2(Z_i) + sum_{i<j} c_i c_j B_2(Z_i, Z_j)
    # Wait: Z_2 is in ker49 + Y2_part(Z_1)! For safety, include ALL e_2(150) and B_2(150, 150)?
    # Let's check rank of e_2(150) + B_2(150, 150) on cf_mask vs ker49 + Y2_part!
    for i in range(150):
        m = set_to_mask(e2_s(Z150[i], 5)) & cf_mask
        if m: bad.append(m)
    # B_2(Z_1, 150 Y_3) for Z_1 in active_diag_indices (note: gauge10 has Z=0? Wait: check if gauge10 has Z!=0!)
    Z_act = [Zd36[i] for i in active_diag_indices]
    for Za in Z_act:
        for Zb in Z150:
            m = set_to_mask(B2_s(Za, Zb, 5)) & cf_mask
            if m: bad.append(m)
    # Also B_2(Z_2, Z_2) for Z_2 in ker49 (since Z_2 = Y2_part + ker49) and B_2(Y2_part, ker49) + B_2(Y2_part, Y2_part)
    # Actually let's include ALL B_2(150, 150) first? No, wait: B_2(150, 150) is 11175 pairs; let's check how fast!
    # Wait: Z_2 = Y2_part(Z1) + ker49. Y2_part(Z1) is spanned by solve_L(Delta_5), solve_L(e2(Z1)), solve_L(B2(Z1,Z1)).
    # Let's collect ALL possible Z_2 basis vectors (ker49 + Y2_part_span)!
    y2_part_masks = set()
    def _solve_L_mask(m_in):
        v = m_in; y = 0
        for col in sorted(piv_L.keys()):
            if (v >> col) & 1:
                v ^= piv_L[col][0]; y ^= piv_L[col][1]
        return y
    y2_part_masks.add(_solve_L_mask(d1_mask))
    for i in range(len(Z_act)):
        y2_part_masks.add(_solve_L_mask(set_to_mask(e2_s(Z_act[i], 5))))
        for j in range(i + 1, len(Z_act)):
            y2_part_masks.add(_solve_L_mask(set_to_mask(B2_s(Z_act[i], Z_act[j], 5))))
    # Reduce y2_part_masks to a basis mod ker49
    piv_y2 = rref_masks(ker49)
    y2_extra = []
    for ym in y2_part_masks:
        if red_piv(piv_y2, ym):
            piv_y2 = rref_masks(list(piv_y2.values()) + [ym])
            y2_extra.append(ym)
    Z_y2_space = Zker49 + [compute_Z(ym, 5) for ym in y2_extra]

    for i in range(len(Z_y2_space)):
        m = set_to_mask(e2_s(Z_y2_space[i], 5)) & cf_mask
        if m: bad.append(m)
        for j in range(i + 1, len(Z_y2_space)):
            m = set_to_mask(B2_s(Z_y2_space[i], Z_y2_space[j], 5)) & cf_mask
            if m: bad.append(m)

    # 5. e_4(Z_1) (Wait: e_4(sum x_i Z_i) has cross terms too! Let's check if e_4 of any 4-tuple hits cf_mask?
    # Note: e_4 has degree >= 4! Wait: each Z_i has deg >= 1, so e_4 has deg 4 or 5.
    # Let's check how many monomials in cf_mask are hit by e_4(Z_act) and its polarizations!)
    for i in range(len(Z_act)):
        m = set_to_mask(e4_s(Z_act[i], 5)) & cf_mask
        if m: bad.append(m)

    # 6. B_3(Z_1, Z_1, Z_2)
    if include_B3_mode == "ker49":
        for i in range(len(Z_act)):
            for Z2b in Z_y2_space:
                m = set_to_mask(B3_quad(Z_act[i], Z2b, 5)) & cf_mask
                if m: bad.append(m)
        for i in range(len(Z_act)):
            for j in range(i + 1, len(Z_act)):
                for Z2b in Z_y2_space:
                    m = set_to_mask(B3_s(Z_act[i], Z_act[j], Z2b, 5)) & cf_mask
                    if m: bad.append(m)
    elif include_B3_mode == "full150":
        for i in range(len(Z_act)):
            for Z2b in Z150:
                m = set_to_mask(B3_quad(Z_act[i], Z2b, 5)) & cf_mask
                if m: bad.append(m)

    piv = rref_masks(bad)
    rem = red_piv(piv, target)
    print(f"[{name}] act={len(active_diag_indices)}, y2_dim={len(Z_y2_space)}, mode={include_B3_mode}: "
          f"cf_mons={cf_mask.bit_count()}, target={target.bit_count()}, bad_rank={len(piv)}, "
          f"REM={rem.bit_count()} ({time.time()-t0:.2f}s)")
    return rem, piv, target, cf_mask

if __name__ == "__main__":
    print(f"pi2_univ_mask bits: {pi2_univ_mask.bit_count()} / {NUM_MONS}")
    # Quick check on gauge10: is Z(gauge10) == 0?
    gz_nonzero = sum(1 for g in gauge10 if any(compute_Z(g, 5)[r][c] for r in range(n) for c in range(n)))
    print(f"gauge10 with nonzero Z: {gz_nonzero}/10")
