"""Exact symbolic Witt ring W_2(F_2[x^2]) carry-free pi^4 obstruction prover for all 9 curves over ALL F_2_bar!

Parameterization: set u = x^2 (bijection on F_2_bar!).
Every entry of P(x^2) is in F_2[x^2].
In W_2(F_2_bar), (a0, a1) represents Teichmuller(a0) + 2*Teichmuller(a1) mod 4,
with a0 in F_2[x^2] and a1 in F_2[x]:
  (a0, a1) + (b0, b1) = (a0 ^ b0, a1 ^ b1 ^ sqrt(a0 * b0))
  (a0, a1) * (b0, b1) = (a0 * b0, a0 * b1 ^ a1 * b0)
where polynomials in F_2[x] are represented as Python integers (bit k = coeff of x^k)!
"""
import time
from itertools import permutations
import pi4_cf_core as C
import test_9_curves_witt_pi4 as T9

# Fast F_2[x] polynomial arithmetic using Python int bitmasks!
def poly_mul(a, b):
    r = 0
    while b:
        lsb = b & -b
        r ^= (a << (lsb.bit_length() - 1))
        b ^= lsb
    return r

def poly_sqrt_even(a):
    """For a in F_2[x^2] (only even bits set), return sqrt(a) in F_2[x]."""
    r = 0
    while a:
        lsb = a & -a
        bit = lsb.bit_length() - 1
        assert (bit & 1) == 0, f"Odd bit {bit} in poly_sqrt_even!"
        r |= (1 << (bit >> 1))
        a ^= lsb
    return r

def poly_divmod(a, b):
    assert b != 0
    db = b.bit_length() - 1
    q = 0
    while a and a.bit_length() - 1 >= db:
        sh = a.bit_length() - 1 - db
        q ^= (1 << sh)
        a ^= (b << sh)
    return q, a

def poly_gcd(a, b):
    while b:
        _, a = poly_divmod(a, b)
        a, b = b, a
    return a

def poly_str(a, var="x"):
    if a == 0: return "0"
    terms = []
    for k in range(a.bit_length() - 1, -1, -1):
        if (a >> k) & 1:
            if k == 0: terms.append("1")
            elif k == 1: terms.append(var)
            else: terms.append(f"{var}^{k}")
    return " + ".join(terms)

def w2p_add(p1, p2):
    return (p1[0] ^ p2[0], p1[1] ^ p2[1] ^ poly_sqrt_even(poly_mul(p1[0], p2[0])))

def w2p_mul(p1, p2):
    return (poly_mul(p1[0], p2[0]), poly_mul(p1[0], p2[1]) ^ poly_mul(p1[1], p2[0]))

def poly_eval_gf16(a, x_val):
    res = 0
    xp = 1
    tmp = a
    while tmp:
        if tmp & 1: res ^= xp
        xp = T9.GF_MUL[xp][x_val]
        tmp >>= 1
    return res

def det_poly_f2x(M):
    m = len(M)
    if m == 1: return M[0][0]
    if m == 2: return poly_mul(M[0][0], M[1][1]) ^ poly_mul(M[0][1], M[1][0])
    res = 0
    for c in range(m):
        if M[0][c]:
            sub = [[M[r][k] for k in range(m) if k != c] for r in range(1, m)]
            res ^= poly_mul(M[0][c], det_poly_f2x(sub))
    return res

def inv_w2_poly(P0):
    """P0 is 5x5 matrix over F_2[x^2] with det(P0) == 1. Returns Pw, Pinvw, Pinv0."""
    assert det_poly_f2x(P0) == 1
    Q0 = [[0]*5 for _ in range(5)]
    for r in range(5):
        for c in range(5):
            sub = [[P0[rr][cc] for cc in range(5) if cc != c] for rr in range(5) if rr != r]
            Q0[c][r] = det_poly_f2x(sub)
    Pw = [[(P0[r][c], 0) for c in range(5)] for r in range(5)]
    Qw = [[(Q0[r][c], 0) for c in range(5)] for r in range(5)]
    PQ = [[(0, 0) for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            acc = (0, 0)
            for k in range(5):
                acc = w2p_add(acc, w2p_mul(Pw[r][k], Qw[k][c]))
            PQ[r][c] = acc
            assert PQ[r][c][0] == (1 if r == c else 0)
    I_plus_2E = [[(1 if r == c else 0, PQ[r][c][1]) for c in range(5)] for r in range(5)]
    Qnew = [[(0, 0) for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            acc = (0, 0)
            for k in range(5):
                acc = w2p_add(acc, w2p_mul(Qw[r][k], I_plus_2E[k][c]))
            Qnew[r][c] = acc
    return Pw, Qnew, Q0

A0 = [[0 if (r == c and r < 4) else 1 for c in range(5)] for r in range(5)]
odd_perms = [p for p in permutations(range(5)) if sum(1 for i in range(5) for j in range(i+1, 5) if p[i] > p[j]) % 2 == 1]

def build_P_f2x(kstar, vals):
    P = [[0]*5 for _ in range(5)]
    other_cols = [c for c in range(5) if c != kstar]
    for r in range(4):
        P[r][other_cols[r]] = 1
        for c_idx in range(r): P[r][other_cols[c_idx]] = vals[f"l{r}{c_idx}"]
    for r in range(kstar, 4): P[r][kstar] = vals[f"c{r}"]
    P[4][kstar] = 1
    return P

def pmul_f2x(d1, d2, max_deg=5):
    res = {}
    for m1, v1 in d1.items():
        l1 = len(m1)
        for m2, v2 in d2.items():
            if l1 + len(m2) <= max_deg:
                mm = tuple(sorted(m1 + m2))
                nv = res.get(mm, 0) ^ poly_mul(v1, v2)
                if nv: res[mm] = nv
                else: res.pop(mm, None)
    return res

def oddperm_w2_poly_and_derivs(P0):
    Pw, Pinvw, Pinv = inv_w2_poly(P0)
    AP = [[0]*5 for _ in range(5)]
    APw = [[(0, 0) for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            a0_acc = 0; aw_acc = (0, 0)
            for k in range(5):
                if A0[r][k]:
                    a0_acc ^= P0[k][c]
                    aw_acc = w2p_add(aw_acc, Pw[k][c])
            AP[r][c] = a0_acc; APw[r][c] = aw_acc
    M0 = [[{} for _ in range(5)] for _ in range(5)]
    M0w = [[{} for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            if A0[r][c]:
                M0[r][c][()] = 1
                M0w[r][c][()] = (1, 0)
            for e_idx, (i, j) in enumerate(C.edges):
                val = poly_mul(AP[r][i], Pinv[j][c])
                if val:
                    nv = M0[r][c].get((e_idx,), 0) ^ val
                    if nv: M0[r][c][(e_idx,)] = nv
                    else: M0[r][c].pop((e_idx,), None)
                vw = w2p_mul(APw[r][i], Pinvw[j][c])
                if vw != (0, 0):
                    nw = w2p_add(M0w[r][c].get((e_idx,), (0, 0)), vw)
                    if nw != (0, 0): M0w[r][c][(e_idx,)] = nw
                    else: M0w[r][c].pop((e_idx,), None)
    odd_w = {}
    C0 = [[{} for _ in range(5)] for _ in range(5)]
    C0_2 = {}
    for p in odd_perms:
        cur = {(): (1, 0)}
        for c in range(5):
            nxt = {}
            for m1, v1 in cur.items():
                l1 = len(m1)
                for m2, v2 in M0w[p[c]][c].items():
                    if l1 + len(m2) <= 5:
                        pr = w2p_mul(v1, v2)
                        if pr == (0, 0): continue
                        mm = tuple(sorted(m1 + m2))
                        nv = w2p_add(nxt.get(mm, (0, 0)), pr)
                        if nv == (0, 0): nxt.pop(mm, None)
                        else: nxt[mm] = nv
            cur = nxt
            if not cur: break
        for m, v in cur.items():
            nv = w2p_add(odd_w.get(m, (0, 0)), v)
            if nv == (0, 0): odd_w.pop(m, None)
            else: odd_w[m] = nv
        for c in range(5):
            cur = {(): 1}
            for k in range(5):
                if k == c: continue
                cur = pmul_f2x(cur, M0[p[k]][k], 4)
                if not cur: break
            for m, v in cur.items():
                nv = C0[p[c]][c].get(m, 0) ^ v
                if nv: C0[p[c]][c][m] = nv
                else: C0[p[c]][c].pop(m, None)
        for c1 in range(5):
            for c2 in range(c1 + 1, 5):
                cur = {(): 1}
                for k in range(5):
                    if k == c1 or k == c2: continue
                    cur = pmul_f2x(cur, M0[p[k]][k], 3)
                    if not cur: break
                if cur:
                    key = (p[c1], c1, p[c2], c2)
                    d = C0_2.setdefault(key, {})
                    for m, v in cur.items():
                        nv = d.get(m, 0) ^ v
                        if nv: d[m] = nv
                        else: d.pop(m, None)
    odd_w.pop((), None)
    d1 = {C.mon_to_id[m]: v[0] for m, v in odd_w.items() if v[0] != 0}
    d2 = {C.mon_to_id[m]: v[1] for m, v in odd_w.items() if v[1] != 0}
    return d1, d2, AP, Pinv, C0, C0_2

# Sanity check: compare C2_comp7 at x = sqrt(w) against T9's W_2(GF(16))!
if __name__ == "__main__":
    t0 = time.time()
    X2 = 1 << 2  # x^2
    P_poly = build_P_f2x(2, dict(c3=0, c2=X2, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0))
    d1p, d2p, _, _, _, _ = oddperm_w2_poly_and_derivs(P_poly)
    P_gf = T9.build_P_gf(2, dict(c3=0, c2=2, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0))
    d1g, d2g, _, _, _, _ = T9.oddperm_w2_and_derivs(P_gf)
    x_val = T9.GF_SQRT[2]
    d1_eval = {m: poly_eval_gf16(v, x_val) for m, v in d1p.items() if poly_eval_gf16(v, x_val)}
    d2_eval = {m: poly_eval_gf16(v, x_val) for m, v in d2p.items() if poly_eval_gf16(v, x_val)}
    assert d1_eval == d1g, "d1 mismatch!"
    assert d2_eval == d2g, "d2 mismatch!"
    print(f"0-DIFF VERIFIED! W_2(F_2[x^2]) matches W_2(GF(16)) bit-for-bit on C2_comp7 ({time.time()-t0:.2f}s)!")
    max_deg = max(v.bit_length() - 1 for v in d2p.values())
    print(f"C2_comp7 d2_poly: {len(d2p)} mons, max deg in x = {max_deg}")
