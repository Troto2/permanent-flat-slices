"""Test Witt carry-free pi^4 linear obstruction on all 9 curves at a generic point u = w in GF(2^4)!"""
import time
from itertools import permutations
import pi4_cf_core as C

# GF(2^4) arithmetic (primitive poly x^4 + x + 1)
def gf_mul(a, b):
    r = 0
    for _ in range(4):
        if b & 1: r ^= a
        hi = a & 8
        a = (a << 1) & 15
        if hi: a ^= 3
        b >>= 1
    return r

GF_MUL = [[gf_mul(a, b) for b in range(16)] for a in range(16)]
GF_INV = [0] + [next(b for b in range(1, 16) if GF_MUL[a][b] == 1) for a in range(1, 16)]
GF_SQRT = [0]*16
for x in range(16):
    GF_SQRT[GF_MUL[x][x]] = x

def w2_add(x, y):
    return (x[0] ^ y[0], x[1] ^ y[1] ^ GF_SQRT[GF_MUL[x[0]][y[0]]])
def w2_mul(x, y):
    return (GF_MUL[x[0]][y[0]], GF_MUL[x[0]][y[1]] ^ GF_MUL[x[1]][y[0]])

def inv_gf16(M):
    A = [row[:] + [1 if i == j else 0 for j in range(5)] for i, row in enumerate(M)]
    for col in range(5):
        piv = next(r for r in range(col, 5) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        iv = GF_INV[A[col][col]]
        A[col] = [GF_MUL[x][iv] for x in A[col]]
        for r in range(5):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][k] ^ GF_MUL[fac][A[col][k]] for k in range(10)]
    return [row[5:] for row in A]

def inv_w2(P_gf):
    Q0 = inv_gf16(P_gf)
    Pw = [[(P_gf[r][c], 0) for c in range(5)] for r in range(5)]
    Qw = [[(Q0[r][c], 0) for c in range(5)] for r in range(5)]
    PQ = [[(0, 0) for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            acc = (0, 0)
            for k in range(5):
                acc = w2_add(acc, w2_mul(Pw[r][k], Qw[k][c]))
            PQ[r][c] = acc
    I_plus_2E = [[(1 if r == c else 0, PQ[r][c][1]) for c in range(5)] for r in range(5)]
    Qnew = [[(0, 0) for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            acc = (0, 0)
            for k in range(5):
                acc = w2_add(acc, w2_mul(Qw[r][k], I_plus_2E[k][c]))
            Qnew[r][c] = acc
    return Pw, Qnew, Q0

A0 = [[0 if (r == c and r < 4) else 1 for c in range(5)] for r in range(5)]
odd_perms = [p for p in permutations(range(5)) if sum(1 for i in range(5) for j in range(i+1, 5) if p[i] > p[j]) % 2 == 1]

def build_P_gf(kstar, vals):
    P = [[0]*5 for _ in range(5)]
    other_cols = [c for c in range(5) if c != kstar]
    for r in range(4):
        P[r][other_cols[r]] = 1
        for c_idx in range(r): P[r][other_cols[c_idx]] = vals[f"l{r}{c_idx}"]
    for r in range(kstar, 4): P[r][kstar] = vals[f"c{r}"]
    P[4][kstar] = 1
    return P

def pmul_gf(d1, d2, max_deg=5):
    res = {}
    for m1, v1 in d1.items():
        l1 = len(m1)
        for m2, v2 in d2.items():
            if l1 + len(m2) <= max_deg:
                mm = tuple(sorted(m1 + m2))
                nv = res.get(mm, 0) ^ GF_MUL[v1][v2]
                if nv: res[mm] = nv
                else: res.pop(mm, None)
    return res

def oddperm_w2_and_derivs(P_gf):
    Pw, Pinvw, Pinv = inv_w2(P_gf)
    AP = [[0]*5 for _ in range(5)]
    for r in range(5):
        for c in range(5):
            acc = 0
            for k in range(5):
                if A0[r][k]: acc ^= P_gf[k][c]
            AP[r][c] = acc
    APw = [[(0, 0) for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            acc = (0, 0)
            for k in range(5):
                if A0[r][k]: acc = w2_add(acc, Pw[k][c])
            APw[r][c] = acc
    M0 = [[{} for _ in range(5)] for _ in range(5)]
    M0w = [[{} for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            if A0[r][c]:
                M0[r][c][()] = 1
                M0w[r][c][()] = (1, 0)
            for e_idx, (i, j) in enumerate(C.edges):
                val = GF_MUL[AP[r][i]][Pinv[j][c]]
                if val:
                    nv = M0[r][c].get((e_idx,), 0) ^ val
                    if nv: M0[r][c][(e_idx,)] = nv
                    else: M0[r][c].pop((e_idx,), None)
                vw = w2_mul(APw[r][i], Pinvw[j][c])
                if vw != (0, 0):
                    nw = w2_add(M0w[r][c].get((e_idx,), (0, 0)), vw)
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
                        pr = w2_mul(v1, v2)
                        if pr == (0, 0): continue
                        mm = tuple(sorted(m1 + m2))
                        nv = w2_add(nxt.get(mm, (0, 0)), pr)
                        if nv == (0, 0): nxt.pop(mm, None)
                        else: nxt[mm] = nv
            cur = nxt
            if not cur: break
        for m, v in cur.items():
            nv = w2_add(odd_w.get(m, (0, 0)), v)
            if nv == (0, 0): odd_w.pop(m, None)
            else: odd_w[m] = nv

        for c in range(5):
            cur = {(): 1}
            for k in range(5):
                if k == c: continue
                cur = pmul_gf(cur, M0[p[k]][k], 4)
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
                    cur = pmul_gf(cur, M0[p[k]][k], 3)
                    if not cur: break
                if cur:
                    key = (p[c1], c1, p[c2], c2)
                    d = C0_2.setdefault(key, {})
                    for m, v in cur.items():
                        nv = d.get(m, 0) ^ v
                        if nv: d[m] = nv
                        else: d.pop(m, None)

    odd_w.pop((), None)
    d1_dict = {C.mon_to_id[m]: v[0] for m, v in odd_w.items() if v[0] != 0}
    d2_dict = {C.mon_to_id[m]: v[1] for m, v in odd_w.items() if v[1] != 0}
    return d1_dict, d2_dict, AP, Pinv, C0, C0_2

# Sparse GF(16) Gaussian elimination (row = dict {col: val in 1..15})
class GF16Span:
    def __init__(self):
        self.pivs = {}  # col -> normalized row dict (piv[col] == 1)
    def add_row(self, row):
        if not row: return False
        r = dict(row)
        while r:
            col = min(r.keys())
            val = r[col]
            if col in self.pivs:
                prow = self.pivs[col]
                for c2, v2 in prow.items():
                    nv = r.get(c2, 0) ^ GF_MUL[val][v2]
                    if nv: r[c2] = nv
                    else: r.pop(c2, None)
            else:
                iv = GF_INV[val]
                self.pivs[col] = {c2: GF_MUL[v2][iv] for c2, v2 in r.items()}
                return True
        return False
    def add_mask(self, mask):
        if not mask: return False
        r = {}
        tmp = mask
        while tmp:
            lsb = tmp & -tmp; col = lsb.bit_length() - 1; tmp ^= lsb
            r[col] = 1
        return self.add_row(r)
    def reduce(self, row):
        r = dict(row)
        for col in sorted(self.pivs.keys()):
            if col in r:
                val = r[col]
                prow = self.pivs[col]
                for c2, v2 in prow.items():
                    nv = r.get(c2, 0) ^ GF_MUL[val][v2]
                    if nv: r[c2] = nv
                    else: r.pop(c2, None)
        return r

def dir_deriv_1_gf(AP, Pinv, C0, c_mask, cf_set):
    acc = {}
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // C.num_pairs; u, v = C.pairs_le[idx % C.num_pairs]
            s_uv = {}
            for r in range(5):
                arv = AP[r][v]
                if not arv: continue
                for c in range(5):
                    puc = Pinv[u][c]
                    if not puc or not C0[r][c]: continue
                    fac = GF_MUL[arv][puc]
                    for m, pv in C0[r][c].items():
                        if len(m) + 1 > 5: continue
                        nv = s_uv.get(m, 0) ^ GF_MUL[fac][pv]
                        if nv: s_uv[m] = nv
                        else: s_uv.pop(m, None)
            for m, pv in s_uv.items():
                mid = C.mon_to_id[tuple(sorted(m + (e,)))]
                if mid in cf_set:
                    nv = acc.get(mid, 0) ^ pv
                    if nv: acc[mid] = nv
                    else: acc.pop(mid, None)
    return acc

def dir_deriv_Q2_gf(AP, Pinv, C0, cf_set):
    rows = []
    for a in range(5):
        for b in range(5):
            acc = {}
            for e_idx, (i, j) in enumerate(C.edges):
                for r in range(5):
                    for c in range(5):
                        if not C0[r][c]: continue
                        coeff = (GF_MUL[A0[r][a]][Pinv[j][c]] if b == i else 0) ^ GF_MUL[GF_MUL[AP[r][i]][Pinv[j][a]]][Pinv[b][c]]
                        if coeff:
                            for m, pv in C0[r][c].items():
                                if len(m) + 1 <= 5:
                                    mid = C.mon_to_id[tuple(sorted(m + (e_idx,)))]
                                    if mid in cf_set:
                                        nv = acc.get(mid, 0) ^ GF_MUL[coeff][pv]
                                        if nv: acc[mid] = nv
                                        else: acc.pop(mid, None)
            if acc: rows.append(acc)
    return rows

def Y_to_dM_gf(AP, Pinv, c_mask):
    dM = [[{} for _ in range(5)] for _ in range(5)]
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // C.num_pairs; u, v = C.pairs_le[idx % C.num_pairs]
            for r in range(5):
                arv = AP[r][v]
                if not arv: continue
                for c in range(5):
                    puc = Pinv[u][c]
                    if not puc: continue
                    val = GF_MUL[arv][puc]
                    nv = dM[r][c].get((e,), 0) ^ val
                    if nv: dM[r][c][(e,)] = nv
                    else: dM[r][c].pop((e,), None)
    return dM

def dir_deriv_2_gf(C0_2, dM1, dM2, cf_set):
    acc = {}
    same = (dM1 is dM2)
    for (r1, c1, r2, c2), cof in C0_2.items():
        if not cof: continue
        if same:
            if dM1[r1][c1] and dM1[r2][c2]:
                p12 = pmul_gf(dM1[r1][c1], dM1[r2][c2], 2)
                if p12:
                    pr = pmul_gf(p12, cof, 5)
                    for m, v in pr.items():
                        mid = C.mon_to_id[m]
                        if mid in cf_set:
                            nv = acc.get(mid, 0) ^ v
                            if nv: acc[mid] = nv
                            else: acc.pop(mid, None)
        else:
            p12 = {}
            if dM1[r1][c1] and dM2[r2][c2]:
                for m, v in pmul_gf(dM1[r1][c1], dM2[r2][c2], 2).items():
                    nv = p12.get(m, 0) ^ v
                    if nv: p12[m] = nv
                    else: p12.pop(m, None)
            if dM2[r1][c1] and dM1[r2][c2]:
                for m, v in pmul_gf(dM2[r1][c1], dM1[r2][c2], 2).items():
                    nv = p12.get(m, 0) ^ v
                    if nv: p12[m] = nv
                    else: p12.pop(m, None)
            if p12:
                pr = pmul_gf(p12, cof, 5)
                for m, v in pr.items():
                    mid = C.mon_to_id[m]
                    if mid in cf_set:
                        nv = acc.get(mid, 0) ^ v
                        if nv: acc[mid] = nv
                        else: acc.pop(mid, None)
    return acc

blocks6 = [[3,4,5,6],[7,8,9,10],[11,12,13,14],[18,19,20,21],[22,23,24,25],[29,30,31,32]]
other12 = [0,1,2, 15,16,17, 26,27,28, 33,34,35]

# Precompute universal (u-independent!) B2(diag36, 150), e2(ker49), B2(ker49, ker49) on cf_univ!
cf_univ_mask = C.ALL_MASK ^ C.pi2_univ_mask
cf_univ_set = {i for i in range(C.NUM_MONS) if (cf_univ_mask >> i) & 1}

w = 2
v8 = GF_MUL[w][GF_INV[w ^ 1]]
v13 = GF_INV[w]

curves_gf = [
    ("C2_comp7",  2, dict(c3=0, c2=w, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0), [0, 0, 1, 0, 1, 1]),
    ("C1_comp1",  1, dict(c3=0, c2=0, c1=0, l32=0, l31=0, l30=1, l21=w, l20=0, l10=0), [0, 0, 1, 1, 1, 1]),
    ("C1_comp8",  1, dict(c3=0, c2=v8, c1=v8^1, l32=0, l31=0, l30=1, l21=w, l20=0, l10=0), [0, 0, 1, 1, 0, 1]),
    ("C1_comp9",  1, dict(c3=0, c2=w, c1=w^1, l32=0, l31=0, l30=1, l21=1, l20=0, l10=0), [0, 0, 1, 1, 0, 0]),
    ("C1_comp10", 1, dict(c3=0, c2=w, c1=w^1, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0), [0, 0, 1, 1, 0, 1]),
    ("C1_comp12", 1, dict(c3=0, c2=1, c1=w, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0), [0, 0, 1, 0, 1, 1]),
    ("C1_comp13", 1, dict(c3=0, c2=1, c1=v13, l32=0, l31=0, l30=1, l21=w, l20=0, l10=0), [0, 0, 1, 1, 1, 1]),
    ("C1_comp14", 1, dict(c3=0, c2=w, c1=1, l32=0, l31=0, l30=1, l21=w, l20=0, l10=0), [0, 0, 1, 1, 1, 1]),
    ("C1_comp15", 1, dict(c3=0, c2=w, c1=1, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0), [0, 0, 1, 1, 1, 1]),
]

# Test v2=0 (16-dim Z_1 subspace!) on ALL 9 curves at u=w!
# Wait: for v2=0, Z_1 is spanned by other12 + 4 combinations of a_k!
# Wait: even simpler! Test l_q0=0 (active_blocks = blocks where q_b(w) != 0) on ALL 9 curves!
if __name__ == "__main__":
    for name, ks, vals, q_nz in curves_gf:
        t0 = time.time()
        P = build_P_gf(ks, vals)
        d1, d2, AP, Pinv, C0, C0_2 = oddperm_w2_and_derivs(P)
        # Check d1 is subset of pi2_univ_mask
        assert all((C.pi2_univ_mask >> mid) & 1 for mid in d1.keys())
        target = {mid: val for mid, val in d2.items() if mid in cf_univ_set}
    
        # Test with v2=0 first (all blocks with q_nz=1 share a_0..a_3, wait: even looser, allow all 4 coords independently on q_nz blocks!)
        act_idx = list(other12)
        for b in range(6):
            if q_nz[b]:
                act_idx.extend(blocks6[b])
        basis_masks = [C.diag36[i] for i in act_idx]
        Z_act = [C.Zd36[i] for i in act_idx]
    
        sp = GF16Span()
        for i in range(150):
            sp.add_row(dir_deriv_1_gf(AP, Pinv, C0, 1 << i, cf_univ_set))
        for r in dir_deriv_Q2_gf(AP, Pinv, C0, cf_univ_set):
            sp.add_row(r)
        act_Y1 = basis_masks + C.gauge10
        dMs = [Y_to_dM_gf(AP, Pinv, c) for c in act_Y1]
        for i in range(len(dMs)):
            sp.add_row(dir_deriv_2_gf(C0_2, dMs[i], dMs[i], cf_univ_set))
            for j in range(i + 1, len(dMs)):
                sp.add_row(dir_deriv_2_gf(C0_2, dMs[i], dMs[j], cf_univ_set))
        for Za in Z_act:
            for Zb in C.Z150:
                sp.add_mask(C.set_to_mask(C.B2_s(Za, Zb, 5)) & cf_univ_mask)
        # Z2 in ker49 + Y2_part (for safety, include solve_L of every monomial in d1 + e2(Z_act) + B2(Z_act, Z_act))
        def _solve_L_mask(m_in):
            v = m_in; y = 0
            for col in sorted(C.piv_L.keys()):
                if (v >> col) & 1: v ^= C.piv_L[col][0]; y ^= C.piv_L[col][1]
            return y
        y2_part = set()
        for mid in d1.keys():
            y2_part.add(_solve_L_mask(1 << mid))
        for i in range(len(Z_act)):
            y2_part.add(_solve_L_mask(C.set_to_mask(C.e2_s(Z_act[i], 5))))
            for j in range(i + 1, len(Z_act)):
                y2_part.add(_solve_L_mask(C.set_to_mask(C.B2_s(Z_act[i], Z_act[j], 5))))
        piv_y2 = C.rref_masks(C.ker49)
        y2_extra = []
        for ym in y2_part:
            if C.red_piv(piv_y2, ym):
                piv_y2 = C.rref_masks(list(piv_y2.values()) + [ym])
                y2_extra.append(ym)
        Z_y2_space = C.Zker49 + [C.compute_Z(ym, 5) for ym in y2_extra]
        for i in range(len(Z_y2_space)):
            sp.add_mask(C.set_to_mask(C.e2_s(Z_y2_space[i], 5)) & cf_univ_mask)
            for j in range(i + 1, len(Z_y2_space)):
                sp.add_mask(C.set_to_mask(C.B2_s(Z_y2_space[i], Z_y2_space[j], 5)) & cf_univ_mask)
        for i in range(len(Z_act)):
            for Z2b in Z_y2_space:
                sp.add_mask(C.set_to_mask(C.B3_quad(Z_act[i], Z2b, 5)) & cf_univ_mask)
        rem_q = sp.reduce(target)
        print(f"  {name:10s} [l_q0=0, dim={len(act_idx):2d}]: rank={len(sp.pivs):4d}, target={len(target):3d}, REM(after B3q)={len(rem_q):3d} ({time.time()-t0:.2f}s)")
