"""Prove l_q0 = 0 (mod pi^5) over ALL x in F_2_bar for the 7 polynomial curves
via exact F_2[x] dual-witness certificates: A(x) * w_k(x) == 0, g(x) = gcd(b(x) . w_k(x))!
"""
import time
from itertools import permutations
import pi4_cf_core as C
import witt_poly_pi4 as W

cf_mask = C.ALL_MASK ^ C.pi2_univ_mask
cf_set = {i for i in range(C.NUM_MONS) if (cf_mask >> i) & 1}
blocks6 = [[3,4,5,6],[7,8,9,10],[11,12,13,14],[18,19,20,21],[22,23,24,25],[29,30,31,32]]
other12 = [0,1,2, 15,16,17, 26,27,28, 33,34,35]

def _solve_L_mask(m_in):
    v = m_in; y = 0
    for col in sorted(C.piv_L.keys()):
        if (v >> col) & 1: v ^= C.piv_L[col][0]; y ^= C.piv_L[col][1]
    return y

def exact_e4_span_f2(Z_list, cf_mask):
    nz = [[[] for _ in range(5)] for _ in range(5)]
    for i, Z in enumerate(Z_list):
        for r in range(5):
            for c in range(5):
                s2 = {mon for mon in Z[r][c] if len(mon) <= 2}
                if s2: nz[r][c].append((i, s2))
    acc = {}
    for skip in range(5):
        idxs = [k for k in range(5) if k != skip]
        for p in permutations(idxs):
            L0, L1, L2, L3 = nz[idxs[0]][p[0]], nz[idxs[1]][p[1]], nz[idxs[2]][p[2]], nz[idxs[3]][p[3]]
            if not (L0 and L1 and L2 and L3): continue
            for i0, s0 in L0:
                for i1, s1 in L1:
                    s01 = C.poly_mul_s(s0, s1, 3)
                    if not s01: continue
                    for i2, s2 in L2:
                        s012 = C.poly_mul_s(s01, s2, 4)
                        if not s012: continue
                        for i3, s3 in L3:
                            s0123 = C.poly_mul_s(s012, s3, 5)
                            if not s0123: continue
                            mk = C.set_to_mask(s0123) & cf_mask
                            if not mk: continue
                            key = tuple(sorted((i0, i1, i2, i3)))
                            acc[key] = acc.get(key, 0) ^ mk
    return list(C.rref_masks([v for v in acc.values() if v]).values())

# Rational function arithmetic over F_2(x): pair (num, den) with gcd(num, den)=1, den != 0
def rf_norm(n, d):
    if n == 0: return (0, 1)
    g = W.poly_gcd(n, d)
    if g != 1:
        n, _ = W.poly_divmod(n, g)
        d, _ = W.poly_divmod(d, g)
    return (n, d)

def rf_add(a, b):
    if a[0] == 0: return b
    if b[0] == 0: return a
    if a[1] == b[1]: return rf_norm(a[0] ^ b[0], a[1])
    return rf_norm(W.poly_mul(a[0], b[1]) ^ W.poly_mul(b[0], a[1]), W.poly_mul(a[1], b[1]))

def rf_mul(a, b):
    if a[0] == 0 or b[0] == 0: return (0, 1)
    return rf_norm(W.poly_mul(a[0], b[0]), W.poly_mul(a[1], b[1]))

def rf_div(a, b):
    assert b[0] != 0
    if a[0] == 0: return (0, 1)
    return rf_norm(W.poly_mul(a[0], b[1]), W.poly_mul(a[1], b[0]))

def dir_deriv_1_f2x(AP, Pinv, C0, c_mask, cf_set):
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
                    fac = W.poly_mul(arv, puc)
                    for m, pv in C0[r][c].items():
                        if len(m) + 1 > 5: continue
                        nv = s_uv.get(m, 0) ^ W.poly_mul(fac, pv)
                        if nv: s_uv[m] = nv
                        else: s_uv.pop(m, None)
            for m, pv in s_uv.items():
                mid = C.mon_to_id[tuple(sorted(m + (e,)))]
                if mid in cf_set:
                    nv = acc.get(mid, 0) ^ pv
                    if nv: acc[mid] = nv
                    else: acc.pop(mid, None)
    return acc

def dir_deriv_Q2_f2x(AP, Pinv, C0, cf_set):
    rows = []
    for a in range(5):
        for b in range(5):
            acc = {}
            for e_idx, (i, j) in enumerate(C.edges):
                for r in range(5):
                    for c in range(5):
                        if not C0[r][c]: continue
                        t1 = (W.poly_mul(W.A0[r][a], Pinv[j][c]) if b == i else 0)
                        t2 = W.poly_mul(W.poly_mul(AP[r][i], Pinv[j][a]), Pinv[b][c])
                        coeff = t1 ^ t2
                        if coeff:
                            for m, pv in C0[r][c].items():
                                if len(m) + 1 <= 5:
                                    mid = C.mon_to_id[tuple(sorted(m + (e_idx,)))]
                                    if mid in cf_set:
                                        nv = acc.get(mid, 0) ^ W.poly_mul(coeff, pv)
                                        if nv: acc[mid] = nv
                                        else: acc.pop(mid, None)
            if acc: rows.append(acc)
    return rows

def Y_to_dM_f2x(AP, Pinv, c_mask):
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
                    val = W.poly_mul(arv, puc)
                    nv = dM[r][c].get((e,), 0) ^ val
                    if nv: dM[r][c][(e,)] = nv
                    else: dM[r][c].pop((e,), None)
    return dM

def dir_deriv_2_f2x(C0_2, dM1, dM2, cf_set):
    acc = {}
    same = (dM1 is dM2)
    for (r1, c1, r2, c2), cof in C0_2.items():
        if not cof: continue
        if same:
            if dM1[r1][c1] and dM1[r2][c2]:
                p12 = W.pmul_f2x(dM1[r1][c1], dM1[r2][c2], 2)
                if p12:
                    for m, v in W.pmul_f2x(p12, cof, 5).items():
                        mid = C.mon_to_id[m]
                        if mid in cf_set:
                            nv = acc.get(mid, 0) ^ v
                            if nv: acc[mid] = nv
                            else: acc.pop(mid, None)
        else:
            p12 = {}
            if dM1[r1][c1] and dM2[r2][c2]:
                for m, v in W.pmul_f2x(dM1[r1][c1], dM2[r2][c2], 2).items():
                    nv = p12.get(m, 0) ^ v
                    if nv: p12[m] = nv
                    else: p12.pop(m, None)
            if dM2[r1][c1] and dM1[r2][c2]:
                for m, v in W.pmul_f2x(dM2[r1][c1], dM1[r2][c2], 2).items():
                    nv = p12.get(m, 0) ^ v
                    if nv: p12[m] = nv
                    else: p12.pop(m, None)
            if p12:
                for m, v in W.pmul_f2x(p12, cof, 5).items():
                    mid = C.mon_to_id[m]
                    if mid in cf_set:
                        nv = acc.get(mid, 0) ^ v
                        if nv: acc[mid] = nv
                        else: acc.pop(mid, None)
    return acc

def red_poly_row_by_f2_pivs(row, piv_f2):
    r = dict(row)
    for col in sorted(piv_f2.keys()):
        if col in r:
            val = r[col]
            pm = piv_f2[col]
            while pm:
                lsb = pm & -pm; c2 = lsb.bit_length() - 1; pm ^= lsb
                nv = r.get(c2, 0) ^ val
                if nv: r[c2] = nv
                else: r.pop(c2, None)
    return r

def prove_curve_f2x(name, ks, vals, q_nz, univ_cache):
    t0 = time.time()
    qkey = tuple(q_nz)
    act_idx = list(other12)
    for b in range(6):
        if q_nz[b]: act_idx.extend(blocks6[b])
    basis_masks = [C.diag36[i] for i in act_idx]
    Z_act = [C.Zd36[i] for i in act_idx]

    if qkey not in univ_cache:
        y2_p = set()
        for i in range(len(Z_act)):
            y2_p.add(_solve_L_mask(C.set_to_mask(C.e2_s(Z_act[i], 5))))
            for j in range(i + 1, len(Z_act)):
                y2_p.add(_solve_L_mask(C.set_to_mask(C.B2_s(Z_act[i], Z_act[j], 5))))
        piv_y2 = C.rref_masks(C.ker49)
        y2_ex = []
        for ym in y2_p:
            if C.red_piv(piv_y2, ym):
                piv_y2 = C.rref_masks(list(piv_y2.values()) + [ym])
                y2_ex.append(ym)
        Z_y2_u = C.Zker49 + [C.compute_Z(ym, 5) for ym in y2_ex]
        bu = []
        for Za in Z_act:
            for Zb in C.Z150:
                m = C.set_to_mask(C.B2_s(Za, Zb, 5)) & cf_mask
                if m: bu.append(m)
        for i in range(len(Z_y2_u)):
            m = C.set_to_mask(C.e2_s(Z_y2_u[i], 5)) & cf_mask
            if m: bu.append(m)
            for j in range(i + 1, len(Z_y2_u)):
                m = C.set_to_mask(C.B2_s(Z_y2_u[i], Z_y2_u[j], 5)) & cf_mask
                if m: bu.append(m)
        for i in range(len(Z_act)):
            for Z2b in Z_y2_u:
                m = C.set_to_mask(C.B3_quad(Z_act[i], Z2b, 5)) & cf_mask
                if m: bu.append(m)
            for j in range(i + 1, len(Z_act)):
                for Z2b in Z_y2_u:
                    m = C.set_to_mask(C.B3_s(Z_act[i], Z_act[j], Z2b, 5)) & cf_mask
                    if m: bu.append(m)
        bu.extend(exact_e4_span_f2(Z_act, cf_mask))
        univ_cache[qkey] = (C.rref_masks(bu), piv_y2, Z_y2_u)

    piv_u_base, piv_y2, Z_y2_u = univ_cache[qkey]
    P = W.build_P_f2x(ks, vals)
    d1, d2, AP, Pinv, C0, C0_2 = W.oddperm_w2_poly_and_derivs(P)

    # Extend constant F_2 pivots with curve's d1_y2_ex
    extra_const = []
    p_tmp = dict(piv_y2)
    d1_y2_ex = []
    for mid in d1.keys():
        ym = _solve_L_mask(1 << mid)
        if C.red_piv(p_tmp, ym):
            p_tmp = C.rref_masks(list(p_tmp.values()) + [ym])
            d1_y2_ex.append(C.compute_Z(ym, 5))
    for Zx in d1_y2_ex:
        extra_const.append(C.set_to_mask(C.e2_s(Zx, 5)) & cf_mask)
        for Z2b in Z_y2_u + d1_y2_ex:
            extra_const.append(C.set_to_mask(C.B2_s(Zx, Z2b, 5)) & cf_mask)
        for i in range(len(Z_act)):
            extra_const.append(C.set_to_mask(C.B3_quad(Z_act[i], Zx, 5)) & cf_mask)
            for j in range(i + 1, len(Z_act)):
                extra_const.append(C.set_to_mask(C.B3_s(Z_act[i], Z_act[j], Zx, 5)) & cf_mask)
    piv_f2 = C.rref_masks(list(piv_u_base.values()) + [m for m in extra_const if m])

    # Project all polynomial rows (D1, Q2, D2) and target modulo piv_f2!
    poly_rows = []
    for i in range(150):
        r = red_poly_row_by_f2_pivs(dir_deriv_1_f2x(AP, Pinv, C0, 1 << i, cf_set), piv_f2)
        if r: poly_rows.append(r)
    for raw in dir_deriv_Q2_f2x(AP, Pinv, C0, cf_set):
        r = red_poly_row_by_f2_pivs(raw, piv_f2)
        if r: poly_rows.append(r)
    dMs = [Y_to_dM_f2x(AP, Pinv, c) for c in (basis_masks + C.gauge10)]
    for i in range(len(dMs)):
        r = red_poly_row_by_f2_pivs(dir_deriv_2_f2x(C0_2, dMs[i], dMs[i], cf_set), piv_f2)
        if r: poly_rows.append(r)
        for j in range(i + 1, len(dMs)):
            r = red_poly_row_by_f2_pivs(dir_deriv_2_f2x(C0_2, dMs[i], dMs[j], cf_set), piv_f2)
            if r: poly_rows.append(r)

    target = red_poly_row_by_f2_pivs({m: v for m, v in d2.items() if m in cf_set}, piv_f2)

    # Deduplicate poly_rows and do RREF over F_2(x)!
    # Sort poly_rows by length (sparsest first!) for speed and low degree!
    poly_rows.sort(key=lambda r: (len(r), max(v.bit_length() for v in r.values())))
    piv_rf = {}  # col -> dict {c2: (num, den)} with piv_rf[col][col] = (1, 1)
    for pr in poly_rows:
        r = {c: (v, 1) for c, v in pr.items()}
        while r:
            col = min(r.keys())
            val = r[col]
            if col in piv_rf:
                prow = piv_rf[col]
                for c2, v2 in prow.items():
                    nv = rf_add(r.get(c2, (0, 1)), rf_mul(val, v2))
                    if nv[0]: r[c2] = nv
                    else: r.pop(c2, None)
            else:
                piv_rf[col] = {c2: rf_div(v2, val) for c2, v2 in r.items()}
                break
    # Back-substitute piv_rf to full RREF!
    for col in sorted(piv_rf.keys(), reverse=True):
        prow = piv_rf[col]
        for c2 in list(piv_rf.keys()):
            if c2 < col and col in piv_rf[c2]:
                fac = piv_rf[c2][col]
                row2 = piv_rf[c2]
                for c3, v3 in prow.items():
                    nv = rf_add(row2.get(c3, (0, 1)), rf_mul(fac, v3))
                    if nv[0]: row2[c3] = nv
                    else: row2.pop(c3, None)

    # Now reduce target modulo piv_rf!
    # Every non-pivot column `fc` where `rem[fc] != 0` gives an EXACT dual vector w_{fc}(x) in F_2(x)^N:
    #   w_{fc}[fc] = 1, w_{fc}[pcol] = piv_rf[pcol].get(fc, 0) for pcol in piv_rf, and
    #   for pcol in piv_f2: w_{fc} automatically satisfies piv_f2 * w_{fc} = 0 on the quotient!
    # Clearing denominator D_{fc}(x) of w_{fc}(x) gives a POLYNOMIAL vector W_{fc}(x) such that:
    #   poly_row . W_{fc}(x) == 0  IDENTICALLY for all poly_rows!
    #   target . W_{fc}(x) == D_{fc}(x) * rem[fc]  (a polynomial in F_2[x]!)
    # Let's compute exact polynomial duals and verify A(x) * W(x) == 0!!
    rem = {c: (v, 1) for c, v in target.items()}
    for col in sorted(piv_rf.keys()):
        if col in rem:
            val = rem[col]
            prow = piv_rf[col]
            for c2, v2 in prow.items():
                nv = rf_add(rem.get(c2, (0, 1)), rf_mul(val, v2))
                if nv[0]: rem[c2] = nv
                else: rem.pop(c2, None)

    g_all = 0
    for fc, (rnum, rden) in rem.items():
        # Compute LCM of denominators of w_{fc} = {fc: (1,1)} union {pcol: piv_rf[pcol][fc]}
        lcm_d = rden
        w_rf = {fc: (1, 1)}
        for pcol, prow in piv_rf.items():
            if fc in prow:
                w_rf[pcol] = prow[fc]
                g = W.poly_gcd(lcm_d, prow[fc][1])
                q, _ = W.poly_divmod(prow[fc][1], g)
                lcm_d = W.poly_mul(lcm_d, q)
        # Clear denominator -> polynomial vector w_poly!
        w_poly = {}
        for c, (n, d) in w_rf.items():
            q, _ = W.poly_divmod(lcm_d, d)
            w_poly[c] = W.poly_mul(n, q)
        # Verify w_poly is orthogonal to EVERY poly_row!
        for pr in poly_rows:
            dot = 0
            for c, pv in pr.items():
                if c in w_poly: dot ^= W.poly_mul(pv, w_poly[c])
            assert dot == 0, "Dual verification failed!"
        # Compute p_fc(x) = target . w_poly
        p_fc = 0
        for c, pv in target.items():
            if c in w_poly: p_fc ^= W.poly_mul(pv, w_poly[c])
        assert p_fc != 0
        g_all = p_fc if g_all == 0 else W.poly_gcd(g_all, p_fc)
        if g_all == 1:
            break  # Already proved for ALL x in F_2_bar with 0 exceptions!!

    print(f"  {name:10s} [l_q0=0, ALL x in F_2_bar!]: poly_rank={len(piv_rf):3d}, rem_cols={len(rem):2d}, "
          f"GCD_EXCEPTIONS = {W.poly_str(g_all)} ({time.time()-t0:.2f}s)")
    return g_all

X2 = 1 << 2
curves_7 = [
    ("C2_comp7",  2, dict(c3=0, c2=X2, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0), [0,0,1,0,1,1]),
    ("C1_comp1",  1, dict(c3=0, c2=0, c1=0, l32=0, l31=0, l30=1, l21=X2, l20=0, l10=0), [0,0,1,1,1,1]),
    ("C1_comp9",  1, dict(c3=0, c2=X2, c1=X2^1, l32=0, l31=0, l30=1, l21=1, l20=0, l10=0), [0,0,1,1,0,0]),
    ("C1_comp10", 1, dict(c3=0, c2=X2, c1=X2^1, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0), [0,0,1,1,0,1]),
    ("C1_comp12", 1, dict(c3=0, c2=1, c1=X2, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0), [0,0,1,0,1,1]),
    ("C1_comp14", 1, dict(c3=0, c2=X2, c1=1, l32=0, l31=0, l30=1, l21=X2, l20=0, l10=0), [0,0,1,1,1,1]),
    ("C1_comp15", 1, dict(c3=0, c2=X2, c1=1, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0), [0,0,1,1,1,1]),
]

if __name__ == "__main__":
    univ_cache = {}
    for name, ks, vals, q_nz in curves_7:
        prove_curve_f2x(name, ks, vals, q_nz, univ_cache)
