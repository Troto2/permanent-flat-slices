"""Prove ALL 5 fixed-v_iso branches (lead=1: (0,1,1,1); lead=0: (1,1,1,0),(1,1,0,1),(1,0,1,1),(1,1,1,1))
across all 7 polynomial curves over ALL x in F_2_bar via exact F_2[x] dual-witness certificates!
Also covers C1_comp12's special l0=l1=0, l3!=0 (lead=2 and lead=1) branches.
"""
import time
import pi4_cf_core as C
import witt_poly_pi4 as W
import prove_7_poly_curves_l_q0 as P7

blocks6 = P7.blocks6
other12 = P7.other12
cf_mask = P7.cf_mask
cf_set = P7.cf_set

def prove_curve_basis_f2x(name, ks, vals, basis_masks, base_key, univ_cache, P_cache):
    t0 = time.time()
    basis_masks = list(C.rref_masks(basis_masks).values())
    Z_act = [C.compute_Z(m, 5) for m in basis_masks]

    if base_key not in univ_cache:
        y2_p = set()
        for i in range(len(Z_act)):
            y2_p.add(P7._solve_L_mask(C.set_to_mask(C.e2_s(Z_act[i], 5))))
            for j in range(i + 1, len(Z_act)):
                y2_p.add(P7._solve_L_mask(C.set_to_mask(C.B2_s(Z_act[i], Z_act[j], 5))))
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
        bu.extend(P7.exact_e4_span_f2(Z_act, cf_mask))
        univ_cache[base_key] = (C.rref_masks(bu), piv_y2, Z_y2_u)

    piv_u_base, piv_y2, Z_y2_u = univ_cache[base_key]

    pkey = (ks, tuple(sorted(vals.items())))
    if pkey not in P_cache:
        P = W.build_P_f2x(ks, vals)
        d1, d2, AP, Pinv, C0, C0_2 = W.oddperm_w2_poly_and_derivs(P)
        d1_rows = [P7.dir_deriv_1_f2x(AP, Pinv, C0, 1 << i, cf_set) for i in range(150)]
        d1_rows = [r for r in d1_rows if r]
        q2_rows = P7.dir_deriv_Q2_f2x(AP, Pinv, C0, cf_set)
        P_cache[pkey] = (d1, d2, AP, Pinv, C0, C0_2, d1_rows, q2_rows)
    d1, d2, AP, Pinv, C0, C0_2, d1_rows, q2_rows = P_cache[pkey]

    extra_const = []
    p_tmp = dict(piv_y2)
    d1_y2_ex = []
    for mid in d1.keys():
        ym = P7._solve_L_mask(1 << mid)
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

    poly_rows = []
    for raw in d1_rows:
        r = P7.red_poly_row_by_f2_pivs(raw, piv_f2)
        if r: poly_rows.append(r)
    for raw in q2_rows:
        r = P7.red_poly_row_by_f2_pivs(raw, piv_f2)
        if r: poly_rows.append(r)
    dMs = [P7.Y_to_dM_f2x(AP, Pinv, c) for c in (basis_masks + C.gauge10)]
    for i in range(len(dMs)):
        r = P7.red_poly_row_by_f2_pivs(P7.dir_deriv_2_f2x(C0_2, dMs[i], dMs[i], cf_set), piv_f2)
        if r: poly_rows.append(r)
        for j in range(i + 1, len(dMs)):
            r = P7.red_poly_row_by_f2_pivs(P7.dir_deriv_2_f2x(C0_2, dMs[i], dMs[j], cf_set), piv_f2)
            if r: poly_rows.append(r)

    target = P7.red_poly_row_by_f2_pivs({m: v for m, v in d2.items() if m in cf_set}, piv_f2)
    poly_rows.sort(key=lambda r: (len(r), max(v.bit_length() for v in r.values())))
    piv_rf = {}
    for pr in poly_rows:
        r = {c: (v, 1) for c, v in pr.items()}
        while r:
            col = min(r.keys()); val = r[col]
            if col in piv_rf:
                prow = piv_rf[col]
                for c2, v2 in prow.items():
                    nv = P7.rf_add(r.get(c2, (0, 1)), P7.rf_mul(val, v2))
                    if nv[0]: r[c2] = nv
                    else: r.pop(c2, None)
            else:
                piv_rf[col] = {c2: P7.rf_div(v2, val) for c2, v2 in r.items()}; break
    for col in sorted(piv_rf.keys(), reverse=True):
        prow = piv_rf[col]
        for c2 in list(piv_rf.keys()):
            if c2 < col and col in piv_rf[c2]:
                fac = piv_rf[c2][col]; row2 = piv_rf[c2]
                for c3, v3 in prow.items():
                    nv = P7.rf_add(row2.get(c3, (0, 1)), P7.rf_mul(fac, v3))
                    if nv[0]: row2[c3] = nv
                    else: row2.pop(c3, None)
    rem = {c: (v, 1) for c, v in target.items()}
    for col in sorted(piv_rf.keys()):
        if col in rem:
            val = rem[col]; prow = piv_rf[col]
            for c2, v2 in prow.items():
                nv = P7.rf_add(rem.get(c2, (0, 1)), P7.rf_mul(val, v2))
                if nv[0]: rem[c2] = nv
                else: rem.pop(c2, None)
    if not rem:
        print(f"  {name:34s} dim={len(basis_masks):2d}: rem_cols= 0 (NEED TIGHTER) ({time.time()-t0:.2f}s)")
        return 0
    g_all = 0
    for fc, (rnum, rden) in rem.items():
        lcm_d = rden; w_rf = {fc: (1, 1)}
        for pcol, prow in piv_rf.items():
            if fc in prow:
                w_rf[pcol] = prow[fc]
                g = W.poly_gcd(lcm_d, prow[fc][1]); q, _ = W.poly_divmod(prow[fc][1], g)
                lcm_d = W.poly_mul(lcm_d, q)
        w_poly = {c: W.poly_mul(n, W.poly_divmod(lcm_d, d)[0]) for c, (n, d) in w_rf.items()}
        for pr in poly_rows:
            dot = 0
            for c, pv in pr.items():
                if c in w_poly: dot ^= W.poly_mul(pv, w_poly[c])
            assert dot == 0
        p_fc = 0
        for c, pv in target.items():
            if c in w_poly: p_fc ^= W.poly_mul(pv, w_poly[c])
        assert p_fc != 0
        g_all = p_fc if g_all == 0 else W.poly_gcd(g_all, p_fc)
        if g_all == 1: break
    print(f"  {name:34s} dim={len(basis_masks):2d}: rem={len(rem):2d}, GCD={W.poly_str(g_all)} ({time.time()-t0:.2f}s)")
    return g_all

def basis_for_qnz_v2(q_nz, v2):
    basis = [C.diag36[i] for i in other12]
    for b in range(6):
        if q_nz[b]:
            for idx in blocks6[b]: basis.append(C.diag36[idx])
        else:
            m = 0
            for k in range(4):
                if v2[k]: m ^= C.diag36[blocks6[b][k]]
            if m: basis.append(m)
    return basis

if __name__ == "__main__":
    univ_cache = {}
    P_cache = {}
    v2_list = [(0,1,1,1), (1,1,1,0), (1,1,0,1), (1,0,1,1), (1,1,1,1)]
    for name, ks, vals, q_nz in P7.curves_7:
        for v2 in v2_list:
            b = basis_for_qnz_v2(q_nz, v2)
            prove_curve_basis_f2x(f"{name} v2={v2}", ks, vals, b, (tuple(q_nz), v2), univ_cache, P_cache)
    # Also C1_comp12 special l0=l1=0, l3!=0 (lead=2: a2=a3=0, a0=a1, l5=0, v2=(0,0,1,b3) on b3,b4;
    # lead=1: l0=l1=0, free v2=(0,1,b2,b3) on b3, and q_nz on b2,b4,b5)
    c12_vals = P7.curves_7[4][2]
    # lead=2: other12 + (a0=a1 on b2,b4,b5 -> 2 vectors? even looser: allow independent a0=a1 on b2,b4,b5 = 3 vecs) + b3,b4 cols 2,3 = 4 vecs -> 19 dim!
    b_l2 = [C.diag36[i] for i in other12]
    for b in (2, 4, 5): b_l2.append(C.diag36[blocks6[b][0]] ^ C.diag36[blocks6[b][1]])
    for b in (3, 4):
        b_l2.append(C.diag36[blocks6[b][2]]); b_l2.append(C.diag36[blocks6[b][3]])
    prove_curve_basis_f2x("C1_comp12 [l0=l1=0,l3!=0,lead=2]", 1, c12_vals, b_l2, ("c12_l2",), univ_cache, P_cache)
    # lead=1: other12 + b2,b4,b5 full (12) + b3 cols 1,2,3 (3) = 27 dim!
    b_l1 = [C.diag36[i] for i in other12]
    for b in (2, 4, 5):
        for idx in blocks6[b]: b_l1.append(C.diag36[idx])
    for k in (1, 2, 3): b_l1.append(C.diag36[blocks6[3][k]])
    prove_curve_basis_f2x("C1_comp12 [l0=l1=0,l3!=0,lead=1]", 1, c12_vals, b_l1, ("c12_l1",), univ_cache, P_cache)
