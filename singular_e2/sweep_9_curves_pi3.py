"""Sweep all 9 surviving 1-parameter curves at order pi^3 (mod pi^4) symbolically over F_2_bar!"""
import subprocess, time, re
from collections import Counter
from itertools import permutations
import pi4_cf_core as C

import os
import shutil
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")
t0 = time.time()

# Precompute piv_univ and cub36_raw
Z39 = [C.compute_Z(c, 5) for c in C.trans39]
Dd36 = [[C.Zd36[i][a][a] for a in range(5)] for i in range(36)]
bad_univ = [1] + C.L_masks + [C.set_to_mask(C.B2_s(C.Zd36[i], Z39[j], 5)) for i in range(36) for j in range(39)]
piv_univ = C.rref_masks(bad_univ)

def solve_L_full_s(s):
    v = C.set_to_mask(s); y = 0
    for col in sorted(C.piv_L.keys()):
        if (v >> col) & 1: v ^= C.piv_L[col][0]; y ^= C.piv_L[col][1]
    return v, y

Z_y2q = {}
for i in range(36):
    _, y2p = solve_L_full_s(C.e2_s(C.Zd36[i], 5))
    if y2p: Z_y2q[(i, i)] = C.compute_Z(y2p, 5)
    for j in range(i + 1, 36):
        _, y2p = solve_L_full_s(C.B2_s(C.Zd36[i], C.Zd36[j], 5))
        if y2p: Z_y2q[(i, j)] = C.compute_Z(y2p, 5)

cub36_raw = {}
def add_c(i, j, k, m):
    if not m: return
    key = tuple(sorted((i, j, k)))
    cub36_raw[key] = cub36_raw.get(key, 0) ^ m

for a in range(5):
    ia = [i for i in range(36) if Dd36[i][a]]
    for b in range(a + 1, 5):
        ib = [j for j in range(36) if Dd36[j][b]]
        for c in range(b + 1, 5):
            ic = [k for k in range(36) if Dd36[k][c]]
            for i in ia:
                for j in ib:
                    sab = C.poly_mul_s(Dd36[i][a], Dd36[j][b], 5)
                    for k in ic:
                        add_c(i, j, k, C.red_piv(piv_univ, C.set_to_mask(C.poly_mul_s(sab, Dd36[k][c], 5))))
for (i, j), Zy in Z_y2q.items():
    for k in range(36):
        s = C.B2_s(C.Zd36[k], Zy, 5)
        if s: add_c(i, j, k, C.red_piv(piv_univ, C.set_to_mask(s)))
cub36_raw = {k: v for k, v in cub36_raw.items() if v}

# Also precompute B2(Zd36[i], Z_y2(mon_id)) for monomials in pi2_univ_mask!
# Actually for each curve, y2_const(u,v) is a linear combination of solve_L(mon) with coeffs in F_2[u,v]!
# So precompute Z_y2_of_mon[mid] for every mid in pi2_univ_mask!
Z_y2_mon = {}
tmp = C.pi2_univ_mask
while tmp:
    lsb = tmp & -tmp; mid = lsb.bit_length() - 1; tmp ^= lsb
    if mid == 0: continue
    v = 1 << mid; y = 0
    for col in sorted(C.piv_L.keys()):
        if (v >> col) & 1: v ^= C.piv_L[col][0]; y ^= C.piv_L[col][1]
    if y:
        Z_y2_mon[mid] = C.compute_Z(y, 5)

# Precompute B2_y2_mon[(i, mid)] = red_piv(piv_univ, set_to_mask(B2_s(Zd36[i], Z_y2_mon[mid], 5)))
B2_y2_mon = {}
for mid, Zy in Z_y2_mon.items():
    for i in range(36):
        m = C.red_piv(piv_univ, C.set_to_mask(C.B2_s(C.Zd36[i], Zy, 5)))
        if m: B2_y2_mon[(i, mid)] = m

print(f"Precomputed universal pi^3 data in {time.time()-t0:.2f}s")

# Poly arithmetic in F_2[u, v]
ZERO = frozenset(); ONE = frozenset({(0, 0)}); U = frozenset({(1, 0)}); V = frozenset({(0, 1)})
def p_add(a, b): return a ^ b
def p_mul(a, b):
    res = set()
    for (u1, v1) in a:
        for (u2, v2) in b:
            k = (u1 + u2, v1 + v2)
            if k in res: res.remove(k)
            else: res.add(k)
    return frozenset(res)

def det_poly(M):
    m = len(M)
    if m == 1: return M[0][0]
    if m == 2: return p_add(p_mul(M[0][0], M[1][1]), p_mul(M[0][1], M[1][0]))
    res = ZERO
    for c in range(m):
        if M[0][c]:
            sub = [[M[r][k] for k in range(m) if k != c] for r in range(1, m)]
            res = p_add(res, p_mul(M[0][c], det_poly(sub)))
    return res

def inv_poly(P):
    Pinv = [[ZERO]*5 for _ in range(5)]
    for r in range(5):
        for c in range(5):
            sub = [[P[rr][cc] for cc in range(5) if cc != c] for rr in range(5) if rr != r]
            Pinv[c][r] = det_poly(sub)
    return Pinv

A0 = [[ZERO if (r == c and r < 4) else ONE for c in range(5)] for r in range(5)]
odd_perms = [p for p in permutations(range(5)) if sum(1 for i in range(5) for j in range(i+1, 5) if p[i] > p[j]) % 2 == 1]

def build_P_poly(kstar, vals):
    P = [[ZERO]*5 for _ in range(5)]
    other_cols = [c for c in range(5) if c != kstar]
    for r in range(4):
        P[r][other_cols[r]] = ONE
        for c_idx in range(r): P[r][other_cols[c_idx]] = vals[f"l{r}{c_idx}"]
    for r in range(kstar, 4): P[r][kstar] = vals[f"c{r}"]
    P[4][kstar] = ONE
    return P

def delta5_and_C0_poly(P):
    Pinv = inv_poly(P)
    AP = [[ZERO]*5 for _ in range(5)]
    for r in range(5):
        for c in range(5):
            acc = ZERO
            for k in range(5):
                if A0[r][k] and P[k][c]: acc = p_add(acc, P[k][c])
            AP[r][c] = acc
    M_terms = [[[] for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for c in range(5):
            if A0[r][c]: M_terms[r][c].append((-1, ONE))
            for e_idx, (i, j) in enumerate(C.edges):
                val = p_mul(AP[r][i], Pinv[j][c])
                if val: M_terms[r][c].append((e_idx, val))
    ds = {}
    C0 = [[{} for _ in range(5)] for _ in range(5)]
    for p in odd_perms:
        cur = {(): ONE}
        for c in range(5):
            nxt = {}
            for (t_id, pval) in M_terms[p[c]][c]:
                for m, cval in cur.items():
                    pv = p_mul(cval, pval)
                    if not pv: continue
                    mm = m if t_id == -1 else tuple(sorted(m + (t_id,)))
                    nv = p_add(nxt.get(mm, ZERO), pv)
                    if nv: nxt[mm] = nv
                    else: nxt.pop(mm, None)
            cur = nxt
            if not cur: break
        for m, val in cur.items():
            nv = p_add(ds.get(m, ZERO), val)
            if nv: ds[m] = nv
            else: ds.pop(m, None)
        for c in range(5):
            cur = {(): ONE}
            for k in range(5):
                if k == c: continue
                nxt = {}
                for (t_id, pval) in M_terms[p[k]][k]:
                    for m, cval in cur.items():
                        if t_id != -1 and len(m) >= 4: continue
                        pv = p_mul(cval, pval)
                        if not pv: continue
                        mm = m if t_id == -1 else tuple(sorted(m + (t_id,)))
                        nv = p_add(nxt.get(mm, ZERO), pv)
                        if nv: nxt[mm] = nv
                        else: nxt.pop(mm, None)
                cur = nxt
                if not cur: break
            for m, val in cur.items():
                nv = p_add(C0[p[c]][c].get(m, ZERO), val)
                if nv: C0[p[c]][c][m] = nv
                else: C0[p[c]][c].pop(m, None)
    ds.pop((), None)
    return ds, AP, Pinv, C0

def red_piv_poly(pivs, pdict):
    d = dict(pdict)
    for col in sorted(pivs.keys()):
        if col in d:
            pv = d[col]
            r = pivs[col]
            while r:
                lsb = r & -r; c2 = lsb.bit_length() - 1; r ^= lsb
                nv = p_add(d.get(c2, ZERO), pv)
                if nv: d[c2] = nv
                else: d.pop(c2, None)
    return d

def dir_deriv_poly(AP, Pinv, C0, c_mask):
    acc = {}
    for idx in range(150):
        if (c_mask >> idx) & 1:
            e = idx // C.num_pairs; u, v = C.pairs_le[idx % C.num_pairs]
            s_uv = {}
            for r in range(5):
                if not AP[r][v]: continue
                for c in range(5):
                    if not Pinv[u][c] or not C0[r][c]: continue
                    fac = p_mul(AP[r][v], Pinv[u][c])
                    if not fac: continue
                    for m, pv in C0[r][c].items():
                        if len(m) + 1 > 5: continue
                        nv = p_add(s_uv.get(m, ZERO), p_mul(fac, pv))
                        if nv: s_uv[m] = nv
                        else: s_uv.pop(m, None)
            for m, pv in s_uv.items():
                mm = tuple(sorted(m + (e,)))
                mid = C.mon_to_id[mm]
                nv = p_add(acc.get(mid, ZERO), pv)
                if nv: acc[mid] = nv
                else: acc.pop(mid, None)
    return acc

# Multi-var poly in F_2[vars]: frozenset of sorted tuples of var strings
def mp_add(a, b): return a ^ b
def mp_mul(a, b):
    res = set()
    for t1 in a:
        for t2 in b:
            nt = tuple(sorted(t1 + t2))
            if nt in res: res.remove(nt)
            else: res.add(nt)
    return frozenset(res)

def uv_to_mp(pv):
    res = set()
    for (du, dv) in pv:
        res.add(("u",)*du + ("v",)*dv)
    return frozenset(res)

def fmt_mon(tup):
    if not tup: return "1"
    cnt = Counter(tup)
    return "*".join(f"{v}^{cnt[v]}" if cnt[v] > 1 else v for v in sorted(cnt.keys()))

def mp_str(p):
    if not p: return "0"
    return " + ".join(fmt_mon(t) for t in sorted(p))

def q_str(vs):
    return " + ".join(fmt_mon(tuple(sorted((vs[i], vs[j])))) for i in range(4) for j in range(i, 4))

def run_ms(vlist, eqs, fname, timeout_s=10):
    t1 = time.time()
    with open(fname + ".ms", "w") as f:
        f.write(", ".join(vlist) + "\n2\n" + ",\n".join(eqs) + "\n")
    res = subprocess.run(["timeout", str(timeout_s), MSOLVE, "-t", "2", "-g", "2", "-f", fname + ".ms", "-o", fname + ".out"], capture_output=True, text=True)
    if res.returncode == 124:
        return "TIMEOUT", [], time.time() - t1
    with open(fname + ".out") as f:
        ol = [ln.strip() for ln in f if not ln.startswith("#") and ln.strip()]
    return "OK", ol, time.time() - t1

blocks6 = [[3,4,5,6],[7,8,9,10],[11,12,13,14],[18,19,20,21],[22,23,24,25],[29,30,31,32]]
other12 = [0,1,2, 15,16,17, 26,27,28, 33,34,35]

# s_exprs: list of 6 mp expressions for sqrt(q_b(u,v)), plus extra_vars and extra_rels!
# Notice for q_b that are NOT squares in F_2[u], we can introduce s3 with s3^2 + q_3(u) = 0!
def s_mp(s):
    if s == "0": return frozenset()
    if s == "1": return frozenset({()})
    # parse simple sum of monomials like "u + 1"
    acc = set()
    for term in s.split("+"):
        term = term.strip()
        if term == "1": acc.add(())
        else:
            tup = []
            for p in term.split("*"):
                p = p.strip()
                if "^" in p: v, e = p.split("^"); tup.extend([v]*int(e))
                else: tup.append(p)
            acc.add(tuple(sorted(tup)))
    return frozenset(acc)

curves_cfg = [
    ("C2_comp7",  2, dict(c3=ZERO, c2=U, l32=ZERO, l31=ZERO, l30=ONE, l21=ZERO, l20=ZERO, l10=ZERO),
     ["u"], [], ["0", "0", "1", "0", "1", "u + 1"]),
    ("C1_comp1",  1, dict(c3=ZERO, c2=ZERO, c1=ZERO, l32=ZERO, l31=ZERO, l30=ONE, l21=U, l20=ZERO, l10=ZERO),
     ["u", "s3"], ["s3^2 + u"], ["0", "0", "1", "s3", "1", "u + 1"]),
    ("C1_comp8",  1, dict(c3=ZERO, c2=V, c1=p_add(V,ONE), l32=ZERO, l31=ZERO, l30=ONE, l21=U, l20=ZERO, l10=ZERO),
     ["u", "v"], ["u*v + u + v"], ["0", "0", "1", "v", "0", "u + 1"]),
    ("C1_comp9",  1, dict(c3=ZERO, c2=U, c1=p_add(U,ONE), l32=ZERO, l31=ZERO, l30=ONE, l21=ONE, l20=ZERO, l10=ZERO),
     ["u", "s3"], ["s3^2 + u^2 + u"], ["0", "0", "1", "s3", "0", "0"]),
    ("C1_comp10", 1, dict(c3=ZERO, c2=U, c1=p_add(U,ONE), l32=ZERO, l31=ZERO, l30=ONE, l21=ZERO, l20=ZERO, l10=ZERO),
     ["u", "s3"], ["s3^2 + u^3 + u^2"], ["0", "0", "1", "s3", "0", "1"]),
    ("C1_comp12", 1, dict(c3=ZERO, c2=ONE, c1=U, l32=ZERO, l31=ZERO, l30=ONE, l21=ZERO, l20=ZERO, l10=ZERO),
     ["u"], [], ["0", "0", "1", "0", "u", "1"]),
    ("C1_comp13", 1, dict(c3=ZERO, c2=ONE, c1=V, l32=ZERO, l31=ZERO, l30=ONE, l21=U, l20=ZERO, l10=ZERO),
     ["u", "v", "s3"], ["u*v + 1", "s3^2 + v + 1"], ["0", "0", "1", "s3", "v", "u + 1"]),
    ("C1_comp14", 1, dict(c3=ZERO, c2=U, c1=ONE, l32=ZERO, l31=ZERO, l30=ONE, l21=U, l20=ZERO, l10=ZERO),
     ["u", "s3"], ["s3^2 + u^3 + u^2"], ["0", "0", "1", "s3", "u", "u + 1"]),
    ("C1_comp15", 1, dict(c3=ZERO, c2=U, c1=ONE, l32=ZERO, l31=ZERO, l30=ONE, l21=ZERO, l20=ZERO, l10=ZERO),
     ["u", "s3"], ["s3^2 + u^3 + u^2"], ["0", "0", "1", "s3", "u", "1"]),
]

if __name__ == "__main__":
    for name, ks, vals, pvars, prels, s_strs in curves_cfg:
        P = build_P_poly(ks, vals)
        ds, AP, Pinv, C0 = delta5_and_C0_poly(P)
        ds_red = red_piv_poly(piv_univ, {C.mon_to_id[m]: pv for m, pv in ds.items()})
        # Forbidden bits: any bit hit by gauge10 or ds_red
        forb = set(ds_red.keys())
        for gm in C.gauge10:
            forb.update(red_piv_poly(piv_univ, dir_deriv_poly(AP, Pinv, C0, gm)).keys())
        # Linear terms on diag36: B2(Zd36[i], Z_y2c(u,v)) + dd36[i](u,v) mod piv_univ
        lin36 = [{} for _ in range(36)]
        for i in range(36):
            ddp = red_piv_poly(piv_univ, dir_deriv_poly(AP, Pinv, C0, C.diag36[i]))
            for mid, pv in ddp.items():
                if mid not in forb:
                    lin36[i][mid] = p_add(lin36[i].get(mid, ZERO), pv)
            for d_m, pv in ds.items():
                d_mid = C.mon_to_id[d_m]
                bm = B2_y2_mon.get((i, d_mid), 0)
                while bm:
                    lsb = bm & -bm; bit = lsb.bit_length() - 1; bm ^= lsb
                    if bit not in forb:
                        lin36[i][bit] = p_add(lin36[i].get(bit, ZERO), pv)
            lin36[i] = {k: v for k, v in lin36[i].items() if v}
    
        # Collect all active bits (not in forb)
        bit_lin = {}
        for i in range(36):
            for bit, pv in lin36[i].items():
                bit_lin.setdefault(bit, []).append((i, uv_to_mp(pv)))
        bit_cub = {}
        for key, mask in cub36_raw.items():
            tmp = mask
            while tmp:
                lsb = tmp & -tmp; bit = lsb.bit_length() - 1; tmp ^= lsb
                if bit not in forb:
                    bit_cub.setdefault(bit, []).append(key)
        all_bits = sorted(set(bit_lin.keys()) | set(bit_cub.keys()))
    
        # Test 1: v2 = 0 (only a0..a3, y12, pvars!)
        s_mps = [s_mp(s) for s in s_strs]
        vmap_0 = {i: frozenset() for i in range(36)}
        for b_idx, blk in enumerate(blocks6):
            for k, idx in enumerate(blk):
                vmap_0[idx] = mp_mul(s_mps[b_idx], frozenset({(f"a{k}",)}))
        for idx in other12:
            vmap_0[idx] = frozenset({(f"y{idx}",)})
    
        eqs_0 = list(prels) + [q_str(["a0","a1","a2","a3"]) + " + 1"]
        for bit in all_bits:
            acc = frozenset()
            for i, pv in bit_lin.get(bit, []):
                if vmap_0[i]: acc = mp_add(acc, mp_mul(pv, vmap_0[i]))
            for (i, j, k) in bit_cub.get(bit, []):
                if vmap_0[i] and vmap_0[j] and vmap_0[k]:
                    acc = mp_add(acc, mp_mul(mp_mul(vmap_0[i], vmap_0[j]), vmap_0[k]))
            if acc:
                eqs_0.append(mp_str(acc))
        vlist_0 = pvars + ["a0","a1","a2","a3"] + [f"y{idx}" for idx in other12]
        # Also test pure (u, v, s3, a) subset first? No, test full v2=0 directly (only 17 vars!)
        st0, ol0, dt0 = run_ms(vlist_0, eqs_0, f"_c9_{name}_v2z", timeout_s=8)
        u_only = [g for g in ol0 if not any(w in g for w in ("a0","a1","a2","a3","y"))]
        print(f"{name:10s} [v2=0, {len(all_bits)} bits, {len(eqs_0)} eqs]: {st0} ({dt0:.2f}s), {len(ol0)}g, u-only={u_only[:3]}")
