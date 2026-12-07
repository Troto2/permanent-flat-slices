import subprocess, time
from itertools import permutations

# Reuse full-degree witnesses for im(L_eff) + E_2^full!
# Wait: since each of the 11 components has ONLY 1 or 2 parameters (t, or (a, b)),
# we can compute Delta_5(A0, P(param)) over F_2[param] DIRECTLY in Python as a dict {monomial_in_t: poly_in_param}!
# That takes 0.05 seconds for ALL 11 components AND is 100% EXACT over F_2_bar!!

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
            piv_full[col] = (vec, c)
            break
    if v == 0:
        ker_all.append(c)

def poly_mul_s(s1, s2):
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
            acc ^= poly_mul_s(Z[a][a], Z[b][b])
            acc ^= poly_mul_s(Z[a][b], Z[b][a])
    return acc

def B2_full(Z1, Z2):
    acc = set()
    for a in range(n):
        for b in range(a + 1, n):
            acc ^= poly_mul_s(Z1[a][a], Z2[b][b])
            acc ^= poly_mul_s(Z2[a][a], Z1[b][b])
            acc ^= poly_mul_s(Z1[a][b], Z2[b][a])
            acc ^= poly_mul_s(Z2[a][b], Z1[b][a])
    return acc

Zfull = [compute_Z_full(t) for t in ker_all]
all_span = list(L_masks)
for i in range(len(Zfull)):
    all_span.append(set_to_mask(e2_full(Zfull[i])))
    for j in range(i + 1, len(Zfull)):
        all_span.append(set_to_mask(B2_full(Zfull[i], Zfull[j])))
piv_span = rref_masks(all_span)
print(f"Full-degree span dim: {len(piv_span)} across {len(mon_to_id)} monomials")

# Now work in GF(2^4) (16 elements, primitive poly x^4 + x + 1) to test generic points of all 11 components!
# Wait: even better, test in exact polynomials over F_2[u, v] using a tiny polynomial class!
# A poly in F_2[u, v] is a frozenset of (deg_u, deg_v) tuples!
def p_add(a, b): return a ^ b
def p_mul(a, b):
    res = set()
    for (u1, v1) in a:
        for (u2, v2) in b:
            k = (u1 + u2, v1 + v2)
            if k in res: res.remove(k)
            else: res.add(k)
    return frozenset(res)

ZERO = frozenset()
ONE = frozenset({(0, 0)})
U = frozenset({(1, 0)})
V = frozenset({(0, 1)})

def p_str(p):
    if not p: return "0"
    terms = []
    for (du, dv) in sorted(p, reverse=True):
        if du == 0 and dv == 0: terms.append("1")
        else:
            s = ""
            if du == 1: s += "u"
            elif du > 1: s += f"u^{du}"
            if dv == 1: s += ("*" if s else "") + "v"
            elif dv > 1: s += ("*" if s else "") + f"v^{dv}"
            terms.append(s)
    return " + ".join(terms)

# Matrix inverse over F_2[u, v] when det(P) = 1 (all our cells have det(P) = 1 identically!)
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
    assert det_poly(P) == ONE
    Pinv = [[ZERO]*n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            sub = [[P[rr][cc] for cc in range(n) if cc != c] for rr in range(n) if rr != r]
            Pinv[c][r] = det_poly(sub)
    return Pinv

A0 = [[ZERO if (r == c and r < 4) else ONE for c in range(n)] for r in range(n)]
odd_perms = [p for p in permutations(range(n)) if sum(1 for i in range(n) for j in range(i+1, n) if p[i] > p[j]) % 2 == 1]

def build_P_poly(kstar, vals):
    P = [[ZERO]*n for _ in range(n)]
    other_cols = [c for c in range(n) if c != kstar]
    for r in range(4):
        P[r][other_cols[r]] = ONE
        for c_idx in range(r):
            P[r][other_cols[c_idx]] = vals[f"l{r}{c_idx}"]
    for r in range(kstar, 4):
        P[r][kstar] = vals[f"c{r}"]
    P[4][kstar] = ONE
    return P

def delta5_poly_dict(P):
    Pinv = inv_poly(P)
    AP = [[ZERO]*n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            acc = ZERO
            for k in range(n):
                if A0[r][k] and P[k][c]:
                    acc = p_add(acc, P[k][c])
            AP[r][c] = acc
    # M_terms[r][c] = list of (t_idx_or_-1, poly_in_uv)
    M_terms = [[[] for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if A0[r][c]:
                M_terms[r][c].append((-1, ONE))
            for e_idx, (i, j) in enumerate(edges):
                val = p_mul(AP[r][i], Pinv[j][c])
                if val:
                    M_terms[r][c].append((e_idx, val))
    res = {}
    for p in odd_perms:
        cur = {(): ONE}
        for c in range(n):
            nxt = {}
            for (t_id, pval) in M_terms[p[c]][c]:
                for m, cval in cur.items():
                    pv = p_mul(cval, pval)
                    if not pv: continue
                    mm = m if t_id == -1 else tuple(sorted(m + (t_id,)))
                    if mm in nxt:
                        nv = p_add(nxt[mm], pv)
                        if nv: nxt[mm] = nv
                        else: del nxt[mm]
                    else:
                        nxt[mm] = pv
            cur = nxt
            if not cur: break
        for m, val in cur.items():
            if m in res:
                nv = p_add(res[m], val)
                if nv: res[m] = nv
                else: del res[m]
            else:
                res[m] = val
    res.pop((), None)
    return res

# Check if Delta_5(u, v) lies in span(piv_span) -> reduce each monomial's coefficient vector mod piv_span!
# For any monomial m NOT in mon_to_id, its poly coeff must be 0!
# For monomials in mon_to_id, reduce the vector of polys mod piv_span!
def check_component(name, kstar, vals, extra_rel=None):
    P = build_P_poly(kstar, vals)
    dd = delta5_poly_dict(P)
    # Collect constraints (polys in u, v that must vanish)
    eqs = set()
    known = {}
    for m, pv in dd.items():
        if m not in mon_to_id:
            eqs.add(pv)
        else:
            known[mon_to_id[m]] = pv
    # Reduce known mod piv_span
    for col in sorted(piv_span.keys()):
        if col in known:
            pv = known[col]
            row = piv_span[col]
            # subtract pv * row
            r_tmp = row
            while r_tmp:
                lsb = r_tmp & -r_tmp
                c2 = lsb.bit_length() - 1
                r_tmp ^= lsb
                if c2 in known:
                    nv = p_add(known[c2], pv)
                    if nv: known[c2] = nv
                    else: del known[c2]
                else:
                    known[c2] = pv
    for col, pv in known.items():
        eqs.add(pv)
    eqs.discard(ZERO)
    if not eqs:
        print(f"{name:12s}: SURVIVES IDENTICALLY! (0 obstruction eqs in full deg 1..5)")
    else:
        # Print simplified equations (and if extra_rel like u*v + u + v = 0, use Singular to check!)
        eq_strs = sorted(set(p_str(e) for e in eqs))
        if extra_rel:
            s_code = f"ring R = 2, (u, v), dp; ideal I = {extra_rel}, " + ", ".join(eq_strs) + "; ideal G = slimgb(I); G; quit;"
        else:
            s_code = f"ring R = 2, (u, v), dp; ideal I = " + ", ".join(eq_strs) + "; ideal G = slimgb(I); G; quit;"
        res = subprocess.run(["Singular", "-q", "-c", s_code], capture_output=True, text=True)
        gout = " | ".join(line.strip() for line in res.stdout.strip().splitlines() if line.strip())
        print(f"{name:12s}: {len(eq_strs)} eqs -> slimgb: {gout}")

# The 11 positive-dimensional components from decomp_C{2,1,0}:
# C_2 Comp 7 (dim 1, param c2 = u): c3=0, l32=0, l31=0, l30=1, l21=0, l20=0, l10=0
check_component("C2_comp7", 2, dict(c3=ZERO, c2=U, l32=ZERO, l31=ZERO, l30=ONE, l21=ZERO, l20=ZERO, l10=ZERO))
# C_1 Comp 1 (dim 1, param l21 = u): c3=0,c2=0,c1=0,l32=0,l31=0,l30=1,l20=0,l10=0
check_component("C1_comp1", 1, dict(c3=ZERO, c2=ZERO, c1=ZERO, l32=ZERO, l31=ZERO, l30=ONE, l21=U, l20=ZERO, l10=ZERO))
# C_1 Comp 7 (dim 1, param l32 = u): c3=0,c2=0,c1=1,l31=0,l30=0,l21=0,l20=0,l10=1
check_component("C1_comp7", 1, dict(c3=ZERO, c2=ZERO, c1=ONE, l32=U, l31=ZERO, l30=ZERO, l21=ZERO, l20=ZERO, l10=ONE))
# C_1 Comp 8 (dim 1, deg 2: l21*c2+l21+c2=0, c1=c2+1, let l21=u, c2=v, rel u*v+u+v):
check_component("C1_comp8", 1, dict(c3=ZERO, c2=V, c1=p_add(V,ONE), l32=ZERO, l31=ZERO, l30=ONE, l21=U, l20=ZERO, l10=ZERO), extra_rel="u*v+u+v")
# C_1 Comp 9 (dim 1, param c2=u, c1=u+1, l21=1):
check_component("C1_comp9", 1, dict(c3=ZERO, c2=U, c1=p_add(U,ONE), l32=ZERO, l31=ZERO, l30=ONE, l21=ONE, l20=ZERO, l10=ZERO))
# C_1 Comp 10 (dim 1, param c2=u, c1=u+1, l21=0):
check_component("C1_comp10", 1, dict(c3=ZERO, c2=U, c1=p_add(U,ONE), l32=ZERO, l31=ZERO, l30=ONE, l21=ZERO, l20=ZERO, l10=ZERO))
# C_1 Comp 12 (dim 1, param c1=u, c2=1, l21=0):
check_component("C1_comp12", 1, dict(c3=ZERO, c2=ONE, c1=U, l32=ZERO, l31=ZERO, l30=ONE, l21=ZERO, l20=ZERO, l10=ZERO))
# C_1 Comp 13 (dim 1, deg 2: l21*c1+1=0, c2=1, let l21=u, c1=v, rel u*v+1):
check_component("C1_comp13", 1, dict(c3=ZERO, c2=ONE, c1=V, l32=ZERO, l31=ZERO, l30=ONE, l21=U, l20=ZERO, l10=ZERO), extra_rel="u*v+1")
# C_1 Comp 14 (dim 1, param c2=u, c1=1, l21=u):
check_component("C1_comp14", 1, dict(c3=ZERO, c2=U, c1=ONE, l32=ZERO, l31=ZERO, l30=ONE, l21=U, l20=ZERO, l10=ZERO))
# C_1 Comp 15 (dim 1, param c2=u, c1=1, l21=0):
check_component("C1_comp15", 1, dict(c3=ZERO, c2=U, c1=ONE, l32=ZERO, l31=ZERO, l30=ONE, l21=ZERO, l20=ZERO, l10=ZERO))
# C_0 Comp 6 (dim 2, params c0=u, l32=v, c1=u+1, c3=0,c2=0,l31=0,l30=0,l21=0,l20=0,l10=1):
check_component("C0_comp6", 0, dict(c3=ZERO, c2=ZERO, c1=p_add(U,ONE), c0=U, l32=V, l31=ZERO, l30=ZERO, l21=ZERO, l20=ZERO, l10=ONE))
