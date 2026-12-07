import subprocess
from itertools import permutations

# Compute exact full-degree 50 quadratic equations for e_2(P Y_1) = Delta_5 mod im(L_eff) on the 7 surviving isolated points!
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

piv_q = rref_masks(gauge_vecs)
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

piv_L_full = rref_masks(L_masks)
def red_L_full(s):
    v = set_to_mask(s)
    for col in sorted(piv_L_full.keys()):
        if (v >> col) & 1:
            v ^= piv_L_full[col]
    return v

Zt = [compute_Z_full(t) for t in trans_basis]
active = [i for i in range(len(Zt)) if red_L_full(e2_full(Zt[i])) != 0 or any(red_L_full(B2_full(Zt[i], Zt[j])) != 0 for j in range(len(Zt)) if j != i)]
Za = [Zt[i] for i in active]
m_act = len(active)
print(f"Active trans vars (full deg): {m_act} / 39")

e2_dict = {}
for i in range(m_act):
    v = red_L_full(e2_full(Za[i]))
    if v: e2_dict[(i, i)] = v
    for j in range(i + 1, m_act):
        v = red_L_full(B2_full(Za[i], Za[j]))
        if v: e2_dict[(i, j)] = v

piv_E2 = rref_masks(list(e2_dict.values()))
e2_piv_cols = sorted(piv_E2.keys())
print(f"Full-deg E_2 dim: {len(e2_piv_cols)}")

quad_forms = []
for c in e2_piv_cols:
    terms = [pair for pair, v in e2_dict.items() if (v >> c) & 1]
    quad_forms.append(terms)

ring_vars = ",".join(f"y{i}" for i in range(m_act))
q_strs = [" + ".join(f"y{i}*y{j}" for (i, j) in qf) for qf in quad_forms]

# Import delta5_full_set from check_full_deg_e2
from check_full_deg_e2 import build_P_point, delta5_full_set

pts7 = [
    ("C3_1", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C3_2", 3, dict(c3=0,l32=0,l31=0,l30=1,l21=0,l20=0,l10=0)),
    ("C2_1", 2, dict(c3=0,c2=1,l32=1,l31=1,l30=0,l21=0,l20=0,l10=0)),
    ("C2_2", 2, dict(c3=1,c2=0,l32=1,l31=0,l30=0,l21=1,l20=0,l10=0)),
    ("C2_5", 2, dict(c3=0,c2=1,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C2_6", 2, dict(c3=0,c2=0,l32=0,l31=0,l30=1,l21=1,l20=0,l10=0)),
    ("C0_3", 0, dict(c3=0,c2=0,c1=1,c0=0,l32=0,l31=0,l30=0,l21=0,l20=1,l10=0)),
]

for name, ks, vals in pts7:
    P = build_P_point(ks, vals)
    ds = delta5_full_set(P)
    dv = red_L_full(ds)
    rhs = [(dv >> col) & 1 for col in e2_piv_cols]
    nz_rhs = sum(rhs)
    s_lines = [f"ring R = 2, ({ring_vars}), dp;", "ideal I = 0;"]
    for idx_q, qs in enumerate(q_strs):
        if rhs[idx_q] == 1:
            s_lines.append(f"I = I, ({qs} + 1);")
        else:
            s_lines.append(f"I = I, ({qs});")
    s_lines.append("ideal G = slimgb(I);")
    s_lines.append('printf("%s (nz_rhs=%s): G[1]=%s, dim=%s", "' + name + '", ' + str(nz_rhs) + ', G[1], dim(G));')
    s_lines.append("quit;")
    with open("_tmp_pt7.sing", "w") as f:
        f.write("\n".join(s_lines) + "\n")
    res = subprocess.run(["Singular", "-q", "_tmp_pt7.sing"], capture_output=True, text=True)
    print(res.stdout.strip())
