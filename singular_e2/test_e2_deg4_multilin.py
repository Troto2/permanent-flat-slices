import subprocess, time
from itertools import combinations_with_replacement, permutations

# Reuse single_deg4_multilin from test_e2_deg4.py logic (import or recompute quickly)
n = 5
edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
edge_idx = {e: idx for idx, e in enumerate(edges)}
num_edges = len(edges)
pairs_le = [(u, v) for u in range(n) for v in range(u, n)]
num_pairs = len(pairs_le)

def gen_monomials(max_deg):
    mons = [()]
    for d in range(1, max_deg + 1):
        mons.extend(combinations_with_replacement(range(num_edges), d))
    return mons

mons4 = gen_monomials(4)
mon4_idx = {m: i for i, m in enumerate(mons4)}
mons5 = gen_monomials(5)
mon5_idx = {m: i for i, m in enumerate(mons5)}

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

piv_full = {}
ker_basis = []
for i, (e, (u, v_end)) in enumerate([(e, p) for e in range(num_edges) for p in pairs_le]):
    vec = 0
    for m in P_mat[u][v_end]:
        mm = tuple(sorted((e,) + m))
        vec ^= (1 << mon5_idx[mm])
    c = 1 << i
    while vec:
        lsb = vec & -vec
        col = lsb.bit_length() - 1
        if col in piv_full:
            pv, pc = piv_full[col]
            vec ^= pv
            c ^= pc
        else:
            piv_full[col] = (vec, c)
            break
    if vec == 0:
        ker_basis.append(c)

def compute_Z_deg(c_mask, max_z_deg):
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
                    if len(mp) + 1 > max_z_deg:
                        continue
                    for e in Y[w][b]:
                        mm = tuple(sorted(mp + (e,)))
                        if mm in acc:
                            acc.remove(mm)
                        else:
                            acc.add(mm)
            Z[a][b] = acc
    return Z

def mul_sets_deg(s1, s2, max_d, midx):
    vec = 0
    for m1 in s1:
        l1 = len(m1)
        for m2 in s2:
            if l1 + len(m2) <= max_d:
                mm = tuple(sorted(m1 + m2))
                vec ^= (1 << midx[mm])
    return vec

def e2_deg(Z, max_d, midx):
    vec = 0
    for a in range(n):
        for b in range(a + 1, n):
            vec ^= mul_sets_deg(Z[a][a], Z[b][b], max_d, midx)
            vec ^= mul_sets_deg(Z[a][b], Z[b][a], max_d, midx)
    return vec

def B2_deg(Z1, Z2, max_d, midx):
    vec = 0
    for a in range(n):
        for b in range(a + 1, n):
            vec ^= mul_sets_deg(Z1[a][a], Z2[b][b], max_d, midx)
            vec ^= mul_sets_deg(Z2[a][a], Z1[b][b], max_d, midx)
            vec ^= mul_sets_deg(Z1[a][b], Z2[b][a], max_d, midx)
            vec ^= mul_sets_deg(Z2[a][b], Z1[b][a], max_d, midx)
    return vec

Zs3 = [compute_Z_deg(c, 3) for c in ker_basis]
L_rows4 = []
for e in range(num_edges):
    for (u, v) in pairs_le:
        vec = 0
        for m in P_mat[u][v]:
            if 1 + len(m) <= 4:
                mm = tuple(sorted((e,) + m))
                vec ^= (1 << mon4_idx[mm])
        L_rows4.append(vec)

all_span4 = list(L_rows4) + [1]
for i in range(len(Zs3)):
    all_span4.append(e2_deg(Zs3[i], 4, mon4_idx))
    for j in range(i + 1, len(Zs3)):
        all_span4.append(B2_deg(Zs3[i], Zs3[j], 4, mon4_idx))

union_mask = 0
for v in all_span4:
    union_mask |= v

single_deg4_multilin = [mons4[i] for i in range(len(mons4)) if len(mons4[i]) == 4 and len(set(mons4[i])) == 4 and not ((union_mask >> i) & 1)]
print(f"Found {len(single_deg4_multilin)} single-monomial multilinear deg-4 universal e=2-inv witnesses!")

# WAIT A SECOND!
# In oddperm_5(A0 + t_e1 B_e1 + t_e2 B_e2 + t_e3 B_e3 + t_e4 B_e4),
# the coefficient of t_e1 t_e2 t_e3 t_e4 is:
# sum_{c=1..5} sum_{r=1..5} A0[r, c] * odd_subperm_4(B_e1, B_e2, B_e3, B_e4 on rows != r, cols != c)
# Even faster in Singular: we already have G3 (dim 0, 1, 1, 2)!
# If we FIRST reduce P, Pinv, AP, and B0..B9 modulo G3 (wait: poly reduction mod G3!),
# then computing coeff4_ml on the reduced matrices is 100x faster!
# Wait: for coeff4_ml(e1, e2, e3, e4), there are 24 permutations of (e1,e2,e3,e4) assigned to 4 columns.
# Let's test 25 well-spread multilinear deg-4 witnesses first on C_3, C_2, C_1, C_0!

sample_ml = single_deg4_multilin[::7][:25] # 25 spread across all 178

# Precompute 24 permutations of (0,1,2,3)
p24 = list(permutations(range(4)))

for kstar in [3, 2, 1, 0]:
    t0 = time.time()
    with open(f"cell_e2_inv_C{kstar}.sing", "r") as f:
        base_code = f.read()
    marker = "ideal G = slimgb(I);"
    prefix = base_code[:base_code.index(marker)]

    extra = """
ideal G3 = slimgb(I);
int idx_b;
for (idx_b = 1; idx_b <= 10; idx_b++) {
  matrix Mb = Blist[idx_b];
  for (r = 1; r <= 5; r++) {
    for (c = 1; c <= 5; c++) {
      Mb[r, c] = reduce(Mb[r, c], G3);
    }
  }
  Blist[idx_b] = Mb;
}
proc coeff4_ml(int e1, int e2, int e3, int e4) {
  matrix M1 = Blist[e1];
  matrix M2 = Blist[e2];
  matrix M3 = Blist[e3];
  matrix M4 = Blist[e4];
  poly res = 0;
  int p, c, k, c1, c2, c3, c4;
  intvec cols;
  for (p = 1; p <= 60; p++) {
    for (c = 1; c <= 5; c++) {
      if (A0[OP[p,c], c] == 1) {
        cols = 0;
        for (k = 1; k <= 5; k++) { if (k != c) { cols = cols, k; } }
        cols = cols[2..5];
        c1 = cols[1]; c2 = cols[2]; c3 = cols[3]; c4 = cols[4];
        // permanent of 4x4 matrix with rows = M1..M4 evaluated at (OP[p,c_j], c_j)
        // Compute via 2x2 Laplace expansion over F_2! (only 6 terms of 2x2 perms!)
        poly a11 = M1[OP[p,c1],c1]; poly a12 = M1[OP[p,c2],c2]; poly a13 = M1[OP[p,c3],c3]; poly a14 = M1[OP[p,c4],c4];
        poly a21 = M2[OP[p,c1],c1]; poly a22 = M2[OP[p,c2],c2]; poly a23 = M2[OP[p,c3],c3]; poly a24 = M2[OP[p,c4],c4];
        poly a31 = M3[OP[p,c1],c1]; poly a32 = M3[OP[p,c2],c2]; poly a33 = M3[OP[p,c3],c3]; poly a34 = M3[OP[p,c4],c4];
        poly a41 = M4[OP[p,c1],c1]; poly a42 = M4[OP[p,c2],c2]; poly a43 = M4[OP[p,c3],c3]; poly a44 = M4[OP[p,c4],c4];
        res = res
          + (a11*a22 + a12*a21)*(a33*a44 + a34*a43)
          + (a11*a23 + a13*a21)*(a32*a44 + a34*a42)
          + (a11*a24 + a14*a21)*(a32*a43 + a33*a42)
          + (a12*a23 + a13*a22)*(a31*a44 + a34*a41)
          + (a12*a24 + a14*a22)*(a31*a43 + a33*a41)
          + (a13*a24 + a14*a23)*(a31*a42 + a32*a41);
      }
    }
  }
  return(res);
}
ideal I4 = G3;
"""
    # Fix local variable declarations inside proc so no redefining warnings!
    extra = extra.replace(
        "  int p, c, k, c1, c2, c3, c4;",
        "  int p, c, k, c1, c2, c3, c4;\n  poly a11,a12,a13,a14,a21,a22,a23,a24,a31,a32,a33,a34,a41,a42,a43,a44;"
    )
    extra = extra.replace("poly a11 =", "a11 =").replace("poly a12 =", "a12 =").replace("poly a13 =", "a13 =").replace("poly a14 =", "a14 =")
    extra = extra.replace("poly a21 =", "a21 =").replace("poly a22 =", "a22 =").replace("poly a23 =", "a23 =").replace("poly a24 =", "a24 =")
    extra = extra.replace("poly a31 =", "a31 =").replace("poly a32 =", "a32 =").replace("poly a33 =", "a33 =").replace("poly a34 =", "a34 =")
    extra = extra.replace("poly a41 =", "a41 =").replace("poly a42 =", "a42 =").replace("poly a43 =", "a43 =").replace("poly a44 =", "a44 =")

    for m in sample_ml:
        extra += f"I4 = I4, reduce(coeff4_ml({m[0]+1},{m[1]+1},{m[2]+1},{m[3]+1}), G3);\n"
    extra += """
I4 = simplify(I4, 2);
ideal G4 = slimgb(I4);
printf("  deg<=4_ml slimgb size = %s, G4[1] = %s, dim = %s, vdim = %s", ncols(G4), G4[1], dim(G4), vdim(G4));
if (dim(G4) >= 0 && dim(G4) <= 1 && ncols(G4) <= 25) { G4; }
quit;
"""
    sfile = f"cell_e2_deg4ml_C{kstar}.sing"
    with open(sfile, "w") as f:
        f.write(prefix + extra)
    res = subprocess.run(["Singular", "-q", sfile], capture_output=True, text=True)
    print(f"=== Cell C_{kstar} with deg4_ml ({time.time() - t0:.2f}s) ===")
    print(res.stdout.strip())
    if res.stderr.strip():
        print("STDERR:", res.stderr.strip())
