import subprocess, time
from itertools import combinations_with_replacement, permutations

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

# Full kernel of L_eff
piv_full = {}
ker_basis = []
for i, (e, (u, v_end)) in enumerate([(e, p) for e in range(num_edges) for p in pairs_le]):
    vec = 0
    for m in P_mat[u][v_end]:
        mm = tuple(sorted((e,) + m))
        vec ^= (1 << mon5_idx[mm])
    c = 1 << i
    while vec:
        lsb = vec & -v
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

# Find single-monomial universal e=2-invariant witnesses (bit is 0 in ALL vectors of all_span4)!
union_mask = 0
for v in all_span4:
    union_mask |= v

single_deg4 = [mons4[i] for i in range(len(mons4)) if len(mons4[i]) == 4 and not ((union_mask >> i) & 1)]
single_deg4_multilin = [m for m in single_deg4 if len(set(m)) == 4]
single_deg4_pure = [m for m in single_deg4 if len(set(m)) == 1] # t_e^4 !!
print(f"Single-monomial universal e=2-inv witnesses of deg 4: {len(single_deg4)} total, {len(single_deg4_multilin)} multilinear, {len(single_deg4_pure)} pure t_e^4")
print("Pure t_e^4 witnesses:", [edges[m[0]] for m in single_deg4_pure])

# WAIT A SECOND!
# For a PURE t_e^4 monomial, coeff4(e,e,e,e) in oddperm_5(A0 + t_e B_e) is SUPER FAST to compute in Singular!
# Even better: for ANY single_deg4_pure (all 10 of them?!), there are only 10 edges!
# And let's also pick 20 multilinear deg-4 monomials (or all 10 pure t_e^4 + 25 t_e1^2 t_e2^2)!
single_deg4_sq = [m for m in single_deg4 if len(set(m)) == 2 and m[0] == m[1] and m[2] == m[3]]
print(f"Pure t_e1^2 t_e2^2 witnesses: {len(single_deg4_sq)}")

# Let's test adding the pure t_e^4 AND t_e1^2 t_e2^2 witnesses to our existing cell_e2_inv_C{kstar}.sing ideals!
for kstar in [3, 2, 1, 0]:
    t0 = time.time()
    with open(f"cell_e2_inv_C{kstar}.sing", "r") as f:
        base_code = f.read()
    # Replace the ending (from "ideal G = slimgb(I);" onward) to first compute G = slimgb(I), then add coeff4_pure(e) and coeff4_sq(e1, e2)!
    marker = "ideal G = slimgb(I);"
    assert marker in base_code
    prefix = base_code[:base_code.index(marker)]

    extra = """
proc coeff4_pure(int e1) {
  matrix M1 = Blist[e1];
  poly res = 0;
  poly prod;
  int p, c, k;
  for (p = 1; p <= 60; p++) {
    for (c = 1; c <= 5; c++) {
      if (A0[OP[p,c], c] == 1) {
        prod = 1;
        for (k = 1; k <= 5; k++) {
          if (k != c) { prod = prod * M1[OP[p,k], k]; }
        }
        res = res + prod;
      }
    }
  }
  return(res);
}
proc coeff4_22(int e1, int e2) {
  matrix M1 = Blist[e1];
  matrix M2 = Blist[e2];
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
        res = res
          + M1[OP[p,c1],c1]*M1[OP[p,c2],c2]*M2[OP[p,c3],c3]*M2[OP[p,c4],c4]
          + M1[OP[p,c1],c1]*M2[OP[p,c2],c2]*M1[OP[p,c3],c3]*M2[OP[p,c4],c4]
          + M1[OP[p,c1],c1]*M2[OP[p,c2],c2]*M2[OP[p,c3],c3]*M1[OP[p,c4],c4]
          + M2[OP[p,c1],c1]*M1[OP[p,c2],c2]*M1[OP[p,c3],c3]*M2[OP[p,c4],c4]
          + M2[OP[p,c1],c1]*M1[OP[p,c2],c2]*M2[OP[p,c3],c3]*M1[OP[p,c4],c4]
          + M2[OP[p,c1],c1]*M2[OP[p,c2],c2]*M1[OP[p,c3],c3]*M1[OP[p,c4],c4];
      }
    }
  }
  return(res);
}
ideal G3 = slimgb(I);
ideal I4 = G3;
"""
    for m in single_deg4_pure:
        extra += f"I4 = I4, reduce(coeff4_pure({m[0]+1}), G3);\n"
    for m in single_deg4_sq[:25]:
        extra += f"I4 = I4, reduce(coeff4_22({m[0]+1}, {m[2]+1}), G3);\n"
    extra += """
I4 = simplify(I4, 2);
ideal G4 = slimgb(I4);
printf("  deg<=4 slimgb size = %s, G4[1] = %s, dim = %s, vdim = %s", ncols(G4), G4[1], dim(G4), vdim(G4));
if (dim(G4) >= 0 && dim(G4) <= 1 && ncols(G4) <= 25) { G4; }
quit;
"""
    sfile = f"cell_e2_deg4_C{kstar}.sing"
    with open(sfile, "w") as f:
        f.write(prefix + extra)
    res = subprocess.run(["Singular", "-q", sfile], capture_output=True, text=True)
    print(f"=== Cell C_{kstar} with deg4 ({time.time() - t0:.2f}s) ===")
    print(res.stdout.strip())
    if res.stderr.strip():
        print("STDERR:", res.stderr.strip())
