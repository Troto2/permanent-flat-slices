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

mons3 = gen_monomials(3)
mon_idx = {m: i for i, m in enumerate(mons3)}
mons5 = gen_monomials(5)
mon5_idx = {m: i for i, m in enumerate(mons5)}

# P(t) = (I + U)^{-1}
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

def gf2_rref(rows):
    pivots = {}
    for r in rows:
        v = r
        while v:
            lsb = v & -v
            col = lsb.bit_length() - 1
            if col in pivots:
                v ^= pivots[col]
            else:
                pivots[col] = v
                break
    piv_cols = sorted(pivots.keys(), reverse=True)
    for c in piv_cols:
        for c2 in piv_cols:
            if c2 < c and ((pivots[c2] >> c) & 1):
                pivots[c2] ^= pivots[c]
    return pivots

# L_eff deg <= 3
L_rows = []
for e in range(num_edges):
    for (u, v) in pairs_le:
        vec = 0
        for m in P_mat[u][v]:
            if 1 + len(m) <= 3:
                mm = tuple(sorted((e,) + m))
                vec ^= (1 << mon_idx[mm])
        L_rows.append(vec)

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

def compute_Z_deg2(c_mask):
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
                    if len(mp) > 1:
                        continue
                    for e in Y[w][b]:
                        mm = tuple(sorted(mp + (e,)))
                        if mm in acc:
                            acc.remove(mm)
                        else:
                            acc.add(mm)
            Z[a][b] = acc
    return Z

def mul_sets_deg3(s1, s2):
    vec = 0
    for m1 in s1:
        for m2 in s2:
            if len(m1) + len(m2) <= 3:
                mm = tuple(sorted(m1 + m2))
                vec ^= (1 << mon_idx[mm])
    return vec

def e2_deg3(Z):
    vec = 0
    for a in range(n):
        for b in range(a + 1, n):
            vec ^= mul_sets_deg3(Z[a][a], Z[b][b])
            vec ^= mul_sets_deg3(Z[a][b], Z[b][a])
    return vec

def B2_deg3(Z1, Z2):
    vec = 0
    for a in range(n):
        for b in range(a + 1, n):
            vec ^= mul_sets_deg3(Z1[a][a], Z2[b][b])
            vec ^= mul_sets_deg3(Z2[a][a], Z1[b][b])
            vec ^= mul_sets_deg3(Z1[a][b], Z2[b][a])
            vec ^= mul_sets_deg3(Z2[a][b], Z1[b][a])
    return vec

Zs = [compute_Z_deg2(c) for c in ker_basis]

# Combine L_rows + e2(Z_i) + B2(Z_i, Z_j) + constant term (1 << 0)
all_span = list(L_rows) + [1] # include degree 0 monomial () since Delta_5 has no deg 0 term
for i in range(len(Zs)):
    all_span.append(e2_deg3(Zs[i]))
    for j in range(i + 1, len(Zs)):
        all_span.append(B2_deg3(Zs[i], Zs[j]))

piv_all = gf2_rref(all_span)
piv_cols = set(piv_all.keys())
free_cols = [c for c in range(len(mons3)) if c not in piv_cols]
print(f"Combined span dim (im L_eff + E_2 + const) in deg <= 3: {len(piv_cols)} / {len(mons3)}")
print(f"Number of universal e=2-invariant deg 1..3 witnesses: {len(free_cols)}")

# Construct basis of W_inv: for each free_col f, witness w_f has 1 at f and at each pivot col p where (piv_all[p] >> f) & 1 == 1
witnesses = []
for f in free_cols:
    w_mons = [mons3[f]]
    for p, row in piv_all.items():
        if (row >> f) & 1:
            w_mons.append(mons3[p])
    witnesses.append(w_mons)

# Sanity check: every witness annihilates all_span
for wi, wm in enumerate(witnesses):
    wmask = 0
    for m in wm:
        wmask |= (1 << mon_idx[m])
    for v in all_span:
        assert (wmask & v).bit_count() % 2 == 0
print("Sanity check PASSED: all 140 witnesses annihilate im(L_eff) and ALL e_2(P Y_1)!")

# Check degree breakdown of witnesses
deg_counts = {}
for wm in witnesses:
    d = max(len(m) for m in wm)
    deg_counts[d] = deg_counts.get(d, 0) + 1
print("Witness max-degree breakdown:", deg_counts)

# Now generate Singular script for each cell kstar = 4, 3, 2, 1, 0
# Cell C_{kstar}:
# Row 4 is e_{kstar}^T.
# Columns other than kstar (ordered c_0 < c_1 < c_2 < c_3) form a 4x4 unit lower-triangular matrix L' in rows 0..3.
# Column kstar has 0 in rows 0..kstar-1, free vars in rows kstar..3, and 1 in row 4.
# Wait: check that det(P) = 1 mod 2! Expanding along row 4 gives det(L') = 1!
# Wait: we compute oddperm_5(A0 + A0 * P * U(t) * P^{-1}) where A0 = A0_5_F2!
# Even faster: in Singular, we compute the 5x5 matrix M(t) = A0 + A0 * P * U(t) * Pinv
# Since we only need deg <= 3 in t_e (and actually oddperm_5(A0 + B(t)) where B(t) = sum_e t_e B_e is linear in t):
# Wait: for each monomial m = (e1, e2, ..., ed) of deg d <= 3:
# What is the coefficient of m in oddperm_5(A0 + sum_e t_e B_e)?
# Since B_e = A0 * P * E_{i_e, j_e} * Pinv has RANK 1 (!!),
# a product of entries of M = A0 + sum_e t_e B_e can be computed directly in Singular!
# Better yet, let's compute oddperm_5(M) for each monomial m directly via matrix-level multilinear expansion in Singular:
# For deg 1 (e1): sum over 60 odd perms of (1 term from B_{e1}, 4 from A0)
# Wait: even simpler, in Singular over F_2[cell_vars], compute the 10 rank-1 matrices B_e = A0 * P * E_{i,j} * Pinv,
# and since each witness only uses a few monomials (or all 285 deg<=3 monomials), let's see how many monomials actually appear in the 140 witnesses!

used_mons = sorted(set(m for wm in witnesses for m in wm))
print(f"Total distinct monomials appearing in the 140 witnesses: {len(used_mons)}")
# Check if any monomial in used_mons has repeated variables (e.g. t_e^2)!
# WAIT A SECOND!
# In B_e = A0 * P * E_{i,j} * Pinv, B_e has RANK 1!
# Wait: in oddperm_5 (NOT det_5!), a rank-1 matrix CAN contribute t_e^2! Because permanent of a rank-1 matrix is NOT zero!
# Good catch! We must include repeated variables t_e^2 and t_e^3!

odd_perms = []
for p in permutations(range(n)):
    # count inversions
    inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
    if inv % 2 == 1:
        odd_perms.append(p)
assert len(odd_perms) == 60

# Precompute for each monomial m (len 1, 2, or 3) the list of (positions_tuple, perm) -> actually in Singular it's super fast if we
# pre-expand in Python? No, cell_vars are symbolic!
# Let's check: for a given monomial m of deg d in {1, 2, 3}:
# [m] oddperm_5(A0 + sum_e t_e B_e) = sum_{sigma odd} sum_{choice of d columns assigned to multiset m} prod_{col c} (B_{e_c}[sigma(c), c] or A0[sigma(c), c])
# Note: A0[r, c] is 0 if r == c < 4, and 1 otherwise! So many terms in A0 vanish!
A0 = [[0 if (r == c and r < 4) else 1 for c in range(n)] for r in range(n)]

# Build Singular script for a given kstar
def run_cell(kstar):
    t_cell = time.time()
    # Variables: L' has 6 vars (row r > col c in 0..3), col kstar has (4 - kstar) vars (row r in kstar..3)
    var_names = []
    P_expr = [["0" for _ in range(n)] for _ in range(n)]
    other_cols = [c for c in range(n) if c != kstar]
    for r in range(4):
        P_expr[r][other_cols[r]] = "1"
        for c_idx in range(r):
            v = f"l{r}{c_idx}"
            var_names.append(v)
            P_expr[r][other_cols[c_idx]] = v
    for r in range(kstar, 4):
        v = f"c{r}"
        var_names.append(v)
        P_expr[r][kstar] = v
    P_expr[4][kstar] = "1"

    lines = []
    lines.append('LIB "matrix.lib";')
    lines.append(f"ring R = 2, ({','.join(var_names)}), dp;")
    lines.append(f"matrix P[5][5];")
    for r in range(n):
        for c in range(n):
            if P_expr[r][c] != "0":
                lines.append(f"P[{r+1},{c+1}] = {P_expr[r][c]};")
    # Compute Pinv in Singular using adjugate (since det(P) = 1 in F_2!)
    lines.append("matrix Pinv[5][5];")
    lines.append("int r, c;")
    lines.append("intvec iv1, iv2;")
    lines.append("int ii;")
    lines.append("for (r = 1; r <= 5; r++) {")
    lines.append("  iv1 = 0;")
    lines.append("  for (ii = 1; ii <= 5; ii++) { if (ii != r) { iv1 = iv1, ii; } }")
    lines.append("  iv1 = iv1[2..5];")
    lines.append("  for (c = 1; c <= 5; c++) {")
    lines.append("    iv2 = 0;")
    lines.append("    for (ii = 1; ii <= 5; ii++) { if (ii != c) { iv2 = iv2, ii; } }")
    lines.append("    iv2 = iv2[2..5];")
    lines.append("    Pinv[c, r] = det(submat(P, iv1, iv2));")
    lines.append("  }")
    lines.append("}")
    lines.append("matrix A0[5][5] = 0,1,1,1,1, 1,0,1,1,1, 1,1,0,1,1, 1,1,1,0,1, 1,1,1,1,1;")
    lines.append("matrix AP = A0 * P;")
    # For each edge e = (i, j), B_e[r, c] = AP[r, i] * Pinv[j, c] (1-indexed: i+1, j+1)
    # Wait: store AP columns and Pinv rows!
    # Actually let's store matrix B0..B9 directly (5x5 each)
    for e_idx, (i, j) in enumerate(edges):
        lines.append(f"matrix B{e_idx}[5][5];")
        lines.append(f"for (r=1; r<=5; r++) {{ for (c=1; c<=5; c++) {{ B{e_idx}[r,c] = AP[r,{i+1}] * Pinv[{j+1},c]; }} }}")

    # Helper proc to compute [t_e1 ... t_ed] oddperm_5(A0 + sum t_e B_e)
    # Let's compute mon_val[idx] for each m in used_mons!
    # Even cleaner: write a Singular proc for deg 1, deg 2, deg 3!
    # Precompute the 60 odd permutations as a list in Singular? Or generate the exact sums in Python?
    # Wait: 60 perms * C(5,3) = 600 terms per monomial -> 600 * 285 is big if unrolled, better as a tiny Singular loop over the 60 odd perms!
    lines.append("intmat OP[60][5] =")
    op_flat = []
    for p in odd_perms:
        op_flat.append(",".join(str(x + 1) for x in p))
    lines.append(",\n".join(op_flat) + ";")

    # Store all 10 matrices in a list Blist
    lines.append("list Blist = " + ",".join(f"B{i}" for i in range(10)) + ";")

    # Procs for coeff of monomials of deg 1, 2, 3
    lines.append("""
proc coeff1(int e1) {
  matrix M1 = Blist[e1];
  poly res = 0;
  int p, c, k, ok;
  for (p = 1; p <= 60; p++) {
    for (c = 1; c <= 5; c++) {
      ok = 1;
      for (k = 1; k <= 5; k++) {
        if (k != c && A0[OP[p,k], k] == 0) { ok = 0; break; }
      }
      if (ok) { res = res + M1[OP[p,c], c]; }
    }
  }
  return(res);
}
proc coeff2(int e1, int e2) {
  matrix M1 = Blist[e1];
  matrix M2 = Blist[e2];
  poly res = 0;
  int p, c1, c2, k, ok;
  for (p = 1; p <= 60; p++) {
    for (c1 = 1; c1 <= 5; c1++) {
      for (c2 = c1 + 1; c2 <= 5; c2++) {
        ok = 1;
        for (k = 1; k <= 5; k++) {
          if (k != c1 && k != c2 && A0[OP[p,k], k] == 0) { ok = 0; break; }
        }
        if (ok) {
          if (e1 == e2) {
            res = res + M1[OP[p,c1], c1] * M1[OP[p,c2], c2];
          } else {
            res = res + M1[OP[p,c1], c1] * M2[OP[p,c2], c2] + M2[OP[p,c1], c1] * M1[OP[p,c2], c2];
          }
        }
      }
    }
  }
  return(res);
}
proc coeff3(int e1, int e2, int e3) {
  matrix M1 = Blist[e1];
  matrix M2 = Blist[e2];
  matrix M3 = Blist[e3];
  poly res = 0;
  int p, c1, c2, c3, k, ok;
  for (p = 1; p <= 60; p++) {
    for (c1 = 1; c1 <= 5; c1++) {
      for (c2 = c1 + 1; c2 <= 5; c2++) {
        for (c3 = c2 + 1; c3 <= 5; c3++) {
          ok = 1;
          for (k = 1; k <= 5; k++) {
            if (k != c1 && k != c2 && k != c3 && A0[OP[p,k], k] == 0) { ok = 0; break; }
          }
          if (ok) {
            if (e1 == e2 && e2 == e3) {
              res = res + M1[OP[p,c1],c1]*M1[OP[p,c2],c2]*M1[OP[p,c3],c3];
            } else {
              if (e1 == e2) {
                res = res + M1[OP[p,c1],c1]*M1[OP[p,c2],c2]*M3[OP[p,c3],c3]
                          + M1[OP[p,c1],c1]*M3[OP[p,c2],c2]*M1[OP[p,c3],c3]
                          + M3[OP[p,c1],c1]*M1[OP[p,c2],c2]*M1[OP[p,c3],c3];
              } else {
                if (e2 == e3) {
                  res = res + M1[OP[p,c1],c1]*M2[OP[p,c2],c2]*M2[OP[p,c3],c3]
                            + M2[OP[p,c1],c1]*M1[OP[p,c2],c2]*M2[OP[p,c3],c3]
                            + M2[OP[p,c1],c1]*M2[OP[p,c2],c2]*M1[OP[p,c3],c3];
                } else {
                  res = res + M1[OP[p,c1],c1]*M2[OP[p,c2],c2]*M3[OP[p,c3],c3]
                            + M1[OP[p,c1],c1]*M3[OP[p,c2],c2]*M2[OP[p,c3],c3]
                            + M2[OP[p,c1],c1]*M1[OP[p,c2],c2]*M3[OP[p,c3],c3]
                            + M2[OP[p,c1],c1]*M3[OP[p,c2],c2]*M1[OP[p,c3],c3]
                            + M3[OP[p,c1],c1]*M1[OP[p,c2],c2]*M2[OP[p,c3],c3]
                            + M3[OP[p,c1],c1]*M2[OP[p,c2],c2]*M1[OP[p,c3],c3];
                }
              }
            }
          }
        }
      }
    }
  }
  return(res);
}
""")
    # Compute only used_mons
    mon_var = {}
    for idx_m, m in enumerate(used_mons):
        mv = f"mc{idx_m}"
        mon_var[m] = mv
        if len(m) == 1:
            lines.append(f"poly {mv} = coeff1({m[0]+1});")
        elif len(m) == 2:
            lines.append(f"poly {mv} = coeff2({m[0]+1},{m[1]+1});")
        elif len(m) == 3:
            lines.append(f"poly {mv} = coeff3({m[0]+1},{m[1]+1},{m[2]+1});")

    lines.append("ideal I = 0;")
    for wi, wm in enumerate(witnesses):
        expr = " + ".join(mon_var[m] for m in wm)
        lines.append(f"I = I, ({expr});")
    lines.append("I = simplify(I, 2);")
    lines.append(f'printf("Cell C_{kstar} ({len(var_names)} vars): nonzero eqs = %s", ncols(I));')
    lines.append("ideal G = slimgb(I);")
    lines.append('printf("  slimgb size = %s, G[1] = %s, dim = %s, vdim = %s", ncols(G), G[1], dim(G), vdim(G));')
    lines.append("if (dim(G) >= 0 && dim(G) <= 2 && ncols(G) <= 30) { G; }")
    lines.append("quit;")

    sing_file = f"cell_e2_inv_C{kstar}.sing"
    with open(sing_file, "w") as f:
        f.write("\n".join(lines) + "\n")
    res = subprocess.run(["Singular", "-q", sing_file], capture_output=True, text=True)
    print(f"=== Cell C_{kstar} ({time.time() - t_cell:.2f}s) ===")
    print(res.stdout.strip())
    if res.stderr.strip():
        print("STDERR:", res.stderr.strip())

for ks in [4, 3, 2, 1, 0]:
    run_cell(ks)
