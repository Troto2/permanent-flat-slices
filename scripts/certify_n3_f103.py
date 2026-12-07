#!/usr/bin/env python3
"""
Reproducible 56-cell Schubert emptiness certification for A0^(3) = [[1,1,2],[1,2,3],[2,3,7]]
over F_103 using msolve (v0.7.5). Proves F_3(A0^(3))(F_103_bar) = empty in ~15 seconds.
"""
import numpy as np, subprocess, time, shutil, sys
from itertools import permutations, combinations
from collections import Counter

import os
msolve_bin = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not msolve_bin:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")
perms3 = list(permutations(range(3)))
A0 = np.array([[1, 1, 2], [1, 2, 3], [2, 3, 7]], dtype=int)
p = 103

C = np.zeros((3, 3), dtype=int)
for i in range(3):
    for j in range(3):
        rs = [r for r in range(3) if r != i]
        cs = [c for c in range(3) if c != j]
        C[i, j] = A0[rs[0], cs[0]] * A0[rs[1], cs[1]] + A0[rs[0], cs[1]] * A0[rs[1], cs[0]]

per3 = int(sum(int(A0[0, q[0]]) * int(A0[1, q[1]]) * int(A0[2, q[2]]) for q in perms3))
detC = round(np.linalg.det(C))
print(f"A0^(3) = {A0.tolist()} | per3 = {per3} | det C = {detC} | p = {p}")

Cflat = C.ravel() % p
piv = 4  # C_{1,1} = 11 != 0 mod 103
inv_piv = pow(int(Cflat[piv]), p - 2, p)
H1 = np.zeros((8, 9), dtype=int)
idx = 0
for k in range(9):
    if k == piv:
        continue
    H1[idx, k] = 1
    H1[idx, piv] = (-int(Cflat[k]) * inv_piv) % p
    idx += 1

def add_poly(P, Q, scale=1):
    for m, c in Q.items():
        v = (P.get(m, 0) + c * scale) % p
        if v:
            P[m] = v
        elif m in P:
            del P[m]

def mul_poly(P, Q):
    R = {}
    for m1, c1 in P.items():
        for m2, c2 in Q.items():
            m = tuple(sorted(m1 + m2))
            v = (R.get(m, 0) + c1 * c2) % p
            if v:
                R[m] = v
            elif m in R:
                del R[m]
    return R

def fmt(P):
    if not P:
        return "0"
    parts = []
    for m, c in P.items():
        if not m:
            parts.append(str(c))
        else:
            cnt = Counter(m)
            ms = "*".join(f"x{k}" if e == 1 else f"x{k}^{e}" for k, e in sorted(cnt.items()))
            parts.append(f"{c}*{ms}")
    return " + ".join(parts)

empty = 0
t0 = time.time()
for (c0, c1, c2) in combinations(range(8), 3):
    pivs = [c0, c1, c2]
    free_vars = []
    B = [[[{} for _ in range(3)] for _ in range(3)] for _ in range(3)]
    for r in range(3):
        for i in range(3):
            for j in range(3):
                v = int(H1[pivs[r], i * 3 + j])
                if v:
                    B[r][i][j][()] = v
        for col in range(pivs[r] + 1, 8):
            if col in pivs:
                continue
            v_idx = len(free_vars)
            free_vars.append((r, col))
            for i in range(3):
                for j in range(3):
                    v = int(H1[col, i * 3 + j])
                    if v:
                        add_poly(B[r][i][j], {(v_idx,): v})
    nvars = len(free_vars)
    eqs = []
    for r in range(3):
        for s in range(r, 3):
            P = {}
            for perm in perms3:
                for iA, iM, iN in perms3:
                    a = int(A0[iA, perm[iA]]) % p
                    if a == 0:
                        continue
                    add_poly(P, mul_poly(B[r][iM][perm[iM]], B[s][iN][perm[iN]]), a)
            if P:
                eqs.append(P)
    for r in range(3):
        for s in range(r, 3):
            for t in range(s, 3):
                P = {}
                for perm in perms3:
                    for iM, iN, iK in perms3:
                        add_poly(P, mul_poly(mul_poly(B[r][iM][perm[iM]], B[s][iN][perm[iN]]), B[t][iK][perm[iK]]))
                if P:
                    eqs.append(P)
    if nvars == 0:
        assert eqs, f"Cell {(c0,c1,c2)} unexpectedly empty equations!"
        empty += 1
        continue
    with open("/tmp/cert_cell.ms", "w") as f:
        f.write(",".join(f"x{i}" for i in range(nvars)) + "\n")
        f.write(f"{p}\n")
        f.write(",\n".join(fmt(e) for e in eqs) + "\n")
    res = subprocess.run([msolve_bin, "-t", "2", "-f", "/tmp/cert_cell.ms", "-o", "/tmp/cert_cell_out.ms"],
                         capture_output=True, text=True)
    out = open("/tmp/cert_cell_out.ms").read().strip()
    assert res.returncode == 0 and out == "[-1]:", f"Cell {(c0,c1,c2)} failed: rc={res.returncode}, out={out[:80]}"
    empty += 1

print(f"CERTIFIED: {empty}/56 Schubert cells of Gr(3,8) are EMPTY over F_{p}_bar in {time.time()-t0:.2f}s!")
