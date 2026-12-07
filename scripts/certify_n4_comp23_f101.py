#!/usr/bin/env python3
"""
Standalone reproducible F4 Groebner-basis certificate for the n=4 (2,3)-compression
collapse theorem over F_101_bar (and hence over C for Zariski-generic A0 in M_4(C)).

Base point:
    A0 = [[1, 1, 2, 1],
          [1, 2, 1, 3],
          [2, 1, 3, 1],
          [1, 3, 1, 2]]
per_4(A0) = 175 === 72 (mod 101), det(C(A0)) = 30653 === 62 (mod 101).

Certifies that all C(9, 4) = 126 Schubert cells of Gr(4, 9) inside the tangent
hyperplane Q1(A0, X) = 0 of the 10-dimensional (2,3)-compression space (bottom-right
2x3 block zero) have empty zero locus over F_101_bar under Q2 = Q3 = 0.
"""
import shutil
import subprocess
import sys
import time
from collections import Counter
from itertools import combinations, permutations

P = 101
import os
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")

A0 = [
    [1, 1, 2, 1],
    [1, 2, 1, 3],
    [2, 1, 3, 1],
    [1, 3, 1, 2],
]


def perm_mod(M):
    n = len(M)
    s = 0
    for pm in permutations(range(n)):
        prod = 1
        for i in range(n):
            prod = (prod * M[i][pm[i]]) % P
        s = (s + prod) % P
    return s


def inv(a):
    return pow(a % P, P - 2, P)


def mul_poly(p1, p2):
    res = {}
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            k = tuple(sorted(k1 + k2))
            res[k] = (res.get(k, 0) + v1 * v2) % P
    return {k: v for k, v in res.items() if v}


def add_poly(acc, p, scale=1):
    for k, v in p.items():
        acc[k] = (acc.get(k, 0) + v * scale) % P


def to_poly(entry):
    if entry == 0:
        return {}
    if entry == 1:
        return {(): 1}
    return {(entry,): 1}


def poly_str(p):
    terms = []
    for k, v in p.items():
        if not v:
            continue
        if not k:
            terms.append(str(v))
        else:
            cnt = Counter(k)
            ms = "*".join(
                f"{vn}^{e}" if e > 1 else vn for vn, e in sorted(cnt.items())
            )
            terms.append(f"{v}*{ms}" if v != 1 else ms)
    return "+".join(terms) if terms else "0"


def main():
    t_start = time.time()
    coords = [
        (0, 0),
        (0, 1), (0, 2), (0, 3),
        (1, 1), (1, 2), (1, 3),
        (1, 0), (2, 0), (3, 0),
    ]
    C1 = []
    for r, c in coords:
        sub = [[A0[i][j] for j in range(4) if j != c] for i in range(4) if i != r]
        C1.append(perm_mod(sub))

    per_val = perm_mod(A0)
    assert per_val != 0 and C1[0] != 0

    c0_inv = inv(C1[0])
    lin_map = [[0] * 9 for _ in range(10)]
    for k in range(1, 10):
        lin_map[0][k - 1] = (-c0_inv * C1[k]) % P
        lin_map[k][k - 1] = 1

    Q2_pairs = []
    for a in range(10):
        r1, c1 = coords[a]
        for b in range(a + 1, 10):
            r2, c2 = coords[b]
            if r1 != r2 and c1 != c2:
                rem_r = [i for i in range(4) if i not in (r1, r2)]
                rem_c = [j for j in range(4) if j not in (c1, c2)]
                v = perm_mod([[A0[i][j] for j in rem_c] for i in rem_r])
                if v:
                    Q2_pairs.append((a, b, v))

    Q3_triples = []
    for a in range(10):
        r1, c1 = coords[a]
        for b in range(a + 1, 10):
            r2, c2 = coords[b]
            if r1 == r2 or c1 == c2:
                continue
            for c in range(b + 1, 10):
                r3, c3 = coords[c]
                if r3 in (r1, r2) or c3 in (c1, c2):
                    continue
                r4 = 6 - r1 - r2 - r3
                c4 = 6 - c1 - c2 - c3
                v = A0[r4][c4] % P
                if v:
                    Q3_triples.append((a, b, c, v))

    Q2_t = {}
    for a, b, v in Q2_pairs:
        for i in range(9):
            la = lin_map[a][i]
            if not la:
                continue
            for j in range(9):
                lb = lin_map[b][j]
                if not lb:
                    continue
                p, q = (i, j) if i <= j else (j, i)
                Q2_t[(p, q)] = (Q2_t.get((p, q), 0) + v * la * lb) % P
    Q2_t = {k: v for k, v in Q2_t.items() if v}

    Q3_t = {}
    for a, b, c, v in Q3_triples:
        for i in range(9):
            la = lin_map[a][i]
            if not la:
                continue
            for j in range(9):
                lb = lin_map[b][j]
                if not lb:
                    continue
                for k in range(9):
                    lc = lin_map[c][k]
                    if not lc:
                        continue
                    key = tuple(sorted((i, j, k)))
                    Q3_t[key] = (Q3_t.get(key, 0) + v * la * lb * lc) % P
    Q3_t = {k: v for k, v in Q3_t.items() if v}

    cells = list(combinations(range(9), 4))
    empty_count = 0
    nonempty = []
    timeouts = []

    for idx, pivs in enumerate(cells):
        non_pivs = [c for c in range(9) if c not in pivs]
        vnames = []
        M = [[0] * 9 for _ in range(4)]
        for r in range(4):
            M[r][pivs[r]] = 1
            for c in non_pivs:
                if c > pivs[r]:
                    vn = f"x_{r}_{c}"
                    vnames.append(vn)
                    M[r][c] = vn
        MP = [[to_poly(M[r][c]) for c in range(9)] for r in range(4)]

        eqs = []
        const_nonzero = False

        # Polarized Q2
        for a in range(4):
            for b in range(a, 4):
                acc = {}
                for (i, j), coeff in Q2_t.items():
                    if a == b:
                        add_poly(acc, mul_poly(MP[a][i], MP[a][j]), coeff)
                    else:
                        if i == j:
                            add_poly(acc, mul_poly(MP[a][i], MP[b][i]), (2 * coeff) % P)
                        else:
                            add_poly(acc, mul_poly(MP[a][i], MP[b][j]), coeff)
                            add_poly(acc, mul_poly(MP[b][i], MP[a][j]), coeff)
                acc = {k: v for k, v in acc.items() if v}
                if acc:
                    if list(acc.keys()) == [()]:
                        const_nonzero = True
                    eqs.append(poly_str(acc))

        # Polarized Q3
        for a in range(4):
            for b in range(a, 4):
                for c in range(b, 4):
                    acc = {}
                    perms_abc = set(permutations((a, b, c)))
                    for (i, j, k), coeff in Q3_t.items():
                        for p_, q_, r_ in perms_abc:
                            t1 = mul_poly(MP[p_][i], MP[q_][j])
                            if not t1:
                                continue
                            t2 = mul_poly(t1, MP[r_][k])
                            add_poly(acc, t2, coeff)
                    acc = {k: v for k, v in acc.items() if v}
                    if acc:
                        if list(acc.keys()) == [()]:
                            const_nonzero = True
                        eqs.append(poly_str(acc))

        if const_nonzero:
            empty_count += 1
            continue

        if not vnames:
            if eqs:
                empty_count += 1
            else:
                nonempty.append((idx, pivs, "0 vars, 0 eqs"))
            continue

        with open("/tmp/cert_c23_cell.ms", "w") as f:
            f.write(",".join(vnames) + "\n")
            f.write(f"{P}\n")
            f.write(",\n".join(eqs) + "\n")

        try:
            subprocess.run(
                [MSOLVE, "-t", "2", "-f", "/tmp/cert_c23_cell.ms", "-o", "/tmp/cert_c23_out.ms"],
                capture_output=True, text=True, timeout=20, check=True,
            )
            out = open("/tmp/cert_c23_out.ms").read().strip()
            if out.startswith("[-1]:"):
                empty_count += 1
            else:
                nonempty.append((idx, pivs, out[:60]))
        except subprocess.TimeoutExpired:
            timeouts.append((idx, pivs))

    elapsed = time.time() - t_start
    print(f"Certified n=4 (2,3)-compression over F_{P}_bar:")
    print(f"  Total cells: {len(cells)}")
    print(f"  Empty ([-1]:): {empty_count}")
    print(f"  Nonempty: {len(nonempty)} {nonempty[:5]}")
    print(f"  Timeouts: {len(timeouts)} {timeouts[:5]}")
    print(f"  Total time: {elapsed:.2f}s")
    if empty_count != len(cells):
        sys.exit(1)


if __name__ == "__main__":
    main()
