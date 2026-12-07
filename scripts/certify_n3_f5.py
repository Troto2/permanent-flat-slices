#!/usr/bin/env python3
"""
Standalone reproducible F4 Groebner-basis certificate for generic non-existence
of 3D flat permanent slices over F_5_bar at n = 3 (and hence all n >= 3 over F_5_bar
via arbitrary-field lossless block-embedding descent).

Base point: A_5 = [[2, 4, 4], [3, 4, 3], [1, 1, 3]] over F_5.
per_3(A_5) = 1 (mod 5), det(C(A_5)) != 0 (mod 5), avoids all coordinate hyperplanes,
all 6 Cremona cubics, det = 0, and per_3 +/- det_3 = 0.
"""
import shutil
import subprocess
import sys
import time
from collections import Counter
from itertools import combinations, permutations

P = 5
import os
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")
A0 = [[2, 4, 4], [3, 4, 3], [1, 1, 3]]


def main():
    t0 = time.time()
    inv = lambda a: pow(a % P, P - 2, P)
    C1 = [0] * 9
    Q2_pairs = {}
    Q3_triples = {}
    for pm in permutations(range(3)):
        for r in range(3):
            idx = r * 3 + pm[r]
            prod = 1
            for i in range(3):
                if i != r:
                    prod = (prod * A0[i][pm[i]]) % P
            C1[idx] = (C1[idx] + prod) % P
        for r1, r2 in [(0, 1), (0, 2), (1, 2)]:
            r3 = 3 - r1 - r2
            a, b = r1 * 3 + pm[r1], r2 * 3 + pm[r2]
            if a > b:
                a, b = b, a
            Q2_pairs[(a, b)] = (Q2_pairs.get((a, b), 0) + A0[r3][pm[r3]]) % P
        a, b, c = sorted((pm[0], 3 + pm[1], 6 + pm[2]))
        Q3_triples[(a, b, c)] = (Q3_triples.get((a, b, c), 0) + 1) % P

    elim = 8 if C1[8] != 0 else next(i for i in range(9) if C1[i] != 0)
    rem = [i for i in range(9) if i != elim]
    ci = inv(C1[elim])
    lin_map = [[0] * 8 for _ in range(9)]
    for k, rc in enumerate(rem):
        lin_map[elim][k] = (-ci * C1[rc]) % P
        lin_map[rc][k] = 1

    Q2_t = {}
    for (a, b), v in Q2_pairs.items():
        if not v:
            continue
        for i in range(8):
            la = lin_map[a][i]
            if not la:
                continue
            for j in range(8):
                lb = lin_map[b][j]
                if not lb:
                    continue
                p_, q_ = (i, j) if i <= j else (j, i)
                Q2_t[(p_, q_)] = (Q2_t.get((p_, q_), 0) + v * la * lb) % P
    Q2_t = {k: v for k, v in Q2_t.items() if v}

    Q3_t = {}
    for (a, b, c), v in Q3_triples.items():
        if not v:
            continue
        for i in range(8):
            la = lin_map[a][i]
            if not la:
                continue
            for j in range(8):
                lb = lin_map[b][j]
                if not lb:
                    continue
                for k in range(8):
                    lc = lin_map[c][k]
                    if not lc:
                        continue
                    key = tuple(sorted((i, j, k)))
                    Q3_t[key] = (Q3_t.get(key, 0) + v * la * lb * lc) % P
    Q3_t = {k: v for k, v in Q3_t.items() if v}

    def mul_p(p1, p2):
        res = {}
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                k = tuple(sorted(k1 + k2))
                res[k] = (res.get(k, 0) + v1 * v2) % P
        return {k: v for k, v in res.items() if v}

    def add_p(acc, p, s=1):
        for k, v in p.items():
            acc[k] = (acc.get(k, 0) + v * s) % P

    def to_p(e):
        return {} if e == 0 else ({(): 1} if e == 1 else {(e,): 1})

    def pstr(p):
        terms = []
        for k, v in p.items():
            if not v:
                continue
            if not k:
                terms.append(str(v))
            else:
                cnt = Counter(k)
                ms = "*".join(f"{vn}^{e}" if e > 1 else vn for vn, e in sorted(cnt.items()))
                terms.append(f"{v}*{ms}" if v != 1 else ms)
        return "+".join(terms) if terms else "0"

    empty = 0
    nonempty = []
    timeouts = []
    for pivs in combinations(range(8), 3):
        non_pivs = [c for c in range(8) if c not in pivs]
        vnames = []
        M = [[0] * 8 for _ in range(3)]
        for r in range(3):
            M[r][pivs[r]] = 1
            for c in non_pivs:
                if c > pivs[r]:
                    vn = f"x_{r}_{c}"
                    vnames.append(vn)
                    M[r][c] = vn
        MP = [[to_p(M[r][c]) for c in range(8)] for r in range(3)]
        eqs = []
        cnz = False
        for a in range(3):
            for b in range(a, 3):
                acc = {}
                for (i, j), coeff in Q2_t.items():
                    if a == b:
                        add_p(acc, mul_p(MP[a][i], MP[a][j]), coeff)
                    else:
                        if i == j:
                            add_p(acc, mul_p(MP[a][i], MP[b][i]), (2 * coeff) % P)
                        else:
                            add_p(acc, mul_p(MP[a][i], MP[b][j]), coeff)
                            add_p(acc, mul_p(MP[b][i], MP[a][j]), coeff)
                acc = {k: v for k, v in acc.items() if v}
                if acc:
                    if list(acc.keys()) == [()]:
                        cnz = True
                    eqs.append(pstr(acc))
        for a in range(3):
            for b in range(a, 3):
                for c in range(b, 3):
                    acc = {}
                    for (i, j, k), coeff in Q3_t.items():
                        for p_, q_, r_ in set(permutations((a, b, c))):
                            t1 = mul_p(MP[p_][i], MP[q_][j])
                            if not t1:
                                continue
                            add_p(acc, mul_p(t1, MP[r_][k]), coeff)
                    acc = {k: v for k, v in acc.items() if v}
                    if acc:
                        if list(acc.keys()) == [()]:
                            cnz = True
                        eqs.append(pstr(acc))
        if cnz or (not vnames and eqs):
            empty += 1
            continue
        if not vnames:
            nonempty.append(pivs)
            continue
        with open("/tmp/cert_f5.ms", "w") as f:
            f.write(",".join(vnames) + "\n5\n" + ",\n".join(eqs) + "\n")
        try:
            subprocess.run(
                [MSOLVE, "-t", "2", "-f", "/tmp/cert_f5.ms", "-o", "/tmp/cert_f5_out.ms"],
                capture_output=True, text=True, timeout=25, check=True,
            )
            out = open("/tmp/cert_f5_out.ms").read().strip()
            if out.startswith("[-1]:"):
                empty += 1
            else:
                nonempty.append((pivs, out[:40]))
        except subprocess.TimeoutExpired:
            timeouts.append(pivs)

    print(f"Certified n=3 permanent over F_5_bar at A_5={A0}:")
    print(f"  Empty: {empty}/56, Nonempty: {len(nonempty)} {nonempty}, Timeouts: {len(timeouts)} {timeouts}")
    print(f"  Total time: {time.time() - t0:.2f}s")
    if empty != 56:
        sys.exit(1)


if __name__ == "__main__":
    main()
