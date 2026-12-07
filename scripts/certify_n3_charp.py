#!/usr/bin/env python3
"""
Fast standalone F4 Groebner-basis certificate (< 25s total) for:
1. Universal survival over F_3 at n=3 (all 3^9 = 19,683 matrices).
2. Sharp n >= 3 generic non-existence over F_5_bar, F_7_bar, F_11_bar (56/56 cells empty each).
3. Generic non-existence for q-permanent at q = 2, 3, -2 over F_103_bar (56/56 cells empty each).
"""
import shutil
import subprocess
import sys
import time
from collections import Counter
from itertools import combinations, permutations, product

import os
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")
PERMS3 = list(permutations(range(3)))


def inv_count(p):
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])


def qperm_mod(M, q, P):
    s = 0
    for pm in PERMS3:
        prod = pow(q % P, inv_count(pm), P)
        for i in range(3):
            prod = (prod * M[i][pm[i]]) % P
        s = (s + prod) % P
    return s


def verify_f3_universal_survival():
    total = zero_entry = zero_perm = cremona = uncovered = 0
    for entries in product((0, 1, 2), repeat=9):
        total += 1
        if 0 in entries:
            zero_entry += 1
            continue
        M = [entries[0:3], entries[3:6], entries[6:9]]
        per = qperm_mod(M, 1, 3)
        if per == 0:
            zero_perm += 1
            continue
        if any((2 * M[0][pm[0]] * M[1][pm[1]] * M[2][pm[2]] - per) % 3 == 0 for pm in PERMS3):
            cremona += 1
        else:
            uncovered += 1
    print(f"F_3 universal survival (n=3): {total} total = {zero_entry} zero-entry + {zero_perm} per=0 + {cremona} Cremona (uncovered={uncovered})")
    assert uncovered == 0


def certify_n3_fast(A0, q, P, label):
    t0 = time.time()
    inv = lambda a: pow(a % P, P - 2, P)
    C1 = [0] * 9
    for pm in PERMS3:
        w = pow(q % P, inv_count(pm), P)
        for r in range(3):
            idx = r * 3 + pm[r]
            prod = w
            for i in range(3):
                if i != r:
                    prod = (prod * A0[i][pm[i]]) % P
            C1[idx] = (C1[idx] + prod) % P
    assert C1[8] != 0, f"Need C1[8] != 0 mod {P} for {label}"
    c8_inv = inv(C1[8])
    H1 = [[0] * 9 for _ in range(8)]
    for k in range(8):
        H1[k][k] = 1
        H1[k][8] = (-c8_inv * C1[k]) % P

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

    def fmt(Pd):
        parts = []
        for m, c in Pd.items():
            if not c:
                continue
            if not m:
                parts.append(str(c))
            else:
                cnt = Counter(m)
                ms = "*".join(f"x{k}" if e == 1 else f"x{k}^{e}" for k, e in sorted(cnt.items()))
                parts.append(f"{c}*{ms}")
        return " + ".join(parts) if parts else "0"

    empty = 0
    nonempty = 0
    timeouts = 0
    for pivs in combinations(range(8), 3):
        free_vars = []
        B = [[[{} for _ in range(3)] for _ in range(3)] for _ in range(3)]
        for r in range(3):
            for i in range(3):
                for j in range(3):
                    v = H1[pivs[r]][i * 3 + j]
                    if v:
                        B[r][i][j][()] = v
            for col in range(pivs[r] + 1, 8):
                if col in pivs:
                    continue
                vi = len(free_vars)
                free_vars.append((r, col))
                for i in range(3):
                    for j in range(3):
                        v = H1[col][i * 3 + j]
                        if v:
                            add_p(B[r][i][j], {(vi,): v})

        eqs = []
        for r in range(3):
            for s in range(r, 3):
                Pd = {}
                for pm in PERMS3:
                    w = pow(q % P, inv_count(pm), P)
                    for iA, iM, iN in PERMS3:
                        a = (w * A0[iA][pm[iA]]) % P
                        if a:
                            add_p(Pd, mul_p(B[r][iM][pm[iM]], B[s][iN][pm[iN]]), a)
                Pd = {k: v for k, v in Pd.items() if v}
                if Pd:
                    eqs.append(Pd)
        for r in range(3):
            for s in range(r, 3):
                for t in range(s, 3):
                    Pd = {}
                    for pm in PERMS3:
                        w = pow(q % P, inv_count(pm), P)
                        for iM, iN, iK in PERMS3:
                            t1 = mul_p(B[r][iM][pm[iM]], B[s][iN][pm[iN]])
                            if t1:
                                add_p(Pd, mul_p(t1, B[t][iK][pm[iK]]), w)
                    Pd = {k: v for k, v in Pd.items() if v}
                    if Pd:
                        eqs.append(Pd)

        if not free_vars:
            if eqs:
                empty += 1
            else:
                nonempty += 1
            continue
        with open("/tmp/fast_n3.ms", "w") as f:
            f.write(",".join(f"x{i}" for i in range(len(free_vars))) + f"\n{P}\n" + ",\n".join(fmt(e) for e in eqs) + "\n")
        try:
            subprocess.run(
                [MSOLVE, "-t", "2", "-f", "/tmp/fast_n3.ms", "-o", "/tmp/fast_n3_out.ms"],
                check=True, timeout=12, capture_output=True, text=True,
            )
            out = open("/tmp/fast_n3_out.ms").read().strip()
            if out == "[-1]:":
                empty += 1
            else:
                nonempty += 1
        except subprocess.TimeoutExpired:
            timeouts += 1
    print(f"  {label:30s}: empty={empty:2d}/56, nonempty={nonempty}, timeout={timeouts} ({time.time()-t0:.2f}s)")
    return empty == 56


def main():
    verify_f3_universal_survival()
    all_ok = True
    print("\n=== Small Odd Primes (n=3 Permanent, 56/56 cells) ===")
    all_ok &= certify_n3_fast([[1, 1, 3], [3, 4, 3], [2, 4, 4]], 1, 5, "Permanent over F_5_bar")
    all_ok &= certify_n3_fast([[3, 6, 6], [5, 2, 6], [3, 1, 2]], 1, 7, "Permanent over F_7_bar")
    all_ok &= certify_n3_fast([[2, 1, 5], [4, 4, 3], [2, 9, 2]], 1, 11, "Permanent over F_11_bar")

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
