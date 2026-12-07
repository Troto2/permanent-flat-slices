"""Self-contained verification of an explicit 18-entry 10-dimensional flat
permanent slice through A_0^(5) over Z[sqrt(2)]/(4) = Z[pi]/(pi^2 - 2, pi^4),
and its obstruction at order pi^4 (mod 4*sqrt(2)).
"""
from itertools import permutations

n = 5
edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
all_perms = list(permutations(range(n)))

A0 = [[0 if (r == c and r < 4) else 1 for c in range(n)] for r in range(n)]
P = [
    [1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [0, 1, 1, 0, 0],
    [1, 0, 0, 0, 1],
    [0, 0, 0, 1, 0],
]
Pinv = [
    [ 1,  0, 0, 0, 0],
    [ 0,  1, 0, 0, 0],
    [ 0, -1, 1, 0, 0],
    [ 0,  0, 0, 0, 1],
    [-1,  0, 0, 1, 0],
]

Y1_entries = [((0,4),0,0), ((0,4),4,4), ((2,4),0,0), ((2,4),4,4), ((3,4),2,2), ((3,4),3,3)]
Y2_entries = [((1,2),2,1), ((1,2),3,1), ((1,2),3,2), ((1,3),2,1), ((2,3),0,0)]
Y3_entries = [((0,4),0,0), ((0,4),3,2), ((1,2),4,3), ((1,3),4,3), ((2,3),4,3), ((2,4),0,0), ((2,4),3,2)]

def add5(x, y): return ((x[0] + y[0]) & 7, (x[1] + y[1]) & 3)
def mul5(x, y): return ((x[0]*y[0] + 2*x[1]*y[1]) & 7, (x[0]*y[1] + x[1]*y[0]) & 3)
def pmul5(p1, p2):
    res = {}
    for m1, v1 in p1.items():
        for m2, v2 in p2.items():
            pr = mul5(v1, v2)
            if pr == (0,0): continue
            mm = tuple(sorted(m1 + m2))
            nv = add5(res.get(mm, (0,0)), pr)
            if nv == (0,0): res.pop(mm, None)
            else: res[mm] = nv
    return res

def main():
    for r in range(n):
        for c in range(n):
            assert sum(P[r][k]*Pinv[k][c] for k in range(n)) == (1 if r == c else 0)
    AP = [[sum(A0[r][k]*P[k][c] for k in range(n)) for c in range(n)] for r in range(n)]
    M = [[{} for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if A0[r][c]: M[r][c][()] = (1, 0)
    for e_id, (ei, ej) in enumerate(edges):
        Inn = [[(0, 0) for _ in range(n)] for _ in range(n)]
        Inn[ei][ej] = (1, 0)
        for ed, r, c in Y1_entries:
            if ed == (ei, ej): Inn[r][c] = add5(Inn[r][c], (0, 1))
        for ed, r, c in Y2_entries:
            if ed == (ei, ej): Inn[r][c] = add5(Inn[r][c], (2, 0))
        for ed, r, c in Y3_entries:
            if ed == (ei, ej): Inn[r][c] = add5(Inn[r][c], (0, 2))
        Tmp = [[(0,0) for _ in range(n)] for _ in range(n)]
        for r in range(n):
            for c in range(n):
                acc = (0,0)
                for k in range(n):
                    if AP[r][k] and Inn[k][c] != (0,0):
                        acc = add5(acc, mul5((AP[r][k] & 7, 0), Inn[k][c]))
                Tmp[r][c] = acc
        for r in range(n):
            for c in range(n):
                acc = (0,0)
                for k in range(n):
                    if Tmp[r][k] != (0,0) and Pinv[k][c]:
                        acc = add5(acc, mul5(Tmp[r][k], (Pinv[k][c] & 7, 0)))
                if acc != (0,0): M[r][c][(e_id,)] = acc

    perm_poly, det_poly = {}, {}
    for p in all_perms:
        inv_cnt = sum(1 for i in range(n) for j in range(i+1, n) if p[i] > p[j])
        sgn = (1, 0) if inv_cnt % 2 == 0 else (7, 0)
        cur = {(): (1, 0)}
        for c in range(n):
            cur = pmul5(cur, M[p[c]][c])
            if not cur: break
        for m, v in cur.items():
            nv = add5(perm_poly.get(m, (0,0)), v)
            if nv == (0,0): perm_poly.pop(m, None)
            else: perm_poly[m] = nv
            nd = add5(det_poly.get(m, (0,0)), mul5(v, sgn))
            if nd == (0,0): det_poly.pop(m, None)
            else: det_poly[m] = nd

    perm_mod4 = {m: (v[0] & 3, v[1] & 3) for m, v in perm_poly.items() if m != () and ((v[0] & 3) or (v[1] & 3))}
    det_mod4  = {m: (v[0] & 3, v[1] & 3) for m, v in det_poly.items()  if m != () and ((v[0] & 3) or (v[1] & 3))}
    print(f"perm(M(t)) const mod pi^5: {perm_poly.get(())} (53 mod 8 = 5, mod 4 = 1)")
    print(f"perm(M(t)) non-const terms mod 4 (=pi^4): {len(perm_mod4)}")
    print(f"det(M(t))  non-const terms mod 4 (=pi^4): {len(det_mod4)}")
    print(f"perm(M(t)) non-const terms mod pi^5 (=4*sqrt(2)): {len(perm_poly) - 1}")
    assert len(perm_mod4) == 0

if __name__ == "__main__":
    main()
