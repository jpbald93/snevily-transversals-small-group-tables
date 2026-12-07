#!/usr/bin/env python3
"""Independent brute-force cross-check of snev.c on small groups.

For a group G (from groups.py) and each k, enumerate ALL pairs (A, B) of
k-subsets, decide by plain backtracking whether A x B has a transversal,
and group the failing pairs into orbits of the full symmetry group
  (A,B) -> (g phi(A) c, c^-1 phi(B) h)  and  (A,B) -> (B^-1, A^-1).
Then compare with the failing representative pairs printed by snev
(logs/<G>.log): both must give the same set of orbits.

Usage: python3 crosscheck.py G [kmax]
"""
import sys, itertools, re
import groups

def has_transversal(M, A, B):
    k = len(A)
    def rec(i, usedc, useds):
        if i == k:
            return True
        for j in range(k):
            if usedc >> j & 1:
                continue
            s = M[A[i]][B[j]]
            if useds >> s & 1:
                continue
            if rec(i + 1, usedc | 1 << j, useds | 1 << s):
                return True
        return False
    return rec(0, 0, 0)

def main(name, kmax=None):
    M = groups.build(name); n = len(M)
    gens = groups.find_gens(M)
    auts = groups.automorphisms(M, gens)
    inv = [next(j for j in range(n) if M[i][j] == 0) for i in range(n)]
    # read C failures
    cfail = {}
    k = None
    for line in open(f'logs/{name}.log'):
        m = re.match(r'n=\d+ k=(\d+)', line)
        if m: k = int(m.group(1)); cfail.setdefault(k, [])
        m = re.match(r'FAIL A=\{([\d,]*)\} B=\{([\d,]*)\}', line)
        if m:
            A = tuple(map(int, m.group(1).split(','))); B = tuple(map(int, m.group(2).split(',')))
            cfail[k].append((A, B))
    kmax = kmax or n
    def canon(A, B):
        best = None
        for (X, Y) in ((A, B), (tuple(inv[y] for y in B), tuple(inv[x] for x in A))):
            for f in auts:
                fX = [f[x] for x in X]; fY = [f[y] for y in Y]
                for c in range(n):
                    Xc = [M[x][c] for x in fX]; ci = inv[c]
                    Yc = [M[ci][y] for y in fY]
                    for g in range(n):
                        X2 = tuple(sorted(M[g][x] for x in Xc))
                        for h in range(n):
                            Y2 = tuple(sorted(M[y][h] for y in Yc))
                            key = (X2, Y2)
                            if best is None or key < best:
                                best = key
        return best
    ok = True
    for k in range(1, kmax + 1):
        subsets = list(itertools.combinations(range(n), k))
        fails = [(A, B) for A in subsets for B in subsets if not has_transversal(M, A, B)]
        porb = {canon(A, B) for (A, B) in fails}
        for (A, B) in cfail.get(k, []):
            assert not has_transversal(M, A, B), ('C failure has transversal', A, B)
        corb = {canon(A, B) for (A, B) in cfail.get(k, [])}
        same = porb == corb
        ok &= same
        print(f'{name} k={k}: failing pairs={len(fails)} orbits(python)={len(porb)} orbits(C)={len(corb)} {"OK" if same else "MISMATCH"}')
    print(name, 'ALL OK' if ok else 'MISMATCH')

if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else None)
