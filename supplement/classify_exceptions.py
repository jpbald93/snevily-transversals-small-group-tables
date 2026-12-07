#!/usr/bin/env python3
"""Classify the failing representative pairs found by snev against the two
exceptional families of Mueyesser-Pokrovskiy (Invent. Math. 2025, Thm 1.5):
 (E1) A = g1 H, B = H g2 for a subgroup H without a complete mapping
      (i.e. H violates the Hall-Paige condition);
 (E2) H elementary abelian 2-group, A in a left coset xH, B in a right coset Hy,
      |H| = k + 2, and the four missing elements satisfy a1 a2 b1 b2 = e in H.
Pairs in neither family are reported as SPORADIC.
Usage: python3 classify_exceptions.py G [G ...]
"""
import sys, re, itertools
import groups
from crosscheck import has_transversal

def elem_order(M, x):
    o, y = 1, x
    while y != 0:
        y = M[y][x]; o += 1
    return o

def violates_hall_paige(M, H):
    # Sylow 2-subgroups of H cyclic and nontrivial <=> H has an element whose order is
    # divisible by the full 2-part 2^a of |H|, with a >= 1.
    h = len(H); t = 1
    while h % (2 * t) == 0:
        t *= 2
    return t > 1 and any(elem_order(M, x) % t == 0 for x in H)

def subgroup_closed(M, S):
    return all(M[a][b] in S for a in S for b in S)

def classify(M, inv, A, B):
    n = len(M); k = len(A)
    labels = []
    # E1
    for g in A:
        H = frozenset(M[inv[g]][a] for a in A)
        if 0 in H and subgroup_closed(M, H):
            for y in B:
                if frozenset(M[b][inv[y]] for b in B) == H:
                    if violates_hall_paige(M, H):
                        labels.append('E1')
                    break
            break
    # E2
    for H in elem_ab_subgroups(M, k + 2):
        found = False
        for x in range(n):
            Ap = {M[inv[x]][a] for a in A}
            if not Ap <= H:
                continue
            for y in range(n):
                Bp = {M[b][inv[y]] for b in B}
                if not Bp <= H:
                    continue
                a1, a2 = sorted(H - Ap); b1, b2 = sorted(H - Bp)
                if M[M[a1][a2]][M[b1][b2]] == 0:
                    found = True
                break
            if found:
                break
        if found:
            labels.append('E2'); break
    return labels or ['SPORADIC']

_cache = {}
def elem_ab_subgroups(M, order):
    key = (tuple(map(tuple, M)), order)   # key on the table itself: id(M) can be reused once M is freed
    if key in _cache:
        return _cache[key]
    n = len(M); res = []
    if order & (order - 1) == 0 and order >= 2:
        invols = [x for x in range(1, n) if M[x][x] == 0]
        m = order.bit_length() - 1
        seen = set()
        for gens in itertools.combinations(invols, m):
            S = {0}
            for gg in gens:
                S |= {M[s][gg] for s in S}
            S = frozenset(S)
            if len(S) == order and S not in seen and subgroup_closed(M, S) and \
               all(M[a][b] == M[b][a] for a in S for b in S):
                seen.add(S); res.append(S)
    _cache[key] = res
    return res

def read_grp(path):
    L = open(path).read().split('\n'); n = int(L[0])
    return [list(map(int, L[1 + i].split())) for i in range(n)]

def main(names):
    counts = {}
    for name in names:
        if name.endswith('.grp'):
            M = read_grp(name); logf = 'logs/small/' + name.split('/')[-1][:-4] + '.log'
        else:
            M = groups.build(name); logf = f'logs/{name}.log'
        n = len(M)
        inv = [next(j for j in range(n) if M[i][j] == 0) for i in range(n)]
        k = None
        for line in open(logf):
            m = re.match(r'n=\d+ k=(\d+)', line)
            if m: k = int(m.group(1))
            m = re.match(r'FAIL(?:_E1)? A=\{([\d,]*)\} B=\{([\d,]*)\}', line)
            if m:
                A = tuple(map(int, m.group(1).split(','))); B = tuple(map(int, m.group(2).split(',')))
                lab = "+".join(classify(M, inv, A, B))
                counts[lab] = counts.get(lab, 0) + 1
                print(f'{name} k={k} A={A} B={B}: {lab}')
    print('TOTALS', counts)

if __name__ == '__main__':
    main(sys.argv[1:])
