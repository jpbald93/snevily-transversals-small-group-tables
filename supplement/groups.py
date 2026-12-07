#!/usr/bin/env python3
"""Construct small groups of odd order as multiplication tables, with their
automorphism groups.  Element 0 is always the identity.

Usage: python3 groups.py NAME   -> writes NAME.grp
File format (text): n, then n lines of the table, then the inverse list,
then m (number of automorphism generators) and m lines (permutations),
then |Aut|, |Z(G)|.
"""
import sys, itertools
from collections import deque

def semidirect(m, s, r):
    # Z_m x| Z_s, (x1,y1)(x2,y2) = (x1 + r^y1 x2, y1+y2), r^s = 1 mod m
    assert pow(r, s, m) == 1
    els = [(x, y) for y in range(s) for x in range(m)]
    def mul(a, b):
        return ((a[0] + pow(r, a[1], m) * b[0]) % m, (a[1] + b[1]) % s)
    return els, mul

def heisenberg(p):
    els = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
    def mul(x, y):
        return ((x[0]+y[0]) % p, (x[1]+y[1]) % p, (x[2]+y[2]+x[0]*y[1]) % p)
    return els, mul

def direct(G1, G2):
    e1, m1 = G1; e2, m2 = G2
    els = [(a, b) for a in e1 for b in e2]
    def mul(x, y):
        return (m1(x[0], y[0]), m2(x[1], y[1]))
    return els, mul

def cyclic(m):
    return list(range(m)), (lambda a, b: (a + b) % m)

def z5sq_z3():
    # (Z5 x Z5) x| Z3, generator acting by M = [[0,-1],[1,-1]] (order 3)
    def act(v, k):
        for _ in range(k):
            v = ((-v[1]) % 5, (v[0] - v[1]) % 5)
        return v
    els = [((a, b), y) for y in range(3) for a in range(5) for b in range(5)]
    def mul(x, z):
        w = act(z[0], x[1])
        return (((x[0][0] + w[0]) % 5, (x[0][1] + w[1]) % 5), (x[1] + z[1]) % 3)
    return els, mul

def quaternion():
    # Q8 as unit quaternions {+-1, +-i, +-j, +-k}; encode (sign, unit)
    tab = {('1','1'):(1,'1'),('1','i'):(1,'i'),('1','j'):(1,'j'),('1','k'):(1,'k'),
           ('i','1'):(1,'i'),('i','i'):(-1,'1'),('i','j'):(1,'k'),('i','k'):(-1,'j'),
           ('j','1'):(1,'j'),('j','i'):(-1,'k'),('j','j'):(-1,'1'),('j','k'):(1,'i'),
           ('k','1'):(1,'k'),('k','i'):(1,'j'),('k','j'):(-1,'i'),('k','k'):(-1,'1')}
    els = [(s, u) for s in (1, -1) for u in '1ijk']
    def mul(a, b):
        sg, u = tab[(a[1], b[1])]
        return (a[0] * b[0] * sg, u)
    return els, mul

def alt4():
    import itertools
    def parity(p):
        inv = sum(1 for i in range(4) for j in range(i+1, 4) if p[i] > p[j])
        return inv % 2
    els = [p for p in itertools.permutations(range(4)) if parity(p) == 0]
    def mul(a, b):   # (a*b)(x) = a(b(x))
        return tuple(a[b[x]] for x in range(4))
    return els, mul

GROUPS = {
    'G21':  lambda: semidirect(7, 3, 2),
    'G27a': lambda: heisenberg(3),           # exponent 3
    'G27b': lambda: semidirect(9, 3, 4),     # exponent 9
    'G39':  lambda: semidirect(13, 3, 3),
    'G55':  lambda: semidirect(11, 5, 3),
    'G57':  lambda: semidirect(19, 3, 7),
    'G63a': lambda: semidirect(7, 9, 2),     # Z7 x| Z9 (kernel Z3)
    'G63b': lambda: direct(cyclic(3), semidirect(7, 3, 2)),
    'G75':  z5sq_z3,
    # even-order controls (used to validate the search code)
    'Z4':   lambda: cyclic(4),
    'Z2xZ2': lambda: direct(cyclic(2), cyclic(2)),
    'S3':   lambda: semidirect(3, 2, 2),
    'Z6':   lambda: cyclic(6),
    'Z8':   lambda: cyclic(8),
    'D8':   lambda: semidirect(4, 2, 3),
    'Q8':   quaternion,
    'Z2xZ4': lambda: direct(cyclic(2), cyclic(4)),
    'Z2^3': lambda: direct(cyclic(2), direct(cyclic(2), cyclic(2))),
    'Z10':  lambda: cyclic(10),
    'D10':  lambda: semidirect(5, 2, 4),
    'Z12':  lambda: cyclic(12),
    'A4':   alt4,
    'D12':  lambda: semidirect(6, 2, 5),
    'Dic12': lambda: semidirect(3, 4, 2),
    'Z2xZ6': lambda: direct(cyclic(2), cyclic(6)),
    # odd abelian controls
    'Z21':  lambda: cyclic(21),
    'Z9xZ3': lambda: direct(cyclic(9), cyclic(3)),
}

def build(name):
    els, mul = GROUPS[name]()
    # put identity first
    n = len(els)
    idx = {g: i for i, g in enumerate(els)}
    T = [[idx[mul(a, b)] for b in els] for a in els]
    # find identity
    e = next(i for i in range(n) if all(T[i][j] == j for j in range(n)))
    order = [e] + [i for i in range(n) if i != e]
    pos = {old: new for new, old in enumerate(order)}
    M = [[pos[T[order[i]][order[j]]] for j in range(n)] for i in range(n)]
    return M

def check_group(M):
    n = len(M)
    assert all(M[0][j] == j and M[j][0] == j for j in range(n))
    for a in range(n):
        assert sorted(M[a]) == list(range(n))
    for a in range(n):
        for b in range(n):
            ab = M[a][b]
            for c in range(n):
                assert M[ab][c] == M[a][M[b][c]]

def closure(M, gens):
    seen = {0}; dq = deque([0])
    while dq:
        x = dq.popleft()
        for g in gens:
            y = M[x][g]
            if y not in seen:
                seen.add(y); dq.append(y)
    return seen

def find_gens(M):
    n = len(M)
    for a in range(1, n):
        if len(closure(M, [a])) == n:
            return [a]
    for a in range(1, n):
        for b in range(a + 1, n):
            if len(closure(M, [a, b])) == n:
                return [a, b]
    for a in range(1, n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if len(closure(M, [a, b, c])) == n:
                    return [a, b, c]
    raise ValueError('needs 4 generators')

def automorphisms(M, gens):
    n = len(M)
    # spanning tree: element -> (parent, generator index)
    tree = {0: None}; order = [0]; dq = deque([0])
    while dq:
        x = dq.popleft()
        for i, g in enumerate(gens):
            y = M[x][g]
            if y not in tree:
                tree[y] = (x, i); order.append(y); dq.append(y)
    auts = []
    for imgs in itertools.product(range(n), repeat=len(gens)):
        f = [None] * n; f[0] = 0
        for y in order[1:]:
            x, i = tree[y]
            f[y] = M[f[x]][imgs[i]]
        if len(set(f)) != n:
            continue
        if all(f[M[x][g]] == M[f[x]][imgs[i]] for x in range(n) for i, g in enumerate(gens)):
            auts.append(tuple(f))
    return auts

def perm_closure_size(gens, limit=10**6):
    n = len(gens[0]); idp = tuple(range(n))
    seen = {idp}; dq = deque([idp])
    while dq:
        p = dq.popleft()
        for g in gens:
            q = tuple(g[p[i]] for i in range(n))
            if q not in seen:
                seen.add(q); dq.append(q)
                if len(seen) > limit:
                    return None
    return len(seen)

def main(name):
    M = build(name); n = len(M)
    check_group(M)
    gens = find_gens(M)
    auts = automorphisms(M, gens)
    A = len(auts)
    # greedy generating set of Aut
    agens = []; size = 1
    for f in auts:
        if size == A:
            break
        s = perm_closure_size(agens + [f])
        if s > size:
            agens.append(f); size = s
    assert size == A
    inv = [next(j for j in range(n) if M[i][j] == 0) for i in range(n)]
    Z = [z for z in range(n) if all(M[z][x] == M[x][z] for x in range(n))]
    abelian = len(Z) == n
    with open(name + '.grp', 'w') as fh:
        fh.write(f'{n}\n')
        for row in M:
            fh.write(' '.join(map(str, row)) + '\n')
        fh.write(' '.join(map(str, inv)) + '\n')
        fh.write(f'{len(agens)}\n')
        for f in agens:
            fh.write(' '.join(map(str, f)) + '\n')
        fh.write(f'{A} {len(Z)} {len(gens)} {" ".join(map(str, gens))}\n')
    print(f'{name}: n={n} abelian={abelian} gens={gens} |Aut|={A} |Z|={len(Z)} autgens={len(agens)}')

if __name__ == '__main__':
    for name in sys.argv[1:]:
        main(name)
