#!/usr/bin/env python3
"""Decide whether A x B has a transversal with CP-SAT (independent of snev.c).
Usage: python3 cpsat_pair.py GROUPFILE "a1,a2,..." "b1,b2,..."   (or k=n-1 shortcut: --complement a b)"""
import sys
from ortools.sat.python import cp_model

def read_grp(path):
    L = open(path).read().split('\n'); n = int(L[0])
    return [list(map(int, L[1 + i].split())) for i in range(n)]

def solve(M, A, B, timelimit=600):
    k = len(A); m = cp_model.CpModel()
    x = {(i, j): m.NewBoolVar(f'x{i}_{j}') for i in range(k) for j in range(k)}
    for i in range(k): m.AddExactlyOne(x[i, j] for j in range(k))
    for j in range(k): m.AddExactlyOne(x[i, j] for i in range(k))
    sym = {}
    for i in range(k):
        for j in range(k):
            sym.setdefault(M[A[i]][B[j]], []).append(x[i, j])
    for s, lst in sym.items(): m.AddAtMostOne(lst)
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = timelimit; sv.parameters.num_workers = 1
    st = sv.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        pi = [next(j for j in range(k) if sv.Value(x[i, j])) for i in range(k)]
        prods = [M[A[i]][B[pi[i]]] for i in range(k)]
        assert len(set(prods)) == k and sorted(pi) == list(range(k))
        return 'TRANSVERSAL', pi
    return sv.StatusName(st), None

if __name__ == '__main__':
    M = read_grp(sys.argv[1]); n = len(M)
    if sys.argv[2] == '--complement':
        a, b = int(sys.argv[3]), int(sys.argv[4])
        A = [x for x in range(n) if x != a]; B = [x for x in range(n) if x != b]
    else:
        A = list(map(int, sys.argv[2].split(','))); B = list(map(int, sys.argv[3].split(',')))
    print(solve(M, A, B))
