#!/usr/bin/env python3
"""Lemma check: every 3x3 Latin array (symbols distinct in each row and column)
has a transversal (Proposition 1.4, case k = 3); intercalate-free arrays are counted separately.
Exhaustive over arrays with first row (0,1,2) and symbols in {0..8} (WLOG, by
relabelling symbols in order of first appearance)."""
import itertools
cnt = 0; bad = 0; icf = 0
def canonical(arr):
    # symbols in order of first appearance must be 0,1,2,...
    seen = []
    for x in arr:
        if x not in seen:
            seen.append(x)
    return seen == list(range(len(seen)))
for rest in itertools.product(range(9), repeat=6):
    arr = (0, 1, 2) + rest
    if not canonical(arr):
        continue
    L = [arr[0:3], arr[3:6], arr[6:9]]
    if any(len(set(r)) < 3 for r in L) or any(len({L[i][j] for i in range(3)}) < 3 for j in range(3)):
        continue
    cnt += 1
    if not any(L[i][j] == L[i2][j2] and L[i][j2] == L[i2][j]
           for i in range(3) for i2 in range(i + 1, 3) for j in range(3) for j2 in range(j + 1, 3)):
        icf += 1
    if not any(len({L[i][p[i]] for i in range(3)}) == 3 for p in itertools.permutations(range(3))):
        bad += 1; print('no transversal:', L)
print(f'3x3 Latin arrays (canonical labelling): {cnt}, intercalate-free: {icf}, without transversal: {bad}')
