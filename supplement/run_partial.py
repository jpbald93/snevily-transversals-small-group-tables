#!/usr/bin/env python3
"""Partial runs for the non-abelian groups of odd order 39..99.
Small k: every k >= 3 (upwards) with estimated pairs C(n,k)^2/(2 n^2 |Aut|) <= SMALL_BUDGET.
Large k: every k <= n-2 (downwards) with estimated pairs <= LARGE_BUDGET (the search is slower
for large k).  Two processes in parallel (parts 0/2 and 1/2).  Logs: logs/partial/SG_n_i.log.
k values already present in a log with both parts are not re-run.
Usage: python3 run_partial.py [SMALL_BUDGET [LARGE_BUDGET]]"""
import subprocess, os, sys, re
from math import comb
SMALL = float(sys.argv[1]) if len(sys.argv) > 1 else 1e8
LARGE = float(sys.argv[2]) if len(sys.argv) > 2 else 2e6
os.makedirs('logs/partial', exist_ok=True)
files = sorted([f for f in os.listdir('gapgrp') if f.startswith('SG_')],
               key=lambda f: tuple(map(int, f[3:-4].split('_'))))
for f in files:
    n, i = map(int, f[3:-4].split('_'))
    if n % 2 == 0 or n < 39:
        continue
    lines = open('gapgrp/' + f).read().split('\n')
    nag = int(lines[n + 2]); aut = int(lines[n + 3 + nag].split()[0])
    est = lambda k: comb(n, k) ** 2 / (2 * n * n * aut)
    ks = []
    for k in range(3, n // 2 + 1):
        if est(k) > SMALL or comb(n, k) > 4e8:
            break
        ks.append(k)
    big = []
    for k in range(n - 2, n // 2, -1):
        if est(k) > LARGE or comb(n, k) > 4e8:
            break
        big.append(k)
    path = f'logs/partial/{f[:-4]}.log'
    have = set()
    if os.path.exists(path):
        txt = open(path).read()
        if 'DONE' in txt:
            continue
        cur = None; parts = {}
        for line in txt.split('\n'):
            m = re.match(r'n=\d+ k=(\d+)', line)
            if m: cur = int(m.group(1)); parts[cur] = 0
            if line.startswith('part') and cur is not None: parts[cur] += 1
        have = {k for k, c in parts.items() if c == 2}
        # drop an incomplete trailing block
        keep = []; cur = None
        for line in txt.split('\n'):
            m = re.match(r'n=\d+ k=(\d+)', line)
            if m: cur = int(m.group(1))
            if line.startswith('#') or (cur in have):
                keep.append(line)
        open(path, 'w').write('\n'.join(l for l in keep if l) + '\n')
    log = open(path, 'a')
    log.write(f'# {f} n={n} |Aut|={aut} small k={ks} large k={big} budgets small={SMALL:g} large={LARGE:g}\n'); log.flush()
    for k in ks + big:
        if k in have:
            continue
        ps = [subprocess.Popen(['./snev', 'gapgrp/' + f, str(k), str(p), '2'], stdout=subprocess.PIPE, text=True) for p in (0, 1)]
        outs = [p.communicate()[0] for p in ps]
        log.write(outs[0]); log.write(''.join(l + '\n' for l in outs[1].splitlines() if not l.startswith('n='))); log.flush()
    log.write('DONE\n'); log.close()
    print(f, 'small', ks[-1] if ks else None, 'large', big[-1] if big else None, flush=True)
