#!/usr/bin/env python3
"""Decide the pairs that snev.c reported as HARD (search exceeded HARDLIMIT nodes) with CP-SAT.
Results are accumulated in logs/hard_resolved.txt (one line per HARD pair: TRANSVERSAL with the
verified permutation, or the solver status).  Pairs already in that file are skipped.
Usage: python3 resolve_hard.py [LOG ...]   (default: all logs in logs/small and logs/partial)"""
import glob, re, os, sys
from cpsat_pair import read_grp, solve
logs = sys.argv[1:] or sorted(glob.glob('logs/small/*.log') + glob.glob('logs/partial/*.log'))
outf = 'logs/hard_resolved.txt'
done = set()
if os.path.exists(outf):
    for line in open(outf):
        m = re.match(r'(\S+) k=\d+ A=([\d,]*) B=([\d,]*):', line)
        if m: done.add(m.groups())
fh = open(outf, 'a'); new = 0; bad = 0
for log in logs:
    name = os.path.basename(log)[:-4]
    M = None
    for line in open(log):
        m = re.match(r'HARD A=\{([\d,]*)\} B=\{([\d,]*)\}', line)
        if not m or (name, m.group(1), m.group(2)) in done:
            continue
        if M is None:
            M = read_grp(f'gapgrp/{name}.grp')
        A = list(map(int, m.group(1).split(','))); B = list(map(int, m.group(2).split(',')))
        st, pi = solve(M, A, B, timelimit=3600)
        if st != 'TRANSVERSAL': bad += 1
        fh.write(f'{name} k={len(A)} A={m.group(1)} B={m.group(2)}: {st}' + (f' pi={pi}' if pi else '') + '\n'); fh.flush()
        done.add((name, m.group(1), m.group(2))); new += 1
print(new, 'new HARD pairs resolved;', bad, 'without a transversal found')
