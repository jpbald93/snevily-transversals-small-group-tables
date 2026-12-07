#!/usr/bin/env python3
"""Identify the hand-built groups with GAP's SmallGroups library (IdGroup) and
check |Aut| against GAP.  Writes logs/idgroups.log."""
import subprocess, sys
names = sys.argv[1:]
script = []
for nm in names:
    lines = open(nm + '.grp').read().split('\n')
    n = int(lines[0]); T = [list(map(int, lines[1 + i].split())) for i in range(n)]
    perms = ['PermList([' + ','.join(str(T[x][g] + 1) for x in range(n)) + '])' for g in range(n)]
    script.append(f'G := Group({",".join(perms)});; Print("{nm} ", IdGroup(G), " |Aut|=", Size(AutomorphismGroup(G)), "\\n");')
script.append('QUIT;')
open('/tmp/id.g', 'w').write('\n'.join(script))
out = subprocess.run(['gap', '-q', '/tmp/id.g'], capture_output=True, text=True).stdout
print(out, end='')
