#!/usr/bin/env python3
"""Summarise the logs into LaTeX tables (tables.tex) and a plain summary
(logs/SUMMARY.txt).  Every number in the paper's tables comes from here."""
import re, os, glob
from math import comb

def parse(path):
    """Return dict k -> {'aorb','bcls','pairs','checked','skipped','fails','e1','maxnodes'} and done flag."""
    res = {}; k = None; done = False; fails_list = []
    for line in open(path):
        m = re.match(r'n=(\d+) k=(\d+) \|Aut\|=(\d+) \|Gamma\|=(\d+) A-orbits=(\d+) B-classes=(\d+) pairs=(\d+)', line)
        if m:
            k = int(m.group(2))
            res[k] = dict(n=int(m.group(1)), aut=int(m.group(3)), aorb=int(m.group(5)), bcls=int(m.group(6)),
                          pairs=int(m.group(7)), checked=0, skipped=0, fails=0, e1=0, maxnodes=0, parts=0)
            continue
        m = re.match(r'part \d+/\d+: checked=(\d+) skipped_by_inversion=(\d+) fails=(\d+)(?: \(E1 by Hall-Paige without search: (\d+)\))? maxnodes=(\d+)', line)
        if m and k is not None:
            r = res[k]; r['checked'] += int(m.group(1)); r['skipped'] += int(m.group(2)); r['fails'] += int(m.group(3))
            r['e1'] += int(m.group(4) or 0); r['maxnodes'] = max(r['maxnodes'], int(m.group(5))); r['parts'] += 1
        if line.startswith('FAIL'):
            fails_list.append((k, line.strip()))
        if line.strip() == 'DONE':
            done = True
    return res, done, fails_list

def fmt(x):
    return f'{x:,}'.replace(',', '\\,')

out = []; summ = []
# ---- Table 1: exhaustive odd groups
rows = []
for name, label in [('G21', '$\\mathbb{Z}_7\\rtimes\\mathbb{Z}_3$ \\texttt{[21,1]}'),
                    ('G27a', '$\\mathrm{He}_3$ \\texttt{[27,3]}'),
                    ('G27b', '$\\mathbb{Z}_9\\rtimes\\mathbb{Z}_3$ \\texttt{[27,4]}')]:
    p = f'logs/{name}.log'
    if not os.path.exists(p):
        continue
    res, done, fl = parse(p)
    n = max(r['n'] for r in res.values())
    ks = sorted(res)
    complete = done and ks == list(range(1, n + 1)) and all(res[k]['parts'] == 2 for k in ks)
    tot_a = sum(res[k]['aorb'] for k in ks); tot_pairs = sum(res[k]['pairs'] for k in ks)
    tot_chk = sum(res[k]['checked'] for k in ks); tot_skip = sum(res[k]['skipped'] for k in ks)
    fails = sum(res[k]['fails'] for k in ks); mx = max(res[k]['maxnodes'] for k in ks)
    aut = res[ks[0]]['aut']
    rows.append(f'{label} & {aut} & {fmt(tot_a)} & {fmt(tot_pairs)} & {fmt(tot_chk)} & {fmt(mx)} & {fails} \\\\')
    summ.append(f'{name}: complete={complete} k=1..{n} A-orbits={tot_a} pairs={tot_pairs} checked={tot_chk} '
                f'skipped={tot_skip} fails={fails} maxnodes={mx}')
    # per-k table for the appendix
    pk = [f'{k} & {fmt(res[k]["aorb"])} & {fmt(res[k]["bcls"])} & {fmt(res[k]["checked"])} & {fmt(res[k]["maxnodes"])} \\\\' for k in ks]
    letter = {'G21': 'A', 'G27a': 'B', 'G27b': 'C'}[name]
    out.append(f'% per-k data for {name}\n\\newcommand{{\\perk{letter}}}{{%\n' + '\n'.join(pk) + '}\n')
out.append('\\newcommand{\\tableoddexh}{%\n' + '\n'.join(rows) + '}\n')

# ---- Table 2: partial odd groups
rows = []
for p in sorted(glob.glob('logs/partial/SG_*.log'), key=lambda s: tuple(map(int, re.findall(r'\d+', os.path.basename(s))))):
    nm = os.path.basename(p)[:-4]; n, i = map(int, nm[3:].split('_'))
    res, done, fl = parse(p)
    if not res:
        continue
    ks = sorted(res); aut = res[ks[0]]['aut']
    small = [k for k in ks if k <= n // 2]; large = [k for k in ks if k > n // 2]
    # contiguous ranges
    ksmall = max([k for k in range(3, n) if all(j in small for j in range(3, k + 1))] or [2])
    klarge = min([k for k in range(n - 2, n // 2, -1) if all(j in large for j in range(k, n - 1))] or [n - 1])
    fails = sum(res[k]['fails'] for k in ks); chk = sum(res[k]['checked'] for k in ks)
    complete = all(res[k]['parts'] == 2 for k in ks)
    rows.append(f'\\texttt{{[{n},{i}]}} & {aut} & $k\\le {ksmall}$ & $k\\ge {klarge}$ & {fmt(chk)} & {fails} \\\\')
    summ.append(f'{nm}: n={n} |Aut|={aut} verified k<= {ksmall} and k >= {klarge} (plus k<=4, k>=n-1 by Prop. 1.4) '
                f'checked={chk} fails={fails} parts_ok={complete} done={done}')
out.append('\\newcommand{\\tablepartial}{%\n' + '\n'.join(rows) + '}\n')

# ---- Table 3: all groups of order <= 24
rows = []; nsg = 0; allok = True
for p in sorted(glob.glob('logs/small/SG_*.log'), key=lambda s: tuple(map(int, re.findall(r'\d+', os.path.basename(s))))):
    nm = os.path.basename(p)[:-4]; n, i = map(int, nm[3:].split('_'))
    res, done, fl = parse(p)
    nsg += 1
    fails = sum(res[k]['fails'] for k in res) if res else None
    summ.append(f'{nm}: done={done} fails={fails} ' + ' '.join(f'k{k}:{res[k]["fails"]}' for k in sorted(res) if res[k]['fails']))
out.append(f'\\newcommand{{\\nsmallgroups}}{{{nsg}}}\n')
# classification of the failing representatives (classify_exceptions.py output)
if os.path.exists('logs/classification_small.txt'):
    cnt = {}; e2only = {}; sporadic = 0; nlines = 0
    for line in open('logs/classification_small.txt'):
        m = re.match(r'gapgrp/SG_(\d+)_(\d+)\.grp k=(\d+) .*: (\S+)$', line.strip())
        if not m:
            continue
        nlines += 1; lab = m.group(4); cnt[lab] = cnt.get(lab, 0) + 1
        if lab == 'SPORADIC':
            sporadic += 1
        if lab == 'E2':
            key = (int(m.group(1)), int(m.group(2)), int(m.group(3))); e2only[key] = e2only.get(key, 0) + 1
    out.append(f'\\newcommand{{\\nfailreps}}{{{nlines}}}\n\\newcommand{{\\nEone}}{{{cnt.get("E1", 0)}}}\n'
               f'\\newcommand{{\\nEonetwo}}{{{cnt.get("E1+E2", 0)}}}\n\\newcommand{{\\nEtwo}}{{{cnt.get("E2", 0)}}}\n'
               f'\\newcommand{{\\nsporadic}}{{{sporadic}}}\n')
    lst = ', '.join(f'\\texttt{{[{a},{b}]}} ($k={k}$)' for (a, b, k) in sorted(e2only))
    out.append(f'\\newcommand{{\\etwoonlylist}}{{{lst}}}\n')
    summ.append(f'classification: {nlines} failing representatives: {cnt}; E2-only cases: {sorted(e2only)}')
open('tables.tex', 'w').write('\n'.join(out))
open('logs/SUMMARY.txt', 'w').write('\n'.join(summ) + '\n')
print('\n'.join(summ))
