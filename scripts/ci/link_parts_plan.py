#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""link_parts_plan.py WALLS_TSV CAP_S : partition of the 509 usedLines into link parts (first-fit decreasing on estimated wall seconds).
WALLS_TSV: lines `idx<TAB>measured_total_wall_s<TAB>nodes...` (may miss lines; missing ones are estimated nodes * mean measured s/node).
Writes data/k5/linkparts.tsv: part<TAB>idx list (colon separated, ascending)<TAB>est_s<TAB>nodes<TAB>mode (normal | split: the one line that needs replay-st5-split)."""
import sys, os
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
nodes = {}
for l in open(os.path.join(ROOT, 'data/st5/lines.tsv')):
    t = l.rstrip('\n').split('\t')
    if len(t) >= 4 and t[0].isdigit(): nodes[int(t[0])] = int(t[2])
ids = [int(l.split('\t')[1]) for l in open(os.path.join(ROOT, 'data/k5/usedlines.tsv')) if l.strip()]
meas = {}
for l in open(sys.argv[1]):
    t = l.split('\t')
    if t[0].isdigit(): meas[int(t[0])] = int(t[1])
cap = int(sys.argv[2]); SPLIT = {538}
sn = sum(nodes[i] for i in meas if i in nodes); sw = sum(meas[i] for i in meas if i in nodes); rate = sw / sn
est = {i: (meas[i] if i in meas else int(nodes[i] * rate) + 120) for i in ids}
bins = []   # [load, idxs]
for i in sorted(ids, key=lambda i: (-est[i], i)):
    if i in SPLIT: bins.append([10 ** 9, [i]]); continue
    for b in bins:
        if b[0] + est[i] <= cap: b[0] += est[i]; b[1].append(i); break
    else: bins.append([est[i], [i]])
bins = [[sum(est[i] for i in b[1]), sorted(b[1])] for b in bins]
bins.sort(key=lambda b: b[1][0])
out = open(os.path.join(ROOT, 'data/k5/linkparts.tsv'), 'w')
for k, (ld, ix) in enumerate(bins):
    out.write('%d\t%s\t%d\t%d\t%s\n' % (k, ':'.join(map(str, ix)), ld if ix != [538] else 25000, sum(nodes[i] for i in ix), 'split' if ix == [538] else 'normal'))
out.close()
print('parts %d  lines %d  rate %.4f s/node  est total %.1f h' % (len(bins), sum(len(b[1]) for b in bins), rate, sum(est.values()) / 3600))
