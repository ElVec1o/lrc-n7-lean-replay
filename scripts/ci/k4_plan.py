#!/usr/bin/env python3
"""Matrix for the n7-k4-regen workflow.  usage: k4_plan.py SEL BUDGET
SEL = all | comma list of items `slice:lo-hi` (chunk index range, inclusive; `slice` alone = every chunk of the slice).
BUDGET = target reference process-seconds per job (sum of the original run's per-chunk seconds from k4regen/ledger_ck.tsv).
Prints `jobs=<json list of {id, items, secs}>` and `n=<count>`.  Whole slices are split by chunk range; small slices are packed together."""
import sys, json, os
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
sel, budget = sys.argv[1], int(sys.argv[2])
secs = {}
for l in open(os.path.join(ROOT, 'k4regen', 'ledger_ck.tsv')):
    if l.startswith('#'): continue
    f = l.rstrip('\n').split('\t'); s, k = f[0].rsplit('_', 1); secs.setdefault(s, {})[int(k)] = int(f[2])
slices = [l.split()[0] for l in open(os.path.join(ROOT, 'k4regen', 'slices.txt'))]
if sel == 'all':
    want = {s: (0, len(secs[s]) - 1) for s in slices}
else:
    want = {}
    for it in sel.split(','):
        s, _, r = it.partition(':'); lo, hi = (0, len(secs[s]) - 1) if not r else map(int, r.split('-'))
        assert s in secs and 0 <= lo <= hi < len(secs[s]), it
        want[s] = (lo, hi)
# split every slice into ranges <= budget
ranges = []
for s, (lo, hi) in want.items():
    cur, a = 0, lo
    for k in range(lo, hi + 1):
        if cur and cur + secs[s][k] > budget: ranges.append((cur, s, a, k - 1)); cur, a = 0, k
        cur += secs[s][k]
    ranges.append((cur, s, a, hi))
# first-fit decreasing packing
ranges.sort(reverse=True); bins = []
for r in ranges:
    for b in bins:
        if b[0] + r[0] <= budget: b[0] += r[0]; b[1].append(r); break
    else: bins.append([r[0], [r]])
jobs = [{'id': 'j%02d' % i, 'secs': b[0], 'items': ','.join('%s:%d-%d' % (r[1], r[2], r[3]) for r in b[1])} for i, b in enumerate(bins)]
print('jobs=' + json.dumps(jobs, separators=(',', ':'))); print('n=%d' % len(jobs))
sys.stderr.write('%d jobs, %d chunks, %d reference process-seconds\n' % (len(jobs), sum(r[3] - r[2] + 1 for r in ranges), sum(j['secs'] for j in jobs)))
