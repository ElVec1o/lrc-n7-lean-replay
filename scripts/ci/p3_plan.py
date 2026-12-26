#!/usr/bin/env python3 -I
"""p3_plan.py JOBS BOXES TARGET_MTOK : job matrix for workflow p3-engine.
JOBS: test | all | blank.  BOXES: explicit box ids (comma/blank separated), overrides JOBS.  TARGET_MTOK: packed weight per job in millions of tokens.
Weight of a box = plan estimate x class factor (est<80k: 3.24, <250k: 1.93, else 1.4; the P3_TILER hold-out ratios).  Packing = longest-processing-time first.
Prints jobs=<json list of "NAME:id,id,...">, n=<jobs>, boxes=<count>, weight=<M tokens>."""
import sys, os, json, re, math
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
jobs_arg, boxes_arg, target = sys.argv[1].strip(), sys.argv[2].strip(), float(sys.argv[3] or 28) * 1e6
tiles = {}
for l in open(os.path.join(ROOT, 'data/p3/tiles_A.txt')):
    t = l.split()
    if len(t) == 6: tiles[t[0]] = int(t[5])
def wt(i):
    e = tiles[i]
    return e * (3.24 if e < 80000 else 1.93 if e < 250000 else 1.4)
if boxes_arg:
    sel = [x for x in re.split(r'[,\s]+', boxes_arg) if x]
    bad = [x for x in sel if x not in tiles]
    if bad: sys.exit('unknown box ids: %s' % bad[:5])
    pref = 'R'
elif jobs_arg == 'test':
    out = []
    for l in open(os.path.join(ROOT, 'data/p3/test_jobs.tsv')):
        t = l.split()
        if len(t) == 2: out.append('%s:%s' % (t[0], t[1]))
    print('jobs=' + json.dumps(out)); print('n=%d' % len(out)); print('boxes=%d' % sum(len(o.split(':')[1].split(',')) for o in out)); print('weight=0'); sys.exit(0)
elif jobs_arg == 'all':
    sel = sorted(tiles); pref = 'J'
else: sys.exit('JOBS must be test or all, or give BOXES')
sel = sorted(set(sel), key=lambda i: (-wt(i), i))
tot = sum(wt(i) for i in sel); k = max(1, math.ceil(tot / target))
bins = [[0.0, []] for _ in range(k)]
for i in sel:
    b = min(bins, key=lambda x: x[0]); b[0] += wt(i); b[1].append(i)
bins = [b for b in bins if b[1]]
if len(bins) > 256: sys.exit('matrix limit 256, got %d' % len(bins))
out = ['%s%03d:%s' % (pref, n + 1, ','.join(sorted(b[1]))) for n, b in enumerate(bins)]
print('jobs=' + json.dumps(out)); print('n=%d' % len(out)); print('boxes=%d' % len(sel)); print('weight=%.1f' % (tot / 1e6))
