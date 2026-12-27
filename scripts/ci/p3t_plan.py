#!/usr/bin/env python3 -I
"""p3t_plan.py MODE BOXES TARGET_MTOK : job matrix for workflow replay-p3.
MODE: pilot | all | boxes (BOXES = explicit ids, comma/blank separated; also used to rerun deferred / failed tiles).  TARGET_MTOK = packed weight per job in M nodes.
Weight of a tile = its token count (data/p3/boxes_ci.tsv, exact output of two independent checkers) times a per-tile cost class factor (data/p3/p3t_factor.tsv: id factor; default 1).
Packing = longest-processing-time first.  Prints jobs=<json list of "NAME:id,id,...">, n, boxes, weight."""
import sys, os, json, re, math
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
mode, boxes_arg, target = sys.argv[1].strip(), sys.argv[2].strip(), float(sys.argv[3] or 4) * 1e6
tok = {}
for l in open(os.path.join(ROOT, 'data/p3/boxes_ci.tsv')):
    t = l.split()
    if len(t) >= 5: tok[t[0]] = int(t[1])
fac = {}
fp = os.path.join(ROOT, 'data/p3/p3t_factor.tsv')
if os.path.exists(fp):
    for l in open(fp):
        t = l.split()
        if len(t) == 2: fac[t[0]] = float(t[1])
def wt(i): return tok[i] * fac.get(i, 1.0)
if mode == 'pilot': sel = ['t00784']; pref = 'P'
elif boxes_arg or mode == 'boxes':
    sel = [x for x in re.split(r'[,\s]+', boxes_arg) if x]; pref = 'R'
    bad = [x for x in sel if x not in tok]
    if bad: sys.exit('unknown ids %s' % bad[:5])
elif mode == 'all': sel = sorted(tok); pref = 'J'
else: sys.exit('MODE must be pilot, all or boxes')
sel = sorted(set(sel), key=lambda i: (-wt(i), i))
tot = sum(wt(i) for i in sel); k = max(1, math.ceil(tot / target))
bins = [[0.0, []] for _ in range(k)]
for i in sel:
    b = min(bins, key=lambda x: x[0]); b[0] += wt(i); b[1].append(i)
bins = [b for b in bins if b[1]]
if len(bins) > 256: sys.exit('matrix limit 256, got %d' % len(bins))
out = ['%s%03d:%s' % (pref, n + 1, ','.join(sorted(b[1]))) for n, b in enumerate(bins)]
print('jobs=' + json.dumps(out)); print('n=%d' % len(out)); print('boxes=%d' % len(sel)); print('weight=%.1f' % (tot / 1e6))
