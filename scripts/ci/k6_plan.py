#!/usr/bin/env python3
"""k6_plan.py PIECES START COUNT : matrix of K6 P1 pieces for replay-k6-p1.
PIECES: explicit ids `cell/id` separated by commas/blanks/newlines (e.g. c1_8/z1p0_b0); if blank, the slice START..START+COUNT of data/k6/p1_pieces.txt;
`all` = every piece.  Prints `pieces=<json list>` and `n=<count>` for $GITHUB_OUTPUT.  Unknown ids are an error."""
import sys, os, json, re
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
allp = [l.strip() for l in open(os.path.join(ROOT, 'data/k6/p1_pieces.txt')) if l.strip()]
spec, start, count = sys.argv[1], int(sys.argv[2] or 0), int(sys.argv[3] or 0)
spec = spec.strip()
if spec == 'all': sel = allp
elif spec:
    sel = [x for x in re.split(r'[,\s]+', spec) if x]
    bad = [x for x in sel if x not in allp]
    if bad: sys.exit('unknown piece ids: %s' % bad)
else:
    if count <= 0: sys.exit('give pieces or a positive count')
    sel = allp[start:start + count]
if not sel: sys.exit('empty selection')
if len(sel) > 250: sys.exit('GitHub matrix limit is 256 jobs; use start/count')
print('pieces=' + json.dumps(sel)); print('n=%d' % len(sel))
