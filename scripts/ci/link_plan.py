#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""link_plan.py SPEC : job matrix of replay-link.  SPEC = all | comma list of part numbers (data/k5/linkparts.tsv).  Parts of mode `split` (line 538) belong to replay-st5-split and are
skipped (reported).  Prints jobs=<json list of "K@i:j:k">, n=, parts=."""
import sys, os, json, re
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
P = {}
for l in open(os.path.join(ROOT, 'data/k5/linkparts.tsv')):
    t = l.rstrip('\n').split('\t')
    if len(t) >= 5: P[int(t[0])] = (t[1], t[4])
spec = sys.argv[1].strip()
sel = sorted(P) if spec == 'all' else [int(x) for x in re.split(r'[,\s]+', spec) if x]
bad = [k for k in sel if k not in P]
if bad: sys.exit('unknown parts: %s' % bad)
skip = [k for k in sel if P[k][1] == 'split']
jobs = ['%d@%s' % (k, P[k][0]) for k in sel if P[k][1] != 'split']
if not jobs: sys.exit('empty selection')
print('jobs=' + json.dumps(jobs)); print('n=%d' % len(jobs)); print('parts=%d' % len(jobs)); print('partlist=' + ','.join(j.split('@')[0] for j in jobs))
if skip: print('skipped split parts (use replay-st5-split with linkpart): %s' % skip, file=sys.stderr)
