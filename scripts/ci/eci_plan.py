#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""eci_plan.py SEL : matrix of the engine-only CI (engine-ci.yml).  Prints  jobs=<json>  and  n=<count>  (GITHUB_OUTPUT format).
SEL forms
  census:all | census:NAME1,NAME2,... | census:@FILE      shards of data/st7r/engineci/census_plan.tsv (columns shard thr wall_s ceil_mb tmo_s est_h ids); FILE = one shard name per line
  piece:ID1,ID2,...  | piece:@FILE                          one cert-mode piece job per item id (job name = id)
Every job: {mode, name, thr, wall, ceil}.  The ids of a census shard are read by the job from the plan file (not through the matrix: the matrix output is limited to 1 MB)."""
import json, sys, os
PLAN = 'data/st7r/engineci/census_plan.tsv'
sel = sys.argv[1] if len(sys.argv) > 1 else ''
mode, _, rest = sel.partition(':')
def names(r):
    if r.startswith('@'): return [l.strip() for l in open(r[1:]) if l.strip()]
    return [x for x in r.split(',') if x]
jobs = []
if mode == 'census':
    rows = [l.split('\t') for l in open(PLAN).read().split('\n')[1:] if l.strip()]
    want = [r[0] for r in rows] if rest == 'all' else names(rest)
    by = {r[0]: r for r in rows}
    for n in want:
        assert n in by, 'shard %s not in plan' % n
        r = by[n]; jobs.append({'mode': 'census', 'name': n, 'thr': int(r[1]), 'wall': int(r[2]), 'ceil': int(r[3])})
elif mode == 'piece':
    for n in names(rest):
        n, _, tmo = n.partition('@')   # ID@SECONDS : hard time limit of the engine step (default 10800)
        assert len(n) == 16 and all(c in '0123456789abcdef' for c in n), 'bad id %s' % n
        jobs.append({'mode': 'piece', 'name': n, 'thr': 1, 'wall': int(tmo or 0), 'ceil': 14000})
else:
    sys.exit('unknown selection %r' % sel)
assert jobs, 'nothing selected'
print('jobs=' + json.dumps(jobs, separators=(',', ':'))); print('n=%d' % len(jobs))
