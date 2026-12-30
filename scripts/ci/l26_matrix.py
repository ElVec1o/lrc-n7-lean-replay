#!/usr/bin/env python3
"""l26_matrix.py SEL : job matrix of replay-l26 from data/l26/plan.tsv (cluster, chunks, nodes, segs, kids).
SEL: `all` | comma list of clusters (k054,k021) | `hN` (clusters of height N: 1 = leaves) | `hN-M`.  Prints jobs=<json list of {id,segs,chunks}> (heaviest first), n=, chunks=."""
import sys, os, json, re
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
rows = {}
for l in open(os.path.join(ROOT, os.environ.get('PLAN', 'data/l26/plan.tsv'))):   # PLAN=data/s7r/plan.tsv for replay-s7
    f = l.rstrip('\n').split('\t'); rows[f[0]] = dict(id=f[0], chunks=int(f[1]), segs=f[3], kids=[x for x in f[4].split(',') if x != '-'])
h = {}
def H(k):
    if k not in h: h[k] = 1 + max([H(c) for c in rows[k]['kids']] or [0])
    return h[k]
for k in rows: H(k)
sel = sys.argv[1].strip()
m = re.fullmatch(r'h(\d+)(?:-(\d+))?', sel)
if sel == 'all': ids = sorted(rows)
elif m: lo = int(m.group(1)); hi = int(m.group(2) or lo); ids = sorted(k for k in rows if lo <= h[k] <= hi)
else:
    ids = [x for x in re.split(r'[,\s]+', sel) if x]
    bad = [x for x in ids if x not in rows]
    if bad: sys.exit('unknown clusters: %s' % bad)
if not ids: sys.exit('empty selection')
ids.sort(key=lambda k: -rows[k]['chunks'])
if len(ids) > 256: sys.exit('GitHub matrix limit 256')
print('jobs=' + json.dumps([dict(id=k, segs=rows[k]['segs'], chunks=rows[k]['chunks']) for k in ids])); print('n=%d' % len(ids)); print('chunks=%d' % sum(rows[k]['chunks'] for k in ids))
