#!/usr/bin/env python3
"""st5_plan.py LINES JOBNODES : job matrix for replay-st5.
LINES: table-line indices (tblL5 = K5_PHASE/lists/l5_ext.txt, 0-based) separated by commas/blanks; or `all` (every row of data/st5/lines.tsv), `k6`
(rows tagged K6*), `k5` (rows tagged *K5), `seeded` (rows with a stored seed under data/st5/seeds).  JOBNODES: pack lines (in table order) into one job until
the node total reaches this bound (a line above the bound is a job of its own).  Prints `jobs=<json list of "i:j:k">` and `n=<jobs>`, `lines=<count>`."""
import sys, os, json, re
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
rows = {}
order = []
for l in open(os.path.join(ROOT, 'data/st5/lines.tsv')):
    t = l.rstrip('\n').split('\t')
    if len(t) < 4 or not t[0].isdigit(): continue
    rows[int(t[0])] = (t[1], int(t[2]), t[3]); order.append(int(t[0]))
spec = sys.argv[1].strip(); bound = int(sys.argv[2] or 60000)
seeded = lambda i: os.path.exists(os.path.join(ROOT, 'data/st5/seeds/L%d/seed.bin' % i))
if spec == 'all': sel = order
elif spec == 'k6': sel = [i for i in order if rows[i][2].startswith('K6')]
elif spec == 'k5': sel = [i for i in order if rows[i][2].endswith('K5')]
elif spec == 'seeded': sel = [i for i in order if seeded(i)]
else:
    sel = [int(x) for x in re.split(r'[,\s]+', spec) if x]
    bad = [x for x in sel if x not in rows]
    if bad: sys.exit('unknown line indices: %s' % bad)
if not sel: sys.exit('empty selection')
jobs, cur, tot = [], [], 0
for i in sel:
    n = rows[i][1]
    if cur and tot + n > bound: jobs.append(cur); cur, tot = [], 0
    cur.append(i); tot += n
if cur: jobs.append(cur)
if len(jobs) > 256: sys.exit('GitHub matrix limit is 256 jobs (%d); select fewer lines or raise JOBNODES' % len(jobs))
print('jobs=' + json.dumps([':'.join(map(str, j)) for j in jobs])); print('n=%d' % len(jobs)); print('lines=%d' % len(sel))
