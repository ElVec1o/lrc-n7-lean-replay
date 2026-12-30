#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""s7r_plan.py PLAN_TREE_DIR SIZE_LOGS_DIR OUT_DIR : data/s7r/{clusters,cover,plan}.tsv for the cluster replay of St(6; L22s7) (the same files as data/l26 for St(6; L26)).
PLAN_TREE_DIR = output of GEN_M23/ci/m23_tree_plan.py (clusters.tsv, cover.tsv); SIZE_LOGS_DIR = one wconv count-mode log per piece (`PIECE <pid> first_chunk 0 chunks N nodes M digest D`).
plan.tsv: cluster TAB chunks TAB nodes TAB segs TAB kids, segs = pid:from:to:piecechunks:piecedigest joined by ';' (the digest is the one wconv prints for the whole piece)."""
import sys, os, re
pt, sl, out = sys.argv[1:4]
dig = {}; nch = {}
for f in sorted(os.listdir(sl)):
    for l in open(os.path.join(sl, f)):
        m = re.match(r'PIECE (\w+) first_chunk 0 chunks (\d+) nodes (\d+) digest (\w+)', l)
        if m: dig[m.group(1)] = m.group(4); nch[m.group(1)] = int(m.group(2))
cl = [l.rstrip('\n').split('\t') for l in open(pt + '/clusters.tsv')]
segs = {}
for l in open(pt + '/cover.tsv'):
    p, a, b, n, k = l.rstrip('\n').split('\t')
    assert int(n) == nch[p], (p, n, nch[p])
    segs.setdefault(k, []).append('%s:%s:%s:%s:%s' % (p, a, b, n, dig[p]))
os.makedirs(out, exist_ok=True)
with open(out + '/plan.tsv', 'w') as fh:
    for c in cl:
        fh.write('\t'.join([c[0], c[3], c[4], ';'.join(segs[c[0]]), c[6] or '-']) + '\n')
for n in ('clusters.tsv', 'cover.tsv'): open(os.path.join(out, n), 'w').write(open(os.path.join(pt, n)).read())
print('clusters', len(cl), 'chunks', sum(int(c[3]) for c in cl), 'nodes', sum(int(c[4]) for c in cl), 'pieces', len(dig))
