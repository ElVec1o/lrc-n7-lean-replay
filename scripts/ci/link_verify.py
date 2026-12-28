#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""link_verify.py PARTDIR [--glue AXGLUE.txt] [--expect all|N,..] : checks the link ledgers (link-p<k>.tsv found under PARTDIR) and, with --glue, compares each part's type/def hash
with the hypothesis of `hK5_of_parts` printed by the glue job (AXGLUE hyp k typehash= defhash=).  Exit 1 on any mismatch, failed row, missing expected part or non-standard axioms."""
import sys, os, re, glob
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
args = sys.argv[1:]; d = args[0]; glue = None; expect = None
if '--glue' in args: glue = args[args.index('--glue') + 1]
if '--expect' in args: expect = args[args.index('--expect') + 1]
P = {}
for l in open(os.path.join(ROOT, 'data/k5/linkparts.tsv')):
    t = l.rstrip('\n').split('\t')
    if len(t) >= 5: P[int(t[0])] = t[1]
rows = {}
for f in glob.glob(os.path.join(d, '**', 'link-p*.tsv'), recursive=True):
    t = open(f).read().splitlines()[1].split('\t')
    rows.setdefault(int(t[0]), []).append(t)
std = '[propext, Classical.choice, Quot.sound]'; bad = 0; defs = set()
for k in sorted(rows):
    for t in rows[k]:
        ok = t[7] == 'PASS' and t[6] == std and t[1] == P.get(k) and t[4].isdigit() and t[5].isdigit()
        if not ok: bad += 1; print('BAD part', k, t)
        defs.add(t[2])
    if len(set(tuple(t[4:6]) for t in rows[k])) > 1: bad += 1; print('PART', k, 'rows with different hashes')
if len(defs) > 1: bad += 1; print('DEFS sha differs between parts', defs)
exp = sorted(P) if expect == 'all' else ([int(x) for x in expect.split(',')] if expect else [])
miss = [k for k in exp if k not in rows]
if miss: bad += 1; print('MISSING parts', miss)
g = {}
if glue:
    for l in open(glue):
        m = re.search(r'AXGLUE hyp (\d+) typehash=(\d+) defhash=(\d+)', l)
        if m: g[int(m.group(1))] = (m.group(2), m.group(3))
    for k in sorted(rows):
        t = rows[k][0]
        if k not in g or g[k] != (t[4], t[5]): bad += 1; print('GLUE MISMATCH part', k, g.get(k), t[4:6])
    print('glue hypotheses %d, parts compared %d' % (len(g), len(rows)))
print('link ledgers: %d parts, %d with PASS, defs sha %s, bad %d' % (len(rows), sum(1 for k in rows if rows[k][0][7] == 'PASS'), sorted(defs), bad))
sys.exit(1 if bad else 0)
