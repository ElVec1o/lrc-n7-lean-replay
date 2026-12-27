#!/usr/bin/env python3 -I
"""p3_merge.py ARTDIR OUT [LOCAL.tsv ...] : merge the rows.tsv of every artifact p3rows-* under ARTDIR into OUT (id tokens wallA hash X wallB nodesB hashB, sorted).
With LOCAL files (id tokens secs hash X, the local lanes' boxes_A.tsv / boxes_B.tsv): every id present in both must agree in tokens, hash and X exactly; prints
matches / mismatches / ci-only / local-only.  Also lists ANOMALY files, deferred ids and the box ids of data/p3/tiles_A.txt that are neither a row nor split into rows."""
import sys, os, glob
art, out = sys.argv[1], sys.argv[2]; locs = sys.argv[3:]
root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
rows = {}; dup = 0; anomalies = []; deferred = []
for d in sorted(glob.glob(os.path.join(art, '*'))):
    for f in glob.glob(os.path.join(d, '**', 'ANOMALY'), recursive=True): anomalies.append((f, open(f).read().strip()))
    for f in glob.glob(os.path.join(d, '**', 'deferred.txt'), recursive=True): deferred += open(f).read().split()
    for f in glob.glob(os.path.join(d, '**', 'rows.tsv'), recursive=True):
        for l in open(f):
            t = l.rstrip('\n').split('\t')
            if len(t) < 8: continue
            if t[0] in rows:
                dup += 1
                if [rows[t[0]][1], rows[t[0]][3], rows[t[0]][4]] != [t[1], t[3], t[4]]: anomalies.append((f, 'duplicate row differs: ' + t[0]))
            rows[t[0]] = t
with open(out, 'w') as o:
    for k in sorted(rows): o.write('\t'.join(rows[k]) + '\n')
print('rows %d (duplicates %d), anomalies %d, deferred %d' % (len(rows), dup, len(anomalies), len(set(deferred))))
for a in anomalies: print('ANOMALY', *a)
loc = {}
for lf in locs:
    for l in open(lf):
        t = l.split()
        if len(t) >= 5: loc.setdefault(t[0], []).append(t[1:5])
ok = bad = 0
for k, v in sorted(loc.items()):
    for x in v:
        if k in rows:
            c = rows[k]
            if [c[1], c[3], c[4]] == [x[0], x[2], x[3]]: ok += 1
            else: bad += 1; print('MISMATCH', k, 'ci', c[1:5], 'local', x)
print('compared with local: %d agree (tokens, hash, X), %d MISMATCH; local-only %d, ci-only %d' % (ok, bad, len([k for k in loc if k not in rows]), len([k for k in rows if k not in loc])))
tiles = [l.split()[0] for l in open(os.path.join(root, 'data/p3/tiles_A.txt')) if l.strip()]
miss = []
def covered(i):
    if i in rows:
        if rows[i][5] != '-': return True
        return covered(i + 'a') and covered(i + 'b')
    return False
miss = [i for i in tiles if not covered(i)]
print('boxes of plan A not yet complete: %d' % len(miss))
open(out + '.missing', 'w').write(','.join(miss) + '\n')
sys.exit(2 if (anomalies or bad) else 0)
