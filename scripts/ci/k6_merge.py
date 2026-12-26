#!/usr/bin/env python3
"""k6_merge.py DIR : merge the per-piece ledgers (DIR/**/ledger.tsv) into out/k6-ledger.tsv and print a summary."""
import sys, glob, os
rows = []
hdr = None
for f in sorted(glob.glob(os.path.join(sys.argv[1], '**', 'ledger.tsv'), recursive=True)):
    L = open(f).read().splitlines()
    hdr = L[0]; rows += L[1:]
os.makedirs('out', exist_ok=True)
open('out/k6-ledger.tsv', 'w').write((hdr or '') + '\n' + '\n'.join(rows) + '\n')
n = len(rows); nodes = sum(int(r.split('\t')[1]) for r in rows); w = sum(int(r.split('\t')[4]) for r in rows)
pk = max([int(r.split('\t')[5]) for r in rows] or [0]); ok = sum(1 for r in rows if r.endswith('PASS'))
print('pieces with a PASS ledger: %d / %d  nodes=%d  lean_wall_sum=%ds (%.2f h)  max_peak_anon=%d MB  per-node=%.2f ms' % (ok, n, nodes, w, w / 3600, pk, 1000.0 * w / max(nodes, 1)))
ax = sorted(set(r.split('\t')[9] for r in rows)); print('axiom sets seen:', ax)
