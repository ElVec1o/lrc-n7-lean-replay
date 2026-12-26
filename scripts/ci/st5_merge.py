#!/usr/bin/env python3
"""st5_merge.py DIR : merge the per-line ledgers (DIR/**/ledger.tsv) into out/st5-ledger.tsv, write out/st5-proved.txt (lines with status PASS, one index per line)
and print a summary (lines, nodes, wall, peak memory, axiom sets)."""
import sys, glob, os
rows, hdr = [], None
for f in sorted(glob.glob(os.path.join(sys.argv[1], '**', 'ledger.tsv'), recursive=True)):
    L = open(f).read().splitlines(); hdr = L[0]; rows += L[1:]
rows.sort(key=lambda r: int(r.split('\t')[0]))
os.makedirs('out', exist_ok=True)
open('out/st5-ledger.tsv', 'w').write((hdr or '') + '\n' + '\n'.join(rows) + '\n')
P = [r.split('\t') for r in rows]
ok = [r for r in P if r[-1] == 'PASS']
open('out/st5-proved.txt', 'w').write(''.join('%s\n' % r[0] for r in ok))
nodes = sum(int(r[2]) for r in ok if r[2].isdigit()); w = sum(int(r[7]) for r in ok)
pk = max([float(r[8]) for r in P] or [0])
print('lines with a ledger: %d, PASS: %d, FAIL: %d' % (len(P), len(ok), len(P) - len(ok)))
print('nodes (PASS)=%d  lean_wall_sum=%ds (%.3f h)  per-node=%.2f ms  max_peak_anon=%.2f GB' % (nodes, w, w / 3600, 1000.0 * w / max(nodes, 1), pk))
print('axiom sets seen:', sorted(set(r[12] for r in P)))
print('modes:', sorted(set(r[3] for r in P)))
print('lines proved:', ' '.join(r[0] for r in ok))
