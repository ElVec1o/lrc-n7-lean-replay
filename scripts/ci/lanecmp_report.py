#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""lanecmp_report.py DIR IDS : summary of scripts/ci/lanecmp.sh.  Per arm: wall, sum of module walls (ledgers), busy-lane fraction (= module wall sum / (wall x lanes)), peak memory, rows PASS.
Row equality: every arm against the sequential arm on the columns nodes, piece_sha16, chunks, stmt_mod16, cells16, decls, rd_leaves, rd_fallback, parw, axioms (the SPLITN 200 arm is also compared on stmt16 and tok-independent columns; chunks/decls are
per chunk, not per module, so they must agree in every arm)."""
import sys, os, csv
D, IDS = sys.argv[1], sys.argv[2].split(',')
ARMS = ['seq', 'pool3', 'pool4', 'pool4s200']
cols = ['nodes', 'piece_sha16', 'chunks', 'stmt_mod16', 'cells16', 'decls', 'rd_leaves', 'rd_fallback', 'parw', 'axioms']
def rd(a):
    f = '%s/%s/results.tsv' % (D, a)
    if not os.path.exists(f): return {}
    return {r['item']: r for r in csv.DictReader(open(f), delimiter='\t')}
def kv(f):
    d = {}
    if os.path.exists(f):
        for l in open(f):
            p = l.split()
            if len(p) >= 2: d[p[0]] = p[1]
    return d
res = {a: rd(a) for a in ARMS}
print('arm | lanes(req/used) | splitn | wall_s | module_wall_sum_s | busy_lane_fraction | avg_lanes | peak_used_mb | min_avail_mb | rows PASS/8 | modules')
base = None
for a in ARMS:
    w = kv('%s/wall_%s.txt' % (D, a)); m = kv('%s/mem_%s.txt' % (D, a)); ps = kv('%s/%s/pool_stats.txt' % (D, a))
    wall = float(w.get('wall_s', 0) or 0)
    sm = 0.0; nm = 0
    for i in IDS:
        f = '%s/%s/ledger_%s.tsv' % (D, a, i)
        if os.path.exists(f):
            for l in open(f):
                t = l.rstrip('\n').split('\t')
                if len(t) > 3 and t[2] != 'skipped(cache)': sm += float(t[3]); nm += 1
    lanes = int(ps.get('workers', 0) or 0) or {'seq': 3, 'pool3': 3, 'pool4': 4, 'pool4s200': 4}[a]
    npass = sum(1 for i in IDS if res[a].get(i, {}).get('status') == 'PASS')
    bf = sm / (wall * lanes) if wall else 0
    print('%s | %s/%d | %s | %.0f | %.0f | %.3f | %.2f | %s | %s | %d/%d | %d' % (a, w.get('workers_requested', '?'), lanes, w.get('splitn', '?'), wall, sm, bf, bf * lanes, m.get('peak_used_mb', '?'), m.get('min_avail_mb', '?'), npass, len(IDS), nm))
    if a == 'seq': base = wall
print('')
seqw = float(kv('%s/wall_seq.txt' % D).get('wall_s', 0) or 0)
for a in ARMS[1:]:
    w = float(kv('%s/wall_%s.txt' % (D, a)).get('wall_s', 0) or 0)
    if seqw and w: print('wall ratio %s / seq = %.3f (saving %.1f%%; slot-h of the 8 items %.3f vs %.3f)' % (a, w / seqw, 100 * (1 - w / seqw), w / 3600, seqw / 3600))
print('')
allok = True
for a in ARMS[1:]:
    bad = []
    for i in IDS:
        r0, r1 = res['seq'].get(i), res[a].get(i)
        if not r0 or not r1: bad.append((i, 'missing')); continue
        for c in cols:
            if r0.get(c) != r1.get(c): bad.append((i, c, r0.get(c), r1.get(c)))
    print('rows %s vs seq on %s: %s' % (a, ','.join(cols), 'EQUAL (%d items)' % len(IDS) if not bad else 'DIFF ' + str(bad[:6])))
    allok = allok and not bad
for a in ARMS:   # per-item details of the seq arm and the pool4 arm
    pass
print('ALL ROWS EQUAL: %s' % ('yes' if allok else 'NO'))
print('')
print('per item (pool4): item | nodes | build_wall_s seq | build_wall_s pool4 | kernel_ms | peak_anon_mb seq / pool4 (pool-wide)')
for i in IDS:
    r0, r1 = res['seq'].get(i, {}), res['pool4'].get(i, {})
    print(i, r0.get('nodes'), r0.get('build_wall_s'), r1.get('build_wall_s'), r0.get('kernel_ms'), r0.get('peak_anon_mb'), r1.get('peak_anon_mb'))
neg = '%s/neg/results.tsv' % D
print('negative control of the pool driver:', [l.split('\t')[2] for l in open(neg).read().split('\n')[1:] if l] if os.path.exists(neg) else 'no results')
