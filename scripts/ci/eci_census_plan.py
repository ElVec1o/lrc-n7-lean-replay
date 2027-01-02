#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""eci_census_plan.py ITEMS_TSV DONE_LOG QUEUE_LOG OUT_TSV : write data/st7r/engineci/census_plan.tsv (columns shard thr wall_s ceil_mb tmo_s est_h ids).
ITEMS_TSV = ST7R_PROD/plan/items.tsv (status `unprocessed` rows carry est_basis and nodes_est), DONE_LOG/QUEUE_LOG = OPEN_LEAVES/work/census/{done.log,queue.log}.
Shards: `test30` (20 overlap items already counted on the Mac + 10 unprocessed, for the byte-identity test), `blocker` (c416b8b88292ffc1 alone, thr 1), `bad01..` (bad family kids of ae3dbfb7 and 4395636b, thr 2),
`norm01..` (the other unprocessed items, thr 2: the f64 engine needs about 6 KB of memory per node of the item being searched, 5.7 GB near the 1e6 budget, so 3 threads can reach 17 GB).  Shard cost model: normal 0.78 ms/node, bad family 9.4 ms/node (ST7R_PROD REPORT); target 2.5 h of engine time per thread.
Shards are independent (item ids are content hashes, a child that already exists as an item file is never re-queued), so any shard can be run, resumed or skipped on its own."""
import sys, random
items, done, queue, out = sys.argv[1:5]
rows = [l.rstrip('\n').split('\t') for l in open(items)][1:]
qorder = [l.strip() for l in open(queue) if l.strip()]; qpos = {q: i for i, q in enumerate(qorder)}
donerows = {l.split()[0]: l.split() for l in open(done) if l.strip() and not l.startswith('seed')}
BLOCK = 'c416b8b88292ffc1'
unp = [r for r in rows if r[5] == 'unprocessed']; unp.sort(key=lambda r: qpos.get(r[0], 10**9))
def cost(r): return float(r[7]) * (9.4e-3 if r[8].startswith('ae3dbfb7') else 0.78e-3) + 1.0
bad = [r for r in unp if r[8].startswith('ae3dbfb7') and r[0] != BLOCK]; norm = [r for r in unp if not r[8].startswith('ae3dbfb7')]
def pack(rs, name, thr, target_s):
    shards = []; cur = []; c = 0.0
    for r in rs:
        cur.append(r[0]); c += cost(r)
        if c >= target_s: shards.append((cur, c)); cur = []; c = 0.0
    if cur: shards.append((cur, c))
    return [('%s%02d' % (name, i + 1), thr, ids, c) for i, (ids, c) in enumerate(shards)]
out_rows = []
# test shard: 20 counted overlap items (sizes 100..120k nodes; 6 of them from the bad family) + 10 unprocessed (6 normal, 4 bad family, smallest estimates)
random.seed(20270102)
dn = [(k, v) for k, v in donerows.items() if v[1] == 'done' and 100 <= int(v[2]) <= 120000]
badov = [k for k, v in dn if int(v[9]) > 0]; norov = [k for k, v in dn if int(v[9]) == 0]
ov = random.sample(badov, min(6, len(badov))) + random.sample(norov, 14)
u_norm = random.sample([r[0] for r in norm], 6); u_bad = random.sample([r[0] for r in bad], 4)
out_rows.append(('test30', 3, ov + u_norm + u_bad, 0.0, 1200, 2400))   # thr 3 was the test setting: 3 items of up to 6 GB each killed the runner guard at 14 GB; production shards use thr 2
out_rows.append(('blocker', 1, [BLOCK], 0.0, 14400, 20400))
for n, thr, ids, c in pack(bad, 'bad', 2, 2 * 2.5 * 3600): out_rows.append((n, thr, ids, c, 7200, 20400))
for n, thr, ids, c in pack(norm, 'norm', 2, 2 * 2.5 * 3600): out_rows.append((n, thr, ids, c, 7200, 20400))
roots = [i for n, thr, ids, c, w, t in out_rows if n != 'test30' for i in ids]
assert sorted(roots) == sorted(r[0] for r in unp), 'every unprocessed item must be the root of exactly one production shard'
with open(out, 'w') as f:
    f.write('shard\tthr\twall_s\tceil_mb\ttmo_s\test_h\tids\n')
    for n, thr, ids, c, wall, tmo in out_rows:
        f.write('%s\t%d\t%d\t14000\t%d\t%.2f\t%s\n' % (n, thr, wall, tmo, c / 3600.0 / thr, ','.join(ids)))
tot = sum(1 for n, *_ in out_rows if n != 'test30')
print('shards', len(out_rows), 'unprocessed', len(unp), 'bad family', len(bad) + 1, 'normal', len(norm))
for n, thr, ids, c, wall, tmo in out_rows: print(n, thr, len(ids), '%.2f h engine wall' % (c / 3600.0 / thr))
