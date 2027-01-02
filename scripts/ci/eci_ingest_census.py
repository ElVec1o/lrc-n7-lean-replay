#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""eci_ingest_census.py OUTDIR MAC_DONE_LOG ARTDIR... : merge census artifacts (each ARTDIR = one downloaded cen-<shard> artifact) into
  OUTDIR/done_ci.log   all CI rows, OPEN_LEAVES done.log format (id status nodes leaves lps ncert cok cfail unproved bad unres sbytes cdmax hash secs nchildren)
  OUTDIR/done_all.log  Mac rows (MAC_DONE_LOG) + CI rows of ids the Mac did not count;  OUTDIR/queue_new.log  ids queued by the CI runs (children)
  OUTDIR/compare.txt   ids present in both: columns 2..4, 6..14 and 16 must be equal; column 5 (LP solve counter, a performance counter: the Mac binary has an LP shortcut) and column 15 (seconds) are reported, not compared
Checks: a row has 16 fields, status done|split, a split has exactly 1,000,000 nodes, a done item fewer; an id in two shards must agree; per shard `missing` = queue ids without a row (0 = shard complete).
Exit 1 on any conflict or malformed row.  Python glue, bounded (files of a few MB)."""
import sys, os, glob
out, mac = sys.argv[1], sys.argv[2]; arts = sys.argv[3:]
os.makedirs(out, exist_ok=True)
macrows = {}; order = []
for l in open(mac):
    f = l.split()
    if len(f) == 16 and f[0] != 'seed' and f[0] not in macrows: macrows[f[0]] = f; order.append(f[0])
def key(r): return r[:4] + r[5:14] + r[15:]
ci = {}; err = 0; shard_lines = []; qnew = []
for a in arts:
    d = a
    if not os.path.exists(d + '/done.log'):
        c = glob.glob(d + '/**/done.log', recursive=True)
        if not c: print('NO done.log in', a); err += 1; continue
        d = os.path.dirname(c[0])
    dl = [l.split() for l in open(d + '/done.log') if l.strip()]
    ql = [l.strip() for l in open(d + '/queue.log') if l.strip()] if os.path.exists(d + '/queue.log') else []
    seen = set()
    for f in dl:
        if f[0] == 'seed': continue
        if len(f) != 16 or f[1] not in ('done', 'split'): print('MALFORMED', a, f[:3]); err += 1; continue
        n = int(f[2])
        if (f[1] == 'split') != (n == 1000000) and not (f[1] == 'done' and n < 1000000): print('STATUS/NODES', a, f[:3]); err += 1
        if f[0] in ci and ci[f[0]][:14] + ci[f[0]][15:] != f[:14] + f[15:]: print('CONFLICT between shards', f[0]); err += 1
        ci[f[0]] = f; seen.add(f[0])
    miss = [q for q in ql if q not in seen]; nchild = sum(1 for q in ql if q not in macrows and q in ci or q not in seen)
    shard_lines.append((os.path.basename(os.path.normpath(a)), len(dl), len(ql), len(miss)))
    for q in ql: qnew.append(q)
with open(out + '/done_ci.log', 'w') as f:
    for k, v in ci.items(): f.write(' '.join(v) + '\n')
eq = dif = lpd = 0; diffs = []
def key(r): return r[:4] + r[5:14] + r[15:]
for k, v in ci.items():
    if k in macrows:
        m = macrows[k]
        if key(m) == key(v):
            eq += 1
            if m[4] != v[4]: lpd += 1
        else: dif += 1; diffs.append((k, m[:6], v[:6]))
with open(out + '/compare.txt', 'w') as f:
    f.write('overlap ids %d equal %d different %d (of the equal ones %d differ in the LP counter, column 5)\n' % (eq + dif, eq, dif, lpd))
    for d in diffs: f.write('DIFF %s mac %s ci %s\n' % d)
with open(out + '/done_all.log', 'w') as f:
    for k in order: f.write(' '.join(macrows[k]) + '\n')
    for k, v in ci.items():
        if k not in macrows: f.write(' '.join(v) + '\n')
open(out + '/queue_new.log', 'w').write('\n'.join(qnew) + '\n')
tot = sum(int(v[2]) for v in ci.values()); sp = sum(1 for v in ci.values() if v[1] == 'split')
print('CI rows %d (splits %d) nodes %d; overlap with Mac: equal %d different %d; shards:' % (len(ci), sp, tot, eq, dif))
for s in shard_lines: print('  shard %s done_rows %d queue %d missing %d' % s)
print('bad>0: %d  unres>0: %d' % (sum(1 for v in ci.values() if int(v[9]) > 0), sum(1 for v in ci.values() if int(v[10]) > 0)))
sys.exit(1 if err or dif else 0)
