#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""st7r_pack.py : packer of the St7R production replay (jobs of about 3 h planned wall, 3 lean workers each, waves of at most 12 jobs).
usage: st7r_pack.py ITEMS.tsv OUTDIR [--scenario low|central|high|none] [--soft 10800] [--hard 17640] [--safety 1.2] [--overhead 420]
                    [--wave 12] [--leaf-fixed 64] [--leaf-ms 11.8] [--split-ms 28] [--eng-ms 0.8] [--eng-bad-ms 9.4] [--queue-prefix r]
ITEMS.tsv = plan/items.tsv of tools/inventory.py (all KNOWN items).  With --scenario the tree is completed by SYNTHETIC items (clearly marked in jobs.tsv)
so that the totals match TREE_FIT (low 4.5e8 nodes / 229 splits, central 6.49e8 / 330, high 1.10e9 / 556); --scenario none packs the known items only.
Cost model of one item (seconds of job wall, everything inside one hosted job incl. engine regeneration):
  leaf : leaf_fixed + leaf_ms*1e-3*n + eng*1e-3*n        (RD fit of DIRECT_LEAF2: a945 661 s / 50,588 nodes, d591 131 s / 5,665 nodes, p252 333 s / 22,309 nodes  =>  64 s + 11.8 ms/node)
  split: leaf_fixed + split_ms*1e-3*n + 0.2e-3*n          (split_ms is an ESTIMATE, not measured: kind-2 path, packing step, D3 salt search)
  eng  : 0.8 ms/node (census average, f64) or 9.4 ms/node for the bad family (census items with bad>0; the 1,295 kids of 4395636b and ae3dbfb7 assumed bad)
A job is planned at  overhead + safety * sum(item costs) <= soft (3.0 h); one indivisible leaf item may go up to hard (4.9 h planned, hosted limit 355 min).
A split item whose planned cost exceeds hard is cut into equal parts (ASSUMES the converter can root a part at a chunk offset: NOT IMPLEMENTED, see REPORT section 3).
Output: jobs.tsv (job, wave, planned_s, expected_s, nodes, n_items, kinds, ids, synthetic), waves.tsv, queue.tsv (SCHED queue rows), summary.txt."""
import sys, math, collections, argparse, os

ap = argparse.ArgumentParser()
ap.add_argument('items'); ap.add_argument('out')
ap.add_argument('--scenario', default='none'); ap.add_argument('--soft', type=float, default=10800); ap.add_argument('--hard', type=float, default=17640)
ap.add_argument('--safety', type=float, default=1.2); ap.add_argument('--overhead', type=float, default=420); ap.add_argument('--wave', type=int, default=12)
ap.add_argument('--leaf-fixed', type=float, default=64); ap.add_argument('--leaf-ms', type=float, default=11.8); ap.add_argument('--split-ms', type=float, default=28.0)
ap.add_argument('--eng-ms', type=float, default=0.8); ap.add_argument('--eng-bad-ms', type=float, default=9.4); ap.add_argument('--queue-prefix', default='r')
ap.add_argument('--no-seed', action='store_true'); ap.add_argument('--chain-run', default='CHAIN_RUN'); ap.add_argument('--workflow', default='replay-st7r-recipe.yml'); ap.add_argument('--plan-path', default='data/st7r/plan/jobs.tsv'); ap.add_argument('--neg-every', type=int, default=1); ap.add_argument('--uniform-ms', type=float, default=0.0,
                help='if >0: cost = uniform_ms*n for every item (the lead\'s headline model, for comparison)')
a = ap.parse_args()
SC = {'low': (4.5e8, 229), 'central': (6.49e8, 330), 'high': (1.10e9, 556)}

items = []   # dict(id, cls, n, bad, syn)
for l in open(a.items).read().split('\n')[1:]:
    t = l.split('\t')
    if len(t) < 17 or t[0] == 'seed': continue
    cls = t[4] if t[5] == 'counted' else 'leaf'   # unprocessed known items are costed as leaves (their own nodes, estimated)
    n = int(t[6]) if t[5] == 'counted' else int(t[7])
    items.append(dict(id=t[0], cls=cls, n=n, bad=int(t[9]) != 0, syn=0, done=t[14] == 'yes'))
if not a.no_seed: items.append(dict(id='seed', cls='split', n=20000, bad=False, syn=0, done=False))
known_nodes = sum(i['n'] for i in items if i['cls'] in ('leaf', 'split'))
known_splits = sum(1 for i in items if i['cls'] == 'split')
synth_note = 'none'
if a.scenario in SC:
    T, S = SC[a.scenario]
    counted_nodes = 246528061 - 0   # counted own nodes of the known counted items (inventory_summary.txt)
    unproc_nodes = sum(int(l.split('\t')[7]) for l in open(a.items).read().split('\n')[1:] if l and l.split('\t')[5] == 'unprocessed')
    sf = max(0, S - known_splits)
    rem = T - counted_nodes - unproc_nodes - sf * 1_000_000
    sizes = sorted(int(l.split('\t')[6]) for l in open(a.items).read().split('\n')[1:] if l and l.split('\t')[4] == 'leaf' and l.split('\t')[5] == 'counted' and int(l.split('\t')[6]) > 0)
    k = 0
    for j in range(sf): items.append(dict(id='syn_split_%04d' % j, cls='split', n=1_000_000, bad=False, syn=1, done=False))
    # synthetic leaves: deterministic quantile walk over the counted leaf size distribution until the remainder is used (rem may be <0 => none)
    acc = 0; q = 0; step = 7919
    while acc < rem and sizes:
        s = sizes[(q * step) % len(sizes)]; q += 1
        if acc + s > rem: s = rem - acc
        items.append(dict(id='syn_leaf_%05d' % k, cls='leaf', n=s, bad=False, syn=1, done=False)); acc += s; k += 1
    synth_note = '%s: target %.3g nodes, %d splits; synthetic: %d splits (1e6 nodes each), %d leaves (%d nodes); known counted %d + unprocessed-est %d' % (a.scenario, T, S, sf, k, acc, counted_nodes, unproc_nodes)

def cost(i):   # seconds of job wall, expected (no safety factor)
    n = i['n']
    if a.uniform_ms > 0: return a.uniform_ms * 1e-3 * n
    eng = a.eng_bad_ms if i['bad'] else a.eng_ms
    if i['cls'] == 'split': return a.leaf_fixed + a.split_ms * 1e-3 * n + 0.2e-3 * n
    return a.leaf_fixed + a.leaf_ms * 1e-3 * n + eng * 1e-3 * n

units = []   # (planned_cost_s, expected_cost_s, nodes, id, syn, kind)
ncut = 0
for i in items:
    c = cost(i); p = a.safety * c
    if i['cls'] == 'split' and a.overhead + p > a.hard:      # cut the split item into equal parts (MISSING converter feature)
        k = math.ceil(p / (a.soft - a.overhead)); ncut += 1
        for r in range(k): units.append((p / k + a.leaf_fixed * a.safety, c / k + a.leaf_fixed, i['n'] // k, '%s#%d/%d' % (i['id'], r + 1, k), i['syn'], 'splitpart'))
    else: units.append((p, c, i['n'], i['id'], i['syn'], i['cls']))
# first-fit decreasing; an oversized indivisible unit gets its own job
units.sort(key=lambda u: -u[0])
bins = []   # [planned_sum, expected_sum, nodes, [units]]
for u in units:
    placed = False
    if a.overhead + u[0] <= a.soft:
        for b in bins:
            if b[4] == 0 and a.overhead + b[0] + u[0] <= a.soft: b[0] += u[0]; b[1] += u[1]; b[2] += u[2]; b[3].append(u); placed = True; break
    if not placed: bins.append([u[0], u[1], u[2], [u], 0 if a.overhead + u[0] <= a.soft else 1])
bins.sort(key=lambda b: -(b[0]))
os.makedirs(a.out, exist_ok=True)
jobs = []
with open(a.out + '/jobs.tsv', 'w') as o:
    o.write('job\twave\tplanned_s\texpected_s\tnodes\tn_items\tkinds\tids\tsynthetic\n')
    for k, b in enumerate(bins):
        w = k // a.wave + 1
        kinds = collections.Counter(u[5] for u in b[3])
        planned = a.overhead + b[0]; expected = a.overhead + b[1]
        jobs.append((k, w, planned, expected, b[2], len(b[3]), dict(kinds), b[3]))
        o.write('j%05d\t%d\t%.0f\t%.0f\t%d\t%d\t%s\t%s\t%d\n' % (k, w, planned, expected, b[2], len(b[3]), ','.join('%s:%d' % x for x in sorted(kinds.items())), ','.join(u[3] for u in b[3]), sum(u[4] for u in b[3])))
nw = max(j[1] for j in jobs)
with open(a.out + '/waves.tsv', 'w') as o:
    o.write('wave\tjobs\tplanned_max_h\texpected_sum_slot_h\tnodes\n')
    for w in range(1, nw + 1):
        js = [j for j in jobs if j[1] == w]
        o.write('%d\t%d\t%.2f\t%.1f\t%d\n' % (w, len(js), max(j[2] for j in js) / 3600, sum(j[3] for j in js) / 3600, sum(j[4] for j in js)))
with open(a.out + '/queue.tsv', 'w') as o:   # format of SCHED/queues/P0_st7r.tsv: id workflow inputs slots status run_id after note
    o.write('# id\tworkflow\tinputs (k=v;k=v)\tslots\tstatus(pending|dispatched|done|FAILED|hold)\trun_id\tafter(id or -)\tnote\n')
    for w in range(1, nw + 1):
        js = [j for j in jobs if j[1] == w]
        prev = '-' if w == 1 else '%s%03d' % (a.queue_prefix, w - 1)
        o.write('%s%03d\t%s\tcells=prod:%s:%d:%d;base_run=%s;rv_run=%s;maxpar=%d\t%d\tpending\t-\t%s\t%d jobs, planned max %.1f h, expected %.1f slot-h, %d nodes\n' % (
            a.queue_prefix, w, a.workflow, a.plan_path, w, a.neg_every, a.chain_run, a.chain_run, len(js), len(js), prev, len(js), max(j[2] for j in js) / 3600, sum(j[3] for j in js) / 3600, sum(j[4] for j in js)))
tot_e = sum(j[3] for j in jobs) / 3600; tot_p = sum(j[2] for j in jobs) / 3600
over = [j for j in jobs if j[2] > a.soft]
with open(a.out + '/summary.txt', 'w') as o:
    o.write('scenario %s | %s\n' % (a.scenario, synth_note))
    o.write('params soft %.0f hard %.0f safety %.2f overhead %.0f wave %d leaf_fixed %.0f leaf_ms %.2f split_ms %.1f eng %.1f/%.1f uniform %.1f\n' % (a.soft, a.hard, a.safety, a.overhead, a.wave, a.leaf_fixed, a.leaf_ms, a.split_ms, a.eng_ms, a.eng_bad_ms, a.uniform_ms))
    o.write('items %d (split items cut into parts: %d), units %d, nodes %d\n' % (len(items), ncut, len(units), sum(u[2] for u in units)))
    o.write('jobs %d, waves %d (<= %d jobs each), jobs planned above soft cap (single big item): %d\n' % (len(jobs), nw, a.wave, len(over)))
    o.write('slot-h expected %.0f, planned (with safety and overhead) %.0f, expected wall per job mean %.2f h max %.2f h\n' % (tot_e, tot_p, tot_e / len(jobs), max(j[3] for j in jobs) / 3600))
    o.write('wave wall (slowest job, planned): mean %.2f h; serial waves at 12 slots: %.1f days of wall (expected), %.1f days (planned)\n' % (
        sum(max(j[2] for j in jobs if j[1] == w) for w in range(1, nw + 1)) / nw / 3600, sum(max(j[3] for j in jobs if j[1] == w) for w in range(1, nw + 1)) / 86400, sum(max(j[2] for j in jobs if j[1] == w) for w in range(1, nw + 1)) / 86400))
    kc = collections.Counter(); kn = collections.Counter()
    for j in jobs:
        for u in j[7]: kc[u[5]] += 1; kn[u[5]] += u[2]
    o.write('units by kind: %s\n' % dict(kc)); o.write('nodes by kind: %s\n' % dict(kn))
print(open(a.out + '/summary.txt').read())
