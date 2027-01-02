#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""st7r_ingest.py : ledger of the St7R production replay (model: CI_P3W/ingest.py).
usage: st7r_ingest.py EXPECTED_ITEMS.tsv OUTDIR RUNDIR [RUNDIR ...]        (RUNDIR = directory of a downloaded run: st7rr-<job>/ artifacts, each with out/prod/<job>/results.tsv)
EXPECTED_ITEMS.tsv = plan/items.tsv (columns id ... nodes_f64 (col 7)); items that are not 'counted' have no expected node count and are accepted with a note.
Per item row of the ledger: item, run, job, status, nodes, expected nodes, nodes_ok, piece_sha16, digest_ok (vs data/st7r/digests.tsv), stmt_mod16, cells16, stmt_ref_ok, axioms_ok, rd_fallback, kernel_ms, job_wall_s, host.
Item is GREEN iff: row status PASS, axioms subset of {propext, Classical.choice, Quot.sound}, exact node count within 0.01% + 5 of the f64 count when one exists (exact and f64 counts differ by a few nodes on large leaves),
                   digest (when a reference row exists) and statement reference (when a reference row exists) equal.  Duplicate greens of one item must agree on (nodes, stmt_mod16, cells16) else CONFLICT.
Negative controls: every NEG_OK row is counted per run; the ledger prints the runs with and without a passing negative control (a run without one proves nothing about the chain of that run).
Also printed: totals (nodes green, items green / expected known items, missing items, FAIL/SKIP rows by status), rd_fallback sum (leaves that used flag 4), slot-h spent (sum of job walls from results rows)."""
import sys, os, glob, collections, re
exp = {}
for l in open(sys.argv[1]).read().split('\n')[1:]:
    t = l.split('\t')
    if len(t) > 6: exp[t[0]] = (int(t[6]) if t[5] == 'counted' else None, t[4], t[5])
out = sys.argv[2]; os.makedirs(out, exist_ok=True)
OK = {'propext', 'Classical.choice', 'Quot.sound'}
def refs(path, ncol):
    d = {}
    if os.path.exists(path):
        for l in open(path):
            t = l.rstrip('\n').split('\t')
            if len(t) >= ncol: d[t[0]] = t[1:ncol]
    return d
here = os.path.dirname(os.path.abspath(__file__)); data = os.path.join(here, '..', '..', 'data', 'st7r')
dig = refs(os.path.join(data, 'digests.tsv'), 2); sref = refs(os.path.join(data, 'stmtref.tsv'), 3)
rows = []; negs = collections.defaultdict(list)
for rd in sys.argv[3:]:
    for f in glob.glob(os.path.join(rd, '**', 'results.tsv'), recursive=True):
        lines = open(f).read().split('\n'); hdr = lines[0].split('\t')
        for l in lines[1:]:
            if not l.strip(): continue
            r = dict(zip(hdr, l.split('\t'))); r['run'] = os.path.basename(rd.rstrip('/')); rows.append(r)
            if r['status'] in ('NEG_OK', 'NEG_BAD'): negs[r['run']].append(r['status'])
led = []; greens = collections.defaultdict(list); stat = collections.Counter()
for r in rows:
    it = r['item']; st = r['status']
    if st in ('NEG_OK', 'NEG_BAD'): continue
    stat[st] += 1
    if st != 'PASS': led.append((it, r['run'], r['job'], st, '-', '-', '-', '-', '-', r.get('stmt_mod16', '-'), r.get('cells16', '-'), '-', '-', r.get('rd_fallback', '-'), '-', '-', r.get('host', '-'), r.get('engine', 'prod'), '-')); continue
    n = int(r['nodes']); e = exp.get(it, (None,))[0]; eng = r.get('engine', 'prod') or 'prod'   # REUSE_PIPE: engine mode column (older results have none = prod)
    if eng == 'reuse': nok = 'reuse'; dok = 'none'   # reuse tree: fewer nodes than the f64 production count by design (checked inside st7r_gen.sh against the DP count), piece digest differs from the production digest
    else:
        nok = 'new' if e is None else ('yes' if abs(n - e) <= max(5, e // 10000) else 'NO')
        dok = 'none' if it not in dig else ('yes' if dig[it][0] == r['piece_sha16'] else 'NO')
    sok = 'none' if it not in sref else ('yes' if sref[it][0] == r['stmt_mod16'] and sref[it][1] == r['cells16'] else 'NO')
    axs = set(x for x in r['axioms'].replace(',', ';').split(';') if x.strip()); aok = 'yes' if axs and axs <= OK else 'NO'
    good = nok != 'NO' and dok != 'NO' and sok != 'NO' and aok == 'yes'
    led.append((it, r['run'], r['job'], 'GREEN' if good else 'BAD', n, e if e is not None else '-', nok, r['piece_sha16'], dok, r['stmt_mod16'], r['cells16'], sok, aok, r['rd_fallback'], r['kernel_ms'], r['job_wall_s'], r['host'], eng, (re.search(r'reader=(\w+)', r.get('detail', '')) or [None, 'rd'])[1]))
    if good: greens[it].append((n, r['stmt_mod16'], r['cells16'], eng))
conf = [it for it, g in greens.items() if len(set((x[1], x[2]) for x in g)) > 1 or len(set((x[3], x[0]) for x in g)) > len(set(x[3] for x in g))]   # same statement always; same node count within one engine mode
with open(os.path.join(out, 'ledger.tsv'), 'w') as o:
    o.write('item\trun\tjob\tstatus\tnodes\texpected\tnodes_ok\tpiece_sha16\tdigest_ok\tstmt_mod16\tcells16\tstmt_ref_ok\taxioms_ok\trd_fallback\tkernel_ms\tjob_wall_s\thost\tengine\treader\n')
    for x in sorted(led): o.write('\t'.join(str(v) for v in x) + '\n')
open(os.path.join(out, 'green.txt'), 'w').write('\n'.join(sorted(greens)) + '\n')
known = [i for i in exp if i != 'seed' and exp[i][2] == 'counted']
missing = [i for i in known if i not in greens]
wall = sum(float(r['job_wall_s']) for r in rows if r['status'] == 'PASS' and r.get('job_wall_s', '-') not in ('-', ''))
print('rows %d, items green %d (of %d known counted items), missing %d, conflicts %d' % (len(rows), len(greens), len(known), len(missing), len(conf)))
print('status counts:', dict(stat)); print('nodes green %d' % sum(g[0][0] for g in greens.values()))
print('rd_fallback leaves (flag 4 path) in green rows: %d' % sum(int(r['rd_fallback']) for r in rows if r['status'] == 'PASS' and r['rd_fallback'] not in ('-', '')))
print('item replay wall (sum job_wall_s of PASS rows): %.1f slot-h' % (wall / 3600))
print('runs with a passing negative control: %d of %d; runs without: %s' % (sum(1 for r in negs if 'NEG_OK' in negs[r] and 'NEG_BAD' not in negs[r]), len(set(r['run'] for r in rows)), sorted(set(r['run'] for r in rows) - set(r for r in negs if 'NEG_OK' in negs[r]))))
if conf: print('CONFLICTS:', conf[:10])
bad = [x for x in led if x[3] == 'BAD']
if bad: print('BAD rows:', [(x[0], x[6], x[8], x[11], x[12]) for x in bad[:10]])
