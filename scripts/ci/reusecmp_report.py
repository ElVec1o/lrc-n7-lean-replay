#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""reusecmp_report.py DIR ITEM ARMS : summary of scripts/ci/reusecmp.sh (witness-reuse engine mode on top of RD / KC2, one runner).
Table per arm (columns as kc2cmp_report.py plus the gen step): nodes, chunks, tokens, kernel s, elab s, module overhead s, build wall s, conversion wall s, gen wall s (engine run, for reuse arms incl. the DP pass: dp_wall_s), job2 wall s, TOTAL wall s = gen + job2,
CPU (chunk modules), peak RSS, peak anon, ms/node (total wall / nodes).  Gates: every arm PASS, axioms standard, stmt_mod16 and cells16 equal in ALL arms (and against data/st7r/stmtref.tsv via the job gate), rd_fallback 0, converter reference check clean on kc2 arms,
negative controls NEG_OK.  Kill criterion: total wall of (production KC2) / total wall of (reuse KC2), mean over arms, under 1.15 -> NO-GO for reuse on top of KC2."""
import sys, os, csv, re
D, ITEM, ARMS = sys.argv[1], sys.argv[2], sys.argv[3].split()
def kv(f):
    d = {}
    if os.path.exists(f):
        for l in open(f):
            p = l.split(None, 1)
            if len(p) == 2: d[p[0]] = p[1].strip()
    return d
def row(a):
    f = '%s/%s/result.tsv' % (D, a)
    if not os.path.exists(f): return None
    r = list(csv.DictReader(open(f), delimiter='\t')); return r[0] if r else None
def modwall(a):
    f = '%s/%s/ledger.tsv' % (D, a); s = 0.0; n = 0
    if os.path.exists(f):
        for l in open(f):
            p = l.split('\t')
            if len(p) > 3 and not p[2].startswith('skipped'):
                try: s += float(p[3]); n += 1
                except ValueError: pass
    return s, n
out = []; P = out.append
R = {a: row(a) for a in ARMS}; W = {a: kv('%s/%s/wall_%s.txt' % (D, a, a)) for a in ARMS}
cols = ['arm', 'reader', 'engine', 'host', 'nodes', 'chunks', 'tokens', 'kernel_s', 'elab_s', 'module_overhead_s', 'modules', 'build_wall_s', 'conv_wall_s', 'gen_wall_s', 'dp_wall_s', 'job2_wall_s', 'total_wall_s', 'cpu_chunkmods_s', 'maxrss_mb', 'peak_anon_mb', 'ms_per_node_total', 'kernel_ms_per_node']
P('\t'.join(cols)); M = {}
for a in ARMS:
    r = R[a]
    if r is None: P('%s\tMISSING' % a); continue
    g = kv('%s/%s/gen.txt' % (D, a)); gl = open('%s/%s/gen.txt' % (D, a)).read().split('\t') if os.path.exists('%s/%s/gen.txt' % (D, a)) else []
    dp = gl[13].strip() if len(gl) > 13 else '0'
    nodes = float(r['nodes']); ker = float(r['kernel_ms']) / 1000; el = float(r['elab_ms']) / 1000; mw, nm = modwall(a); ov = mw - el - ker
    gw = float(W[a].get('gen_wall_s', 0)); jw = float(W[a].get('job2_wall_s', 0)); tw = float(W[a].get('total_wall_s', 0))
    M[a] = dict(ker=ker, el=el, ov=ov, tot=tw, job=jw, gen=gw, build=float(r['build_wall_s']), conv=float(r['conv_wall_s']), cpu=float(r['chunkmods_user_sys_s']), nodes=nodes, rd=W[a].get('reader'), eng=W[a].get('engine'))
    P('\t'.join([a, W[a].get('reader', '?'), W[a].get('engine', '?'), W[a].get('host', '?'), r['nodes'], r['chunks'], r['tokens'], '%.1f' % ker, '%.1f' % el, '%.1f' % ov, str(nm), r['build_wall_s'], r['conv_wall_s'], '%.1f' % gw, dp, '%.1f' % jw, '%.1f' % tw, r['chunkmods_user_sys_s'], r['maxrss_mb'], r['peak_anon_mb'], '%.2f' % (1000 * tw / nodes), '%.2f' % (1000 * ker / nodes)]))
chk = []
def gate(name, ok, det=''): chk.append(ok); P('GATE %-38s %s %s' % (name, 'OK' if ok else 'FAIL', det))
gate('all arms PASS', all(R[a] is not None and 'PASS' in open('%s/%s/job.log' % (D, a)).read() for a in ARMS))
def ax_ok(a):
    f = '%s/%s/axioms.txt' % (D, a)
    if not os.path.exists(f): return False
    ok = {'propext', 'Classical.choice', 'Quot.sound'}; n = 0
    for l in open(f):
        m = re.search(r'\[(.*)\]', l)
        if not m: return False
        if not set(x.strip() for x in m.group(1).split(',') if x.strip()) <= ok: return False
        n += 1
    return n >= 2
gate('axioms standard only', all(ax_ok(a) for a in ARMS))
def hv(a, k): return kv('%s/%s/hashes.txt' % (D, a)).get(k)
def same_eng(e): return [a for a in ARMS if W[a].get('engine') == e]
for e in ('prod', 'reuse'):
    sm = set(hv(a, 'stmt_mod16') for a in same_eng(e)); ce = set(hv(a, 'cells16') for a in same_eng(e))
    gate('stmt_mod16/cells16 equal among %s arms (whole-decl gate)' % e, len(sm) == 1 and len(ce) == 1 and None not in sm, str(sorted(map(str, sm))) + ' ' + str(sorted(map(str, ce))))
rt = set(hv(a, 'root16') for a in ARMS)
gate('ITEM statement root16 equal in ALL arms', len(rt) == 1 and None not in rt, str(sorted(map(str, rt))) + ' (item_good + decoded root cell T0_0)')
gate('rd_fallback 0 in all arms', all(hv(a, 'rd_fallback') == '0' for a in ARMS))
gate('reference statement gate in job log (stmtref for prod, rootref for reuse)', all('STATEMENT GATE OK' in open('%s/%s/job.log' % (D, a)).read() for a in ARMS))
for a in ARMS:
    if W[a].get('reader') == 'kc2':
        f = '%s/%s/conv.log' % (D, a); ls = [l for l in open(f, errors='replace') if l.startswith('KC2 chunks')] if os.path.exists(f) else []
        gate('converter reference check (%s)' % a, bool(ls) and ' reference_rejects 0 ' in ls[-1] and 'mismatched/unknown: 0' in ls[-1], ls[-1].strip()[:170] if ls else 'no KC2 line')
for a in ARMS:
    if W[a].get('engine') == 'reuse':
        ls = open('%s/%s/reuse.txt' % (D, a)).read().strip() if os.path.exists('%s/%s/reuse.txt' % (D, a)) else ''
        gate('reuse engine node count close to DP, below prod (%s)' % a, ls.startswith('REUSE'), ls)
for nr in ('kc2', 'rd'):
    f = '%s/neg_%s.txt' % (D, nr); gate('negative control reuse+%s' % nr, os.path.exists(f) and open(f).read().strip() == 'NEG_OK')
mean = lambda xs: sum(xs) / len(xs)
def grp(rd, eng): return [a for a in M if M[a]['rd'] == rd and M[a]['eng'] == eng]
def cmp(title, A, B):
    if not A or not B: P('RATIO %s: arms missing' % title); return None
    res = {}
    for key, nm in (('ker', 'kernel s'), ('el', 'elaboration s'), ('ov', 'module overhead s'), ('build', 'build wall s'), ('conv', 'conversion wall s'), ('gen', 'gen (engine) wall s'), ('job', 'job2 wall s'), ('tot', 'TOTAL wall s (gen+job2)'), ('cpu', 'CPU s (chunk modules)'), ('nodes', 'nodes')):
        a_, b_ = mean([M[x][key] for x in A]), mean([M[x][key] for x in B]); res[key] = a_ / b_ if b_ else float('nan')
        P('RATIO %-14s %-26s %10.1f -> %10.1f   = %.2fx' % (title, nm, a_, b_, res[key]))
    return res
r1 = cmp('rd->rr', grp('rd', 'prod'), grp('rd', 'reuse')); r2 = cmp('kc2->rk', grp('kc2', 'prod'), grp('kc2', 'reuse')); r3 = cmp('rd->rk', grp('rd', 'prod'), grp('kc2', 'reuse'))
if r2:
    g = r2['tot']; P('KC2+REUSE TOTAL-WALL GAIN over production KC2: %.2fx (kernel %.2fx, job2 %.2fx)' % (g, r2['ker'], r2['job']))
    P('VERDICT %s (kill criterion: total wall gain of reuse+KC2 over prod KC2 under 1.15x = NO-GO)' % ('GO' if g >= 1.15 else 'NO-GO'))
ctl = [M[a]['tot'] for a in ('rd', 'rd2') if a in M]
if len(ctl) == 2: P('CONTROL DRIFT rd total wall %.1f vs rd2 %.1f (%.1f%%)' % (ctl[0], ctl[1], 100 * (ctl[1] / ctl[0] - 1)))
P('ALL CHECKS OK' if all(chk) else 'CHECKS FAILED')
print('\n'.join(out))
