#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""kc2cmp_report.py DIR ITEM ARMS : summary of scripts/ci/kc2cmp.sh (KC2 kernel checker against the RD control, same runner).
Per arm (from DIR/<arm>/): kernel s (sum of the `type checking` profiler lines of the chunk modules = result.tsv kernel_ms), elaboration s (elab_ms), module overhead (sum of module walls of the ledger minus elab minus kernel,
i.e. import loading, parsing, olean write, profiler output), job wall, build wall, conversion wall, CPU (user+sys of the chunk modules), peak RSS, peak footprint, ms/node (job wall / nodes), kernel ms per leaf.
Gates: every arm PASS, axioms standard only, stmt_mod16 and cells16 equal across ALL arms (same statements, same root cells), KC2 arms: rd_fallback 0 and the converter's reference check (KC2 line of conv.log) clean, negative control NEG_OK.
Kill criterion of the task: the kernel gain rd/kc2 (mean of the arms) under 2.5x -> prints NO-GO with the measured numbers."""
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
cols = ['arm', 'reader', 'host', 'nodes', 'chunks', 'tokens', 'kernel_s', 'elab_s', 'module_overhead_s', 'modules', 'build_wall_s', 'job_wall_s', 'conv_wall_s', 'cpu_chunkmods_s', 'maxrss_mb', 'peak_anon_mb', 'ms_per_node_job', 'kernel_ms_per_leaf']
P('\t'.join(cols))
M = {}
for a in ARMS:
    r = R[a]
    if r is None: P('%s\tMISSING' % a); continue
    nodes = float(r['nodes']); ker = float(r['kernel_ms']) / 1000; el = float(r['elab_ms']) / 1000; mw, nm = modwall(a); ov = mw - el - ker
    M[a] = dict(ker=ker, el=el, ov=ov, job=float(r['job_wall_s']), build=float(r['build_wall_s']), conv=float(r['conv_wall_s']), cpu=float(r['chunkmods_user_sys_s']), nodes=nodes, mw=mw)
    P('\t'.join([a, W[a].get('reader', '?'), W[a].get('host', '?'), r['nodes'], r['chunks'], r['tokens'], '%.1f' % ker, '%.1f' % el, '%.1f' % ov, str(nm), r['build_wall_s'], r['job_wall_s'], r['conv_wall_s'], r['chunkmods_user_sys_s'], r['maxrss_mb'], r['peak_anon_mb'], '%.2f' % (1000 * float(r['job_wall_s']) / nodes), '%.3f' % (1000 * ker / nodes)]))
chk = []
def gate(name, ok, det=''): chk.append(ok); P('GATE %-34s %s %s' % (name, 'OK' if ok else 'FAIL', det))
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
gate('axioms standard only', all(ax_ok(a) for a in ARMS), 'lines: ' + ','.join(str(sum(1 for _ in open('%s/%s/axioms.txt' % (D, a)))) if os.path.exists('%s/%s/axioms.txt' % (D, a)) else '-' for a in ARMS))
def hv(a, k): return kv('%s/%s/hashes.txt' % (D, a)).get(k)
sm = set(hv(a, 'stmt_mod16') for a in ARMS); ce = set(hv(a, 'cells16') for a in ARMS); dc = set(hv(a, 'decls') for a in ARMS)
gate('stmt_mod16 equal in all arms', len(sm) == 1 and None not in sm, str(sorted(map(str, sm)))); gate('cells16 equal in all arms', len(ce) == 1 and None not in ce, str(sorted(map(str, ce)))); gate('decls equal', len(dc) == 1, str(sorted(map(str, dc))))
kc = [a for a in ARMS if W[a].get('reader') == 'kc2']
gate('KC2 arms: rd_fallback 0', all(hv(a, 'rd_fallback') == '0' for a in kc))
def kcline(a):
    f = '%s/%s/conv.log' % (D, a)
    return [l for l in open(f, errors='replace') if l.startswith('KC2 chunks')] if os.path.exists(f) else []
for a in kc:
    if W[a].get('kc2check') == '1':
        ls = kcline(a); good = bool(ls) and ' reference_rejects 0 ' in ls[-1] and 'mismatched/unknown: 0' in ls[-1]
        gate('converter reference check (%s)' % a, good, ls[-1].strip()[:200] if ls else 'no KC2 line')
gate('negative control', open('%s/neg.txt' % D).read().strip() == 'NEG_OK' if os.path.exists('%s/neg.txt' % D) else False)
rd = [a for a in ARMS if W[a].get('reader') == 'rd' and a in M]; kk = [a for a in ARMS if W[a].get('reader') == 'kc2' and a in M]
if rd and kk:
    mean = lambda xs: sum(xs) / len(xs)
    for key, nm in (('ker', 'kernel s'), ('el', 'elaboration s'), ('ov', 'module overhead s'), ('build', 'build wall s'), ('job', 'job wall s'), ('cpu', 'CPU s (chunk modules)'), ('conv', 'conversion wall s')):
        a_, b_ = mean([M[x][key] for x in rd]), mean([M[x][key] for x in kk])
        P('RATIO %-24s rd %.1f  kc2 %.1f  rd/kc2 = %.2f' % (nm, a_, b_, a_ / b_ if b_ else float('nan')))
    g = mean([M[x]['ker'] for x in rd]) / mean([M[x]['ker'] for x in kk]); P('KERNEL GAIN %.2fx (per arm: rd %s kc2 %s)' % (g, ['%.1f' % M[x]['ker'] for x in rd], ['%.1f' % M[x]['ker'] for x in kk]))
    P('KERNEL PER LEAF: rd %.3f ms  kc2 %.3f ms' % (1000 * mean([M[x]['ker'] / M[x]['nodes'] for x in rd]), 1000 * mean([M[x]['ker'] / M[x]['nodes'] for x in kk])))
    P('VERDICT %s (kill criterion: kernel gain under 2.5x = NO-GO)' % ('GO' if g >= 2.5 else 'NO-GO'))
P('ALL CHECKS OK' if all(chk) else 'CHECKS FAILED')
print('\n'.join(out))
