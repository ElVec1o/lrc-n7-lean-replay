#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""chunkcmp_report.py DIR ITEM : table of the CHUNK_SIZE arms (out/chunkcmp/<NN>_<arm>/).  Thin glue, small files only."""
import sys, os, re, glob, importlib.util
D, ID = sys.argv[1], sys.argv[2]
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('gate', os.path.join(here, 'st7r_stmt_gate.py')); gate = importlib.util.module_from_spec(spec); spec.loader.exec_module(gate)
NODES_CENTRAL = 6.49e8
def kv(p):
    d = {}
    for l in open(p):
        t = l.split()
        if len(t) >= 2: d[t[0]] = t[1]
    return d
def fl(x):
    try: return float(x)
    except Exception: return float('nan')
arms = sorted(a for a in os.listdir(D) if os.path.isdir(os.path.join(D, a)) and re.match(r'\d\d_', a))
rows = []; ref = None
for a in arms:
    p = os.path.join(D, a)
    if not os.path.exists(p + '/result.tsv'):
        rows.append({'arm': a, 'fail': 'no result.tsv (rc %s)' % kv(D + '/wall_' + a + '.txt').get('rc')}); continue
    L = open(p + '/result.tsv').read().split('\n'); h = L[0].split('\t'); v = L[1].split('\t'); r = dict(zip(h, v)); r['arm'] = a
    w = kv(D + '/wall_' + a + '.txt'); r['maxnodes'] = w.get('maxnodes'); r['arm_wall'] = fl(w.get('wall_s'))
    hs = kv(p + '/hashes.txt'); r['parw'] = int(hs.get('parw', 0)); r['rd_fallback'] = hs.get('rd_fallback'); r['rd_leaves'] = hs.get('rd_leaves')
    dec = open(p + '/decl.txt', encoding='utf-8').read().split('\n')
    r['theorems'] = sum(1 for l in dec if l.startswith('theorem good_'))
    ig = [l for l in dec if l.startswith('theorem item_good')]; r['item_good'] = ig[0] if ig else None
    mod, cells = gate.load(p + '/decl.txt', r['parw']); r['T0_0'] = cells.get(0)
    ax = open(p + '/axioms.txt').read() if os.path.exists(p + '/axioms.txt') else ''
    r['axioms_std'] = bool(ax) and not re.search(r'sorryAx|ofReduceBool|trustCompiler', ax)
    mk = open(p + '/mkmod.txt').read(); m = re.search(r'chunks (\d+) tokens (\d+) nodes (\d+)', mk); r['chunks'] = int(m.group(1)); r['ntok'] = int(m.group(2))
    led = [l.split('\t') for l in open(p + '/ledger.tsv')] if os.path.exists(p + '/ledger.tsv') else []
    r['modwall_sum'] = sum(fl(x[3]) for x in led if 'E_' in x[0]); r['maxmodwall'] = max([fl(x[3]) for x in led if 'E_' in x[0]] or [0])
    pk = kv(p + '/peak.txt') if os.path.exists(p + '/peak.txt') else {}; r['peak_anon'] = pk.get('peak_sum_rssanon_mb'); r['peak_used'] = pk.get('peak_used_mb')
    rows.append(r)
ok = [r for r in rows if 'fail' not in r]
ref = ok[0] if ok else None
print('CHUNKCMP item %s arms %d (order of execution; first row is the control, a last control repeats it)' % (ID, len(arms)))
hdr = ['arm', 'maxn', 'splitn', 'nodes', 'chunks', 'nd/chunk', 'theorems', 'modules', 'kernel_s', 'elab_s', 'ovh_s', 'modcpu_s', 'total_cpu_s', 'modwall_sum', 'build_wall', 'job_wall', 'kern_ms/node', 'job_ms/node', 'cpu_ms/node', 'maxrss_mb', 'peak_anon_mb', 'gate', 'fallback', 'axioms']
print('\t'.join(hdr))
for r in rows:
    if 'fail' in r: print(r['arm'], 'FAIL', r['fail']); continue
    n = fl(r['nodes']); k = fl(r['kernel_ms']) / 1000; e = fl(r['elab_ms']) / 1000; mc = fl(r['chunkmods_user_sys_s'])
    tot = fl(r['conv_s']) + fl(r['dict_user_sys_s']) + mc + fl(r['check_user_sys_s'])
    g = 'OK' if (r['item_good'] == ref['item_good'] and r['T0_0'] == ref['T0_0'] and r['parw'] == ref['parw']) else 'DIFF'
    r['g'] = g; r['kern_mn'] = k * 1000 / n; r['job_mn'] = fl(r['job_wall_s']) * 1000 / n; r['cpu_mn'] = (mc + fl(r['conv_s'])) * 1000 / n
    print('\t'.join(str(x) for x in [r['arm'], r['maxnodes'], r['splitn'], int(n), r['chunks'], '%.1f' % (n / r['chunks']), r['theorems'], r['modules'], '%.0f' % k, '%.0f' % e, '%.0f' % (mc - k - e), '%.0f' % mc, '%.0f' % tot, '%.0f' % r['modwall_sum'], r['build_wall_s'], r['job_wall_s'],
                                   '%.2f' % r['kern_mn'], '%.2f' % r['job_mn'], '%.2f' % r['cpu_mn'], r['maxrss_mb'], r['peak_anon'], g, '%s/%s' % (r['rd_fallback'], r['rd_leaves']), 'std' if r['axioms_std'] else 'BAD']))
print('GATE: item_good line, root cell T0_0 (decoded with W=parw) and parw equal to the first arm: %s' % ', '.join('%s %s' % (r['arm'], r.get('g', '-')) for r in rows if 'fail' not in r))
if ref: print('item_good (control): %s' % ref['item_good'][:300])
print('PROJECTION (central %.3g nodes, slot-h = nodes * ms/node / 3.6e6, job wall rate and CPU rate):' % NODES_CENTRAL)
for r in ok: print('%s maxn %s splitn %s job %.2f ms/node -> %.0f slot-h ; cpu %.2f ms/node -> %.0f slot-h' % (r['arm'], r['maxnodes'], r['splitn'], r['job_mn'], NODES_CENTRAL * r['job_mn'] / 3.6e6, r['cpu_mn'], NODES_CENTRAL * r['cpu_mn'] / 3.6e6))
