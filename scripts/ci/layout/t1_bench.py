#!/usr/bin/env python3
"""t1_bench.py SRCROOT PREFIX FIRST K LAYOUT_DIR : LAYOUT_TEST T1 (2026-12-29).  Parallel-scaling microbenchmark of `lean` on real generated kernel-check modules.
SRCROOT/LRSpectrumFull/Delta5/K6/Fast3/Gen8/<PREFIX>_<i>.lean are ck-only modules (SPLIT=1 layout: import only MN64).  The bodies of the K modules FIRST..FIRST+K-1 are
concatenated into ONE module (same theorems, distinct ck_ names).  Runs (each run = n concurrent `lean` processes, each on its own copy with a distinct module name, same content):
  alone, 2 copies, 4 copies, alone again (drift check).  Records per process wall, user+sys CPU (wait4 rusage), max RSS (rusage), peak RssAnon (polled), exit code."""
import os, sys, re, time, subprocess, json
src, pfx, first, k, outd = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
gen8 = 'LRSpectrumFull/Delta5/K6/Fast3/Gen8'
d = os.path.join(src, gen8); os.makedirs(outd, exist_ok=True)
body = ''; head = None
for i in range(first, first + k):
    t = open(os.path.join(d, '%s_%d.lean' % (pfx, i))).read()
    m = re.search(r'^namespace [^\n]*\n\n', t, re.M); e = t.rindex('\nend ')
    assert 'import LRSpectrumFull.Delta5.K6' not in t, 'module %d imports a child module (not a base-only module)' % i
    if head is None: head = t[:m.end()]
    body += t[m.end():e + 1]
nsline = re.search(r'^namespace ([^\n]*)', head, re.M).group(1)
text = head + body + 'end ' + nsline + '\n'
LEAN = subprocess.check_output(['lake', 'env', 'which', 'lean'], text=True).strip()
LP = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], text=True).strip()
LIB = os.path.abspath('.lake/build/lib/lean'); env = dict(os.environ); env['LEAN_PATH'] = LIB + ':' + LP
sroot = os.path.join(outd, 'src'); lroot = os.path.join(outd, 'lib'); os.makedirs(os.path.join(sroot, gen8), exist_ok=True); os.makedirs(os.path.join(lroot, gen8), exist_ok=True)
print('merged module: %d ck modules, %d bytes, %d theorems' % (k, len(text), len(re.findall(r'^theorem ck_', text, re.M))), flush=True)
rows = []; serial = [0]
def run(n, label):
    ps = []; t0 = time.time()
    for j in range(n):
        serial[0] += 1; nm = 'LB%d' % serial[0]
        open(os.path.join(sroot, gen8, nm + '.lean'), 'w').write(text)
        c = [LEAN, '-R', sroot, '-o', os.path.join(lroot, gen8, nm + '.olean'), os.path.join(sroot, gen8, nm + '.lean')]
        lg = open(os.path.join(outd, nm + '.log'), 'w')
        ps.append(dict(p=subprocess.Popen(c, env=env, stdout=lg, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL), nm=nm, t0=time.time(), anon=0, wall=None))
    left = list(ps)
    while left:
        for r in list(left):
            try: a = int([l for l in open('/proc/%d/status' % r['p'].pid) if l.startswith('RssAnon:')][0].split()[1]); r['anon'] = max(r['anon'], a)
            except Exception: pass
            res = os.wait4(r['p'].pid, os.WNOHANG)
            if res[0]:
                r['wall'] = time.time() - r['t0']; r['ru'] = res[2]; r['rc'] = os.waitstatus_to_exitcode(res[1]); left.remove(r)
        time.sleep(0.5)
    tw = time.time() - t0
    for r in ps:
        ru = r['ru']; rows.append(dict(run=label, n=n, mod=r['nm'], wall=round(r['wall'], 1), user=round(ru.ru_utime, 1), sys=round(ru.ru_stime, 1), maxrss_mb=ru.ru_maxrss // 1024, anon_mb=r['anon'] // 1024, rc=r['rc']))
        print(json.dumps(rows[-1]), flush=True)
    print('RUN %s n=%d batch_wall %.1f' % (label, n, tw), flush=True)
    assert all(r['rc'] == 0 for r in ps), 'lean failed in run ' + label
    return tw
t = {}
t['alone1'] = run(1, 'alone1'); t['x2'] = run(2, 'x2'); t['x4'] = run(4, 'x4'); t['alone2'] = run(1, 'alone2')
ta = (t['alone1'] + t['alone2']) / 2
print('SUMMARY t_alone(avg of 2) %.1f  t_2copies %.1f  t_4copies %.1f  speedup2 = 2*ta/t2 = %.2f  speedup4 = 4*ta/t4 = %.2f' % (ta, t['x2'], t['x4'], 2 * ta / t['x2'], 4 * ta / t['x4']), flush=True)
json.dump(rows, open(os.path.join(outd, 't1_rows.json'), 'w'), indent=1)
