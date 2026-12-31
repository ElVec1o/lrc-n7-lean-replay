#!/usr/bin/env python3
"""par_build_st7r.py (copy of par_build.py + peak-footprint sampling for the St7R recipe test; writes out/peak-<NAME>.txt)  LIST NAME [WORKERS=3] : compile the modules of LIST (dependency order) with up to WORKERS `lean` processes at once, respecting the imports
between the listed modules.  Same ledger as build.sh (out/ledger-NAME.tsv), logs in out/logs/<module>.log.  Resumable: a module whose olean exists and whose
source sha256 equals the one stored next to it (<olean>.srcsha) is skipped.  Footprint gate: the summed RssAnon of all lean children above LIMKB kills everything.
Thin glue only (bounded memory): the compilation is done by lean."""
import sys, os, re, subprocess, time, hashlib, signal, atexit
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
os.chdir(ROOT)
LIST, NAME = sys.argv[1], sys.argv[2]; W = int(sys.argv[3]) if len(sys.argv) > 3 else 3
LIMKB = int(os.environ.get('LIMKB', '14000000'))
mods = [l.strip() for l in open(LIST) if l.strip()]
OUT = '.lake/build/lib/lean'
LP = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], capture_output=True, text=True, check=True).stdout.strip()
LEAN = subprocess.run(['lake', 'env', 'which', 'lean'], capture_output=True, text=True, check=True).stdout.strip()
os.makedirs('out/logs', exist_ok=True)
rel = lambda m: m.replace('.', '/')
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
imp = re.compile(r'^import\s+(\S+)', re.M)
deps = {}; mset = set(mods)
for m in mods:
    src = open(rel(m) + '.lean', encoding='utf-8').read()
    deps[m] = [d for d in imp.findall(src) if d in mset]
done, running, failed = set(), {}, []
PEAK = {'anon_kb': 0, 'used_kb': 0, 'minavail_kb': 1 << 60, 'maxrunning': 0, 'swap_kb': 0}
def meminfo():
    d = {}
    for l in open('/proc/meminfo'):
        k, v = l.split(':'); d[k] = int(v.split()[0])
    return d
def sample(tot):
    mi = meminfo(); used = mi['MemTotal'] - mi['MemAvailable']; sw = mi['SwapTotal'] - mi['SwapFree']
    PEAK['anon_kb'] = max(PEAK['anon_kb'], tot); PEAK['used_kb'] = max(PEAK['used_kb'], used)
    PEAK['minavail_kb'] = min(PEAK['minavail_kb'], mi['MemAvailable']); PEAK['swap_kb'] = max(PEAK['swap_kb'], sw); PEAK['maxrunning'] = max(PEAK['maxrunning'], len(running))
def dump_peak():
    open('out/peak-%s.txt' % NAME, 'w').write('peak_sum_rssanon_mb %d\npeak_used_mb %d\nmin_memavailable_mb %d\npeak_swap_mb %d\nmax_concurrent_lean %d\nworkers %d\n' % (PEAK['anon_kb'] // 1024, PEAK['used_kb'] // 1024, PEAK['minavail_kb'] // 1024, PEAK['swap_kb'] // 1024, PEAK['maxrunning'], W))
atexit.register(dump_peak)
ledger = open('out/ledger-%s.tsv' % NAME, 'w')
pending = list(mods); t0 = time.time(); nskip = 0
def rss_anon(pid):
    try:
        for l in open('/proc/%d/status' % pid):
            if l.startswith('RssAnon:'): return int(l.split()[1])
    except Exception: pass
    return 0
def children(pid):
    out = []
    try:
        for t in os.listdir('/proc'):
            if t.isdigit():
                try:
                    st = open('/proc/%s/stat' % t).read().rsplit(')', 1)[1].split()
                    if int(st[1]) == pid: out.append(int(t))
                except Exception: pass
    except Exception: pass
    return out
def start(m):
    r = rel(m); s = sha(r + '.lean'); ol = '%s/%s.olean' % (OUT, r)
    if 'Cluster_' not in m and 'JobCover_' not in m and os.path.exists(ol) and os.path.exists(ol + '.srcsha') and open(ol + '.srcsha').read().strip() == s:
        return ('skip', s)
    if os.path.exists(ol): os.remove(ol)
    os.makedirs(os.path.dirname(ol), exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.path.abspath(OUT) + ':' + LP)
    tf = 'out/time-%s.txt' % m
    p = subprocess.Popen(['/usr/bin/time', '-v', '-o', tf, LEAN] + os.environ.get('LEANFLAGS', '').split() + ['-R', '.', '-o', ol, '-i', '%s/%s.ilean' % (OUT, r), r + '.lean'], stdout=open('out/logs/%s.log' % m, 'w'), stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env)
    return ('run', p, time.time(), s, tf)
def killall():
    for m, (k, *x) in running.items():
        if k == 'run':
            for c in children(x[0].pid) + [x[0].pid]:
                try: os.kill(c, signal.SIGKILL)
                except Exception: pass
while pending or running:
    for m in list(running):
        k, *x = running[m]
        p = x[0]
        if p.poll() is not None:
            wall = int(time.time() - x[1]); tf = x[3]
            if p.returncode != 0:
                print('BUILD FAIL', m, 'rc', p.returncode); print(open('out/logs/%s.log' % m).read()[-3000:]); failed.append(m); killall(); sys.exit(1)
            kb = 0
            try: kb = int(re.search(r'Maximum resident set size \(kbytes\): (\d+)', open(tf).read()).group(1))
            except Exception: pass
            r = rel(m); ol = '%s/%s.olean' % (OUT, r); open(ol + '.srcsha', 'w').write(x[2] + '\n')
            ledger.write('\t'.join([m, x[2], sha(ol), str(wall), str(kb), NAME, os.environ.get('GITHUB_RUN_ID', 'local'), os.environ.get('GITHUB_RUN_ATTEMPT', '0')]) + '\n'); ledger.flush()
            done.add(m); del running[m]
            print('ok %s wall=%ds peak=%dMB [%d/%d] t=%ds' % (m, wall, kb // 1024, len(done), len(mods), time.time() - t0), flush=True)
    # footprint gate
    tot = 0
    for m, (k, *x) in running.items():
        tot += sum(rss_anon(c) for c in children(x[0].pid) + [x[0].pid])
    sample(tot)
    if tot > LIMKB: print('FOOTPRINT GATE: %d kB > %d' % (tot, LIMKB)); killall(); sys.exit(1)
    started = False
    for m in list(pending):
        if len(running) >= W: break
        if all(d in done for d in deps[m]):
            pending.remove(m); r = start(m)
            if r[0] == 'skip':
                done.add(m); nskip += 1; ledger.write('\t'.join([m, r[1], 'skipped(cache)', '0', '0', NAME, os.environ.get('GITHUB_RUN_ID', 'local'), '0']) + '\n')
            else: running[m] = ('run', r[1], r[2], r[3], r[4])
            started = True
    if not started and not running and pending: print('DEADLOCK: unsatisfiable dependencies', pending[:3]); sys.exit(1)
    time.sleep(0.5 if started else 2)
print('BUILD PASS %s (%d modules, %d skipped from cache, %d workers)' % (NAME, len(mods), nskip, W))
