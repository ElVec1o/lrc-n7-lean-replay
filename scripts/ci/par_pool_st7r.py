#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""par_pool_st7r.py QDIR W : LANE POOL builder of the St7R production replay (ROUND7/LANE_POOL).
ONE pool of at most W `lean` processes for the modules of ALL items of a production job.  A producer (scripts/ci/st7r_prod_job_pool.sh) prepares item i+1 (engine, conversion, module generation) while the
modules of earlier items are being built, and announces each item by writing QDIR/<seq>_<ID>.list (module names in dependency order, written atomically: tmp + mv).  QDIR/END says that no more lists come.
Per module the command, the imports check, the .srcsha skip rule, the time -v file (out/time-<module>.txt), the log (out/logs/<module>.log), the olean/ilean outputs and the ledger line are exactly those of
par_build_st7r.py, so every module is checked once, against the same imports (dependencies are read from the module source and only modules of the SAME item are waited for; every item's modules import
only the compiled base chain and their own item's modules).  Per item, when its last module ends (or one fails):
    out/st7r/<ID>/build.log          'ok <module> ...' lines and 'BUILD PASS st7r-<ID> ...' or 'BUILD FAIL <module> rc N' + log tail (format of par_build_st7r.py)
    out/ledger-st7r-<ID>.tsv         ledger lines of the item
    out/peak-st7r-<ID>.txt           peak_sum_rssanon_mb / peak_used_mb / min_memavailable_mb / peak_swap_mb / max_concurrent_lean / workers : POOL-WIDE values over the item's active window
    QDIR/<ID>.done                   'rc build_start_epoch build_end_epoch' (atomic)   (rc 0 = every module built)
A failing module fails ITS item only (its running modules are killed, its pending ones dropped); the other items go on.  A footprint overrun (sum of RssAnon of all lean children above LIMKB) kills everything (exit 1).
Start gate (memory): a new module starts only if running < W and (the sum of RssAnon of the running leans + RESKB) <= LIMKB and MemAvailable >= RESKB (or nothing is running).
At the end QDIR/pool_stats.txt: wall, module wall sum, busy-lane fraction = module wall sum / (wall x W), average running lanes, time share with k lanes running, peak footprint.
Env: LIMKB (default 14000000), RESKB (default 2600000), LEAN_BIN / LEAN_PATH_EXTRA / TIMEBIN (tests only: replace the lean binary and the time binary, skip `lake env`).  Thin glue only (bounded memory): the compilation is done by lean."""
import sys, os, re, subprocess, time, hashlib, signal, atexit
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
os.chdir(ROOT)
QDIR, W = sys.argv[1], int(sys.argv[2])
LIMKB = int(os.environ.get('LIMKB', '14000000')); RESKB = int(os.environ.get('RESKB', '2600000'))
OUT = '.lake/build/lib/lean'
if os.environ.get('LEAN_BIN'):
    LP = os.environ.get('LEAN_PATH_EXTRA', ''); LEAN = os.environ['LEAN_BIN']
else:
    LP = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], capture_output=True, text=True, check=True).stdout.strip()
    LEAN = subprocess.run(['lake', 'env', 'which', 'lean'], capture_output=True, text=True, check=True).stdout.strip()
os.makedirs('out/logs', exist_ok=True); os.makedirs(QDIR, exist_ok=True)
rel = lambda m: m.replace('.', '/')
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
imp = re.compile(r'^import\s+(\S+)', re.M)
RUNID = os.environ.get('GITHUB_RUN_ID', 'local'); ATT = os.environ.get('GITHUB_RUN_ATTEMPT', '0')

def meminfo():
    d = {}
    try:
        for l in open('/proc/meminfo'):
            k, v = l.split(':'); d[k] = int(v.split()[0])
    except Exception: pass
    return d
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

class Item:
    def __init__(s, seq, iid, mods):
        s.seq, s.id, s.mods = seq, iid, mods
        s.deps = {}; ms = set(mods)
        for m in mods:
            src = open(rel(m) + '.lean', encoding='utf-8').read()
            s.deps[m] = [d for d in imp.findall(src) if d in ms]
        s.pending = list(mods); s.done = set(); s.running = {}; s.failed = None
        s.t_first = None; s.t_last = None; s.lines = []; s.ledger = []; s.nskip = 0
        s.peak = {'anon': 0, 'used': 0, 'minavail': 1 << 60, 'swap': 0, 'maxrun': 0}
        s.finished = False

items = []; seen = set(); t0 = time.time()
tot_running_time = [0.0] * (W + 1)   # seconds with k lanes running
module_wall_sum = 0.0; pool_peak_kb = 0; first_start = None; last_end = None
def killitem(it):
    for m, (p, ts, s, tf) in list(it.running.items()):
        for c in children(p.pid) + [p.pid]:
            try: os.kill(c, signal.SIGKILL)
            except Exception: pass
        try: p.wait(timeout=30)
        except Exception: pass
        del it.running[m]
def killall():
    for it in items: killitem(it)
def start(it, m):
    r = rel(m); s = sha(r + '.lean'); ol = '%s/%s.olean' % (OUT, r)
    if os.path.exists(ol) and os.path.exists(ol + '.srcsha') and open(ol + '.srcsha').read().strip() == s: return ('skip', s)
    if os.path.exists(ol): os.remove(ol)
    os.makedirs(os.path.dirname(ol), exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.path.abspath(OUT) + ':' + LP)
    tf = 'out/time-%s.txt' % m
    p = subprocess.Popen([os.environ.get('TIMEBIN', '/usr/bin/time'), '-v', '-o', tf, LEAN] + os.environ.get('LEANFLAGS', '').split() + ['-R', '.', '-o', ol, '-i', '%s/%s.ilean' % (OUT, r), r + '.lean'],
                         stdout=open('out/logs/%s.log' % m, 'w'), stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env)
    return ('run', p, time.time(), s, tf)
def finish(it, rc):
    it.finished = True
    O = 'out/st7r/%s' % it.id; os.makedirs(O, exist_ok=True)
    if rc == 0: it.lines.append('BUILD PASS st7r-%s (%d modules, %d skipped from cache, %d workers)' % (it.id, len(it.mods), it.nskip, W))
    open(O + '/build.log', 'w').write('\n'.join(it.lines) + '\n')
    open('out/ledger-st7r-%s.tsv' % it.id, 'w').write(''.join(it.ledger))
    open('out/peak-st7r-%s.txt' % it.id, 'w').write('peak_sum_rssanon_mb %d\npeak_used_mb %d\nmin_memavailable_mb %d\npeak_swap_mb %d\nmax_concurrent_lean %d\nworkers %d\n' % (it.peak['anon'] // 1024, it.peak['used'] // 1024, (it.peak['minavail'] if it.peak['minavail'] < (1 << 59) else 0) // 1024, it.peak['swap'] // 1024, it.peak['maxrun'], W))
    tmp = '%s/%s.done.tmp' % (QDIR, it.id)
    open(tmp, 'w').write('%d %.2f %.2f\n' % (rc, it.t_first or time.time(), it.t_last or time.time())); os.replace(tmp, '%s/%s.done' % (QDIR, it.id))
    print('ITEM DONE %s rc %d t=%ds' % (it.id, rc, time.time() - t0), flush=True)
def write_stats():
    wall = (last_end - first_start) if first_start else 0.0
    tot = sum(tot_running_time) or 1.0
    with open(QDIR + '/pool_stats.txt', 'w') as f:
        f.write('workers %d\npool_wall_s %.1f\nmodule_wall_sum_s %.1f\nbusy_lane_fraction %.3f\navg_running_lanes %.2f\n' % (W, wall, module_wall_sum, module_wall_sum / (wall * W) if wall > 0 else 0, module_wall_sum / wall if wall > 0 else 0))
        f.write('share_with_k_lanes ' + ' '.join('%d:%.3f' % (k, tot_running_time[k] / tot) for k in range(W + 1)) + '\n')
        f.write('peak_footprint_mb %d\nitems %d\n' % (pool_peak_kb // 1024, len(items)))
atexit.register(write_stats)

tick = time.time()
while True:
    # 1. ingest new lists (in name order = announcement order)
    for fn in sorted(os.listdir(QDIR)):
        if fn.endswith('.list') and fn not in seen:
            seen.add(fn)
            iid = fn[:-5].split('_', 1)[1]; mods = [l.strip() for l in open(QDIR + '/' + fn) if l.strip()]
            it = Item(len(items), iid, mods); items.append(it); print('ITEM IN %s modules %d t=%ds' % (iid, len(mods), time.time() - t0), flush=True)
    # 2. reap finished lean processes
    for it in items:
        for m in list(it.running):
            p, ts, s, tf = it.running[m]
            if p.poll() is None: continue
            wall = time.time() - ts; del it.running[m]; it.t_last = time.time(); last_end = time.time(); module_wall_sum += wall
            if p.returncode != 0:
                it.lines.append('BUILD FAIL %s rc %d' % (m, p.returncode)); it.lines.append(open('out/logs/%s.log' % m).read()[-3000:])
                it.failed = m; killitem(it); it.pending = []
                continue
            kb = 0
            try: kb = int(re.search(r'Maximum resident set size \(kbytes\): (\d+)', open(tf).read()).group(1))
            except Exception: pass
            ol = '%s/%s.olean' % (OUT, rel(m)); open(ol + '.srcsha', 'w').write(s + '\n')
            it.ledger.append('\t'.join([m, s, sha(ol), str(int(wall)), str(kb), 'st7r-' + it.id, RUNID, ATT]) + '\n')
            it.done.add(m); it.lines.append('ok %s wall=%ds peak=%dMB [%d/%d] t=%ds' % (m, wall, kb // 1024, len(it.done), len(it.mods), time.time() - t0))
            print(it.lines[-1], flush=True)
    # 3. finish items
    for it in items:
        if not it.finished and not it.running and (it.failed or not it.pending):
            finish(it, 1 if it.failed else 0)
    # 4. footprint sample and gate
    tot = 0; nrun = 0
    for it in items:
        for m, (p, ts, s, tf) in it.running.items():
            nrun += 1; tot += sum(rss_anon(c) for c in children(p.pid) + [p.pid])
    mi = meminfo(); used = mi.get('MemTotal', 0) - mi.get('MemAvailable', 0); sw = mi.get('SwapTotal', 0) - mi.get('SwapFree', 0); av = mi.get('MemAvailable', 1 << 40)
    pool_peak_kb = max(pool_peak_kb, tot)
    now = time.time()
    if first_start is not None: tot_running_time[min(nrun, W)] += now - tick
    tick = now
    for it in items:
        if not it.finished and (it.running or it.t_first):
            it.peak['anon'] = max(it.peak['anon'], tot); it.peak['used'] = max(it.peak['used'], used); it.peak['minavail'] = min(it.peak['minavail'], av); it.peak['swap'] = max(it.peak['swap'], sw); it.peak['maxrun'] = max(it.peak['maxrun'], nrun)
    if tot > LIMKB: print('FOOTPRINT GATE: %d kB > %d' % (tot, LIMKB), flush=True); killall(); sys.exit(1)
    # 5. start modules: earliest item first, module order inside the item
    started = False
    for it in items:
        if it.finished: continue
        for m in list(it.pending):
            if nrun >= W: break
            if not all(d in it.done for d in it.deps[m]): continue
            if nrun > 0 and (tot + RESKB > LIMKB or av < RESKB): break
            it.pending.remove(m); r = start(it, m); started = True
            if it.t_first is None: it.t_first = time.time()
            if first_start is None: first_start = time.time()
            if r[0] == 'skip':
                it.done.add(m); it.nskip += 1; it.ledger.append('\t'.join([m, r[1], 'skipped(cache)', '0', '0', 'st7r-' + it.id, RUNID, '0']) + '\n'); it.t_last = time.time()
            else:
                it.running[m] = (r[1], r[2], r[3], r[4]); nrun += 1
        if nrun >= W: break
    # 6. termination
    if os.path.exists(QDIR + '/END') and all(it.finished for it in items) and not any(fn.endswith('.list') and fn not in seen for fn in os.listdir(QDIR)): break
    for it in items:   # deadlock guard
        if not it.finished and not it.running and it.pending and not any(all(d in it.done for d in it.deps[m]) for m in it.pending):
            it.lines.append('DEADLOCK: unsatisfiable dependencies %s' % it.pending[:3]); it.failed = 'DEADLOCK'; it.pending = []
    time.sleep(0.5 if started or nrun else 2)
print('POOL DONE items %d t=%ds' % (len(items), time.time() - t0), flush=True)
