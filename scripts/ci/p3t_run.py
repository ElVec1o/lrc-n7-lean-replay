#!/usr/bin/env python3
"""p3t_run.py JOB ID,ID,... : one job of workflow replay-p3 (CI_P3R, 2026-12-27).  Kernel replay of whole TILE boxes of the P3 plan.

Per TILE box (data/p3/pieces.tsv):  hk6v | (hk6vchk) | k6conv6  ->  Lean chunk modules Gen8.P3T_<id>_<k> (<= FILECH chunks each) + P3T_<id>_final
 -> every module compiled with ONE lean process each (the modules form a DAG, most of them import only MN64; up to LANES lean processes run at once,
 anonymous-memory gate per process) -> bridge module N7/P3/Br/B_<id> (statement of the plan box, proof = the replayed final theorem) -> axioms of b_<id>
 must be inside {propext, Classical.choice, Quot.sound}.  Only the bridge olean, its log and one result row are kept; the chunk oleans are deleted.
Nothing generated is stored in git.  State of a tile lives in out/p3t/JOB/<id>/ (src/ = generated Lean, lib/ = oleans, done/ = one marker per finished module);
the workflow saves out/p3t/JOB to actions/cache after every segment, so a rerun continues at module granularity.
Env: LAYOUT (classic | split, default classic; split = SPLIT=1 for k6conv6: ck_ theorems in modules that import only MN64, a_ theorems in assembly modules P3T_<id>_A<k>, scheduled first), LANES (4), SEG_MIN (minutes after which no new task is started; script exits when running tasks end), BUDGET_MIN (job budget; a tile is not activated if it
cannot finish), JOB_T0, LIMKB (anon gate per lean, default 3670016 = 3.5 GB), RATE0 (CPU s per node used before a tile has finished, default 0.02), WINDOW (active tiles, 3).
Exit: 0 = segment ended (see out/p3t/JOB/paused) or job finished; 3 = anomaly (ANOMALY file); 5 = footprint gate; 6 = lean failure."""
import os, sys, re, time, subprocess, signal, json, shutil

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
os.chdir(ROOT)
JOB = sys.argv[1]; IDS = [x for x in re.split(r'[,\s]+', sys.argv[2]) if x]
LAYOUT = os.environ.get('LAYOUT', 'classic') or 'classic'; assert LAYOUT in ('classic', 'split'), LAYOUT
LANES = int(os.environ.get('LANES', '4')); WINDOW = int(os.environ.get('WINDOW', '3'))
LIMKB = int(os.environ.get('LIMKB', '3670016')); FILECH = os.environ.get('FILECH', '50')
T0 = int(os.environ.get('JOB_T0', str(int(time.time()))))
BUDGET = int(os.environ.get('BUDGET_MIN', '300')) * 60; DEADLINE = T0 + BUDGET
SEG_END = time.time() + float(os.environ.get('SEG_MIN', '100000')) * 60
RATE = float(os.environ.get('RATE0', '0.02'))          # CPU seconds per node (updated from finished tiles: max)
OUT = os.path.join(ROOT, 'out/p3t', JOB); os.makedirs(OUT, exist_ok=True)
LIB = os.path.join(ROOT, '.lake/build/lib/lean'); GEN8 = 'LRSpectrumFull/Delta5/K6/Fast3/Gen8'; BRD = 'LRSpectrumFull/Delta5/N7/P3/Br'
K6 = os.path.join(ROOT, 'rust/k6/target/release'); P3B = os.path.join(ROOT, 'rust/p3/target/release'); L5 = os.path.join(ROOT, 'data/p3/l5_ext.txt')
POL = 'THB=0.5 THG=0.5 FRULE=new TN=1 M2V=0.0625 M2S=32 M1=1 M1X=1 MF=1 YFIRST=0.125 MAXWORK=1000000000'
STD = {'propext', 'Classical.choice', 'Quot.sound'}
ROWS = os.path.join(OUT, 'rows.tsv'); open(ROWS, 'a').close()
LEAN = subprocess.check_output(['lake', 'env', 'which', 'lean'], text=True).strip()
LP = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], text=True).strip()

pieces = {}
for l in open(os.path.join(ROOT, 'data/p3/pieces.tsv')):
    t = l.split()
    if len(t) == 9 and t[0].startswith('t'): pieces[t[0]] = t[1:]
ref = {}
for l in open(os.path.join(ROOT, 'data/p3/boxes_ci.tsv')):
    t = l.split()
    if len(t) >= 5: ref[t[0]] = (int(t[1]), t[3])     # id tokens seconds hash X ... (CI rows of p3-engine, two independent checkers)

def log(*a): print(time.strftime('%H:%M:%S'), *a, flush=True)
def anomaly(code, msg):
    open(os.path.join(OUT, 'ANOMALY'), 'a').write(msg + '\n'); log('ANOMALY', msg); print('::error::p3t %s: %s' % (JOB, msg), flush=True)
    for r in list(running):
        try: os.killpg(r['p'].pid, signal.SIGKILL)
        except Exception: pass
    sys.exit(code)

done_rows = {l.split('\t')[0] for l in open(ROWS) if l.strip()}
class Tile:
    def __init__(s, i):
        s.id = i; s.pfx = 'P3T_' + i; s.dir = os.path.join(OUT, i); s.src = os.path.join(s.dir, 'src'); s.lib = LIB      # shared olean tree: Lean resolves a package root to the FIRST search dir that holds it, so the tile oleans must live next to the base oleans
        s.nodes = ref[i][0]; s.state = 'new'; s.mods = {}; s.cpu = 0.0; s.leanwall = 0.0; s.peak = 0; s.genwall = 0.0; s.root = None; s.nmod = 0
    def modpath(s, m): return os.path.join(s.src, GEN8, m + '.lean')
    def isdone(s, m): return os.path.exists(os.path.join(s.dir, 'done', m))
tiles = [Tile(i) for i in IDS if i not in done_rows]
for i in IDS:
    if i not in pieces: anomaly(3, 'unknown tile ' + i)
    if i not in ref: anomaly(3, 'no CI reference row for ' + i)
running = []          # dicts: p, kind, tile, mod, t0, peak
def spawn(cmd, kind, tile, mod=None, env=None, outf=None, shell=False):
    e = dict(os.environ); e.update(env or {})
    f = open(outf, 'w') if outf else subprocess.DEVNULL
    p = subprocess.Popen(cmd, shell=shell, env=e, stdout=f, stderr=subprocess.STDOUT if outf else subprocess.DEVNULL, stdin=subprocess.DEVNULL, start_new_session=True, executable='/bin/bash' if shell else None)
    running.append(dict(p=p, kind=kind, tile=tile, mod=mod, t0=time.time(), peak=0, rc=None))

def lean_cmd(tile, rel, output=True):
    srcf = os.path.join(tile.src, rel + '.lean')
    c = [LEAN, '-R', tile.src]
    if output:
        os.makedirs(os.path.dirname(os.path.join(tile.lib, rel)), exist_ok=True)
        c += ['-o', os.path.join(tile.lib, rel + '.olean'), '-i', os.path.join(tile.lib, rel + '.ilean')]
    return c + [srcf]
def lean_env(tile): return {'LEAN_PATH': '%s:%s' % (LIB, LP)}
def purge(t):
    for d in (GEN8, BRD):
        dd = os.path.join(LIB, d)
        if os.path.isdir(dd):
            for f in os.listdir(dd):
                if f.startswith(t.pfx + '_') or f == 'B_' + t.id + '.olean' or f == 'B_' + t.id + '.ilean': os.remove(os.path.join(dd, f))

def start_gen(t):
    shutil.rmtree(t.dir, ignore_errors=True); purge(t)
    for d in ('done', os.path.join('src', 'LRSpectrumFull/Delta5/K6/Fast3'), os.path.join('src', BRD)): os.makedirs(os.path.join(t.dir, d), exist_ok=True)
    z1lo, z1hi, z2lo, z2hi = pieces[t.id][:4]
    g = os.path.join(t.src, GEN8)
    cmd = ('set -o pipefail; { env %s Z1LO=%s Z1HI=%s Z2LO=%s Z2HI=%s C0=%s ROOT3= %s/hk6v %s 2> %s/hk6v.err | tee >(env FRULE=new %s/hk6vchk %s > %s/chk.a 2> %s/chk.err) | '
           'env L5LIST=%s STRICT=1 MN64=1 SPLIT=%s FILECH=%s %s/k6conv6 %s %s 100 20000 %s 2> %s/conv.err; r=$?; wait; exit $r; }') % (
        POL, z1lo, z1hi, z2lo, z2hi, z2lo, K6, L5, t.dir, P3B, L5, t.dir, t.dir, L5, '1' if LAYOUT == 'split' else '0', FILECH, K6, g, t.pfx, FILECH, t.dir)
    t.state = 'gen'; spawn(cmd, 'gen', t, shell=True); log('gen start', t.id, 'nodes', t.nodes)

def finish_gen(t, rc, wall):
    t.genwall = wall
    if rc != 0: anomaly(3, 'generation failed tile %s rc=%d: %s' % (t.id, rc, open(os.path.join(t.dir, 'conv.err')).read()[-400:]))
    S = os.path.join(t.src, GEN8, t.pfx + '_summary.txt'); s = open(S).read()
    for k in ('root_full true', 'hypothesis_holes 0', 'unsupported_leaf_kinds {}', 'conditional 0'):
        if k not in s: anomaly(3, 'guard "%s" failed, tile %s: %s' % (k, t.id, s[:400]))
    m = re.search(r'nodes_total (\d+)', s)
    if not m or int(m.group(1)) != ref[t.id][0]: anomaly(3, 'node count %s != CI row %d, tile %s' % (m and m.group(1), ref[t.id][0], t.id))
    # the checker runs behind a process substitution that `wait` does not cover: its single result line may land after the generator finished
    # (CI runs 52144583718 R005/R004 read an empty chk.a).  Poll for a complete line (ends with newline), up to 40 minutes.
    cf = os.path.join(t.dir, 'chk.a'); dl = time.time() + 2400
    while time.time() < dl:
        try:
            if open(cf).read().endswith('\n'): break
        except OSError: pass
        time.sleep(5)
    chk = open(cf).read()
    h = re.search(r'hash=(\S+)', chk)
    if 'ACCEPT-COMPLETE' not in chk or not re.search(r'\bX=0\b', chk) or not h or h.group(1) != ref[t.id][1]: anomaly(3, 'checker line / hash mismatch tile %s: %s (CI hash %s)' % (t.id, chk[:300], ref[t.id][1]))
    t.root = re.search(r'^root_chunk (\d+) ', s, re.M).group(1); t.chkline = chk.strip().splitlines()[-1]
    d = os.path.join(t.src, GEN8)
    for f in os.listdir(d):
        if f.endswith('.lean'):
            if re.search(r'\b(sorry|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe|partial|opaque)\b', open(os.path.join(d, f)).read()): anomaly(4, 'FORBIDDEN WORD ' + f)
    load_mods(t); t.state = 'mods'

def load_mods(t):
    d = os.path.join(t.src, GEN8); t.mods = {}
    for f in os.listdir(d):
        if f.startswith(t.pfx + '_') and f.endswith('.lean') and f[:-5] != t.pfx + '_summary':
            m = f[:-5]; deps = re.findall(r'^import LRSpectrumFull\.Delta5\.K6\.Fast3\.Gen8\.(\S+)', open(os.path.join(d, f)).read(), re.M)
            t.mods[m] = deps
    t.final = t.pfx + '_final'; t.nmod = len(t.mods)

def ready_mod(t):
    for m in sorted((m for m in t.mods if m != t.final), key=lambda x: (0 if '_A' in x else 1, int(x.rsplit('_', 1)[1].lstrip('A')))):
        if t.isdone(m) or any(r['mod'] == m and r['tile'] is t for r in running): continue
        if all(t.isdone(x) for x in t.mods[m]): return m
    if t.final in t.mods and not t.isdone(t.final) and not any(r['mod'] == t.final and r['tile'] is t for r in running):
        if all(t.isdone(x) for x in t.mods if x != t.final): return t.final
    return None

def start_mod(t, m):
    rel = '%s/%s' % (GEN8, m)
    for ext in ('.olean', '.ilean'):
        try: os.remove(os.path.join(t.lib, rel + ext))
        except FileNotFoundError: pass
    spawn(lean_cmd(t, rel), 'mod', t, m, env=lean_env(t), outf=os.path.join(t.dir, m + '.log'))

def start_bridge(t):
    subprocess.check_call([sys.executable, '-I', 'scripts/ci/gen_bridge_g8.py', t.id, t.root] + pieces[t.id][4:8] + [os.path.join(t.src, BRD)])
    t.state = 'bridge'; spawn(lean_cmd(t, BRD + '/B_' + t.id), 'bridge', t, 'B_' + t.id, env=lean_env(t), outf=os.path.join(t.dir, 'B_%s.log' % t.id))

def finish_task(r, ru):
    t = r['tile']; wall = time.time() - r['t0']; rc = r['rc']
    cpu = ru.ru_utime + ru.ru_stime if ru else 0.0
    if r['kind'] == 'gen': finish_gen(t, rc, wall); return
    if rc != 0:
        anomaly(6 if rc != -9 or r['peak'] <= LIMKB else 5, '%s failed rc=%d tile %s module %s (peak anon %d MB)\n%s' % (r['kind'], rc, t.id, r['mod'], r['peak'] // 1024, open(os.path.join(t.dir, r['mod'] + '.log')).read()[-1500:]))
    t.cpu += cpu; t.leanwall += wall; t.peak = max(t.peak, r['peak'])
    if r['kind'] == 'mod':
        open(os.path.join(t.dir, 'done', r['mod']), 'w').write('%.1f %.1f %d %.1f %.1f\n' % (wall, cpu, r['peak'] // 1024, r['t0'], r['t0'] + wall))
        if sum(1 for m in t.mods if t.isdone(m)) % 25 == 0: log('tile', t.id, 'modules done', sum(1 for m in t.mods if t.isdone(m)), '/', t.nmod)
        if r['mod'] == t.final: start_bridge(t)
    else:
        out = open(os.path.join(t.dir, r['mod'] + '.log')).read()
        ax = re.search(r"depends on axioms: \[([^\]]*)\]", out)
        if not ax: anomaly(7, 'no axioms line for bridge %s: %s' % (t.id, out[-600:]))
        axs = {a.strip() for a in ax.group(1).split(',') if a.strip()}
        if not axs <= STD or 'sorryAx' in out: anomaly(7, 'bad axioms %s tile %s' % (axs, t.id))
        finish_tile(t, sorted(axs))

def finish_tile(t, axs):
    global RATE
    bd = os.path.join(OUT, 'br', t.id); os.makedirs(bd, exist_ok=True)
    for ext in ('.olean', '.ilean'): shutil.copy(os.path.join(t.lib, BRD, 'B_' + t.id + ext), bd)
    shutil.copy(os.path.join(t.dir, 'B_%s.log' % t.id), bd); shutil.copy(os.path.join(t.dir, 'chk.a'), bd)
    shutil.copy(os.path.join(t.src, GEN8, t.pfx + '_summary.txt'), bd)
    # CPU / wall of the finished modules (state files) for this tile, also after a resumed run
    cpu = wl = 0.0; pk = 0
    for m in os.listdir(os.path.join(t.dir, 'done')):
        a = open(os.path.join(t.dir, 'done', m)).read().split(); wl += float(a[0]); cpu += float(a[1]); pk = max(pk, int(a[2]))
    row = '\t'.join(map(str, [t.id, t.nodes, t.nmod, '%.0f' % cpu, '%.0f' % wl, pk, '%.1f' % t.genwall, ref[t.id][1], 'PASS', ','.join(axs), t.chkline.replace('\t', ' ')]))
    open(ROWS, 'a').write(row + '\n'); done_rows.add(t.id)
    if cpu > 0: measured.append(cpu / max(t.nodes, 1)); RATE = max(measured)
    log('TILE PASS', t.id, 'nodes', t.nodes, 'modules', t.nmod, 'cpu_s %.0f' % cpu, 'ms/node %.2f' % (1000 * cpu / t.nodes), 'axioms', axs)
    with open(os.path.join(OUT, 'timings_%s.tsv' % t.id), 'w') as tf:     # per module: wall cpu peakMB t_start t_end (epoch s)
        for m in sorted(os.listdir(os.path.join(t.dir, 'done'))): tf.write(m + '\t' + '\t'.join(open(os.path.join(t.dir, 'done', m)).read().split()) + '\n')
    shutil.rmtree(t.dir, ignore_errors=True); purge(t); t.state = 'done'

def monitor():
    global running
    still = []
    for r in running:
        pid = r['p'].pid
        try:
            res = os.wait4(pid, os.WNOHANG)
        except ChildProcessError:
            res = (pid, 0, None)
        if res[0] == 0:
            if r['kind'] != 'gen':     # anon RSS of the lean process (children of the process group are not used)
                try:
                    a = int([l for l in open('/proc/%d/status' % pid) if l.startswith('RssAnon:')][0].split()[1])
                    r['peak'] = max(r['peak'], a)
                    if a > LIMKB: os.kill(pid, signal.SIGKILL); log('FOOTPRINT GATE', r['mod'], a // 1024, 'MB')
                except Exception: pass
            still.append(r)
        else:
            st = res[1]; r['rc'] = os.waitstatus_to_exitcode(st) if hasattr(os, 'waitstatus_to_exitcode') else st
            done_list.append((r, res[2]))
    running[:] = still

done_list = []
deferred = []; measured = []; idle = 0
# resume: a tile dir that holds a complete generation continues, anything else is regenerated
for t in tiles:
    S = os.path.join(t.src, GEN8, t.pfx + '_summary.txt')
    if os.path.exists(S) and os.path.exists(os.path.join(t.dir, 'chk.a')):
        try:
            s = open(S).read(); t.root = re.search(r'^root_chunk (\d+) ', s, re.M).group(1); t.chkline = open(os.path.join(t.dir, 'chk.a')).read().strip().splitlines()[-1]
            load_mods(t); t.state = 'bridge' if os.path.exists(os.path.join(t.lib, BRD, 'B_%s.olean' % t.id)) else 'mods'
            t.genwall = 0.0; log('resume tile', t.id, 'modules done', sum(1 for m in t.mods if t.isdone(m)), '/', t.nmod)
            if t.state == 'bridge':
                t.state = 'mods'      # re-run the bridge (cheap) to read its axioms line
        except Exception as e:
            log('cannot resume', t.id, e); t.state = 'new'

paused = False
while True:
    monitor()
    while done_list:
        r, ru = done_list.pop(0); finish_task(r, ru)
    now = time.time()
    if now > SEG_END and not paused:
        paused = True; log('segment end: no new task is started')
    active = [t for t in tiles if t.state in ('gen', 'mods', 'bridge')]
    if not paused:
        # start work while lanes are free
        while len(running) < LANES:
            started = False
            for t in active:
                if t.state == 'mods':
                    m = ready_mod(t)
                    if m: start_mod(t, m); started = True; break
            if started: continue
            if len(active) < WINDOW:
                nxt = [t for t in tiles if t.state == 'new' and t.id not in deferred]
                if nxt and not any(r['kind'] == 'gen' for r in running):
                    t = nxt[0]
                    rem = sum(a.nodes for a in active) + t.nodes
                    if active and time.time() + rem * RATE / LANES > DEADLINE:
                        deferred.append(t.id); open(os.path.join(OUT, 'deferred.txt'), 'a').write(t.id + '\n'); log('deferred', t.id); continue
                    start_gen(t); active = [a for a in tiles if a.state in ('gen', 'mods', 'bridge')]; continue
            break
    active = [t for t in tiles if t.state in ('gen', 'mods', 'bridge')]
    # a tile whose modules are all done and whose bridge is not running: handled in finish_task (final -> bridge); resumed tile with final done: start the bridge
    for t in active:
        if t.state == 'mods' and t.final in t.mods and t.isdone(t.final) and not any(r['tile'] is t for r in running):
            start_bridge(t)
    if not running and not done_list:
        pending = [t for t in tiles if t.state not in ('done',) and t.id not in deferred]
        if paused or not pending: break
        if not [t for t in tiles if t.state in ('gen', 'mods', 'bridge')] and not [t for t in tiles if t.state == 'new' and t.id not in deferred]: break
    idle = idle + 1 if not running else 0
    if idle > 60: anomaly(3, 'scheduler idle with unfinished tiles (dependency cycle?): ' + ' '.join(t.id + ':' + t.state for t in tiles if t.state != 'done'))
    time.sleep(1.0)
left = [t.id for t in tiles if t.state != 'done' and t.id not in deferred]
if left: open(os.path.join(OUT, 'paused'), 'w').write(' '.join(left) + '\n'); log('paused, tiles left', left)
else: log('job finished: %d rows, %d deferred' % (sum(1 for _ in open(ROWS)), len(deferred)))
sys.exit(0)
