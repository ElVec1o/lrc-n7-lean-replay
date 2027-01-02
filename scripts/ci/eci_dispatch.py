#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""eci_dispatch.py N WORKFLOW FIELD=VALUE... : cap-gated dispatch of a workflow of the repo on branch engineci.
Loop: `ci_cap.py N` UNPIPED (exit 0 = our committed+running+N <= 18, i.e. >= 2 slots stay free for others); on failure wait 600 s and retry; on success `gh workflow run WORKFLOW --ref engineci -f ...`,
then print the run id of the new run.  N = max-parallel of the matrix + 1 (plan job) + 2 (replay workflow: tools/chain jobs).  Environment: REPO (default ElVec1o/lrc-n7-lean-replay), MAXWAIT_S (default 86400)."""
import os, subprocess, sys, time, json
REPO = os.environ.get('REPO', 'ElVec1o/lrc-n7-lean-replay'); HERE = os.path.dirname(os.path.abspath(__file__))
n, wf, fields = sys.argv[1], sys.argv[2], sys.argv[3:]
t0 = time.time()
while True:
    p = subprocess.run([sys.executable, '-I', HERE + '/ci_cap.py', n], capture_output=True, text=True)
    print(time.strftime('%F %T'), 'cap N=%s rc=%d %s' % (n, p.returncode, (p.stdout + p.stderr).strip().replace('\n', ' | ')), flush=True)
    if p.returncode == 0: break
    if time.time() - t0 > float(os.environ.get('MAXWAIT_S', '86400')): sys.exit('gave up waiting for the cap')
    time.sleep(600)
before = subprocess.run(['gh', 'run', 'list', '-R', REPO, '-w', wf, '--limit', '1', '--json', 'databaseId'], capture_output=True, text=True).stdout
cmd = ['gh', 'workflow', 'run', wf, '-R', REPO, '--ref', os.environ.get('REF', 'engineci2')]
for f in fields: cmd += ['-f', f]
r = subprocess.run(cmd, capture_output=True, text=True); print(r.stdout + r.stderr, flush=True)
if r.returncode: sys.exit(1)
old = json.loads(before)[0]['databaseId'] if json.loads(before) else 0
for _ in range(30):
    time.sleep(10)
    out = subprocess.run(['gh', 'run', 'list', '-R', REPO, '-w', wf, '--branch', os.environ.get('REF', 'engineci2'), '--limit', '3', '--json', 'databaseId,createdAt'], capture_output=True, text=True).stdout
    ids = [x['databaseId'] for x in json.loads(out) if x['databaseId'] > old]
    if ids: print('RUN', max(ids)); sys.exit(0)
sys.exit('run id not found')
