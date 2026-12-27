#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""ci_cap.py : LRC hosted-job cap.  The Free plan allows 20 concurrent hosted jobs across ALL repos of the account; we keep our own at most CAP=18 so that >= 2 slots stay free.
Library: gh_json(args) (retrying, validated), active_jobs(repos) -> (running, queued, runs).  CLI: ci_cap.py [planned_jobs]   prints counts, exit 0 if max(running, committed)+planned <= CAP, 1 if over, 2 if gh data unavailable (never guess)."""
import json, subprocess, sys, time
CAP = 18
REPOS = ['ElVec1o/lrc-n7-lean-replay', 'ElVec1o/lrc-s7-lean-replay', 'ElVec1o/lrc-s6-worst-time-lean', 'ElVec1o/lonely-runner-status-ledger']
def gh_json(args, tries=6):
    last = ''
    for i in range(tries):
        d = subprocess.run(['gh'] + args, capture_output=True, text=True)
        if d.returncode == 0 and d.stdout.strip():
            try: return json.loads(d.stdout)
            except ValueError: last = 'bad json: ' + d.stdout[:100]
        else: last = (d.stderr or 'empty output')[:200]
        time.sleep(10 * (i + 1))
    raise RuntimeError('gh %s failed after %d tries: %s' % (' '.join(args[:4]), tries, last))
def active_jobs(repos=REPOS):
    running = queued = 0; runs = []
    for r in repos:
        seen = set()
        for st in ('in_progress', 'queued', 'waiting', 'pending'):
            for x in gh_json(['run', 'list', '-R', r, '-s', st, '-L', '50', '--json', 'databaseId,workflowName']):
                if x['databaseId'] in seen: continue
                seen.add(x['databaseId'])
                j = gh_json(['run', 'view', str(x['databaseId']), '-R', r, '--json', 'jobs'])['jobs']
                rn = sum(1 for b in j if b['status'] == 'in_progress'); qn = sum(1 for b in j if b['status'] in ('queued', 'waiting', 'pending'))
                if rn + qn == 0: qn = 1    # run not yet expanded: count one
                running += rn; queued += qn; runs.append((r, x['databaseId'], x['workflowName'], rn, qn))
    return running, queued, runs
def committed(runs, per_run_cap=6):
    """Slots our runs will occupy at peak: queued matrix jobs only start as running ones finish, so a run needs at most max(running, per_run_cap) slots, never more than running+queued."""
    return sum(min(rn + qn, max(rn, per_run_cap)) for (_, _, _, rn, qn) in runs)
if __name__ == '__main__':
    planned = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    try: rn, qn, runs = active_jobs()
    except RuntimeError as e: print('UNAVAILABLE', e); sys.exit(2)
    for x in runs: print(*x)
    c = committed(runs)
    print('running %d queued %d committed %d planned %d cap %d' % (rn, qn, c, planned, CAP))
    sys.exit(0 if max(rn, c) + planned <= CAP else 1)
