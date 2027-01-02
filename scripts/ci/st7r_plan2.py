#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""st7r_plan2.py SEL : matrix of the St7R recipe pre-test (replay-st7r-recipe.yml).  SEL = all | comma list of cell names.
Cell = (item, workers, splitn, termpf, noprof, neg).  base = the pilot recipe at 3 workers (SPLIT 40, `by simp`, profiler on); fast = 4 workers, SPLIT 200, term proof, profiler off.
The conversion-overlap component (e) is not implementable inside one item (the chunk modules import the complete dictionary module), see ST7R_RECIPE/REPORT.md."""
import json, sys
IT = {'adc8': 'adc8c48c3215215c', 'd591': 'd591c2e236243098', 'p252': '252047b7d36a8341', 'a945': 'a945cbe579e1b3ef'}
def c(name, it, w, sp, tp, npf, neg=0, rd='dict', fu=0, asy=0, mn=100, lf=''): return {'name': name, 'id': IT[it], 'w': w, 'sp': sp, 'tp': tp, 'np': npf, 'neg': neg, 'rd': rd, 'fu': fu, 'as': asy, 'mn': mn, 'lf': lf}
J = []
for it in ('adc8', 'd591', 'p252', 'a945'):
    J.append(c(it + '_base', it, 3, 40, 0, 0)); J.append(c(it + '_fast', it, 4, 200, 1, 1))
J += [c('a945_w4', 'a945', 4, 40, 0, 0), c('a945_w4s200', 'a945', 4, 200, 0, 0), c('a945_w4s200t', 'a945', 4, 200, 1, 0),
      c('adc8_fastneg', 'adc8', 4, 200, 1, 1, 1), c('adc8_baseneg', 'adc8', 3, 40, 0, 0, 1)]
# mid-size module sweep (ST7R_MIDSIZE): a945 at SPLIT 60/100/133 (4 workers), w3 at SPLIT 100, plus the two adc8 fast cells re-run after the mkmod fix
J += [c('a945_w4s60', 'a945', 4, 60, 0, 0), c('a945_w4s100', 'a945', 4, 100, 0, 0), c('a945_w4s133', 'a945', 4, 133, 0, 0), c('a945_w3s100', 'a945', 3, 100, 0, 0)]
# ST7R_R5V: the packed verified reader (WLeafRV12 chunk_closedRV, no dictionary), same workers/split as the base cells; selectable by name only (not in `all`)
RV = [c('adc8_rv', 'adc8', 3, 40, 0, 0, 0, 'rv'), c('adc8_rvneg', 'adc8', 3, 40, 0, 0, 1, 'rv'), c('d591_rv', 'd591', 3, 40, 0, 0, 0, 'rv'), c('a945_rv', 'a945', 3, 40, 0, 0, 0, 'rv'),
      c('a945_rv_w4s100', 'a945', 4, 100, 0, 0, 0, 'rv')]
# ST7R_FUSED (2026-12-31): fused conversion (one walk), async elaboration in one fat module per item (Lean -j4 -s65536), maxnodes 200; rv reader, a945
FU = [c('a945_rv_ctl', 'a945', 3, 40, 0, 0, 0, 'rv'), c('a945_rv_fused', 'a945', 3, 40, 0, 0, 0, 'rv', 1),
      c('a945_rv_fasync', 'a945', 1, 100000, 0, 0, 0, 'rv', 1, 1, 100, '-j4 -s65536'), c('a945_rv_fmn200', 'a945', 3, 40, 0, 0, 0, 'rv', 1, 0, 200),
      c('adc8_rvneg_fused', 'adc8', 3, 40, 0, 0, 1, 'rv', 1), c('adc8_rvneg_fasync', 'adc8', 1, 100000, 0, 0, 1, 'rv', 1, 1, 100, '-j4 -s65536'),
      c('adc8_rv_fasync', 'adc8', 1, 100000, 0, 0, 0, 'rv', 1, 1, 100, '-j4 -s65536'), c('adc8_rv_fused', 'adc8', 3, 40, 0, 0, 0, 'rv', 1)]
# DIRECT_LEAF (2027-01-02): the dominance leaf reader (WLeafRD2 chunk_closedRD; converter rd=1), same settings as the control a945_rv_fmn200
RD = [c('a945_rd_fmn200', 'a945', 3, 40, 0, 0, 0, 'rd', 1, 0, 200), c('adc8_rdneg_fused', 'adc8', 3, 40, 0, 0, 1, 'rd', 1)]
# DIRECT_LEAF2 (2027-01-02): breadth, RV control and RD on the same items in the same run (fused, maxnodes 200, 3 workers)
BR = [c(it + '_' + r + '_fmn200', it, 3, 40, 0, 0, 0, r, 1, 0, 200) for it in ('d591', 'p252') for r in ('rv', 'rd')]
# KC2_PIPE (2027-01-02): the lean kernel checker KC2 (converter kc2=1, chunk theorem KC2.chunk_closedKC_PAR', St7R Par 88 13 12 54 7 only), fused, maxnodes 200, 3 workers; cells by name
KC = [c('adc8_kc2_fmn200', 'adc8', 3, 40, 0, 0, 0, 'kc2', 1, 0, 200), c('adc8_kc2neg_fused', 'adc8', 3, 40, 0, 0, 1, 'kc2', 1), c('a945_kc2_fmn200', 'a945', 3, 40, 0, 0, 0, 'kc2', 1, 0, 200)]
# `kc2cmp` = ONE job that runs scripts/ci/kc2cmp.sh on the same runner: a945 through the RD control and the KC2 reader (arms rd, kc2a, kc2b, rd2), then the negative control of the KC2 reader (adc8)
if len(sys.argv) > 1 and sys.argv[1] == 'kc2cmp':
    js = [{'name': 'kc2cmp', 'ids': '', 'id': IT['a945'], 'w': 3, 'sp': 40, 'tp': 0, 'np': 0, 'neg': 0, 'rd': 'kc2', 'fu': 1, 'as': 0, 'mn': 200, 'lf': '', 'negfirst': 0, 'kcmp': 1}]
    print('jobs=' + json.dumps(js, separators=(',', ':'))); print('n=1'); sys.exit(0)
# REUSE_PIPE: `reusecmp` = ONE job that runs scripts/ci/reusecmp.sh on the same runner: a945 through prod RD, reuse RD, prod KC2, reuse KC2 (pseudo-random order) and the control repeated, then negative controls of the reuse mode (adc8)
if len(sys.argv) > 1 and sys.argv[1] == 'reusecmp':
    js = [{'name': 'reusecmp', 'ids': '', 'id': IT['a945'], 'w': 3, 'sp': 40, 'tp': 0, 'np': 0, 'neg': 0, 'rd': 'kc2', 'fu': 1, 'as': 0, 'mn': 200, 'lf': '', 'negfirst': 0, 'kcmp': 2}]
    print('jobs=' + json.dumps(js, separators=(',', ':'))); print('n=1'); sys.exit(0)
# production default: the dominance reader (rd), fused conversion, maxnodes 200, 3 workers; cell name prod_<item>
PROD = [c('prod_' + it, it, 3, 40, 0, 0, 0, 'rd', 1, 0, 200) for it in ('adc8', 'd591', 'p252', 'a945')]
# ST7R_PROD (2027-01-02): production cells.  `prod:PLANFILE:WAVE[:NEGEVERY]` = every job of wave WAVE of a plan file written by scripts/ci/st7r_pack.py (columns job wave planned_s expected_s nodes n_items kinds ids synthetic);
# a job runs scripts/ci/st7r_prod_job.sh (engine regeneration + RD replay of each listed item); the first job of every NEGEVERY-th wave (default 1 = every wave) also runs the negative control.
# `prodsmoke` = one job with the smallest pilot item adc8c48c3215215c plus the negative control (chain + driver smoke test, about 0.15 slot-h).
def prodjobs(plan, wave, negevery, names=None):
    """names (THROUGHPUT, rolling dispatch): select jobs by name instead of by wave; the first selected job carries the negative control when negevery is 1.
    Optional 10th column of a plan row: opts `pipe=1;su=new` (pipelined job driver, setup_fast.sh)."""
    jobs = []
    for l in open(plan).read().split('\n')[1:]:
        t = l.split('\t')
        if len(t) < 9: continue
        if names is None and int(t[1]) != wave: continue
        if names is not None and t[0] not in names: continue
        o = dict(x.split('=', 1) for x in t[9].split(';') if '=' in x) if len(t) > 9 else {}
        jobs.append({'name': t[0], 'ids': t[7], 'id': t[7].split(',')[0], 'w': 3, 'sp': 40, 'tp': 0, 'np': 0, 'neg': 0, 'rd': o.get('rd', 'rd'), 'fu': 1, 'as': 0, 'mn': 200, 'lf': '', 'negfirst': 0, 'pipe': int(o.get('pipe', 0)), 'su': o.get('su', 'new'), 'kp': o.get('kc2par', 'narrow'), 'er': 1 if o.get('eng') == 'reuse' else 0})   # KC2_PIPE: opts `rd=kc2` selects the KC2 kernel checker (mixed readers: items it cannot take fall back to rd inside the job)
    assert jobs, 'no jobs for wave %d / names %s in %s' % (wave, names, plan)
    if names is not None:
        if negevery: jobs[0]['negfirst'] = 1
    elif negevery and wave % negevery == 1 % negevery: jobs[0]['negfirst'] = 1
    return jobs
# LANE_POOL (2027-01-02): `lanecmp` = ONE job that runs, on the same runner, scripts/ci/lanecmp.sh: the same 8 wave-0 items (3.0k to 18k nodes) through the sequential driver (st7r_prod_job.sh) and through the lane-pool driver
#   (st7r_prod_job_pool.sh) with 3 and 4 lanes, a fourth arm with 4 lanes and SPLITN 200, and a negative control of the pool driver.
LANECMP_IDS = 'e5dc3984eb7aee77,8520bdba9342b8b1,977e022f56cafd84,50b36285f27725b0,72fb957b158a5a46,a42054f1d77fa994,c7a1d7fa9ec1c2d0,67b693b32023eb44'
if len(sys.argv) > 1 and sys.argv[1] == 'lanecmp':
    js = [{'name': 'lanecmp', 'ids': LANECMP_IDS, 'id': LANECMP_IDS.split(',')[0], 'w': 3, 'sp': 40, 'tp': 0, 'np': 0, 'neg': 0, 'rd': 'rd', 'fu': 1, 'as': 0, 'mn': 200, 'lf': '', 'negfirst': 0, 'cmp': 1}]
    print('jobs=' + json.dumps(js, separators=(',', ':'))); print('n=1'); sys.exit(0)
sel = sys.argv[1] if len(sys.argv) > 1 else 'all'
if sel.startswith('prod:'):
    f = sel.split(':'); js = prodjobs(f[1], int(f[2]), int(f[3]) if len(f) > 3 else 1)
    print('jobs=' + json.dumps(js, separators=(',', ':'))); print('n=%d' % len(js)); sys.exit(0)
if sel.startswith('prodj:'):   # prodj:PLANFILE:NAME+NAME:NEG  (rolling dispatch: one run = the listed jobs; NEG=1: the first job also runs the negative control)
    f = sel.split(':'); js = prodjobs(f[1], 0, int(f[3]) if len(f) > 3 else 0, f[2].split('+'))
    print('jobs=' + json.dumps(js, separators=(',', ':'))); print('n=%d' % len(js)); sys.exit(0)
if sel == 'probe':   # setup probe: handled by the `probe` job of the workflow, no replay matrix
    print('jobs=[]'); print('n=0'); sys.exit(0)
if sel == 'prodsmoke':
    js = [{'name': 'smoke', 'ids': IT['adc8'], 'id': IT['adc8'], 'w': 3, 'sp': 40, 'tp': 0, 'np': 0, 'neg': 0, 'rd': 'rd', 'fu': 1, 'as': 0, 'mn': 200, 'lf': '', 'negfirst': 1}]
    print('jobs=' + json.dumps(js, separators=(',', ':'))); print('n=1'); sys.exit(0)
js = J if sel == 'all' else [j for j in J + RV + FU + RD + BR + KC + PROD if j['name'] in sel.split(',')]
assert js, 'no job selected'
print('jobs=' + json.dumps(js, separators=(',', ':')))
print('n=%d' % len(js))
