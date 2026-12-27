#!/usr/bin/env python3
"""k5_plan.py : job planning for replay-k5 (never runs Lean or the engines).

  gen-matrix SET                 SET = all | slabs | z4 | tiles | xa | comma list of region names   -> prints  jobs=<json list of "n1,n2,...">  n=<count>
  lean-matrix PLANDIR LEAVES     reads PLANDIR/**/plan_<name>.tsv (k, node, leaves) and packs sub-boxes into jobs of at most LEAVES leaves
                                 (a sub-box above the bound is a job of its own) -> jobs=<json list of "name:k0-k1;name2:k0-k1">  n=<count>
                                 a spec item "name:k0-k1" means sub-boxes k0..k1 (inclusive) of region name
  pf-matrix PER NSG              SG ranges of PER supergroups per job (default 3 of 39)  -> jobs=<json list of "a-b">  n=<count>
  base-list                      modules of the base closure (hand-written + data-independent modules), dependencies first
  assemble-targets               the modules whose axioms are swept in the assemble job
Region table: data/k5/regions.tsv (name, kind, regfile).  Closure computation is the one of scripts/ci/plan.py (imported)."""
import os, sys, json, re, glob
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
D5 = 'LRSpectrumFull.Delta5.'

def regions():
    return [l.rstrip('\n').split('\t') for l in open(os.path.join(ROOT, 'data/k5/regions.tsv')) if l.strip()]

def gen_matrix(spec):
    R = regions(); kinds = {'slabs': {'slab'}, 'z4': {'z4'}, 'tiles': {'tile16'}, 'xa': {'xa32'}}
    if spec == 'all': sel = [r[0] for r in R]
    elif spec in kinds: sel = [r[0] for r in R if r[1] in kinds[spec]]
    else:
        sel = [x for x in re.split(r'[,\s]+', spec) if x]
        bad = [x for x in sel if x not in {r[0] for r in R}]
        if bad: sys.exit('unknown regions: %s' % bad)
    kind = {r[0]: r[1] for r in R}
    jobs, cur = [], []
    for n in sel:
        if kind[n] in ('slab', 'z4'):          # big regions: one engine job each
            if cur: jobs.append(cur); cur = []
            jobs.append([n])
        else:                                   # tiles and xa boxes: batches of 12
            cur.append(n)
            if len(cur) == 12: jobs.append(cur); cur = []
    if cur: jobs.append(cur)
    print('jobs=' + json.dumps([','.join(j) for j in jobs])); print('n=%d' % len(jobs))

def lean_matrix(plandir, bound):
    order = [r[0] for r in regions()]
    plans = {}
    for f in glob.glob(os.path.join(plandir, '**', 'plan_*.tsv'), recursive=True):
        name = os.path.basename(f)[5:-4]
        plans[name] = [tuple(int(x) for x in l.split('\t')) for l in open(f) if l.strip()]
    if not plans: sys.exit('no plan files under ' + plandir)
    jobs, cur, tot = [], [], 0
    def flush():
        nonlocal cur, tot
        if cur: jobs.append(';'.join(cur)); cur, tot = [], 0
    for name in [n for n in order if n in plans]:
        k, rows = 0, plans[name]
        while k < len(rows):
            if cur and tot + rows[k][2] > bound: flush()
            k0 = k; acc = 0
            while k < len(rows) and (acc == 0 or tot + acc + rows[k][2] <= bound):
                acc += rows[k][2]; k += 1
            cur.append('%s:%d-%d' % (name, k0, k - 1)); tot += acc
            if tot >= bound: flush()
    flush()
    if len(jobs) > 256: sys.exit('GitHub matrix limit is 256 jobs (%d); raise LEAVES' % len(jobs))
    print('jobs=' + json.dumps(jobs)); print('n=%d' % len(jobs))
    print('regions_planned=%d total_leaves=%d' % (len(plans), sum(r[2] for p in plans.values() for r in p)), file=sys.stderr)

def pf_matrix(per, nsg):
    jobs = ['%d-%d' % (a, min(nsg - 1, a + per - 1)) for a in range(0, nsg, per)]
    print('jobs=' + json.dumps(jobs)); print('n=%d' % len(jobs))

def base_list():
    import plan
    t = [D5 + 'K5.Final.BoxSplit', D5 + 'K5.Data.PFSkel', D5 + 'K5.Data.PF16Sk2', D5 + 'K5.Data.PF16Gen'] + [D5 + 'K5.' + n for n in ['CLeaf', 'Assembly', 'PFSound', 'PFSound2', 'PFSound3', 'PFSound4', 'PFTable']]   # CLeaf: imported by every Packed.Data box module (smoke run 52112971512 failed without it)
    print('\n'.join(plan.closure(t)))

def assemble_targets():
    F = ['Slabs', 'Tiles16', 'Tiles32', 'PinsGlue', 'All']
    print('\n'.join([D5 + 'K5.Final.' + f for f in F] + [D5 + 'K5.Data.PF16Asm', D5 + 'K5.Data.PF32Asm']))

if __name__ == '__main__':
    c = sys.argv[1]
    if c == 'gen-matrix': gen_matrix(sys.argv[2])
    elif c == 'lean-matrix': lean_matrix(sys.argv[2], int(sys.argv[3]))
    elif c == 'pf-matrix': pf_matrix(int(sys.argv[2] or 3), int(sys.argv[3] or 39))
    elif c == 'base-list': base_list()
    elif c == 'assemble-targets': assemble_targets()
    else: sys.exit(__doc__)
