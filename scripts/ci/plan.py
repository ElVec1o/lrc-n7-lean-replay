#!/usr/bin/env python3
"""Plan for the CI jobs.  Computes, from the `import` lines of the shipped sources only, the import closure of each target group
in dependency order (imports of Mathlib/Lean/Batteries are ignored; they come from the Mathlib cache).

  plan.py list GROUP        print the modules of the closure of GROUP, dependencies first (one per line)
  plan.py targets GROUP     print the target modules of GROUP (the ones whose axioms are swept)
  plan.py groups            print the group names
  plan.py matrix SET        JSON matrix (all | clean | replay | one group name)
  plan.py check             check that every group closes inside the repository
"""
import os, sys, json, glob

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
D5 = 'LRSpectrumFull.Delta5.'

def glob_mods(pat):
    out = []
    for f in sorted(glob.glob(os.path.join(ROOT, 'LRSpectrumFull', 'Delta5', pat + '.lean'))):
        rel = os.path.relpath(f, ROOT)[:-5].replace(os.sep, '.')
        out.append(rel)
    return out

def groups():
    G = {}
    G['plan-all'] = glob_mods('Plan/All/*')
    for x in ['A', 'C', 'D', 'FP', 'T2', 'TLB']:
        G['new-' + x.lower()] = glob_mods('New/%s/*' % x)
    G['k5-core'] = [D5 + 'K5.' + n for n in ['Assembly', 'CLeaf', 'PFSound', 'PFSound2', 'PFSound3', 'PFSound4', 'PFTable']]
    G['k5-st9'] = glob_mods('K5/St9/*')
    G['k5-pf32'] = [D5 + 'K5.Data.PF32']
    for f in sorted(glob.glob(os.path.join(ROOT, 'LRSpectrumFull', 'Delta5', 'Packed', 'Data', '*.lean'))):   # generated kernel-checked data modules: one group each
        b = os.path.basename(f)[:-5]; G['data-' + b.lower()] = [D5 + 'Packed.Data.' + b]
    G['k6'] = glob_mods('K6/*')
    G['k6-fast3'] = glob_mods('K6/Bridge/*') + glob_mods('K6/Fast/*') + glob_mods('K6/Fast2/*') + [m for m in glob_mods('K6/Fast3/*') if not m.endswith(('.PQ', '.ST5Bridge'))]   # base of the K6 P1 replay (walker, leaf lemmas); generated chunk modules go to K6/Fast3/Gen5 (not in git)
    G['st5-base'] = [D5 + 'K6.Fast3.ST5Bridge', D5 + 'K5.Data.PF16DischSt', D5 + 'K5.StFast.Glue', D5 + 'K5.StFast.Load']   # base of the St(5) line replay (replay-st5); generated modules go to K6/Fast3/GenST5 (not in git)
    G['k7-tiles'] = [D5 + 'K7.Tiles']
    G['n7-small'] = [m for m in glob_mods('N7/*') if not m.endswith(('.Main', '.LRC7')) and '.Acc2' not in m]
    G['n7-acc2'] = [m for m in glob_mods('N7/*') if '.Acc2' in m]      # work in progress in the development tree; may fail
    G['n7-closing'] = [D5 + x for x in ['K6.Bridge.Zone', 'K6.Fast3.PQLeaf', 'K6.Fast3.PQTable', 'N7K4.FastEq', 'N7K4.FastSem', 'N7K4.Inst', 'N7K4.Load', 'N7K4.Load2', 'N7K4.Ss128_256', 'N7K4.Ss256_inf', 'N7K4.ck.s040_44_0000', 'N7K4.ck.s040_44_0001', 'N7K4.ck.s040_44_0002', 'N7K4.ck.s040_44_0003', 'N7K4.ck.s096_128_0000', 'N7K4.ck.s096_128_0001', 'N7K4S.Sem3', 'N7K4S.Sem4', 'Plan.All.Tiling.Common', 'Plan.All.Tiling.Final', 'Plan.All.Tiling.P1Cols0', 'Plan.All.Tiling.P1Cols1', 'Plan.All.Tiling.P1Cols2', 'Plan.All.Tiling.P1Cols3', 'Plan.All.Tiling.P2Cols', 'Plan.All.Written.AssemblyT', 'Plan.All.Written.Boxes', 'Plan.All.Written.Hyp', 'Plan.All.Written.L22.Align', 'Plan.All.Written.L22.Bridge', 'Plan.All.Written.L22.Cover', 'Plan.All.Written.Land', 'Plan.All.Written.LemmaU', 'Plan.All.Written.PU', 'Plan.All.Written.SlabU', 'Plan.All.Written.ULow', 'Plan.K6.Defs']]   # ClosingL22 closure minus the K4 chunk modules (N7K4S.F/FC/FS: generated, sources removed from the dev tree) and the two modules that import FinalS
    G['worst-time'] = glob_mods('WorstTime/*')
    G['n7k4-chk'] = [D5 + 'N7K4.Core', D5 + 'N7K4.Fast', D5 + 'N7K4S.CCore']   # everything a generated chunk module imports (core Lean only); used by k4regen/base_build.sh
    G['n7-final'] = [D5 + 'N7K4S.FinalS', D5 + 'Plan.All.Written.L22.ClosingL22']   # K4_final and N7_of_hyps_L22; the 159 generated chunk modules (N7K4S.F / N7K4S.FC) come from the n7-k4-regen workflow, not from sources
    return G

def path(m):
    return os.path.join(ROOT, m.replace('.', os.sep) + '.lean')

def imports(m):
    """Lean header: comments (nested block comments, line comments) and `import` lines only; stops at the first other token."""
    src = open(path(m), encoding='utf-8', errors='replace').read()
    i, n, out = 0, len(src), []
    while i < n:
        if src[i].isspace(): i += 1
        elif src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j + 1
        elif src.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith('/-', i): depth += 1; i += 2
                elif src.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
        elif src.startswith('import', i) and (i + 6 >= n or src[i + 6].isspace()):
            j = src.find('\n', i); j = n if j < 0 else j
            out += src[i + 6:j].split('--')[0].split(); i = j
        else: break
    return [x for x in out if x.startswith('LRSpectrumFull')]

GEN = ('.N7K4S.F.', '.N7K4S.FC.')   # generated chunk modules: no source in git; skipped by closure() (workflow n7-k4-regen provides their oleans)

def closure(targets):
    order, state = [], {}
    def go(m):
        if state.get(m) == 2: return
        if any(g in m for g in GEN): return
        if state.get(m) == 1: sys.exit('import cycle at ' + m)
        if not os.path.exists(path(m)): sys.exit('MISSING SOURCE: ' + m)
        state[m] = 1
        for x in imports(m): go(x)
        state[m] = 2; order.append(m)
    sys.setrecursionlimit(100000)
    for t in targets: go(t)
    return order

if __name__ == '__main__':
    G = groups(); cmd = sys.argv[1]
    if cmd == 'groups': print('\n'.join(G))
    elif cmd == 'list-minus':   # list-minus GROUP BASE: modules of closure(GROUP) that are not in closure(BASE)
        b = set(closure(G[sys.argv[3]])); print('\n'.join(m for m in closure(G[sys.argv[2]]) if m not in b))
    elif cmd == 'targets': print('\n'.join(G[sys.argv[2]]))
    elif cmd == 'list': print('\n'.join(closure(G[sys.argv[2]])))
    elif cmd == 'matrix':     # matrix SET -> JSON list of group names for a workflow (all | clean | replay | <group>)
        sets = {'all': list(G),
                'clean': ['worst-time', 'new-t2', 'new-tlb', 'new-a', 'new-c', 'k7-tiles'],
                'replay': [k for k in G if k.startswith('data-')] + ['k5-pf32', 'k5-st9', 'k7-tiles', 'k5-core']}
        w = sys.argv[2]; print('groups=' + json.dumps(sets.get(w, [w]) if w in sets or w in G else sys.exit('unknown ' + w)))
    elif cmd == 'check':
        for k, v in G.items():
            assert v, 'empty group ' + k
            c = closure(v); print('%-12s targets=%3d closure=%3d' % (k, len(v), len(c)))
    else: sys.exit(__doc__)
