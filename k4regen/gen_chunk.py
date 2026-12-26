# CI COPY of N7K4_FAST/gen_chunk.py; the only change is ROOT (argument 6, was a hard-coded path).
# gen_chunk.py CKFILE SLICE K DEPS_CSV MODE ROOT : thin text glue (bounded memory).
# writes   lean-mathlib/LRSpectrumFull/Delta5/N7K4S/F/<SLICE>_<K>.lean   (computational half: imports N7K4.Fast only; .chk by decide +kernel)
# and      lean-mathlib/data/n7k4s/<SLICE>/sem_<K>.txt                    (slim 4-line-per-piece file for n7_chunk_sem: header and holes rows only)
import sys
sys.set_int_max_str_digits(0)
ck, S, K, deps = sys.argv[1], sys.argv[2], int(sys.argv[3]), [int(x) for x in sys.argv[4].split(',') if x]
MODE = sys.argv[5] if len(sys.argv) > 5 else 'L'
DIR = 'FC' if MODE == 'C' else 'F'
ROOT = sys.argv[6].rstrip('/') + '/'     # CI copy: the project root is an argument (original: hard-coded lean-mathlib path)
PRE = 'LRSpectrumFull.Delta5.N7K4S.%s.' % DIR
IMP = 'LRSpectrumFull.Delta5.N7K4S.CCore' if MODE == 'C' else 'LRSpectrumFull.Delta5.N7K4.Fast'
CHK = 'Delta5.N7K4S.CCore.chkCP' if MODE == 'C' else 'Delta5.N7K4.Fast.chkP'
base = 'Delta5.N7K4.S' + S
out = ['import ' + IMP]
out += ['', '/-! computational half of chunk %d of slice `%s`; made by N7K4_FAST/gen_chunk.py -/' % (K, S), '',
        'set_option maxRecDepth 100000', 'set_option Elab.async false', '']
sem = []
n = 0; leaves = 0
MATS = {}
first_id = None

with open(ROOT + ck) as f:
    while True:
        l0 = f.readline()
        if not l0: break
        l1 = f.readline(); l2 = f.readline(); l3 = f.readline()
        h = [int(x) for x in l0.split()]
        if first_id is None: first_id = h[0]
        flat = [int(x) for x in l1.split()]
        holes = [int(x) for x in l2.split()]
        toks = [int(x) for x in l3.split()]
        assert len(toks) == h[1] and len(flat) == 128 and len(holes) == h[2], (h, len(toks), len(flat), len(holes))
        assert all(0 <= t < 2**32 for t in toks) and all(0 <= x < 2**128 for x in flat)
        v = 0
        for j in range(63, -1, -1): v = v * 2**256 + (flat[2 * j] * 2**128 + flat[2 * j + 1])
        code = 0
        for t in reversed(toks): code = code * 2**32 + t
        nm = '%s.p%d' % (base, h[0])
        def holeref(x):
            if x <= first_id: return '%s.p%d.mat' % (base, x)       # same chunk: constant
            if not MATS:
                for ln in open(ROOT + 'data/n7k4s/%s/mats.txt' % S):
                    i0, rest = ln.split(' ', 1); MATS[int(i0)] = rest
            fl = [int(y) for y in MATS[x].split()]
            vv = 0
            for j in range(63, -1, -1): vv = vv * 2**256 + (fl[2 * j] * 2**128 + fl[2 * j + 1])
            return hex(vv)                                           # earlier chunk: the matrix literal (chunks are independent)
        hl = '[' + ', '.join(holeref(x) for x in holes) + ']'
        out += ['def %s.mat : Nat := %s' % (nm, hex(v)), 'def %s.H : List Nat := %s' % (nm, hl), 'def %s.code : Nat := %s' % (nm, hex(code)),
                'theorem %s.chk : %s 9 %s.mat %s.H %s.code %d = true := by decide +kernel' % (nm, CHK, nm, nm, nm, len(toks)), '']
        sem += [l0.rstrip('\n'), '', l2.rstrip('\n'), '']
        n += 1
import os
os.makedirs(ROOT + 'LRSpectrumFull/Delta5/N7K4S/%s' % DIR, exist_ok=True)
open(ROOT + 'LRSpectrumFull/Delta5/N7K4S/%s/%s_%04d.lean' % (DIR, S, K), 'w').write('\n'.join(out))
open(ROOT + 'data/n7k4s/%s/sem_%04d.txt' % (S, K), 'w').write('\n'.join(sem) + '\n')
print('pieces', n)
