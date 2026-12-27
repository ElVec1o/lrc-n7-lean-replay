#!/usr/bin/env python3 -I
"""gen_p3.py : plan file -> Lean data modules of the P3 plan (LEAN_P3, 2026-12-27).  Python glue only: < 1 minute, a few MB.

usage: gen_p3.py [--plan PLAN] [--lean DIR] [--out DIR] [--splits splits.tsv] [--budget TOKENS] [--dry]

 1. parses LIST / LAND / ULOW / TILE lines of a p3plan plan (default ROUND7/P3_TILER/plans/A_pr3.plan);
 2. checks the LIST table against the Lean table of N7/P3/Defs.lean (hard-coded below);
 3. EXACT port (Fractions) of the Lean Boolean tests `landB`, `ulowB`, tile shape: every box must pass the Lean test, not only the Rust one;
 4. optional TILE splits (z1 halves; file format of P3_TILER/lanes/split.py: parent child z1lo z1hi z2lo z2hi tokens);
 5. rebuilds the guillotine cut tree (kd tree) of the partition of [1,11/2] x [16,320] (fails if a pinwheel / gap / overlap exists:
    every tree leaf must equal exactly one box), exact rationals;
 6. cuts the tree into chunks of about --budget Lean tokens (default 8000) and writes
      Data/TileData<ii>.lean   the TILE boxes as `tileOfN` numerals (z/2^100),
      Data/Ch<kk>.lean         one chunk: `def ch<kk> : Chunk` and `theorem ch<kk>_ok : ChunkOK ch<kk> = true := by decide +kernel`,
      Data/Plan.lean           chunks list, skeleton, `skel_ok`, `planOK_true`,
      Data/TA<kk>.lean         per chunk: `TblOK tblL5 -> every TILE box of the chunk is TileCov` from the replay bridge modules
                               `N7.P3.Br.B_<id>` (generated at CI time by gen_bridge.py from the converter summary),
      Data/PlanAsm.lean        `plan_tiles` and `plan_cov : TblOK tblL5 -> CovOn band`;
    and OUT/{modules.tsv, pieces.tsv, summary.txt}.
"""
import sys, os, re, argparse
from fractions import Fraction as F

sys.setrecursionlimit(20000)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
LEANROOT = '/Users/vico/Documents/elvec1o/LRC/programme/lean-mathlib/LRSpectrumFull/Delta5/N7/P3'
SC = 2 ** 100
LIST_TABLE = {   # must equal the theorems tbl_* of N7/P3/Defs.lean
 'L26': [(2,0),(3,0),(4,0),(5,0),(6,0)],
 'L26r': [(2,-1),(3,-1),(4,-1),(5,-1),(6,-1)],
 'S7': [(1,0),(2,0),(3,0),(4,0),(5,-2),(6,-4),(1,1),(2,1),(3,1),(2,-1),(3,-1),(4,-1),(7,-6)],
 'S7r': [(1,-1),(2,-1),(3,-1),(4,-1),(5,1),(6,3),(1,-2),(2,-2),(3,-2),(2,0),(3,0),(4,0),(7,5)],
 'P12345': [(1,0),(2,0),(3,0),(4,0),(5,0)], 'P12345r': [(1,-1),(2,-1),(3,-1),(4,-1),(5,-1)],
 'F12356': [(1,0),(2,0),(3,0),(5,0),(6,0)], 'F12356r': [(1,-1),(2,-1),(3,-1),(5,-1),(6,-1)]}
LEANID = {'L26':'l26','L26r':'l26r','S7':'s7','S7r':'s7r','P12345':'p12345','P12345r':'p12345r','F12356':'f12356','F12356r':'f12356r'}
TARGET = (F(1), F(11, 2), F(16), F(320))

def fr(s):
    return F(s)
def lit(q):
    q = F(q)
    return str(q.numerator) if q.denominator == 1 else '%d/%d' % (q.numerator, q.denominator)
def rng(s):
    a, b = s.strip('[]').split(',')
    return fr(a), (None if b == 'inf' else fr(b))
def key(line, k):
    for t in line.split():
        if t.startswith(k):
            return t[len(k):]
    raise KeyError(k + ' in ' + line)

# ---------------- exact ports of the Lean tests ----------------
def lan_ok(a0, a1, tlo, thi):          # Lean lanB
    clock = any(F(k) + F(1, 9) <= tlo and thi <= F(k) + F(8, 9) for k in (0, 1))
    arc = any(F(L) + F(1, 9) <= a0 * tlo and a1 * thi <= F(L) + F(8, 9) for L in range(12))
    return clock and arc
def land_ok(c):                         # Lean landB
    a0, a1, c0, c1, lst, N = c
    if not (0 < c0 and 0 <= a0):
        return False
    for (j, kap) in LIST_TABLE[lst]:
        M = F(j) * N + kap
        if not (0 <= M and lan_ok(a0, a1, (M + F(1, 9)) / c1, (M + F(8, 9)) / c0)):
            return False
    return True
def entry_b(a0, a1, x0, rho, j, kap):  # Written.entryB
    for L in range(12):
        for k in (0, 1):
            p = F(j) * x0
            q1 = F(L) + F(1, 9) <= p and F(L) + F(1, 9) <= p + (kap + F(1, 9)) * rho and p <= F(L) + F(8, 9) and p + (j + kap + F(8, 9)) * rho <= F(L) + F(8, 9)
            q2 = (k + F(1, 9)) * a1 <= p and (k + F(1, 9)) * a1 <= p + (kap + F(1, 9)) * rho and p <= (k + F(8, 9)) * a0 and p + (j + kap + F(8, 9)) * rho <= (k + F(8, 9)) * a0
            if q1 and q2:
                return True
    return False
def ulow_ok(c):                         # Lean ulowB
    a0, a1, C, x0, lst = c
    if not (0 < C <= 320 and 0 <= x0 and 0 <= a0):
        return False
    return all(entry_b(a0, a1, x0, a1 / C, j, kap) for (j, kap) in LIST_TABLE[lst])

# ---------------- parse ----------------
class Box:
    __slots__ = ('a0', 'a1', 'c0', 'c1', 'kind', 'pl', 'id')
    def __init__(s, a0, a1, c0, c1, kind, pl, id=None):
        s.a0, s.a1, s.c0, s.c1, s.kind, s.pl, s.id = a0, a1, c0, c1, kind, pl, id
    def rect(s):
        return (s.a0, s.a1, s.c0, s.c1)

def parse(plan, splits):
    boxes = []; errs = []; ntile = 0; lists = {}
    for ln, l in enumerate(open(plan), 1):
        if l.startswith('LIST '):
            p = l.split(); ent = [tuple(int(v) for v in x.split(':')) for x in p[2].split(',')]
            lists[p[1]] = ent
            if LIST_TABLE.get(p[1]) != ent:
                errs.append('LIST table mismatch %s' % p[1])
            continue
        kind = 'LAND' if l.startswith('LAND') else 'TILE' if l.startswith('TILE') else 'ULOW' if l.startswith('ULOW') else None
        if kind is None:
            continue
        a0, a1 = rng(key(l, 'z1=')); c0, c1 = rng(key(l, 'z2='))
        if kind == 'LAND':
            c = (a0, a1, c0, c1, key(l, 'list='), int(key(l, 'N=')))
            if not land_ok(c): errs.append('LAND fails Lean test, line %d' % ln)
            boxes.append(Box(a0, a1, c0, c1, 'land', c))
        elif kind == 'ULOW':
            C = fr(key(l, 'C=')); c = (a0, a1, C, fr(key(l, 'x0=')), key(l, 'list='))
            if c0 != C or c1 != 320: errs.append('ULOW rectangle != [C,320], line %d' % ln)
            if not ulow_ok(c): errs.append('ULOW fails Lean test, line %d' % ln)
            boxes.append(Box(a0, a1, c0, c1, 'ulow', c))
        else:
            ntile += 1
            z3a, z3b = rng(key(l, 'z3='))
            if z3b is not None or z3a != c0: errs.append('TILE z3 != [z2lo, inf], line %d' % ln)
            boxes.append(Box(a0, a1, c0, c1, 'tile', None, 't%05d' % ntile))
    # splits (z1 halves, recursive)
    if splits and os.path.exists(splits):
        sp = {}
        for l in open(splits):
            t = l.split()
            if len(t) >= 6: sp.setdefault(t[0], []).append((t[1], fr(t[2]), fr(t[3]), fr(t[4]), fr(t[5])))
        out = []
        def expand(b):
            if b.id in sp:
                for (cid, x0, x1, y0, y1) in sp[b.id]:
                    assert (y0, y1) == (b.c0, b.c1) and b.a0 <= x0 < x1 <= b.a1, 'bad split ' + b.id
                    expand(Box(x0, x1, y0, y1, 'tile', None, cid))
            else:
                out.append(b)
        for b in boxes:
            expand(b) if b.kind == 'tile' else out.append(b)
        # children of one parent must tile the parent exactly
        for p, ch in sp.items():
            pb = [b for b in boxes if b.id == p]
            if pb:
                xs = sorted((x0, x1) for (_, x0, x1, _, _) in ch)
                assert xs[0][0] == pb[0].a0 and xs[-1][1] == pb[0].a1 and all(u[1] == v[0] for u, v in zip(xs, xs[1:])), 'split of %s does not tile it' % p
        boxes = out
    # tile numerals
    for b in boxes:
        if b.kind == 'tile':
            for q in (b.a0, b.a1, b.c0, b.c1):
                if (q * SC).denominator != 1:
                    errs.append('TILE %s coordinate %s not dyadic enough for 2^100' % (b.id, q))
    return boxes, errs

# ---------------- kd tree ----------------
def build(B, rect, idxs):
    x0, x1, y0, y1 = rect
    if len(idxs) == 1:
        b = B[idxs[0]]
        if b.rect() != rect: raise SystemExit('leaf rect mismatch %s vs %s (gap or overlap)' % (b.rect(), rect))
        return ('leaf', idxs[0])
    best = None
    n = len(idxs)
    for axis in (0, 1):
        lo = (lambda i: B[i].a0) if axis == 0 else (lambda i: B[i].c0)
        hi = (lambda i: B[i].a1) if axis == 0 else (lambda i: B[i].c1)
        order = sorted(idxs, key=lo)
        maxhi = None
        for pos, i in enumerate(order):
            s = lo(i)
            if pos > 0 and lo(order[pos - 1]) < s and maxhi <= s:
                sc = max(pos, n - pos)
                if best is None or sc < best[0]:
                    best = (sc, axis, s, pos, order)
            h = hi(i); maxhi = h if maxhi is None or h > maxhi else maxhi
    if best is None:
        raise SystemExit('no guillotine cut for a region with %d boxes' % n)
    _, axis, s, pos, order = best
    if axis == 0:
        return ('sx', s, build(B, (x0, s, y0, y1), order[:pos]), build(B, (s, x1, y0, y1), order[pos:]))
    return ('sy', s, build(B, (x0, x1, y0, s), order[:pos]), build(B, (x0, x1, s, y1), order[pos:]))

# ---------------- text ----------------
TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*|\d+|\S")
def ntok(s):
    return len(TOK.findall(s))
def leaf_text(b, tile_name):
    if b.kind == 'land':
        a0, a1, c0, c1, lst, N = b.pl
        return '.land ⟨%s, %s, %s, %s, .%s, %d⟩' % (lit(a0), lit(a1), lit(c0), lit(c1), LEANID[lst], N)
    if b.kind == 'ulow':
        a0, a1, C, x0, lst = b.pl
        return '.ulow ⟨%s, %s, %s, %s, .%s⟩' % (lit(a0), lit(a1), lit(C), lit(x0), LEANID[lst])
    return '.tile ' + tile_name(b)
def tree_text(t, B, tn, ind=0):
    pad = '  ' * min(ind, 12)
    if t[0] == 'leaf':
        return pad + leaf_text(B[t[1]], tn)
    l = tree_text(t[2], B, tn, ind + 1).lstrip(' '); r = tree_text(t[3], B, tn, ind + 1).lstrip(' ')
    pad1 = '  ' * min(ind + 1, 12)
    return '%s.%s (%s)\n%s(%s)\n%s(%s)' % (pad, t[0], lit(t[1]), pad1, l, pad1, r)
def weight(t, B, tn, memo):
    k = id(t)
    if k in memo: return memo[k]
    if t[0] == 'leaf': w = ntok(leaf_text(B[t[1]], tn)) + 1
    else: w = 8 + weight(t[2], B, tn, memo) + weight(t[3], B, tn, memo)
    memo[k] = w; return w
def leaves_of(t, acc):
    if t[0] == 'leaf': acc.append(t[1])
    else: leaves_of(t[2], acc); leaves_of(t[3], acc)
    return acc
def rect_s(r):
    return '⟨%s, %s, %s, %s⟩' % tuple(lit(v) for v in r)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--plan', default=ROOT + '/P3_TILER/plans/A_pr3.plan')
    ap.add_argument('--lean', default=LEANROOT)
    ap.add_argument('--out', default=HERE + '/../out')
    ap.add_argument('--splits', default=None)
    ap.add_argument('--budget', type=int, default=7500)
    ap.add_argument('--dry', action='store_true')
    a = ap.parse_args()
    boxes, errs = parse(a.plan, a.splits)
    kinds = {k: sum(1 for b in boxes if b.kind == k) for k in ('land', 'ulow', 'tile')}
    print('boxes', kinds, 'errors', len(errs))
    for e in errs[:20]: print('ERR', e)
    if errs: raise SystemExit('plan fails the Lean-port checks')
    area = sum((b.a1 - b.a0) * (b.c1 - b.c0) for b in boxes)
    tarea = (TARGET[1] - TARGET[0]) * (TARGET[3] - TARGET[2])
    print('area', area, 'target', tarea, 'equal', area == tarea)
    if area != tarea: raise SystemExit('area mismatch')
    tree = build(boxes, TARGET, list(range(len(boxes))))
    lv = leaves_of(tree, [])
    assert sorted(lv) == list(range(len(boxes))), 'tree leaves != boxes'
    print('kd tree built, leaves', len(lv))
    # tile data modules
    tiles = [b for b in boxes if b.kind == 'tile']
    def tn(b): return 'tl_' + b.id
    def tnum(b): return tuple(int(q * SC) for q in (b.a0, b.a1, b.c0, b.c1))
    tmod = {}; tmods = []; cur = []; curtok = 0
    for b in tiles:
        s = 'def tl_%s : Delta5.Written.Box3 := tileOfN %d %d %d %d' % ((b.id,) + tnum(b))
        w = ntok(s)
        if cur and curtok + w > a.budget:
            tmods.append(cur); cur = []; curtok = 0
        cur.append((b, s)); curtok += w
    if cur: tmods.append(cur)
    for i, m in enumerate(tmods):
        for (b, _) in m: tmod[b.id] = i
    # chunks
    memo = {}; chunks = []; skel_nodes = [0]
    def cut(t, rect):
        if weight(t, boxes, tn, memo) <= a.budget - 150 or t[0] == 'leaf':
            chunks.append((rect, t)); return ('ref', len(chunks) - 1)
        x0, x1, y0, y1 = rect; s = t[1]
        skel_nodes[0] += 1
        if t[0] == 'sx':
            return ('sx', s, cut(t[2], (x0, s, y0, y1)), cut(t[3], (s, x1, y0, y1)))
        return ('sy', s, cut(t[2], (x0, x1, y0, s)), cut(t[3], (x0, x1, s, y1)))
    skel = cut(tree, TARGET)
    print('chunks', len(chunks), 'skeleton nodes', skel_nodes[0], 'tile data modules', len(tmods))
    mods = []   # (module, kind, tokens, bytes)
    L = a.lean; D = L + '/Data'
    def W(path, text, kind):
        mods.append((path.replace(L + '/', '').replace('/', '.')[:-5], kind, ntok(text), len(text.encode())))
        if not a.dry:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            open(path, 'w').write(text)
    HDR = 'set_option maxRecDepth 100000\nset_option linter.all false\n'
    PFX = 'LRSpectrumFull.Delta5.N7.P3'
    for i, m in enumerate(tmods):
        txt = 'import %s.TileNode\n\n/-! TILE boxes of the P3 plan, numerals `z * 2^100` (generated by gen_p3.py; do not edit). -/\n\nnamespace Delta5.P3.Data\nopen Delta5.P3\n\n' % PFX
        txt += '\n'.join(s for (_, s) in m) + '\n\nend Delta5.P3.Data\n'
        W('%s/TileData%02d.lean' % (D, i), txt, 'tiledata')
    for k, (rect, t) in enumerate(chunks):
        lv = leaves_of(t, [])
        need = sorted({tmod[boxes[i].id] for i in lv if boxes[i].kind == 'tile'})
        imps = ['import %s.Tree' % PFX] + ['import %s.Data.TileData%02d' % (PFX, i) for i in need]
        txt = '\n'.join(imps) + '\n\n/-! chunk %02d of the P3 plan: %d boxes, rectangle %s (generated by gen_p3.py; do not edit). -/\n\n' % (k, len(lv), rect_s(rect))
        txt += HDR + '\nnamespace Delta5.P3.Data\nopen Delta5.P3\n\n'
        txt += 'def ch%02d : Chunk :=\n  (%s,\n%s)\n\n' % (k, rect_s(rect), tree_text(t, boxes, tn, 1))
        txt += 'theorem ch%02d_ok : ChunkOK ch%02d = true := by decide +kernel\n\nend Delta5.P3.Data\n' % (k, k)
        W('%s/Ch%02d.lean' % (D, k), txt, 'chunk')
    def skel_text(s):
        if s[0] == 'ref': return '.ref %d' % s[1]
        return '.%s (%s) (%s) (%s)' % (s[0], lit(s[1]), skel_text(s[2]), skel_text(s[3]))
    K = len(chunks)
    txt = '\n'.join('import %s.Data.Ch%02d' % (PFX, k) for k in range(K)) + '\n\n'
    txt += '/-! the P3 plan: chunks, skeleton, and `planOK` (generated by gen_p3.py; do not edit). -/\n\n' + HDR
    txt += '\nnamespace Delta5.P3.Data\nopen Delta5.P3\n\n'
    txt += 'def chunks : List Chunk := [%s]\n\n' % ', '.join('ch%02d' % k for k in range(K))
    txt += 'def skel : Skel :=\n  %s\n\n' % skel_text(skel)
    txt += 'theorem skel_ok : skel.chk chunks 1 (11 / 2) 16 320 = true := by decide +kernel\n\n'
    txt += 'theorem planOK_true : planOK skel chunks = true := by\n  unfold planOK\n  simp only [Bool.and_eq_true, List.all_eq_true]\n  refine ⟨skel_ok, ?_⟩\n  intro c hc\n'
    txt += '  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hc\n'
    txt += '  rcases hc with ' + ' | '.join(['rfl'] * K) + '\n'
    for k in range(K): txt += '  · exact ch%02d_ok\n' % k
    txt += '\nend Delta5.P3.Data\n'
    W(D + '/Plan.lean', txt, 'plan')
    # tile assembly per chunk
    for k, (rect, t) in enumerate(chunks):
        lv = leaves_of(t, []); ts = [boxes[i] for i in lv if boxes[i].kind == 'tile']
        # tiles in the order of Tree.tiles = left-to-right leaf order of the tree
        def order(t, acc):
            if t[0] == 'leaf':
                if boxes[t[1]].kind == 'tile': acc.append(boxes[t[1]])
            else: order(t[2], acc); order(t[3], acc)
            return acc
        ts = order(t, [])
        imps = ['import %s.Data.Ch%02d' % (PFX, k)] + ['import %s.Br.B_%s' % (PFX, b.id) for b in ts]
        need = sorted({tmod[b.id] for b in ts})
        imps += ['import %s.Data.TileData%02d' % (PFX, i) for i in need]
        txt = '\n'.join(imps) + '\n\n/-! TILE assembly of chunk %02d: %d TILE boxes (generated by gen_p3.py; do not edit). -/\n\n' % (k, len(ts)) + HDR
        txt += '\nnamespace Delta5.P3.Data\nopen Delta5.P3\n\n'
        txt += 'theorem ta%02d (hT : Delta5.K6.Fast3.TblOK Delta5.K6.Fast3.tblL5) : ∀ b ∈ ch%02d.2.tiles, TileCov b := by\n  intro b hb\n' % (k, k)
        if not ts:
            txt += '  have e : ch%02d.2.tiles = [] := rfl\n  rw [e] at hb\n  simp at hb\n' % k
        else:
            txt += '  have e : ch%02d.2.tiles = [%s] := rfl\n  rw [e] at hb\n' % (k, ', '.join(tn(b) for b in ts))
            txt += '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb\n  rcases hb with ' + ' | '.join(['rfl'] * len(ts)) + '\n'
            for b in ts: txt += '  · exact tileCov_of_node (Delta5.P3.Br.b_%s hT)\n' % b.id
        txt += '\nend Delta5.P3.Data\n'
        W('%s/TA%02d.lean' % (D, k), txt, 'tileasm')
    txt = '\n'.join(['import %s.Data.Plan' % PFX] + ['import %s.Data.TA%02d' % (PFX, k) for k in range(K)]) + '\n\n'
    txt += '/-! the P3 plan with its TILE replays: `plan_cov` (generated by gen_p3.py; do not edit). -/\n\n' + HDR
    txt += '\nnamespace Delta5.P3.Data\nopen Delta5.P3\n\n'
    txt += 'theorem plan_tiles (hT : Delta5.K6.Fast3.TblOK Delta5.K6.Fast3.tblL5) :\n    ∀ c ∈ chunks, ∀ b ∈ c.2.tiles, TileCov b := by\n  intro c hc\n'
    txt += '  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hc\n  rcases hc with ' + ' | '.join(['rfl'] * K) + '\n'
    for k in range(K): txt += '  · exact ta%02d hT\n' % k
    txt += '\n/-- the strip `w 0 < 11/2`, `16 ≤ w 1 < 320` is covered, from `St 6` of the four lists and `TblOK tblL5` -/\n'
    txt += 'theorem plan_cov (Lt : P3Lists) (hT : Delta5.K6.Fast3.TblOK Delta5.K6.Fast3.tblL5) :\n'
    txt += '    Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ 16 ≤ w 1 ∧ w 1 < 320) :=\n  plan_union Lt skel chunks planOK_true (plan_tiles hT)\n\n'
    txt += '#print axioms plan_cov\n\nend Delta5.P3.Data\n'
    W(D + '/PlanAsm.lean', txt, 'planasm')
    if not a.dry:
        os.makedirs(a.out, exist_ok=True)
        with open(a.out + '/modules.tsv', 'w') as f:
            f.write('module\tkind\ttokens\tbytes\n')
            for m in mods: f.write('%s\t%s\t%d\t%d\n' % m)
        with open(a.out + '/pieces.tsv', 'w') as f:
            f.write('# id z1lo z1hi z2lo z2hi n1 n2 n3 n4 (numerals z*2^100)\n')
            for b in tiles: f.write('%s %s %s %s %s %d %d %d %d\n' % ((b.id, lit(b.a0), lit(b.a1), lit(b.c0), lit(b.c1)) + tnum(b)))
        with open(a.out + '/summary.txt', 'w') as f:
            f.write('plan %s\nboxes %s\nchunks %d  tiledata %d  skeleton nodes %d\nmodules %d  tokens %d\n' % (a.plan, kinds, K, len(tmods), skel_nodes[0], len(mods), sum(m[2] for m in mods)))
    mt = {}
    for m in mods: mt.setdefault(m[1], []).append(m[2])
    for k, v in sorted(mt.items()): print('%-9s modules %4d  tokens min %6d max %6d sum %8d' % (k, len(v), min(v), max(v), sum(v)))

if __name__ == '__main__':
    main()
