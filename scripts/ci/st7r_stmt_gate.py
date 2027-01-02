#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""st7r_stmt_gate.py : statement gate of the St7R replay, modulo the T0 literals.
Why: the packed root cells `noncomputable def T0_k : N := nat_lit 0x...` are encoded with the lane width W of PAR (first PARMAX number), and PARMAX differs between readers
(d591: rv [88,13,12,53,7], rd [80,13,12,52,7], DIRECT_LEAF2 conv.log), so stmt16 (hash of the decl lines) differs although the statements agree.  This gate compares
 (1) stmt_mod : the decl lines with every T0 literal replaced by `#`  (theorem statements, chunk structure, T0 names)          -> hash stmt_mod16
 (2) cells    : every T0 literal DECODED into lanes of W bits (little endian, W = first PAR number), compared as integer lists  -> hash cells16
Two runs agree iff stmt_mod16 and cells16 agree (cells16 is independent of W: trailing zero lanes are trimmed).
usage:  st7r_stmt_gate.py hash DECL W                  -> prints 'stmt_mod16 X cells16 Y ndecl N nT0 M'
        st7r_stmt_gate.py cmp DECL_A W_A DECL_B W_B    -> exit 0 and 'GATE OK' iff equal, else exit 1 with the first difference
        st7r_stmt_gate.py parw CONV.LOG                -> prints W (the PARFIX if the fused converter printed one, else PARMAX)"""
import sys, re, hashlib
T0 = re.compile(r'^(noncomputable def T0_(\d+) : ℕ := nat_lit 0x)([0-9a-f]+)\s*$')
def load(p, W):
    mod, cells = [], {}
    for l in open(p, encoding='utf-8').read().split('\n'):
        if not l.strip(): continue
        m = T0.match(l)
        if m:
            digs = m.group(3); step = W // 4
            assert W % 4 == 0 and step > 0, W
            lanes = [int(digs[max(0, len(digs) - (k + 1) * step): len(digs) - k * step] or '0', 16) for k in range((len(digs) + step - 1) // step)]
            while lanes and lanes[-1] == 0: lanes.pop()
            cells[int(m.group(2))] = lanes; mod.append(m.group(1) + '#')
        else: mod.append(l)
    return mod, cells
def h(x): return hashlib.sha256(x.encode()).hexdigest()[:16]
def hashes(p, W):
    mod, cells = load(p, W)
    return h('\n'.join(sorted(mod))), h('\n'.join('%d:%s' % (k, ','.join(map(str, cells[k]))) for k in sorted(cells))), len(mod), len(cells)
def parw(conv):
    w = None
    for l in open(conv, encoding='utf-8', errors='replace'):
        m = re.search(r'PARFIX \[(\d+),', l)
        if m: w = int(m.group(1))
        m = re.match(r'PARMAX \[(\d+),', l)
        if m and w is None: w = int(m.group(1))
    assert w, 'no PARMAX/PARFIX in ' + conv
    return w
if __name__ == '__main__':
    c = sys.argv[1]
    if c == 'hash':
        a, b, n, m = hashes(sys.argv[2], int(sys.argv[3])); print('stmt_mod16 %s cells16 %s ndecl %d nT0 %d' % (a, b, n, m))
    elif c == 'root':   # REUSE_PIPE: ITEM-level statement = the item_good declaration + the decoded root cell T0_0 (independent of the chunking of the tree, so a reuse tree and a production tree of one item must agree)
        W = int(sys.argv[3]); ig = [l for l in open(sys.argv[2], encoding='utf-8').read().split('\n') if l.startswith('theorem item_good')]
        mod, cells = load(sys.argv[2], W); assert len(ig) == 1 and 0 in cells, 'no item_good / T0_0'
        print('root16 %s' % h(ig[0] + '|' + ','.join(map(str, cells[0]))))
    elif c == 'parw': print(parw(sys.argv[2]))
    elif c == 'cmp':
        ma, ca = load(sys.argv[2], int(sys.argv[3])); mb, cb = load(sys.argv[4], int(sys.argv[5]))
        if sorted(ma) != sorted(mb):
            sa, sb = set(ma), set(mb); d = sorted(sa ^ sb)[:3]; print('GATE FAIL: statements differ modulo T0 (%d vs %d lines), e.g. %s' % (len(ma), len(mb), [x[:160] for x in d])); sys.exit(1)
        if ca != cb:
            k = next(k for k in sorted(set(ca) | set(cb)) if ca.get(k) != cb.get(k)); print('GATE FAIL: decoded T0_%d differs (%s vs %s ...)' % (k, str(ca.get(k))[:80], str(cb.get(k))[:80])); sys.exit(1)
        print('GATE OK: %d decl lines equal modulo T0 literals, %d T0 cells equal after decoding' % (len(ma), len(ca)))
    else: sys.exit('bad command')
