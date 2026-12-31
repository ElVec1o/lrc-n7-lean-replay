#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""s7r_stmts.py : statements of the S7 cluster replay.
  synth OUT ROOTS   : write the 250 EXPECTED stmt files stmt-<k>.tsv (same format and text as m23gen's job output) from data/s7r/clusters.tsv and ROOTS (roots.tsv of s7-tree).
                      Used only for the dry run of the assembly glue (statements as hypotheses; proves nothing about the clusters).
  check DIR ROOTS   : DIR holds stmt-<k>.tsv files of real jobs (flat); verify each against the expected statement: same root pid/cidx/rows/T0, the external-target SET equals the child roots
                      of clusters.tsv, the text equals the expected text up to the order of the conjuncts; report missing clusters.  Exit 1 on any mismatch."""
import sys, glob, os, re
HDR = 'hdrS7'
def load(roots_file):
    roots = {}
    for l in open(roots_file):
        f = l.rstrip('\n').split('\t'); roots[(f[0], int(f[1]))] = (int(f[2]), f[3])
    cl = {}
    for l in open('data/s7r/clusters.tsv'):
        f = l.rstrip('\n').split('\t'); cl[f[0]] = dict(pid=f[1], cidx=int(f[2]), kids=[x for x in f[6].split(',') if x] if len(f) > 6 else [])
    return roots, cl
def text(tag, lits, root):
    conj = ''.join('Good pG (GoalW %s) (nat_lit %s) ∧ ' % (HDR, x) for x in lits) + 'True'
    return 'abbrev Stmt_%s : Prop := CascOKOn %s UL → (%s) → Good pG (GoalW %s) (nat_lit %s)' % (tag, HDR, conj, HDR, root)
def expected(tag, roots, cl):
    c = cl[tag]; rows, t0 = roots[(c['pid'], c['cidx'])]
    ext = [(cl[k]['pid'], cl[k]['cidx']) for k in c['kids']]
    return rows, t0, ext
if __name__ == '__main__':
    mode, a, rf = sys.argv[1:4]; roots, cl = load(rf)
    if mode == 'synth':
        os.makedirs(a, exist_ok=True)
        for tag in sorted(cl):
            rows, t0, ext = expected(tag, roots, cl); lits = [roots[e][1] for e in ext]
            c = cl[tag]
            open('%s/stmt-%s.tsv' % (a, tag), 'w').write('%s\t%s\t%d\t%d\t%s\t%s\t%s\n' % (tag, c['pid'], c['cidx'], rows, t0, ','.join('%s:%d' % e for e in ext) or '-', text(tag, lits, t0)))
        print('synthetic stmt files', len(cl))
    else:
        bad = 0; seen = set()
        for f in sorted(glob.glob(a + '/stmt-*.tsv')):
            r = open(f).read().rstrip('\n').split('\t'); tag = r[0]; seen.add(tag)
            rows, t0, ext = expected(tag, roots, cl)
            got_ext = [tuple([x.split(':')[0], int(x.split(':')[1])]) for x in r[5].split(',') if x and x != '-']
            ok = (r[1] == cl[tag]['pid'] and int(r[2]) == cl[tag]['cidx'] and int(r[3]) == rows and r[4] == t0 and sorted(got_ext) == sorted(ext))
            lits = [roots[e][1] for e in got_ext]
            ok = ok and r[6] == text(tag, lits, t0)
            if not ok: bad += 1; print('MISMATCH', tag, r[:6])
        miss = sorted(set(cl) - seen)
        print('checked', len(seen), 'of', len(cl), 'mismatches', bad, 'missing', len(miss), miss[:10])
        sys.exit(1 if bad or miss else 0)
