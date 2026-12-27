#!/usr/bin/env python3
"""k5_ledgercheck.py USEDLINES ST5LEDGER... : every St(5) line the K = 5 final theorem uses (data/k5/usedlines.tsv: pattern, idx) must have a PASS row
(columns of replay-st5: line, pattern, ..., theorem, stmt_sha16, axioms, status) in one of the given ledgers with the SAME pattern and idx.  Exit 1 otherwise."""
import sys
need = [l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if l.strip()]
have = {}
for f in sys.argv[2:]:
    for l in open(f):
        t = l.rstrip('\n').split('\t')
        if len(t) >= 14 and t[0].isdigit() and t[13] == 'PASS': have[(t[1], int(t[0]))] = t[12]
miss = [(p, i) for p, i in ((n[0], int(n[1])) for n in need) if (p, i) not in have]
ax = sorted(set(have[(n[0], int(n[1]))] for n in need if (n[0], int(n[1])) in have))
print('used lines %d, with PASS ledger row %d, missing %d; axiom sets %s' % (len(need), len(need) - len(miss), len(miss), ax))
for m in miss[:20]: print('MISSING', m)
sys.exit(1 if miss else 0)
