#!/usr/bin/env python3 -I
"""p3_split.py PARENT Z1LO Z1HI Z2LO Z2HI : prints two children "ID Z1LO Z1HI Z2LO Z2HI" (ids PARENTa, PARENTb), z1 halves at the exact rational midpoint
(same rule as the local lanes, P3_TILER/lanes/split.py)."""
import sys
from fractions import Fraction as F
p, a, b, c, d = sys.argv[1:6]; A = F(a); B = F(b); M = (A + B) / 2
s = lambda x: str(x.numerator) if x.denominator == 1 else '%d/%d' % (x.numerator, x.denominator)
print('%sa %s %s %s %s' % (p, a, s(M), c, d)); print('%sb %s %s %s %s' % (p, s(M), b, c, d))
