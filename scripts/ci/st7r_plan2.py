#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""st7r_plan2.py SEL : matrix of the St7R recipe pre-test (replay-st7r-recipe.yml).  SEL = all | comma list of cell names.
Cell = (item, workers, splitn, termpf, noprof, neg).  base = the pilot recipe at 3 workers (SPLIT 40, `by simp`, profiler on); fast = 4 workers, SPLIT 200, term proof, profiler off.
The conversion-overlap component (e) is not implementable inside one item (the chunk modules import the complete dictionary module), see ST7R_RECIPE/REPORT.md."""
import json, sys
IT = {'adc8': 'adc8c48c3215215c', 'd591': 'd591c2e236243098', 'p252': '252047b7d36a8341', 'a945': 'a945cbe579e1b3ef'}
def c(name, it, w, sp, tp, npf, neg=0, rd='dict'): return {'name': name, 'id': IT[it], 'w': w, 'sp': sp, 'tp': tp, 'np': npf, 'neg': neg, 'rd': rd}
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
sel = sys.argv[1] if len(sys.argv) > 1 else 'all'
js = J if sel == 'all' else [j for j in J + RV if j['name'] in sel.split(',')]
assert js, 'no job selected'
print('jobs=' + json.dumps(js, separators=(',', ':')))
print('n=%d' % len(js))
