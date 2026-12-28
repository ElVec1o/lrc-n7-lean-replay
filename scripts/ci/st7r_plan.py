#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""st7r_plan.py SEL : matrix of the St7R replay pilot (replay-st7r-pilot.yml).  SEL = all | comma list of job names."""
import json, sys
J = [
    {'name': 'adc8', 'id': 'adc8c48c3215215c', 'w': 1, 'neg': 0},
    {'name': 'd591', 'id': 'd591c2e236243098', 'w': 1, 'neg': 0},
    {'name': 'p252', 'id': '252047b7d36a8341', 'w': 1, 'neg': 0},
    {'name': 'a945', 'id': 'a945cbe579e1b3ef', 'w': 1, 'neg': 0},
    {'name': 'a945w3', 'id': 'a945cbe579e1b3ef', 'w': 3, 'neg': 0},
    {'name': 'adc8neg', 'id': 'adc8c48c3215215c', 'w': 1, 'neg': 1},
]
sel = sys.argv[1] if len(sys.argv) > 1 else 'all'
js = J if sel == 'all' else [j for j in J if j['name'] in sel.split(',')]
assert js, 'no job selected'
print('jobs=' + json.dumps(js, separators=(',', ':')))
print('n=%d' % len(js))
