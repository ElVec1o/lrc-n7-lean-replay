#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# p3t_key.sh JOBSTRING LAYOUT : prints the state-cache tag of a replay-p3 tile job (2026-12-31).  The tag depends on the job name, the tile ids, the module layout and a hash of
# every input that determines the generated Lean modules (tile data, checker references, generator/checker sources, layout patches), but NOT on the run id:
# a later dispatch of the same tile(s) restores the state saved by an earlier one.  Output: p3t-<job>-<ids>-<hash12>
set -e
J="$1"; LAYOUT="$2"
N="${J%%:*}"; IDS="$(echo "${J#*:}" | tr ',' '_' | tr -c 'A-Za-z0-9_\n' '_' | cut -c1-60)"
H="$( { echo "$J|$LAYOUT"; cat data/p3/pieces.tsv data/p3/boxes_ci.tsv data/p3/l5_ext.txt rust/k6/src/*.rs rust/p3/src/*.rs scripts/ci/layout/* scripts/ci/gen_bridge_g8.py; } | sha256sum | cut -c1-12 )"
echo "p3t-${N}-${IDS}-${H}"
