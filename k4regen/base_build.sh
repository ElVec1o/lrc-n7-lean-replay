#!/bin/bash
# compile the three modules every chunk module imports (Core, Fast, CCore; core Lean only, no Mathlib), one lean process each.  cwd = repo root
set -eo pipefail
OL=.lake/build/lib/lean
for M in LRSpectrumFull/Delta5/N7K4/Core LRSpectrumFull/Delta5/N7K4/Fast LRSpectrumFull/Delta5/N7K4S/CCore; do
  mkdir -p $OL/$(dirname $M)
  LEAN_PATH="$PWD/$OL" lean -R . -o $OL/$M.olean $M.lean < /dev/null
  echo "built $M"
done
