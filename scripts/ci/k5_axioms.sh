#!/bin/bash
# usage: k5_axioms.sh TARGETS_FILE NAME : like axioms.sh, but the target modules are listed in a file (one per line).  FAILS on sorryAx or any axiom outside propext, Classical.choice, Quot.sound.
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; TF="$(realpath "$1")"; G="$2"
mkdir -p "$ROOT/out"; F="$ROOT/out/Axioms-$G.lean"
T=(); while IFS= read -r l; do [ -n "$l" ] && T+=("$l"); done < "$TF"
{
  for m in "${T[@]}"; do echo "import $m"; done
  echo "open Lean Elab Command in"
  echo "#eval show CommandElabM Unit from do"
  echo "  let env ← getEnv"
  printf '  let mods : List String := ['
  for m in "${T[@]}"; do printf '"%s", ' "$m"; done
  echo ']'
  cat <<'LEAN'
  let ok : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut nbad := 0
  let mut total := 0
  let mut seenAx : Array Name := #[]
  for ms in mods do
    let some idx := env.getModuleIdx? ms.toName | throwError "module not loaded: {ms}"
    let mut n := 0
    let mut bad : Array Name := #[]
    for c in env.header.moduleData[idx.toNat]!.constNames do
      if c.isInternal then continue
      let ax ← liftCoreM (Lean.collectAxioms c)
      n := n + 1
      for a in ax do
        unless seenAx.contains a do seenAx := seenAx.push a
        unless ok.contains a do bad := bad.push c
    total := total + n
    nbad := nbad + bad.size
    logInfo m!"AXSWEEP {ms}: {n} constants, offenders {bad}"
  logInfo m!"AXSWEEP TOTAL {total} constants, axioms reached {seenAx}, offenders {nbad}"
  if nbad > 0 then throwError "AXSWEEP FAIL: {nbad} offending constants"
LEAN
} > "$F"
LP="$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"
cd "$ROOT"
LEAN_PATH="$PWD/.lake/build/lib/lean:$LP" "$LEAN" -R . "out/Axioms-$G.lean" 2>&1 | tee "out/axioms-$G.txt"
test "${PIPESTATUS[0]}" = 0
grep -q "AXSWEEP TOTAL" "out/axioms-$G.txt"
! grep -q "sorryAx" "out/axioms-$G.txt"
echo "AXIOMS PASS $G"
