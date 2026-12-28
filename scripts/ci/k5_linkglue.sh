#!/bin/bash
# usage: k5_linkglue.sh   (same inputs as k5_assemble.sh: out/base, out/gen, out/ol)
# 1. the K5 assemble (k5_assemble.sh, unchanged).  2. generate PinsPartDefs and LinkAll (scripts/ci/k5_linkgen.py; generated Lean is never stored in git) and compile them on top of Final.All.
# 3. non-vacuous axiom check of usedLines_covered, hK5_of_parts, caseKs5_of_parts (collectAxioms; the step FAILS when a theorem is missing, sorryAx or another axiom appears) and print, for each
# hypothesis of hK5_of_parts, the type hash and the hash of LP<k> (AXGLUE lines compared with the part ledgers by link_verify.py).
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
scripts/ci/k5_assemble.sh
F=LRSpectrumFull/Delta5/K5/Final; M=LRSpectrumFull.Delta5.K5.Final; mkdir -p out/link
python3 scripts/ci/k5_linkgen.py defs $F/PinsPartDefs.lean; python3 scripts/ci/k5_linkgen.py glue $F/LinkAll.lean
sha256sum $F/PinsPartDefs.lean $F/LinkAll.lean | tee out/link/glue-sha256.txt
if grep -l -w -E 'sorry|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe|partial|opaque|skipKernelTC' $F/PinsPartDefs.lean $F/LinkAll.lean; then echo "FORBIDDEN WORD"; exit 1; fi
printf '%s\n%s\n' $M.PinsPartDefs $M.LinkAll > out/list-linkglue.txt
scripts/ci/build.sh out/list-linkglue.txt k5-linkglue
cat > out/link/AxGlue.lean <<'LEAN'
import LRSpectrumFull.Delta5.K5.Final.LinkAll
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let ok : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in [`Delta5.K5.Final.usedLines_covered, `Delta5.K5.Final.usedLines_of_parts, `Delta5.K5.Final.hK5_of_parts, `Delta5.K5.Final.caseKs5_of_parts] do
    let ax ← liftCoreM (Lean.collectAxioms n)
    logInfo m!"AXGLUE thm {n} axioms={ax}"
    if ax.any (fun a => !ok.contains a) then throwError "AXGLUE FAIL {n}: {ax}"
  let ci ← liftCoreM (getConstInfo `Delta5.K5.Final.hK5_of_parts)
  let mut t := ci.type
  let mut i : Nat := 0
  while t.isForall do
    let dom := t.bindingDomain!
    let nm : Name := (`Delta5.K5.Final).str s!"LP{i}"
    let di ← liftCoreM (getConstInfo nm)
    logInfo m!"AXGLUE hyp {i} typehash={dom.hash} defhash={di.value!.hash}"
    t := t.bindingBody!
    i := i + 1
  logInfo m!"AXGLUE hypotheses {i}"
LEAN
LP="$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"
rc=0; LEAN_PATH="$PWD/.lake/build/lib/lean:$LP" "$LEAN" -R . out/link/AxGlue.lean < /dev/null > out/link/axglue.txt 2>&1 || rc=$?
cat out/link/axglue.txt
[ $rc = 0 ] || { echo "AXGLUE step failed"; exit 1; }
for n in usedLines_covered usedLines_of_parts hK5_of_parts caseKs5_of_parts; do grep -qE "AXGLUE thm Delta5.K5.Final.$n axioms=\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]\$" out/link/axglue.txt || { echo "no clean axiom line for $n"; exit 1; }; done
! grep -qE 'sorryAx|Unknown constant|error' out/link/axglue.txt || exit 1
test "$(grep -c 'AXGLUE hyp ' out/link/axglue.txt)" = "$(wc -l < data/k5/linkparts.tsv | tr -d ' ')"
echo "LINKGLUE PASS"
