#!/bin/bash
# usage: st5_line.sh "I:J:K" [REGEN_LIST]   -- St(5) table lines (tblL5 indices) of one CI job.  Per line: obtain the certificate tree seed
# (stored data/st5/seeds/L<i>/{seed.bin,hdr.txt}, or regenerated with the engine n6c9d when absent or when i is in REGEN_LIST), expand it with n6gen,
# generate the Lean modules (st5gen), compile cells, g0.., final, top with ONE lean process each (anonymous-memory gate: kill at 14 GB), check the axioms of
# `Delta5.K6.Fast3.stL_line<i>` (only propext, Classical.choice, Quot.sound; sorryAx or anything else fails), write out/st5/L<i>/ledger.tsv.
# A job with several lines also compiles one module importing all their top modules (the per-line namespaces must not clash).
# Needs: rust/*/target/release/{st5gen,n6gen,n6c9d}, the compiled base (.lake/build/lib/lean/LRSpectrumFull incl. K6/Fast3/ST5Bridge, K5/Data/PF16DischSt), Mathlib cache.
set -o pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
LIST="$1"; REGEN=",$(echo "$2" | tr -d ' '),"
LIMKB=${LIMKB:-14000000}; GSZ=${GSZ:-40}
BIN=rust; ST5GEN=$BIN/st5gen/target/release/st5gen; N6GEN=$BIN/n6gen/target/release/n6gen; ENG=$BIN/n6c9d/target/release/n6c9d
export N9TABLE="$ROOT/data/st5/table_k5.txt"
LP="$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"; LIB=.lake/build/lib/lean
GEN=LRSpectrumFull/Delta5/K6/Fast3/GenST5; mkdir -p "$GEN" "$LIB/$GEN" out/st5
M4="4,1:0,2:0;4,1:0,3:0;4,2:0,3:0;4,1:0,2:0,3:0"; S4="4,1:0;4,2:0;4,3:0;4,4:0;4,5:0;4,6:0"
OPT="score=2 subs=0 wtry=8 pfix=1 pool=1 wtry2=8 kn=1 rmin=0"
LINKPART=${LINKPART:-}; STAGE=${STAGE:-all}; PART=${PART:-0}; NPARTS=${NPARTS:-1}   # STAGE: all | gen | part | final (split of one huge line over several jobs; gen/part/final exchange files through out/split)
FAILS=0; TOPS=""
compile() {   # compile MODULE-NAME (file in $GEN) ; sets WALL, PA, PH ; returns 0/1
  local m=$1 rel=$GEN/$1 S0=$(date +%s) pa=0 ph=0 a h pid
  LEAN_PATH="$PWD/$LIB:$LP" "$LEAN" -R . -o "$LIB/$rel.olean" -i "$LIB/$rel.ilean" "$rel.lean" < /dev/null > "$OUTD/$m.log" 2>&1 &
  pid=$!
  while kill -0 $pid 2>/dev/null; do
    a=$(awk '/^RssAnon:/{print $2}' /proc/$pid/status 2>/dev/null || echo 0); h=$(awk '/^VmHWM:/{print $2}' /proc/$pid/status 2>/dev/null || echo 0)
    [ "${a:-0}" -gt "$pa" ] && pa=$a; [ "${h:-0}" -gt "$ph" ] && ph=$h
    if [ "${a:-0}" -gt "$LIMKB" ]; then echo "FOOTPRINT GATE: $m anon ${a} kB > $LIMKB; killing lean"; kill -9 $pid; wait $pid; return 1; fi
    sleep 2
  done
  wait $pid || { echo "LEAN FAILED on $m"; tail -30 "$OUTD/$m.log"; return 1; }
  WALL=$(( $(date +%s) - S0 )); PA=$pa; PH=$ph; return 0
}
one_line() {   # one_line IDX : steps for one table line; every step `|| return 1`; results in globals
  local IDX=$1 SD ok try PAT TH g ng mods m
  OUTD=out/st5/L$IDX; rm -rf "$OUTD"; mkdir -p "$OUTD/sfb" "$OUTD/b"
  PAT=$(awk -F'\t' -v i=$IDX '$1==i{print $2}' data/st5/lines.tsv); [ -n "$PAT" ] || { echo "line $IDX not in data/st5/lines.tsv"; return 1; }
  if [ "$STAGE" = part ] || [ "$STAGE" = final ]; then
    tar xzf out/split/gen-$IDX.tgz -C . || return 1; SEEDSHA=$(cat $OUTD/seedsha.txt); NODES=$(cat $OUTD/nodes.txt); MODE=regen
  else
    SD=data/st5/seeds/L$IDX; MODE=stored
    if [ ! -f $SD/seed.bin ] || [[ "$REGEN" == *",$IDX,"* || "$REGEN" == *",all,"* ]]; then
      MODE=regen; SD=$OUTD/tree; ok=0
      for try in $(seq 1 20); do
        rm -rf $SD; "$ENG" n=5 D=9 wins=$PAT "il=$M4;$S4" icl=1023 id=LS_5_${PAT//,/_} $OPT cert=1 tree=$SD thr=1 nb=3000000 > $OUTD/engine.log 2>&1
        grep -q COMPLETE $OUTD/engine.log && [ -f $SD/seed.bin ] && { ok=1; break; }; sleep 5
      done
      [ $ok = 1 ] || { echo "ENGINE FAILED for line $IDX"; return 1; }
      grep COMPLETE $OUTD/engine.log | head -1
    fi
    SEEDSHA=$(sha256sum $SD/seed.bin | cut -c1-16); echo "line $IDX pattern $PAT mode=$MODE seed_sha16=$SEEDSHA"
    "$N6GEN" $SD gen=$OUTD/b > $OUTD/n6gen.log 2>&1 || { cat $OUTD/n6gen.log; return 1; }
    NODES=$(sed -n 's/.* leaves=\([0-9]*\).*/\1/p' $OUTD/n6gen.log | head -1); echo "bundle: $(tail -1 $OUTD/n6gen.log)"
    rm -f $GEN/ST5L${IDX}_*.lean
    "$ST5GEN" line $OUTD/b/seed.bin $OUTD/b/gcells.bin $GEN $OUTD/sfb $OUTD/sfb $IDX $PAT $GSZ || return 1
    rm -rf $OUTD/b
    if grep -l -w -E 'sorry|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe|partial|opaque|skipKernelTC' $GEN/ST5L${IDX}_*.lean; then echo "FORBIDDEN WORD in generated module"; return 1; fi
  fi
  if [ "$STAGE" = gen ]; then
    echo $SEEDSHA > $OUTD/seedsha.txt; echo $NODES > $OUTD/nodes.txt; mkdir -p out/split
    tar czf out/split/gen-$IDX.tgz $OUTD/sfb $GEN/ST5L${IDX}_*.lean $OUTD/seedsha.txt $OUTD/nodes.txt $OUTD/n6gen.log $OUTD/engine.log || return 1
    ls -l out/split/gen-$IDX.tgz; return 0
  fi
  mods="ST5L${IDX}_cells"; ng=$(ls $GEN/ST5L${IDX}_g*.lean | wc -l); for g in $(seq 0 $((ng-1))); do mods="$mods ST5L${IDX}_g$g"; done; mods="$mods ST5L${IDX}_final ST5L${IDX}_top"
  if [ "$STAGE" = part ]; then   # contiguous block of groups; part 0 also compiles the cells module (every part needs it as an import, but only part 0 ships it)
    lo=$((PART*ng/NPARTS)); hi=$(((PART+1)*ng/NPARTS)); mods="ST5L${IDX}_cells"; for g in $(seq $lo $((hi-1))); do mods="$mods ST5L${IDX}_g$g"; done
  elif [ "$STAGE" = final ]; then
    mkdir -p "$LIB"; for t in out/split/parts-$IDX-*.tgz; do tar xzf $t -C . || return 1; done
    mods="ST5L${IDX}_final ST5L${IDX}_top"
  fi
  : > $OUTD/modules.tsv
  for m in $mods; do
    compile $m || return 1
    NM=$((NM+1)); LW=$((LW+WALL)); [ $PA -gt $PEAKA ] && PEAKA=$PA; [ $PH -gt $PEAKH ] && PEAKH=$PH
    printf '%s\t%s\t%s\t%s\t%s\n' "$m" "$(sha256sum $GEN/$m.lean | cut -d' ' -f1)" "$WALL" "$((PA/1024))" "$((PH/1024))" >> $OUTD/modules.tsv
    echo "ok $m wall=${WALL}s anon=$((PA/1024))MB"
  done
  if [ "$STAGE" = part ]; then
    mkdir -p out/split; L2=$( { for m in $mods; do [ $m = ST5L${IDX}_cells ] && [ $PART != 0 ] && continue; ls $LIB/$GEN/$m.olean $LIB/$GEN/$m.ilean; done; } )
    tar czf out/split/parts-$IDX-$PART.tgz $L2 || return 1; ls -l out/split/parts-$IDX-$PART.tgz; return 0
  fi
  TH=Delta5.K6.Fast3.stL_line$IDX
  cat > $OUTD/AxFinal.lean <<LEAN
import LRSpectrumFull.Delta5.K6.Fast3.GenST5.ST5L${IDX}_top
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let n : Name := \`$TH
  let ax ← liftCoreM (Lean.collectAxioms n)
  let ok : List Name := [\`propext, \`Classical.choice, \`Quot.sound]
  logInfo m!"AXFINAL {n}: {ax}"
  if ax.any (fun a => !ok.contains a) then throwError "AXFINAL FAIL {n}: {ax}"
LEAN
  LEAN_PATH="$PWD/$LIB:$LP" "$LEAN" -R . $OUTD/AxFinal.lean < /dev/null > $OUTD/axfinal.txt 2>&1; local rc=$?; cat $OUTD/axfinal.txt
  [ $rc = 0 ] || return 1
  grep -q 'AXFINAL Delta5' $OUTD/axfinal.txt || return 1
  ! grep -q sorryAx $OUTD/axfinal.txt || return 1
  AXL=$(grep 'AXFINAL Delta5' $OUTD/axfinal.txt | sed 's/.*: //' | head -1)
  STMT=$(grep -A1 "^theorem stL_line$IDX " $GEN/ST5L${IDX}_top.lean | sha256sum | cut -c1-16)
  return 0
}
for IDX in ${LIST//:/ }; do
  T0=$(date +%s); STATUS=FAIL; LW=0; PEAKA=0; PEAKH=0; NM=0; AXL=-; STMT=-; NODES=-; MODE=stored; SEEDSHA=-; OUTD=out/st5/L$IDX
  PAT=$(awk -F'\t' -v i=$IDX '$1==i{print $2}' data/st5/lines.tsv)
  one_line $IDX; rc=$?
  [ $rc = 0 ] && STATUS=PASS
  TW=$(( $(date +%s) - T0 ))
  printf 'line\tpattern\tnodes\tmode\tseed_sha16\tmodules\ttotal_wall_s\tlean_wall_s\tpeak_anon_gb\tpeak_hwm_gb\ttheorem\tstmt_sha16\taxioms\tstatus\n' > $OUTD/ledger.tsv
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$IDX" "$PAT" "$NODES" "$MODE" "$SEEDSHA" "$NM" "$TW" "$LW" "$(awk -v k=$PEAKA 'BEGIN{printf "%.2f", k/1048576}')" "$(awk -v k=$PEAKH 'BEGIN{printf "%.2f", k/1048576}')" "Delta5.K6.Fast3.stL_line$IDX" "$STMT" "$AXL" "$STATUS" >> $OUTD/ledger.tsv
  sha256sum $GEN/ST5L${IDX}_*.lean > $OUTD/generated.sha256 2>/dev/null
  tail -1 $OUTD/ledger.tsv
  if [ "$STATUS" = PASS ]; then TOPS="$TOPS ST5L${IDX}_top"; else FAILS=$((FAILS+1)); fi
  rm -f $OUTD/sfb/*.sfb   # regenerated from the seed on demand; the generated .lean files are hashed above
done
# pair import test: all top modules of this job in one module (distinct namespaces must not clash)
set -- $(echo $TOPS | tr ' ' '\n' | sort -u)
if [ $# -ge 2 ]; then
  P=Pair_$(echo "$LIST" | tr ':' '_' | cut -c1-60); { for t in "$@"; do echo "import LRSpectrumFull.Delta5.K6.Fast3.GenST5.$t"; done; echo; echo "#print axioms Delta5.K6.Fast3.stL_line$(echo $1 | sed 's/ST5L\([0-9]*\)_top/\1/')"; } > $GEN/$P.lean
  OUTD=out/st5; if compile $P; then echo "PAIR IMPORT PASS $P ($# lines, wall ${WALL}s)" | tee out/st5/pair-$P.txt; else echo "PAIR IMPORT FAIL $P" | tee out/st5/pair-$P.txt; FAILS=$((FAILS+1)); fi
fi
# tiered kernel link (LINKPART=k): `partOk<k> : forall l in LP<k>, StD 9 4 l` proved from the compiled theorems stL_line<idx> of THIS job (scripts/ci/k5_linkgen.py part), axioms checked non-vacuously
if [ -n "$LINKPART" ] && [ "$STAGE" != gen ] && [ "$STAGE" != part ]; then
  K=$LINKPART; LM=PinsLinkP$K; LD=out/link; mkdir -p $LD; OUTD=$LD; LST=FAIL; TH=-; DH=-; AXK=-
  IDS=$(python3 scripts/ci/k5_linkgen.py ids $K)
  if [ "$(echo $IDS | tr ':' '\n' | sort -n | tr '\n' ' ')" != "$(echo $LIST | tr ':' '\n' | sort -n | tr '\n' ' ')" ]; then echo "LINK PART $K lines $IDS differ from the job lines $LIST"; FAILS=$((FAILS+1))
  elif [ $FAILS != 0 ]; then echo "LINK PART $K skipped: $FAILS line failures"
  else
    python3 scripts/ci/k5_linkgen.py defs $LD/PinsPartDefs.regen.lean && python3 scripts/ci/k5_linkgen.py part $K $GEN/$LM.lean || FAILS=$((FAILS+1))
    DSHA=$(sha256sum $LD/PinsPartDefs.regen.lean | cut -d' ' -f1); PSHA=$(sha256sum $GEN/$LM.lean | cut -d' ' -f1)
    if grep -l -w -E 'sorry|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe|partial|opaque|skipKernelTC' $GEN/$LM.lean; then echo "FORBIDDEN WORD in $LM"; FAILS=$((FAILS+1)); fi
    if [ $FAILS = 0 ] && compile $LM; then
      cat > $LD/AxLink.lean <<LEAN
import LRSpectrumFull.Delta5.K6.Fast3.GenST5.$LM
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let n : Name := \`Delta5.K5.Final.partOk$K
  let d : Name := \`Delta5.K5.Final.LP$K
  let ax ← liftCoreM (Lean.collectAxioms n)
  let ci ← liftCoreM (getConstInfo n)
  let di ← liftCoreM (getConstInfo d)
  let ok : List Name := [\`propext, \`Classical.choice, \`Quot.sound]
  logInfo m!"AXLINK {n} typehash={ci.type.hash} defhash={di.value!.hash} axioms={ax}"
  if ax.any (fun a => !ok.contains a) then throwError "AXLINK FAIL {n}: {ax}"
LEAN
      LEAN_PATH="$PWD/$LIB:$LP" "$LEAN" -R . $LD/AxLink.lean < /dev/null > $LD/axlink.txt 2>&1; rc=$?; cat $LD/axlink.txt
      if [ $rc = 0 ] && grep -q "AXLINK Delta5.K5.Final.partOk$K " $LD/axlink.txt && ! grep -qE 'sorryAx|Unknown constant|error' $LD/axlink.txt; then
        LST=PASS; TH=$(sed -n 's/.*typehash=\([0-9]*\) .*/\1/p' $LD/axlink.txt | head -1); DH=$(sed -n 's/.*defhash=\([0-9]*\) .*/\1/p' $LD/axlink.txt | head -1); AXK=$(sed -n 's/.*axioms=//p' $LD/axlink.txt | head -1)
      else FAILS=$((FAILS+1)); fi
    else FAILS=$((FAILS+1)); fi
    printf 'part\tlines\tdefs_sha256\tpartial_sha256\ttypehash\tdefhash\taxioms\tstatus\n%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$K" "$IDS" "$DSHA" "$PSHA" "$TH" "$DH" "$AXK" "$LST" > $LD/link-p$K.tsv
    cat $LD/link-p$K.tsv
  fi
fi
echo "JOB DONE lines=$LIST failures=$FAILS"
[ $FAILS = 0 ]
