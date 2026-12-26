#!/bin/bash
# usage: k6_piece.sh CELL/ID   (e.g. c1_8/z1p0_b0)  -- one K6 P1 piece: regenerate the certificate stream (hk6v) from the stored .res line,
# convert it to Lean chunk modules (k6conv2), compile every generated module with ONE lean process at a time (footprint gate: kill when the anonymous
# resident memory of lean exceeds 12 GB), check the axioms of the final theorem.  Needs: k6 tools in rust/k6/target/release, the compiled base
# (.lake/build/lib/lean/LRSpectrumFull) and the Mathlib cache.  Writes out/k6/<name>/ (logs, ledger line).  Exit code != 0 on ANY failure.
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
P="$1"; cell=${P%/*}; id=${P#*/}; name=${cell}_${id}; pfx=P1_${name}
RES=data/k6/p1/$P.res; BIN=rust/k6/target/release
OUT=out/k6/$name; GEN=$OUT/gen; mkdir -p "$OUT" ; rm -rf "$GEN"
LIMKB=${LIMKB:-12582912}
T0=$(date +%s)
line=$(cat "$RES")
piece=$(echo "$line" | sed 's/.*piece=\([^ ]*\).*/\1/'); band=$(echo "$line" | sed 's/.*band=\([^ ]*\).*/\1/')
z1lo=${piece%,*}; z1hi=${piece#*,}; b0=${band%,*}; b1=${band#*,}
z2=$(echo "$line" | sed 's/.* z2=\[\([^]]*\)\].*/\1/'); z2lo=${z2%,*}; z2hi=${z2#*,}
[ "$b1" = inf ] && R3="" || R3=$b1
# certificate token counts recorded in the .res line (exact checker output of the original run) must add up; X, P, Q must be 0
exp=$(echo "$line" | tr ' ' '\n' | awk -F= '$1~/^(S|U|G|E|C|R|P|Q|X|F|B|M|N|V|T)$/{s+=$2; if($1~/^(X|P|Q)$/ && $2!=0) bad=1} END{print s+0, bad+0}')
expn=${exp% *}; [ "${exp#* }" = 0 ] || { echo "RES line has X/P/Q leaves: $line"; exit 2; }
echo "piece $P  z1=[$z1lo,$z1hi] z2=[$z2lo,$z2hi] c0=$b0 root3='$R3'  expected nodes=$expn"
env THB=0.5 THG=0.5 FRULE=new TN=1 M2V=0.0625 M2S=32 Z1LO=$z1lo Z1HI=$z1hi Z2LO=$z2lo Z2HI=$z2hi C0=$b0 ROOT3=$R3 M1=1 M1X=1 MF=1 YFIRST=0.125 MAXWORK=1000000000 \
  "$BIN/hk6v" data/k6/l5_ext.txt 2> "$OUT/hk6v.err" | "$BIN/k6conv2" "$GEN" "$pfx" 100 20000 2> "$OUT/k6conv2.err"
S="$GEN/${pfx}_summary.txt"
nodes=$(sed -n 's/.*nodes_total \([0-9]*\) .*/\1/p' "$S" | head -1)
[ "$nodes" = "$expn" ] || { echo "NODE COUNT MISMATCH: converter $nodes, .res line $expn"; cat "$S"; exit 3; }
grep -q 'root_full true' "$S" || { echo "root chunk not full"; cat "$S"; exit 3; }
grep -q 'hypothesis_holes 0' "$S" || { echo "hypothesis holes"; cat "$S"; exit 3; }
grep -q 'unsupported_leaf_kinds {}' "$S" || { echo "unsupported leaves"; cat "$S"; exit 3; }
grep -q 'conditional 0' "$S" || { echo "conditional chunks"; cat "$S"; exit 3; }
root=$(sed -n 's/^root_chunk \([0-9]*\) .*/\1/p' "$S")
D=LRSpectrumFull/Delta5/K6/Fast3/Gen5; mkdir -p "$D"
cp "$GEN"/${pfx}_*.lean "$D"/
# modules in dependency order: numeric chunk files, then final
mods=$(for f in "$D"/${pfx}_[0-9]*.lean; do b=$(basename "$f" .lean); echo "${b##*_} $b"; done | sort -n | awk '{print $2}')
mods="$mods ${pfx}_final"
nm=$(echo $mods | wc -w)
# source scan of the generated files (comments/strings are not an issue here; plain word search)
if grep -l -w -E 'sorry|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe|partial|opaque' "$D"/${pfx}_*.lean; then echo "FORBIDDEN WORD in generated module"; exit 4; fi
LP="$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"; LIB=.lake/build/lib/lean
mkdir -p "$LIB/LRSpectrumFull/Delta5/K6/Fast3/Gen5"
: > "$OUT/modules.tsv"; PEAKANON=0; PEAKHWM=0; LW=0
for m in $mods; do
  rel=LRSpectrumFull/Delta5/K6/Fast3/Gen5/$m
  S0=$(date +%s)
  LEAN_PATH="$PWD/$LIB:$LP" "$LEAN" -R . -o "$LIB/$rel.olean" -i "$LIB/$rel.ilean" "$rel.lean" < /dev/null > "$OUT/$m.log" 2>&1 &
  pid=$!; pa=0; ph=0
  while kill -0 $pid 2>/dev/null; do
    a=$(awk '/^RssAnon:/{print $2}' /proc/$pid/status 2>/dev/null || echo 0); h=$(awk '/^VmHWM:/{print $2}' /proc/$pid/status 2>/dev/null || echo 0)
    [ "${a:-0}" -gt "$pa" ] && pa=$a; [ "${h:-0}" -gt "$ph" ] && ph=$h
    if [ "${a:-0}" -gt "$LIMKB" ]; then echo "FOOTPRINT GATE: $m anon ${a} kB > $LIMKB; killing lean"; kill -9 $pid; wait $pid || true; echo "GATE KILL $m" >> "$OUT/modules.tsv"; exit 5; fi
    sleep 2
  done
  wait $pid || { echo "LEAN FAILED on $m"; tail -30 "$OUT/$m.log"; exit 6; }
  w=$(( $(date +%s) - S0 )); LW=$((LW+w)); [ $pa -gt $PEAKANON ] && PEAKANON=$pa; [ $ph -gt $PEAKHWM ] && PEAKHWM=$ph
  printf '%s\t%s\t%s\t%s\t%s\n' "$m" "$(sha256sum "$D/$m.lean" | cut -d' ' -f1)" "$w" "$((pa/1024))" "$((ph/1024))" >> "$OUT/modules.tsv"
  echo "ok $m wall=${w}s anon=$((pa/1024))MB hwm=$((ph/1024))MB"
done
# axioms of the final theorem (and nothing else may be reachable)
fin=$(sed -n 's/^theorem \(final_[0-9]*\) .*/\1/p' "$D/${pfx}_final.lean" | head -1)
[ "$fin" = "final_$root" ] || { echo "final theorem name $fin does not match root chunk $root"; exit 7; }
stmt=$(grep -m1 "^theorem $fin " "$D/${pfx}_final.lean" | sha256sum | cut -c1-16)
AX="$OUT/AxFinal.lean"
cat > "$AX" <<LEAN
import LRSpectrumFull.Delta5.K6.Fast3.Gen5.${pfx}_final
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let n : Name := \`Delta5.K6.Fast3.Gen5.${pfx}.${fin}
  let ax ← liftCoreM (Lean.collectAxioms n)
  let ok : List Name := [\`propext, \`Classical.choice, \`Quot.sound]
  logInfo m!"AXFINAL {n}: {ax}"
  if ax.any (fun a => !ok.contains a) then throwError "AXFINAL FAIL {n}: {ax}"
LEAN
LEAN_PATH="$PWD/$LIB:$LP" "$LEAN" -R . "$AX" < /dev/null 2>&1 | tee "$OUT/axfinal.txt"
test "${PIPESTATUS[0]}" = 0
grep -q 'AXFINAL Delta5' "$OUT/axfinal.txt"; ! grep -q sorryAx "$OUT/axfinal.txt"
axl=$(grep 'AXFINAL Delta5' "$OUT/axfinal.txt" | sed 's/.*: //' | head -1)
TW=$(( $(date +%s) - T0 ))
printf 'piece\tnodes\tmodules\ttotal_wall_s\tlean_wall_s\tpeak_anon_mb\tpeak_hwm_mb\tfinal_theorem\tstmt_sha16\taxioms\tstatus\n' > "$OUT/ledger.tsv"
printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\tPASS\n' "$P" "$nodes" "$nm" "$TW" "$LW" "$((PEAKANON/1024))" "$((PEAKHWM/1024))" "$fin" "$stmt" "$axl" >> "$OUT/ledger.tsv"
cp "$S" "$OUT/summary.txt"; cp "$GEN"/${pfx}_manifest.tsv "$OUT/" 2>/dev/null || true
sha256sum "$D"/${pfx}_*.lean > "$OUT/generated.sha256"
echo "PIECE PASS $P nodes=$nodes modules=$nm lean_wall=${LW}s total=${TW}s peak_anon=$((PEAKANON/1024))MB axioms=$axl"
