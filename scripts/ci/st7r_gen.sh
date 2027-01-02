#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# st7r_gen.sh ID OUTDIR [ENGINE] : regenerate the certificate piece of ONE St7R item with the exact engine (cert mode, stream), in the directory layout that st7r_job2.sh reads (SRCDIR).
#   input : data/st7r/items/<ID>.item  (unpacked from data/st7r/items.tar.xz by st7r_prod_job.sh), data/st7r/hdr.txt
#   output: OUTDIR/{items,pieces,done.log,queue.log,seed.done,hdr.txt}; OUTDIR/gen.txt = one line  id nodes leaves status bad unres cert_fail unproved piece_bytes piece_sha16 children engine_wall_s
# Engine command = K7_CLOSE/runitem4.sh (the command that produced the counted pieces): n=7 D=9, 13 windows, w2max 59/5, 7 cluster lists, cert=1, qb=1e6, thr=1, stop=0.
# Exit 0 only if the item finished with status done (leaf) or split and bad = unres = 0 (as K7_CLOSE/runitem4.sh; cert_fail and unproved are informational exact-fallback counters: 318 of 1,012 K7_CLOSE items have cert_fail>0 and all PASS).  An item with UNRES cells needs the resfix engine (eng_dump3) and the K2 path: exit 3.
set -uo pipefail
ID="$1"; D="$2"; ENG="${3:-rust/n6c9d/target/release/n6c9d}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
# REUSE_PIPE: ENGINE_REUSE=1 with FALLBACK: if the reuse attempt is not clean (engine error, status/bad/unres, or the applied run does not reproduce the DP node count; seen 2027-01-02 on 671ebee5: 2 bad cells, 295 cert_fail) the SAME item is regenerated with the production engine
#   (deterministic, digest rules as before); the reason is kept in OUTDIR/reuse_fallback.txt and column 15 of gen.txt (0/1).  REUSE_FALLBACK=0 disables it (the failure is then returned).
if [ "${ENGINE_REUSE:-0}" = 1 ] && [ "${REUSE_INNER:-0}" != 1 ]; then
  FT0=$(date +%s); ENGINE_REUSE=1 REUSE_INNER=1 bash "$0" "$@"; rc0=$?
  if [ "$rc0" = 0 ] || [ "${REUSE_FALLBACK:-1}" != 1 ]; then exit $rc0; fi
  WASTED=$(( $(date +%s) - FT0 )); echo "REUSE FALLBACK: reuse attempt rc=$rc0 for $ID after ${WASTED}s, regenerating with the production engine"
  FB="$D.reusefail"; rm -rf "$FB"; mv "$D" "$FB" 2>/dev/null
  ENGINE_REUSE=0 bash "$0" "$@"; rc=$?
  if [ -f "$D/gen.txt" ]; then   # gen.txt columns 13..16: engine mode (prod), dp wall (0), reuse_fallback (1), wall wasted on the failed reuse attempt
    { echo "reuse attempt rc $rc0, wasted ${WASTED}s"; tail -n 2 "$FB/dp.err" "$FB/engine.err" 2>/dev/null | cut -c1-300; cat "$FB/done.log" 2>/dev/null; } > "$D/reuse_fallback.txt"
    awk -F'\t' -v OFS='\t' -v w="$WASTED" '{$15=1; $16=w; print}' "$D/gen.txt" > "$D/gen.txt.new" && mv "$D/gen.txt.new" "$D/gen.txt"
  fi
  rm -rf "$FB/pieces" "$FB/dp/pieces"; exit $rc
fi
mkdir -p "$D/items" "$D/pieces"
cp data/st7r/hdr.txt "$D/hdr.txt"; echo 1 > "$D/seed.done"; cp "data/st7r/items/$ID.item" "$D/items/"; echo "$ID" > "$D/queue.log"; : > "$D/done.log"
M4="4,1:0,2:0;4,1:0,3:0;4,2:0,3:0;4,1:0,2:0,3:0"; P5="5,1:0,2:0,3:0,5:0;5,1:0,2:0,4:0,5:0;5,2:0,3:0,4:0,5:0"
OPT="score=2 subs=0 wtry=8 pfix=1 pool=1 wtry2=8 kn=1 rmin=0"
S7=1:0,2:0,3:0,4:0,5:-2,6:-4,1:1,2:1,3:1,2:-1,3:-1,4:-1,7:-6
t0=$(date +%s); DPW=0; EMODE=prod
REUSE_ARGS=""
if [ "${ENGINE_REUSE:-0}" = 1 ]; then   # REUSE_PIPE: witness-reuse tree (CUTTREE scheme 2).  Pass 1 = DP measure run (no certificate, r1=14 nocut=1: every production node with >= 2 nodes below it is shadow-run with the witnesses its own subtree used,
  # bottom-up DP keeps the smaller tree), awk turns the DPIN/DPNODE lines into the decision file (node key = FNV of the LP centre bits, deterministic), pass 2 = the normal cert-mode run with r1=15 dec=FILE.  Same grammar, same item statement.
  EMODE=reuse; DP="$D/dp"; mkdir -p "$DP/items" "$DP/pieces"; cp "$D/hdr.txt" "$DP/hdr.txt"; echo 1 > "$DP/seed.done"; cp "$D/items/$ID.item" "$DP/items/"; echo "$ID" > "$DP/queue.log"; : > "$DP/done.log"
  "$ENG" n=7 D=9 wins=$S7 w2max=59/5 "il=$P5;$M4" icl=127 id=B $OPT out="$DP" thr=1 stop=0 cert=0 nostream=1 qb=1000000 wall=1e12 r1=14 r1rs=1000 famw2=64 dmax=64 nocut=1 > "$D/dp.out" 2> "$D/dp.err"
  rc=$?; [ "$rc" = 0 ] || { echo "ENGINE(reuse DP pass) rc=$rc for $ID"; tail -3 "$D/dp.err"; exit 2; }
  awk '/^DPIN/{sp++; key[sp]=$2; n[sp]=0; next}
       /^DPNODE/{d=""; for(i=2;i<=NF;i++){split($i,a,"="); v[a[1]]=a[2]}
         k1=(("keep1" in v)? v["keep1"] : v["keep"]); r2=((("r2") in v)? v["r2"]+0 : 0); r2ok=((("r2ok") in v)? v["r2ok"]+0 : 0)
         if (v["key"]!=key[sp]) {print "DPNODE key mismatch" > "/dev/stderr"; exit 3}
         if (r2ok && r2 < k1) { n[sp]=0; out[sp,++n[sp]]=v["key"] " S"; cnt=1 } else { cnt=n[sp] }
         sp--; if (sp>0) { for(j=1;j<=cnt;j++){ out[sp,++n[sp]]=out[sp+1,j] } } else { for(j=1;j<=cnt;j++) print out[1,j] > "'"$D"'/reuse.dec" }
         delete v; next}' "$D/dp.out" || { echo "reuse DP awk failed"; exit 2; }
  [ -f "$D/reuse.dec" ] || : > "$D/reuse.dec"
  DPW=$(( $(date +%s) - t0 )); REUSE_ARGS="r1=15 famw2=64 dec=$D/reuse.dec"
fi
"$ENG" n=7 D=9 wins=$S7 w2max=59/5 "il=$P5;$M4" icl=127 id=B $OPT out="$D" thr=1 stop=0 cert=1 qb=1000000 wall=1e12 $REUSE_ARGS > "$D/engine.out" 2> "$D/engine.err"
rc=$?; t1=$(date +%s)
[ "$rc" = 0 ] || { echo "ENGINE rc=$rc for $ID"; tail -3 "$D/engine.err"; exit 2; }
L=$(awk -v id="$ID" '$1==id' "$D/done.log" | head -1)
[ -n "$L" ] || { echo "ENGINE: no done.log row for $ID"; exit 2; }
PB=$(wc -c < "$D/pieces/$ID.bin" 2>/dev/null || echo 0); if command -v sha256sum >/dev/null; then PS=$(sha256sum "$D/pieces/$ID.bin" | cut -c1-16); else PS=$(shasum -a 256 "$D/pieces/$ID.bin" | cut -c1-16); fi
if [ "$EMODE" = reuse ]; then   # the applied run must reproduce the DP node count exactly (CUTTREE: deterministic on every item tested); prod count recorded for the ledger
  B1=$(sed -n 's/^DPTOTAL .*best1=\([0-9]*\).*/\1/p' "$D/dp.out" | tail -1); PN=$(sed -n 's/^DPTOTAL prod=\([0-9]*\).*/\1/p' "$D/dp.out" | tail -1); NN=$(echo "$L" | awk '{print $3}')
  # the applied run may differ from the f64 DP prediction by a few nodes (exact-arithmetic fallbacks: 671ebee5 2339 against 2341); soundness is not at stake (converter round trip, KC2 reference check, Lean kernel).  Require: within 5 nodes or 0.1% of the DP count, and fewer nodes than production.
  [ -n "$B1" ] && [ -n "$PN" ] && [ "$NN" -lt "$PN" ] && [ "$(( NN > B1 ? NN - B1 : B1 - NN ))" -le "$(( B1 / 1000 > 5 ? B1 / 1000 : 5 ))" ] || { echo "REUSE: applied run has $NN nodes, DP predicted ${B1:-none}, production ${PN:-none}"; exit 2; }
  echo "REUSE prod_nodes $PN reuse_nodes $NN ratio $(awk -v a="$PN" -v b="$NN" 'BEGIN{printf "%.3f", a/b}') dp_wall_s $DPW" > "$D/reuse.txt"; cat "$D/reuse.txt"
fi
echo "$L" | awk -v pb="$PB" -v ps="$PS" -v w="$((t1-t0))" -v em="$EMODE" -v dpw="$DPW" '{printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t0\t0\n", $1,$3,$4,$2,$10,$11,$8,$9,pb,ps,$16,w,em,dpw}' > "$D/gen.txt"
cat "$D/gen.txt"
echo "$L" | awk '{ if ($2!="done" && $2!="split") exit 2; if ($10!=0) exit 2; if ($11!=0) exit 3; exit 0 }'; rc=$?
[ "$rc" = 0 ] || { echo "ENGINE RESULT NOT CLEAN for $ID (status/bad/unres): $L"; exit $rc; }
# compare with the counted f64 node number (exact and f64 counts may differ by a few nodes on large leaves): warn only
echo "GEN OK $ID"
