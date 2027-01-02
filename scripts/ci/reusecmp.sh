#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# reusecmp.sh ITEM [ARMS] : REUSE_PIPE comparison of the witness-reuse engine mode (ENGINE_REUSE=1) on top of the RD and KC2 readers, ONE runner, arms one after the other (everything generated is deleted between arms).
#   arms: rd = production engine + RD reader (control), rr = reuse engine + RD, kc = production engine + KC2, rk = reuse engine + KC2, rd2 = the control repeated at the end.  Default order: the four test arms in a pseudo-random order
#   (seeded by SEED, default 7, awk srand) followed by rd2.  Every arm = gen step (scripts/ci/st7r_gen.sh, timed: the engine-run cost of the mode) + st7r_job2.sh (fused conversion, maxnodes 200, 3 lean workers, 40 chunks per module, profiler on, KC2CHECK=1 on kc2 arms).
# Then negative controls on adc8 (reuse + kc2, reuse + rd).  Per arm: out/reusecmp/<arm>/{result.tsv stages.tsv axioms.txt hashes.txt decl.txt conv.log mkmod.txt build.log ledger.tsv peak.txt wall_<arm>.txt gen.txt reuse.txt job.log}.  Summary: reusecmp_report.py.
set -uo pipefail
ID="$1"; ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"; D=out/reusecmp; mkdir -p "$D"; T="${ID:0:8}"
if [ -n "${2:-}" ]; then ARMS="$2"; else ARMS="$(printf 'rd\nrr\nkc\nrk\n' | awk -v s="${SEED:-7}" 'BEGIN{srand(s)} {print rand() "\t" $0}' | sort -n | cut -f2 | tr '\n' ' ') rd2"; fi
export FUSED=1 MAXN=200 SPLITN=40 STMTREF=data/st7r/stmtref.tsv
ENGINE=rust/n6c9d/target/release/n6c9d
sample() { local f="$1"; local pk=0 mn=99999999
  trap 'echo "peak_used_mb $((pk/1024)) min_avail_mb $((mn/1024))" > "$f"; exit 0' TERM
  while true; do read tot av < <(awk '/MemTotal/{t=$2} /MemAvailable/{a=$2} END{print t, a}' /proc/meminfo); u=$((tot-av)); [ "$u" -gt "$pk" ] && pk=$u; [ "$av" -lt "$mn" ] && mn=$av; sleep 2; done; }
wipe() { rm -rf RHE RHDict .lake/build/lib/lean/RHE .lake/build/lib/lean/RHDict out/logs/RHE.* out/time-RHE.* out/time-RHDict.* out/ledger-st7r-*.tsv out/peak-st7r-*.txt out/st7r out/gen; mkdir -p RHE RHDict; }
ok=1; tar xJf data/st7r/items.tar.xz -C data/st7r/ 2>/dev/null; [ -f "data/st7r/items/$ID.item" ] || { echo "item $ID missing"; exit 2; }
echo "ARMS $ARMS"
for arm in $ARMS; do
  case "$arm" in rd|rd2) R=rd; CK=0; EM=0;; rr) R=rd; CK=0; EM=1;; kc) R=kc2; CK=1; EM=0;; rk) R=kc2; CK=1; EM=1;; *) echo "bad arm $arm"; exit 2;; esac
  wipe
  echo "##### ARM $arm reader $R engine_reuse $EM kc2check $CK item $ID start $(date -u +%T) load $(cut -d' ' -f1-3 /proc/loadavg) host $(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//')"
  sample "$D/mem_$arm.txt" & sp=$!
  t0=$(date +%s.%N)
  ENGINE_REUSE="$EM" bash scripts/ci/st7r_gen.sh "$ID" "out/gen/$ID" "$ENGINE" > "$D/gen_$arm.log" 2>&1; g=$?
  t1=$(date +%s.%N)
  if [ "$g" = 0 ]; then ENGINE_REUSE="$EM" READER="$R" KC2CHECK="$CK" CELL="reusecmp_$arm" SRCDIR="out/gen/$ID" bash scripts/ci/st7r_job2.sh "$ID" 3 0 > "$D/job_$arm.log" 2>&1; rc=$?; else rc=99; echo "GEN FAILED rc $g" > "$D/job_$arm.log"; fi
  t2=$(date +%s.%N)
  kill -TERM "$sp"; wait "$sp" 2>/dev/null
  printf 'arm %s\nreader %s\nengine %s\nkc2check %s\nrc %s\ngen_wall_s %s\njob2_wall_s %s\ntotal_wall_s %s\nhost %s\nload_start %s\n' "$arm" "$R" "$([ $EM = 1 ] && echo reuse || echo prod)" "$CK" "$rc" "$(awk -v a="$t1" -v b="$t0" 'BEGIN{printf "%.1f", a-b}')" "$(awk -v a="$t2" -v b="$t1" 'BEGIN{printf "%.1f", a-b}')" "$(awk -v a="$t2" -v b="$t0" 'BEGIN{printf "%.1f", a-b}')" "$(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//; s/ /_/g')" "$(cut -d' ' -f1-3 /proc/loadavg)" > "$D/wall_$arm.txt"
  tail -3 "$D/job_$arm.log"; cat "$D/mem_$arm.txt"
  mkdir -p "$D/$arm"; O="out/st7r/$ID"
  cp "$O"/{result.tsv,stages.tsv,axioms.txt,hashes.txt,decl.txt,conv.log,mkmod.txt,build.log} "$D/$arm/" 2>/dev/null
  cp "out/gen/$ID/gen.txt" "out/gen/$ID/reuse.txt" "out/gen/$ID/dp.err" "out/gen/$ID/engine.err" "$D/$arm/" 2>/dev/null
  cp "out/ledger-st7r-$ID.tsv" "$D/$arm/ledger.tsv" 2>/dev/null; cp "out/peak-st7r-$ID.txt" "$D/$arm/peak.txt" 2>/dev/null; cp "$D/job_$arm.log" "$D/$arm/job.log"; cp "$D/wall_$arm.txt" "$D/mem_$arm.txt" "$D/$arm/"
  grep -q "ST7R ITEM $ID cell reusecmp_$arm PASS" "$D/job_$arm.log" || { echo "ARM $arm FAILED"; ok=0; }
done
# negative controls on adc8 with the reuse engine mode: the truncated root chunk must make the build fail at a `by decide +kernel` line, for the kc2 and the rd reader
NID=adc8c48c3215215c
for nr in kc2 rd; do
  wipe; echo "##### NEG reuse+$nr item $NID start $(date -u +%T)"
  if ENGINE_REUSE=1 bash scripts/ci/st7r_gen.sh "$NID" "out/gen/$NID" "$ENGINE" > "$D/gen_neg_$nr.log" 2>&1; then
    ENGINE_REUSE=1 READER=$nr KC2CHECK=0 CELL="reusecmp_neg_$nr" SRCDIR="out/gen/$NID" bash scripts/ci/st7r_job2.sh "$NID" 3 1 > "$D/job_neg_$nr.log" 2>&1; tail -4 "$D/job_neg_$nr.log"
    grep -q "ST7R NEG $NID OK" "$D/job_neg_$nr.log" && echo NEG_OK > "$D/neg_$nr.txt" || { echo NEG_BAD > "$D/neg_$nr.txt"; ok=0; }
  else echo NEG_BAD > "$D/neg_$nr.txt"; cat "$D/gen_neg_$nr.log" | tail -3; ok=0; fi
  mkdir -p "$D/neg_$nr"; cp "out/st7r/$NID/neg_errors.txt" "$D/job_neg_$nr.log" "$D/neg_$nr/" 2>/dev/null
done
python3 -I scripts/ci/reusecmp_report.py "$D" "$ID" "$ARMS" | tee "$D/summary.txt"
[ "$ok" = 1 ] && grep -q 'ALL CHECKS OK' "$D/summary.txt"
