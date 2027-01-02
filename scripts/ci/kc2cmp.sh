#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# kc2cmp.sh ITEM [ARMS] : KC2_PIPE comparison of the KC2 kernel checker against the RD control on ONE runner (same job, same machine, arms one after the other; everything generated is deleted between arms).
#   ARMS (default "rd kc2a kc2b rd2" = ABBA-like order, drift cancels to first order): rd = control (READER=rd), kc2a = READER=kc2 with KC2CHECK=1 (the converter also runs the exact reference checker), kc2b = READER=kc2 without the check (timing arm),
#   rd2 = second control.  Then the negative control of the KC2 reader (adc8, READER=kc2 NEG=1).  Same settings in every arm: fused conversion, maxnodes 200, 3 lean workers, 40 chunks per module, profiler on.
# Per arm: out/kc2cmp/<arm>/ {result.tsv stages.tsv axioms.txt hashes.txt decl.txt conv.log mkmod.txt build.log ledger.tsv peak.txt wall.txt mem.txt job.log}.  Summary: kc2cmp_report.py -> out/kc2cmp/summary.txt.
set -uo pipefail
ID="$1"; ARMS="${2:-rd kc2a kc2b rd2}"; ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"; D=out/kc2cmp; mkdir -p "$D"; T="${ID:0:8}"
export FUSED=1 MAXN=200 SPLITN=40
sample() {  # sample OUTFILE : background memory sampler, prints peak used and min available on TERM
  local f="$1"; local pk=0 mn=99999999
  trap 'echo "peak_used_mb $((pk/1024)) min_avail_mb $((mn/1024))" > "$f"; exit 0' TERM
  while true; do
    read tot av < <(awk '/MemTotal/{t=$2} /MemAvailable/{a=$2} END{print t, a}' /proc/meminfo)
    u=$((tot-av)); [ "$u" -gt "$pk" ] && pk=$u; [ "$av" -lt "$mn" ] && mn=$av; sleep 2
  done
}
wipe() { rm -rf RHE RHDict .lake/build/lib/lean/RHE .lake/build/lib/lean/RHDict out/logs/RHE.* out/time-RHE.* out/time-RHDict.* out/ledger-st7r-*.tsv out/peak-st7r-*.txt "out/st7r/$ID"; mkdir -p RHE RHDict; }
ok=1
for arm in $ARMS; do
  case "$arm" in rd|rd2) R=rd; CK=0;; kc2a) R=kc2; CK=1;; kc2b|kc2c) R=kc2; CK=0;; *) echo "bad arm $arm"; exit 2;; esac
  wipe
  echo "##### ARM $arm reader $R kc2check $CK item $ID start $(date -u +%T) load $(cut -d' ' -f1-3 /proc/loadavg) host $(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//')"
  sample "$D/mem_$arm.txt" & sp=$!
  t0=$(date +%s.%N)
  READER="$R" KC2CHECK="$CK" CELL="kc2cmp_$arm" bash scripts/ci/st7r_job2.sh "$ID" 3 0 > "$D/job_$arm.log" 2>&1; rc=$?
  t1=$(date +%s.%N)
  kill -TERM "$sp"; wait "$sp" 2>/dev/null
  printf 'arm %s\nreader %s\nkc2check %s\nrc %s\nwall_s %s\nhost %s\nload_start %s\n' "$arm" "$R" "$CK" "$rc" "$(awk -v a="$t1" -v b="$t0" 'BEGIN{printf "%.1f", a-b}')" "$(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//; s/ /_/g')" "$(cut -d' ' -f1-3 /proc/loadavg)" > "$D/wall_$arm.txt"
  tail -3 "$D/job_$arm.log"; cat "$D/mem_$arm.txt"
  mkdir -p "$D/$arm"; O="out/st7r/$ID"
  cp "$O"/{result.tsv,stages.tsv,axioms.txt,hashes.txt,decl.txt,conv.log,mkmod.txt,build.log} "$D/$arm/" 2>/dev/null
  cp "out/ledger-st7r-$ID.tsv" "$D/$arm/ledger.tsv" 2>/dev/null; cp "out/peak-st7r-$ID.txt" "$D/$arm/peak.txt" 2>/dev/null; cp "$D/job_$arm.log" "$D/$arm/job.log"; cp "$D/wall_$arm.txt" "$D/mem_$arm.txt" "$D/$arm/"
  grep -q "ST7R ITEM $ID cell kc2cmp_$arm PASS" "$D/job_$arm.log" || { echo "ARM $arm FAILED"; ok=0; }
done
# negative control of the KC2 reader: the small item adc8, root chunk truncated, the build must fail at a `by decide +kernel` line of the last module
NID=adc8c48c3215215c; wipe
echo "##### NEG kc2 item $NID start $(date -u +%T)"
READER=kc2 KC2CHECK=0 CELL=kc2cmp_neg bash scripts/ci/st7r_job2.sh "$NID" 3 1 > "$D/job_neg.log" 2>&1; tail -4 "$D/job_neg.log"
grep -q "ST7R NEG $NID OK" "$D/job_neg.log" && echo NEG_OK > "$D/neg.txt" || { echo NEG_BAD > "$D/neg.txt"; ok=0; }
mkdir -p "$D/neg"; cp "out/st7r/$NID/neg_errors.txt" "out/st7r/$NID/build.log" "$D/job_neg.log" "$D/neg/" 2>/dev/null
python3 -I scripts/ci/kc2cmp_report.py "$D" "$ID" "$ARMS" | tee "$D/summary.txt"
[ "$ok" = 1 ] && grep -q 'ALL CHECKS OK' "$D/summary.txt"
