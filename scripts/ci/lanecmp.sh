#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# lanecmp.sh IDS : LANE_POOL comparison on ONE runner.  Arms (same items, same order, run one after the other; everything generated is deleted between arms):
#   seq      st7r_prod_job.sh  (the production driver: items one after the other, 3 lean workers inside each item)
#   pool3    st7r_prod_job_pool.sh, 3 lanes, SPLITN 40
#   pool4    st7r_prod_job_pool.sh, 4 lanes, SPLITN 40  (falls back to 3 if MemAvailable is below POOLMIN4_MB)
#   pool4s200  4 lanes, SPLITN 200 (bigger modules)
#   neg      pool driver with the negative control on adc8c48c3215215c (must end NEG_OK)
# Per arm: wall (s), memory sampled every 2 s (peak used, min available), results rows, pool stats, per-module ledgers.  Summary: scripts/ci/lanecmp_report.py -> out/lanecmp/summary.txt.
set -uo pipefail
IDS="$1"; ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"; D=out/lanecmp; mkdir -p "$D"
sample() {  # sample OUTFILE : background memory sampler, prints peak used and min available on TERM
  local f="$1"; local pk=0 mn=99999999
  trap 'echo "peak_used_mb $((pk/1024)) min_avail_mb $((mn/1024))" > "$f"; exit 0' TERM
  while true; do
    read tot av < <(awk '/MemTotal/{t=$2} /MemAvailable/{a=$2} END{print t, a}' /proc/meminfo)
    u=$((tot-av)); [ "$u" -gt "$pk" ] && pk=$u; [ "$av" -lt "$mn" ] && mn=$av; sleep 2
  done
}
arm() {  # arm NAME SCRIPT WORKERS SPLITN NEG IDLIST
  local n="$1" sc="$2" w="$3" sp="$4" neg="$5" ids="$6"
  echo "##### ARM $n script $sc workers $w splitn $sp neg $neg start $(date -u +%T) load $(cut -d' ' -f1-3 /proc/loadavg)"
  sample "$D/mem_$n.txt" & local sp_pid=$!
  local t0; t0=$(date +%s.%N)
  SPLITN="$sp" bash "$sc" "lc_$n" "$ids" "$w" "$neg" > "$D/arm_$n.log" 2>&1; local rc=$?
  local t1; t1=$(date +%s.%N)
  kill -TERM "$sp_pid"; wait "$sp_pid" 2>/dev/null
  printf 'arm %s\nrc %s\nwall_s %s\nworkers_requested %s\nsplitn %s\n' "$n" "$rc" "$(awk -v a="$t1" -v b="$t0" 'BEGIN{printf "%.1f", a-b}')" "$w" "$sp" > "$D/wall_$n.txt"; cat "$D/wall_$n.txt" "$D/mem_$n.txt"
  tail -4 "$D/arm_$n.log"
  mkdir -p "$D/$n"; cp "out/prod/lc_$n/results.tsv" "out/prod/lc_$n/pool_stats.txt" "out/prod/lc_$n/pool.log" "$D/$n/" 2>/dev/null
  for id in ${ids//,/ }; do
    [ -f "out/ledger-st7r-$id.tsv" ] && cp "out/ledger-st7r-$id.tsv" "$D/$n/ledger_$id.tsv"
    [ -f "out/peak-st7r-$id.txt" ] && cp "out/peak-st7r-$id.txt" "$D/$n/peak_$id.txt"
    [ -f "out/prod/lc_$n/keep/$id/result.tsv" ] && cp "out/prod/lc_$n/keep/$id/result.tsv" "$D/$n/result_$id.tsv"
    [ -f "out/prod/lc_$n/keep/$id/hashes.txt" ] && cp "out/prod/lc_$n/keep/$id/hashes.txt" "$D/$n/hashes_$id.txt"
  done
  rm -f out/ledger-st7r-*.tsv out/peak-st7r-*.txt
  return 0
}
export MAXN="${MAXN:-200}"
arm neg scripts/ci/st7r_prod_job_pool.sh 3 40 1 adc8c48c3215215c   # first: negative control of the pool driver, also warms the page cache (Mathlib oleans) for all timed arms
arm pool4 scripts/ci/st7r_prod_job_pool.sh 4 40 0 "$IDS"
arm seq scripts/ci/st7r_prod_job.sh 3 40 0 "$IDS"
arm pool3 scripts/ci/st7r_prod_job_pool.sh 3 40 0 "$IDS"
arm pool4s200 scripts/ci/st7r_prod_job_pool.sh 4 200 0 "$IDS"
python3 -I scripts/ci/lanecmp_report.py "$D" "$IDS" | tee "$D/summary.txt"
grep -q 'ALL ROWS EQUAL: yes' "$D/summary.txt" && grep -q 'NEG_OK' "$D/neg/results.tsv"
