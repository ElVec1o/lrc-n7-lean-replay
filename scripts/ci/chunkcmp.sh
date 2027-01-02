#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# chunkcmp.sh ITEM ARMS : CHUNK_SIZE comparison on ONE runner.  ARMS = comma list of NAME or NAME:MAXN:SPLITN (NAME like mn25 means MAXN=25, SPLITN=40).  Arms run one after the other with the sequential item job
# (st7r_job2.sh: fused conversion, RD reader, 3 workers), same item, generated sources and oleans of the item deleted between arms.  MAXN = converter option maxnodes (nodes per chunk theorem at which the
# converter starts a new chunk), SPLITN = chunks per module (mkmod).  Per arm the result rows / stages / hashes / decl / mkmod / build log / ledger / peak are copied to out/chunkcmp/<arm>/.
set -uo pipefail
ID="$1"; ARMS="$2"; ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"; D=out/chunkcmp; mkdir -p "$D"; T="${ID:0:8}"
sample() { local f="$1"; local pk=0 mn=99999999; trap 'echo "peak_used_mb $((pk/1024)) min_avail_mb $((mn/1024))" > "$f"; exit 0' TERM
  while true; do read tot av < <(awk '/MemTotal/{t=$2} /MemAvailable/{a=$2} END{print t, a}' /proc/meminfo); u=$((tot-av)); [ "$u" -gt "$pk" ] && pk=$u; [ "$av" -lt "$mn" ] && mn=$av; sleep 2; done; }
cleanup() { rm -f RHE/E_${T}_*.lean RHE/X_${T}.lean RHE/P_${T}.lean; rm -f .lake/build/lib/lean/RHE/E_${T}_* .lake/build/lib/lean/RHE/X_${T}.* .lake/build/lib/lean/RHE/P_${T}.* out/logs/RHE.E_${T}_*.log out/time-RHE.E_${T}_*.txt out/ledger-st7r-$ID.tsv out/peak-st7r-$ID.txt; rm -rf "out/st7r/$ID/x" "out/st7r/$ID/it" "out/st7r/$ID/d"; }
i=0
for a in ${ARMS//,/ }; do
  i=$((i+1)); IFS=: read NM MN SP <<< "$a"; [ -n "${MN:-}" ] || MN="${NM#mn}"; [ -n "${SP:-}" ] || SP=40; ARM="$(printf %02d $i)_${NM}"
  echo "##### ARM $ARM maxnodes $MN splitn $SP start $(date -u +%T) load $(cut -d' ' -f1-3 /proc/loadavg) MemAvailable $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) MB"
  cleanup
  sample "$D/mem_$ARM.txt" & sp_pid=$!
  t0=$(date +%s.%N)
  REF=""; [ "$MN" = 200 ] && [ "$SP" = 40 ] && REF=data/st7r/stmtref.tsv
  env CELL="$ARM" READER=rd FUSED=1 MAXN="$MN" SPLITN="$SP" STMTREF="$REF" bash scripts/ci/st7r_job2.sh "$ID" 3 0 > "$D/arm_$ARM.log" 2>&1; rc=$?
  t1=$(date +%s.%N); kill -TERM "$sp_pid"; wait "$sp_pid" 2>/dev/null
  printf 'arm %s\nmaxnodes %s\nsplitn %s\nrc %s\nwall_s %s\n' "$ARM" "$MN" "$SP" "$rc" "$(awk -v a="$t1" -v b="$t0" 'BEGIN{printf "%.1f", a-b}')" > "$D/wall_$ARM.txt"; cat "$D/wall_$ARM.txt" "$D/mem_$ARM.txt"; tail -3 "$D/arm_$ARM.log" | cut -c1-300
  mkdir -p "$D/$ARM"; O="out/st7r/$ID"
  cp $O/result.tsv $O/stages.tsv $O/hashes.txt $O/decl.txt $O/mkmod.txt $O/conv.log $O/build.log $O/axioms.txt "$D/$ARM/" 2>/dev/null
  cp out/ledger-st7r-$ID.tsv "$D/$ARM/ledger.tsv" 2>/dev/null; cp out/peak-st7r-$ID.txt "$D/$ARM/peak.txt" 2>/dev/null
  # per-module profiler totals (kernel and elaboration ms per module) for the report
  for f in out/logs/RHE.E_${T}_*.log; do [ -f "$f" ] && echo "$(basename $f) $(grep -c 'type checking took' $f) $(grep 'type checking took' $f | awk '{v=$NF; if(v ~ /ms$/){sub("ms","",v)} else if(v ~ /s$/){sub("s","",v); v=v*1000}; s+=v} END{printf "%d", s}')"; done > "$D/$ARM/kernel_by_module.txt"
  tar czf "$D/$ARM/logs.tgz" -C out logs/RHE.E_${T}_*.log 2>/dev/null; cp out/time-RHE.E_${T}_*.txt "$D/$ARM/" 2>/dev/null
  cleanup
done
python3 -I scripts/ci/chunkcmp_report.py "$D" "$ID" | tee "$D/summary.txt"
