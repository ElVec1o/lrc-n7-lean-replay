#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# st7r_prod_job.sh JOB IDS WORKERS [NEG] : ONE hosted job of the St7R production replay = a list of items replayed one after the other (3 lean workers inside each item).
#   JOB     job name (e.g. j00042); rows are written to out/prod/<JOB>/results.tsv (one row per item, PASS or FAIL, appended as soon as the item ends, so a killed job keeps its finished rows)
#   IDS     comma list of 16-hex item ids, or @FILE with one id per line.  An id of the form ID#k/n is a PART of a split item (needs the split-cut converter: not implemented, row status SKIP_PART)
#   NEG     1: first run the negative control on the small item adc8c48c3215215c (the build must fail in the last chunk module at a `by decide +kernel` line)
# Per item:  st7r_gen.sh (exact engine, cert mode) -> digest check against data/st7r/digests.tsv when a row exists -> st7r_job2.sh (fused conversion, RD reader, Lean kernel check, axioms, statement gate
#            modulo the T0 literals, rd_fallback report, optional reference STMTREF) -> generated source and oleans of the item are deleted (disk).
# Items of the split kind (kind-2 witnesses, UNRES cells) are NOT handled here (need the kind-2 converter, D3 salt fix and the indexed ExtAll form: see REPORT): the engine row tells (unres>0 => exit 3 => row SKIP_UNRES).
# Env: WORKERS (arg 3), READER (rd), FUSED (1), MAXN (200), SPLITN (40), ENGINE, STMTREF (default data/st7r/stmtref.tsv), RD_FALLBACK_FATAL (0), KEEP (1 = keep generated files).
set -uo pipefail
JOB="$1"; IDS="$2"; WORKERS="${3:-3}"; NEG="${4:-0}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
export READER="${READER:-rd}" FUSED="${FUSED:-1}" MAXN="${MAXN:-200}" SPLITN="${SPLITN:-40}" STMTREF="${STMTREF:-data/st7r/stmtref.tsv}" RD_FALLBACK_FATAL="${RD_FALLBACK_FATAL:-0}"
ENGINE="${ENGINE:-rust/n6c9d/target/release/n6c9d}"; FAILS=0; JOB2="${JOB2:-scripts/ci/st7r_job2.sh}"   # JOB2 is overridable only to test the driver with a stub
P="out/prod/$JOB"; mkdir -p "$P" out/gen data/st7r/items
R="$P/results.tsv"
[ -s "$R" ] || printf 'job\titem\tstatus\tdetail\tnodes\tpiece_sha16\tgen_wall_s\tcert_fail\tchunks\tconv_s\tkernel_ms\telab_ms\tbuild_wall_s\tjob_wall_s\tmaxrss_mb\tpeak_anon_mb\tstmt16\tstmt_mod16\tcells16\tdecls\trd_leaves\trd_fallback\tparw\taxioms\thost\tend_utc\n' > "$R"
HOST="$(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//; s/[[:space:]]\+/_/g')"
[ -d data/st7r/items ] && [ "$(ls data/st7r/items | wc -l)" -gt 0 ] || { tar xJf data/st7r/items.tar.xz -C data/st7r/ ; }   # the archive holds items/<id>.item
[ -x "$ENGINE" ] || { (cd rust/n6c9d && cargo build --release 2>&1 | tail -1); }
[ -x "$ENGINE" ] || { echo "engine missing: $ENGINE"; exit 1; }
row() {  # row ITEM STATUS DETAIL [extra columns from result.tsv]
  local id="$1" st="$2" dt="$3" O="out/st7r/$1" G="out/gen/$1/gen.txt" n="-" ps="-" gw="-" cf="-"
  [ -f "$G" ] && { n=$(cut -f2 "$G"); ps=$(cut -f10 "$G"); gw=$(cut -f12 "$G"); cf=$(cut -f7 "$G"); }
  local rc="-\t-\t-\t-\t-\t-\t-\t-\t-\t-\t-\t-\t-\t-"
  if [ "$st" = PASS ] && [ -f "$O/result.tsv" ]; then
    rc=$(awk -F'\t' 'NR==1{for(i=1;i<=NF;i++) c[$i]=i} NR==2{printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s", $c["chunks"],$c["conv_s"],$c["kernel_ms"],$c["elab_ms"],$c["build_wall_s"],$c["job_wall_s"],$c["maxrss_mb"],$c["peak_anon_mb"],$c["stmt16"],$c["stmt_mod16"],$c["cells16"],$c["decls"],$c["rd_leaves"],$c["rd_fallback"]}' "$O/result.tsv")
    rc="$rc\t$(awk -F'\t' 'NR==1{for(i=1;i<=NF;i++) c[$i]=i} NR==2{print $c["parw"]}' "$O/result.tsv")"
  else rc="$rc\t-"; fi
  local ax="-"; [ -f "$O/axioms.txt" ] && ax=$(sed 's/.*\[\(.*\)\].*/\1/' "$O/axioms.txt" | sort -u | tr '\n' ';' | tr -d ' ')
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%b\t%s\t%s\t%s\n' "$JOB" "$id" "$st" "$dt" "$n" "$ps" "$gw" "$cf" "$rc" "$ax" "$HOST" "$(date -u +%FT%TZ)" >> "$R"
}
cleanup() {  # delete generated sources, oleans, logs of ONE item (tag = first 8 hex digits); keeps out/st7r/<id> (small result files)
  local T="${1:0:8}"; [ "${KEEP:-0}" = 1 ] && return 0; [ -n "$T" ] || return 0
  rm -f RHE/E_${T}_*.lean RHE/X_${T}.lean RHE/P_${T}.lean RHDict/D_${T}.lean
  rm -f .lake/build/lib/lean/RHE/E_${T}_* .lake/build/lib/lean/RHE/X_${T}.* .lake/build/lib/lean/RHE/P_${T}.* .lake/build/lib/lean/RHDict/D_${T}.* out/logs/RHE.E_${T}_*.log out/time-RHE.E_${T}_*.txt
  rm -rf "out/gen/$1/pieces" "out/st7r/$1/x" "out/st7r/$1/it"
}
if [ "$NEG" = 1 ]; then   # negative control: must FAIL at a `by decide +kernel` line of the last chunk module (st7r_job2.sh NEG=1 prints 'ST7R NEG ... OK')
  NID=adc8c48c3215215c
  if CELL="${JOB}_neg" bash "$JOB2" "$NID" "$WORKERS" 1 > "$P/neg.log" 2>&1 && grep -q "ST7R NEG $NID OK" "$P/neg.log"; then row "$NID" NEG_OK "negative control failed in the last module at a decide +kernel line"
  else row "$NID" NEG_BAD "negative control did not fail as required (see neg.log)"; tail -5 "$P/neg.log"; FAILS=$((FAILS+1)); fi
  cleanup "$NID"
fi
if [ "${IDS:0:1}" = @ ]; then LIST=$(tr '\n' ' ' < "${IDS:1}"); else LIST=$(echo "$IDS" | tr ',' ' '); fi
N=0
if [ "${PIPE:-0}" != 1 ]; then
for id in $LIST; do
  N=$((N+1))
  case "$id" in *#*) row "$id" SKIP_PART "split-cut part: converter feature not implemented"; continue;; esac
  echo "=== $JOB item $N $id $(date -u +%T)"
  bash scripts/ci/st7r_gen.sh "$id" "out/gen/$id" "$ENGINE" > "$P/gen_$id.log" 2>&1; g=$?
  if [ "$g" = 3 ]; then row "$id" SKIP_UNRES "engine reports UNRES cells: needs resfix engine and the K2 path"; cleanup "$id"; continue; fi
  if [ "$g" != 0 ]; then row "$id" FAIL_GEN "engine or item not clean (exit $g)"; tail -3 "$P/gen_$id.log"; FAILS=$((FAILS+1)); cleanup "$id"; continue; fi
  DG=$(cut -f10 "out/gen/$id/gen.txt")
  if [ -f data/st7r/digests.tsv ] && awk -v id="$id" '$1==id{f=1} END{exit !f}' data/st7r/digests.tsv; then
    awk -v id="$id" -v d="$DG" '$1==id{ if ($2==d) ok=1; else bad=1 } END{exit (ok && !bad) ? 0 : 1}' data/st7r/digests.tsv || { row "$id" FAIL_DIGEST "regenerated piece sha16 $DG differs from data/st7r/digests.tsv"; FAILS=$((FAILS+1)); cleanup "$id"; continue; }
  fi
  if SRCDIR="out/gen/$id" CELL="$JOB" bash "$JOB2" "$id" "$WORKERS" 0 > "$P/item_$id.log" 2>&1 && grep -q "ST7R ITEM $id cell $JOB PASS" "$P/item_$id.log"; then row "$id" PASS "ok"
  else row "$id" FAIL_REPLAY "see item_$id.log"; tail -8 "$P/item_$id.log"; FAILS=$((FAILS+1)); fi
  mkdir -p "$P/keep/$id"; cp out/st7r/$id/{result.tsv,stages.tsv,axioms.txt,hashes.txt,conv.log,mkmod.txt} "$P/keep/$id/" 2>/dev/null; cp "out/gen/$id/gen.txt" "$P/keep/$id/" 2>/dev/null
  tail -c 3000 "$P/item_$id.log" > "$P/keep/$id/tail.log"; rm -f "$P/item_$id.log" "$P/gen_$id.log"
  cleanup "$id"
  df -h . | tail -1 | awk '{print "disk avail " $4}'
done
else   # PIPE=1 (THROUGHPUT): the head of item i+1 (exact engine, conversion, mkmod, gate: st7r_gen.sh + st7r_job2.sh with DRY=1) runs in the background under the Lean build of item i (st7r_job2.sh TAIL_ONLY=1); same checks, same rows
  prep() {   # prep ID : writes $P/prep_ID.rc : 0 ok, 2 engine/item not clean, 3 UNRES, 4 digest mismatch, 5 head failed (converter, audit, statement gate)
    local id="$1" g DG
    bash scripts/ci/st7r_gen.sh "$id" "out/gen/$id" "$ENGINE" > "$P/gen_$id.log" 2>&1; g=$?
    if [ "$g" = 3 ]; then echo 3 > "$P/prep_$id.rc"; return 0; fi
    if [ "$g" != 0 ]; then echo 2 > "$P/prep_$id.rc"; return 0; fi
    DG=$(cut -f10 "out/gen/$id/gen.txt")
    if [ -f data/st7r/digests.tsv ] && awk -v id="$id" '$1==id{f=1} END{exit !f}' data/st7r/digests.tsv; then
      awk -v id="$id" -v d="$DG" '$1==id{ if ($2==d) ok=1; else bad=1 } END{exit (ok && !bad) ? 0 : 1}' data/st7r/digests.tsv || { echo 4 > "$P/prep_$id.rc"; return 0; }
    fi
    if SRCDIR="out/gen/$id" CELL="$JOB" DRY=1 bash "$JOB2" "$id" "$WORKERS" 0 > "$P/head_$id.log" 2>&1; then echo 0 > "$P/prep_$id.rc"; else echo 5 > "$P/prep_$id.rc"; fi
  }
  ARR=($LIST); NI=${#ARR[@]}; PP=()
  start_prep() { local k="$1"; [ "$k" -lt "$NI" ] || return 0; local x="${ARR[$k]}"; case "$x" in *#*) return 0;; esac; [ -z "${PP[$k]:-}" ] || return 0; ( prep "$x" ) & PP[$k]=$!; }
  start_prep 0
  for ((k=0; k<NI; k++)); do
    id="${ARR[$k]}"; N=$((N+1))
    case "$id" in *#*) row "$id" SKIP_PART "split-cut part: converter feature not implemented"; start_prep $((k+1)); continue;; esac
    echo "=== $JOB item $N $id $(date -u +%T) (pipelined)"
    start_prep "$k"; wait "${PP[$k]}" 2>/dev/null
    start_prep $((k+1))   # prefetch the head of the next item now; it overlaps the build of this one
    pr=$(cat "$P/prep_$id.rc" 2>/dev/null || echo 5)
    case "$pr" in
      3) row "$id" SKIP_UNRES "engine reports UNRES cells: needs resfix engine and the K2 path"; cleanup "$id"; continue;;
      2) row "$id" FAIL_GEN "engine or item not clean"; tail -3 "$P/gen_$id.log"; FAILS=$((FAILS+1)); cleanup "$id"; continue;;
      4) row "$id" FAIL_DIGEST "regenerated piece sha16 differs from data/st7r/digests.tsv"; FAILS=$((FAILS+1)); cleanup "$id"; continue;;
      5) row "$id" FAIL_REPLAY "head failed, see head_$id.log"; tail -8 "$P/head_$id.log"; FAILS=$((FAILS+1)); cleanup "$id"; continue;;
    esac
    if SRCDIR="out/gen/$id" CELL="$JOB" TAIL_ONLY=1 bash "$JOB2" "$id" "$WORKERS" 0 > "$P/item_$id.log" 2>&1 && grep -q "ST7R ITEM $id cell $JOB PASS" "$P/item_$id.log"; then row "$id" PASS "ok"
    else row "$id" FAIL_REPLAY "see item_$id.log"; tail -8 "$P/item_$id.log"; FAILS=$((FAILS+1)); fi
    mkdir -p "$P/keep/$id"; cp out/st7r/$id/{result.tsv,stages.tsv,axioms.txt,hashes.txt,conv.log,mkmod.txt} "$P/keep/$id/" 2>/dev/null; cp "out/gen/$id/gen.txt" "$P/keep/$id/" 2>/dev/null
    tail -c 3000 "$P/item_$id.log" > "$P/keep/$id/tail.log"; rm -f "$P/item_$id.log" "$P/gen_$id.log" "$P/head_$id.log"
    cleanup "$id"
    df -h . | tail -1 | awk '{print "disk avail " $4}'
  done
  wait
fi
echo "JOB $JOB done: items $N fails $FAILS"; column -t -s"$(printf '\t')" "$R" | cut -c1-200 | tail -5
grep -c PASS "$R" | sed 's/^/rows PASS: /'
[ "$FAILS" = 0 ]
