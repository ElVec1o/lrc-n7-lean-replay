#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# st7r_prod_job_pool.sh JOB IDS WORKERS [NEG] : LANE-POOL variant of st7r_prod_job.sh (ROUND7/LANE_POOL).  Same items, same per-item checks, same result rows (st7r_ingest.py unchanged); the Lean modules of ALL items go through ONE pool of WORKERS lean
#   processes (scripts/ci/par_pool_st7r.py) while the producer (engine regeneration + conversion + module generation, PHASE=prep of st7r_job2p.sh) already prepares the next items; a finisher runs PHASE=post of st7r_job2p.sh (axioms, forbidden constructs, result row)
#   for each item when its last module is built.  Extra env: LOOK (items prepared ahead of the finished ones, default 2, bounds disk), ENGMIN_MB (MemAvailable needed to start an engine run while lanes are busy, default 7000), POOLMIN4_MB (MemAvailable at job start needed to keep WORKERS=4, default 12000; else 3).
# Below: the text of st7r_prod_job.sh (same semantics).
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
export KC2CHECK="${KC2CHECK:-1}" KC2PAR="${KC2PAR:-narrow}"   # KC2_PIPE: the exact reference checker always runs inside the converter (about 3% of the conversion): a chunk that it rejects must fall back to rd BEFORE Lean sees it
export ENGINE_REUSE="${ENGINE_REUSE:-0}"   # REUSE_PIPE: 1 = witness-reuse engine mode (st7r_gen.sh), default 0 = production pieces, digests of existing items unchanged
export READER="${READER:-rd}" FUSED="${FUSED:-1}" MAXN="${MAXN:-200}" SPLITN="${SPLITN:-40}" STMTREF="${STMTREF:-data/st7r/stmtref.tsv}" RD_FALLBACK_FATAL="${RD_FALLBACK_FATAL:-0}"
ENGINE="${ENGINE:-rust/n6c9d/target/release/n6c9d}"; FAILS=0; JOB2="${JOB2:-scripts/ci/st7r_job2p.sh}"   # JOB2 is overridable only to test the driver with a stub
P="out/prod/$JOB"; mkdir -p "$P" out/gen data/st7r/items
R="$P/results.tsv"
[ -s "$R" ] || printf 'job\titem\tstatus\tdetail\tnodes\tpiece_sha16\tgen_wall_s\tcert_fail\tchunks\tconv_s\tkernel_ms\telab_ms\tbuild_wall_s\tjob_wall_s\tmaxrss_mb\tpeak_anon_mb\tstmt16\tstmt_mod16\tcells16\tdecls\trd_leaves\trd_fallback\tparw\taxioms\thost\tend_utc\tengine\n' > "$R"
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
  local em="prod"; [ -f "$G" ] && em=$(cut -f13 "$G"); [ -n "$em" ] || em=prod   # REUSE_PIPE: engine mode of the piece (prod | reuse), last column; the reader is in detail ("reader=...")
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%b\t%s\t%s\t%s\t%s\n' "$JOB" "$id" "$st" "$dt" "$n" "$ps" "$gw" "$cf" "$rc" "$ax" "$HOST" "$(date -u +%FT%TZ)" "$em" >> "$R"
}
cleanup() {  # delete generated sources, oleans, logs of ONE item (tag = first 8 hex digits); keeps out/st7r/<id> (small result files)
  local T="${1:0:8}"; [ "${KEEP:-0}" = 1 ] && return 0; [ -n "$T" ] || return 0
  rm -f RHE/E_${T}_*.lean RHE/X_${T}.lean RHE/P_${T}.lean RHDict/D_${T}.lean
  rm -f .lake/build/lib/lean/RHE/E_${T}_* .lake/build/lib/lean/RHE/X_${T}.* .lake/build/lib/lean/RHE/P_${T}.* .lake/build/lib/lean/RHDict/D_${T}.* out/logs/RHE.E_${T}_*.log out/time-RHE.E_${T}_*.txt
  rm -rf "out/gen/$1/pieces" "out/st7r/$1/x" "out/st7r/$1/it"
}

savefail() {   # DIAGNOSTICS (2027-01-02, after j00006/110d5ae8): a failed prep/gen used to leave no log in the artifact; keep converter log/err, engine log tail and the item log tail under keep/<id>
  local id="$1"; mkdir -p "$P/keep/$id"; cp out/st7r/$id/conv.log out/st7r/$id/conv.err out/st7r/$id/stages.tsv "$P/keep/$id/" 2>/dev/null; cp "out/gen/$id/gen.txt" "$P/keep/$id/" 2>/dev/null
  { tail -c 4000 "$P/gen_$id.log" 2>/dev/null; echo "-----"; tail -c 6000 "$P/item_$id.log" 2>/dev/null; } > "$P/keep/$id/tail.log"; grep -c ERROR "out/st7r/$id/conv.log" 2>/dev/null | sed 's/^/conv_ERROR_lines /' >> "$P/keep/$id/tail.log"; grep ERROR "out/st7r/$id/conv.log" 2>/dev/null | head -5 >> "$P/keep/$id/tail.log"
}
avail_mb() { awk '/MemAvailable/{printf "%d", $2/1024}' /proc/meminfo 2>/dev/null || echo 999999; }
LOOK="${LOOK:-2}"; ENGMIN_MB="${ENGMIN_MB:-7000}"; POOLMIN4_MB="${POOLMIN4_MB:-12000}"
if [ "$WORKERS" -ge 4 ] && [ "$(avail_mb)" -lt "$POOLMIN4_MB" ]; then echo "memory gate: MemAvailable $(avail_mb) MB < $POOLMIN4_MB: pool of 3 instead of $WORKERS"; WORKERS=3; fi
echo "lane pool: workers $WORKERS look $LOOK splitn $SPLITN MemAvailable $(avail_mb) MB"
if [ "$NEG" = 1 ]; then   # negative control: must FAIL at a `by decide +kernel` line of the last chunk module (st7r_job2.sh NEG=1 prints 'ST7R NEG ... OK')
  NID=adc8c48c3215215c
  if CELL="${JOB}_neg" PHASE=all bash "$JOB2" "$NID" "$WORKERS" 1 > "$P/neg.log" 2>&1 && grep -q "ST7R NEG $NID OK" "$P/neg.log"; then row "$NID" NEG_OK "negative control failed in the last module at a decide +kernel line"
  else row "$NID" NEG_BAD "negative control did not fail as required (see neg.log)"; tail -5 "$P/neg.log"; FAILS=$((FAILS+1)); fi
  cleanup "$NID"
fi
if [ "${IDS:0:1}" = @ ]; then LIST=$(tr '\n' ' ' < "${IDS:1}"); else LIST=$(echo "$IDS" | tr ',' ' '); fi
Q="out/pool/$JOB"; rm -rf "$Q"; mkdir -p "$Q/fin"; : > "$Q/order.txt"; : > "$Q/fails"
python3 -I scripts/ci/par_pool_st7r.py "$Q" "$WORKERS" > "$P/pool.log" 2>&1 &
POOLPID=$!
finisher() {   # post phase of each item, in submission order, when the pool has written <id>.done
  while true; do
    local todo=0 id
    while read -r id; do
      [ -f "$Q/fin/$id" ] && continue
      todo=1
      [ -f "$Q/$id.done" ] || break
      cp "$Q/$id.done" "out/st7r/$id/pool.done"
      IR=$(cat "$Q/reader_$id" 2>/dev/null || echo "$READER")   # KC2_PIPE: per-item reader (an item that the KC2 checker cannot take is prepared with rd, see the prep branch)
      if READER="$IR" PHASE=post SRCDIR="out/gen/$id" CELL="$JOB" bash "$JOB2" "$id" "$WORKERS" 0 < /dev/null >> "$P/item_$id.log" 2>&1 && grep -q "ST7R ITEM $id cell $JOB PASS" "$P/item_$id.log"; then row "$id" PASS "ok reader=$IR"
      else row "$id" FAIL_REPLAY "see item_$id.log"; tail -8 "$P/item_$id.log"; echo "$id" >> "$Q/fails"; fi
      mkdir -p "$P/keep/$id"; cp out/st7r/$id/{result.tsv,stages.tsv,axioms.txt,hashes.txt,conv.log,mkmod.txt,build.log} "$P/keep/$id/" 2>/dev/null; cp "out/gen/$id/gen.txt" "$P/keep/$id/" 2>/dev/null
      tail -c 3000 "$P/item_$id.log" > "$P/keep/$id/tail.log"; rm -f "$P/item_$id.log" "$P/gen_$id.log"
      cleanup "$id"; touch "$Q/fin/$id"; df -h . | tail -1 | awk '{print "disk avail " $4}'
    done < "$Q/order.txt"
    if [ -f "$Q/prep_end" ] && [ "$todo" = 0 ]; then break; fi
    sleep 3
  done
}
finisher & FINPID=$!
N=0; SEQ=0
for id in $LIST; do
  N=$((N+1))
  case "$id" in *#*) row "$id" SKIP_PART "split-cut part: converter feature not implemented"; continue;; esac
  while [ "$(( SEQ - $(ls "$Q/fin" | wc -l) ))" -ge "$LOOK" ]; do sleep 3; done   # bounded lookahead (disk)
  while [ "$SEQ" != "$(ls "$Q/fin" | wc -l)" ] && [ "$(avail_mb)" -lt "$ENGMIN_MB" ]; do sleep 3; done   # engine memory gate while lanes are busy
  echo "=== $JOB item $N $id $(date -u +%T) (prepared $SEQ, finished $(ls "$Q/fin" | wc -l))"
  bash scripts/ci/st7r_gen.sh "$id" "out/gen/$id" "$ENGINE" > "$P/gen_$id.log" 2>&1; g=$?
  if [ "$g" = 3 ]; then row "$id" SKIP_UNRES "engine reports UNRES cells: needs resfix engine and the K2 path"; cleanup "$id"; continue; fi
  if [ "$g" != 0 ]; then savefail "$id"; row "$id" FAIL_GEN "engine or item not clean (exit $g)"; tail -3 "$P/gen_$id.log"; echo "$id" >> "$Q/fails"; cleanup "$id"; continue; fi
  DG=$(cut -f10 "out/gen/$id/gen.txt")
  DIGF=data/st7r/digests.tsv; [ "${ENGINE_REUSE:-0}" = 1 ] && DIGF=data/st7r/digests_reuse.tsv   # REUSE_PIPE: the reuse piece has its own pinned digests (none yet: recorded only)
  if [ -f "$DIGF" ] && awk -v id="$id" '$1==id{f=1} END{exit !f}' "$DIGF"; then
    awk -v id="$id" -v d="$DG" '$1==id{ if ($2==d) ok=1; else bad=1 } END{exit (ok && !bad) ? 0 : 1}' "$DIGF" || { row "$id" FAIL_DIGEST "regenerated piece sha16 $DG differs from $DIGF"; echo "$id" >> "$Q/fails"; cleanup "$id"; continue; }
  fi
  echo "$READER" > "$Q/reader_$id"; PREPOK=0
  if READER="$READER" PHASE=prep SRCDIR="out/gen/$id" CELL="$JOB" bash "$JOB2" "$id" "$WORKERS" 0 > "$P/item_$id.log" 2>&1 && [ -f "out/st7r/$id/prep.env" ]; then PREPOK=1
  elif [ "$READER" = kc2 ] && [ "${KC2_FALLBACK_RD:-1}" = 1 ]; then
    # KC2_PIPE: MIXED READERS.  The KC2 checker has a fixed Par and a restricted leaf/cut vocabulary; an item whose converter errors are ALL of the kinds `lane overflow` / `kc2 unsupported` is re-prepared with the RD reader in the same job
    # (same engine output, same item theorem; the statement gate is reader independent: stmt_mod16/cells16 modulo the T0 literals).  The kc2 attempt log is kept as keep/<id>/kc2_attempt.log.
    NERR0=$(grep -c '^ERROR' "out/st7r/$id/conv.log" 2>/dev/null); NKC0=$(grep -cE '^ERROR.*(kc2 unsupported|lane overflow|kc2 reference checker REJECTS|kind != 0 witness)' "out/st7r/$id/conv.log" 2>/dev/null)
    if [ "${NERR0:-0}" -gt 0 ] && [ "$NERR0" = "$NKC0" ]; then   # KC2-type errors and/or kind-2 (rd decides: kind-2 items end as SKIP_KIND2 there, as before)
      mkdir -p "$P/keep/$id"; { echo "kc2 attempt: $NKC0 chunk errors"; grep '^ERROR' "out/st7r/$id/conv.log" | sort | uniq -c | sort -rn | head -5; tail -c 1500 "$P/item_$id.log"; } > "$P/keep/$id/kc2_attempt.log"
      echo "rd" > "$Q/reader_$id"; echo "=== $id: KC2 cannot take the item ($NKC0 errors), falling back to READER=rd"
      if READER=rd PHASE=prep SRCDIR="out/gen/$id" CELL="$JOB" bash "$JOB2" "$id" "$WORKERS" 0 > "$P/item_$id.log" 2>&1 && [ -f "out/st7r/$id/prep.env" ]; then PREPOK=1; fi
    fi
  fi
  if [ "$PREPOK" = 1 ]; then
    SEQ=$((SEQ+1)); echo "$id" >> "$Q/order.txt"; cp "out/st7r/$id/modules.list" "$Q/.tmp_$id"; mv "$Q/.tmp_$id" "$Q/$(printf %04d $SEQ)_$id.list"
  else savefail "$id"
    # KIND-2 content (kind != 0 witness, unsupported by the leaf converter, deterministic; found j00006/110d5ae8): every converter ERROR line is that message => held, not a failure of the check
    NERR=$(grep -c '^ERROR' "out/st7r/$id/conv.log" 2>/dev/null); NK2=$(grep -c '^ERROR.*kind != 0 witness' "out/st7r/$id/conv.log" 2>/dev/null)
    NKC=$(grep -cE '^ERROR.*(kc2 unsupported|lane overflow|kc2 reference checker REJECTS)' "out/st7r/$id/conv.log" 2>/dev/null)   # KC2_PIPE: constructs outside the KC2 checker (leaf flags other than the dominance leaf, tag 5/11) and lanes wider than Par 88 13 12 54 7
    if [ "${NERR:-0}" -gt 0 ] && [ "$NERR" = "$NK2" ]; then row "$id" SKIP_KIND2 "converter: kind != 0 witness not supported by the lemma leaf ($NK2 chunk errors); held, needs the kind-2 converter"
    elif [ "${NERR:-0}" -gt 0 ] && [ "$NERR" = "$(grep -cE '^ERROR.*(kc2 unsupported|lane overflow|kc2 reference checker REJECTS|kind != 0 witness)' "out/st7r/$id/conv.log" 2>/dev/null)" ] && [ "$READER" = kc2 ]; then row "$id" SKIP_KC2 "converter: $NKC chunk errors outside the KC2 checker (kc2 unsupported / lane overflow) and $NK2 kind-2; held, rerun with READER=rd"
    else row "$id" FAIL_REPLAY "prep failed, see keep/$id/tail.log"; tail -8 "$P/item_$id.log"; echo "$id" >> "$Q/fails"; fi
    cleanup "$id"; fi
done
touch "$Q/prep_end" "$Q/END"
wait "$FINPID"; wait "$POOLPID"; PRC=$?
cp "$Q/pool_stats.txt" "$P/" 2>/dev/null; cat "$Q/pool_stats.txt" 2>/dev/null
[ "$PRC" = 0 ] || { echo "POOL EXIT $PRC"; tail -5 "$P/pool.log"; echo pool >> "$Q/fails"; }
FAILS=$(wc -l < "$Q/fails" | tr -d " ")
echo "JOB $JOB done: items $N fails $FAILS (lane pool, workers $WORKERS)"; column -t -s"$(printf '\t')" "$R" | cut -c1-200 | tail -5
grep -c PASS "$R" | sed 's/^/rows PASS: /'
[ "$FAILS" = 0 ]
