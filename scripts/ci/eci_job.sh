#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# eci_job.sh MODE NAME : ONE hosted job of the engine-only CI (workflow replay-st7r-recipe.yml (jobs eci_plan, eci)).  Everything it produces is small result text or a compressed piece; nothing is generated into git.
#   MODE census : f64 engine (nostream, qb=1e6, same command line as OPEN_LEAVES/census_driver.sh) over the roots listed for shard NAME in $PLAN (tsv: shard, thr, wall_s, ceil_mb, tmo_s, est_h, ids),
#                 children appended FIFO inside the job.  Result dir out/cen/NAME = {done.log, queue.log, bad.txt, items-new.tar.xz, summary.tsv, guard.log}.  Resumable: RESUME_DIR/NAME holds the
#                 done.log / queue.log / items of an earlier run of the same shard (the engine skips ids already in done.log and continues the queue).
#   MODE piece  : exact engine in cert mode (scripts/ci/st7r_gen.sh, the command of K7_CLOSE/runitem4.sh) for ONE item id NAME, then, when the engine reports UNRES cells and RESFIX=1, the resfix
#                 pass of the SAME engine build (`resfix=ID dir=...`, exact rational re-search of each UNRES cell); digest check against data/st7r/digests.tsv when a row exists; result dir
#                 out/art/NAME = {gen.txt, res.txt, done.log, queue.log, hdr.txt, seed.done, items/NAME.item, pieces/NAME.bin.xz} (what st7r_job2.sh reads as SRCDIR after `unxz`).
# Env: PIECE_TMO_S (piece mode hard limit, default 10800 s), ENGINE (default rust/n6c9d/target/release/n6c9d), CEIL_MB (default 14000), THR, WALL_S, PLAN, RESUME_DIR, RESFIX (1).
# Memory: scripts/ci/eci_memguard.sh sums the RSS of the engine processes every 2 s, writes peak_mb, touches STOP above the ceiling (graceful stop between items) and kills 20 s later.
set -uo pipefail
MODE="$1"; NAME="$2"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
ENGINE="${ENGINE:-rust/n6c9d/target/release/n6c9d}"; CEIL_MB="${CEIL_MB:-14000}"; RESFIX="${RESFIX:-1}"; TIMEBIN="${TIMEBIN:-/usr/bin/time}"
[ -x "$ENGINE" ] || { (cd rust/n6c9d && cargo build --release 2>&1 | tail -1); }
[ -x "$ENGINE" ] || { echo "engine missing"; exit 1; }
ENGINE="$(cd "$(dirname "$ENGINE")" && pwd)/$(basename "$ENGINE")"
[ -d data/st7r/items ] && [ "$(ls data/st7r/items | wc -l)" -gt 0 ] || tar xJf data/st7r/items.tar.xz -C data/st7r/
M4="4,1:0,2:0;4,1:0,3:0;4,2:0,3:0;4,1:0,2:0,3:0"; P5="5,1:0,2:0,3:0,5:0;5,1:0,2:0,4:0,5:0;5,2:0,3:0,4:0,5:0"
OPT="score=2 subs=0 wtry=8 pfix=1 pool=1 wtry2=8 kn=1 rmin=0"; S7=1:0,2:0,3:0,4:0,5:-2,6:-4,1:1,2:1,3:1,2:-1,3:-1,4:-1,7:-6
HOST="$(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//; s/[[:space:]]\+/_/g')"; NCPU=$(nproc)
echo "eci_job $MODE $NAME host $HOST cpus $NCPU mem_kb $(awk '/MemTotal/{print $2}' /proc/meminfo) ceil_mb $CEIL_MB $(date -u +%FT%TZ)"

if [ "$MODE" = census ]; then
  PLAN="${PLAN:-data/st7r/engineci/census_plan.tsv}"
  ROW=$(awk -F'\t' -v n="$NAME" '$1==n' "$PLAN" | head -1); [ -n "$ROW" ] || { echo "shard $NAME not in $PLAN"; exit 1; }
  THR="${THR:-$(echo "$ROW" | cut -f2)}"; WALL_S="${WALL_S:-$(echo "$ROW" | cut -f3)}"; TMO_S="${TMO_S:-$(echo "$ROW" | cut -f5)}"
  O="out/cen/$NAME"; mkdir -p "$O/items" "$O/pieces"
  cp data/st7r/items/*.item "$O/items/"          # all known items: a child that already exists is never re-queued (it belongs to its own shard)
  cp data/st7r/hdr.txt "$O/hdr.txt"; echo 1 > "$O/seed.done"
  if [ -n "${RESUME_DIR:-}" ] && [ -f "$RESUME_DIR/$NAME/done.log" ]; then
    cp "$RESUME_DIR/$NAME/done.log" "$RESUME_DIR/$NAME/queue.log" "$O/"; [ -f "$RESUME_DIR/$NAME/bad.txt" ] && cp "$RESUME_DIR/$NAME/bad.txt" "$O/"
    [ -f "$RESUME_DIR/$NAME/items-new.tar.xz" ] && tar xJf "$RESUME_DIR/$NAME/items-new.tar.xz" -C "$O/items" --strip-components=1
    echo "RESUME from $RESUME_DIR/$NAME: done $(wc -l < "$O/done.log") queue $(wc -l < "$O/queue.log")"
  else
    echo "$ROW" | cut -f7 | tr ',' '\n' > "$O/queue.log"; : > "$O/done.log"
  fi
  NQ0=$(wc -l < "$O/queue.log"); ND0=$(wc -l < "$O/done.log")
  QB=1000000; case "$NAME" in probe*) QB=200000;; samp*) QB=${SAMP_QB:-100000};; esac   # probe shards: budget 200k nodes, to read time and memory per node of a heavy item in minutes (not the canonical tree)
  bash scripts/ci/eci_memguard.sh "$CEIL_MB" "$O/guard.log" "out=$O " "$O/STOP" & GPID=$!
  t0=$(date +%s)
  timeout -k 30 "$TMO_S" "$TIMEBIN" -f 'engine wall %e user %U sys %S maxrss_kb %M' "$ENGINE" n=7 D=9 wins=$S7 w2max=59/5 "il=$P5;$M4" icl=127 id=B $OPT out="$O" thr="$THR" stop=0 nostream=1 qb="$QB" wall="$WALL_S" > "$O/engine.out" 2> "$O/engine.err"
  rc=$?; t1=$(date +%s); sleep 3; kill $GPID 2>/dev/null; wait $GPID 2>/dev/null
  tail -3 "$O/engine.err"; tail -2 "$O/engine.out"
  # new items = item files not in the shipped set (children created by this or earlier runs)
  (cd "$O/items" && ls | while read f; do [ -f "../../../../data/st7r/items/$f" ] || echo "$f"; done > ../newitems.txt)
  NNEW=$(wc -l < "$O/newitems.txt")
  if [ "$NNEW" -gt 0 ]; then tar cJf "$O/items-new.tar.xz" -C "$O" $(sed 's,^,items/,' "$O/newitems.txt"); fi
  ND=$(wc -l < "$O/done.log"); NQ=$(wc -l < "$O/queue.log")
  MISSING=$(awk 'NR==FNR{d[$1]=1; next} !($1 in d){m++} END{print m+0}' "$O/done.log" "$O/queue.log")
  PEAK=$(cat "$O/guard.log.peak" 2>/dev/null || echo -1); KB=$(grep -ho "maxrss_kb [0-9]*" "$O/engine.err" | awk '{if($2>m)m=$2} END{print m+0}'); [ "$((KB/1024))" -gt "$PEAK" ] && PEAK=$((KB/1024))
  awk -v nm="$NAME" -v d0="$ND0" -v q0="$NQ0" -v rc="$rc" -v w="$((t1-t0))" -v pk="$PEAK" -v miss="$MISSING" -v host="$HOST" -v thr="$THR" -v nnew="$NNEW" '
    NR>d0 && $1!="seed"{n++; nodes+=$3; if($2=="split") sp++; secs+=$15; if ($10>0) bad++; if ($11>0) un++; kids+=$16}
    END{printf "shard\trc\twall_s\tthr\titems_run\tnodes\tsplits\tkids_appended\titems_with_bad\titems_with_unres\tcpu_s_sum\tqueue_total\tdone_total\tmissing\tpeak_mb\tnew_items\thost\n%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%.0f\t%d\t%d\t%d\t%d\t%d\t%s\n", nm, rc, w, thr, n, nodes, sp, kids, bad, un, secs, 0, 0, miss, pk, nnew, host}' "$O/done.log" > "$O/summary.tsv"
  awk -v q="$NQ" -v d="$ND" 'NR==2{$12=q; $13=d} {print}' OFS='\t' "$O/summary.tsv" > "$O/summary.tmp" && mv "$O/summary.tmp" "$O/summary.tsv"
  cat "$O/summary.tsv"
  echo "CENSUS $NAME rc=$rc done=$ND queue=$NQ missing=$MISSING peak_mb=$PEAK"
  rm -rf "$O/items" "$O/pieces"; rm -f "$O/STOP"
  [ "$rc" = 0 ]; exit $?
fi

if [ "$MODE" = piece ]; then
  ID="$NAME"; G="out/gen/$ID"; A="out/art/$ID"; mkdir -p "$A/items" "$A/pieces"
  bash scripts/ci/eci_memguard.sh "$CEIL_MB" "$A/guard.log" "out=$G" "$G/STOP" & GPID=$!
  t0=$(date +%s)
  timeout -k 30 "${PIECE_TMO_S:-10800}" "$TIMEBIN" -f 'gen wall %e user %U sys %S maxrss_kb %M' bash scripts/ci/st7r_gen.sh "$ID" "$G" "$ENGINE" > "$A/gen.log" 2>&1; g=$?   # hard limit 3 h: a non-terminating search (a258bc47) must not burn a 355 min slot
  t1=$(date +%s); tail -4 "$A/gen.log"; STATUS=GEN_OK
  if { [ "$g" = 3 ] || { [ "$g" = 2 ] && grep -q "NOT CLEAN" "$A/gen.log"; }; } && [ "$RESFIX" = 1 ]; then   # exit 3 = UNRES cells, exit 2 with NOT CLEAN = BAD cells; resfix rebuilds both (tags 6 and 7)
    echo "UNRES cells reported: resfix pass (same engine build)"
    timeout -k 30 "${RESFIX_TMO_S:-7200}" "$TIMEBIN" -f 'resfix wall %e user %U sys %S maxrss_kb %M' "$ENGINE" n=7 D=9 wins=$S7 w2max=59/5 "il=$P5;$M4" icl=127 id=B $OPT resfix="$ID" dir="$G" > "$A/res.txt" 2> "$A/res.err"; r=$?
    cat "$A/res.txt" | cut -c1-300; tail -2 "$A/res.err"
    if [ "$r" = 0 ] && grep -q "^RESFIX $ID .* unres=0" "$A/res.txt" && [ -f "$G/pieces/$ID.bin.res" ]; then mv "$G/pieces/$ID.bin" "$G/pieces/$ID.bin.unres"; mv "$G/pieces/$ID.bin.res" "$G/pieces/$ID.bin"; g=0; STATUS=RESFIX_OK; PB2=$(wc -c < "$G/pieces/$ID.bin"); PS2=$(sha256sum "$G/pieces/$ID.bin" | cut -c1-16); awk -F"\t" -v OFS="\t" -v b="$PB2" -v h="$PS2" '{$9=b; $10=h; print}' "$G/gen.txt" > "$G/gen.tmp" && mv "$G/gen.tmp" "$G/gen.txt"
    else STATUS=RESFIX_FAIL; fi
  elif [ "$g" = 124 ] || [ "$g" = 137 ]; then STATUS="GEN_TIMEOUT_OR_KILLED_$g"; elif [ "$g" != 0 ]; then STATUS="GEN_FAIL_$g"; fi
  sleep 3; kill $GPID 2>/dev/null; wait $GPID 2>/dev/null
  PEAK=$(cat "$A/guard.log.peak" 2>/dev/null || echo -1); KB=$(grep -ho "maxrss_kb [0-9]*" "$A/gen.log" "$A/res.err" 2>/dev/null | awk '{if($2>m)m=$2} END{print m+0}'); [ "$((KB/1024))" -gt "$PEAK" ] && PEAK=$((KB/1024))   # the larger of the guard peak and the time(1) maxrss of the engine
  if [ -f "$G/pieces/$ID.bin" ]; then PB=$(wc -c < "$G/pieces/$ID.bin"); PS=$(sha256sum "$G/pieces/$ID.bin" | cut -c1-16); else PB=0; PS=-; fi
  DG=$(awk -v id="$ID" '$1==id{print $2}' data/st7r/digests.tsv 2>/dev/null | head -1); DGS=nopin; [ -n "$DG" ] && { [ "$DG" = "$PS" ] && DGS=DIGEST_EQUAL || DGS=DIGEST_DIFFERS; }
  GT="-"; [ -f "$G/gen.txt" ] && GT=$(cat "$G/gen.txt" | tr '\t' ' ')
  if [ -f "$G/pieces/$ID.bin" ]; then
    cp "$G/gen.txt" "$G/done.log" "$G/queue.log" "$G/hdr.txt" "$G/seed.done" "$A/" 2>/dev/null; cp "$G/items/$ID.item" "$A/items/"
    xz -T2 -3 -c "$G/pieces/$ID.bin" > "$A/pieces/$ID.bin.xz"
  fi
  printf 'id\tstatus\tdigest\tpiece_bytes\tpiece_sha16\tpeak_mb\tgen_wall_s\thost\tgen_txt\n%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$ID" "$STATUS" "$DGS" "$PB" "$PS" "$PEAK" "$((t1-t0))" "$HOST" "$GT" > "$A/result.tsv"
  cat "$A/result.tsv"; ls -la "$A/pieces" | tail -2
  rm -rf "$G"
  case "$STATUS" in GEN_OK|RESFIX_OK) [ "$DGS" != DIGEST_DIFFERS ]; exit $?;; *) exit 1;; esac
fi
echo "unknown mode $MODE"; exit 1
