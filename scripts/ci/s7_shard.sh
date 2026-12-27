#!/bin/bash
# usage: s7_shard.sh SHARD OUTDIR SEGSECS THR [ENGINE]
# Exact-certificate engine run for the shard SHARD (data/s7/shards/shard_SHARD.txt) of St(6; {(2,-1),(2,0),(3,-1),(3,0),(4,-1),(4,0),(5,0)}) at threshold 1/9.
# The shard directory holds all 264 item files of the final tree (data/s7/items.tar) but queue.log lists only the shard's ids, so the engine writes exactly
# its own pieces and logs one line per item (interior items are logged "split": the children exist as files and are processed by their own shard).
# Rerun = resume (the engine skips items listed in done.log).  Exit 0 = shard queue empty.
set -u
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
SH=$1; OUT=$2; SEG=${3:-2400}; THR=${4:-4}; ENG=${5:-rust/n6c9d/target/release/n6c9d}
M4="4,1:0,2:0;4,1:0,3:0;4,2:0,3:0;4,1:0,2:0,3:0"; P5="5,1:0,2:0,3:0,5:0;5,1:0,2:0,4:0,5:0;5,2:0,3:0,4:0,5:0"
X="5,2:0,3:0,4:-1,5:-2;5,2:0,3:0,4:-1,5:-1;5,2:0,3:0,4:0,5:-1;5,1:0,2:0,3:0,4:-1,5:-3;5,1:0,2:0,3:0,4:-1,5:-2;5,1:0,2:0,3:0,4:-2,5:-4"
OPT="score=2 subs=0 wtry=8 pfix=1 pool=1 wtry2=8 kn=1 rmin=0"
mkdir -p "$OUT/items" "$OUT/pieces"
if [ ! -f "$OUT/queue.log" ]; then
  tar -xf data/s7/items.tar -C "$OUT/items"
  cp data/s7/shards/shard_$SH.txt "$OUT/queue.log"; echo 1 > "$OUT/seed.done"; : > "$OUT/done.log"
fi
rm -f "$OUT/STOP"
"$ENG" n=6 D=9 wins=2:-1,2:0,3:-1,3:0,4:-1,4:0,5:0 "il=$P5;$M4;$X" icl=8191 id=S7 $OPT out="$OUT" thr=$THR cert=1 stop=1 qb=500000 wall=$SEG
