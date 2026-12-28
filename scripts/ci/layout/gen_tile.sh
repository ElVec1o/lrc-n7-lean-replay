#!/bin/bash
# gen_tile.sh ID OUTROOT SPLIT : generate the Lean chunk modules of one P3 TILE box (same pipeline as p3t_run.py start_gen, without the second checker) into
# OUTROOT/LRSpectrumFull/Delta5/K6/Fast3/Gen8/P3T_<ID>_*.lean.  SPLIT=1: ck-only modules + assembly modules (LAYOUT_TEST patch of k6conv6).  Nothing generated goes into git.
set -eo pipefail
ID=$1; OUT=$2; SPLIT=${3:-1}
R=$(cd "$(dirname "$0")/../../.." && pwd)
read -r z1lo z1hi z2lo z2hi _ < <(awk -v id="$ID" '$1==id {print $2, $3, $4, $5}' "$R/data/p3/pieces.tsv")
POL='THB=0.5 THG=0.5 FRULE=new TN=1 M2V=0.0625 M2S=32 M1=1 M1X=1 MF=1 YFIRST=0.125 MAXWORK=1000000000'
mkdir -p "$OUT/LRSpectrumFull/Delta5/K6/Fast3"
G="$OUT/LRSpectrumFull/Delta5/K6/Fast3/Gen8"
rm -rf "$G" "$G.tmp"
set -o pipefail
env $POL Z1LO=$z1lo Z1HI=$z1hi Z2LO=$z2lo Z2HI=$z2hi C0=$z2lo ROOT3= "$R/rust/k6/target/release/hk6v" "$R/data/p3/l5_ext.txt" 2> "$OUT/hk6v.err" \
 | env L5LIST="$R/data/p3/l5_ext.txt" STRICT=1 MN64=1 SPLIT=$SPLIT FILECH=50 "$R/rust/k6/target/release/k6conv6" "$G" "P3T_$ID" 100 20000 50 2> "$OUT/conv.err"
cat "$OUT/conv.err" | head -12
ls "$G" | wc -l
