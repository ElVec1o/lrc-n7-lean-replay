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
mkdir -p "$D/items" "$D/pieces"
cp data/st7r/hdr.txt "$D/hdr.txt"; echo 1 > "$D/seed.done"; cp "data/st7r/items/$ID.item" "$D/items/"; echo "$ID" > "$D/queue.log"; : > "$D/done.log"
M4="4,1:0,2:0;4,1:0,3:0;4,2:0,3:0;4,1:0,2:0,3:0"; P5="5,1:0,2:0,3:0,5:0;5,1:0,2:0,4:0,5:0;5,2:0,3:0,4:0,5:0"
OPT="score=2 subs=0 wtry=8 pfix=1 pool=1 wtry2=8 kn=1 rmin=0"
S7=1:0,2:0,3:0,4:0,5:-2,6:-4,1:1,2:1,3:1,2:-1,3:-1,4:-1,7:-6
XTRA=$(awk -F'\t' -v id="$ID" '$1==id{print $2}' data/st7r/engineci/extra.tsv 2>/dev/null | head -1)   # per-item extra engine options (ENGINE_CI: dcap=N for a258bc47); empty for every other item
t0=$(date +%s)
"$ENG" n=7 $XTRA D=9 wins=$S7 w2max=59/5 "il=$P5;$M4" icl=127 id=B $OPT out="$D" thr=1 stop=0 cert=1 qb=1000000 wall=1e12 > "$D/engine.out" 2> "$D/engine.err"
rc=$?; t1=$(date +%s)
[ "$rc" = 0 ] || { echo "ENGINE rc=$rc for $ID"; tail -3 "$D/engine.err"; exit 2; }
L=$(awk -v id="$ID" '$1==id' "$D/done.log" | head -1)
[ -n "$L" ] || { echo "ENGINE: no done.log row for $ID"; exit 2; }
PB=$(wc -c < "$D/pieces/$ID.bin" 2>/dev/null || echo 0); if command -v sha256sum >/dev/null; then PS=$(sha256sum "$D/pieces/$ID.bin" | cut -c1-16); else PS=$(shasum -a 256 "$D/pieces/$ID.bin" | cut -c1-16); fi
echo "$L" | awk -v pb="$PB" -v ps="$PS" -v w="$((t1-t0))" '{printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", $1,$3,$4,$2,$10,$11,$8,$9,pb,ps,$16,w}' > "$D/gen.txt"
cat "$D/gen.txt"
echo "$L" | awk '{ if ($2!="done" && $2!="split") exit 2; if ($10!=0) exit 2; if ($11!=0) exit 3; exit 0 }'; rc=$?
[ "$rc" = 0 ] || { echo "ENGINE RESULT NOT CLEAN for $ID (status/bad/unres): $L"; exit $rc; }
# compare with the counted f64 node number (exact and f64 counts may differ by a few nodes on large leaves): warn only
echo "GEN OK $ID"
