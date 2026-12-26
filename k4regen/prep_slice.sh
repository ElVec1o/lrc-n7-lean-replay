#!/bin/bash
# CI version of N7K4_FAST/prep_slice.sh.  usage: k4regen/prep_slice.sh SLICE   (cwd = repo root; binaries in out/k4/bin)
# certificate (hash-checked) -> converter -> pieces -> chunker -> ck files data/n7k4s/<S>/ck_NNNN.txt (untracked) + mats.txt.
# Everything the original run also wrote (manifest, region, chunk.txt, tail.lean, pieces.sha256) is compared byte for byte with the shipped copy.
set -eo pipefail
S=$1; BIN=out/k4/bin; W=out/k4/work/$S; D=data/n7k4s/$S; R=out/k4/root/$S
read -r _ CERTREL MODE < <(awk -v s=$S '$1==s' k4regen/slices.txt)
CERT=k4regen/$CERTREL
sh256() { (sha256sum "$1" 2>/dev/null || shasum -a 256 "$1") | cut -d' ' -f1; }
[ "$(sh256 $CERT)" = "$(cat $D/cert.sha256)" ] || { echo "$S: certificate hash differs from data/n7k4s/$S/cert.sha256"; exit 1; }
grep -q "$(sh256 $CERT)  $(basename $CERT)" k4regen/cert/SHA256SUMS || { echo "$S: certificate hash not in SHA256SUMS"; exit 1; }
CONV=$BIN/n7conv2; CHUNK=$BIN/n7chunk; [ $MODE = C ] && { CONV=$BIN/n7convc; CHUNK=$BIN/n7chunkc; }
rm -rf $W $R; mkdir -p $W $R
$CONV k4regen/reg/$S.txt $CERT $W 100 > $W/conv.out 2> $W/conv.err || { cat $W/conv.err; echo "$S: conversion FAILED"; exit 1; }
[ -s $W/pieces.txt ] || { echo "$S: no pieces"; exit 1; }
$CHUNK $S $W/pieces.txt $W/region.txt data/n7k4s/$S $R ${MAXL:-25000} > $W/chunk.txt || { echo "$S: chunk FAILED"; exit 1; }
G=$R/data/n7k4s/$S
last=$(ls $R/LRSpectrumFull/Delta5/N7K4/ck/${S}_*.lean | sort | tail -1)
awk '/^namespace Delta5.N7K4/{p=1} p' $last > $W/tail.lean
sh256 $W/pieces.txt > $W/pieces.sha256
bad=0
cmpf() { cmp -s "$1" "$2" || { echo "$S: DIFFERS from shipped: $2"; bad=1; }; }
cmpf $G/manifest.txt $D/manifest.txt; cmpf $G/region.txt $D/region.txt; cmpf $W/chunk.txt $D/chunk.txt
cmpf $W/tail.lean $D/tail.lean; cmpf $W/pieces.sha256 $D/pieces.sha256
[ $bad = 0 ] || exit 1
mv $G/ck_*.txt $D/
python3 -I k4regen/mkmats.py $D
rm -rf $R $W/pieces.txt
touch $W/PREPOK
echo "$S prep ok: $(cat $W/chunk.txt)"
