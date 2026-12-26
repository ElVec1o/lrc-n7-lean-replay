#!/bin/bash
# usage: chunk_job.sh SLICE K   (cwd = repo root; after prep_slice.sh SLICE; env LEAN_PATH base is set here)
# 1. ck file hash against the ledger  2. gen_chunk.py -> Lean module (+ sem file, compared with the shipped one)
# 3. ONE lean process compiles the module (every .chk theorem is `decide +kernel`); the .olean is kept, the .lean and ck file are deleted.
set -uo pipefail
S=$1; K=$2; KK=$(printf %04d $K); NAME=${S}_$KK; OUT=out/k4; D=data/n7k4s/$S
mkdir -p $OUT/rows $OUT/logs
ROW=$OUT/rows/$NAME.tsv
grep -q "	PASS	" $ROW 2>/dev/null && { echo "$NAME already PASS"; exit 0; }
MODE=$(awk -v s=$S '$1==s{print $3}' k4regen/slices.txt); DIR=F; [ $MODE = C ] && DIR=FC
read -r k file npieces ntok leaves idhi idlo deps < <(awk -v k=$K '$1==k' $D/manifest.txt)
deps2=$(echo "$deps" | tr -d ' ')
sh256() { (sha256sum "$1" 2>/dev/null || shasum -a 256 "$1") | cut -d' ' -f1; }
fail() { printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\tFAIL\t%s\n' "$NAME" "$leaves" "${sha:-?}" "${sem:-?}" "${rc:-?}" "${secs:-0}" "${kb:-0}" "-" "$1" > $ROW; echo "FAIL $NAME: $1"; exit 1; }
sha=$(sh256 $D/$file | cut -c1-12)
want=$(awk -F'\t' -v n=$NAME '$1==n{print $5}' k4regen/ledger_ck.tsv)
[ "$sha" = "$want" ] || fail "ck sha12 $sha != ledger $want"
python3 -I k4regen/gen_chunk.py $D/$file $S $K "$deps2" $MODE . > $OUT/logs/$NAME.gen 2>&1 || fail "gen_chunk failed"
sem=SAME; git diff --quiet -- $D/sem_$KK.txt || sem=DIFF
[ $sem = SAME ] || fail "regenerated sem file differs from the shipped one"
M=LRSpectrumFull/Delta5/N7K4S/$DIR/$NAME; OL=.lake/build/lib/lean
mkdir -p $OL/$(dirname $M)
case "$(uname)" in Darwin) TV=-l ;; *) TV=-v ;; esac
t0=$(date +%s)
LEAN_PATH="$PWD/$OL${LEAN_PATH_EXTRA:+:$LEAN_PATH_EXTRA}" /usr/bin/time $TV -o $OUT/logs/$NAME.time lean -R . -o $OL/$M.olean $M.lean < /dev/null > $OUT/logs/$NAME.log 2>&1
rc=$?; secs=$(( $(date +%s) - t0 ))
if [ "$(uname)" = Darwin ]; then kb=$(( $(awk '/maximum resident set size/{print $1}' $OUT/logs/$NAME.time) / 1024 )); else kb=$(awk -F': ' '/Maximum resident set size/{print $2}' $OUT/logs/$NAME.time); fi
[ $rc = 0 ] || { tail -5 $OUT/logs/$NAME.log; fail "lean exit $rc"; }
if grep -qiE "error|sorry" $OUT/logs/$NAME.log; then fail "error/sorry in lean log"; fi
[ -s $OL/$M.olean ] || fail "no olean"
printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\tPASS\t%s\n' "$NAME" "$leaves" "$sha" "$sem" "$rc" "$secs" "$kb" "$(sh256 $OL/$M.olean)" "${GITHUB_RUN_ID:-local}" > $ROW
rm -f $M.lean $D/$file
echo "PASS $NAME leaves=$leaves secs=$secs peak=$((kb/1024))MB"
