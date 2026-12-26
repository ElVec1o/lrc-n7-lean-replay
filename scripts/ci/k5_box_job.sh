#!/bin/bash
# usage: k5_box_job.sh "name:k0-k1;name2:k0-k1" TAG   sub-boxes k0..k1 of each region: pkcut (PKROOT) -> Lean module -> compile (ONE lean process, in order)
# needs: out/gen/*/<name>/{cert.zst,plan_<name>.tsv} (artifacts of the gen jobs), the compiled base, rust/k5/pkcut.  Output: out/ol-TAG.tar.zst (oleans of the sub-box modules).
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
SPEC="$1"; TAG="$2"
(cd rust/k5/pkcut && cargo build --release -q)
PKCUT=rust/k5/pkcut/target/release/pkcut
MD=LRSpectrumFull/Delta5/Packed/Data; mkdir -p $MD out/tmp; : > out/boxlist-$TAG.txt; : > out/gen-ledger-$TAG.tsv
for item in ${SPEC//;/ }; do
  N=${item%%:*}; R=${item##*:}; K0=${R%-*}; K1=${R#*-}
  RF=$(awk -F'\t' -v n="$N" '$1==n{print $3}' data/k5/regions.tsv)
  G=$(dirname "$(ls out/gen/*/$N/cert.zst | head -1)"); [ -f "$G/plan_$N.tsv" ] || { echo "no plan for $N"; exit 1; }
  zstd -q -d -c $G/cert.zst > out/tmp/$N.cert
  cat $G/ledger.tsv | tail -1 >> out/gen-ledger-$TAG.tsv
  for k in $(seq $K0 $K1); do
    node=$(awk -F'\t' -v k=$k '$1==k{print $2}' $G/plan_$N.tsv); [ -n "$node" ] || { echo "no sub-box $k of $N"; exit 1; }
    rm -rf out/tmp/o; PKROOT=$node PKFMT=k5 $PKCUT data/k5/reg/$RF.txt out/tmp/$N.cert out/tmp/o 400 40 ${N}S$k $MD
    cat out/tmp/o/summary.txt >> out/pkconv-$TAG.txt
    echo "LRSpectrumFull.Delta5.Packed.Data.${N}S$k" >> out/boxlist-$TAG.txt
  done
  rm -f out/tmp/$N.cert
done
if grep -l -w -E 'sorry|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe|partial|opaque|skipKernelTC' $MD/*S[0-9]*.lean 2>/dev/null | head -1 | grep .; then echo "FORBIDDEN WORD in a generated module"; exit 1; fi
wc -l out/boxlist-$TAG.txt
scripts/ci/build.sh out/boxlist-$TAG.txt box-$TAG
# a sub-box theorem must depend on the standard axioms only (the generated module ends with #print axioms)
grep -h "depends on axioms" out/logs/*.log | sed 's/.*\[//; s/\].*//' | sort | uniq -c | tee out/axioms-seen-$TAG.txt
! grep -h -q "sorryAx" out/logs/*.log
( cd .lake/build/lib/lean && tar -cf - $(sed 's#^#/#; s#\.#/#g; s#^/##; s#$#.olean#' ../../../../out/boxlist-$TAG.txt) ) | zstd -q -T0 -3 -o out/ol-$TAG.tar.zst
ls -l out/ol-$TAG.tar.zst
