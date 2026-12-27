#!/bin/bash
# usage: k5_pf_job.sh "a-b" TAG    supergroups a..b of the [16,32] certificate: pfconv4 -> PF16Tab + chunk groups -> compile G modules and SG modules (ONE lean process)
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
SPEC="$1"; TAG="$2"; A=${SPEC%-*}; B=${SPEC#*-}
(cd rust/k5/pfconv4 && cargo build --release -q)
mkdir -p out/g16 out/tmp; zstd -q -d -c data/k5/pf16b.cert.zst > out/tmp/pf16b.cert
MODE=chunks SKT=3000 NS=PF16 T=4000 G=8000 OUT=out/g16 rust/k5/pfconv4/target/release/pfconv4 data/k5/l5_cur.txt out/tmp/pf16b.cert data/k5/reg/tG_*.txt 2> out/pfconv4.err; tail -4 out/pfconv4.err
MODE=tab NS=PF16 OUT=out/g16 rust/k5/pfconv4/target/release/pfconv4 data/k5/l5_cur.txt out/tmp/pf16b.cert data/k5/reg/tG_*.txt 2> out/pfconv4tab.err; tail -2 out/pfconv4tab.err   # MODE=chunks does not write PF16Tab/Der
rm -f out/tmp/pf16b.cert
D=LRSpectrumFull/Delta5/K5/Data; mkdir -p $D
cp out/g16/PF16Tab.lean $D/; sha256sum $D/PF16Tab.lean > out/pf16tab-$TAG.sha256
: > out/pflist-$TAG.txt; echo "LRSpectrumFull.Delta5.K5.Data.PF16Tab" >> out/pflist-$TAG.txt
OLS=""
for s in $(seq $A $B); do
  for g in $(seq $((s*100)) $((s*100+99))); do
    f=$(printf 'PF16G%04d' $g); [ -f out/g16/$f.lean ] || continue
    cp out/g16/$f.lean $D/; echo "LRSpectrumFull.Delta5.K5.Data.$f" >> out/pflist-$TAG.txt; OLS="$OLS LRSpectrumFull/Delta5/K5/Data/$f.olean"
  done
  f=$(printf 'PF16SG%02d' $s); echo "LRSpectrumFull.Delta5.K5.Data.$f" >> out/pflist-$TAG.txt; OLS="$OLS LRSpectrumFull/Delta5/K5/Data/$f.olean"
done
rm -rf out/g16
wc -l out/pflist-$TAG.txt
scripts/ci/build.sh out/pflist-$TAG.txt pf-$TAG
! grep -h -q "sorryAx" out/logs/*.log
( cd .lake/build/lib/lean && tar -cf - $OLS ) | zstd -q -T0 -3 -o out/ol-$TAG.tar.zst
ls -l out/ol-$TAG.tar.zst
