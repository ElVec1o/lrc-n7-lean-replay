#!/bin/bash
# usage: k5_gen_job.sh "name1,name2,..."   per region: zf5 (counted-leaf zone engine, KAPPA=1) -> certificate -> pkcut plan (sub-box cut + top skeleton)
# output: out/k5gen/<name>/{cert.zst, plan_<name>.tsv, <name>Top.lean, engine.log, ledger.tsv}.  The certificate is UNTRUSTED data: Lean decides.
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
MAXL=${MAXL:-60000}
mkdir -p rust/k5/bin out/k5gen
rustc -O --edition 2021 -o rust/k5/bin/zf5 rust/k5/zf5/zf5.rs
(cd rust/k5/pkcut && cargo build --release -q)
PKCUT=rust/k5/pkcut/target/release/pkcut
for N in ${1//,/ }; do
  RF=$(awk -F'\t' -v n="$N" '$1==n{print $3}' data/k5/regions.tsv); [ -n "$RF" ] || { echo "unknown region $N"; exit 1; }
  O=out/k5gen/$N; rm -rf "$O"; mkdir -p "$O"; S=$(date +%s)
  KAPPA=1 rust/k5/bin/zf5 data/k5/reg/$RF.txt $O/cert > $O/engine.log 2>&1 || { tail -5 $O/engine.log; echo "ENGINE FAILED $N"; exit 1; }
  grep -q 'status=COMPLETE' $O/engine.log || { tail -3 $O/engine.log; echo "ENGINE NOT COMPLETE $N"; exit 1; }
  ES=$(( $(date +%s) - S ))
  LV=$(sed -n 's/.* leaves=\([0-9]*\) .*/\1/p' $O/engine.log | head -1)
  PKFMT=k5 PKPLAN=$MAXL $PKCUT data/k5/reg/$RF.txt $O/cert $O 400 40 $N $O | tee $O/plan.log
  SH=$(sha256sum $O/cert | cut -d' ' -f1); SZ=$(stat -c %s $O/cert)
  zstd -q -T0 -6 $O/cert -o $O/cert.zst && rm -f $O/cert
  printf 'region\tleaves\tengine_s\tcert_bytes\tcert_sha256\tplan\n%s\t%s\t%s\t%s\t%s\t%s\n' "$N" "$LV" "$ES" "$SZ" "$SH" "$(tail -1 $O/plan.log)" > $O/ledger.tsv
  echo "GEN OK $N leaves=$LV engine=${ES}s"
done
