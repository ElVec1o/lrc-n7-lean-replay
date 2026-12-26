#!/bin/bash
# usage: run_items.sh "S:lo-hi,S2:lo-hi,..."   (cwd = repo root)  preps each slice once, then a pool of $WORKERS (default 4) chunk checkers.
set -uo pipefail
ITEMS=$1; W=${WORKERS:-4}
mkdir -p out/k4/rows out/k4/logs; : > out/k4/pairs.txt
for it in ${ITEMS//,/ }; do
  S=${it%%:*}; r=${it#*:}; lo=${r%-*}; hi=${r#*-}
  [ -f out/k4/work/$S/PREPOK ] || bash k4regen/prep_slice.sh $S || { echo "PREP FAILED $S"; exit 1; }
  for k in $(seq $lo $hi); do echo "$S $k" >> out/k4/pairs.txt; done
done
echo "$(wc -l < out/k4/pairs.txt) chunks, $W workers"
xargs -P $W -L1 bash k4regen/chunk_job.sh < out/k4/pairs.txt
rc=$?
cat out/k4/rows/*.tsv > out/k4/rows_all.tsv 2>/dev/null
echo "pool exit $rc; PASS rows: $(grep -c '	PASS	' out/k4/rows_all.tsv) FAIL rows: $(grep -c '	FAIL	' out/k4/rows_all.tsv)"
exit $rc
