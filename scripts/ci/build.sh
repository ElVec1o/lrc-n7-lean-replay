#!/bin/bash
# Compile the listed modules one at a time with `lean` (one worker), in list order, and record each in a ledger.
# usage: build.sh LIST NAME   -> out/ledger-NAME.tsv, out/logs/<module>.log
# ledger columns: module, source sha256, olean sha256, wall seconds, peak RSS KB, job name, run id, attempt, arch
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LIST="$(realpath "$1")"; NAME="$2"
mkdir -p "$ROOT/out/logs"
LEDGER="$ROOT/out/ledger-$NAME.tsv"; : > "$LEDGER"
cd "$ROOT"
LP="$(lake env printenv LEAN_PATH)"
LEAN="$(lake env which lean)"
OUT=.lake/build/lib/lean
case "$(uname)" in Darwin) TIMEV='-l' ;; *) TIMEV='-v' ;; esac
n=0; total=$(wc -l < "$LIST" | tr -d ' ')
while read -r M; do
  n=$((n+1)); rel=${M//.//}
  mkdir -p "$OUT/${rel%/*}"
  test ! -e "$OUT/$rel.olean" || { echo "already present before its compilation: $M"; exit 1; }
  echo "[$n/$total] $M start $(date -u +%T)"
  S=$(date +%s)
  if ! LEAN_PATH="$PWD/$OUT:$LP" /usr/bin/time $TIMEV -o "$ROOT/out/time.txt" \
       "$LEAN" -R . -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$rel.lean" < /dev/null > "$ROOT/out/logs/$M.log" 2>&1; then
    cat "$ROOT/out/logs/$M.log" "$ROOT/out/time.txt"; echo "BUILD FAIL $M"; exit 1
  fi
  secs=$(( $(date +%s) - S ))
  if [ "$(uname)" = Darwin ]; then kb=$(( $(awk '/maximum resident set size/{print $1}' "$ROOT/out/time.txt") / 1024 ))
  else kb=$(awk -F': ' '/Maximum resident set size/{print $2}' "$ROOT/out/time.txt"); fi
  echo "[$n/$total] $M ok wall=${secs}s peak=$((kb/1024))MB"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$M" "$( (sha256sum "$rel.lean" 2>/dev/null || shasum -a 256 "$rel.lean") | cut -d' ' -f1)" \
    "$( (sha256sum "$OUT/$rel.olean" 2>/dev/null || shasum -a 256 "$OUT/$rel.olean") | cut -d' ' -f1)" "$secs" "$kb" "$NAME" "${GITHUB_RUN_ID:-local}" "${GITHUB_RUN_ATTEMPT:-0}" "$(uname -m)" >> "$LEDGER"
done < "$LIST"
echo "BUILD PASS $NAME ($n modules)"
