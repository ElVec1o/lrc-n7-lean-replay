#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# setup_fast.sh : same end state as setup.sh (swap, elan, Lean toolchain, prebuilt Mathlib from the official cache; none of our compiled files), with the measured waste removed:
#   1. no `rm -rf` of dotnet / android / ghc / CodeQL (measured 115-123 s per job; the runner has 145 GB, 85 GB free after the removal, about 60 GB free before it); done only if less than 40 GB are free,
#   2. swap file created in the background while the other steps run,
#   3. the nine lake packages are fetched at the exact manifest revision with `git fetch --depth 1` (in parallel with the elan installation) instead of full clones by lake (mathlib clone 39 s),
#   4. `lake exe cache get` unchanged.  If lake refuses the pre-placed packages, the packages directory is removed and the classic path runs (fallback, reported as FALLBACK).
# Prints TICK lines (seconds since start) so that the saving is visible in the log.
set -eo pipefail
T0=$(date +%s.%N); tick() { awk -v a="$(date +%s.%N)" -v b="$T0" -v l="$1" 'BEGIN{printf "TICK %-34s %7.1f s\n", l, a-b}'; }
tick start; SF=/tmp/sf; mkdir -p $SF
AV=$(df -BG --output=avail . | tail -1 | tr -dc 0-9)
if [ "${AV:-0}" -lt 40 ]; then echo "only ${AV} GB free: removing preinstalled SDKs"; sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL; tick "rm_sdks"; else echo "free disk ${AV} GB: no removal"; fi
( sudo fallocate -l 8G /swap_ci && sudo chmod 600 /swap_ci && sudo mkswap /swap_ci >/dev/null && sudo swapon /swap_ci ) > $SF/swap.log 2>&1 & SWP=$!
[ -x /usr/bin/time ] || { sudo apt-get update -qq && sudo apt-get install -y -qq time; }
( curl -sSfL --retry 6 --retry-delay 10 --retry-all-errors https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none > $SF/elan.log 2>&1 ) & ELP=$!
python3 -I - > $SF/pkgs.txt <<'PY'
import json
for p in json.load(open('lake-manifest.json'))['packages']:
    if p.get('type') == 'git': print(p['name'], p['url'], p['rev'])
PY
mkdir -p .lake/packages; PF=""
while read -r NM URL REV; do
  ( set -e; D=".lake/packages/$NM"; rm -rf "$D"; mkdir -p "$D"; git -C "$D" init -q; git -C "$D" remote add origin "$URL"
    for a in 1 2 3; do git -C "$D" fetch -q --depth 1 origin "$REV" && break; sleep 5; done
    git -C "$D" checkout -q --detach FETCH_HEAD; [ "$(git -C "$D" rev-parse HEAD)" = "$REV" ] ) > "$SF/pk_$NM.log" 2>&1 & PF="$PF $!"
done < $SF/pkgs.txt
for p in $PF; do wait "$p" || echo "package fetch failed (pid $p), lake will repair it"; done
tick "packages_fetched"
wait "$ELP"; cat $SF/elan.log | tail -2; tick "elan"
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"; export PATH="$HOME/.elan/bin:$PATH"
lake --version; tick "toolchain"
if ! lake exe cache get; then echo "FALLBACK: lake refused the pre-placed packages, classic path"; rm -rf .lake/packages; lake exe cache get; fi
tick "cache_get"
wait "$SWP"; cat $SF/swap.log; tick "swap"
test ! -e .lake/build/lib/lean/LRSpectrumFull   # none of our compiled files may exist before the build
lean --version; nproc; free -g; df -h .; lscpu | grep -i 'model name' || true
tick "done"
