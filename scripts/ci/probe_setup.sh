#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# probe_setup.sh old|new : timed runner setup.  old = the commands of setup.sh with a TICK after every step (each `rm -rf` separately); new = setup_fast.sh.  Then the first and the second `import Mathlib` load of lean (cold / warm page cache).
# Prints TICK lines; nothing of the project is built.  Used by the `probe` job of replay-st7r-recipe.yml (cells=probe).
set -eo pipefail
V="${1:?old|new}"; T0=$(date +%s.%N); tick() { awk -v a="$(date +%s.%N)" -v b="$T0" -v l="$1" 'BEGIN{printf "TICK %-34s %7.1f s\n", l, a-b}'; }
echo "variant $V host $(lscpu | grep -i 'model name' | head -1 | sed 's/.*: *//') nproc $(nproc)"; df -h . | tail -1; tick start
if [ "$V" = old ]; then
  for d in /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL; do sudo rm -rf "$d"; tick "rm $d"; done
  sudo fallocate -l 8G /swap_ci; tick fallocate; sudo chmod 600 /swap_ci; sudo mkswap /swap_ci >/dev/null; tick mkswap; sudo swapon /swap_ci; tick swapon
  [ -x /usr/bin/time ] || { sudo apt-get update -qq && sudo apt-get install -y -qq time; }; tick "time_binary"
  curl -sSfL --retry 6 --retry-delay 10 --retry-all-errors https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none > /tmp/elan.log 2>&1; tick elan_init
  echo "$HOME/.elan/bin" >> "$GITHUB_PATH"; export PATH="$HOME/.elan/bin:$PATH"
  lake --version; tick "lake_version (toolchain install)"
  lake exe cache get > /tmp/cache.log 2>&1; tick "lake_exe_cache_get (clone+cache)"
  test ! -e .lake/build/lib/lean/LRSpectrumFull; lean --version; nproc; free -g; df -h .; lscpu | grep -i 'model name' || true; tick "done"
else
  bash scripts/ci/setup_fast.sh
  export PATH="$HOME/.elan/bin:$PATH"
fi
df -h . | tail -1
printf 'import Mathlib\n#eval 1+1\n' > /tmp/T.lean
lake env lean /tmp/T.lean; tick "import_mathlib_first"
lake env lean /tmp/T.lean; tick "import_mathlib_second"
( cd .lake/packages/mathlib && git rev-parse HEAD && git remote get-url origin && (git rev-list --count HEAD 2>/dev/null || true) ) || true
du -sh .lake/packages 2>/dev/null | tail -1
tick "end"
