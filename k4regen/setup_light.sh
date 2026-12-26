#!/bin/bash
# runner setup for the chunk jobs: disk space, swap, the Lean toolchain named in lean-toolchain.  NO Mathlib and no cache (chunk modules import only Core/Fast/CCore).
set -eo pipefail
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL
sudo fallocate -l 8G /swap_ci && sudo chmod 600 /swap_ci && sudo mkswap /swap_ci >/dev/null && sudo swapon /swap_ci
[ -x /usr/bin/time ] || { sudo apt-get update -qq && sudo apt-get install -y -qq time; }
command -v zstd >/dev/null || { sudo apt-get update -qq && sudo apt-get install -y -qq zstd; }
curl -sSfL --retry 6 --retry-delay 10 --retry-all-errors https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"; echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
elan toolchain install "$(cat lean-toolchain)"
lean --version; rustc --version; nproc; free -g; df -h .
test ! -e .lake/build/lib/lean/LRSpectrumFull
