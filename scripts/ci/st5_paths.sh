#!/bin/bash
# check: the St(4)/St(5) data modules under K5/StFast/Data read their .sfb files from data/st5base/sfb (repository-relative, read from the working directory).
# In the development tree they carry the absolute path of the development machine; in this repository that prefix was replaced by data/st5base/sfb (the only edit).
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
! grep -rl '/Users/' LRSpectrumFull/Delta5/K5/StFast LRSpectrumFull/Delta5/K6/Fast3 || { echo "absolute path left in a module"; exit 1; }
n=$(grep -rhoE 'data/st5base/sfb/[A-Za-z0-9_]+\.sfb' LRSpectrumFull/Delta5/K5/StFast/Data | sort -u | wc -l); echo "sfb files named by modules: $n"
for p in $(grep -rhoE 'data/st5base/sfb/[A-Za-z0-9_]+\.sfb' LRSpectrumFull/Delta5/K5/StFast/Data | sort -u); do test -f "$p" || { echo "missing $p"; exit 1; }; done
