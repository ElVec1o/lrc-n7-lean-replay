#!/bin/bash
# build the four converter/chunker binaries (single-file rustc, no dependencies) into out/k4/bin ; cwd = repo root
set -eo pipefail
mkdir -p out/k4/bin
for b in n7convc n7chunkc n7conv2 n7chunk; do rustc -O -o out/k4/bin/$b rust/n7k4/$b.rs; done
ls -l out/k4/bin
