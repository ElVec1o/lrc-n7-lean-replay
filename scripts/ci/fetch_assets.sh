#!/bin/bash
# Optional data files too large for git history (over 50 MB) are release assets of a pre-release of THIS repository (no Zenodo hook).
# assets.txt lines: <asset name> <sha256> <destination path under the repo>.  Empty today: all data is in git or generated.
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
[ -s assets.txt ] || { echo "no external assets"; exit 0; }
while read -r name sha dest; do
  [ -z "$name" ] && continue
  mkdir -p "$(dirname "$dest")"
  gh release download data-assets --repo "$GITHUB_REPOSITORY" --pattern "$name" --output "$dest" --clobber
  echo "$sha  $dest" | sha256sum -c -
done < assets.txt
