#!/usr/bin/env bash
# Build the Core importer and run it on a module at the given optimisation
# levels.
#
# Usage: scripts/import.sh FILE [OPTLEVEL ...]   (default: 0 1)
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
GHC=${DHCORE_GHC:-ghc}
file=$1
shift
levels=("$@")
if [[ ${#levels[@]} -eq 0 ]]; then
  levels=(0 1)
fi
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint -package ghc -i"$ROOT/importer" \
  "$ROOT/importer/Main.hs" -o "$ROOT/_build/dhcore-import"
libdir=$("$GHC" --print-libdir)
for lvl in "${levels[@]}"; do
  echo "=== $(basename "$file") at -O$lvl (plain + mutate) ==="
  out="$ROOT/_build/import-out/O$lvl"
  "$ROOT/_build/dhcore-import" "$libdir" "$out" "$lvl" "$file" both
done
