#!/usr/bin/env bash
# Build the dependent Core importer and run it on a -XDependentTypes module
# at the given optimisation levels.
#
# Usage: scripts/import-dep.sh FILE [OPTLEVEL ...]   (default: 0)
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
file=$1
shift
levels=("$@")
if [[ ${#levels[@]} -eq 0 ]]; then
  levels=(0)
fi
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint -package ghc -i"$ROOT/importer" \
  "$ROOT/importer/DepMain.hs" -o "$build_dir/dhcore-import-dep"
libdir=$("$GHC" --print-libdir)
for lvl in "${levels[@]}"; do
  echo "=== $(basename "$file") at -O$lvl (second kernel, plain + mutate) ==="
  "$build_dir/dhcore-import-dep" "$libdir" "$build_dir/import-dep-out/O$lvl" "$lvl" "$file" both
done
