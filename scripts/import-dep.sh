#!/usr/bin/env bash
# Build the dependent Core importer and run it on a -XDependentTypes module
# at the given optimisation levels.
#
# Usage: scripts/import-dep.sh FILE [OPTLEVEL ...]   (default: 0)
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
# Build once for all examples in the full gate, or once for a standalone run.
build_dep_importer() {
  "$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
    -package ghc -package array -package binary -package bytestring -package containers \
    -i"$ROOT/importer" "$ROOT/importer/DepMain.hs" -o "$build_dir/dhcore-import-dep"
}

run_dep_example() {
  local file levels lvl libdir
  file=$1
  shift
  levels=("$@")
  if [[ ${#levels[@]} -eq 0 ]]; then
    levels=(0)
  fi
  libdir=$("$GHC" --print-libdir)
  for lvl in "${levels[@]}"; do
    echo "=== $(basename "$file") at -O$lvl (second kernel, plain + mutate) ==="
    "$build_dir/dhcore-import-dep" "$libdir" "$build_dir/import-dep-out/O$lvl" "$lvl" "$file" both
  done
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
  build_dep_importer
  run_dep_example "$@"
fi
