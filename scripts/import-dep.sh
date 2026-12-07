#!/usr/bin/env bash
# Build the dependent Core importer and run it on a -XDependentTypes module
# at the given optimisation levels.
#
# Usage: scripts/import-dep.sh FILE [OPTLEVEL ...]   (default: 0)
#
# Environment:
#   DHCORE_BUILD_DIR  Build output root (default: _build in the checkout).
#   DHCORE_GHC        Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DHCORE_TOOL_TAG   Compiler output tag for dhcore-import-dep (default: O0).
#   DHCORE_TOOL_OPTS  Extra GHC flags for dhcore-import-dep (default: "-O0 -dynamic-too").
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
# Build once for all examples in the full gate, or once for a standalone run.
build_dep_importer() {
  local tool_tag tool_opts
  tool_tag=${DHCORE_TOOL_TAG:-O0}
  read -r -a tool_opts <<<"${DHCORE_TOOL_OPTS:--O0 -dynamic-too}"
  "$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
    -package ghc -package array -package binary -package bytestring -package containers \
    -i"$ROOT/importer" "$ROOT/importer/DepMain.hs" -o "$build_dir/dhcore-import-dep"
}

run_dep_example() {
  local file base levels lvl libdir
  file=$1
  shift
  base=$(basename "$file" .hs)
  levels=("$@")
  if [[ ${#levels[@]} -eq 0 ]]; then
    levels=(0)
  fi
  libdir=${DHCORE_GHC_LIBDIR:-$("$GHC" --print-libdir)}
  for lvl in "${levels[@]}"; do
    echo "=== $(basename "$file") at -O$lvl (second kernel, plain + mutate) ==="
    "$build_dir/dhcore-import-dep" "$libdir" "$build_dir/import-dep-out/${base}-O$lvl" "$lvl" "$file" both
  done
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
  build_dep_importer
  run_dep_example "$@"
fi
