#!/usr/bin/env bash
# Build the Core importer and run it on a module at the given optimisation
# levels.
#
# Usage: scripts/import.sh FILE [OPTLEVEL ...]   (default: 0 1)
#
# Environment:
#   DHCORE_BUILD_DIR  Build output root (default: _build in the checkout).
#   DHCORE_GHC        Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DHCORE_TOOL_TAG   Compiler output tag for dhcore-import (default: O0).
#   DHCORE_TOOL_OPTS  Extra GHC flags for dhcore-import (default: "-O0 -dynamic-too").
#   DHCORE_SKIP_BUILD Set to 1 when dhcore-import is already built.
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
file=$1
shift
levels=("$@")
if [[ ${#levels[@]} -eq 0 ]]; then
  levels=(0 1)
fi
if [[ "${DHCORE_SKIP_BUILD:-0}" -ne 1 ]]; then
  tool_tag=${DHCORE_TOOL_TAG:-O0}
  read -r -a tool_opts <<<"${DHCORE_TOOL_OPTS:--O0 -dynamic-too}"
  "$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 -package ghc -i"$ROOT/importer" \
    "$ROOT/importer/Main.hs" -o "$build_dir/dhcore-import"
fi
libdir=$("$GHC" --print-libdir)
base=$(basename "$file" .hs)
for lvl in "${levels[@]}"; do
  echo "=== $(basename "$file") at -O$lvl (plain + mutate) ==="
  out="$build_dir/import-out/${base}-O$lvl"
  "$build_dir/dhcore-import" "$libdir" "$out" "$lvl" "$file" both
done
