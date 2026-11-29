#!/usr/bin/env bash
# Build the dependent Core importer and run it on a -XDependentTypes module
# at the given optimisation levels.
#
# Usage: scripts/import-dep.sh FILE [OPTLEVEL ...]   (default: 0)
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
GHC=${DHCORE_GHC:-ghc}
file=$1
shift
levels=("$@")
if [[ ${#levels[@]} -eq 0 ]]; then
  levels=(0)
fi
"$ROOT/scripts/ghc.sh" importer-dep --make -O0 -v0 -dcore-lint -dstg-lint -package ghc -i"$ROOT/importer" \
  "$ROOT/importer/DepMain.hs" -o "$ROOT/_build/dhcore-import-dep"
libdir=$("$GHC" --print-libdir)
for lvl in "${levels[@]}"; do
  echo "=== $(basename "$file") at -O$lvl (second kernel) ==="
  "$ROOT/_build/dhcore-import-dep" "$libdir" "$ROOT/_build/import-dep-out/O$lvl" "$lvl" "$file"
  echo "=== $(basename "$file") at -O$lvl (second kernel), changed bindings ==="
  "$ROOT/_build/dhcore-import-dep" "$libdir" "$ROOT/_build/import-dep-out/O$lvl" "$lvl" "$file" mutate
done
