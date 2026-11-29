#!/usr/bin/env bash
# Run the Dependent Haskell GHC with the include paths of this project.
#
# Usage: scripts/ghc.sh <outdir-tag> [ghc arguments...]
#
# Environment:
#   DHCORE_GHC        Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DEPENDENT_BASE    Path to the dependent-base src/ directory (default: a
#                     dependent-base checkout next to this repository).
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
GHC=${DHCORE_GHC:-ghc}
DEPENDENT_BASE=${DEPENDENT_BASE:-$ROOT/../dependent-base/src}
tag=$1
shift
exec "$GHC" -package-env - -package base -package ghc-experimental -package ghc-internal \
  -i -i"$DEPENDENT_BASE" -i"$ROOT/src" -i"$ROOT/test" \
  -outputdir "$ROOT/_build/$tag" "$@"
