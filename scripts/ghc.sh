#!/usr/bin/env bash
# Run the Dependent Haskell GHC with the include paths of this project.
#
# Usage: scripts/ghc.sh <outdir-tag> [ghc arguments...]
#
# Environment:
#   DHCORE_GHC        Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DEPENDENT_BASE          Path to the dependent-base src/ directory (default:
#                           dependent-base/src inside a dependent-libraries
#                           checkout next to this repository).
#   DEPENDENT_MATH          Path to the dependent-math src/ directory (default:
#                           dependent-math/src inside the dependent-libraries
#                           checkout).
#   DEPENDENT_TRANSFORMERS  Path to the dependent-transformers src/ directory
#                           (default: dependent-transformers/src inside the
#                           dependent-libraries checkout).
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
GHC=${DHCORE_GHC:-ghc}
DEPENDENT_BASE=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
DEPENDENT_MATH=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
DEPENDENT_TRANSFORMERS=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}
tag=$1
shift
exec "$GHC" -package-env - -package base -package ghc-experimental -package ghc-internal \
  -i -i"$DEPENDENT_BASE" -i"$DEPENDENT_MATH" -i"$DEPENDENT_TRANSFORMERS" -i"$ROOT/src" -i"$ROOT/test" \
  -outputdir "$ROOT/_build/$tag" "$@"
