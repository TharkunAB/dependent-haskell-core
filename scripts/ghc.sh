#!/usr/bin/env bash
# Run the Dependent Haskell GHC with the include paths of this project.
#
# Usage: scripts/ghc.sh <outdir-tag> [ghc arguments...]
#
# Environment:
#   DHCORE_BUILD_DIR  Build output root (default: _build in the checkout).
#   DHCORE_JOBS       Parallelism for --make when -j is omitted (default: 8).
#   DHCORE_PACKAGE_DB  Optional Cabal package database for the sibling libraries.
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
#   DHCORE_LIB              Path to the src/ directory of the local library
#                           dhcore-lib (default: dhcore-lib/src in this
#                           checkout).
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
DEPENDENT_BASE=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
DEPENDENT_MATH=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
DEPENDENT_TRANSFORMERS=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}
DHCORE_LIB=${DHCORE_LIB:-$ROOT/dhcore-lib/src}
tag=$1
shift
jobs_flag=()
has_make=0
has_j=0
for arg in "$@"; do
  case "$arg" in
    --make) has_make=1 ;;
    -j*) has_j=1 ;;
  esac
done
if [[ "$has_make" -eq 1 && "$has_j" -eq 0 ]]; then
  jobs_flag=("-j${DHCORE_JOBS:-8}")
fi
if [[ -n ${DHCORE_PACKAGE_DB:-} ]]; then
  dependencies=(-package-db "$DHCORE_PACKAGE_DB" -package dependent-base -package dependent-math -package dependent-transformers)
else
  dependencies=(-i"$DEPENDENT_BASE" -i"$DEPENDENT_MATH" -i"$DEPENDENT_TRANSFORMERS")
fi
# Use -hidir/-odir/-gbcdir instead of -outputdir: -outputdir implies -stubdir,
# which GHC hashes into IfaceCppOptions.ifaceCppIncludes and prevents warm
# _build caches seeded from another worktree from hitting Self-Recomp.
# Pass -fwrite-totality so sibling dependent-libraries modules with TOTAL
# pragmas (for example Data.Relation.WellFounded.Dependent) verify when
# compiled from source.
exec "$GHC" -package-env - -package base -package ghc-experimental -package ghc-internal \
  -fwrite-totality -i "${dependencies[@]}" -i"$DHCORE_LIB" -i"$ROOT/src" -i"$ROOT/test" \
  -hidir "$build_dir/$tag" -odir "$build_dir/$tag" -gbcdir "$build_dir/$tag" \
  "${jobs_flag[@]}" "$@"
