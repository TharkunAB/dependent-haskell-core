#!/usr/bin/env bash
# Check real modules from dependent-libraries and this repository with the
# dependent Core importer, in plain, omit, and mutation modes.
#
# Usage: scripts/import-selfhost.sh
#
# Environment:
#   DHCORE_GHC              Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DEPENDENT_BASE          Path to dependent-base/src (default: sibling checkout).
#   DEPENDENT_MATH          Path to dependent-math/src (default: sibling checkout).
#   DEPENDENT_CONTAINERS    Path to dependent-containers/src (default: sibling checkout).
#   DEPENDENT_TRANSFORMERS  Path to dependent-transformers/src (default: sibling checkout).
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
GHC=${DHCORE_GHC:-ghc}
DEPENDENT_BASE=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
DEPENDENT_MATH=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
DEPENDENT_CONTAINERS=${DEPENDENT_CONTAINERS:-$ROOT/../dependent-libraries/dependent-containers/src}
DEPENDENT_TRANSFORMERS=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}

"$ROOT/scripts/ghc.sh" importer-dep --make -O0 -v0 -dcore-lint -dstg-lint -package ghc -i"$ROOT/importer" \
  "$ROOT/importer/DepMain.hs" -o "$ROOT/_build/dhcore-import-dep"
libdir=$("$GHC" --print-libdir)
mkdir -p "$ROOT/_build/import-selfhost/O0" "$ROOT/_build/import-selfhost/O1"

total_modules=0
total_checked=0
total_rejected=0

# check_module LABEL OPTLEVEL MIN_CHECKED FILE
check_module() {
  local label=$1 opt=$2 min_checked=$3 file=$4
  local out mut_out checked failed outside rejected accepted
  out=$("$ROOT/_build/dhcore-import-dep" \
    -I "$DEPENDENT_BASE" -I "$DEPENDENT_MATH" -I "$DEPENDENT_CONTAINERS" -I "$DEPENDENT_TRANSFORMERS" -I "$ROOT/src" \
    "$libdir" "$ROOT/_build/import-selfhost/O$opt" "$opt" "$file") || {
    echo "FAIL $label (-O$opt)"
    echo "$out"
    exit 1
  }
  read -r checked failed outside < <(
    awk '/ checked, [0-9]+ failed, [0-9]+ outside the subset$/ { print $1, $3, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${checked:-}" || "$failed" -ne 0 || "$checked" -lt "$min_checked" ]]; then
    echo "FAIL $label (-O$opt): expected >= $min_checked checked and 0 failed, got: ${checked:-?} checked, ${failed:-?} failed"
    echo "$out"
    exit 1
  fi
  mut_out=$("$ROOT/_build/dhcore-import-dep" \
    -I "$DEPENDENT_BASE" -I "$DEPENDENT_MATH" -I "$DEPENDENT_CONTAINERS" -I "$DEPENDENT_TRANSFORMERS" -I "$ROOT/src" \
    "$libdir" "$ROOT/_build/import-selfhost/O$opt" "$opt" "$file" mutate) || {
    echo "FAIL $label (-O$opt mutate)"
    echo "$mut_out"
    exit 1
  }
  read -r rejected accepted < <(
    awk '/ changed bindings rejected, [0-9]+ accepted,/ { print $1, $5 }' <<<"$mut_out" | tail -n 1
  )
  if [[ -z "${rejected:-}" || "$accepted" -ne 0 ]]; then
    echo "FAIL $label (-O$opt mutate): expected 0 accepted, got: ${rejected:-?} rejected, ${accepted:-?} accepted"
    echo "$mut_out"
    exit 1
  fi
  echo "PASS $label (-O$opt): $checked checked, $outside outside, $rejected mutated rejected"
  total_modules=$((total_modules + 1))
  total_checked=$((total_checked + checked))
  total_rejected=$((total_rejected + rejected))
}

# check_module_omit LABEL MIN_CHECKED FILE
check_module_omit() {
  local label=$1 min_checked=$2 file=$3
  local out checked failed outside
  out=$("$ROOT/_build/dhcore-import-dep" \
    -I "$DEPENDENT_BASE" -I "$DEPENDENT_MATH" -I "$DEPENDENT_CONTAINERS" -I "$DEPENDENT_TRANSFORMERS" -I "$ROOT/src" \
    "$libdir" "$ROOT/_build/import-selfhost/O0" 0 "$file" omit) || {
    echo "FAIL $label (-O0 omit)"
    echo "$out"
    exit 1
  }
  read -r checked failed outside < <(
    awk '/ checked, [0-9]+ failed, [0-9]+ outside the subset$/ { print $1, $3, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${checked:-}" || "$failed" -ne 0 || "$checked" -lt "$min_checked" ]]; then
    echo "FAIL $label (-O0 omit): expected >= $min_checked checked and 0 failed, got: ${checked:-?} checked, ${failed:-?} failed"
    echo "$out"
    exit 1
  fi
  echo "PASS $label (-O0 omit): $checked checked, $outside outside"
  total_modules=$((total_modules + 1))
  total_checked=$((total_checked + checked))
}

echo "=== real-world self-hosting milestones (second kernel) ==="

# 100%-checked modules from dependent-base, dependent-math, and dependent-containers (-O0 and -O1).
for opt in 0 1; do
  check_module "Data.Ord.Dependent" "$opt" 1 "$DEPENDENT_BASE/Data/Ord/Dependent.hs"
  check_module "Data.Bool.Dependent" "$opt" 16 "$DEPENDENT_BASE/Data/Bool/Dependent.hs"
  check_module "Data.Either.Dependent.Internal" "$opt" 9 "$DEPENDENT_BASE/Data/Either/Dependent/Internal.hs"
  check_module "Data.Maybe.Dependent.Internal" "$opt" 9 "$DEPENDENT_BASE/Data/Maybe/Dependent/Internal.hs"
  check_module "Data.Maybe.Dependent" "$opt" 7 "$DEPENDENT_BASE/Data/Maybe/Dependent.hs"
  check_module "Data.Tuple.Dependent.Internal" "$opt" 13 "$DEPENDENT_BASE/Data/Tuple/Dependent/Internal.hs"
  check_module "Data.List.Dependent" "$opt" 6 "$DEPENDENT_BASE/Data/List/Dependent.hs"
  check_module "Data.Iso.Dependent.Internal" "$opt" 12 "$DEPENDENT_MATH/Data/Iso/Dependent/Internal.hs"
  check_module "Data.Relation.Dependent.Internal" "$opt" 2 "$DEPENDENT_MATH/Data/Relation/Dependent/Internal.hs"
  check_module "Data.Algebra.Dependent.Internal" "$opt" 2 "$DEPENDENT_MATH/Data/Algebra/Dependent/Internal.hs"
  check_module "Data.Heap.Dependent.Internal" "$opt" 2 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent/Internal.hs"
  check_module "Data.List.Sorted.Dependent.Internal" "$opt" 3 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent/Internal.hs"
done

# Real-world milestones from dependent-libraries and DHCore (-O0, plus -O1 for Chain).
# Order puts upstream dependencies first so -O0 .hi unfoldings populate cleanly.
check_module "Data.Type.Equality.Dependent" 0 12 "$DEPENDENT_BASE/Data/Type/Equality/Dependent.hs"
check_module "Data.Nat.Dependent.Internal" 0 20 "$DEPENDENT_BASE/Data/Nat/Dependent/Internal.hs"
check_module "Data.Decision" 0 17 "$DEPENDENT_BASE/Data/Decision.hs"
check_module "Data.Fin.Dependent" 0 7 "$DEPENDENT_BASE/Data/Fin/Dependent.hs"
check_module "Data.Vec.Dependent" 0 13 "$DEPENDENT_BASE/Data/Vec/Dependent.hs"
check_module_omit "Data.Vec.Dependent" 17 "$DEPENDENT_BASE/Data/Vec/Dependent.hs"
check_module "Data.Vec.Dependent.Properties" 0 1 "$DEPENDENT_BASE/Data/Vec/Dependent/Properties.hs"
check_module "Data.Nat.Dependent.Properties" 0 20 "$DEPENDENT_BASE/Data/Nat/Dependent/Properties.hs"
check_module "Data.List.Dependent.Properties" 0 5 "$DEPENDENT_BASE/Data/List/Dependent/Properties.hs"
check_module_omit "Data.List.Dependent.All" 6 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
check_module "Data.Either.Dependent" 0 7 "$DEPENDENT_BASE/Data/Either/Dependent.hs"
check_module "Data.Tuple.Dependent" 0 14 "$DEPENDENT_BASE/Data/Tuple/Dependent.hs"
check_module "Data.List.NonEmpty.Dependent.Internal" 0 6 "$DEPENDENT_BASE/Data/List/NonEmpty/Dependent/Internal.hs"
check_module "Data.List.NonEmpty.Dependent" 0 3 "$DEPENDENT_BASE/Data/List/NonEmpty/Dependent.hs"
check_module "Data.Function.Dependent" 0 3 "$DEPENDENT_BASE/Data/Function/Dependent.hs"
check_module "Data.List.Thinning.Dependent.Internal" 0 6 "$DEPENDENT_MATH/Data/List/Thinning/Dependent/Internal.hs"
check_module_omit "Data.List.Thinning.Dependent.Internal" 8 "$DEPENDENT_MATH/Data/List/Thinning/Dependent/Internal.hs"
check_module "Data.List.Thinning.Dependent" 0 24 "$DEPENDENT_MATH/Data/List/Thinning/Dependent.hs"
check_module_omit "Data.List.Env.Dependent.Internal" 1 "$DEPENDENT_MATH/Data/List/Env/Dependent/Internal.hs"
check_module "Data.Nat.Order.Dependent" 0 32 "$DEPENDENT_MATH/Data/Nat/Order/Dependent.hs"
check_module "Data.Iso.Dependent" 0 28 "$DEPENDENT_MATH/Data/Iso/Dependent.hs"
check_module "Data.Relation.Dependent" 0 15 "$DEPENDENT_MATH/Data/Relation/Dependent.hs"
check_module "Data.Algebra.Dependent" 0 22 "$DEPENDENT_MATH/Data/Algebra/Dependent.hs"
check_module "Data.Lattice.Order.Dependent" 0 23 "$DEPENDENT_MATH/Data/Lattice/Order/Dependent.hs"
check_module "Data.Lattice.FixedPoint.Dependent.Internal" 0 1 "$DEPENDENT_MATH/Data/Lattice/FixedPoint/Dependent/Internal.hs"
check_module "Data.Category.Dependent.Internal" 0 9 "$DEPENDENT_MATH/Data/Category/Dependent/Internal.hs"
check_module "Data.Category.Dependent" 0 2 "$DEPENDENT_MATH/Data/Category/Dependent.hs"
check_module "Data.NatMap.Dependent.Internal" 0 24 "$DEPENDENT_CONTAINERS/Data/NatMap/Dependent/Internal.hs"
check_module "Data.NatMap.Dependent" 0 34 "$DEPENDENT_CONTAINERS/Data/NatMap/Dependent.hs"
check_module "Data.NatSet.Dependent.Internal" 0 17 "$DEPENDENT_CONTAINERS/Data/NatSet/Dependent/Internal.hs"
check_module "Data.NatSet.Dependent" 0 20 "$DEPENDENT_CONTAINERS/Data/NatSet/Dependent.hs"
check_module "Data.Tree.Dependent.Internal" 0 11 "$DEPENDENT_CONTAINERS/Data/Tree/Dependent/Internal.hs"
check_module "Data.Trie.Dependent.Internal" 0 23 "$DEPENDENT_CONTAINERS/Data/Trie/Dependent/Internal.hs"
check_module "Data.Tree.BST.Dependent.Internal" 0 9 "$DEPENDENT_CONTAINERS/Data/Tree/BST/Dependent/Internal.hs"
check_module "Data.Tree.BST.Dependent" 0 2 "$DEPENDENT_CONTAINERS/Data/Tree/BST/Dependent.hs"
check_module "Data.Heap.Dependent" 0 1 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent.hs"
check_module "Data.List.Sorted.Dependent" 0 3 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent.hs"
check_module "Data.Deque.Dependent" 0 1 "$DEPENDENT_CONTAINERS/Data/Deque/Dependent.hs"
check_module "Data.Graph.Dependent" 0 9 "$DEPENDENT_CONTAINERS/Data/Graph/Dependent.hs"
check_module "Data.Sequence.Dependent" 0 10 "$DEPENDENT_CONTAINERS/Data/Sequence/Dependent.hs"
check_module "Control.Monad.Chain.Dependent" 0 16 "$DEPENDENT_TRANSFORMERS/Control/Monad/Chain/Dependent.hs"
check_module "Control.Monad.Chain.Dependent" 1 18 "$DEPENDENT_TRANSFORMERS/Control/Monad/Chain/Dependent.hs"
check_module "Control.Monad.Trans.Writer.Dependent" 0 2 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Writer/Dependent.hs"
check_module "DHCore.Type" 0 16 "$ROOT/src/DHCore/Type.hs"
check_module "DHCore.Subst" 0 14 "$ROOT/src/DHCore/Subst.hs"
check_module "DHCore.Dep.Syntax" 0 61 "$ROOT/src/DHCore/Dep/Syntax.hs"
check_module "DHCore.Dep.Sig" 0 11 "$ROOT/src/DHCore/Dep/Sig.hs"
check_module "DHCore.Dep.Untyped" 0 16 "$ROOT/src/DHCore/Dep/Untyped.hs"
check_module "DHCore.Dep.Ends" 0 32 "$ROOT/src/DHCore/Dep/Ends.hs"
check_module "DHCore.Dep.Step" 0 6 "$ROOT/src/DHCore/Dep/Step.hs"
check_module "DHCore.Dep.Typing" 0 7 "$ROOT/src/DHCore/Dep/Typing.hs"
check_module "DHCore.Dep.Roles" 0 24 "$ROOT/src/DHCore/Dep/Roles.hs"
check_module "DHCore.Dep.Context" 0 1 "$ROOT/src/DHCore/Dep/Context.hs"
check_module_omit "DHCore.Dep.Context" 20 "$ROOT/src/DHCore/Dep/Context.hs"

echo "PASS selfhost: $total_modules runs, $total_checked bindings checked (0 failed), $total_rejected mutated rejected"
