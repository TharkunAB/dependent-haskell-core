#!/usr/bin/env bash
# Check real modules from dependent-libraries and this repository with the
# dependent Core importer, in plain+mutate ("both") and omit modes. Runs the
# -O0 and -O1 suites in parallel against disjoint output directories.
# These checks count typing and mutation results, so skip evaluation of closed values.
#
# Usage: scripts/import-selfhost.sh
#
# Environment:
#   DHCORE_GHC              Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DEPENDENT_BASE          Path to dependent-base/src (default: sibling checkout).
#   DEPENDENT_MATH          Path to dependent-math/src (default: sibling checkout).
#   DEPENDENT_CONTAINERS    Path to dependent-containers/src (default: sibling checkout).
#   DEPENDENT_TRANSFORMERS  Path to dependent-transformers/src (default: sibling checkout).
#   DEPENDENT_MTL           Path to dependent-mtl/src (default: sibling checkout).
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
DEPENDENT_BASE=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
DEPENDENT_MATH=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
DEPENDENT_CONTAINERS=${DEPENDENT_CONTAINERS:-$ROOT/../dependent-libraries/dependent-containers/src}
DEPENDENT_TRANSFORMERS=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}
DEPENDENT_MTL=${DEPENDENT_MTL:-$ROOT/../dependent-libraries/dependent-mtl/src}

# Recursive groups can produce large typing derivations. Optimize the host
# checker independently of the input module optimization level.
"$ROOT/scripts/ghc.sh" O2 --make -O2 -rtsopts -v0 -dcore-lint -dstg-lint \
  -package ghc -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepMain.hs" -o "$build_dir/dhcore-selfhost"
libdir=$("$GHC" --print-libdir)
mkdir -p "$build_dir/import-selfhost/O0" "$build_dir/import-selfhost/O1"

WORK=$(mktemp -d)
trap 'rm -rf -- "$WORK"' EXIT

# check_module STATS_FILE LABEL OPTLEVEL MIN_CHECKED FILE
check_module() {
  local stats=$1 label=$2 opt=$3 min_checked=$4 file=$5
  local out checked failed outside rejected accepted
  out=$("$build_dir/dhcore-selfhost" +RTS -M10500m -F1.25 -A4m -RTS --no-eval \
    -I "$DEPENDENT_BASE" -I "$DEPENDENT_MATH" -I "$DEPENDENT_CONTAINERS" -I "$DEPENDENT_TRANSFORMERS" -I "$DEPENDENT_MTL" -I "$ROOT/src" \
    "$libdir" "$build_dir/import-selfhost/O$opt" "$opt" "$file" both) || {
    echo "FAIL $label (-O$opt)"
    echo "$out"
    echo "$label" >>"$stats.failed"
    return 0
  }
  read -r checked failed outside < <(
    awk '/ checked, [0-9]+ failed, [0-9]+ outside the subset$/ { print $1, $3, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${checked:-}" || "$failed" -ne 0 || "$checked" -lt "$min_checked" ]]; then
    echo "FAIL $label (-O$opt): expected >= $min_checked checked and 0 failed, got: ${checked:-?} checked, ${failed:-?} failed"
    echo "$out"
    echo "$label" >>"$stats.failed"
    return 0
  fi
  read -r rejected accepted < <(
    awk '/ changed bindings rejected, [0-9]+ accepted,/ { print $1, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${rejected:-}" || "$accepted" -ne 0 ]]; then
    echo "FAIL $label (-O$opt mutate): expected 0 accepted, got: ${rejected:-?} rejected, ${accepted:-?} accepted"
    echo "$out"
    echo "$label" >>"$stats.failed"
    return 0
  fi
  # Preserve the named binding regressions at this row.
  local name
  for name in "${@:6}"; do
    if ! grep -Fq "OK   $name ::" <<<"$out" || ! grep -Fq "OK   $name: the kernel rejects the changed binding" <<<"$out"; then
      echo "FAIL $label (-O$opt): missing checked binding or rejected mutation for $name"
      echo "$out"
      echo "$label" >>"$stats.failed"
      return 0
    fi
  done
  echo "PASS $label (-O$opt): $checked checked, $outside outside, $rejected mutated rejected"
  printf '%s %d %d %d\n' "$label" "$checked" "$rejected" "$outside" >>"$stats"
}

# check_module_omit STATS_FILE LABEL MIN_CHECKED FILE
check_module_omit() {
  local stats=$1 label=$2 min_checked=$3 file=$4
  local out checked failed outside
  out=$("$build_dir/dhcore-selfhost" +RTS -M10500m -F1.25 -A4m -RTS --no-eval \
    -I "$DEPENDENT_BASE" -I "$DEPENDENT_MATH" -I "$DEPENDENT_CONTAINERS" -I "$DEPENDENT_TRANSFORMERS" -I "$DEPENDENT_MTL" -I "$ROOT/src" \
    "$libdir" "$build_dir/import-selfhost/O0" 0 "$file" omit) || {
    echo "FAIL $label (-O0 omit)"
    echo "$out"
    echo "$label" >>"$stats.failed"
    return 0
  }
  read -r checked failed outside < <(
    awk '/ checked, [0-9]+ failed, [0-9]+ outside the subset$/ { print $1, $3, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${checked:-}" || "$failed" -ne 0 || "$checked" -lt "$min_checked" ]]; then
    echo "FAIL $label (-O0 omit): expected >= $min_checked checked and 0 failed, got: ${checked:-?} checked, ${failed:-?} failed"
    echo "$out"
    echo "$label" >>"$stats.failed"
    return 0
  fi
  echo "PASS $label (-O0 omit): $checked checked, $outside outside"
  printf '%s %d 0 %d\n' "$label" "$checked" "$outside" >>"$stats"
}

echo "=== real-world self-hosting milestones (second kernel) ==="

run_O1() {
  local s="$WORK/o1.stats"
  : >"$s"
  # 100%-checked modules at -O1.
  check_module "$s" "Data.Ord.Dependent" 1 1 "$DEPENDENT_BASE/Data/Ord/Dependent.hs"
  check_module "$s" "Data.Bool.Dependent" 1 15 "$DEPENDENT_BASE/Data/Bool/Dependent.hs"
  check_module "$s" "Data.Either.Dependent.Internal" 1 6 "$DEPENDENT_BASE/Data/Either/Dependent/Internal.hs"
  check_module "$s" "Data.Maybe.Dependent.Internal" 1 5 "$DEPENDENT_BASE/Data/Maybe/Dependent/Internal.hs"
  check_module "$s" "Data.Maybe.Dependent" 1 6 "$DEPENDENT_BASE/Data/Maybe/Dependent.hs"
  check_module "$s" "Data.Tuple.Dependent.Internal" 1 13 "$DEPENDENT_BASE/Data/Tuple/Dependent/Internal.hs"
  check_module "$s" "Data.List.Dependent" 1 4 "$DEPENDENT_BASE/Data/List/Dependent.hs"
  check_module "$s" "Data.Function.Dependent" 1 8 "$DEPENDENT_BASE/Data/Function/Dependent.hs"
  check_module "$s" "Data.Sigma.Dependent" 1 4 "$DEPENDENT_BASE/Data/Sigma/Dependent.hs"
  check_module "$s" "Data.Iso.Dependent.Internal" 1 12 "$DEPENDENT_MATH/Data/Iso/Dependent/Internal.hs"
  check_module "$s" "Data.Relation.Dependent.Internal" 1 2 "$DEPENDENT_MATH/Data/Relation/Dependent/Internal.hs"
  check_module "$s" "Data.Algebra.Dependent.Internal" 1 2 "$DEPENDENT_MATH/Data/Algebra/Dependent/Internal.hs"
  check_module "$s" "Data.Heap.Dependent.Internal" 1 2 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent/Internal.hs"
  check_module "$s" "Data.List.Sorted.Dependent.Internal" 1 3 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent/Internal.hs"
  # Higher-kinded / Chain modules at -O1.
  check_module "$s" "Data.List.Dependent.All" 1 20 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
  check_module "$s" "Data.List.Env.Dependent.Internal" 1 7 "$DEPENDENT_MATH/Data/List/Env/Dependent/Internal.hs"
  check_module "$s" "Data.Relation.Rewriting.Dependent" 1 50 "$DEPENDENT_MATH/Data/Relation/Rewriting/Dependent.hs"
  check_module "$s" "Data.Relation.WellFounded.Dependent" 1 4 "$DEPENDENT_MATH/Data/Relation/WellFounded/Dependent.hs"
  check_module "$s" "Data.Category.Dependent" 1 8 "$DEPENDENT_MATH/Data/Category/Dependent.hs"
  check_module "$s" "Control.Monad.Chain.Dependent" 1 21 "$DEPENDENT_TRANSFORMERS/Control/Monad/Chain/Dependent.hs"
}

run_O0() {
  local s="$WORK/o0.stats"
  : >"$s"
  # 100%-checked modules at -O0.
  check_module "$s" "Data.Ord.Dependent" 0 1 "$DEPENDENT_BASE/Data/Ord/Dependent.hs"
  check_module "$s" "Data.Bool.Dependent" 0 15 "$DEPENDENT_BASE/Data/Bool/Dependent.hs"
  check_module "$s" "Data.Either.Dependent.Internal" 0 6 "$DEPENDENT_BASE/Data/Either/Dependent/Internal.hs"
  check_module "$s" "Data.Maybe.Dependent.Internal" 0 5 "$DEPENDENT_BASE/Data/Maybe/Dependent/Internal.hs"
  check_module "$s" "Data.Maybe.Dependent" 0 6 "$DEPENDENT_BASE/Data/Maybe/Dependent.hs"
  check_module "$s" "Data.Tuple.Dependent.Internal" 0 13 "$DEPENDENT_BASE/Data/Tuple/Dependent/Internal.hs"
  check_module "$s" "Data.List.Dependent" 0 4 "$DEPENDENT_BASE/Data/List/Dependent.hs"
  check_module "$s" "Data.Function.Dependent" 0 8 "$DEPENDENT_BASE/Data/Function/Dependent.hs"
  check_module "$s" "Data.Sigma.Dependent" 0 4 "$DEPENDENT_BASE/Data/Sigma/Dependent.hs"
  check_module "$s" "Data.Iso.Dependent.Internal" 0 12 "$DEPENDENT_MATH/Data/Iso/Dependent/Internal.hs"
  check_module "$s" "Data.Relation.Dependent.Internal" 0 2 "$DEPENDENT_MATH/Data/Relation/Dependent/Internal.hs"
  check_module "$s" "Data.Algebra.Dependent.Internal" 0 2 "$DEPENDENT_MATH/Data/Algebra/Dependent/Internal.hs"
  check_module "$s" "Data.Heap.Dependent.Internal" 0 2 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent/Internal.hs"
  check_module "$s" "Data.List.Sorted.Dependent.Internal" 0 3 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent/Internal.hs"
  # Real-world milestones at -O0 (upstream dependencies first so .hi unfoldings populate cleanly).
  check_module "$s" "Data.Type.Equality.Dependent" 0 15 "$DEPENDENT_BASE/Data/Type/Equality/Dependent.hs"
  check_module "$s" "Data.Nat.Dependent.Internal" 0 20 "$DEPENDENT_BASE/Data/Nat/Dependent/Internal.hs"
  check_module "$s" "Data.Decision" 0 32 "$DEPENDENT_BASE/Data/Decision.hs"
  check_module "$s" "Data.Fin.Dependent" 0 8 "$DEPENDENT_BASE/Data/Fin/Dependent.hs"
  check_module "$s" "Data.Vec.Dependent" 0 16 "$DEPENDENT_BASE/Data/Vec/Dependent.hs"
  check_module_omit "$s" "Data.Vec.Dependent" 20 "$DEPENDENT_BASE/Data/Vec/Dependent.hs"
  check_module "$s" "Data.Nat.Dependent.Properties" 0 21 "$DEPENDENT_BASE/Data/Nat/Dependent/Properties.hs" plusComm mulComm
  check_module "$s" "Data.List.Dependent.Properties" 0 4 "$DEPENDENT_BASE/Data/List/Dependent/Properties.hs"
  check_module "$s" "Data.List.Dependent.All" 0 13 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
  check_module_omit "$s" "Data.List.Dependent.All" 20 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
  check_module "$s" "Data.Either.Dependent" 0 7 "$DEPENDENT_BASE/Data/Either/Dependent.hs"
  check_module "$s" "Data.Tuple.Dependent" 0 14 "$DEPENDENT_BASE/Data/Tuple/Dependent.hs"
  check_module "$s" "Data.List.NonEmpty.Dependent" 0 5 "$DEPENDENT_BASE/Data/List/NonEmpty/Dependent.hs"
  check_module "$s" "Data.List.Thinning.Dependent.Internal" 0 6 "$DEPENDENT_MATH/Data/List/Thinning/Dependent/Internal.hs"
  check_module_omit "$s" "Data.List.Thinning.Dependent.Internal" 8 "$DEPENDENT_MATH/Data/List/Thinning/Dependent/Internal.hs"
  check_module "$s" "Data.List.Thinning.Dependent" 0 24 "$DEPENDENT_MATH/Data/List/Thinning/Dependent.hs"
  check_module "$s" "Data.List.Env.Dependent.Internal" 0 4 "$DEPENDENT_MATH/Data/List/Env/Dependent/Internal.hs"
  check_module_omit "$s" "Data.List.Env.Dependent.Internal" 7 "$DEPENDENT_MATH/Data/List/Env/Dependent/Internal.hs"
  check_module "$s" "Data.List.Env.Dependent" 0 10 "$DEPENDENT_MATH/Data/List/Env/Dependent.hs"
  check_module "$s" "Data.Nat.Order.Dependent" 0 32 "$DEPENDENT_MATH/Data/Nat/Order/Dependent.hs" ltAddR addLeLt
  check_module "$s" "Data.Iso.Dependent" 0 42 "$DEPENDENT_MATH/Data/Iso/Dependent.hs"
  check_module "$s" "Data.Relation.Dependent" 0 19 "$DEPENDENT_MATH/Data/Relation/Dependent.hs"
  check_module_omit "$s" "Data.Relation.Dependent" 20 "$DEPENDENT_MATH/Data/Relation/Dependent.hs"
  check_module "$s" "Data.Relation.Rewriting.Dependent" 0 50 "$DEPENDENT_MATH/Data/Relation/Rewriting/Dependent.hs"
  check_module "$s" "Data.Relation.WellFounded.Dependent" 0 3 "$DEPENDENT_MATH/Data/Relation/WellFounded/Dependent.hs"
  check_module "$s" "Data.Algebra.Dependent" 0 54 "$DEPENDENT_MATH/Data/Algebra/Dependent.hs"
  check_module "$s" "Data.Lattice.Order.Dependent" 0 23 "$DEPENDENT_MATH/Data/Lattice/Order/Dependent.hs"
  check_module "$s" "Data.Lattice.FixedPoint.Dependent.Internal" 0 1 "$DEPENDENT_MATH/Data/Lattice/FixedPoint/Dependent/Internal.hs"
  check_module "$s" "Data.Lattice.FixedPoint.Dependent" 0 3 "$DEPENDENT_MATH/Data/Lattice/FixedPoint/Dependent.hs"
  check_module "$s" "Data.Category.Dependent.Internal" 0 10 "$DEPENDENT_MATH/Data/Category/Dependent/Internal.hs"
  check_module "$s" "Data.Category.Dependent" 0 15 "$DEPENDENT_MATH/Data/Category/Dependent.hs"
  check_module "$s" "Data.Category.Functor.Dependent" 0 18 "$DEPENDENT_MATH/Data/Category/Functor/Dependent.hs"
  check_module "$s" "Data.Category.Limits.Dependent" 0 3 "$DEPENDENT_MATH/Data/Category/Limits/Dependent.hs"
  check_module "$s" "Data.Category.Yoneda.Dependent" 0 3 "$DEPENDENT_MATH/Data/Category/Yoneda/Dependent.hs"
  check_module "$s" "Data.Category.Topos.Dependent" 0 11 "$DEPENDENT_MATH/Data/Category/Topos/Dependent.hs"
  check_module "$s" "Data.NatMap.Dependent.Internal" 0 32 "$DEPENDENT_CONTAINERS/Data/NatMap/Dependent/Internal.hs"
  check_module "$s" "Data.NatMap.Dependent" 0 34 "$DEPENDENT_CONTAINERS/Data/NatMap/Dependent.hs"
  check_module "$s" "Data.NatSet.Dependent.Internal" 0 19 "$DEPENDENT_CONTAINERS/Data/NatSet/Dependent/Internal.hs"
  check_module "$s" "Data.NatSet.Dependent" 0 20 "$DEPENDENT_CONTAINERS/Data/NatSet/Dependent.hs"
  check_module "$s" "Data.Tree.Dependent.Internal" 0 12 "$DEPENDENT_CONTAINERS/Data/Tree/Dependent/Internal.hs"
  check_module "$s" "Data.Tree.Dependent" 0 13 "$DEPENDENT_CONTAINERS/Data/Tree/Dependent.hs"
  check_module "$s" "Data.Trie.Dependent.Internal" 0 23 "$DEPENDENT_CONTAINERS/Data/Trie/Dependent/Internal.hs"
  check_module "$s" "Data.Tree.BST.Dependent.Internal" 0 14 "$DEPENDENT_CONTAINERS/Data/Tree/BST/Dependent/Internal.hs"
  check_module "$s" "Data.Tree.BST.Dependent" 0 10 "$DEPENDENT_CONTAINERS/Data/Tree/BST/Dependent.hs"
  check_module "$s" "Data.Tree.AVL.Dependent" 0 20 "$DEPENDENT_CONTAINERS/Data/Tree/AVL/Dependent.hs"
  check_module "$s" "Data.Tree.RedBlack.Dependent" 0 19 "$DEPENDENT_CONTAINERS/Data/Tree/RedBlack/Dependent.hs"
  check_module "$s" "Data.Heap.Dependent" 0 16 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent.hs"
  check_module "$s" "Data.List.Sorted.Dependent" 0 4 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent.hs"
  check_module "$s" "Data.Queue.Dependent" 0 12 "$DEPENDENT_CONTAINERS/Data/Queue/Dependent.hs"
  check_module "$s" "Data.Deque.Dependent" 0 11 "$DEPENDENT_CONTAINERS/Data/Deque/Dependent.hs"
  check_module "$s" "Data.Graph.Dependent" 0 9 "$DEPENDENT_CONTAINERS/Data/Graph/Dependent.hs"
  check_module "$s" "Data.Sequence.Dependent" 0 67 "$DEPENDENT_CONTAINERS/Data/Sequence/Dependent.hs" splitFin
  check_module "$s" "Data.Map.Dependent" 0 4 "$DEPENDENT_CONTAINERS/Data/Map/Dependent.hs"
  check_module "$s" "Data.Set.Dependent" 0 3 "$DEPENDENT_CONTAINERS/Data/Set/Dependent.hs"
  check_module "$s" "Control.Monad.Chain.Dependent" 0 19 "$DEPENDENT_TRANSFORMERS/Control/Monad/Chain/Dependent.hs"
  check_module "$s" "Control.Monad.Lawful.Dependent" 0 10 "$DEPENDENT_TRANSFORMERS/Control/Monad/Lawful/Dependent.hs"
  check_module "$s" "Control.Monad.Trans.Identity.Dependent" 0 1 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Identity/Dependent.hs"
  check_module "$s" "Control.Monad.Trans.Except.Dependent" 0 1 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Except/Dependent.hs"
  check_module "$s" "Control.Monad.Trans.Reader.Dependent" 0 2 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Reader/Dependent.hs"
  check_module "$s" "Control.Monad.Trans.State.Dependent" 0 1 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/State/Dependent.hs"
  check_module "$s" "Control.Monad.Trans.Writer.Dependent" 0 2 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Writer/Dependent.hs"
  check_module "$s" "Control.Monad.Error.Class.Dependent" 0 6 "$DEPENDENT_MTL/Control/Monad/Error/Class/Dependent.hs"
  check_module "$s" "DHCore.Type" 0 16 "$ROOT/src/DHCore/Type.hs"
  check_module "$s" "DHCore.Subst" 0 14 "$ROOT/src/DHCore/Subst.hs"
  check_module "$s" "DHCore.Dep.Syntax" 0 77 "$ROOT/src/DHCore/Dep/Syntax.hs"
  check_module "$s" "DHCore.Dep.Sig" 0 13 "$ROOT/src/DHCore/Dep/Sig.hs" shiftKindTRK substKindTRK
  check_module "$s" "DHCore.Dep.Untyped" 0 44 "$ROOT/src/DHCore/Dep/Untyped.hs"
  check_module "$s" "DHCore.Dep.Ends" 0 44 "$ROOT/src/DHCore/Dep/Ends.hs" piEnd piDEndLeft piDEndLeftJust
  check_module "$s" "DHCore.Dep.Step" 0 6 "$ROOT/src/DHCore/Dep/Step.hs"
  check_module "$s" "DHCore.Dep.Typing" 0 9 "$ROOT/src/DHCore/Dep/Typing.hs"
  check_module "$s" "DHCore.Dep.Roles" 0 36 "$ROOT/src/DHCore/Dep/Roles.hs"
  check_module "$s" "DHCore.Dep.Context" 0 9 "$ROOT/src/DHCore/Dep/Context.hs"
  check_module_omit "$s" "DHCore.Dep.Context" 20 "$ROOT/src/DHCore/Dep/Context.hs"
}

run_O1 >"$WORK/o1.log" 2>&1 &
pid_o1=$!
rc_o0=0
run_O0 || rc_o0=$?
rc_o1=0
wait "$pid_o1" || rc_o1=$?
cat "$WORK/o1.log"
# Finish both suites before reporting independent row failures.
if [[ "$rc_o0" -ne 0 || "$rc_o1" -ne 0 || -s "$WORK/o0.stats.failed" || -s "$WORK/o1.stats.failed" ]]; then
  echo "FAIL selfhost: see the failed rows above"
  exit 1
fi

read -r total_modules distinct_modules total_checked total_rejected total_outside < <(
  awk '{ n++; seen[$1]=1; c+=$2; r+=$3; outside+=$4 } END { print n+0, length(seen), c+0, r+0, outside+0 }' "$WORK/o0.stats" "$WORK/o1.stats"
)
echo "PASS selfhost: $total_modules runs ($distinct_modules distinct modules), $total_checked bindings checked (0 failed), $total_rejected mutated rejected, $total_outside of $((total_checked + total_outside)) bindings outside the subset"
