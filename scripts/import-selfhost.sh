#!/usr/bin/env bash
# Check real modules from dependent-libraries and this repository with the
# dependent Core importer, in plain+mutate ("both") and omit modes. Runs
# independent modules in parallel against disjoint per-job output directories
# backed by a locked interface cache, starting the two heavy DHCore.Dep.Context
# checks (both and omit) at T=0 alongside bounded parallel workers for the
# remaining 88 modules so peak memory stays well below 24G.
# These checks count typing and mutation results, so skip evaluation of closed values.
#
# Usage: scripts/import-selfhost.sh
#
# Environment:
#   DHCORE_GHC              Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DHCORE_BUILD_DIR        Build output root (default: _build in the checkout).
#   DHCORE_SELFHOST_JOBS    Total concurrent self-host workers (default: 4;
#                           2 heavy Context lanes + N-2 parallel workers).
#   DEPENDENT_BASE          Path to dependent-base/src (default: sibling checkout).
#   DEPENDENT_MATH          Path to dependent-math/src (default: sibling checkout).
#   DHCORE_LIB              Path to dhcore-lib/src (default: in this checkout).
#   DEPENDENT_CONTAINERS    Path to dependent-containers/src (default: sibling checkout).
#   DEPENDENT_TRANSFORMERS  Path to dependent-transformers/src (default: sibling checkout).
#   DEPENDENT_MTL           Path to dependent-mtl/src (default: sibling checkout).
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
SELFHOST_JOBS=${DHCORE_SELFHOST_JOBS:-4}
DEPENDENT_BASE=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
DEPENDENT_MATH=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
DHCORE_LIB=${DHCORE_LIB:-$ROOT/dhcore-lib/src}
DEPENDENT_CONTAINERS=${DEPENDENT_CONTAINERS:-$ROOT/../dependent-libraries/dependent-containers/src}
DEPENDENT_TRANSFORMERS=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}
DEPENDENT_MTL=${DEPENDENT_MTL:-$ROOT/../dependent-libraries/dependent-mtl/src}

if ! [[ "$SELFHOST_JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "FAIL import-selfhost: DHCORE_SELFHOST_JOBS must be a positive integer (got: $SELFHOST_JOBS)" >&2
  exit 1
fi

# Recursive groups can produce large typing derivations. Optimize the host
# checker independently of the input module optimization level.
"$ROOT/scripts/ghc.sh" O2 --make -O2 -rtsopts -v0 \
  -package ghc -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepMain.hs" -o "$build_dir/dhcore-selfhost"
libdir=$("$GHC" --print-libdir)
mkdir -p "$build_dir/import-selfhost/O0" "$build_dir/import-selfhost/O1" \
  "$build_dir/import-selfhost/.tmp-O0" "$build_dir/import-selfhost/.tmp-O1"

WORK=$(mktemp -d)
mkdir -p "$WORK/logs" "$WORK/stats" "$WORK/failed"
trap 'rm -rf -- "$WORK"' EXIT

cp_opts=(-a)
if cp --help 2>/dev/null | grep -q -- '--reflink'; then
  cp_opts+=(--reflink=auto)
fi

# Seed a private per-job output directory from the shared opt-level cache.
seed_job_cache() {
  local opt=$1 jdir=$2
  local cache_dir="$build_dir/import-selfhost/O$opt"
  local lock_file="$build_dir/import-selfhost/.lock-O$opt"
  mkdir -p "$jdir"
  if command -v flock >/dev/null 2>&1; then
    (
      flock -s 9
      cp "${cp_opts[@]}" "$cache_dir/." "$jdir/"
    ) 9>"$lock_file"
  else
    cp "${cp_opts[@]}" "$cache_dir/." "$jdir/"
  fi
}

# Publish newly created or updated .hi/.o files back to the shared cache atomically.
publish_job_cache() {
  local opt=$1 jdir=$2
  local cache_dir="$build_dir/import-selfhost/O$opt"
  local lock_file="$build_dir/import-selfhost/.lock-O$opt"
  local tmp_stage="$build_dir/import-selfhost/.tmp-O$opt"
  if command -v flock >/dev/null 2>&1; then
    (
      flock -x 9
      local rel tmpf
      while IFS= read -r -d '' rel; do
        if [[ ! -e "$cache_dir/$rel" || "$jdir/$rel" -nt "$cache_dir/$rel" ]]; then
          mkdir -p "$cache_dir/$(dirname -- "$rel")"
          tmpf="$tmp_stage/pub.$$.$(basename -- "$rel")"
          cp -a "$jdir/$rel" "$tmpf"
          mv -f "$tmpf" "$cache_dir/$rel"
        fi
      done < <(cd "$jdir" && find . -type f \( -name '*.hi' -o -name '*.o' \) -print0)
    ) 9>"$lock_file"
  else
    local rel
    while IFS= read -r -d '' rel; do
      if [[ ! -e "$cache_dir/$rel" || "$jdir/$rel" -nt "$cache_dir/$rel" ]]; then
        mkdir -p "$cache_dir/$(dirname -- "$rel")"
        cp -a "$jdir/$rel" "$cache_dir/$rel"
      fi
    done < <(cd "$jdir" && find . -type f \( -name '*.hi' -o -name '*.o' \) -print0)
  fi
}

# run_check_module IDX LABEL OPTLEVEL MIN_CHECKED FILE [REQUIRED_BINDINGS...]
run_check_module() {
  local idx=$1 label=$2 opt=$3 min_checked=$4 file=$5
  shift 5
  local tag jdir out rc checked failed outside rejected accepted name
  tag=$(printf '%03d' "$idx")
  jdir="$WORK/out-$tag"
  seed_job_cache "$opt" "$jdir"
  rc=0
  out=$("$build_dir/dhcore-selfhost" +RTS -M10500m -F1.25 -A4m -RTS --no-eval \
    -I "$DEPENDENT_BASE" -I "$DEPENDENT_MATH" -I "$DEPENDENT_CONTAINERS" -I "$DEPENDENT_TRANSFORMERS" -I "$DEPENDENT_MTL" -I "$DHCORE_LIB" -I "$ROOT/src" \
    "$libdir" "$jdir" "$opt" "$file" both 2>&1) || rc=$?
  if [[ "$rc" -eq 0 ]]; then
    publish_job_cache "$opt" "$jdir"
  fi
  rm -rf -- "$jdir"
  if [[ "$rc" -ne 0 ]]; then
    {
      echo "FAIL $label (-O$opt)"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  read -r checked failed outside < <(
    awk '/ checked, [0-9]+ failed, [0-9]+ outside the subset$/ { print $1, $3, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${checked:-}" || "$failed" -ne 0 || "$checked" -lt "$min_checked" ]]; then
    {
      echo "FAIL $label (-O$opt): expected >= $min_checked checked and 0 failed, got: ${checked:-?} checked, ${failed:-?} failed"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  read -r rejected accepted < <(
    awk '/ changed bindings rejected, [0-9]+ accepted,/ { print $1, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${rejected:-}" || "$accepted" -ne 0 ]]; then
    {
      echo "FAIL $label (-O$opt mutate): expected 0 accepted, got: ${rejected:-?} rejected, ${accepted:-?} accepted"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  # Preserve the named binding regressions at this row.
  for name in "$@"; do
    if ! grep -Fq "OK   $name ::" <<<"$out" || ! grep -Fq "OK   $name: the kernel rejects the changed binding" <<<"$out"; then
      {
        echo "FAIL $label (-O$opt): missing checked binding or rejected mutation for $name"
        echo "$out"
      } >"$WORK/logs/$tag.log"
      echo "$label" >"$WORK/failed/$tag"
      return 0
    fi
  done
  echo "PASS $label (-O$opt): $checked checked, $outside outside, $rejected mutated rejected" >"$WORK/logs/$tag.log"
  printf '%s %d %d %d\n' "$label" "$checked" "$rejected" "$outside" >"$WORK/stats/$tag.stat"
}

# run_check_module_omit IDX LABEL MIN_CHECKED FILE
run_check_module_omit() {
  local idx=$1 label=$2 min_checked=$3 file=$4
  local tag jdir out rc checked failed outside
  tag=$(printf '%03d' "$idx")
  jdir="$WORK/out-$tag"
  seed_job_cache 0 "$jdir"
  rc=0
  out=$("$build_dir/dhcore-selfhost" +RTS -M10500m -F1.25 -A4m -RTS --no-eval \
    -I "$DEPENDENT_BASE" -I "$DEPENDENT_MATH" -I "$DEPENDENT_CONTAINERS" -I "$DEPENDENT_TRANSFORMERS" -I "$DEPENDENT_MTL" -I "$DHCORE_LIB" -I "$ROOT/src" \
    "$libdir" "$jdir" 0 "$file" omit 2>&1) || rc=$?
  if [[ "$rc" -eq 0 ]]; then
    publish_job_cache 0 "$jdir"
  fi
  rm -rf -- "$jdir"
  if [[ "$rc" -ne 0 ]]; then
    {
      echo "FAIL $label (-O0 omit)"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  read -r checked failed outside < <(
    awk '/ checked, [0-9]+ failed, [0-9]+ outside the subset$/ { print $1, $3, $5 }' <<<"$out" | tail -n 1
  )
  if [[ -z "${checked:-}" || "$failed" -ne 0 || "$checked" -lt "$min_checked" ]]; then
    {
      echo "FAIL $label (-O0 omit): expected >= $min_checked checked and 0 failed, got: ${checked:-?} checked, ${failed:-?} failed"
      echo "$out"
    } >"$WORK/logs/$tag.log"
    echo "$label" >"$WORK/failed/$tag"
    return 0
  fi
  echo "PASS $label (-O0 omit): $checked checked, $outside outside" >"$WORK/logs/$tag.log"
  printf '%s %d 0 %d\n' "$label" "$checked" "$outside" >"$WORK/stats/$tag.stat"
}

echo "=== real-world self-hosting milestones (second kernel, jobs=$SELFHOST_JOBS) ==="

# Run the 88 lighter modules (79 library runs + 9 non-Context kernel runs)
# across MAX_WORKERS parallel slots while the two heavy DHCore.Dep.Context
# runs execute from T=0 in their own dedicated lanes.
run_pool() {
  local max_workers=$1
  local fifo="$WORK/pool.fifo"
  mkfifo "$fifo"
  local sem_fd
  exec {sem_fd}<>"$fifo"
  rm -f "$fifo"
  local i
  for ((i = 0; i < max_workers; i++)); do
    printf '\n' >&"$sem_fd"
  done

  local pids=()
  spawn_job() {
    local token
    IFS= read -r -u "$sem_fd" token
    (
      trap 'printf "\n" >&'"$sem_fd" EXIT
      "$@"
    ) &
    pids+=("$!")
  }

  # Base, math, containers, transformers, and mtl modules at -O0 (upstream-first).
  spawn_job run_check_module 0 "Data.Ord.Dependent" 0 1 "$DEPENDENT_BASE/Data/Ord/Dependent.hs"
  spawn_job run_check_module 1 "Data.Bool.Dependent" 0 15 "$DEPENDENT_BASE/Data/Bool/Dependent.hs"
  spawn_job run_check_module 2 "Data.Maybe.Dependent" 0 10 "$DEPENDENT_BASE/Data/Maybe/Dependent.hs"
  spawn_job run_check_module 3 "Data.List.Dependent" 0 2 "$DEPENDENT_BASE/Data/List/Dependent.hs"
  spawn_job run_check_module 4 "Data.Function.Dependent" 0 8 "$DEPENDENT_BASE/Data/Function/Dependent.hs"
  spawn_job run_check_module 5 "Data.Sigma.Dependent" 0 4 "$DEPENDENT_BASE/Data/Sigma/Dependent.hs"
  spawn_job run_check_module 6 "Data.Type.Equality.Dependent" 0 15 "$DEPENDENT_BASE/Data/Type/Equality/Dependent.hs"
  spawn_job run_check_module 7 "Data.Nat.Dependent" 0 27 "$DEPENDENT_BASE/Data/Nat/Dependent.hs"
  spawn_job run_check_module 8 "Data.Decision" 0 32 "$DEPENDENT_BASE/Data/Decision.hs"
  spawn_job run_check_module 9 "Data.Fin.Dependent" 0 8 "$DEPENDENT_BASE/Data/Fin/Dependent.hs"
  spawn_job run_check_module 10 "Data.Vec.Dependent" 0 16 "$DEPENDENT_BASE/Data/Vec/Dependent.hs"
  spawn_job run_check_module_omit 11 "Data.Vec.Dependent" 20 "$DEPENDENT_BASE/Data/Vec/Dependent.hs"
  spawn_job run_check_module 12 "Data.Nat.Dependent.Properties" 0 21 "$DEPENDENT_BASE/Data/Nat/Dependent/Properties.hs" plusComm mulComm
  spawn_job run_check_module 13 "Data.List.Dependent.Properties" 0 2 "$DEPENDENT_BASE/Data/List/Dependent/Properties.hs"
  spawn_job run_check_module 14 "Data.List.Dependent.All" 0 13 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
  spawn_job run_check_module_omit 15 "Data.List.Dependent.All" 20 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
  spawn_job run_check_module 16 "Data.Either.Dependent" 0 17 "$DEPENDENT_BASE/Data/Either/Dependent.hs"
  spawn_job run_check_module 17 "Data.Tuple.Dependent" 0 38 "$DEPENDENT_BASE/Data/Tuple/Dependent.hs"
  spawn_job run_check_module 18 "Data.List.NonEmpty.Dependent" 0 5 "$DEPENDENT_BASE/Data/List/NonEmpty/Dependent.hs"
  spawn_job run_check_module 19 "Data.List.Thinning.Dependent" 0 38 "$DEPENDENT_MATH/Data/List/Thinning/Dependent.hs"
  spawn_job run_check_module_omit 20 "Data.List.Thinning.Dependent" 41 "$DEPENDENT_MATH/Data/List/Thinning/Dependent.hs"
  spawn_job run_check_module 21 "Data.List.Env.Dependent" 0 17 "$DEPENDENT_MATH/Data/List/Env/Dependent.hs"
  spawn_job run_check_module_omit 22 "Data.List.Env.Dependent" 17 "$DEPENDENT_MATH/Data/List/Env/Dependent.hs"
  spawn_job run_check_module 23 "Data.Nat.Order.Dependent" 0 32 "$DEPENDENT_MATH/Data/Nat/Order/Dependent.hs" ltAddR addLeLt
  spawn_job run_check_module 24 "Data.Iso.Dependent" 0 48 "$DEPENDENT_MATH/Data/Iso/Dependent.hs"
  spawn_job run_check_module 25 "Data.Relation.Dependent" 0 31 "$DEPENDENT_MATH/Data/Relation/Dependent.hs"
  spawn_job run_check_module_omit 26 "Data.Relation.Dependent" 31 "$DEPENDENT_MATH/Data/Relation/Dependent.hs"
  spawn_job run_check_module 27 "Data.Relation.Rewriting.Dependent" 0 50 "$DEPENDENT_MATH/Data/Relation/Rewriting/Dependent.hs"
  spawn_job run_check_module 28 "Data.Relation.WellFounded.Dependent" 0 3 "$DEPENDENT_MATH/Data/Relation/WellFounded/Dependent.hs"
  spawn_job run_check_module 29 "Data.Algebra.Dependent" 0 54 "$DEPENDENT_MATH/Data/Algebra/Dependent.hs"
  spawn_job run_check_module 30 "Data.Lattice.Order.Dependent" 0 23 "$DEPENDENT_MATH/Data/Lattice/Order/Dependent.hs"
  spawn_job run_check_module 31 "Data.Lattice.FixedPoint.Dependent" 0 3 "$DEPENDENT_MATH/Data/Lattice/FixedPoint/Dependent.hs"
  spawn_job run_check_module 32 "Data.Category.Dependent" 0 33 "$DEPENDENT_MATH/Data/Category/Dependent.hs"
  # dependent-libraries@502e2ad inlined private revealPreId in Functor (18 -> 17; 0 failed).
  spawn_job run_check_module 33 "Data.Category.Functor.Dependent" 0 17 "$DEPENDENT_MATH/Data/Category/Functor/Dependent.hs"
  spawn_job run_check_module 34 "Data.Category.Limits.Dependent" 0 3 "$DEPENDENT_MATH/Data/Category/Limits/Dependent.hs"
  spawn_job run_check_module 35 "Data.Category.Yoneda.Dependent" 0 3 "$DEPENDENT_MATH/Data/Category/Yoneda/Dependent.hs"
  # dependent-libraries@606589f (f5f56c9) dropped sndSpec from Topos (5 -> 4).
  spawn_job run_check_module 36 "Data.Category.Topos.Dependent" 0 4 "$DEPENDENT_MATH/Data/Category/Topos/Dependent.hs" '$fGenCatUnitUnitCat_$ccompSpec'
  spawn_job run_check_module 37 "Data.NatMap.Dependent" 0 95 "$DEPENDENT_CONTAINERS/Data/NatMap/Dependent.hs"
  spawn_job run_check_module 38 "Data.NatSet.Dependent" 0 47 "$DEPENDENT_CONTAINERS/Data/NatSet/Dependent.hs"
  spawn_job run_check_module 39 "Data.Tree.Dependent" 0 40 "$DEPENDENT_CONTAINERS/Data/Tree/Dependent.hs"
  spawn_job run_check_module 40 "Data.Trie.Dependent" 0 33 "$DEPENDENT_CONTAINERS/Data/Trie/Dependent.hs"
  spawn_job run_check_module 41 "Data.Tree.BST.Dependent" 0 30 "$DEPENDENT_CONTAINERS/Data/Tree/BST/Dependent.hs"
  spawn_job run_check_module 42 "Data.Tree.AVL.Dependent" 0 21 "$DEPENDENT_CONTAINERS/Data/Tree/AVL/Dependent.hs"
  # dependent-libraries@606589f (ef42e6e) indexed RNode/BNode directly (22 -> 15; 0 failed).
  spawn_job run_check_module 43 "Data.Tree.RedBlack.Dependent" 0 15 "$DEPENDENT_CONTAINERS/Data/Tree/RedBlack/Dependent.hs"
  spawn_job run_check_module 44 "Data.Heap.Dependent" 0 16 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent.hs"
  spawn_job run_check_module 45 "Data.List.Sorted.Dependent" 0 10 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent.hs"
  spawn_job run_check_module 46 "Data.Queue.Dependent" 0 12 "$DEPENDENT_CONTAINERS/Data/Queue/Dependent.hs"
  spawn_job run_check_module 47 "Data.Deque.Dependent" 0 11 "$DEPENDENT_CONTAINERS/Data/Deque/Dependent.hs"
  spawn_job run_check_module 48 "Data.Graph.Dependent" 0 9 "$DEPENDENT_CONTAINERS/Data/Graph/Dependent.hs"
  spawn_job run_check_module 49 "Data.Sequence.Dependent" 0 25 "$DEPENDENT_CONTAINERS/Data/Sequence/Dependent.hs" splitFin
  # dependent-libraries@69d817b (192089a) backed Map/Set with AVLMap wrappers (6 -> 2, 4 -> 1; 0 failed).
  spawn_job run_check_module 50 "Data.Map.Dependent" 0 2 "$DEPENDENT_CONTAINERS/Data/Map/Dependent.hs"
  spawn_job run_check_module 51 "Data.Set.Dependent" 0 1 "$DEPENDENT_CONTAINERS/Data/Set/Dependent.hs"
  spawn_job run_check_module 52 "Control.Monad.Chain.Dependent" 0 19 "$DEPENDENT_TRANSFORMERS/Control/Monad/Chain/Dependent.hs"
  spawn_job run_check_module 53 "Control.Monad.Lawful.Dependent" 0 8 "$DEPENDENT_TRANSFORMERS/Control/Monad/Lawful/Dependent.hs"
  spawn_job run_check_module 54 "Control.Monad.Trans.Identity.Dependent" 0 1 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Identity/Dependent.hs"
  spawn_job run_check_module 55 "Control.Monad.Trans.Except.Dependent" 0 1 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Except/Dependent.hs"
  spawn_job run_check_module 56 "Control.Monad.Trans.Reader.Dependent" 0 2 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Reader/Dependent.hs"
  spawn_job run_check_module 57 "Control.Monad.Trans.State.Dependent" 0 1 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/State/Dependent.hs"
  spawn_job run_check_module 58 "Control.Monad.Trans.Writer.Dependent" 0 2 "$DEPENDENT_TRANSFORMERS/Control/Monad/Trans/Writer/Dependent.hs"
  spawn_job run_check_module 59 "Control.Monad.Error.Class.Dependent" 0 6 "$DEPENDENT_MTL/Control/Monad/Error/Class/Dependent.hs"

  # Non-Context kernel self-host modules at -O0 (upstream-first).
  spawn_job run_check_module 60 "DHCore.Type" 0 16 "$ROOT/src/DHCore/Type.hs"
  spawn_job run_check_module 61 "DHCore.Subst" 0 14 "$ROOT/src/DHCore/Subst.hs"
  spawn_job run_check_module 62 "DHCore.Dep.Syntax" 0 77 "$ROOT/src/DHCore/Dep/Syntax.hs"
  spawn_job run_check_module 63 "DHCore.Dep.Sig" 0 13 "$ROOT/src/DHCore/Dep/Sig.hs" shiftKindTRK substKindTRK
  spawn_job run_check_module 64 "DHCore.Dep.Untyped" 0 44 "$ROOT/src/DHCore/Dep/Untyped.hs"
  spawn_job run_check_module 65 "DHCore.Dep.Ends" 0 19 "$ROOT/src/DHCore/Dep/Ends.hs"
  spawn_job run_check_module 66 "DHCore.Dep.Typing" 0 23 "$ROOT/src/DHCore/Dep/Typing.hs"
  spawn_job run_check_module 69 "DHCore.Dep.Roles" 0 50 "$ROOT/src/DHCore/Dep/Roles.hs"
  spawn_job run_check_module 70 "DHCore.Dep.Step" 0 1 "$ROOT/src/DHCore/Dep/Step.hs"

  # Base, math, containers, and transformers modules at -O1.
  spawn_job run_check_module 71 "Data.Ord.Dependent" 1 1 "$DEPENDENT_BASE/Data/Ord/Dependent.hs"
  spawn_job run_check_module 72 "Data.Bool.Dependent" 1 15 "$DEPENDENT_BASE/Data/Bool/Dependent.hs"
  spawn_job run_check_module 73 "Data.Either.Dependent" 1 17 "$DEPENDENT_BASE/Data/Either/Dependent.hs"
  spawn_job run_check_module 74 "Data.Maybe.Dependent" 1 10 "$DEPENDENT_BASE/Data/Maybe/Dependent.hs"
  spawn_job run_check_module 75 "Data.Tuple.Dependent" 1 38 "$DEPENDENT_BASE/Data/Tuple/Dependent.hs"
  spawn_job run_check_module 76 "Data.List.Dependent" 1 2 "$DEPENDENT_BASE/Data/List/Dependent.hs"
  spawn_job run_check_module 77 "Data.Function.Dependent" 1 8 "$DEPENDENT_BASE/Data/Function/Dependent.hs"
  spawn_job run_check_module 78 "Data.Sigma.Dependent" 1 4 "$DEPENDENT_BASE/Data/Sigma/Dependent.hs"
  spawn_job run_check_module 79 "Data.Iso.Dependent" 1 53 "$DEPENDENT_MATH/Data/Iso/Dependent.hs"
  spawn_job run_check_module 80 "Data.Relation.Dependent" 1 24 "$DEPENDENT_MATH/Data/Relation/Dependent.hs"
  spawn_job run_check_module 81 "Data.Algebra.Dependent" 1 24 "$DEPENDENT_MATH/Data/Algebra/Dependent.hs"
  spawn_job run_check_module 82 "Data.Heap.Dependent" 1 21 "$DEPENDENT_CONTAINERS/Data/Heap/Dependent.hs"
  spawn_job run_check_module 83 "Data.List.Sorted.Dependent" 1 10 "$DEPENDENT_CONTAINERS/Data/List/Sorted/Dependent.hs"
  spawn_job run_check_module 84 "Data.List.Dependent.All" 1 20 "$DEPENDENT_BASE/Data/List/Dependent/All.hs"
  spawn_job run_check_module 85 "Data.List.Env.Dependent" 1 17 "$DEPENDENT_MATH/Data/List/Env/Dependent.hs"
  spawn_job run_check_module 86 "Data.Relation.Rewriting.Dependent" 1 50 "$DEPENDENT_MATH/Data/Relation/Rewriting/Dependent.hs"
  spawn_job run_check_module 87 "Data.Relation.WellFounded.Dependent" 1 4 "$DEPENDENT_MATH/Data/Relation/WellFounded/Dependent.hs"
  spawn_job run_check_module 88 "Data.Category.Dependent" 1 8 "$DEPENDENT_MATH/Data/Category/Dependent.hs"
  spawn_job run_check_module 89 "Control.Monad.Chain.Dependent" 1 21 "$DEPENDENT_TRANSFORMERS/Control/Monad/Chain/Dependent.hs"

  local pid rc=0
  for pid in "${pids[@]}"; do
    wait "$pid" || rc=1
  done
  exec {sem_fd}>&-
  return "$rc"
}

run_ctx_both() {
  run_check_module 67 "DHCore.Dep.Context" 0 48 "$ROOT/src/DHCore/Dep/Context.hs"
}

run_ctx_omit() {
  run_check_module_omit 68 "DHCore.Dep.Context" 50 "$ROOT/src/DHCore/Dep/Context.hs"
}

rc_ctx_both=0
rc_ctx_omit=0
rc_pool=0
if [[ "$SELFHOST_JOBS" -le 1 ]]; then
  run_pool 1 || rc_pool=$?
  run_ctx_both || rc_ctx_both=$?
  run_ctx_omit || rc_ctx_omit=$?
elif [[ "$SELFHOST_JOBS" -eq 2 ]]; then
  run_ctx_both &
  pid_ctx_both=$!
  (
    run_ctx_omit
    run_pool 1
  ) || rc_pool=$?
  wait "$pid_ctx_both" || rc_ctx_both=$?
else
  # Launch both heavy DHCore.Dep.Context runs immediately at T=0 so they never
  # wait behind the 88 lighter runs, while capping concurrent RSS well under 24G.
  run_ctx_both &
  pid_ctx_both=$!
  run_ctx_omit &
  pid_ctx_omit=$!
  run_pool $((SELFHOST_JOBS - 2)) || rc_pool=$?
  wait "$pid_ctx_both" || rc_ctx_both=$?
  wait "$pid_ctx_omit" || rc_ctx_omit=$?
fi

for idx in $(seq -f '%03g' 0 89); do
  if [[ -f "$WORK/logs/$idx.log" ]]; then
    cat "$WORK/logs/$idx.log"
  else
    echo "FAIL selfhost: missing output for row $idx"
    rc_pool=1
  fi
done

failed_files=("$WORK/failed/"*)
if [[ "$rc_ctx_both" -ne 0 || "$rc_ctx_omit" -ne 0 || "$rc_pool" -ne 0 || -e "${failed_files[0]}" ]]; then
  echo "FAIL selfhost: see the failed rows above"
  exit 1
fi

read -r total_modules distinct_modules total_checked total_rejected total_outside < <(
  awk '{ n++; seen[$1]=1; c+=$2; r+=$3; outside+=$4 } END { print n+0, length(seen), c+0, r+0, outside+0 }' "$WORK/stats/"*.stat
)
echo "PASS selfhost: $total_modules runs ($distinct_modules distinct modules), $total_checked bindings checked (0 failed), $total_rejected mutated rejected, $total_outside of $((total_checked + total_outside)) bindings outside the subset"
