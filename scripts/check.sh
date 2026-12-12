#!/usr/bin/env bash
# Build and verify both kernels, compile-time checks, Core importers,
# negative controls, and (in full mode) -O2 + real-world self-hosting +
# exact TyVarTrap interface audit.
#
# Usage:
#   scripts/check.sh          # full milestone gate (-O0, -O2, all examples, selfhost, negative, TyVarTrap)
#   scripts/check.sh full     # same as default
#   scripts/check.sh fast     # fast dev gate (shared -O0 -dynamic-too, CompileTime, -O0 examples, negative)
#   scripts/check.sh O0       # run only the -O0 kernel build + full checks without -O2
#
# Environment:
#   DHCORE_BUILD_DIR      Build output root (default: _build in the checkout).
#   DHCORE_GHC            Path to the Dependent Haskell ghc (default: ghc on PATH).
#   DHCORE_JOBS           GHC --make parallelism (default: 8 via scripts/ghc.sh).
#   DHCORE_TEST_JOBS      Parallel workers for independent checks (default: 8).
#   DHCORE_SELFHOST_JOBS  Parallel workers for scripts/import-selfhost.sh (default: 4).
#   MICROHS_EVAL_C        Optional path to MicroHs eval.c for external validation.
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}
DHCORE_LIB=${DHCORE_LIB:-$ROOT/dhcore-lib/src}
TEST_JOBS=${DHCORE_TEST_JOBS:-8}

if ! [[ "$TEST_JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "FAIL check.sh: DHCORE_TEST_JOBS must be a positive integer (got: $TEST_JOBS)" >&2
  exit 1
fi

fast_mode=0
levels=()
if [[ $# -eq 0 ]]; then
  levels=(O0 O2)
elif [[ $# -eq 1 && "$1" == "full" ]]; then
  levels=(O0 O2)
elif [[ $# -eq 1 && "$1" == "fast" ]]; then
  fast_mode=1
  levels=(O0)
else
  levels=("$@")
fi

has_O0=0
has_O2=0
for lvl in "${levels[@]}"; do
  [[ "$lvl" == "O0" ]] && has_O0=1
  [[ "$lvl" == "O2" ]] && has_O2=1
done

mkdir -p "$build_dir"
WORK=$(mktemp -d)
trap 'rm -rf -- "$WORK"' EXIT

ohs_libdir=$("$GHC" --print-libdir)
export DHCORE_GHC_LIBDIR="$ohs_libdir"

# dhcore-lib is a separate package (PLAN.md, Slice 14a). Its modules never
# import a DHCore module, and its cabal file lists exactly the modules under
# its src/ directory.
check_dhcore_lib() {
  local lib="$ROOT/dhcore-lib" bad files listed
  bad=$(grep -rlE '^import[[:space:]]+(qualified[[:space:]]+)?DHCore' "$lib/src" || true)
  if [[ -n "$bad" ]]; then
    echo "FAIL dhcore-lib: a library module imports DHCore: $bad"
    exit 1
  fi
  files=$(cd "$lib/src" && find . -name '*.hs' | sed 's|^\./||; s|\.hs$||; s|/|.|g' | sort)
  listed=$(awk '/^[[:space:]]*exposed-modules:/ { f = 1; sub(/^[^:]*:/, "") }
    f && /^[[:space:]]*[A-Za-z-]+:/ { f = 0 }
    f { for (i = 1; i <= NF; i++) print $i }' "$lib/dhcore-lib.cabal" | tr -d , | sort)
  if [[ "$files" != "$listed" ]]; then
    echo "FAIL dhcore-lib: exposed-modules differ from the modules under dhcore-lib/src"
    diff <(echo "$files") <(echo "$listed") || true
    exit 1
  fi
  echo "PASS dhcore-lib layout"
}
check_dhcore_lib

# Run named jobs in parallel (up to MAX_JOBS), buffering each job's output to
# its own log file, printing logs in submission order once the batch finishes,
# and exiting non-zero if any job fails.
batch_init() {
  BATCH_DIR=$1
  BATCH_MAX=$2
  mkdir -p "$BATCH_DIR"
  BATCH_PIDS=()
  BATCH_LABELS=()
  BATCH_LOGS=()
  local fifo="$BATCH_DIR/sem.fifo"
  rm -f "$fifo"
  mkfifo "$fifo"
  exec {BATCH_FD}<>"$fifo"
  rm -f "$fifo"
  local i
  for ((i = 0; i < BATCH_MAX; i++)); do
    printf '\n' >&"$BATCH_FD"
  done
}

batch_add() {
  local label=$1
  shift
  local idx=${#BATCH_PIDS[@]}
  local log="$BATCH_DIR/$(printf '%03d' "$idx")-$label.log"
  local token
  IFS= read -r -u "$BATCH_FD" token
  (
    trap 'printf "\n" >&'"$BATCH_FD" EXIT
    "$@"
  ) >"$log" 2>&1 &
  BATCH_PIDS+=("$!")
  BATCH_LABELS+=("$label")
  BATCH_LOGS+=("$log")
}

batch_wait() {
  local i rc failed=0
  for ((i = 0; i < ${#BATCH_PIDS[@]}; i++)); do
    rc=0
    wait "${BATCH_PIDS[$i]}" || rc=$?
    cat "${BATCH_LOGS[$i]}"
    if [[ "$rc" -ne 0 ]]; then
      echo "FAIL batch job ${BATCH_LABELS[$i]} (exit $rc)"
      failed=1
    fi
  done
  exec {BATCH_FD}>&-
  if [[ "$failed" -ne 0 ]]; then
    exit 1
  fi
}

# Helper: opt-level list for an example (0 only in fast mode, full list otherwise).
ex_opts() {
  if [[ "$fast_mode" -eq 1 ]]; then
    echo "0"
  else
    echo "$*"
  fi
}

# expect_ohs_reject LOG PATTERN COMMAND...: COMMAND must fail and print PATTERN.
expect_ohs_reject() {
  local log=$1 pattern=$2
  shift 2
  if "$@" >"$log" 2>&1; then
    cat "$log"; echo "FAIL accepted: $*"; exit 1
  fi
  grep -q "$pattern" "$log" || { cat "$log"; echo "FAIL expected '$pattern': $*"; exit 1; }
}

# ---------------------------------------------------------------------------
# Phase 1: Kernel builds, unit tests, and compile-time checks
# ---------------------------------------------------------------------------
t_start=$SECONDS
t_p1_start=$SECONDS

run_kernel_level() {
  local lvl=$1 jobs=$2
  local extra=()
  if [[ "$lvl" == "O0" ]]; then
    # Share one -O0 -dynamic-too build across Main, CompileTime, importers, and negative controls.
    extra=(-dynamic-too)
  fi
  DHCORE_JOBS="$jobs" "$ROOT/scripts/ghc.sh" "$lvl" --make "-$lvl" "${extra[@]}" -dcore-lint -dstg-lint -v0 \
    "$ROOT/test/Main.hs" "$ROOT/src/DHCore/Lemmas.hs" \
    "$ROOT/src/DHCore/Dep/Logical/MobileEnum.hs" "$ROOT/src/DHCore/Dep/Logical/MapNullObservation.hs" \
    "$ROOT/src/DHCore/Dep/Logical/UnitWorker.hs" "$ROOT/src/DHCore/Dep/Logical/ValidateMap.hs" \
    "$ROOT/src/DHCore/Dep/Prim/StateReturn.hs" "$ROOT/src/DHCore/Dep/Prim/SequentialIO.hs" \
    "$ROOT/src/DHCore/Dep/Logical/ValidateRows.hs" "$ROOT/src/DHCore/Dep/Logical/SequenceOrder.hs" -o "$build_dir/main-$lvl"
  "$build_dir/main-$lvl"
}

run_compile_time() {
  local jobs=$1
  # The closed evaluator runs the kernel while GHC compiles this module. It
  # reuses _build/O0's -dynamic-too objects without rebuilding the kernel.
  DHCORE_JOBS="$jobs" "$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 \
    "$ROOT/test/CompileTime.hs" "$ROOT/test/FamilySelect.hs" "$ROOT/test/FunExtObservation.hs"
  echo "PASS CompileTime.hs"
  DHCORE_JOBS="$jobs" "$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -dcore-lint -dstg-lint -rtsopts -v0 \
    -main-is OpenPointwise "$ROOT/test/OpenPointwise.hs" -o "$build_dir/open-pointwise"
  timeout 30 "$build_dir/open-pointwise" +RTS -M1G -RTS
  DHCORE_JOBS="$jobs" "$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -dcore-lint -dstg-lint -rtsopts -v0 \
    -main-is OpenPointwisePair "$ROOT/test/OpenPointwisePair.hs" -o "$build_dir/open-pointwise-pair"
  timeout 30 "$build_dir/open-pointwise-pair" +RTS -M1G -RTS
}

if [[ "$has_O0" -eq 1 && "$has_O2" -eq 1 && "${#levels[@]}" -eq 2 ]]; then
  o0_jobs=${DHCORE_O0_JOBS:-4}
  o2_jobs=${DHCORE_O2_JOBS:-6}
  (
    run_kernel_level O0 "$o0_jobs" >"$WORK/p1-O0.log" 2>&1
    run_compile_time "$o0_jobs" >"$WORK/p1-ct.log" 2>&1
  ) &
  pid_o0=$!
  (
    run_kernel_level O2 "$o2_jobs" >"$WORK/p1-O2.log" 2>&1
  ) &
  pid_o2=$!
  rc_o0=0
  rc_o2=0
  wait "$pid_o0" || rc_o0=$?
  wait "$pid_o2" || rc_o2=$?
  echo "=== -O0 ==="
  [[ -f "$WORK/p1-O0.log" ]] && cat "$WORK/p1-O0.log"
  echo "=== -O2 ==="
  [[ -f "$WORK/p1-O2.log" ]] && cat "$WORK/p1-O2.log"
  echo "=== compile-time checks ==="
  [[ -f "$WORK/p1-ct.log" ]] && cat "$WORK/p1-ct.log"
  if [[ "$rc_o0" -ne 0 || "$rc_o2" -ne 0 ]]; then
    exit 1
  fi
else
  for lvl in "${levels[@]}"; do
    echo "=== -$lvl ==="
    run_kernel_level "$lvl" "${DHCORE_JOBS:-8}"
  done
  echo "=== compile-time checks ==="
  run_compile_time "${DHCORE_JOBS:-8}"
fi
t_p1=$((SECONDS - t_p1_start))

# ---------------------------------------------------------------------------
# Tool build step: link host tools against -O2 in full mode (when O2 was built)
# and against -O0 -dynamic-too in fast/O0 mode.
# ---------------------------------------------------------------------------
t_tools_start=$SECONDS
if [[ "$has_O2" -eq 1 ]]; then
  tool_tag="O2"
  tool_opts=(-O2 -rtsopts)
else
  tool_tag="O0"
  tool_opts=(-O0 -dynamic-too)
fi
export DHCORE_TOOL_TAG="$tool_tag"
export DHCORE_TOOL_OPTS="${tool_opts[*]}"
export DHCORE_SKIP_BUILD=1

echo "=== building host tools ($tool_tag) ==="
# shellcheck source=scripts/import-dep.sh
source "$ROOT/scripts/import-dep.sh"
build_dep_importer

# Host tools are untrusted wrappers around the kernel modules already compiled
# and Core/STG-linted in Phase 1; skip redundant Core/STG lint on importer/*.hs.
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package ghc -i"$ROOT/importer" "$ROOT/importer/Main.hs" -o "$build_dir/dhcore-import"
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package ghc -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" -main-is RawChecks "$ROOT/importer/RawChecks.hs" -o "$build_dir/raw-checks"
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepCheck.hs" -o "$build_dir/dhcore-check"
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package ghc -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepExport.hs" -o "$build_dir/dhcore-export"
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" -main-is RawOhs "$ROOT/importer/RawOhs.hs" -o "$build_dir/raw-ohs"
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" -main-is TestOhsLink "$ROOT/importer/TestOhsLink.hs" -o "$build_dir/test-ohs-link"
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepComb.hs" -o "$build_dir/dhcore-comb"
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/TestComb.hs" -o "$build_dir/test-comb"
"$ROOT/scripts/ghc.sh" "$tool_tag" --make "${tool_opts[@]}" -v0 \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepSurfaceEmit.hs" -o "$build_dir/dhcore-surface"

# Verify all five standalone host executables never link libHSghc.
if command -v ldd >/dev/null 2>&1; then
  for bin in dhcore-check test-ohs-link dhcore-comb test-comb dhcore-surface; do
    if ldd "$build_dir/$bin" | grep -Eq 'libHSghc-[0-9]'; then
      echo "FAIL $bin: unexpectedly linked libHSghc"
      exit 1
    fi
  done
fi

# Compile external MicroHs eval.c once up front so both comb-check and surface-dhs can use it.
mkdir -p "$build_dir/comb-check"
if [[ -n "${MICROHS_EVAL_C:-}" && -f "${MICROHS_EVAL_C}" ]] && command -v cc >/dev/null 2>&1; then
  mhs_rts=$(dirname "${MICROHS_EVAL_C}")
  cc -O3 -I"$mhs_rts" -I"$mhs_rts/unix" "$mhs_rts/eval.c" "$mhs_rts/comb.c" "$mhs_rts/main.c" -lm \
    -o "$build_dir/comb-check/mhseval"
fi
t_tools=$((SECONDS - t_tools_start))

# ---------------------------------------------------------------------------
# Independent check functions (each uses a strictly disjoint output directory)
# ---------------------------------------------------------------------------

check_plain_demo() {
  if [[ "$fast_mode" -eq 1 ]]; then
    "$ROOT/scripts/import.sh" "$ROOT/importer/examples/Demo.hs" 0
  else
    "$ROOT/scripts/import.sh" "$ROOT/importer/examples/Demo.hs" 0 1 2
  fi
}

check_plain_outside() {
  # Bindings outside the subset: a group with a call outside the subset stays
  # outside the subset, with its members.
  echo "=== Outside.hs at -O0 ==="
  local outside
  outside=$("$ROOT/scripts/import.sh" "$ROOT/importer/examples/Outside.hs" 0)
  if grep -q "^SKIP pong+ping" <<<"$outside" &&
    grep -q "^4 checked, 0 failed, 8 outside the subset" <<<"$outside"; then
    echo "PASS Outside.hs"
  else
    echo "FAIL Outside.hs"
    echo "$outside"
    exit 1
  fi
}

check_assumptions() {
  local assumptions_default opaque_default assumptions opaque
  assumptions_default=$("$build_dir/dhcore-import-dep" --no-eval "$ohs_libdir" "$build_dir/import-assumptions" 0 "$ROOT/importer/examples/OpaqueDependency.hs") || { echo "$assumptions_default"; exit 1; }
  opaque_default=$(sed -n 's/^OK   caller :: .* \[assumes: \([^]]*\)\]$/\1/p' <<<"$assumptions_default")
  if [[ "$opaque_default" =~ ^opaque@[0-9]+$ ]] &&
     grep -Eq "^OK   throughCaller :: .* \[assumes: $opaque_default\]$" <<<"$assumptions_default" &&
     grep -q '^OK   independent :: ' <<<"$assumptions_default" &&
     ! grep -q '^OK   independent :: .*\[assumes:' <<<"$assumptions_default" &&
     ! grep -q '^LOCAL ASSUMPTIONS ' <<<"$assumptions_default" &&
     ! grep -q '^GHC Safe Haskell mode:' <<<"$assumptions_default"; then
    echo "PASS default OK-line assumptions (direct and transitive)"
  else
    echo "$assumptions_default"
    exit 1
  fi

  assumptions=$("$build_dir/dhcore-import-dep" --no-eval --show-assumptions "$ohs_libdir" "$build_dir/import-assumptions" 0 "$ROOT/importer/examples/OpaqueDependency.hs") || { echo "$assumptions"; exit 1; }
  opaque=$(sed -n 's/^LOCAL ASSUMPTIONS caller: //p' <<<"$assumptions")
  if [[ "$opaque" =~ ^opaque@[0-9]+$ ]] &&
     grep -q '^GHC Safe Haskell mode:' <<<"$assumptions" &&
     grep -Fxq "LOCAL ASSUMPTIONS throughCaller: $opaque" <<<"$assumptions" &&
     grep -Fxq 'LOCAL ASSUMPTIONS independent: none' <<<"$assumptions"; then
    echo "PASS direct and transitive local assumptions (--show-assumptions)"
  else
    echo "$assumptions"
    exit 1
  fi
}

check_dep_tag() {
  local deptag
  # shellcheck disable=SC2046
  deptag=$(run_dep_example "$ROOT/importer/examples/DepTag.hs" $(ex_opts 0 1)) || { echo "$deptag"; exit 1; }
  echo "$deptag"
  if grep -q "^10 checked, 0 failed, 0 outside the subset" <<<"$deptag"; then
    echo "PASS DepTag.hs"
  else
    echo "FAIL DepTag.hs: expected 10 bindings in the subset at -O0"
    exit 1
  fi
}

check_dep_lazy() {
  local deplazy
  deplazy=$(run_dep_example "$ROOT/importer/examples/DepLazy.hs" 0) || { echo "$deplazy"; exit 1; }
  echo "$deplazy"
  if grep -q "^OK   useF " <<<"$deplazy" &&
    grep -q "^OK   congF " <<<"$deplazy" &&
    grep -q "^OK   congF2 " <<<"$deplazy" &&
    grep -q "^OK   congF2b " <<<"$deplazy" &&
    grep -q "^14 checked, 0 failed, 0 outside the subset" <<<"$deplazy"; then
    echo "PASS DepLazy.hs"
  else
    echo "FAIL DepLazy.hs: expected 14 bindings in the subset at -O0, including useF and congF*"
    exit 1
  fi
}

check_dep_vec() {
  local depvec
  # shellcheck disable=SC2046
  depvec=$(run_dep_example "$ROOT/importer/examples/DepVec.hs" $(ex_opts 0 1)) || { echo "$depvec"; exit 1; }
  echo "$depvec"
  if grep -q "^6 checked, 0 failed, 0 outside the subset" <<<"$depvec" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -q "^7 checked, 0 failed, 0 outside the subset" <<<"$depvec"; }; then
    echo "PASS DepVec.hs"
  else
    echo "FAIL DepVec.hs: expected 6 bindings at -O0 and 7 at -O1 in the subset"
    exit 1
  fi
}

check_dep_plus() {
  local depplus
  # shellcheck disable=SC2046
  depplus=$(run_dep_example "$ROOT/importer/examples/DepPlus.hs" $(ex_opts 0 1)) || { echo "$depplus"; exit 1; }
  echo "$depplus"
  if grep -q "^OK   append " <<<"$depplus" &&
    grep -q "^OK   useCall " <<<"$depplus" &&
    grep -q "^OK   nest " <<<"$depplus" &&
    grep -q "^OK   both " <<<"$depplus" &&
    grep -q "^OK   tagSucc " <<<"$depplus" &&
    grep -q "^OK   tagSuccOne " <<<"$depplus" &&
    grep -q "^15 checked, 0 failed, 0 outside the subset" <<<"$depplus" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -q "^17 checked, 0 failed, 0 outside the subset" <<<"$depplus"; }; then
    echo "PASS DepPlus.hs"
  else
    echo "FAIL DepPlus.hs: expected 15 bindings at -O0 and 17 at -O1 in the subset"
    exit 1
  fi
}

check_dep_newtype() {
  local depnewtype
  # shellcheck disable=SC2046
  depnewtype=$(run_dep_example "$ROOT/importer/examples/DepNewtype.hs" $(ex_opts 0 1 2)) || { echo "$depnewtype"; exit 1; }
  echo "$depnewtype"
  if grep -q "^OK   unAge " <<<"$depnewtype" &&
    grep -q "^OK   succViaApply " <<<"$depnewtype" &&
    grep -q "^OK   consViaApply " <<<"$depnewtype" &&
    grep -q "^OK   endoAge " <<<"$depnewtype" &&
    grep -q "^OK   coerceVec " <<<"$depnewtype" &&
    grep -q "^OK   coerceTag " <<<"$depnewtype" &&
    grep -q "^OK   coerceTagW2 " <<<"$depnewtype" &&
    grep -q "^OK   coerceWrapPoly " <<<"$depnewtype" &&
    grep -q "^OK   coerceDepFn " <<<"$depnewtype" &&
    grep -q "^OK   applyRec " <<<"$depnewtype" &&
    grep -q "^52 checked, 0 failed, 0 outside the subset" <<<"$depnewtype" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -q "^51 checked, 0 failed, 0 outside the subset" <<<"$depnewtype"; }; then
    echo "PASS DepNewtype.hs"
  else
    echo "FAIL DepNewtype.hs: expected 52 bindings at -O0 and 51 at -O1/-O2 in the subset"
    exit 1
  fi
}

check_dep_tele() {
  local deptele depteleomit
  deptele=$(run_dep_example "$ROOT/importer/examples/DepTele.hs" 0) || { echo "$deptele"; exit 1; }
  echo "$deptele"
  depteleomit=$("$build_dir/dhcore-import-dep" "$ohs_libdir" "$build_dir/import-dep-out/DepTele-omit-O0" 0 "$ROOT/importer/examples/DepTele.hs" omit)
  if grep -q "^OK   isZero2 ::" <<<"$deptele" &&
    grep -q "^OK   isZero2: the kernel rejects the changed binding" <<<"$deptele" &&
    grep -q "^OK   onlyBRZ ::" <<<"$deptele" &&
    grep -q "^OK   onlyBRZ: the kernel rejects the changed binding" <<<"$deptele" &&
    grep -q "^OK   anyBR " <<<"$deptele" &&
    grep -q "^OK   mkIxR " <<<"$deptele" &&
    grep -q "^19 checked, 0 failed, 0 outside the subset" <<<"$deptele" &&
    grep -q "^OK   isZero2" <<<"$depteleomit" &&
    grep -q "^OK   onlyBRZ" <<<"$depteleomit" &&
    grep -q "^19 checked, 0 failed, 0 outside the subset" <<<"$depteleomit"; then
    echo "PASS DepTele.hs"
  else
    echo "FAIL DepTele.hs: expected all 19 bindings in ordinary and omit modes"
    exit 1
  fi
}

check_dep_reject() {
  local depreject
  echo "=== DepReject.hs at -O0, failing alternatives dropped ==="
  depreject=$("$build_dir/dhcore-import-dep" "$ohs_libdir" "$build_dir/import-dep-out/DepReject-omit-O0" 0 "$ROOT/importer/examples/DepReject.hs" omit)
  if grep -q "^OK   noW " <<<"$depreject" &&
    grep -q "^SKIP badW .*omitted alternative without a contradictory equation" <<<"$depreject" &&
    grep -q "^1 checked, 0 failed, 1 outside the subset" <<<"$depreject"; then
    echo "PASS DepReject.hs"
  else
    echo "FAIL DepReject.hs"
    echo "$depreject"
    exit 1
  fi
}

check_dep_eq() {
  local depeq
  # shellcheck disable=SC2046
  depeq=$(run_dep_example "$ROOT/importer/examples/DepEq.hs" $(ex_opts 0 1 2)) || { echo "$depeq"; exit 1; }
  echo "$depeq"
  if grep -q "^OK   plusZero " <<<"$depeq" &&
    grep -q "^OK   checkPlusZero2 " <<<"$depeq" &&
    grep -q "^OK   plusSucc " <<<"$depeq" &&
    grep -q "^OK   plusAssoc " <<<"$depeq" &&
    grep -q "^OK   notInvolutive " <<<"$depeq" &&
    grep -q "^OK   congSucc " <<<"$depeq" &&
    grep -q "^OK   succInjective " <<<"$depeq" &&
    grep -q "^OK   symNat " <<<"$depeq" &&
    grep -q "^OK   transNat " <<<"$depeq" &&
    grep -q "^OK   useBoxedEq " <<<"$depeq" &&
    grep -q "^OK   mkBoxedEq " <<<"$depeq" &&
    grep -q "^OK   partialWitness " <<<"$depeq" &&
    grep -q "^OK   partialWitness1 " <<<"$depeq" &&
    grep -q "^OK   useTB " <<<"$depeq" &&
    grep -q "^OK   checkUseTB " <<<"$depeq" &&
    grep -q "^OK   impossibleTB " <<<"$depeq" &&
    grep -q "^OK   impossibleArrCon " <<<"$depeq" &&
    grep -q "^OK   castTypeEq " <<<"$depeq" &&
    grep -q "^OK   symTypeEq " <<<"$depeq" &&
    grep -q "^OK   arrCongType " <<<"$depeq" &&
    grep -q "^OK   arrDomType " <<<"$depeq" &&
    grep -q "^OK   arrCodType " <<<"$depeq" &&
    grep -q "^OK   useBoxedEqType " <<<"$depeq" &&
    grep -q "^OK   mkBoxedEqType " <<<"$depeq" &&
    grep -q "^OK   boxedEqAtType " <<<"$depeq" &&
    grep -q "^28 checked, 0 failed, 0 outside the subset" <<<"$depeq" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -q "^29 checked, 0 failed, 0 outside the subset" <<<"$depeq"; }; then
    echo "PASS DepEq.hs"
  else
    echo "FAIL DepEq.hs: expected 28 bindings at -O0 and 29 at -O1/-O2 in the subset"
    exit 1
  fi
}

check_dep_ho() {
  local depho
  # shellcheck disable=SC2046
  depho=$(run_dep_example "$ROOT/importer/examples/DepHO.hs" $(ex_opts 0 1 2)) || { echo "$depho"; exit 1; }
  echo "$depho"
  if grep -q "^OK   applyFunBox " <<<"$depho" &&
    grep -q "^OK   decBit " <<<"$depho" &&
    grep -q "^OK   checkDecBitEq " <<<"$depho" &&
    grep -q "^OK   checkDecBitNeq " <<<"$depho" &&
    grep -q "^OK   isoRefl " <<<"$depho" &&
    grep -q "^OK   isoSym " <<<"$depho" &&
    grep -q "^OK   isoComp " <<<"$depho" &&
    grep -q "^OK   usePolyBox " <<<"$depho" &&
    grep -q "^OK   useDepFunBox " <<<"$depho" &&
    grep -q "^OK   castHOBox " <<<"$depho" &&
    grep -q "^OK   evalCastHOBox " <<<"$depho" &&
    grep -q "^OK   coerceFunWrap " <<<"$depho" &&
    grep -q "^OK   evalCoerceFunWrap " <<<"$depho" &&
    grep -q "^19 checked, 0 failed, 0 outside the subset" <<<"$depho" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -Eq "^(24|27) checked, 0 failed, 0 outside the subset" <<<"$depho"; }; then
    echo "PASS DepHO.hs"
  else
    echo "FAIL DepHO.hs: expected 19 checked at -O0 and 24 or 27 at -O1/-O2 in the subset"
    exit 1
  fi
}

check_dep_param_idx() {
  local depparam
  # shellcheck disable=SC2046
  depparam=$(run_dep_example "$ROOT/importer/examples/DepParamIdx.hs" $(ex_opts 0 1 2)) || { echo "$depparam"; exit 1; }
  echo "$depparam"
  if grep -q "^OK   inSubsetM " <<<"$depparam" &&
    grep -q "^OK   useRetM " <<<"$depparam" &&
    grep -q "^OK   tagList " <<<"$depparam" &&
    grep -q "^OK   tagListDefault " <<<"$depparam" &&
    grep -q "^OK   tagNil " <<<"$depparam" &&
    grep -q "^OK   tagCons " <<<"$depparam" &&
    grep -q "^OK   tagConsDefault " <<<"$depparam" &&
    grep -q "^OK   appendNilR " <<<"$depparam" &&
    grep -q "^OK   checkAppendNilR " <<<"$depparam" &&
    grep -q "^OK   tagMaybe " <<<"$depparam" &&
    grep -q "^OK   tagJustZ " <<<"$depparam" &&
    grep -q "^OK   constOpenKind " <<<"$depparam" &&
    grep -q "^OK   idOpenList " <<<"$depparam" &&
    grep -q "^OK   tagAge " <<<"$depparam" &&
    grep -q "^OK   idFunKind " <<<"$depparam" &&
    grep -q "^16 checked, 0 failed, 0 outside the subset" <<<"$depparam" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -q "^18 checked, 0 failed, 0 outside the subset" <<<"$depparam"; }; then
    echo "PASS DepParamIdx.hs"
  else
    echo "FAIL DepParamIdx.hs: expected 16 bindings at -O0 and 18 at -O1/-O2 in the subset"
    exit 1
  fi
}

check_dep_tele_kind() {
  local deptelekind
  # shellcheck disable=SC2046
  deptelekind=$(run_dep_example "$ROOT/importer/examples/DepTeleKind.hs" $(ex_opts 0 1 2)) || { echo "$deptelekind"; exit 1; }
  echo "$deptelekind"
  if grep -q "^OK   symPoly " <<<"$deptelekind" &&
    grep -q "^OK   transPoly " <<<"$deptelekind" &&
    grep -q "^OK   congPoly " <<<"$deptelekind" &&
    grep -q "^OK   usePolyBoxedEq " <<<"$deptelekind" &&
    grep -q "^OK   unIs " <<<"$deptelekind" &&
    grep -q "^OK   useIsZ " <<<"$deptelekind" &&
    grep -q "^OK   coerceOpenRet " <<<"$deptelekind" &&
    grep -q "^OK   evalCoerceOpenRet " <<<"$deptelekind" &&
    grep -q "^OK   unDepEx " <<<"$deptelekind" &&
    grep -q "^OK   evalDepEx " <<<"$deptelekind" &&
    grep -q "^OK   lookupVal " <<<"$deptelekind" &&
    grep -q "^OK   evalLookup " <<<"$deptelekind" &&
    grep -Eq "^(17|18) checked, 0 failed, 0 outside the subset" <<<"$deptelekind" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -q "^18 checked, 0 failed, 0 outside the subset" <<<"$deptelekind"; }; then
    echo "PASS DepTeleKind.hs"
  else
    echo "FAIL DepTeleKind.hs: expected 17 bindings at -O0 and 18 at -O1/-O2 in the subset"
    exit 1
  fi
}

check_dep_higher_kind() {
  local dephk
  # shellcheck disable=SC2046
  dephk=$(run_dep_example "$ROOT/importer/examples/DepHigherKind.hs" $(ex_opts 0 1)) || { echo "$dephk"; exit 1; }
  echo "$dephk"
  if grep -q "^OK   useHK " <<<"$dephk" &&
    grep -q "^OK   mapHK " <<<"$dephk" &&
    grep -q "^OK   useNatF " <<<"$dephk" &&
    grep -q "^OK   useDepHK " <<<"$dephk" &&
    grep -q "^OK   headAll " <<<"$dephk" &&
    grep -q "^OK   mapAll " <<<"$dephk" &&
    grep -q "^OK   castNatF " <<<"$dephk" &&
    grep -q "^OK   evalCastNatF " <<<"$dephk" &&
    grep -q "^OK   congApp " <<<"$dephk" &&
    grep -q "^OK   congFun " <<<"$dephk" &&
    grep -q "^OK   impossibleHK " <<<"$dephk" &&
    grep -q "^OK   coerceMaybeBox " <<<"$dephk" &&
    grep -q "^OK   coercePartial " <<<"$dephk" &&
    grep -q "^OK   evalCoercePartial " <<<"$dephk" &&
    grep -q "^OK   coerceFlip " <<<"$dephk" &&
    grep -q "^OK   useHKEx " <<<"$dephk" &&
    grep -q "^OK   evalHKEx " <<<"$dephk" &&
    grep -q "^30 checked, 0 failed, 0 outside the subset" <<<"$dephk" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -Eq "^(33|34) checked, 0 failed, 0 outside the subset" <<<"$dephk"; }; then
    echo "PASS DepHigherKind.hs"
  else
    echo "FAIL DepHigherKind.hs: expected 30 bindings at -O0 and 33 or 34 at -O1 in the subset"
    exit 1
  fi
}

check_dep_class() {
  local depclass
  # shellcheck disable=SC2046
  depclass=$(run_dep_example "$ROOT/importer/examples/DepClass.hs" $(ex_opts 0 1 2)) || { echo "$depclass"; exit 1; }
  echo "$depclass"
  if grep -q "^OK   useFlag " <<<"$depclass" &&
    grep -q "^OK   evalFlagBool " <<<"$depclass" &&
    grep -q "^OK   evalFlagNat " <<<"$depclass" &&
    grep -q "^OK   diffMaybe " <<<"$depclass" &&
    grep -q "^OK   evalEqMaybe " <<<"$depclass" &&
    grep -q "^OK   evalNeqMaybe " <<<"$depclass" &&
    grep -q "^OK   eqViaOrd " <<<"$depclass" &&
    grep -q "^OK   ltViaOrd " <<<"$depclass" &&
    grep -q "^OK   evalLtOrd " <<<"$depclass" &&
    grep -q "^OK   evalMyMap " <<<"$depclass" &&
    grep -q "^OK   withDict " <<<"$depclass" &&
    grep -q "^OK   evalDict " <<<"$depclass" &&
    grep -q "^OK   checkEqBox " <<<"$depclass" &&
    grep -q "^OK   evalEqBox " <<<"$depclass" &&
    grep -q "^OK   useCG " <<<"$depclass" &&
    grep -q "^OK   evalCG " <<<"$depclass" &&
    grep -q "^OK   castBySame " <<<"$depclass" &&
    grep -q "^OK   evalSame " <<<"$depclass" &&
    grep -q "^OK   evalIsZero " <<<"$depclass" &&
    grep -q "^OK   evalIsNotZero " <<<"$depclass" &&
    grep -q "^46 checked, 0 failed, 0 outside the subset" <<<"$depclass" &&
    { [[ "$fast_mode" -eq 1 ]] || grep -q "^44 checked, 0 failed, 0 outside the subset" <<<"$depclass"; }; then
    echo "PASS DepClass.hs"
  else
    echo "FAIL DepClass.hs: expected 46 bindings at -O0 and 44 at -O1/-O2 in the subset"
    exit 1
  fi
}

check_dep_depfun_opt() {
  local lvl=$1 depdepfun count_re
  depdepfun=$(run_dep_example "$ROOT/importer/examples/DepDepFunCo.hs" "$lvl") || { echo "$depdepfun"; exit 1; }
  echo "$depdepfun"
  case "$lvl" in
    0) count_re='^(16|17) checked, 0 failed, 0 outside the subset' ;;
    1) count_re='^(18|20) checked, 0 failed, 0 outside the subset' ;;
    *) count_re='^(17|20) checked, 0 failed, 0 outside the subset' ;;
  esac
  if grep -q "^OK   plusZero " <<<"$depdepfun" &&
    grep -q "^OK   plusZeroL " <<<"$depdepfun" &&
    grep -q "^OK   castPiDom " <<<"$depdepfun" &&
    grep -q "^OK   castPiPoly " <<<"$depdepfun" &&
    grep -q "^OK   castPiStep " <<<"$depdepfun" &&
    grep -q "^OK   castPiBox " <<<"$depdepfun" &&
    grep -q "^OK   castPiBoxStep " <<<"$depdepfun" &&
    grep -q "^OK   unwrapBoxKeep " <<<"$depdepfun" &&
    grep -q "^OK   castPiStepAndNewtype " <<<"$depdepfun" &&
    grep -q "^OK   evalCastPiDom " <<<"$depdepfun" &&
    grep -q "^OK   evalCastPiPoly " <<<"$depdepfun" &&
    grep -q "^OK   evalCastPiStep " <<<"$depdepfun" &&
    grep -q "^OK   evalCastPiBoxStep " <<<"$depdepfun" &&
    grep -q "^OK   evalCastPiStepAndNewtype " <<<"$depdepfun" &&
    grep -Eq "$count_re" <<<"$depdepfun"; then
    :
  else
    echo "FAIL DepDepFunCo.hs: expected all DepDepFunCo bindings in the subset at -O$lvl"
    exit 1
  fi
}

check_dep_slottm() {
  local lvl depslottm counts binding
  for lvl in $(ex_opts 0 1 2); do
    depslottm=$(run_dep_example "$ROOT/importer/examples/DepSlotTm.hs" "$lvl") || { echo "$depslottm"; exit 1; }
    echo "$depslottm"

    for binding in pair unpackTwo useTmBox castTmBox unwrapTmWrap useTmEx \
      evenTag oddTag evalPair evalCastTmBox evalTmWrap evalTmEx evalEvenTag; do
      grep -Fq "OK   $binding ::" <<<"$depslottm" || { echo "FAIL DepSlotTm.hs at -O$lvl: expected checked $binding"; exit 1; }
    done
    for binding in evenTag oddTag; do
      grep -Fxq "OK   $binding: the kernel rejects the changed binding" <<<"$depslottm" ||
        { echo "FAIL DepSlotTm.hs at -O$lvl: expected rejected mutation of $binding"; exit 1; }
    done

    if [[ "$lvl" -eq 0 ]]; then
      counts="19 checked, 0 failed, 0 outside the subset"
    else
      counts="22 checked, 0 failed, 0 outside the subset"
      grep -Eq '^OK +\$woddTag :: .*\(#' <<<"$depslottm" &&
      grep -Fxq 'OK   $woddTag: the kernel rejects the changed binding' <<<"$depslottm" ||
        { echo "FAIL DepSlotTm.hs at -O$lvl: expected the checked native worker and rejected mutation"; exit 1; }
    fi
    grep -Fxq "$counts" <<<"$depslottm" &&
    ! grep -Fq '[assumes:' <<<"$depslottm" &&
    grep -Eq '^ +evalEvenTag = ECon .* \(Succ Zero\) \[\] \[\] \[\] \[\] \[\]$' <<<"$depslottm" ||
      { echo "FAIL DepSlotTm.hs at -O$lvl: expected $counts, no assumptions and True"; exit 1; }
  done
  echo "PASS DepSlotTm.hs"
}

check_dep_instco() {
  local depinstco
  # shellcheck disable=SC2046
  depinstco=$(run_dep_example "$ROOT/importer/examples/DepInstCo.hs" $(ex_opts 0 1 2)) || { echo "$depinstco"; exit 1; }
  echo "$depinstco"
  if grep -q "^OK   castEq " <<<"$depinstco" &&
    grep -q "^OK   castForallIdx " <<<"$depinstco" &&
    grep -q "^OK   castForallIdxVar " <<<"$depinstco" &&
    grep -q "^OK   useCastForallIdx " <<<"$depinstco" &&
    grep -q "^4 checked, 0 failed, 0 outside the subset" <<<"$depinstco" &&
    grep -q "^3 changed bindings rejected, 0 accepted, 1 not changed" <<<"$depinstco"; then
    echo "PASS DepInstCo.hs"
  else
    echo "FAIL DepInstCo.hs: expected all 4 bindings in the subset and 3 mutations rejected"
    exit 1
  fi
}

check_dep_heq() {
  local depheq
  # shellcheck disable=SC2046
  depheq=$(run_dep_example "$ROOT/importer/examples/DepHEq.hs" $(ex_opts 0 1 2)) || { echo "$depheq"; exit 1; }
  echo "$depheq"
  if grep -q "^OK   heqRefl " <<<"$depheq" &&
    grep -q "^OK   heqCast " <<<"$depheq" &&
    grep -q "^OK   heqSym " <<<"$depheq" &&
    grep -q "^OK   heqTrans " <<<"$depheq" &&
    grep -q "^OK   heqVecRefl " <<<"$depheq" &&
    grep -q "^OK   heqVecSym " <<<"$depheq" &&
    grep -q "^OK   heqVecLen " <<<"$depheq" &&
    grep -q "^OK   heqDict " <<<"$depheq" &&
    grep -q "^OK   useHeqDict " <<<"$depheq" &&
    grep -q "^OK   heqDictCast " <<<"$depheq" &&
    grep -q "^OK   useHeqDictCast " <<<"$depheq" &&
    grep -q "^OK   useMyHEq " <<<"$depheq" &&
    grep -q "^OK   mkMyHEqVal " <<<"$depheq" &&
    grep -q "^OK   useMyHEqVal " <<<"$depheq" &&
    grep -q "^OK   tagHRefl " <<<"$depheq" &&
    grep -q "^17 checked, 0 failed, 0 outside the subset" <<<"$depheq" &&
    grep -q "^10 changed bindings rejected, 0 accepted, 7 not changed" <<<"$depheq" &&
    { [[ "$fast_mode" -eq 1 ]] || { grep -q "^16 checked, 0 failed, 0 outside the subset" <<<"$depheq" && grep -q "^10 changed bindings rejected, 0 accepted, 6 not changed" <<<"$depheq"; }; }; then
    echo "PASS DepHEq.hs"
  else
    echo "FAIL DepHEq.hs: expected all bindings in the subset at -O0/-O1/-O2 and 10 mutations rejected"
    exit 1
  fi
}

check_dep_forallco() {
  local depforallco
  # shellcheck disable=SC2046
  depforallco=$(run_dep_example "$ROOT/importer/examples/DepForAllCo.hs" $(ex_opts 0 1 2)) || { echo "$depforallco"; exit 1; }
  echo "$depforallco"
  if grep -q "^OK   forAllIndexDep " <<<"$depforallco" &&
    grep -q "^OK   forAllHigherDep " <<<"$depforallco" &&
    grep -q "^OK   hetApp " <<<"$depforallco" &&
    grep -q "^OK   hetEqBinder " <<<"$depforallco" &&
    grep -q "^OK   hetCoArrTransport " <<<"$depforallco" &&
    grep -q "^OK   coerceWrapIndex " <<<"$depforallco" &&
    grep -q "^OK   coerceWrapConst " <<<"$depforallco" &&
    grep -q "^OK   coerceWrapHigher " <<<"$depforallco" &&
    grep -q "^OK   coerceWrapHigherConst " <<<"$depforallco" &&
    grep -q "^OK   coerceForAllIndex " <<<"$depforallco" &&
    grep -q "^OK   coerceForAllConst " <<<"$depforallco" &&
    grep -q "^OK   coerceForAllHigher " <<<"$depforallco" &&
    grep -q "^OK   wrapIndexUnwrap " <<<"$depforallco" &&
    grep -q "^OK   wrapHigherUnwrap " <<<"$depforallco" &&
    grep -q "^OK   useForAllIndexDep " <<<"$depforallco" &&
    grep -q "^OK   useForAllHigherDep " <<<"$depforallco" &&
    grep -q "^OK   useHetApp " <<<"$depforallco" &&
    grep -q "^27 checked, 0 failed, 0 outside the subset" <<<"$depforallco" &&
    grep -q "^27 changed bindings rejected, 0 accepted, 0 not changed" <<<"$depforallco" &&
    { [[ "$fast_mode" -eq 1 ]] || { grep -q "^36 checked, 0 failed, 0 outside the subset" <<<"$depforallco" && grep -q "^34 changed bindings rejected, 0 accepted, 2 not changed" <<<"$depforallco"; }; }; then
    echo "PASS DepForAllCo.hs"
  else
    echo "FAIL DepForAllCo.hs: expected all bindings in the subset at -O0/-O1/-O2 and all mutations rejected"
    exit 1
  fi
}

check_dep_exists() {
  local lvl depexists binding
  for lvl in $(ex_opts 0 1 2); do
    depexists=$(run_dep_example "$ROOT/importer/examples/DepExists.hs" "$lvl") || { echo "$depexists"; exit 1; }
    echo "$depexists"
    for binding in transportExplicit congImplicit; do
      if ! grep -q "^OK   $binding ::" <<<"$depexists"; then
        echo "FAIL DepExists.hs: missing $binding at -O$lvl"
        exit 1
      fi
    done
  done
  echo "PASS DepExists.hs"
}

check_dep_linear() {
  local lvl deplinear ohs_lvl ohs_dir ohs_file ohs_out
  for lvl in $(ex_opts 0 1 2); do
    deplinear=$("$build_dir/dhcore-import-dep" --check-linear "$ohs_libdir" "$build_dir/import-deplinear-O$lvl" "$lvl" "$ROOT/importer/examples/DepLinear.hs" both) || { echo "$deplinear"; exit 1; }
    if ! grep -q "^OK   dupUr :: .* \[linear\]$" <<<"$deplinear" ||
       ! grep -q "^OK   useWeakenedBool :: .* \[linear\]$" <<<"$deplinear" ||
       ! grep -q "^OK   lZip :: .* \[linear\]$" <<<"$deplinear" ||
       ! grep -q "checked, 0 failed," <<<"$deplinear" ||
       ! grep -q "changed bindings rejected, 0 accepted," <<<"$deplinear" ||
       ! grep -q "linear mutations rejected, 0 accepted," <<<"$deplinear"; then
      echo "$deplinear"
      echo "FAIL DepLinear.hs --check-linear at -O$lvl"
      exit 1
    fi
    if [[ "$lvl" -eq 0 ]]; then
      if ! grep -q "^45 checked, 0 failed, 0 outside the subset$" <<<"$deplinear" ||
         ! grep -q "^45 changed bindings rejected, 0 accepted, 0 not changed$" <<<"$deplinear" ||
         ! grep -q "^35 linear mutations rejected, 0 accepted, 10 not changed$" <<<"$deplinear"; then
        echo "$deplinear"
        echo "FAIL DepLinear.hs: unexpected -O0 counts"
        exit 1
      fi
    fi
  done
  ohs_lvl=2
  if [[ "$fast_mode" -eq 1 ]]; then ohs_lvl=0; fi
  ohs_dir="$build_dir/ohs-deplinear"
  ohs_file="$ohs_dir/DepLinear.ohs"
  mkdir -p "$ohs_dir"
  "$build_dir/dhcore-export" "$ohs_libdir" "$ohs_dir" "$ohs_lvl" "$ROOT/importer/examples/DepLinear.hs" "$ohs_file" >/dev/null
  ohs_out=$("$build_dir/dhcore-check" --check-linear "$ohs_file" both) || { echo "$ohs_out"; exit 1; }
  if ! grep -q "checked, 0 failed," <<<"$ohs_out" ||
     ! grep -q "changed bindings rejected, 0 accepted," <<<"$ohs_out" ||
     ! grep -q "linear mutations rejected, 0 accepted," <<<"$ohs_out"; then
    echo "$ohs_out"
    echo "FAIL DepLinear.hs GHC-free .ohs --check-linear at -O$ohs_lvl"
    exit 1
  fi
  echo "PASS DepLinear.hs (--check-linear + GHC-free .ohs + linear mutation rejection)"
}

# D1 step 4a (PLAN Slice 15): the recognizer of the logical fragment gives the
# recursor rule LTyFixNat to the imported plus, and rejects half (a negative
# control of the rule: its recursive call is not on the predecessor).
check_dep_plus_logical() {
  local lvl out
  for lvl in $(ex_opts 0 2); do
    out=$("$build_dir/dhcore-import-dep" --check-logical "$ohs_libdir" "$build_dir/import-depplus-logical-O$lvl" "$lvl" "$ROOT/importer/examples/DepPlus.hs") || { echo "$out"; exit 1; }
    if ! grep -q "^OK   plus :: .* \[logical fix\]" <<<"$out" ||
       ! grep -q "^OK   half :: " <<<"$out" ||
       grep -q "^OK   half :: .*\[logical" <<<"$out"; then
      echo "$out"
      echo "FAIL DepPlus.hs --check-logical at -O$lvl"
      exit 1
    fi
  done
  echo "PASS DepPlus.hs --check-logical (plus is LTyFixNat, half is not logical)"
}

# Check the logical rule on both retained proofs. The raw check tests
# single changes to the first imported proof.
check_dep_retained_fix() {
  local lvl out_dir artifact out
  for lvl in $(ex_opts 0 2); do
    out_dir="$build_dir/import-retained-fix-O$lvl"
    mkdir -p "$out_dir"
    artifact="$out_dir/DepDepFunCo.ohs"
    out=$("$build_dir/dhcore-import-dep" --no-eval --check-logical --emit-ohs "$artifact" \
      "$ohs_libdir" "$out_dir" "$lvl" "$ROOT/importer/examples/DepDepFunCo.hs") || { echo "$out"; exit 1; }
    if ! grep -q '^OK   plusZero :: .* \[logical fix\]' <<<"$out" ||
       ! grep -q '^OK   plusZeroL :: .* \[logical fix\]' <<<"$out"; then
      echo "$out"
      echo "FAIL DepDepFunCo.hs --check-logical at -O$lvl"
      exit 1
    fi
    "$build_dir/raw-checks" --retained-fix "$artifact"
  done
  echo "PASS DepDepFunCo.hs retained recursion controls"
}

# D1 step 5a: check the logical rule and the rejected structural shapes.
check_dep_data_fix() {
  local lvl out_dir artifact out
  for lvl in $(ex_opts 0 2); do
    out_dir="$build_dir/import-data-fix-O$lvl"
    mkdir -p "$out_dir"
    artifact="$out_dir/DepStructuralFix.ohs"
    out=$("$build_dir/dhcore-import-dep" --no-eval --check-logical --emit-ohs "$artifact" \
      "$ohs_libdir" "$out_dir" "$lvl" "$ROOT/importer/examples/DepStructuralFix.hs") || { echo "$out"; exit 1; }
    if ! grep -q '^OK   listLength :: .* \[logical fix\]' <<<"$out" ||
       ! grep -q '^OK   listAppend :: .* \[logical fix\]' <<<"$out" ||
       ! grep -q '^OK   treeMirror :: .* \[logical fix\]' <<<"$out" ||
       ! grep -q '^OK   listRebuild :: ' <<<"$out" ||
       grep -q '^OK   listRebuild :: .*\[logical' <<<"$out"; then
      echo "$out"
      echo "FAIL DepStructuralFix.hs --check-logical at -O$lvl"
      exit 1
    fi
    "$build_dir/raw-checks" --data-fix "$artifact"
  done
  echo "PASS DepStructuralFix.hs logical unary and curried recursion, mutation and demand controls"
}

# Require only logical-argument errors and check the failing expressions.
legacy_argument_errors() {
  local log=$1 count=$2 site
  shift 2
  [[ "$(grep -c 'error:' "$log")" -eq "$count" && "$(grep -Fc '[GHC-89317]' "$log")" -eq "$count" ]] || return 1
  for site in "$@"; do grep -Fq "$site" "$log" || return 1; done
}

# Link a signed provider and its two-index client from package interfaces.
check_signed_transport() {
  local fixture=$1 out_dir pkg_db base_id ghc_pkg mod unit upstream
  shift
  local -a deps=() packages=() units=() artifacts=()
  mkdir -p "$build_dir/$fixture-transport"
  out_dir=$(cd "$build_dir/$fixture-transport" && pwd)
  pkg_db="$out_dir/db"
  ghc_pkg="$(dirname "$(command -v "$GHC")")/ghc-pkg"
  base_id=$("$ghc_pkg" --global field base id --simple-output)
  if [[ ! -d "$pkg_db" ]]; then
    "$ghc_pkg" init "$pkg_db"
  fi
  for mod in "$@"; do
    local source_dir="$out_dir/target-$mod" package_dir="$out_dir/package-$mod"
    mkdir -p "$source_dir" "$package_dir"
    cp "$ROOT/importer/examples/$fixture/$mod.hs" "$source_dir/"
    "$build_dir/dhcore-import-dep" --no-eval --emit-ohs "$out_dir/$mod.ohs" \
      --package-db "$pkg_db" "${packages[@]}" "${deps[@]}" \
      "$ohs_libdir" "$out_dir" 0 "$source_dir/$mod.hs"
    artifacts+=("$out_dir/$mod.ohs")
    if [[ "$mod" == "${!#}" ]]; then break; fi
    unit="dhcore-$fixture-${mod,,}-0"
    local -a flags=()
    for upstream in "${units[@]}"; do flags+=(-package-id "$upstream"); done
    "$GHC" -v0 -package-env - -fforce-recomp -O0 -c -dcore-lint -dstg-lint \
      -fwrite-totality -fno-zap-coercions -fno-erase-total-proofs \
      -package-db "$pkg_db" "${flags[@]}" -this-unit-id "$unit" \
      -hidir "$package_dir" -odir "$package_dir" "$source_dir/$mod.hs"
    mv "$source_dir/$mod.hs" "$source_dir/$mod.source"
    ar rcs "$package_dir/libHS$unit.a" "$package_dir/$mod.o"
    cat > "$package_dir/package.conf" <<EOF_PKG
name: ${unit%-0}
version: 0
id: $unit
key: $unit
exposed: True
exposed-modules: $mod
import-dirs: $package_dir
library-dirs: $package_dir
hs-libraries: HS$unit
depends: $base_id ${units[*]}
EOF_PKG
    "$ghc_pkg" --package-db "$pkg_db" update "$package_dir/package.conf"
    deps+=(--dep "$out_dir/$mod.ohs")
    packages+=(--package "$unit")
    units+=("$unit")
  done
  "$build_dir/raw-checks" "--$fixture" "${artifacts[@]}"
}

# Replay the two provider premises across a source-hidden import.
check_declared_premises() {
  local lvl out_dir provider consumer native observation expected runtime pkg_dir pkg_db ghc_pkg base_id verdict
  local provider_unit=dhcore-mode-provider-0
  local -a provider_flags native_flags
  ghc_pkg="$(dirname "$(command -v "$GHC")")/ghc-pkg"
  base_id=$("$ghc_pkg" --global field base id --simple-output)
  for lvl in $(ex_opts 0 2); do
    mkdir -p "$build_dir/declared-premises-O$lvl"
    out_dir=$(cd "$build_dir/declared-premises-O$lvl" && pwd)
    native="$out_dir/native"
    pkg_dir="$out_dir/package"
    mkdir -p "$out_dir/provider" "$out_dir/consumer" "$out_dir/import" "$out_dir/stale" "$native" "$pkg_dir"
    provider="$out_dir/provider/ModeProvider.hs"
    consumer="$out_dir/consumer/ModeConsumer.hs"
    cp "$ROOT/importer/examples/ModeProvider.hs" "$provider"
    cp "$ROOT/importer/examples/ModeConsumer.hs" "$consumer"
    "$build_dir/dhcore-import-dep" --no-eval --emit-ohs "$out_dir/ModeProvider.ohs" \
      "$ohs_libdir" "$out_dir/import" "$lvl" "$provider"
    provider_flags=(-v0 -package-env - -fforce-recomp -O"$lvl" -c -dcore-lint -dstg-lint
      -fwrite-totality -fomit-interface-pragmas -fno-write-if-simplified-core -this-unit-id "$provider_unit")
    "$GHC" "${provider_flags[@]}" -hidir "$pkg_dir" -odir "$pkg_dir" "$provider"
    # Same qualified name and arrow, weaker published premises.
    sed 's/^ignoreP :: %L /ignoreP :: %P /' "$provider" >"$out_dir/stale/ModeProvider.hs"
    "$GHC" "${provider_flags[@]}" -hidir "$out_dir/stale" -odir "$out_dir/stale" "$out_dir/stale/ModeProvider.hs"
    mv "$provider" "$out_dir/ModeProvider.source"
    # The GHC API needs source for a home module. Expose only the package interface.
    pkg_db="$out_dir/provider-db"
    if [[ ! -d "$pkg_db" ]]; then
      "$ghc_pkg" init "$pkg_db"
    fi
    ar rcs "$pkg_dir/libHS$provider_unit.a" "$pkg_dir/ModeProvider.o"
    cat >"$out_dir/provider.conf" <<EOF_PKG
name: dhcore-mode-provider
version: 0
id: $provider_unit
key: $provider_unit
exposed: True
exposed-modules: ModeProvider
import-dirs: $pkg_dir
library-dirs: $pkg_dir
hs-libraries: HS$provider_unit
depends: $base_id
EOF_PKG
    "$ghc_pkg" --package-db "$pkg_db" update "$out_dir/provider.conf"
    provider_flags=(-package-db "$pkg_db" -package-id "$provider_unit")
    "$build_dir/dhcore-import-dep" --no-eval --dep "$out_dir/ModeProvider.ohs" \
      --package-db "$pkg_db" --package "$provider_unit" \
      --emit-ohs "$out_dir/ModeConsumer.ohs" "$ohs_libdir" "$out_dir/import" "$lvl" \
      "$consumer"
    native_flags=(-v0 -package-env - -fforce-recomp -O"$lvl" -c -dcore-lint -dstg-lint
      "${provider_flags[@]}" -i"$native" -hidir "$native" -odir "$native")
    "$GHC" "${native_flags[@]}" "$consumer"
    mv "$consumer" "$out_dir/ModeConsumer.source"
    "$build_dir/raw-checks" --declared-premises "$ohs_libdir" "$provider_unit" \
      "$pkg_dir/ModeProvider.hi" "$native/ModeConsumer.hi" "$out_dir/stale/ModeProvider.hi" \
      "$out_dir/ModeProvider.ohs" "$out_dir/ModeConsumer.ohs"
    "$build_dir/dhcore-check" --no-eval --check-declared-premises --dep "$out_dir/ModeProvider.ohs" \
      "$out_dir/ModeConsumer.ohs" >"$out_dir/unary-premises.stdout"
    for verdict in \
      'UNARY ModeProvider.ignoreP: proved with programmatic input' \
      'UNARY ModeProvider.idP: proved for finite input' \
      'UNARY ModeProvider.idL: proved with logical input' \
      'UNARY ModeProvider.strictP: proved for finite input' \
      'UNARY ModeProvider.strictL: proved with logical input' \
      'UNARY ModeConsumer.pass: proved with programmatic input' \
      'UNARY ModeConsumer.legacyFinite: unsupported'; do
      if ! grep -Fxq "$verdict" "$out_dir/unary-premises.stdout"; then
        cat "$out_dir/unary-premises.stdout"
        echo "FAIL independent unary premise: $verdict"
        exit 1
      fi
    done

    "$build_dir/dhcore-import-dep" --no-eval --emit-ohs "$out_dir/MixedProvider.ohs" \
      "$ohs_libdir" "$out_dir/import" "$lvl" "$ROOT/importer/examples/MixedProvider.hs"
    "$build_dir/dhcore-check" --no-eval --check-declared-premises \
      "$out_dir/MixedProvider.ohs" >"$out_dir/binary-premises.stdout"
    for verdict in \
      'BINARY MixedProvider.first: proved with logical first input and programmatic second input' \
      'BINARY MixedProvider.second: proved with programmatic first input and logical second input'; do
      if ! grep -Fxq "$verdict" "$out_dir/binary-premises.stdout"; then
        cat "$out_dir/binary-premises.stdout"
        echo "FAIL independent binary premise: $verdict"
        exit 1
      fi
    done

    cp "$ROOT/importer/examples/ModeLegacyStatic.hs" "$native/"
    cp "$ROOT/importer/examples/ModeLegacyNative.hs" "$native/Main.hs"

    # Checked logical declarations require the legacy input to be finite.
    "$GHC" "${native_flags[@]}" "$native/ModeLegacyStatic.hs"
    if "$GHC" "${native_flags[@]}" -DCHECK_BOTTOM "$native/ModeLegacyStatic.hs" >"$native/legacy-static.stderr" 2>&1 ||
      ! legacy_argument_errors "$native/legacy-static.stderr" 1 'invalid = uses (idP (error "legacy static bottom"))'; then
      cat "$native/legacy-static.stderr"
      echo "FAIL legacy all-finite certificate in a checked logical declaration at -O$lvl"
      exit 1
    fi

    # Later compilers observe an ordinary Bool at a programmatic call site.
    if "$GHC" "${native_flags[@]}" -DCHECK_OBSERVATION "$native/Main.hs" >"$native/observation.stderr" 2>&1; then
      "$GHC" "${native_flags[@]}" -DCHECK_BOTTOM "$native/Main.hs"
      expected=$'(True,True)\nlegacy programmatic bottom demanded\nTrue'
      observation="checked programmatic Bool observation"
    else
      if ! legacy_argument_errors "$native/observation.stderr" 1 'observe b = uses b'; then
        cat "$native/observation.stderr"
        echo "FAIL ordinary Bool observation probe at -O$lvl"
        exit 1
      fi
      if "$GHC" "${native_flags[@]}" -DCHECK_BOTTOM "$native/Main.hs" >"$native/legacy-programmatic.stderr" 2>&1 ||
        ! legacy_argument_errors "$native/legacy-programmatic.stderr" 2 \
          'reached = uses (idP (error "legacy programmatic bottom"))' \
          'discarded = const True (uses (idP (error "discarded legacy input")))'; then
        cat "$native/legacy-programmatic.stderr"
        echo "FAIL legacy all-finite certificate at a programmatic call site at -O$lvl"
        exit 1
      fi
      "$GHC" "${native_flags[@]}" "$native/Main.hs"
      expected="(True,True)"
      observation="static-only programmatic Bool restriction"
    fi
    "$GHC" -v0 -package-env - "${provider_flags[@]}" -rtsopts \
      "$native/Main.o" "$native/ModeConsumer.o" -o "$native/control"
    runtime=$(timeout 30 "$native/control" +RTS -M1G -RTS)
    if [[ "$runtime" != "$expected" ]]; then
      echo "FAIL declared-premises native control at -O$lvl: $runtime"
      exit 1
    fi
    echo "PASS $observation at -O$lvl"
  done
  echo "PASS declared programmatic premises and source-hidden legacy all-finite controls"
}

check_dep_logical_mode() {
  local lvl out ohs_lvl ohs_dir ohs_file ohs_out
  for lvl in $(ex_opts 0 1 2); do
    out=$("$build_dir/dhcore-import-dep" "$ohs_libdir" "$build_dir/import-deplogicalmode-O$lvl" "$lvl" "$ROOT/importer/examples/DepLogicalMode.hs" both) || { echo "$out"; exit 1; }
    if ! grep -q "^OK   idBoolLog :: .* %L " <<<"$out" ||
       ! grep -q "^OK   applyLog :: .* %L " <<<"$out" ||
       ! grep -q "^OK   useTagLog :: .* %L " <<<"$out" ||
       ! grep -q "checked, 0 failed, 0 outside the subset$" <<<"$out" ||
       ! grep -q "changed bindings rejected, 0 accepted, 0 not changed$" <<<"$out"; then
      echo "$out"
      echo "FAIL DepLogicalMode.hs at -O$lvl"
      exit 1
    fi
  done
  ohs_lvl=2
  if [[ "$fast_mode" -eq 1 ]]; then ohs_lvl=0; fi
  ohs_dir="$build_dir/ohs-deplogicalmode"
  ohs_file="$ohs_dir/DepLogicalMode.ohs"
  mkdir -p "$ohs_dir"
  "$build_dir/dhcore-export" "$ohs_libdir" "$ohs_dir" "$ohs_lvl" "$ROOT/importer/examples/DepLogicalMode.hs" "$ohs_file" >/dev/null
  ohs_out=$("$build_dir/dhcore-check" "$ohs_file" both) || { echo "$ohs_out"; exit 1; }
  if ! grep -q "checked, 0 failed, 0 outside the subset$" <<<"$ohs_out" ||
     ! grep -q "changed bindings rejected, 0 accepted, 0 not changed$" <<<"$ohs_out"; then
    echo "$ohs_out"
    echo "FAIL DepLogicalMode.hs GHC-free .ohs at -O$ohs_lvl"
    exit 1
  fi
  echo "PASS DepLogicalMode.hs (%L/%P modes + GHC-free .ohs + mutation rejection)"
}

check_dep_sized() {
  local lvl out ohs_lvl ohs_dir ohs_file ohs_out
  for lvl in $(ex_opts 0 1 2); do
    out=$("$build_dir/dhcore-import-dep" "$ohs_libdir" "$build_dir/import-depsized-O$lvl" "$lvl" "$ROOT/importer/examples/DepSized.hs" both) || { echo "$out"; exit 1; }
    if ! grep -q "^OK   singletonSList ::" <<<"$out" ||
       ! grep -q "^OK   consESList ::" <<<"$out" ||
       ! grep -q "^OK   unCoBox ::" <<<"$out" ||
       ! grep -q "^OK   mkDelayedPoly ::" <<<"$out" ||
       ! grep -q "^OK   forceDelayedPoly ::" <<<"$out" ||
       ! grep -q "^OK   coerceDelayedSub ::" <<<"$out" ||
       ! grep -q "SKIP widenSListPhase2.*Phase-2 sizeSubCov#" <<<"$out" ||
       ! grep -q "11 checked, 0 failed, 1 outside the subset$" <<<"$out" ||
       ! grep -q "changed bindings rejected, 0 accepted," <<<"$out"; then
      echo "$out"
      echo "FAIL DepSized.hs at -O$lvl"
      exit 1
    fi
  done
  ohs_lvl=2
  if [[ "$fast_mode" -eq 1 ]]; then ohs_lvl=0; fi
  ohs_dir="$build_dir/ohs-depsized"
  ohs_file="$ohs_dir/DepSized.ohs"
  mkdir -p "$ohs_dir"
  "$build_dir/dhcore-export" "$ohs_libdir" "$ohs_dir" "$ohs_lvl" "$ROOT/importer/examples/DepSized.hs" "$ohs_file" >/dev/null
  ohs_out=$("$build_dir/dhcore-check" "$ohs_file" both) || { echo "$ohs_out"; exit 1; }
  if ! grep -q "11 checked, 0 failed, 1 outside the subset$" <<<"$ohs_out" ||
     ! grep -q "SKIP widenSListPhase2.*Phase-2 sizeSubCov#" <<<"$ohs_out" ||
     ! grep -q "changed bindings rejected, 0 accepted," <<<"$ohs_out"; then
    echo "$ohs_out"
    echo "FAIL DepSized.hs GHC-free .ohs at -O$ohs_lvl"
    exit 1
  fi
  echo "PASS DepSized.hs (Size/ExtSize/CoDecl/Delayed/SubDelay + fail-closed Phase-2 sizeSubCov# + GHC-free .ohs)"
}

check_dep_function_witness() {
  local lvl higher binding
  for lvl in $(ex_opts 0 1 2); do
    higher=$(run_dep_example "$ROOT/importer/examples/DepFunctionWitness.hs" "$lvl") || { echo "$higher"; exit 1; }
    for binding in use useField test testField; do
      grep -q "^OK   $binding ::" <<<"$higher" || { echo "$higher"; echo "FAIL DepFunctionWitness.$binding at -O$lvl"; exit 1; }
    done
    for binding in use useField; do
      grep -q "^OK   $binding: the kernel rejects the changed binding" <<<"$higher" || { echo "$higher"; exit 1; }
    done
    if grep -Fq 'existential unpack:' <<<"$higher"; then echo "$higher"; exit 1; fi
  done
}

check_dep_observed_case() {
  local lvl observed binding
  for lvl in $(ex_opts 0 2); do
    observed=$(run_dep_example "$ROOT/importer/examples/DepObservedCase.hs" "$lvl") || { echo "$observed"; exit 1; }
    for binding in callback delay observed delayed; do
      grep -q "^OK   $binding ::" <<<"$observed" || { echo "$observed"; exit 1; }
    done
    grep -q '^OK   callback: the kernel rejects the changed binding' <<<"$observed" || { echo "$observed"; exit 1; }
  done
}

check_dep_exists_discard() {
  local lvl discarded binding
  for lvl in $(ex_opts 0 1 2); do
    discarded=$(run_dep_example "$ROOT/importer/examples/DepExistsDiscard.hs" "$lvl") || { echo "$discarded"; exit 1; }
    echo "$discarded"
    for binding in packExplicit packImplicit discardOuter ignoreLoop visibleClosure repackExplicit delayRepack duplicateRepack repackImplicit usePayload delayDemand twoDemands useWitness useAgain repackWitness witnessOnLoop; do
      if ! grep -q "^OK   $binding ::" <<<"$discarded"; then
        echo "FAIL DepExistsDiscard.hs: missing $binding at -O$lvl"
        exit 1
      fi
    done
  done
}

check_dep_exists_library() {
  local lvl library binding mutations
  # Data.Exists.Dependent reexports the installed GHC.Exists operations.
  for lvl in $(ex_opts 0 1 2); do
    library=$("$build_dir/dhcore-import-dep" -I "${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}" \
      "$ohs_libdir" "$build_dir/import-dep-out/exists-library-$lvl" "$lvl" "$ROOT/importer/examples/DepExistsLibrary.hs" both) || { echo "$library"; exit 1; }
    # Every binding in the closed library client has a checked RHS.
    grep -q '^19 checked, 0 failed, 0 outside the subset' <<<"$library" || {
      echo "$library"; echo "FAIL DepExistsLibrary at -O$lvl"; exit 1;
    }
    # The optimized reexport is an alias. The closed nested application then has a mutable body.
    mutations=(withIgnore withDuplicate withDelay withDemand mapIdentity reexportWith partialMap)
    if [[ "$lvl" == 0 ]]; then mutations+=(reexportMap); else mutations+=(visibleNested); fi
    for binding in "${mutations[@]}"; do
      grep -q "^OK   $binding: the kernel rejects" <<<"$library" || { echo "$library"; echo "FAIL DepExistsLibrary.$binding mutation at -O$lvl"; exit 1; }
    done
  done
}

check_dep_exists_bool_callback() {
  local lvl callbacks binding
  # Both callbacks receive an observed Bool index. The nested callback uses a fresh field.
  for lvl in $(ex_opts 0 2); do
    callbacks=$(run_dep_example "$ROOT/importer/examples/DepExistsBoolCallback.hs" "$lvl") || { echo "$callbacks"; exit 1; }
    for binding in afterWith afterUncurryFresh; do
      grep -q "^OK   $binding ::" <<<"$callbacks" && grep -q "^OK   $binding: the kernel rejects" <<<"$callbacks" || {
        echo "$callbacks"; echo "FAIL DepExistsBoolCallback.$binding at -O$lvl"; exit 1;
      }
    done
    for binding in arbitraryWith arbitraryMap arbitraryUncurry; do
      grep -Eq "^(OK   $binding ::|SKIP $binding \(assumed ::)" <<<"$callbacks" || {
        echo "$callbacks"; echo "FAIL DepExistsBoolCallback.$binding has no translated type"; exit 1;
      }
    done
  done
}

check_dep_exists_polymorphic() {
  local lvl generic binding
  # Track the original fully polymorphic signatures separately from closed clients.
  for lvl in $(ex_opts 0 2); do
    generic=$(run_dep_example "$ROOT/importer/examples/DepExistsPolymorphic.hs" "$lvl") || { echo "$generic"; exit 1; }
    echo "$generic"
    for binding in wholeWith wholeMap wholeUncurry; do
      grep -Eq "^(OK   $binding ::|SKIP $binding \(assumed ::)" <<<"$generic" || {
        echo "FAIL DepExistsPolymorphic.$binding has no translated type"; exit 1;
      }
    done
  done
}

check_dep_exists_kind_clients() {
  local lvl kind_clients
  for lvl in $(ex_opts 0 2); do
    kind_clients=$(run_dep_example "$ROOT/importer/examples/DepExistsKindClients.hs" "$lvl") || { echo "$kind_clients"; exit 1; }
    grep -q '^7 checked, 0 failed, 0 outside the subset' <<<"$kind_clients" &&
      grep -q '^7 changed bindings rejected, 0 accepted, 0 not changed' <<<"$kind_clients" || { echo "$kind_clients"; exit 1; }
  done
}

check_dep_exists_local_kind() {
  local lvl local_kind binding
  for lvl in $(ex_opts 0 2); do
    local_kind=$(run_dep_example "$ROOT/importer/examples/DepExistsLocalKind.hs" "$lvl") || { echo "$local_kind"; exit 1; }
    for binding in useType useHigher; do
      grep -q "^OK   $binding ::" <<<"$local_kind" && grep -q "^OK   $binding: the kernel rejects" <<<"$local_kind" || { echo "$local_kind"; exit 1; }
    done
    grep -q '^SKIP throughOpaque ' <<<"$local_kind" || { echo "$local_kind"; exit 1; }
  done
}

check_dep_exists_index_consumer() {
  local lvl index_case
  for lvl in $(ex_opts 0 2); do
    index_case=$(run_dep_example "$ROOT/importer/examples/DepExistsIndexConsumer.hs" "$lvl") || { echo "$index_case"; exit 1; }
    grep -q '^OK   useNonempty ::' <<<"$index_case" && grep -q '^OK   useNonempty: the kernel rejects' <<<"$index_case" || {
      echo "$index_case"; echo "FAIL DepExistsIndexConsumer.useNonempty at -O$lvl"; exit 1;
    }
  done
}

check_nested_index_case() {
  local lvl nested_case
  for lvl in $(ex_opts 0 2); do
    nested_case=$(run_dep_example "$ROOT/importer/examples/NestedIndexCase.hs" "$lvl") || { echo "$nested_case"; exit 1; }
    grep -q '^OK   leftFlag ::' <<<"$nested_case" && grep -q '^OK   leftFlag: the kernel rejects' <<<"$nested_case" &&
      grep -q '^OK   repeatPayload ::' <<<"$nested_case" && grep -q '^OK   repeatPayload: the kernel rejects' <<<"$nested_case" || {
      echo "$nested_case"; echo "FAIL NestedIndexCase.leftFlag at -O$lvl"; exit 1;
    }
  done
}

check_index_selector() {
  local lvl selector binding
  for lvl in $(ex_opts 0 2); do
    selector=$(run_dep_example "$ROOT/importer/examples/IndexSelector.hs" "$lvl") || { echo "$selector"; exit 1; }
    for binding in directSelector composedSelector; do
      grep -q "^OK   $binding ::" <<<"$selector" && grep -q "^OK   $binding: the kernel rejects" <<<"$selector" || {
        echo "$selector"; echo "FAIL IndexSelector.$binding at -O$lvl"; exit 1;
      }
    done
    grep -q '^OK   composedCyclic ::' <<<"$selector" || { echo "$selector"; echo "FAIL IndexSelector.composedCyclic at -O$lvl"; exit 1; }
    for binding in prepend escapingSelector opaqueSelector; do
      grep -q "^SKIP $binding " <<<"$selector" || { echo "$selector"; echo "FAIL IndexSelector.$binding crossed the scoped selector boundary"; exit 1; }
    done
  done
}

check_raw_checks() {
  "$build_dir/raw-checks" "$ohs_libdir" "$build_dir/primitive-index-import" "$ROOT/importer/examples/DepPrimitiveIndex.hs" "$build_dir/scoped-method-import" "$ROOT/importer/examples/DepScopedMethod.hs" "$ROOT/importer/examples/FamilyWitnesses.hs" "$build_dir/family-raw-input" "$build_dir/strict-field-import" "$ROOT/importer/examples/DepStrictPrimitive.hs" "$ROOT/importer/examples/NativePolymorphicNegativeNumeralProvider.hs" "$ROOT/importer/examples/LocalGroups.hs" "$build_dir/scoped-selector-import" "$ROOT/importer/examples/IndexSelector.hs" "$build_dir/withheld-raw-input" "$ROOT/importer/examples/DepWithheldUp.hs" "$ROOT/importer/examples/DepWithheldUn.hs" "$ROOT/importer/examples/DepWithheldUnClient.hs" "$build_dir/raw11g-input" "$ROOT/importer/examples/DepIndexAlias.hs" "$ROOT/importer/examples/DepInlineHelperAxiom.hs" "$ROOT/importer/examples/DepGlobalTermVar.hs"
}

check_dep_primitive() {
  local lvl primitive binding
  for lvl in $(ex_opts 0 1 2); do
    primitive=$(run_dep_example "$ROOT/importer/examples/DepPrimitive.hs" "$lvl") || { echo "$primitive"; exit 1; }
    echo "$primitive"
    for binding in signed character selectSigned selectCharacter; do
      grep -q "^OK   $binding ::" <<<"$primitive"
      grep -q "^OK   $binding: the kernel rejects the changed binding" <<<"$primitive"
    done
  done
  echo "PASS DepPrimitive.hs"
}

check_dep_primitive_index() {
  local lvl indices
  for lvl in $(ex_opts 0 1 2); do
    indices=$(run_dep_example "$ROOT/importer/examples/DepPrimitiveIndex.hs" "$lvl") || { echo "$indices"; exit 1; }
    echo "$indices"
    grep -q '^10 checked, 0 failed, 0 outside the subset' <<<"$indices"
    grep -q '^4 changed bindings rejected, 0 accepted,' <<<"$indices"
  done
  echo "PASS DepPrimitiveIndex.hs"
}

check_dep_word_index() {
  local lvl words name
  for lvl in $(ex_opts 0 1 2); do
    words=$(run_dep_example "$ROOT/importer/examples/DepWordIndex.hs" "$lvl") || { echo "$words"; exit 1; }
    echo "$words"
    grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$words"
    grep -q '^4 changed bindings rejected, 0 accepted,' <<<"$words"
    for name in nonzero atZero unsigned selected observed; do grep -q "^OK   $name ::" <<<"$words"; done
  done
  echo "PASS DepWordIndex.hs"
}

check_dep_floating() {
  local lvl floating
  for lvl in $(ex_opts 0 1 2); do
    floating=$(run_dep_example "$ROOT/importer/examples/DepFloating.hs" "$lvl") || { echo "$floating"; exit 1; }
    echo "$floating"
    grep -q '^2 checked, 0 failed, 0 outside the subset' <<<"$floating"
    grep -q '^2 changed bindings rejected, 0 accepted,' <<<"$floating"
  done
  echo "PASS DepFloating.hs"
}

check_dep_index_alias() {
  local lvl alias_out name
  for lvl in $(ex_opts 0 2); do
    alias_out=$(run_dep_example "$ROOT/importer/examples/DepIndexAlias.hs" "$lvl") || { echo "$alias_out"; exit 1; }
    echo "$alias_out"
    grep -Eq '^(9|10) checked, 0 failed, 0 outside the subset' <<<"$alias_out" || { echo "FAIL DepIndexAlias.hs at -O$lvl"; exit 1; }
    grep -q ' 0 accepted,' <<<"$alias_out" || { echo "FAIL DepIndexAlias.hs mutate at -O$lvl"; exit 1; }
    for name in cmpOrdW transOrd mergeGHeap testAlias testMerge; do
      grep -q "^OK   $name ::" <<<"$alias_out" || { echo "FAIL DepIndexAlias.$name at -O$lvl"; exit 1; }
    done
  done
  echo "PASS DepIndexAlias.hs"
}

check_dep_inline_helper_axiom() {
  local lvl helper_out name
  for lvl in $(ex_opts 0 2); do
    helper_out=$(run_dep_example "$ROOT/importer/examples/DepInlineHelperAxiom.hs" "$lvl") || { echo "$helper_out"; exit 1; }
    echo "$helper_out"
    grep -Eq '^(11|12) checked, 0 failed, 0 outside the subset' <<<"$helper_out" || { echo "FAIL DepInlineHelperAxiom.hs at -O$lvl"; exit 1; }
    grep -q ' 0 accepted,' <<<"$helper_out" || { echo "FAIL DepInlineHelperAxiom.hs mutate at -O$lvl"; exit 1; }
    for name in thick2Eq lookupWrapNone diffPairSelf testInlineHelper; do
      grep -q "^OK   $name ::" <<<"$helper_out" || { echo "FAIL DepInlineHelperAxiom.$name at -O$lvl"; exit 1; }
    done
  done
  echo "PASS DepInlineHelperAxiom.hs"
}

check_dep_global_term_var() {
  local lvl global_out name
  for lvl in $(ex_opts 0 2); do
    global_out=$(run_dep_example "$ROOT/importer/examples/DepGlobalTermVar.hs" "$lvl") || { echo "$global_out"; exit 1; }
    echo "$global_out"
    grep -q '^11 checked, 0 failed,' <<<"$global_out" || { echo "FAIL DepGlobalTermVar.hs at -O$lvl"; exit 1; }
    grep -q ' 0 accepted,' <<<"$global_out" || { echo "FAIL DepGlobalTermVar.hs mutate at -O$lvl"; exit 1; }
    for name in useBeforeVal mkGlobalTag mkHigherInc castFamStep absurdCallApart testGlobalTermVar; do
      grep -q "^OK   $name ::" <<<"$global_out" || { echo "FAIL DepGlobalTermVar.$name at -O$lvl"; exit 1; }
    done
  done
  echo "PASS DepGlobalTermVar.hs"
}

check_dep_match_flag() {
  local spec fields file binding
  for spec in 'DepMatchFlag promoted matchable unmatchable choose chosen computed otherIndex other inspect' 'DepMatchFlagClient reuse reuseComputed'; do
    read -r -a fields <<<"$spec"
    file="$ROOT/importer/examples/${fields[0]}.hs"
    "$build_dir/dhcore-import-dep" -I "$ROOT/importer/examples" "$ohs_libdir" "$build_dir/match-flag-import" 0 "$file" both > "$build_dir/${fields[0]}.log"
    for binding in "${fields[@]:1}"; do
      grep -q "^OK   $binding ::" "$build_dir/${fields[0]}.log" || { cat "$build_dir/${fields[0]}.log"; exit 1; }
    done
    if [[ ${fields[0]} == DepMatchFlag ]]; then
      grep -Eq 'chosen = .*EMatch Unmatchable' "$build_dir/DepMatchFlag.log" || { cat "$build_dir/DepMatchFlag.log"; exit 1; }
    fi
    echo "PASS ${fields[0]}.hs"
  done
}

check_dep_retained_visibility() {
  local visibility
  # The raw fixture supplies all three Core visibility flags and a divergent cast.
  visibility=$("$build_dir/dhcore-import-dep" "$ohs_libdir" "$build_dir/visibility-import" 0 \
    "$ROOT/importer/examples/DepRetainedVisibility.hs" both) || { echo "$visibility"; exit 1; }
  echo "$visibility"
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$visibility"
  grep -q '^7 changed bindings rejected, 0 accepted,' <<<"$visibility"
  grep -q '^OK   nominalShape ::' <<<"$visibility"
  grep -Eq 'chosen = .*ECon' <<<"$visibility"
  echo "PASS DepRetainedVisibility.hs"
}

check_dep_match_flag_apart() {
  local lvl flags
  for lvl in $(ex_opts 0 2); do
    flags=$(run_dep_example "$ROOT/importer/examples/DepMatchFlagApart.hs" "$lvl")
    echo "$flags"
    grep -q '^4 checked, 0 failed, 0 outside the subset' <<<"$flags"
    grep -q '^4 changed bindings rejected, 0 accepted,' <<<"$flags"
  done
  echo "PASS DepMatchFlagApart.hs"
}

check_dep_scoped_method() {
  local lvl methods name
  for lvl in $(ex_opts 0 1 2); do
    methods=$(run_dep_example "$ROOT/importer/examples/DepScopedMethod.hs" "$lvl") || { echo "$methods"; exit 1; }
    echo "$methods"
    grep -q ' checked, 0 failed, 0 outside the subset' <<<"$methods"
    for name in direct curried inherited both observed; do grep -q "^OK   $name ::" <<<"$methods"; done
  done
  echo "PASS DepScopedMethod.hs"
}

check_dep_promoted_gadt() {
  local lvl promoted
  for lvl in $(ex_opts 0 1 2); do
    promoted=$(run_dep_example "$ROOT/importer/examples/DepPromotedGadt.hs" "$lvl") || { echo "$promoted"; exit 1; }
    grep -q '^3 checked, 0 failed, 0 outside the subset' <<<"$promoted" || { echo "$promoted"; exit 1; }
    grep -q '^1 changed bindings rejected, 0 accepted,' <<<"$promoted"
  done
  echo "PASS DepPromotedGadt.hs"
}

check_dep_retained_subcast() {
  local lvl report
  for lvl in $(ex_opts 0 2); do
    report=$(run_dep_example "$ROOT/importer/examples/DepRetainedSubCast.hs" "$lvl") || { echo "$report"; exit 1; }
    grep -q '^OK   branch ::' <<<"$report" || { echo "$report"; exit 1; }
    grep -q '^4 checked, 0 failed, 0 outside the subset' <<<"$report" || { echo "$report"; exit 1; }
    grep -q 'changed bindings rejected, 0 accepted,' <<<"$report" || { echo "$report"; exit 1; }
  done
  echo "PASS DepRetainedSubCast.hs"
}

check_source_coherence() {
  local fixture lvl report cell artifact
  for fixture in SourceFunCoherence SourceForAllBody SourceForAllCompose SourceForAllDomain; do
    for lvl in $(ex_opts 0 2); do
      report=$(run_dep_example "$ROOT/importer/examples/$fixture.hs" "$lvl") || { echo "$report"; exit 1; }
      grep -q '^OK   change ::' <<<"$report" || { echo "$report"; exit 1; }
      grep -q 'checked, 0 failed, 0 outside the subset' <<<"$report" || { echo "$report"; exit 1; }
      grep -q 'changed bindings rejected, 0 accepted,' <<<"$report" || { echo "$report"; exit 1; }
    done
  done
  echo "PASS higher-kinded coherence and the dependent forall body"
  for lvl in $(ex_opts 0 2); do
    cell="$build_dir/source-coherence-applied-O$lvl"
    mkdir -p "$cell"
    artifact="$cell/Applied.ohs"
    "$build_dir/dhcore-import-dep" --no-eval --show-assumptions --emit-ohs "$artifact" \
      "$ohs_libdir" "$cell" "$lvl" "$ROOT/importer/examples/SourceForAllDomainApplied.hs" both >"$cell/import.log"
    "$build_dir/dhcore-check" --no-eval --show-assumptions "$artifact" both >"$cell/reader.log"
    for report in "$cell/import.log" "$cell/reader.log"; do
      grep -Fx '1 checked, 0 failed, 0 outside the subset' "$report" || { cat "$report"; exit 1; }
      grep -Fx '1 changed bindings rejected, 0 accepted, 0 not changed' "$report"
      grep -Fx 'LOCAL ASSUMPTIONS change: none' "$report"
    done
  done
  echo "PASS promoted constructor congruence in the applied forall domain"
}

check_normalized_index_boxes() {
  local opt cell artifact report polarity form literal family true_type=false
  for opt in $(ex_opts 0 2); do
    cell="$build_dir/normalized-index-boxes-O$opt"
    artifact="$cell/IndexBoxWitnesses.ohs"
    mkdir -p "$cell"
    "$build_dir/dhcore-import-dep" --no-eval --check-linear --emit-ohs "$artifact" \
      "$ohs_libdir" "$cell" "$opt" "$ROOT/importer/examples/normalized-index-family/IndexBoxWitnesses.hs" both >"$cell/import.log"
    "$build_dir/dhcore-check" --no-eval --check-linear --show-assumptions "$artifact" both >"$cell/independent.log"
    for report in "$cell/import.log" "$cell/independent.log"; do
      grep -Fx '9 checked, 0 failed, 0 outside the subset' "$report"
      grep -Fx '9 changed bindings rejected, 0 accepted, 0 not changed' "$report"
      grep -E '^OK   mixedRoles :: .+\[linear\]$' "$report"
      for polarity in True False; do
        for form in Bare Applied; do
          literal=$(sed -n "s/^OK   literal$form$polarity :: //p" "$report")
          family=$(sed -n "s/^OK   family$form$polarity :: //p" "$report")
          [[ -n "$literal" && "$family" == "$literal" ]] || { cat "$report"; exit 1; }
        done
        if [[ "$polarity" == True ]]; then
          true_type=$literal
        else
          [[ "$literal" != "$true_type" ]] || { cat "$report"; exit 1; }
        fi
      done
    done
    for polarity in True False; do
      for form in Bare Applied; do
        grep -Fx "LOCAL ASSUMPTIONS family$form$polarity: none" "$cell/independent.log"
      done
    done
  done
  echo "PASS declared nominal companion casts and mixed constructor roles"
}

check_dep_rep_binders() {
  local lvl fixture report n
  # These workers receive primitive representational evidence through a boxed dictionary.
  for lvl in $(ex_opts 0 1 2); do
    for fixture in DepRepBinders DepRepSlots; do
      report=$("$build_dir/dhcore-import-dep" -I "$ROOT/importer/examples" "$ohs_libdir" "$build_dir/import-dep-rep/O$lvl" "$lvl" "$ROOT/importer/examples/$fixture.hs" both) || { echo "$report"; exit 1; }
      n=3
      if [[ $fixture == DepRepBinders ]]; then n=7; fi
      if [[ $lvl != 0 ]]; then n=$((n + 2)); fi
      grep -q "^$n checked, 0 failed, 0 outside the subset" <<<"$report" || { echo "$report"; exit 1; }
      grep -q 'changed bindings rejected, 0 accepted,' <<<"$report" || { echo "$report"; exit 1; }
    done
  done
  echo "PASS representational evidence in workers and constructor telescopes"
}

check_family_witnesses() {
  local opt family binding check extra negdir cell
  for opt in $(ex_opts 0 2); do
    mkdir -p "$build_dir/family-import-$opt"
    cell=$(cd "$build_dir/family-import-$opt" && pwd)
    family=$("$build_dir/dhcore-import-dep" --no-eval --emit-ohs "$cell/FamilyWitnesses.ohs" \
      "$ohs_libdir" "$cell" "$opt" "$ROOT/importer/examples/FamilyWitnesses.hs" both) || { echo "$family"; exit 1; }
    echo "$family"
    for binding in haskObject oppAtType1 oppAtType first later compatible compatibleBool; do
      grep -q "^OK   $binding ::" <<<"$family"
    done
    grep -q '^SKIP openCompatible.*overlap' <<<"$family"
    grep -q '^10 changed bindings rejected, 0 accepted,' <<<"$family"
    if [[ $opt == 0 ]]; then
      grep -q '^10 checked, 0 failed, 3 outside the subset' <<<"$family"
    else
      grep -q '^11 checked, 0 failed, 3 outside the subset' <<<"$family"
    fi
    check_closed_family_cover "$opt" "$cell"
    check_normalized_index_family "$opt"
    bash "$ROOT/scripts/check-specialized-family-cache.sh" "$GHC" \
      "$build_dir/dhcore-import-dep" "$build_dir/dhcore-check" "$ohs_libdir" "$opt" "$cell/cache"
  done
  for check in stuck conflict; do
    extra=()
    [[ $check == conflict ]] && extra=(-DCONFLICT)
    negdir="$build_dir/family-negative-$check"
    mkdir -p "$negdir"
    if "$GHC" -package-env - -package base -O0 -fno-code --make -v0 -i"$ROOT/importer/examples" -outputdir "$negdir" "${extra[@]}" \
        "$ROOT/importer/examples/FamilyCounterexamples.hs" >"$negdir/diagnostic" 2>&1; then
      echo "FAIL FamilyCounterexamples.hs $check"
      exit 1
    fi
    if [[ $check == conflict ]]; then
      grep -q 'Conflicting family instance' "$negdir/diagnostic"
    else
      grep -q 'badVariable' "$negdir/diagnostic"
      grep -q 'badFamily' "$negdir/diagnostic"
    fi
  done
  echo "PASS saturated open and closed family equations"
}

# Compile the client with the provider interface and the checked artifact.
check_closed_family_cover() {
  local opt=$1 cell=$2 unit=dhcore-closed-family-0 ghc_pkg base_id binding
  local examples="$ROOT/importer/examples" native="$cell/native"
  local src="$cell/client/FamilyWitnessClient.hs" up="$cell/FamilyWitnesses.ohs"
  ghc_pkg="$(dirname "$(command -v "$GHC")")/ghc-pkg"
  base_id=$("$ghc_pkg" --global field base id --simple-output)
  mkdir -p "$native" "$cell/client" "$cell/raw"
  [[ -d "$cell/db" ]] || "$ghc_pkg" init "$cell/db"
  "$GHC" -v0 -package-env - -fforce-recomp -O"$opt" -c -dcore-lint -dstg-lint \
    -fno-zap-coercions -fno-erase-total-proofs -this-unit-id "$unit" -hidir "$native" -odir "$native" \
    "$examples/FamilyWitnesses.hs"
  ar rcs "$native/libHS$unit.a" "$native/FamilyWitnesses.o"
  cat > "$native/package.conf" <<EOF_PKG
name: ${unit%-0}
version: 0
id: $unit
key: $unit
exposed: True
exposed-modules: FamilyWitnesses
import-dirs: $native
library-dirs: $native
hs-libraries: HS$unit
depends: $base_id
EOF_PKG
  "$ghc_pkg" --package-db "$cell/db" update "$native/package.conf"
  cp "$examples/FamilyWitnessClient.hs" "$src"
  "$build_dir/dhcore-import-dep" --no-eval --package-db "$cell/db" --package "$unit" --dep "$up" \
    --emit-ohs "$cell/FamilyWitnessClient.ohs" "$ohs_libdir" "$cell/client" "$opt" "$src" > "$cell/client.log"
  "$build_dir/dhcore-check" --no-eval --show-assumptions --dep "$up" "$cell/FamilyWitnessClient.ohs" > "$cell/independent.log"
  for binding in hiddenAbstract hiddenBool; do
    grep -F "OK   $binding :: " "$cell/client.log"
    grep -Fq "OK   $binding :: " "$cell/independent.log"
    grep -Fxq "LOCAL ASSUMPTIONS $binding: none" "$cell/independent.log"
  done
  timeout 30 "$build_dir/raw-checks" --closed-cover "$ohs_libdir" "$opt" "$cell/db" "$unit" \
    "$cell/raw" "$src" "$up"
  expect_ohs_reject "$cell/stale-reader.log" '^linking failed: ABI hash mismatch' \
    "$build_dir/dhcore-check" --no-eval --dep "$cell/raw/stale.ohs" "$cell/FamilyWitnessClient.ohs"
}

# Register the provider as a package and keep its source out of the client path.
prepare_normalized_index_provider() {
  local opt=$1 cell=$2 variant=$3 unit=$4
  local examples="$ROOT/importer/examples/normalized-index-family"
  local pkg_dir="$cell/package" pkg_db="$cell/db"
  local ghc_pkg base_id
  ghc_pkg="$(dirname "$(command -v "$GHC")")/ghc-pkg"
  base_id=$("$ghc_pkg" --global field base id --simple-output)
  mkdir -p "$pkg_dir" "$cell/source" "$cell/import"
  [[ -d "$pkg_db" ]] || "$ghc_pkg" init "$pkg_db"
  local provider="$cell/source/IndexProvider.hs"
  if [[ "$variant" == changed ]]; then
    sed -e "s/^type instance Top @Form Ops = 'Bit 'True$/type instance Top @Form Ops = 'Bit 'False/" \
      -e "s/^type ExpectedTop = 'Bit 'True$/type ExpectedTop = 'Bit 'False/" "$examples/IndexProvider.hs" > "$provider"
  else
    cp "$examples/IndexProvider.hs" "$provider"
  fi
  "$build_dir/dhcore-import-dep" --no-eval --emit-ohs "$cell/IndexProvider.ohs" \
    "$ohs_libdir" "$cell/import" "$opt" "$provider" > "$cell/issuer.log" || { cat "$cell/issuer.log"; return 1; }
  grep -F 'OK   providerTop :: ' "$cell/issuer.log"
  local -a flags=(-v0 -package-env - -fforce-recomp "-O$opt" -c -dcore-lint -dstg-lint
    -fno-zap-coercions -fno-erase-total-proofs -this-unit-id "$unit" -hidir "$pkg_dir" -odir "$pkg_dir")
  "$GHC" "${flags[@]}" "$provider"
  "$GHC" "${flags[@]}" "$examples/IndexTwin.hs"
  mv "$provider" "$cell/IndexProvider.source"
  ar rcs "$pkg_dir/libHS$unit.a" "$pkg_dir/IndexProvider.o" "$pkg_dir/IndexTwin.o"
  cat > "$pkg_dir/package.conf" <<EOF_PKG
name: ${unit%-0}
version: 0
id: $unit
key: $unit
exposed: True
exposed-modules: IndexProvider IndexTwin
import-dirs: $pkg_dir
library-dirs: $pkg_dir
hs-libraries: HS$unit
depends: $base_id
EOF_PKG
  "$ghc_pkg" --package-db "$pkg_db" update "$pkg_dir/package.conf"
}

check_normalized_index_family() {
  local opt=$1 out_dir binding cell
  local unit=dhcore-normalized-index-family-0
  local examples="$ROOT/importer/examples/normalized-index-family"
  mkdir -p "$build_dir/normalized-index-family-O$opt"
  out_dir=$(cd "$build_dir/normalized-index-family-O$opt" && pwd)
  local original="$out_dir/original" changed="$out_dir/changed"
  mkdir -p "$out_dir/client" "$out_dir/raw"
  prepare_normalized_index_provider "$opt" "$original" original "$unit"
  cp "$examples/IndexClient.hs" "$examples/IndexStaleClient.hs" "$out_dir/client/"
  local client="$out_dir/client/IndexClient.hs" artifact="$out_dir/IndexClient.ohs"
  "$build_dir/dhcore-import-dep" --no-eval --show-assumptions --package-db "$original/db" --package "$unit" \
    --emit-ohs "$artifact" "$ohs_libdir" "$out_dir/client" "$opt" "$client" > "$out_dir/import.log"
  "$build_dir/dhcore-check" --no-eval --show-assumptions "$artifact" > "$out_dir/independent.log"
  for binding in checkTop checkOther checkBot checkMeet checkJoin checkImp checkNested checkLifted checkSynonym checkNestedRhs checkCaptureCong; do
    grep -F "OK   $binding :: " "$out_dir/import.log"
    grep -Fq "OK   $binding :: " "$out_dir/independent.log"
    grep -Fxq "LOCAL ASSUMPTIONS $binding: none" "$out_dir/independent.log"
  done
  for binding in stuckOpen stuckAbsent stuckTwin classDiscriminator; do
    grep -F "SKIP $binding:" "$out_dir/import.log" | grep -F 'no canonical promoted family equation at a closed discriminator'
  done
  for binding in paramCarrier abstractCarrier; do
    grep -F "SKIP $binding:" "$out_dir/import.log" | grep -F 'fixed family requires a closed monomorphic result carrier'
  done
  for binding in nestedFamilyRhs nonlinearRhs unusedCapture; do
    grep -F "SKIP $binding:" "$out_dir/import.log" | grep -F 'promoted family must have a linear constructor RHS'
  done
  grep -F 'SKIP compatibleOverlap:' "$out_dir/import.log" | grep -F 'open family equations have no rigid mismatch'
  timeout 30 "$build_dir/raw-checks" --normalized-index "$ohs_libdir" "$opt" "$original/db" "$unit" \
    "$out_dir/raw" "$client" "$artifact" "$out_dir/wrong-index.ohs"
  expect_ohs_reject "$out_dir/wrong-index.log" '^FAIL checkBot:' \
    timeout 30 "$build_dir/dhcore-check" --no-eval "$out_dir/wrong-index.ohs"

  prepare_normalized_index_provider "$opt" "$changed" changed "$unit"
  client="$out_dir/client/IndexStaleClient.hs"
  for cell in "$original" "$changed"; do
    "$build_dir/dhcore-import-dep" --no-eval --package-db "$cell/db" --package "$unit" \
      --dep "$cell/IndexProvider.ohs" --emit-ohs "$cell/client.ohs" \
      "$ohs_libdir" "$cell/import" "$opt" "$client" > "$cell/import.log"
    grep -F 'OK   useProvider :: ' "$cell/import.log"
    "$build_dir/dhcore-check" --no-eval --show-assumptions --dep "$cell/IndexProvider.ohs" \
      "$cell/client.ohs" > "$cell/independent.log"
    grep -Fx 'LOCAL ASSUMPTIONS useProvider: none' "$cell/independent.log"
  done
  "$build_dir/dhcore-import-dep" --no-eval --package-db "$changed/db" --package "$unit" \
    --dep "$original/IndexProvider.ohs" "$ohs_libdir" "$changed/import" "$opt" "$client" > "$out_dir/stale-issuer.log"
  grep -E '^SKIP useProvider(:| \(assumed :: )' "$out_dir/stale-issuer.log"
  expect_ohs_reject "$out_dir/stale-reader.log" '^linking failed: ABI hash mismatch for imported global .*providerTop.*SlotVal' \
    "$build_dir/dhcore-check" --no-eval --dep "$changed/IndexProvider.ohs" "$original/client.ohs"
  echo "PASS promoted family results through hidden interfaces at -O$opt"
}

check_strict_primitive() {
  local lvl strict wordbox packed scalar
  # Primitive field order and the three wired boxes at the normal importer entry point.
  for lvl in $(ex_opts 0 1 2); do
    strict=$(run_dep_example "$ROOT/importer/examples/DepStrictPrimitive.hs" "$lvl") || { echo "$strict"; exit 1; }
    wordbox=$(run_dep_example "$ROOT/importer/examples/DepStrictWord.hs" "$lvl") || { echo "$wordbox"; exit 1; }
    if [[ $lvl == 0 ]]; then
      grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$strict"
      grep -Eq 'observe = ECon .* \(Succ Zero\) \[\] \[\] \[\] \[\] \[\]' <<<"$strict"
      grep -q '^3 checked, 0 failed, 0 outside the subset' <<<"$wordbox"
      grep -Eq 'observedInteger = ECon .*\[TagPrim\].*ELit \(LInt' <<<"$strict"
      grep -Eq 'observedCharacter = ECon .*\[TagPrim\].*ELit \(LChar' <<<"$strict"
    else
      grep -q '^11 checked, 0 failed, 3 outside the subset' <<<"$strict"
      grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$wordbox"
    fi
    grep -Eq 'chosen = ECon .*\[TagPrim\].*ELit \(LWord' <<<"$wordbox"
    grep -q 'changed bindings rejected, 0 accepted,' <<<"$strict"
    grep -q 'changed bindings rejected, 0 accepted,' <<<"$wordbox"
    packed=$(run_dep_example "$ROOT/importer/examples/DepUnpackedInt.hs" "$lvl") || { echo "$packed"; exit 1; }
    if ! {
      grep -Eq '^OK +pack :: ' <<<"$packed" &&
      grep -Eq '^OK +stored :: ' <<<"$packed" &&
      grep -Fq 'lazyPayload = ECon Zero Zero [] [TagPrim] [] [] [ELit (LInt (Nonnegative (B1 (B1 (B1 BZero)))))]' <<<"$packed" &&
      grep -Eq '^ +strictKey = out of fuel$' <<<"$packed" &&
      grep -Eq '^SKIP unsupported.*unsupported unpacked lifted constructor layout: Unsupported$' <<<"$packed"
    }; then
      echo "$packed"
      echo "FAIL unpacked Int worker and demand at -O$lvl"
      exit 1
    fi
    scalar=$(run_dep_example "$ROOT/importer/examples/DepScalarUnpack.hs" "$lvl") || { echo "$scalar"; exit 1; }
    if ! {
      grep -Eq '^OK +packPrefix :: ' <<<"$scalar" &&
      grep -Eq '^OK +storedPrefix :: ' <<<"$scalar" &&
      grep -Eq '^ +prefixFinite = ECon .* \[TagPrim\].*ELit \(LInt \(Nonnegative \(B1 \(B1 \(B1 BZero\)\)\)\)\)' <<<"$scalar" &&
      grep -Eq '^ +prefixDemand = out of fuel$' <<<"$scalar" &&
      grep -Eq '^OK +packPair :: ' <<<"$scalar" &&
      grep -Eq '^OK +storedWord :: ' <<<"$scalar" &&
      grep -Eq '^ +pairFinite = ECon .* \[TagPrim\].*ELit \(LWord BZero\)' <<<"$scalar" &&
      grep -Eq '^ +pairDemandInt = out of fuel$' <<<"$scalar" &&
      grep -Eq '^ +pairDemandWord = out of fuel$' <<<"$scalar"
    }; then
      echo "$scalar"
      echo "FAIL unpacked scalar worker and demand at -O$lvl"
      exit 1
    fi
  done
  echo "PASS strict primitive constructor fields"
}

check_indexed_int_worker() {
  local lvl output
  for lvl in $(ex_opts 0 2); do
    output=$(run_dep_example "$ROOT/importer/examples/DepIndexedInt.hs" "$lvl") || { echo "$output"; exit 1; }
    if ! {
      grep -Eq '^OK +observe :: ' <<<"$output" &&
      grep -Eq '^ +observed = ECon .*\[TagPrim\].*ELit \(LInt \(Nonnegative \(B2 BZero\)\)\)' <<<"$output" &&
      grep -Eq '^[0-9]+ checked, 0 failed, 0 outside the subset' <<<"$output" &&
      ! grep -Eq '^OK +.*\[assumes:' <<<"$output" &&
      grep -q 'changed bindings rejected, 0 accepted,' <<<"$output" &&
      { [[ $lvl == 0 ]] || grep -Eq '^OK +\$wvalue :: .*Int#' <<<"$output"; }
    }; then
      echo "$output"
      echo "FAIL indexed Int# result at -O$lvl"
      exit 1
    fi
  done
  echo "PASS indexed Int# result"
}

check_unit_worker() {
  local lvl output
  for lvl in $(ex_opts 0 2); do
    output=$(run_dep_example "$ROOT/importer/examples/DepUnitWorker.hs" "$lvl") || { echo "$output"; exit 1; }
    if ! {
      grep -Eq '^OK +consume :: ' <<<"$output" &&
      grep -Fxq 'SKIP unitWorker: value type requires a lifted representation: (# #)' <<<"$output" &&
      grep -Eq '^ +finite = ECon .* \(Succ Zero\) \[\] \[\] \[\] \[\] \[\]$' <<<"$output" &&
      grep -Eq '^ +demanded = out of fuel$' <<<"$output" &&
      grep -Eq '^ +ignored = ECon .* \(Succ Zero\) \[\] \[\] \[\] \[\] \[\]$' <<<"$output"
    }; then
      echo "$output"
      echo "FAIL literal unit case and lifted demand at -O$lvl"
      exit 1
    fi
  done
  echo "PASS literal unit case and lifted demand"
}

check_solo_worker() {
  local lvl output
  for lvl in $(ex_opts 0 2); do
    output=$(run_dep_example "$ROOT/importer/examples/DepSoloWorker.hs" "$lvl") || { echo "$output"; exit 1; }
    if ! {
      grep -Eq '^OK +worker :: .*\(#' <<<"$output" &&
      grep -Eq '^OK +observe :: ' <<<"$output" &&
      grep -Eq '^OK +demandField :: ' <<<"$output" &&
      grep -Eq '^ +ready = ECon .* \(Succ Zero\) \[\] \[\] \[\] \[\] \[\]$' <<<"$output" &&
      grep -Eq '^ +discarded = ECon .* \(Succ Zero\) \[\] \[\] \[\] \[\] \[\]$' <<<"$output" &&
      grep -Eq '^ +blocked = out of fuel$' <<<"$output" &&
      grep -Eq '^ +fieldBlocked = out of fuel$' <<<"$output"
    }; then
      echo "$output"
      echo "FAIL lifted singleton result and field demand at -O$lvl"
      exit 1
    fi
  done
  echo "PASS singleton result preserves worker and field demand"
}

check_native_state_return() {
  local opt cell
  local examples="$ROOT/importer/examples"
  for opt in $(ex_opts 0 2); do
    cell="$build_dir/native-state-return-O$opt"
    mkdir -p "$cell/api" "$cell/native"
    timeout 40 "$build_dir/raw-checks" --native-state-return "$ohs_libdir" "$opt" "$cell/api" \
      "$examples/SequentialIO.hs" "$examples/StateReturnControls.hs"
    "$GHC" --make -O"$opt" -j1 -v0 -package-env - -i"$examples" -dcore-lint -dstg-lint -rtsopts \
      -outputdir "$cell/native" -main-is StateReturnControls "$examples/StateReturnControls.hs" -o "$cell/demand"
    timeout 30 "$cell/demand" +RTS -M128m -RTS
  done
}

check_native_echo_worker() {
  local opt cell
  local examples="$ROOT/importer/examples"
  for opt in $(ex_opts 0 2); do
    cell="$build_dir/native-echo-worker-O$opt"
    mkdir -p "$cell/api" "$cell/concrete" "$cell/native"
    timeout 40 "$build_dir/raw-checks" --native-echo-worker "$ohs_libdir" "$opt" "$cell/api" \
      "$examples/SequentialIO.hs" "$examples/EchoWorkerControls.hs"
    timeout 40 "$build_dir/raw-checks" --native-concrete-echo "$ohs_libdir" "$opt" "$cell/concrete" \
      "$examples/SequentialIO.hs" "$examples/ConcreteEchoControls.hs"
    if [[ $opt == 0 ]]; then
      mkdir -p "$cell/standalone" "$cell/no-stored-core"
      "$GHC" -O0 -c -fforce-recomp -v0 -package-env - -dcore-lint -dstg-lint \
        -fwrite-if-simplified-core -outputdir "$cell/standalone" "$examples/SequentialIO.hs"
      "$GHC" -O0 -c -fforce-recomp -v0 -package-env - -dcore-lint -dstg-lint \
        -fwrite-if-simplified-core -outputdir "$cell/standalone" "$examples/ConcreteEchoControls.hs"
      "$GHC" -O0 -c -fforce-recomp -v0 -package-env - -dcore-lint -dstg-lint \
        -outputdir "$cell/no-stored-core" "$examples/SequentialIO.hs"
      timeout 40 "$build_dir/raw-checks" --native-standalone-echo "$ohs_libdir" \
        "$cell/standalone/SequentialIO.hi" "$cell/no-stored-core/SequentialIO.hi" \
        "$cell/standalone/ConcreteEchoControls.hi"
    fi
    "$GHC" --make -O"$opt" -j1 -v0 -package-env - -i"$examples" -dcore-lint -dstg-lint -rtsopts \
      -outputdir "$cell/native" -main-is EchoWorkerControls "$examples/EchoWorkerControls.hs" -o "$cell/check"
    timeout 30 "$cell/check" +RTS -M128m -RTS
  done
}

# Check the singleton and unit workers through hidden interfaces and their original value slots.
check_native_solo_wire() {
  local lvl out_dir pkg_db pkg_dir unit ghc_pkg base_id wrong checked
  local package=dhcore-native-solo
  local examples="$ROOT/importer/examples/native-solo"
  ghc_pkg="$(dirname "$(command -v "$GHC")")/ghc-pkg"
  base_id=$("$ghc_pkg" --global field base id --simple-output)
  for lvl in $(ex_opts 0 2); do
    mkdir -p "$build_dir/native-solo-O$lvl"
    out_dir=$(cd "$build_dir/native-solo-O$lvl" && pwd)
    pkg_dir="$out_dir/package"
    pkg_db="$out_dir/db"
    unit="$package-$lvl"
    mkdir -p "$pkg_dir" "$out_dir/consumer" "$out_dir/raw"
    [[ -d "$pkg_db" ]] || "$ghc_pkg" init "$pkg_db"
    "$GHC" -v0 -package-env - -fforce-recomp "-O$lvl" -c -dcore-lint -dstg-lint \
      -this-unit-id "$unit" -hidir "$pkg_dir" -odir "$pkg_dir" "$examples/ExportedSolo.hs"
    ar rcs "$pkg_dir/libHS$unit.a" "$pkg_dir/ExportedSolo.o"
    cat > "$pkg_dir/package.conf" <<EOF_PKG
name: $package
version: 0
id: $unit
key: $unit
exposed: True
exposed-modules: ExportedSolo
import-dirs: $pkg_dir
library-dirs: $pkg_dir
hs-libraries: HS$unit
depends: $base_id
EOF_PKG
    "$ghc_pkg" --package-db "$pkg_db" update "$pkg_dir/package.conf"
    cp "$examples/SoloConsumer.hs" "$out_dir/consumer/"
    "$build_dir/dhcore-import-dep" --no-eval --emit-ohs "$out_dir/ExportedSolo.ohs" \
      "$ohs_libdir" "$out_dir" "$lvl" "$examples/ExportedSolo.hs"
    "$build_dir/dhcore-import-dep" --no-eval --package-db "$pkg_db" --package "$package" \
      --dep "$out_dir/ExportedSolo.ohs" --emit-ohs "$out_dir/SoloConsumer.ohs" \
      "$ohs_libdir" "$out_dir/consumer" "$lvl" "$out_dir/consumer/SoloConsumer.hs"
    checked=$("$build_dir/dhcore-check" --no-eval --show-assumptions --dep "$out_dir/ExportedSolo.ohs" "$out_dir/SoloConsumer.ohs")
    echo "$checked"
    grep -Fxq 'LOCAL ASSUMPTIONS readField: none' <<<"$checked"
    grep -Fxq 'LOCAL ASSUMPTIONS keepFlag: none' <<<"$checked"
    grep -Fxq 'LOCAL ASSUMPTIONS discardCall: none' <<<"$checked"
    grep -Fxq 'LOCAL ASSUMPTIONS ignoreField: none' <<<"$checked"
    timeout 30 "$build_dir/raw-checks" --native-solo hidden "$lvl" \
      "$out_dir/ExportedSolo.ohs" "$out_dir/SoloConsumer.ohs"
    timeout 30 "$build_dir/raw-checks" --native-solo-core "$ohs_libdir" "$lvl" "$pkg_db" "$package" "$out_dir/raw" \
      "$out_dir/consumer/SoloConsumer.hs" "$out_dir/ExportedSolo.ohs"
    "$build_dir/dhcore-import-dep" --no-eval --check-linear --emit-ohs "$out_dir/NativeSoloLinear.ohs" \
      "$ohs_libdir" "$out_dir" "$lvl" "$examples/NativeSoloLinear.hs"
    "$build_dir/dhcore-check" --no-eval --check-linear "$out_dir/NativeSoloLinear.ohs"
    timeout 30 "$build_dir/raw-checks" --native-solo linear "$lvl" "$out_dir/NativeSoloLinear.ohs"
    wrong=$("$build_dir/dhcore-import-dep" --no-eval "$ohs_libdir" "$out_dir" "$lvl" "$examples/WrongSolo.hs")
    grep -Eq '^SKIP pairWorker' <<<"$wrong"
    grep -Eq '^SKIP primitiveWorker' <<<"$wrong"
    grep -Eq '^OK   boxedControl' <<<"$wrong"
    if [[ "$lvl" -eq 2 ]]; then
      check_hidden_unit_client "$out_dir" "$pkg_db" "$package" "$unit" "$base_id" "$examples" "$ghc_pkg"
    fi
  done
}

# Compile the ordinary client against interfaces for both hidden providers.
check_hidden_unit_client() {
  local out_dir=$1 pkg_db=$2 package=$3 initial_unit=$4 base_id=$5 examples=$6 ghc_pkg=$7
  local name="$package-consumer" unit="$initial_unit-consumer" pkg="$out_dir/consumer-package" client="$out_dir/client"
  mkdir -p "$pkg" "$client"
  "$GHC" -v0 -package-env - -fforce-recomp -O2 -c -dcore-lint -dstg-lint \
    -package-db "$pkg_db" -package "$package" -this-unit-id "$unit" \
    -hidir "$pkg" -odir "$pkg" "$out_dir/consumer/SoloConsumer.hs"
  ar rcs "$pkg/libHS$unit.a" "$pkg/SoloConsumer.o"
  cat > "$pkg/package.conf" <<EOF_PKG
name: $name
version: 0
id: $unit
key: $unit
exposed: True
exposed-modules: SoloConsumer
import-dirs: $pkg
library-dirs: $pkg
hs-libraries: HS$unit
depends: $base_id $initial_unit
EOF_PKG
  "$ghc_pkg" --package-db "$pkg_db" update "$pkg/package.conf"
  cp "$examples/UnitHiddenClient.hs" "$client/"
  "$build_dir/dhcore-import-dep" --no-eval --package-db "$pkg_db" --package "$package" --package "$name" \
    --dep "$out_dir/ExportedSolo.ohs" --dep "$out_dir/SoloConsumer.ohs" --emit-ohs "$client/UnitHiddenClient.ohs" \
    "$ohs_libdir" "$client" 2 "$client/UnitHiddenClient.hs"
  "$build_dir/dhcore-check" --no-eval --show-assumptions --dep "$out_dir/ExportedSolo.ohs" \
    --dep "$out_dir/SoloConsumer.ohs" "$client/UnitHiddenClient.ohs" > "$client/recheck.log"
  grep -Fx 'LOCAL ASSUMPTIONS use: none' "$client/recheck.log"
  timeout 30 "$build_dir/raw-checks" --native-solo unit-client "$out_dir/ExportedSolo.ohs" \
    "$out_dir/SoloConsumer.ohs" "$client/UnitHiddenClient.ohs"
}

check_big_magnitude() {
  local lvl magnitude scoped signed binding
  for lvl in $(ex_opts 0 2); do
    magnitude=$(run_dep_example "$ROOT/importer/examples/BigMagnitude.hs" "$lvl") || { echo "$magnitude"; exit 1; }
    grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$magnitude"
    grep -q '^5 changed bindings rejected, 0 accepted,' <<<"$magnitude"
    grep -Fq 'small = ECon Zero Zero [] [TagPrim] [] [] [ELit (LInt (Negative (B2 BZero)))]' <<<"$magnitude"
    grep -Fq 'positive = ECon Zero (Succ Zero) [] [TagPrim] [] [] [ELit (LBigNat' <<<"$magnitude"
    grep -Fq 'negative = ECon Zero (Succ (Succ Zero)) [] [TagPrim] [] [] [ELit (LBigNat' <<<"$magnitude"
    scoped=$(run_dep_example "$ROOT/importer/examples/DepScopedMagnitude.hs" "$lvl") || { echo "$scoped"; exit 1; }
    if [[ "$lvl" == 0 ]]; then
      grep -q '^OK   negative ::' <<<"$scoped" || { echo "$scoped"; exit 1; }
      grep -q '^OK   negative: the kernel rejects the changed binding' <<<"$scoped" || { echo "$scoped"; exit 1; }
      grep -q '^2 checked, 0 failed, 0 outside the subset' <<<"$scoped" || { echo "$scoped"; exit 1; }
    else
      # GHC CPR splits the Proxy results into workers returning the wired unboxed unit.
      for binding in '$windexed' '$wnegative'; do
        grep -F "OK   $binding :: " <<<"$scoped" | grep -Fq 'Unit#' || { echo "$scoped"; exit 1; }
      done
      for binding in '$windexed' indexed '$wnegative' negative; do
        grep -Fq "OK   $binding :: " <<<"$scoped" || { echo "$scoped"; exit 1; }
        grep -Fxq "OK   $binding: the kernel rejects the changed binding" <<<"$scoped" || { echo "$scoped"; exit 1; }
      done
      grep -Fxq '4 checked, 0 failed, 0 outside the subset' <<<"$scoped" || { echo "$scoped"; exit 1; }
      grep -Fxq '4 changed bindings rejected, 0 accepted, 0 not changed' <<<"$scoped" || { echo "$scoped"; exit 1; }
    fi
    signed=$(run_dep_example "$ROOT/importer/examples/NativePolymorphicNegativeNumeralProvider.hs" "$lvl") || { echo "$signed"; exit 1; }
    grep -q '^OK   scopedNegative ::' <<<"$signed"
    grep -q '^OK   scopedNegative: the kernel rejects the changed binding' <<<"$signed"
    if [[ "$lvl" == 0 ]]; then
      grep -q '^OK   scopedFromInteger ::' <<<"$signed"
      grep -q '^OK   scopedFromInteger: the kernel rejects the changed binding' <<<"$signed"
    fi
  done
  echo "PASS signed Integer constructors, magnitudes, and scoped numeric evidence"
}

check_dep_outside() {
  local depout
  echo "=== DepOutside.hs at -O0 ==="
  depout=$(run_dep_example "$ROOT/importer/examples/DepOutside.hs" 0)
  if grep -q "^OK   useTypeFam ::" <<<"$depout" &&
    grep -q "^OK   useCoercible ::" <<<"$depout" &&
    grep -q "^OK   useCoercible: the kernel rejects the changed binding" <<<"$depout" &&
    grep -q "^4 checked, 0 failed, 0 outside the subset" <<<"$depout"; then
    echo "PASS DepOutside.hs"
  else
    echo "FAIL DepOutside.hs"
    echo "$depout"
    exit 1
  fi
}

check_dep_unlifted() {
  local depunlifted
  echo "=== DepUnliftedData.hs at -O0 ==="
  depunlifted=$(run_dep_example "$ROOT/importer/examples/DepUnliftedData.hs" 0) || { echo "$depunlifted"; exit 1; }
  if grep -q "^SKIP mkU: datatype result requires a lifted representation: U" <<<"$depunlifted" &&
    grep -q "^SKIP mkUN: datatype result requires a lifted representation: UN" <<<"$depunlifted" &&
    grep -q "^OK   okBool ::" <<<"$depunlifted" &&
    grep -q "^2 checked, 0 failed, 2 outside the subset" <<<"$depunlifted"; then
    echo "PASS DepUnliftedData.hs"
  else
    echo "FAIL DepUnliftedData.hs"
    echo "$depunlifted"
    exit 1
  fi
}

check_dep_type_lambda() {
  local lvl out binding
  # See Note [Type-level lambdas] in DHCore.DepImport.
  for lvl in $(ex_opts 0 2); do
    out=$(run_dep_example "$ROOT/importer/examples/DepTypeLambda.hs" "$lvl") || { echo "$out"; exit 1; }
    for binding in boxed reflLam useEq betaApp inst captured congCap capTy betaUnder two twoPartial twoBeta constZ mkT mkV mkK colorBox laterBox; do
      grep -q "^OK   $binding ::" <<<"$out" || { echo "FAIL DepTypeLambda.$binding at -O$lvl"; echo "$out"; exit 1; }
    done
    grep -q '^29 checked, 0 failed, 0 outside the subset' <<<"$out" &&
      grep -q '^17 changed bindings rejected, 0 accepted, 12 not changed' <<<"$out" || { echo "FAIL DepTypeLambda.hs at -O$lvl"; echo "$out"; exit 1; }
  done
  echo "PASS DepTypeLambda.hs"
}

check_dep_type_lambda_skip() {
  local lvl out
  for lvl in $(ex_opts 0 2); do
    out=$(run_dep_example "$ROOT/importer/examples/DepTypeLambdaSkip.hs" "$lvl") || { echo "$out"; exit 1; }
    grep -q '^SKIP tboxed: type lambda with a Type codomain: ' <<<"$out" &&
      grep -q '^SKIP partial: non-exhaustive type lambda case: no equation for S in ' <<<"$out" &&
      grep -q '^SKIP typeCase: not an algebraic datatype: TYPE' <<<"$out" &&
      grep -Eq '^SKIP etaL \(assumed :: .*\): no reduction for the axiom: ScopedLambdaEta' <<<"$out" &&
      grep -Eq '^SKIP etaErased \(assumed :: .*\): no reduction for the axiom: ScopedLambdaEta' <<<"$out" &&
      grep -q '^OK   plain ::' <<<"$out" &&
      grep -q '^2 checked, 0 failed, 5 outside the subset' <<<"$out" &&
      grep -q '^1 changed bindings rejected, 0 accepted' <<<"$out" || { echo "FAIL DepTypeLambdaSkip.hs at -O$lvl"; echo "$out"; exit 1; }
  done
  echo "PASS DepTypeLambdaSkip.hs"
}

check_dep_type_lambda_case() {
  local lvl out binding
  # See Note [Type-level lambdas] in DHCore.DepImport.
  for lvl in $(ex_opts 0 2); do
    out=$(run_dep_example "$ROOT/importer/examples/DepTypeLambdaCase.hs" "$lvl") || { echo "$out"; exit 1; }
    for binding in predBox fieldFun capCase predBeta exprScrut secondCol maybeCase defaultRow defaultBeta defaultFirst \
      nested nestedBeta overlap overlapBeta varRow varRowBeta reflCase reflNested secondZ secondS capBeta maybeBeta \
      exprBeta openBeta orderedCap orderedCapDefault sigOpen sigBeta sigDefault sigDefaultBeta; do
      grep -q "^OK   $binding ::" <<<"$out" || { echo "FAIL DepTypeLambdaCase.$binding at -O$lvl"; echo "$out"; exit 1; }
    done
    grep -q '^46 checked, 0 failed, 0 outside the subset' <<<"$out" &&
      grep -q '^34 changed bindings rejected, 0 accepted, 12 not changed' <<<"$out" || { echo "FAIL DepTypeLambdaCase.hs at -O$lvl"; echo "$out"; exit 1; }
  done
  echo "PASS DepTypeLambdaCase.hs"
}

check_dep_type_lambda_erased() {
  local lvl out binding
  # See Note [Type-level lambdas] in DHCore.DepImport.
  for lvl in $(ex_opts 0 2); do
    out=$(run_dep_example "$ROOT/importer/examples/DepTypeLambdaErased.hs" "$lvl") || { echo "$out"; exit 1; }
    for binding in lamEqM betaM caseM twoM finCap; do
      grep -q "^OK   $binding ::" <<<"$out" || { echo "FAIL DepTypeLambdaErased.$binding at -O$lvl"; echo "$out"; exit 1; }
    done
    grep -q '^12 checked, 0 failed, 0 outside the subset' <<<"$out" &&
      grep -q '^11 changed bindings rejected, 0 accepted, 1 not changed' <<<"$out" || { echo "FAIL DepTypeLambdaErased.hs at -O$lvl"; echo "$out"; exit 1; }
  done
  echo "PASS DepTypeLambdaErased.hs"
}

check_ohs_decoupled() {
  local ohs_hk ohs_info ohs_trans ill_out group_out
  echo "=== decoupled .ohs export and GHC-free kernel check ==="
  mkdir -p "$build_dir/ohs-check"
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/ohs-check/hk-out" 0 \
    "$ROOT/importer/examples/DepHigherKind.hs" "$build_dir/ohs-check/DepHigherKind.ohs"
  ohs_hk=$("$build_dir/dhcore-check" --write-checked "$build_dir/ohs-check/DepHigherKind.checked.ohs" \
    "$build_dir/ohs-check/DepHigherKind.ohs" both) || { echo "$ohs_hk"; exit 1; }
  grep -q '^30 checked, 0 failed, 0 outside the subset' <<<"$ohs_hk" &&
    grep -q '^22 changed bindings rejected, 0 accepted,' <<<"$ohs_hk" || {
    echo "$ohs_hk"; echo "FAIL staged .ohs DepHigherKind.hs"; exit 1;
  }
  ohs_info=$("$build_dir/dhcore-check" --inspect "$build_dir/ohs-check/DepHigherKind.checked.ohs")
  grep -q 'checked=True' <<<"$ohs_info" || { echo "$ohs_info"; echo "FAIL .ohs checked metadata"; exit 1; }
  "$build_dir/raw-ohs" \
    "$build_dir/ohs-check/DepHigherKind.checked.ohs" \
    "$build_dir/ohs-check/tampered.ohs" \
    "$build_dir/ohs-check/transparent.ohs" \
    "$build_dir/ohs-check/ill-kinded.ohs" \
    "$build_dir/ohs-check/transparent-group.ohs"
  if "$build_dir/dhcore-check" --no-eval "$build_dir/ohs-check/tampered.ohs" >"$build_dir/ohs-check/tampered.log" 2>&1; then
    cat "$build_dir/ohs-check/tampered.log"
    echo "FAIL dhcore-check accepted tampered .ohs with checked=True"
    exit 1
  fi
  ohs_trans=$("$build_dir/dhcore-check" "$build_dir/ohs-check/transparent.ohs" both) || { echo "$ohs_trans"; exit 1; }
  grep -q '^2 checked, 0 failed, 0 outside the subset' <<<"$ohs_trans" &&
    grep -q '^1 changed bindings rejected, 0 accepted,' <<<"$ohs_trans" &&
    grep -q 'useTransparent = ECon' <<<"$ohs_trans" || {
    echo "$ohs_trans"; echo "FAIL transparent .ohs CheckedEnv check"; exit 1;
  }
  echo "PASS decoupled .ohs export, GHC-free check, tamper rejection, and transparent CheckedEnv"
  # The type of the assumed row badRow does not kind-check. The row fails, and
  # usesBad, which uses it, fails. The other rows check.
  if ill_out=$("$build_dir/dhcore-check" "$build_dir/ohs-check/ill-kinded.ohs" plain); then
    echo "$ill_out"; echo "FAIL dhcore-check accepted an assumed row whose type does not kind-check"; exit 1;
  fi
  grep -q '^2 checked, 2 failed, 0 outside the subset' <<<"$ill_out" &&
    grep -q '^FAIL badRow: ' <<<"$ill_out" &&
    grep -q '^OK   zeroRow ' <<<"$ill_out" &&
    grep -q '^FAIL usesBad: .*badRow' <<<"$ill_out" &&
    grep -q '^OK   oneRow ' <<<"$ill_out" || {
    echo "$ill_out"; echo "FAIL ill-kinded .ohs: only badRow and usesBad may fail"; exit 1;
  }
  echo "PASS an assumed row whose type does not kind-check fails alone with the rows that use it"
  # A transparent group (layout L1): the group row g ~ EFix ..., then
  # evenN ~ proj_0 g and oddN ~ proj_1 g. evenTwo and stepTwo need reductions
  # of evenN; the chain of stepTwo folds back to the slot evenN. evenOneBad uses
  # the same chain for evenN 1, which reduces to False, so the kernel must reject it.
  if group_out=$("$build_dir/dhcore-check" "$build_dir/ohs-check/transparent-group.ohs" plain); then
    echo "$group_out"; echo "FAIL dhcore-check accepted evenOneBad"; exit 1;
  fi
  grep -q '^5 checked, 1 failed, 0 outside the subset' <<<"$group_out" &&
    grep -q '^OK   evenN+oddN ' <<<"$group_out" &&
    grep -q '^OK   evenTwo ' <<<"$group_out" &&
    grep -q '^OK   stepTwo ' <<<"$group_out" &&
    grep -q '^FAIL evenOneBad: ' <<<"$group_out" || {
    echo "$group_out"; echo "FAIL transparent-group.ohs: only evenOneBad may fail"; exit 1;
  }
  echo "PASS a transparent group: reductions through the group row check, and a false one fails"
}

check_ohs_link() {
  local ohs_link_down
  echo "=== multi-module .ohs linking ==="
  mkdir -p "$build_dir/ohs-link"
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/ohs-link/o0-out" 0 \
    "$ROOT/importer/examples/DepLinkUp.hs" "$build_dir/ohs-link/DepLinkUp.ohs"
  "$build_dir/dhcore-export" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    "$ohs_libdir" "$build_dir/ohs-link/o0-out" 0 \
    "$ROOT/importer/examples/DepLinkDown.hs" "$build_dir/ohs-link/DepLinkDown.ohs"
  ohs_link_down=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    "$build_dir/ohs-link/DepLinkDown.ohs" both) || { echo "$ohs_link_down"; exit 1; }
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$ohs_link_down" &&
    grep -q '^9 changed bindings rejected, 0 accepted,' <<<"$ohs_link_down" &&
    grep -Eq 'evalCrossModule = ECon .* Zero \[\] \[\] \[\] \[\] \[\]' <<<"$ohs_link_down" || {
    echo "$ohs_link_down"; echo "FAIL multi-module .ohs DepLinkDown.hs"; exit 1;
  }
  if "$build_dir/dhcore-check" --no-eval "$build_dir/ohs-link/DepLinkDown.ohs" >"$build_dir/ohs-link/missing-dep.log" 2>&1; then
    cat "$build_dir/ohs-link/missing-dep.log"
    echo "FAIL dhcore-check accepted DepLinkDown.ohs without --dep DepLinkUp.ohs"
    exit 1
  fi
  "$build_dir/test-ohs-link" "$build_dir/ohs-link/DepLinkUp.ohs" "$build_dir/ohs-link/DepLinkDown.ohs"
  echo "PASS multi-module .ohs linking (GHC-free)"
}

check_ohs_even_opt() {
  local opt=$1
  local even_dir even_up even_up_rows even_down even_down_rows even_good even_bad even_val_out
  even_dir="$build_dir/ohs-even/O$opt"
  mkdir -p "$even_dir"
  "$build_dir/dhcore-export" "$ohs_libdir" "$even_dir/out" "$opt" \
    "$ROOT/importer/examples/DepLinkEven.hs" "$even_dir/DepLinkEven.ohs"
  even_up=$("$build_dir/dhcore-check" "$even_dir/DepLinkEven.ohs" both) || { echo "$even_up"; exit 1; }
  even_up_rows=$("$build_dir/dhcore-check" --inspect "$even_dir/DepLinkEven.ohs")
  grep -q '^4 checked, 0 failed, 0 outside the subset' <<<"$even_up" &&
    grep -q ' 0 accepted' <<<"$even_up" &&
    grep -q '^bindings: 1 verified, 3 transparent, 0 assumed, 0 skipped' <<<"$even_up_rows" || {
    echo "$even_up"; echo "$even_up_rows"; echo "FAIL DepLinkEven.ohs (-O$opt): the group and its members must be transparent rows that check"; exit 1;
  }
  "$build_dir/dhcore-export" --dep "$even_dir/DepLinkEven.ohs" \
    "$ohs_libdir" "$even_dir/out" "$opt" \
    "$ROOT/importer/examples/DepLinkEvenDown.hs" "$even_dir/DepLinkEvenDown.ohs"
  even_down=$("$build_dir/dhcore-check" --no-eval --dep "$even_dir/DepLinkEven.ohs" \
    "$even_dir/DepLinkEvenDown.ohs" both) || { echo "$even_down"; exit 1; }
  even_down_rows=$("$build_dir/dhcore-check" --inspect "$even_dir/DepLinkEvenDown.ohs")
  grep -q '^10 checked, 0 failed, 0 outside the subset' <<<"$even_down" &&
    grep -q ' 0 accepted' <<<"$even_down" &&
    grep -q '^bindings: 7 verified, 3 transparent, 0 assumed, 0 skipped' <<<"$even_down_rows" || {
    echo "$even_down"; echo "$even_down_rows"; echo "FAIL DepLinkEvenDown.ohs (-O$opt): each reduction of a transparent group must check"; exit 1;
  }
  if [[ "$opt" -eq 0 ]]; then
    "$build_dir/raw-ohs" --even-control "$even_dir/DepLinkEven.ohs" "$even_dir/DepLinkEvenDown.ohs" \
      "$even_dir/good.ohs" "$even_dir/bad.ohs"
    even_good=$("$build_dir/dhcore-check" --dep "$even_dir/DepLinkEven.ohs" \
      "$even_dir/good.ohs" plain) || { echo "$even_good"; exit 1; }
    grep -q '^OK   evenTwoRaw ' <<<"$even_good" || { echo "$even_good"; echo "FAIL good.ohs: evenN 2 ~ True must check"; exit 1; }
    if even_bad=$("$build_dir/dhcore-check" --dep "$even_dir/DepLinkEven.ohs" \
      "$even_dir/bad.ohs" plain); then
      echo "$even_bad"; echo "FAIL dhcore-check accepted evenN 1 ~ True"; exit 1;
    fi
    grep -q '^FAIL evenOneBad: ' <<<"$even_bad" || { echo "$even_bad"; echo "FAIL bad.ohs: only evenOneBad may fail"; exit 1; }
    # Named .ohs ABI stability for a transparent recursive group:
    mkdir -p "$even_dir/src-val" "$even_dir/src-abi"
    cat >"$even_dir/src-val/DepEvenValOnly.hs" <<'EOF'
{-# LANGUAGE DependentTypes #-}
module DepEvenValOnly (valEvenTwo) where
import DepLinkEven (Nat (..), evenN)
valEvenTwo :: Bool
valEvenTwo = evenN (S (S Z))
EOF
    "$build_dir/dhcore-export" --dep "$even_dir/DepLinkEven.ohs" -I "$ROOT/importer/examples" \
      "$ohs_libdir" "$even_dir/val-out" 0 \
      "$even_dir/src-val/DepEvenValOnly.hs" "$even_dir/DepEvenValOnly.ohs"
    sed 's/^oddN Z = False$/oddN Z = True/' "$ROOT/importer/examples/DepLinkEven.hs" >"$even_dir/src-abi/DepLinkEven.hs"
    grep -q '^oddN Z = True$' "$even_dir/src-abi/DepLinkEven.hs" || {
      echo "FAIL could not edit oddN in copy of DepLinkEven"; exit 1;
    }
    "$build_dir/dhcore-export" "$ohs_libdir" "$even_dir/abi-out" 0 \
      "$even_dir/src-abi/DepLinkEven.hs" "$even_dir/DepLinkEven.abi.ohs"
    expect_ohs_reject "$even_dir/stale-even-down.log" 'ABI hash mismatch' \
      "$build_dir/dhcore-check" --no-eval --dep "$even_dir/DepLinkEven.abi.ohs" \
      "$even_dir/DepLinkEvenDown.ohs"
    even_val_out=$("$build_dir/dhcore-check" --dep "$even_dir/DepLinkEven.abi.ohs" \
      "$even_dir/DepEvenValOnly.ohs" both) || { echo "$even_val_out"; exit 1; }
    grep -q '^1 checked, 0 failed, 0 outside the subset' <<<"$even_val_out" &&
      grep -Eq 'valEvenTwo = ECon .* \(Succ Zero\) \[\] \[\] \[\] \[\] \[\]' <<<"$even_val_out" || {
      echo "$even_val_out"; echo "FAIL DepEvenValOnly.ohs (SlotVal-only) must stay ABI-compatible after transparent group body edit"; exit 1;
    }
  fi
}

check_ohs_withheld_opt() {
  local opt=$1
  local wh_dir wh_up wh_client wh_un_rows wh_un wh_un_client
  wh_dir="$build_dir/ohs-withheld/O$opt"
  mkdir -p "$wh_dir/up" "$wh_dir/un"
  "$build_dir/dhcore-export" "$ohs_libdir" "$wh_dir/up" "$opt" \
    "$ROOT/importer/examples/DepWithheldUp.hs" "$wh_dir/DepWithheldUp.ohs"
  wh_up=$("$build_dir/dhcore-check" "$wh_dir/DepWithheldUp.ohs" both) || { echo "$wh_up"; exit 1; }
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$wh_up" &&
    grep -q ' 0 accepted,' <<<"$wh_up" &&
    grep -q '^OK   ownUse ' <<<"$wh_up" &&
    grep -q '^OK   ownUseV ' <<<"$wh_up" || {
    echo "$wh_up"; echo "FAIL DepWithheldUp.ohs (-O$opt)"; exit 1;
  }
  "$build_dir/dhcore-export" --dep "$wh_dir/DepWithheldUp.ohs" \
    "$ohs_libdir" "$wh_dir/up" "$opt" \
    "$ROOT/importer/examples/DepWithheldClient.hs" "$wh_dir/DepWithheldClient.ohs"
  wh_client=$("$build_dir/dhcore-check" --dep "$wh_dir/DepWithheldUp.ohs" \
    "$wh_dir/DepWithheldClient.ohs" both) || { echo "$wh_client"; exit 1; }
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$wh_client" &&
    grep -q '^9 changed bindings rejected, 0 accepted, 0 not changed' <<<"$wh_client" &&
    grep -q '^OK   reduced ' <<<"$wh_client" &&
    grep -q '^OK   useOwn ' <<<"$wh_client" &&
    grep -q '^OK   useOwnTag ' <<<"$wh_client" || {
    echo "$wh_client"; echo "FAIL DepWithheldClient.ohs (-O$opt)"; exit 1;
  }
  "$build_dir/dhcore-export" "$ohs_libdir" "$wh_dir/un" "$opt" \
    "$ROOT/importer/examples/DepWithheldUn.hs" "$wh_dir/DepWithheldUn.ohs"
  wh_un_rows=$("$build_dir/dhcore-check" --inspect "$wh_dir/DepWithheldUn.ohs")
  wh_un=$("$build_dir/dhcore-check" "$wh_dir/DepWithheldUn.ohs" plain) || { echo "$wh_un"; exit 1; }
  grep -q '^bindings: 5 verified, 1 transparent, 0 assumed,' <<<"$wh_un_rows" &&
    grep -q '^OK   halfW ' <<<"$wh_un" &&
    grep -q '^OK   halfU ' <<<"$wh_un" &&
    grep -q '^OK   ownUninterp ' <<<"$wh_un" || {
    echo "$wh_un_rows"; echo "$wh_un"; echo "FAIL DepWithheldUn.ohs (-O$opt): withheld non-axiom functions must not be transparent"; exit 1;
  }
  "$build_dir/dhcore-export" --dep "$wh_dir/DepWithheldUn.ohs" \
    "$ohs_libdir" "$wh_dir/un" "$opt" \
    "$ROOT/importer/examples/DepWithheldUnClient.hs" "$wh_dir/DepWithheldUnClient.ohs"
  wh_un_client=$("$build_dir/dhcore-check" --dep "$wh_dir/DepWithheldUn.ohs" \
    "$wh_dir/DepWithheldUnClient.ohs" plain) || { echo "$wh_un_client"; exit 1; }
  grep -q '^4 checked, 0 failed, 0 outside the subset' <<<"$wh_un_client" &&
    grep -q '^OK   stuckUninterp ' <<<"$wh_un_client" &&
    grep -q '^OK   callHalfW ' <<<"$wh_un_client" || {
    echo "$wh_un_client"; echo "FAIL DepWithheldUnClient.ohs (-O$opt)"; exit 1;
  }
}

check_ohs_forma_opt() {
  local opt=$1
  local fa_dir fa_up fa_up_info fa_val fa_down fa_pin fa_pin_info fa_bad fa_bad_info fa_val_body fa_val_swap
  fa_dir="$build_dir/ohs-forma/O$opt"
  mkdir -p "$fa_dir/up" "$fa_dir/pin" "$fa_dir/fambad"
  "$build_dir/dhcore-export" -I "$ROOT/importer/examples" "$ohs_libdir" "$fa_dir/up" "$opt" \
    "$ROOT/importer/examples/DepFormAUp.hs" "$fa_dir/DepFormAUp.ohs"
  fa_up=$("$build_dir/dhcore-check" --no-eval --write-checked "$fa_dir/DepFormAUp.checked.ohs" \
    "$fa_dir/DepFormAUp.ohs" both) || { echo "$fa_up"; exit 1; }
  fa_up_info=$("$build_dir/dhcore-check" --inspect "$fa_dir/DepFormAUp.checked.ohs")
  grep -q '^20 checked, 0 failed, 0 outside the subset' <<<"$fa_up" &&
    grep -q '^20 changed bindings rejected, 0 accepted, 0 not changed' <<<"$fa_up" &&
    grep -q '^bindings: 16 verified, 4 transparent, 0 assumed, 0 skipped' <<<"$fa_up_info" &&
    grep -q '^OK   useBefore ' <<<"$fa_up" &&
    grep -q '^OK   useBothTag ' <<<"$fa_up" &&
    grep -q '^OK   coercePlusPair ' <<<"$fa_up" &&
    grep -q '^OK   coercePhantPair ' <<<"$fa_up" || {
    echo "$fa_up"; echo "$fa_up_info"; echo "FAIL DepFormAUp.ohs (-O$opt)"; exit 1;
  }
  "$build_dir/dhcore-export" -I "$ROOT/importer/examples" --dep "$fa_dir/DepFormAUp.checked.ohs" \
    "$ohs_libdir" "$fa_dir/up" "$opt" \
    "$ROOT/importer/examples/DepFormAValOnly.hs" "$fa_dir/DepFormAValOnly.ohs"
  fa_val=$("$build_dir/dhcore-check" --no-eval --dep "$fa_dir/DepFormAUp.checked.ohs" \
    "$fa_dir/DepFormAValOnly.ohs" both) || { echo "$fa_val"; exit 1; }
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$fa_val" &&
    grep -q '^9 changed bindings rejected, 0 accepted, 0 not changed' <<<"$fa_val" &&
    grep -q '^OK   idPrivBox ' <<<"$fa_val" &&
    grep -q '^OK   idBothTag ' <<<"$fa_val" &&
    grep -q '^OK   idDownBox ' <<<"$fa_val" &&
    grep -q '^OK   unwrapDownWrap ' <<<"$fa_val" &&
    grep -q '^OK   idDownFam ' <<<"$fa_val" || {
    echo "$fa_val"; echo "FAIL DepFormAValOnly.ohs (-O$opt)"; exit 1;
  }
  "$build_dir/dhcore-export" -I "$ROOT/importer/examples" --dep "$fa_dir/DepFormAUp.checked.ohs" \
    "$ohs_libdir" "$fa_dir/up" "$opt" \
    "$ROOT/importer/examples/DepFormADown.hs" "$fa_dir/DepFormADown.ohs"
  fa_down=$("$build_dir/dhcore-check" --no-eval --dep "$fa_dir/DepFormAUp.checked.ohs" \
    "$fa_dir/DepFormADown.ohs" both) || { echo "$fa_down"; exit 1; }
  grep -q '^12 checked, 0 failed, 0 outside the subset' <<<"$fa_down" &&
    grep -q ' 0 accepted,' <<<"$fa_down" &&
    grep -q '^OK   reducePlusTag ' <<<"$fa_down" &&
    grep -q '^OK   reducePlusFam ' <<<"$fa_down" &&
    grep -q '^OK   reducePlusFamN ' <<<"$fa_down" &&
    grep -q '^OK   reduceDownBox ' <<<"$fa_down" &&
    grep -q '^OK   selPlusTag ' <<<"$fa_down" &&
    grep -q '^OK   coercePairDown ' <<<"$fa_down" &&
    grep -q '^OK   coercePhantDown ' <<<"$fa_down" &&
    grep -q '^OK   usePrivBoxDown ' <<<"$fa_down" || {
    echo "$fa_down"; echo "FAIL DepFormADown.ohs (-O$opt)"; exit 1;
  }
  "$build_dir/dhcore-export" -I "$ROOT/importer/examples" "$ohs_libdir" "$fa_dir/pin" "$opt" \
    "$ROOT/importer/examples/DepFormAPin.hs" "$fa_dir/DepFormAPin.ohs"
  fa_pin=$("$build_dir/dhcore-check" --no-eval "$fa_dir/DepFormAPin.ohs" both) || { echo "$fa_pin"; exit 1; }
  fa_pin_info=$("$build_dir/dhcore-check" --inspect "$fa_dir/DepFormAPin.ohs")
  grep -q '^2 checked, 0 failed, 0 outside the subset' <<<"$fa_pin" &&
    grep -q ' 0 accepted,' <<<"$fa_pin" &&
    grep -q '^OK   useNRO ' <<<"$fa_pin" &&
    grep -q '^bindings: 2 verified, 0 transparent, 0 assumed, 0 skipped' <<<"$fa_pin_info" || {
    echo "$fa_pin"; echo "$fa_pin_info"; echo "FAIL DepFormAPin.ohs (-O$opt)"; exit 1;
  }
  "$build_dir/dhcore-export" -I "$ROOT/importer/examples" "$ohs_libdir" "$fa_dir/fambad" "$opt" \
    "$ROOT/importer/examples/DepFormAFamBad.hs" "$fa_dir/DepFormAFamBad.ohs"
  fa_bad=$("$build_dir/dhcore-check" --no-eval --show-assumptions "$fa_dir/DepFormAFamBad.ohs" both) || { echo "$fa_bad"; exit 1; }
  fa_bad_info=$("$build_dir/dhcore-check" --inspect "$fa_dir/DepFormAFamBad.ohs")
  grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$fa_bad" &&
    grep -q '^5 changed bindings rejected, 0 accepted, 0 not changed' <<<"$fa_bad" &&
    grep -q '^OK   useBadDepFam ' <<<"$fa_bad" &&
    grep -q '^OK   useOpenDepFam ' <<<"$fa_bad" &&
    grep -q '^LOCAL ASSUMPTIONS useBadDepFam: none$' <<<"$fa_bad" &&
    grep -q '^LOCAL ASSUMPTIONS useOpenDepFam: none$' <<<"$fa_bad" &&
    grep -q '^bindings: 4 verified, 1 transparent, 0 assumed, 0 skipped$' <<<"$fa_bad_info" || {
    echo "$fa_bad"; echo "$fa_bad_info"; echo "FAIL DepFormAFamBad.ohs (-O$opt): expected the open and concrete witnesses and an unpinned plus slot"; exit 1;
  }
  mkdir -p "$fa_dir/fambad/wrong"
  sed 's/(t :: Tag (plus n Z))\./(t :: Tag (plus (S n) Z))./' \
    "$ROOT/importer/examples/DepFormAFamBad.hs" > "$fa_dir/fambad/wrong/DepFormAFamBad.hs"
  if "$GHC" -package-env=- -v0 -fforce-recomp -O"$opt" -fno-code -outputdir "$fa_dir/fambad/wrong" \
      "$fa_dir/fambad/wrong/DepFormAFamBad.hs" > "$fa_dir/fambad/wrong.log" 2>&1 ||
    ! grep -q 'GHC-83865' "$fa_dir/fambad/wrong.log"; then
    cat "$fa_dir/fambad/wrong.log"; echo "FAIL DepFormAFamBad.hs (-O$opt): expected the changed witness kind to be rejected"; exit 1;
  fi
  if [[ "$opt" -eq 0 ]]; then
    # Form A Named .ohs ABI stability:
    mkdir -p "$fa_dir/src-body" "$fa_dir/src-swap"
    sed 's/^plus (S n) m = S (plus n m)$/plus (S n) m = plus n (S m)/' \
      "$ROOT/importer/examples/DepFormAUp.hs" >"$fa_dir/src-body/DepFormAUp.hs"
    grep -q '^plus (S n) m = plus n (S m)$' "$fa_dir/src-body/DepFormAUp.hs" || {
      echo "FAIL could not edit plus body in copy of DepFormAUp"; exit 1;
    }
    "$build_dir/dhcore-export" -I "$fa_dir/src-body" "$ohs_libdir" "$fa_dir/body-out" 0 \
      "$fa_dir/src-body/DepFormAUp.hs" "$fa_dir/DepFormAUp.body.ohs"
    fa_val_body=$("$build_dir/dhcore-check" --no-eval --dep "$fa_dir/DepFormAUp.body.ohs" \
      "$fa_dir/DepFormAValOnly.ohs" both) || { echo "$fa_val_body"; exit 1; }
    grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$fa_val_body" &&
      grep -q '^9 changed bindings rejected, 0 accepted, 0 not changed' <<<"$fa_val_body" || {
      echo "$fa_val_body"; echo "FAIL DepFormAValOnly.ohs must stay ABI-compatible after editing plus body"; exit 1;
    }
    expect_ohs_reject "$fa_dir/stale-down-body.log" 'ABI hash mismatch' \
      "$build_dir/dhcore-check" --no-eval --dep "$fa_dir/DepFormAUp.body.ohs" \
      "$fa_dir/DepFormADown.ohs"
    awk '
      /^foo :: Nat -> Nat$/ { in_foo=1; foo=$0 "\n"; next }
      in_foo && /^$/ { in_foo=0; next }
      in_foo { foo=foo $0 "\n"; next }
      /^bar :: Nat -> Nat$/ { in_bar=1; bar=$0 "\n"; next }
      in_bar && /^$/ { in_bar=0; printf "%s\n%s\n", bar, foo; next }
      in_bar { bar=bar $0 "\n"; next }
      { print }
    ' "$ROOT/importer/examples/DepFormAUp.hs" >"$fa_dir/src-swap/DepFormAUp.hs"
    grep -q '^bar :: Nat -> Nat$' "$fa_dir/src-swap/DepFormAUp.hs" &&
      grep -q '^foo :: Nat -> Nat$' "$fa_dir/src-swap/DepFormAUp.hs" || {
      echo "FAIL could not reorder foo and bar in copy of DepFormAUp"; exit 1;
    }
    "$build_dir/dhcore-export" -I "$fa_dir/src-swap" "$ohs_libdir" "$fa_dir/swap-out" 0 \
      "$fa_dir/src-swap/DepFormAUp.hs" "$fa_dir/DepFormAUp.swap.ohs"
    fa_val_swap=$("$build_dir/dhcore-check" --no-eval --dep "$fa_dir/DepFormAUp.swap.ohs" \
      "$fa_dir/DepFormAValOnly.ohs" both) || { echo "$fa_val_swap"; exit 1; }
    grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$fa_val_swap" &&
      grep -q '^9 changed bindings rejected, 0 accepted, 0 not changed' <<<"$fa_val_swap" || {
      echo "$fa_val_swap"; echo "FAIL DepFormAValOnly.ohs must stay ABI-compatible after reordering foo and bar"; exit 1;
    }
  fi
}

check_ohs_assump() {
  local dep_assump_check up_opaque dep_assump_import
  echo "=== --dep upstream assumed bindings on OK lines ==="
  mkdir -p "$build_dir/ohs-assump"
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/ohs-assump/o0-out" 0 \
    "$ROOT/importer/examples/OpaqueDependency.hs" "$build_dir/ohs-assump/OpaqueDependency.ohs"
  "$build_dir/dhcore-export" --dep "$build_dir/ohs-assump/OpaqueDependency.ohs" \
    "$ohs_libdir" "$build_dir/ohs-assump/o0-out" 0 \
    "$ROOT/importer/examples/OpaqueDownstream.hs" "$build_dir/ohs-assump/OpaqueDownstream.ohs"
  dep_assump_check=$("$build_dir/dhcore-check" --no-eval --dep "$build_dir/ohs-assump/OpaqueDependency.ohs" \
    "$build_dir/ohs-assump/OpaqueDownstream.ohs" plain) || { echo "$dep_assump_check"; exit 1; }
  up_opaque=$(sed -n 's/^OK   downDirect :: .* \[assumes: \([^]]*\)\]$/\1/p' <<<"$dep_assump_check")
  if [[ "$up_opaque" =~ ^OpaqueDependency\.opaque@[0-9]+$ ]] &&
     grep -Eq "^OK   downTransitive :: .* \[assumes: $up_opaque\]$" <<<"$dep_assump_check" &&
     grep -q '^OK   downClean :: ' <<<"$dep_assump_check" &&
     ! grep -q '^OK   downClean :: .*\[assumes:' <<<"$dep_assump_check" &&
     ! grep -q '^LOCAL ASSUMPTIONS ' <<<"$dep_assump_check"; then
    echo "PASS dhcore-check --dep OK-line upstream assumptions"
  else
    echo "$dep_assump_check"
    echo "FAIL dhcore-check --dep OK-line upstream assumptions"
    exit 1
  fi
  dep_assump_import=$("$build_dir/dhcore-import-dep" --no-eval --dep "$build_dir/ohs-assump/OpaqueDependency.ohs" \
    "$ohs_libdir" "$build_dir/ohs-assump/import-out" 0 "$ROOT/importer/examples/OpaqueDownstream.hs") || { echo "$dep_assump_import"; exit 1; }
  if grep -Eq "^OK   downDirect :: .* \[assumes: $up_opaque\]$" <<<"$dep_assump_import" &&
     grep -Eq "^OK   downTransitive :: .* \[assumes: $up_opaque\]$" <<<"$dep_assump_import" &&
     grep -q '^OK   downClean :: ' <<<"$dep_assump_import" &&
     ! grep -q '^OK   downClean :: .*\[assumes:' <<<"$dep_assump_import"; then
    echo "PASS dhcore-import-dep --dep OK-line upstream assumptions"
  else
    echo "$dep_assump_import"
    echo "FAIL dhcore-import-dep --dep OK-line upstream assumptions"
    exit 1
  fi
}

check_iota_emit() {
  local iota_dep_base iota_dep_math iota_dep_trans
  echo "=== DHCore.Check pure accepts (0 assumed) and disentangled emit-iota.sh ==="
  rm -rf "$build_dir/iota-emit"
  mkdir -p "$build_dir/iota-emit/hi"
  iota_dep_base=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
  iota_dep_math=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
  iota_dep_trans=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}
  "$build_dir/dhcore-export" \
    -I "$iota_dep_base" -I "$iota_dep_math" -I "$iota_dep_trans" -I "$DHCORE_LIB" -I "$ROOT/src" \
    "$ohs_libdir" "$build_dir/iota-emit/hi" 0 \
    "$ROOT/src/DHCore/Check.hs" "$build_dir/iota-emit/DHCore.Check.ohs" >/dev/null
  DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
    --hs "$ROOT/importer/examples/SysFIotaCert.hs" \
    --dep "$build_dir/iota-emit/DHCore.Check.ohs" \
    --hi-dir "$build_dir/iota-emit/hi" \
    --keep-bundle "$build_dir/iota-emit/certSelfApp.bundle.ohs" \
    --entry certSelfApp --mode halt --format bits --eval --expect true \
    > "$build_dir/iota-emit/certSelfApp.iota" 2> "$build_dir/iota-emit/certSelfApp.bits.err"
  grep -q 'assumed=0' "$build_dir/iota-emit/certSelfApp.bits.err" || {
    cat "$build_dir/iota-emit/certSelfApp.bits.err"
    echo "FAIL emit-iota.sh certSelfApp must have assumed=0"
    exit 1
  }
  DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
    --ohs "$build_dir/iota-emit/certSelfApp.bundle.ohs" \
    --entry certSelfApp --mode halt --format bin \
    -o "$build_dir/iota-emit/certSelfApp.iotabin" 2> "$build_dir/iota-emit/certSelfApp.bin.err"
  perl -e '
    use strict; use warnings; binmode STDIN; local $/;
    my $raw = <STDIN>;
    my ($magic, $hi, $lo) = unpack("a4NN", substr($raw, 0, 12));
    die "bad magic" unless $magic eq "IOTA";
    my $len = $hi * 4294967296 + $lo;
    print substr(unpack("B*", substr($raw, 12)), 0, $len), "\n";
  ' < "$build_dir/iota-emit/certSelfApp.iotabin" > "$build_dir/iota-emit/certSelfApp.unpacked.iota"
  cmp "$build_dir/iota-emit/certSelfApp.iota" "$build_dir/iota-emit/certSelfApp.unpacked.iota" || {
    echo "FAIL emit-iota.sh --format bin round-trip mismatch"
    exit 1
  }
  DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
    --hs "$ROOT/importer/examples/SysFIotaCert.hs" \
    --dep "$build_dir/iota-emit/DHCore.Check.ohs" \
    --hi-dir "$build_dir/iota-emit/hi" \
    --entry certBadApp --mode total --format bin --eval --expect false \
    -o "$build_dir/iota-emit/certBadApp.iotabin" 2> "$build_dir/iota-emit/certBadApp.err"
  grep -q 'assumed=0' "$build_dir/iota-emit/certBadApp.err" || {
    cat "$build_dir/iota-emit/certBadApp.err"
    echo "FAIL emit-iota.sh certBadApp must have assumed=0"
    exit 1
  }
  expect_ohs_reject "$build_dir/iota-emit/int-add-reject.log" 'combinator lowering does not support target-width RIntAdd' \
    env DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
    --ohs "$build_dir/iota-emit/DHCore.Check.ohs" --entry derivSize -o "$build_dir/iota-emit/int-add-reject.iota"
  expect_ohs_reject "$build_dir/iota-emit/assumed-reject.log" 'bundled closure contains 1 assumed binding' \
    env DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
    --hs "$ROOT/importer/examples/OpaqueDependency.hs" --hi-dir "$build_dir/iota-emit/hi-assumed" \
    --entry caller -o "$build_dir/iota-emit/assumed-reject.iota"
  if [[ -e "$build_dir/iota-emit/int-add-reject.iota" || -e "$build_dir/iota-emit/assumed-reject.iota" ]]; then
    echo "FAIL emit-iota.sh wrote output for a rejected entry"
    exit 1
  fi
  echo "PASS DHCore.Check pure accepts (0 assumed) and disentangled emit-iota.sh (bits, bin, fail-closed)"
}

check_surface_smoke() {
  local demo surf_chk surf_comb
  rm -rf "$build_dir/surface-smoke"
  mkdir -p "$build_dir/surface-smoke"
  for demo in bool-not plus-tag vec-head vec-tail newtype-age retained-cmp sysf-id; do
    "$build_dir/dhcore-surface" --demo "$demo" -o "$build_dir/surface-smoke/$demo.ohs" >/dev/null
    surf_chk=$("$build_dir/dhcore-check" "$build_dir/surface-smoke/$demo.ohs" both) || { echo "$surf_chk"; exit 1; }
    grep -q '0 failed, 0 outside the subset' <<<"$surf_chk" || {
      echo "$surf_chk"; echo "FAIL dhcore-check on surface demo $demo"; exit 1
    }
    grep -q '0 accepted' <<<"$surf_chk" || {
      echo "$surf_chk"; echo "FAIL dhcore-check mutate on surface demo $demo"; exit 1
    }
  done
  surf_comb=$("$build_dir/dhcore-comb" --entry main --format comb "$build_dir/surface-smoke/vec-head.ohs") || { echo "$surf_comb"; exit 1; }
  grep -q '^v8\.4' <<<"$surf_comb" || { echo "$surf_comb"; echo "FAIL dhcore-comb v8.4 on surface vec-head"; exit 1; }
  DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
    --ohs "$build_dir/surface-smoke/vec-head.ohs" --entry main --mode halt --eval --expect true --mutate \
    -o "$build_dir/surface-smoke/vec-head.iota" 2>"$build_dir/surface-smoke/vec-head.err"
  grep -q 'assumed=0' "$build_dir/surface-smoke/vec-head.err" || {
    cat "$build_dir/surface-smoke/vec-head.err"; echo "FAIL surface vec-head emit-iota assumed!=0"; exit 1
  }
  DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
    --ohs "$build_dir/surface-smoke/plus-tag.ohs" --entry main --mode total --eval --expect false --mutate \
    -o "$build_dir/surface-smoke/plus-tag.iota" 2>"$build_dir/surface-smoke/plus-tag.err"
  grep -q 'assumed=0' "$build_dir/surface-smoke/plus-tag.err" || {
    cat "$build_dir/surface-smoke/plus-tag.err"; echo "FAIL surface plus-tag emit-iota assumed!=0"; exit 1
  }
}

check_surface_dhs_one() {
  local spec=$1
  local dhs_name dhs_kind dhs_expect dhs_mhs dhs_dir dhs_file ohs_file hs_file
  local dhs_chk got_mhs iota_mode nat_comb ghc_chk drv_hs got_ghc
  local ohs_entry=main roundtrip_dhs roundtrip_ohs
  IFS=':' read -r dhs_name dhs_kind dhs_expect dhs_mhs <<<"$spec"
  dhs_dir="$build_dir/surface-dhs/$dhs_name"
  mkdir -p "$dhs_dir/hi"
  dhs_file="$ROOT/examples/surface/$dhs_name.dhs"
  ohs_file="$dhs_dir/$dhs_name.ohs"
  hs_file="$dhs_dir/Diff$dhs_name.hs"

  # Path A: GHC-free verified kernel parser + elaborator -> .ohs -> dhcore-check both.
  if [[ "$dhs_kind" == "solo" ]]; then
    ohs_entry=surfaceMain
  fi
  "$build_dir/dhcore-surface" "$dhs_file" --entry "$ohs_entry" -o "$ohs_file" >/dev/null
  dhs_chk=$("$build_dir/dhcore-check" "$ohs_file" both) || { echo "$dhs_chk"; exit 1; }
  grep -q '0 failed, 0 outside the subset' <<<"$dhs_chk" || {
    echo "$dhs_chk"; echo "FAIL dhcore-check on $dhs_name.dhs"; exit 1
  }
  grep -q '0 accepted' <<<"$dhs_chk" || {
    echo "$dhs_chk"; echo "FAIL dhcore-check mutate on $dhs_name.dhs"; exit 1
  }
  if [[ "$dhs_kind" == "bool" ]]; then
    "$build_dir/dhcore-comb" --verified --entry main --format comb-print \
      -o "$dhs_dir/$dhs_name.verified.comb" "$ohs_file"
    if [[ -x "$build_dir/comb-check/mhseval" ]]; then
      got_mhs=$("$build_dir/comb-check/mhseval" +RTS -r"$dhs_dir/$dhs_name.verified.comb" -RTS)
      if [[ "$got_mhs" != "$dhs_mhs" ]]; then
        echo "FAIL external MicroHs eval.c on $dhs_name.dhs: got $got_mhs expected $dhs_mhs"
        exit 1
      fi
    fi
    iota_mode="halt"
    if [[ "$dhs_expect" == "false" ]]; then
      iota_mode="total"
    fi
    DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
      --ohs "$ohs_file" --entry main --mode "$iota_mode" --eval --expect "$dhs_expect" \
      -o "$dhs_dir/$dhs_name.iota" 2>"$dhs_dir/$dhs_name.iota.err"
    grep -q 'assumed=0' "$dhs_dir/$dhs_name.iota.err" || {
      cat "$dhs_dir/$dhs_name.iota.err"
      echo "FAIL emit-iota.sh on $dhs_name.dhs: assumed!=0"
      exit 1
    }
  elif [[ "$dhs_kind" == "nat" ]]; then
    nat_comb=$("$build_dir/dhcore-comb" --verified --entry main --format eval "$ohs_file") || { echo "$nat_comb"; exit 1; }
    grep -q 'status:    AGREE' <<<"$nat_comb" || {
      echo "$nat_comb"; echo "FAIL dhcore-comb --verified on $dhs_name.dhs"; exit 1
    }
  elif [[ "$dhs_kind" == "solo" ]]; then
    roundtrip_dhs="$dhs_dir/Roundtrip.dhs"
    roundtrip_ohs="$dhs_dir/Roundtrip.ohs"
    "$build_dir/dhcore-surface" --from-ohs "$ohs_file" --entry "$ohs_entry" -o "$roundtrip_dhs" >/dev/null
    grep -Fq '@caseSolo' "$roundtrip_dhs"
    "$build_dir/dhcore-surface" "$roundtrip_dhs" -o "$roundtrip_ohs" >/dev/null
    dhs_chk=$("$build_dir/dhcore-check" "$roundtrip_ohs" plain) || { echo "$dhs_chk"; exit 1; }
    grep -q '0 failed, 0 outside the subset' <<<"$dhs_chk" || {
      echo "$dhs_chk"; echo "FAIL dhcore-check on the Solo.dhs round-trip"; exit 1
    }
  fi

  # Path B: --emit-hs -> real dependent-ghc typecheck + core-lint + dhcore-export -> dhcore-check + runtime agreement.
  "$build_dir/dhcore-surface" --emit-hs "$dhs_file" --module "Diff$dhs_name" --entry surfaceMain -o "$hs_file" >/dev/null
  "$GHC" -package-env=- -c -O0 -dcore-lint -dstg-lint -Werror=incomplete-patterns -v0 \
    -outputdir "$dhs_dir/hi" "$hs_file"
  "$build_dir/dhcore-export" "$ohs_libdir" "$dhs_dir/hi" 0 \
    "$hs_file" "$dhs_dir/Diff$dhs_name.ghc.ohs" >/dev/null
  ghc_chk=$("$build_dir/dhcore-check" "$dhs_dir/Diff$dhs_name.ghc.ohs" plain) || { echo "$ghc_chk"; exit 1; }
  grep -q '0 failed, 0 outside the subset' <<<"$ghc_chk" || {
    echo "$ghc_chk"; echo "FAIL dhcore-check on GHC-compiled Diff$dhs_name.hs"; exit 1
  }
  if [[ "$dhs_kind" == "bool" || "$dhs_kind" == "nat" ]]; then
    drv_hs="$dhs_dir/Run$dhs_name.hs"
    if [[ "$dhs_kind" == "bool" ]]; then
      cat >"$drv_hs" <<EOF
module Main (main) where
import qualified Diff$dhs_name as M
main :: IO ()
main = putStrLn (case M.surfaceMain of { M.False -> "false"; M.True -> "true" })
EOF
    else
      cat >"$drv_hs" <<EOF
module Main (main) where
import qualified Diff$dhs_name as M
main :: IO ()
main = putStrLn (case M.surfaceMain of { M.S M.Z -> "SZ"; _ -> "OTHER" })
EOF
    fi
    "$GHC" -package-env=- --make -O0 -v0 -i"$dhs_dir" -outputdir "$dhs_dir/hi" \
      "$drv_hs" -o "$dhs_dir/run-$dhs_name"
    got_ghc=$("$dhs_dir/run-$dhs_name")
    if [[ "$got_ghc" != "$dhs_expect" ]]; then
      echo "FAIL differential GHC runtime mismatch on $dhs_name.dhs: got $got_ghc expected $dhs_expect"
      exit 1
    fi
  fi
}

check_surface_dhs_neg() {
  local neg_name neg_dir neg_file
  for neg_name in BadIllTyped BadBranch BadSolo; do
    neg_dir="$build_dir/surface-dhs/neg-$neg_name"
    mkdir -p "$neg_dir/hi"
    neg_file="$ROOT/examples/surface/$neg_name.dhs"
    if "$build_dir/dhcore-surface" "$neg_file" -o "$neg_dir/$neg_name.ohs" \
      >"$neg_dir/$neg_name.surf.log" 2>&1; then
      cat "$neg_dir/$neg_name.surf.log"
      echo "FAIL dhcore-surface accepted negative control $neg_name.dhs"
      exit 1
    fi
    if [[ "$neg_name" == "BadSolo" ]]; then
      grep -Fq 'definition body failed kernel type check: observe' "$neg_dir/$neg_name.surf.log"
    fi
    "$build_dir/dhcore-surface" --emit-hs "$neg_file" --module "Diff$neg_name" --entry surfaceMain \
      -o "$neg_dir/Diff$neg_name.hs" >/dev/null
    if "$GHC" -package-env=- -c -O0 -Werror=incomplete-patterns -v0 -outputdir "$neg_dir/hi" \
      "$neg_dir/Diff$neg_name.hs" >"$neg_dir/$neg_name.ghc.log" 2>&1; then
      echo "FAIL real dependent-ghc accepted negative control $neg_name.dhs"
      exit 1
    fi
  done
}

check_one_negative() {
  local neg=$1
  local expect out
  expect=$(awk '/^-- EXPECT-ERROR:/{print $3; exit}' "$neg")
  if out=$("$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 "$neg" 2>&1); then
    echo "FAIL $(basename "$neg"): compiled, expected $expect"
    rm -f "$build_dir/O0/$(basename "${neg%.hs}")."{hi,o,dyn_o,gbc}
    exit 1
  elif ! grep -q "$expect" <<<"$out"; then
    echo "FAIL $(basename "$neg"): wrong diagnostic, expected $expect"
    echo "$out"
    exit 1
  else
    echo "PASS $(basename "$neg"): rejected with $expect"
  fi
}

# ---------------------------------------------------------------------------
# Wave 2 check functions (depend on ohs-link/DepLink{Up,Down}.ohs from Wave 1)
# ---------------------------------------------------------------------------

check_ohs_pin() {
  local pin_checked swap_out abi_down valonly_out pin_top
  echo "=== named .ohs ABI stability (reordering, opaque edits, SlotVal vs SlotEq, 3-module chain) ==="
  mkdir -p "$build_dir/ohs-pin/src-abi" "$build_dir/ohs-pin/src-trans" "$build_dir/ohs-pin/src-val" "$build_dir/ohs-pin/src-swap1" "$build_dir/ohs-pin/src-swap2"
  # 1. A checked copy of DepLinkUp preserves all named tables and ABI hashes.
  "$build_dir/dhcore-check" --no-eval --write-checked "$build_dir/ohs-pin/DepLinkUp.checked.ohs" \
    "$build_dir/ohs-link/DepLinkUp.ohs" >/dev/null
  pin_checked=$("$build_dir/dhcore-check" --no-eval --dep "$build_dir/ohs-pin/DepLinkUp.checked.ohs" \
    "$build_dir/ohs-link/DepLinkDown.ohs") || { echo "$pin_checked"; exit 1; }
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$pin_checked" || {
    echo "$pin_checked"; echo "FAIL DepLinkDown.ohs with a checked upstream"; exit 1;
  }
  # 2. Reordering/swapping two upstream bindings of the same type succeeds without re-exporting downstream.
  cat >"$build_dir/ohs-pin/src-swap1/AbiSwapUp.hs" <<'EOF'
{-# LANGUAGE DependentTypes #-}
module AbiSwapUp (Nat (..), a, b) where
data Nat = Z | S Nat
a :: Nat
a = Z
b :: Nat
b = S Z
EOF
  cat >"$build_dir/ohs-pin/src-swap2/AbiSwapUp.hs" <<'EOF'
{-# LANGUAGE DependentTypes #-}
module AbiSwapUp (Nat (..), a, b) where
data Nat = Z | S Nat
b :: Nat
b = S Z
a :: Nat
a = Z
EOF
  cat >"$build_dir/ohs-pin/src-swap1/AbiSwapDown.hs" <<'EOF'
{-# LANGUAGE DependentTypes #-}
module AbiSwapDown (c) where
import AbiSwapUp (Nat (..), b)
c :: Nat
c = S b
EOF
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/ohs-pin/swap1-out" 0 \
    "$build_dir/ohs-pin/src-swap1/AbiSwapUp.hs" "$build_dir/ohs-pin/AbiSwapUp1.ohs"
  "$build_dir/dhcore-export" --dep "$build_dir/ohs-pin/AbiSwapUp1.ohs" -I "$build_dir/ohs-pin/src-swap1" \
    "$ohs_libdir" "$build_dir/ohs-pin/swap1-out" 0 \
    "$build_dir/ohs-pin/src-swap1/AbiSwapDown.hs" "$build_dir/ohs-pin/AbiSwapDown.ohs"
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/ohs-pin/swap2-out" 0 \
    "$build_dir/ohs-pin/src-swap2/AbiSwapUp.hs" "$build_dir/ohs-pin/AbiSwapUp2.ohs"
  swap_out=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-pin/AbiSwapUp2.ohs" \
    "$build_dir/ohs-pin/AbiSwapDown.ohs" plain) || { echo "$swap_out"; exit 1; }
  grep -q '^1 checked, 0 failed, 0 outside the subset' <<<"$swap_out" &&
    grep -Eq 'c = ECon Zero \(Succ Zero\) \[\] \[TagTm\] \[\] \[\] \[ECon Zero \(Succ Zero\) \[\] \[TagTm\] \[\] \[\] \[ECon Zero Zero \[\] \[\] \[\] \[\] \[\]\]\]' <<<"$swap_out" || {
    echo "$swap_out"; echo "FAIL AbiSwapDown.c must still evaluate to S (S Z) after swapping AbiSwapUp.a and AbiSwapUp.b"; exit 1;
  }
  # 3. Adding an unrelated datatype + binding and editing an opaque (OhsVerified) body in DepLinkUp
  #    succeeds without re-exporting DepLinkDown.ohs.
  sed -e 's/^    plusZeroR,$/    plusZeroR, Extra (..), extraVal,/' \
      -e 's/^idNat n = n$/idNat Z = Z\nidNat (S n) = S n/' \
    "$ROOT/importer/examples/DepLinkUp.hs" >"$build_dir/ohs-pin/src-abi/DepLinkUp.hs"
  cat >>"$build_dir/ohs-pin/src-abi/DepLinkUp.hs" <<'EOF'

data Extra = ExtraA | ExtraB

extraVal :: Extra
extraVal = ExtraA
EOF
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/ohs-pin/abi-out" 0 \
    "$build_dir/ohs-pin/src-abi/DepLinkUp.hs" "$build_dir/ohs-pin/DepLinkUp.abi.ohs"
  abi_down=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-pin/DepLinkUp.abi.ohs" \
    "$build_dir/ohs-link/DepLinkDown.ohs" both) || { echo "$abi_down"; exit 1; }
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$abi_down" &&
    grep -q '^9 changed bindings rejected, 0 accepted,' <<<"$abi_down" &&
    grep -Eq 'evalCrossModule = ECon .* Zero \[\] \[\] \[\] \[\] \[\]' <<<"$abi_down" || {
    echo "$abi_down"; echo "FAIL DepLinkDown.ohs must stay ABI-compatible across unrelated additions and opaque body edit"; exit 1;
  }
  # 4. Editing transparent DepLinkUp.plus fails SlotEq consumer (DepLinkDown) with ABI hash mismatch,
  #    but succeeds for a SlotVal-only consumer (DepValOnly) without re-exporting!
  cat >"$build_dir/ohs-pin/src-val/DepValOnly.hs" <<'EOF'
{-# LANGUAGE DependentTypes #-}
module DepValOnly (addOne, addOneZero) where
import DepLinkUp (Nat (..), plus)
addOne :: Nat -> Nat
addOne n = plus (S Z) n
addOneZero :: Nat
addOneZero = addOne Z
EOF
  "$build_dir/dhcore-export" --dep "$build_dir/ohs-link/DepLinkUp.ohs" -I "$ROOT/importer/examples" \
    "$ohs_libdir" "$build_dir/ohs-pin/val-out" 0 \
    "$build_dir/ohs-pin/src-val/DepValOnly.hs" "$build_dir/ohs-pin/DepValOnly.ohs"
  cat >"$build_dir/ohs-pin/src-trans/DepLinkUp.hs" <<'EOF'
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}
module DepLinkUp (
    Nat (..),
    Vec (..),
    Tag (..),
    plus (..),
    idNat,
    headV,
    tailV,
    replicateV,
    appendV,
    tag,
    retag,
    plusZeroR,
) where
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))
data Nat = Z | S Nat
plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S Z) m = S m
plus (S (S n)) m = S (S (plus n m))
idNat :: Nat -> Nat
idNat n = n
data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)
headV :: Vec a (S n) -> a
headV (VCons x _) = x
tailV :: Vec a (S n) -> Vec a n
tailV (VCons _ xs) = xs
replicateV :: forall a. foreach (n :: Nat) -> a -> Vec a n
replicateV Z _ = VNil
replicateV (S m) x = VCons x (replicateV m x)
appendV :: Vec a n -> Vec a m -> Vec a (plus n m)
appendV VNil ys = ys
appendV (VCons x VNil) ys = VCons x ys
appendV (VCons x (VCons y xs)) ys = VCons x (VCons y (appendV xs ys))
data Tag (n :: Nat) = MkTag Bool
tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False
retag :: forall (n :: Nat). Tag n -> Bool
retag (MkTag b) = b
plusZeroR :: foreach (n :: Nat) -> plus n Z :~: n
plusZeroR Z = Refl
plusZeroR (S Z) = Refl
plusZeroR (S (S m)) = case plusZeroR m of
    Refl -> Refl
EOF
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/ohs-pin/trans-out" 0 \
    "$build_dir/ohs-pin/src-trans/DepLinkUp.hs" "$build_dir/ohs-pin/DepLinkUp.trans.ohs"
  expect_ohs_reject "$build_dir/ohs-pin/stale-down.log" 'ABI hash mismatch' \
    "$build_dir/dhcore-check" --no-eval --dep "$build_dir/ohs-pin/DepLinkUp.trans.ohs" \
    "$build_dir/ohs-link/DepLinkDown.ohs"
  valonly_out=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-pin/DepLinkUp.trans.ohs" \
    "$build_dir/ohs-pin/DepValOnly.ohs" both) || { echo "$valonly_out"; exit 1; }
  grep -q '^2 checked, 0 failed, 0 outside the subset' <<<"$valonly_out" || {
    echo "$valonly_out"; echo "FAIL DepValOnly.ohs (SlotVal-only) must stay ABI-compatible after transparent body edit"; exit 1;
  }
  # 5. The 3-module chain DepLinkUp -> DepLinkDown -> DepLinkTop (DepLinkTop.ohs
  #    is exported in Wave 0 so ohs-pin, ohs-bundle, and comb-check run in parallel).
  pin_top=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-link/DepLinkUp.ohs" --dep "$build_dir/ohs-link/DepLinkDown.ohs" \
    "$build_dir/ohs-pin/DepLinkTop.ohs" both) || { echo "$pin_top"; exit 1; }
  grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$pin_top" &&
    grep -q '^1 changed bindings rejected, 0 accepted,' <<<"$pin_top" &&
    grep -Eq 'topEval = ECon .* Zero \[\] \[\] \[\] \[\] \[\]' <<<"$pin_top" || {
    echo "$pin_top"; echo "FAIL 3-module chain DepLinkTop.hs"; exit 1;
  }
  expect_ohs_reject "$build_dir/ohs-pin/missing-up.log" 'missing imported .ohs dependency: DepLinkUp' \
    "$build_dir/dhcore-check" --no-eval --dep "$build_dir/ohs-link/DepLinkDown.ohs" \
    "$build_dir/ohs-pin/DepLinkTop.ohs"
  expect_ohs_reject "$build_dir/ohs-pin/stale-top.log" 'ABI hash mismatch' \
    "$build_dir/dhcore-check" --no-eval --dep "$build_dir/ohs-pin/DepLinkUp.trans.ohs" \
    --dep "$build_dir/ohs-link/DepLinkDown.ohs" "$build_dir/ohs-pin/DepLinkTop.ohs"
  expect_ohs_reject "$build_dir/ohs-pin/stale-export.log" 'ABI hash mismatch' \
    "$build_dir/dhcore-export" --dep "$build_dir/ohs-pin/DepLinkUp.trans.ohs" --dep "$build_dir/ohs-link/DepLinkDown.ohs" \
    "$ohs_libdir" "$build_dir/ohs-pin/o0-out" 0 \
    "$ROOT/importer/examples/DepLinkTop.hs" "$build_dir/ohs-pin/stale.ohs"
  echo "PASS named .ohs ABI stability: swap, unrelated add, opaque edit, transparent SlotEq vs SlotVal, checked upstream, 3-module chain"
}

check_ohs_guard_and_import_dep() {
  local stale_out guard_out import_down recheck_down stale_import
  echo "=== stale --dep artifacts and upstream unfoldings (upstream source newer than its .ohs) ==="
  mkdir -p "$build_dir/ohs-guard/src" "$build_dir/ohs-guard/src-b"
  sed 's/^    plusZeroR,$/    plusZeroR, double (..),/' "$ROOT/importer/examples/DepLinkUp.hs" \
    >"$build_dir/ohs-guard/src/DepLinkUp.hs"
  cat >>"$build_dir/ohs-guard/src/DepLinkUp.hs" <<'EOF'

double :: Nat -> Nat
double Z = Z
double (S n) = S (S (double n))
EOF
  grep -q 'double (..),$' "$build_dir/ohs-guard/src/DepLinkUp.hs" || {
    echo "FAIL could not add double to the copy of DepLinkUp"; exit 1;
  }
  if stale_out=$("$build_dir/dhcore-export" --dep "$build_dir/ohs-link/DepLinkUp.ohs" -I "$build_dir/ohs-guard/src" \
    "$ohs_libdir" "$build_dir/ohs-guard/o0-out" 0 \
    "$ROOT/importer/examples/DepLinkStale.hs" "$build_dir/ohs-guard/DepLinkStale-stale.ohs" 2>&1); then
    echo "$stale_out"; echo "FAIL dhcore-export accepted a --dep artifact without a row for double"; exit 1;
  fi
  grep -q '^stale --dep artifact for DepLinkUp: no row for the exported Ids double$' <<<"$stale_out" || {
    echo "$stale_out"; echo "FAIL dhcore-export must name double as an exported Id without a row"; exit 1;
  }
  echo "PASS stale --dep artifacts: an exported Id without a row stops the export"
  sed 's/^double :: Nat -> Nat$/double :: Nat -> Bool/; s/^double Z = Z$/double Z = True/; s/^double (S n) = S (S (double n))$/double (S n) = double n/' \
    "$build_dir/ohs-guard/src/DepLinkUp.hs" >"$build_dir/ohs-guard/src-b/DepLinkUp.hs"
  grep -q '^double :: Nat -> Bool$' "$build_dir/ohs-guard/src-b/DepLinkUp.hs" || {
    echo "FAIL could not change the type of double in the second copy of DepLinkUp"; exit 1;
  }
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/ohs-guard/b-out" 0 \
    "$build_dir/ohs-guard/src-b/DepLinkUp.hs" "$build_dir/ohs-guard/DepLinkUp-b.ohs"
  "$build_dir/dhcore-export" --dep "$build_dir/ohs-guard/DepLinkUp-b.ohs" -I "$build_dir/ohs-guard/src" \
    "$ohs_libdir" "$build_dir/ohs-guard/o0-out" 0 \
    "$ROOT/importer/examples/DepLinkStale.hs" "$build_dir/ohs-guard/DepLinkStale.ohs"
  guard_out=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-guard/DepLinkUp-b.ohs" \
    "$build_dir/ohs-guard/DepLinkStale.ohs" both) || { echo "$guard_out"; exit 1; }
  grep -q '^0 checked, 0 failed, 3 outside the subset' <<<"$guard_out" &&
    [ "$(grep -c '^SKIP .*: free or imported variable: double$' <<<"$guard_out")" -eq 3 ] || {
    echo "$guard_out"; echo "FAIL DepLinkStale.ohs: a use of double must not copy its .hi unfolding"; exit 1;
  }
  echo "PASS upstream unfoldings: each use of double, whose row in DepLinkUp-b.ohs has another type, is outside the subset"

  echo "=== dhcore-import-dep --dep ==="
  mkdir -p "$build_dir/ohs-import-dep"
  import_down=$("$build_dir/dhcore-import-dep" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    --emit-ohs "$build_dir/ohs-import-dep/DepLinkDown.import.ohs" \
    "$ohs_libdir" "$build_dir/ohs-import-dep/import-out" 0 "$ROOT/importer/examples/DepLinkDown.hs" both) || {
    echo "$import_down"; exit 1;
  }
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$import_down" &&
    grep -q '^9 changed bindings rejected, 0 accepted,' <<<"$import_down" &&
    grep -Eq 'evalCrossModule = ECon .* Zero \[\] \[\] \[\] \[\] \[\]' <<<"$import_down" || {
    echo "$import_down"; echo "FAIL dhcore-import-dep --dep DepLinkUp.ohs on DepLinkDown.hs"; exit 1;
  }
  recheck_down=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    "$build_dir/ohs-import-dep/DepLinkDown.import.ohs" plain) || { echo "$recheck_down"; exit 1; }
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$recheck_down" || {
    echo "$recheck_down"; echo "FAIL dhcore-check --dep on the .ohs of dhcore-import-dep"; exit 1;
  }
  if stale_import=$("$build_dir/dhcore-import-dep" --dep "$build_dir/ohs-link/DepLinkUp.ohs" -I "$build_dir/ohs-guard/src" \
    "$ohs_libdir" "$build_dir/ohs-guard/import-out" 0 "$ROOT/importer/examples/DepLinkStale.hs" 2>&1); then
    echo "$stale_import"; echo "FAIL dhcore-import-dep accepted a --dep artifact without a row for double"; exit 1;
  fi
  grep -q '^stale --dep artifact for DepLinkUp: no row for the exported Ids double$' <<<"$stale_import" || {
    echo "$stale_import"; echo "FAIL dhcore-import-dep must name double as an exported Id without a row"; exit 1;
  }
  echo "PASS dhcore-import-dep --dep: DepLinkDown checks against DepLinkUp.ohs, its .ohs checks, and a stale artifact stops it"
}

check_ohs_group() {
  local group_out
  echo "=== a --dep group whose member types mention an upstream transparent row ==="
  mkdir -p "$build_dir/ohs-group"
  "$build_dir/dhcore-export" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    "$ohs_libdir" "$build_dir/ohs-group/o0-out" 0 \
    "$ROOT/importer/examples/DepLinkGroup.hs" "$build_dir/ohs-group/DepLinkGroup.ohs"
  group_out=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    "$build_dir/ohs-group/DepLinkGroup.ohs" both) || { echo "$group_out"; exit 1; }
  grep -q '^8 checked, 0 failed, 3 outside the subset' <<<"$group_out" &&
    grep -q '^7 changed bindings rejected, 0 accepted' <<<"$group_out" &&
    grep -q '^OK   afterE ' <<<"$group_out" || {
    echo "$group_out"; echo "FAIL DepLinkGroup.ohs: halfPlus, two groups, their members and afterE must check"; exit 1;
  }
  echo "PASS --dep groups over a transparent upstream row: pingV+pongV and pingH+pongH check, and afterE checks after pingE+pongE"
}

# ---------------------------------------------------------------------------
# Wave 3 check functions (depend on Wave 1 + ohs-pin/DepLinkTop.ohs from Wave 2)
# ---------------------------------------------------------------------------

check_comb() {
  local comb_tag_eval comb_link_eval comb_ver_v84 comb_ver_tag
  local comb_ver_false_halt comb_ver_false_tot comb_ver_true_halt comb_ver_true_tot comb_ver_bits
  local comb_lf_tag comb_lf_deep comb_auto_tier comb_auto_size
  local comb_syst_iszero comb_syst_tagtwo comb_syst_twiceone comb_syst_deep comb_syst_deeptwo
  local comb_zeta_id comb_kappa_id comb_rho_id
  local comb_sup_deep_eval comb_sup_head_eval comb_sup_lf_head comb_sup_lf_deep
  local base_blc_deep sup_blc_deep base_iota_head sup_iota_head
  local mhs_false mhs_true mhs_tag
  echo "=== MicroHs combinator and Iota compilation (GHC-free) ==="
  mkdir -p "$build_dir/comb-check"
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/comb-check/deptag-out" 0 \
    "$ROOT/importer/examples/DepTag.hs" "$build_dir/comb-check/DepTag.ohs"
  "$build_dir/test-comb" --ohs "$build_dir/comb-check/DepTag.ohs" deepTwo
  local tier_batch_ohs="$build_dir/comb-check/DepLinearTierBatch.ohs"
  local tier_batch_report="$build_dir/comb-check/tier-batch.txt"
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/comb-check/linear-tier-batch-out" 0 \
    "$ROOT/importer/examples/DepLinearTierBatch.hs" "$tier_batch_ohs"
  "$build_dir/dhcore-comb" --verified --cert=auto-tier --entry caller "$tier_batch_ohs" >"$tier_batch_report"
  grep -Fxq 'checked tier batch: apply caller to worker' "$tier_batch_report"
  grep -Eq '^  worker: CTierBCK, [1-9][0-9]* bits, [01]+$' "$tier_batch_report"
  grep -Eq '^  caller: CTierBCI, [1-9][0-9]* bits, [01]+$' "$tier_batch_report"
  grep -Fxq '  One port: caller parameter 1 -> worker parameter 3' "$tier_batch_report"
  "$build_dir/dhcore-comb" --verified --cert=auto-tier --entry entry "$tier_batch_ohs" >"$tier_batch_report"
  grep -Fxq 'checked tier batch: root group 4' "$tier_batch_report"
  grep -Fxq '  One port: group 2 parameter 1 -> group 1 parameter 3' "$tier_batch_report"
  grep -Fxq '  One port: group 3 parameter 1 -> group 2 parameter 1' "$tier_batch_report"
  grep -Fxq '  One port: group 4 parameter 1 -> group 3 parameter 1' "$tier_batch_report"
  "$build_dir/dhcore-comb" --verified --cert=auto-tier --entry allTiers "$tier_batch_ohs" >"$tier_batch_report"
  grep -Fxq 'checked tier batch: root group 4' "$tier_batch_report"
  grep -Eq '^  group 1: CTierBCK, [1-9][0-9]* bits, [01]+$' "$tier_batch_report"
  grep -Eq '^  group 2: CTierBCI, [1-9][0-9]* bits, [01]+$' "$tier_batch_report"
  grep -Eq '^  group 3: CTierBCIW, [1-9][0-9]* bits, [01]+$' "$tier_batch_report"
  grep -Eq '^  group 4: CTierSK, [1-9][0-9]* bits, [01]+$' "$tier_batch_report"
  diff -u <(cat <<'EOF'
  One port: group 2 parameter 1 -> group 1 parameter 3
  Invocation 1:
  One port: group 3 parameter 1 -> group 2 parameter 1
  Invocation 2:
  One port: group 3 parameter 2 -> group 2 parameter 1
  Invocation 1:
  One port: group 4 parameter 2 -> group 3 parameter 1
  One port: group 4 parameter 3 -> group 3 parameter 2
  One port: group 4 parameter 4 -> group 3 parameter 3
  Invocation 2:
  One port: group 4 parameter 5 -> group 3 parameter 1
  One port: group 4 parameter 6 -> group 3 parameter 2
  One port: group 4 parameter 7 -> group 3 parameter 3
EOF
  ) <(grep -E '^  (Invocation|One port):? ' "$tier_batch_report")
  local tier_eta_dir="$build_dir/comb-check/tier-batch-default-eta"
  mkdir -p "$tier_eta_dir"
  sed 's/ -fno-do-eta-reduction//' "$ROOT/importer/examples/DepLinearTierBatch.hs" >"$tier_eta_dir/DepLinearTierBatch.hs"
  "$build_dir/dhcore-export" "$ohs_libdir" "$tier_eta_dir" 0 \
    "$tier_eta_dir/DepLinearTierBatch.hs" "$tier_eta_dir/DepLinearTierBatch.ohs"
  "$build_dir/dhcore-comb" --verified --cert=auto-tier --entry entry "$tier_eta_dir/DepLinearTierBatch.ohs" \
    >"$tier_eta_dir/entry.txt" 2>"$tier_eta_dir/entry.err"
  grep -Fxq 'checked tier batch unavailable: expected an ordinary One caller of a previous opaque worker' "$tier_eta_dir/entry.err"
  echo "PASS checked mixed tier batch through DepLinearTierBatch.caller, .entry, and .allTiers"
  comb_tag_eval=$("$build_dir/dhcore-comb" --entry deepTwo --format eval "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_tag_eval"; exit 1; }
  grep -q 'status:    AGREE' <<<"$comb_tag_eval" || {
    echo "$comb_tag_eval"; echo "FAIL dhcore-comb eval DepTag.deepTwo"; exit 1;
  }
  comb_link_eval=$("$build_dir/dhcore-comb" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    --entry evalCrossModule --format eval "$build_dir/ohs-link/DepLinkDown.ohs") || { echo "$comb_link_eval"; exit 1; }
  grep -q 'status:    AGREE' <<<"$comb_link_eval" || {
    echo "$comb_link_eval"; echo "FAIL dhcore-comb multi-module DepLinkDown.evalCrossModule"; exit 1;
  }
  if "$build_dir/dhcore-comb" --format eval "$build_dir/ohs-check/tampered.ohs" >"$build_dir/comb-check/tampered.log" 2>&1; then
    cat "$build_dir/comb-check/tampered.log"
    echo "FAIL dhcore-comb accepted tampered .ohs"
    exit 1
  fi
  comb_ver_v84=$("$build_dir/dhcore-comb" --verified --entry deepTwo --format comb "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_ver_v84"; exit 1; }
  grep -q '^v8\.4$' <<<"$comb_ver_v84" || {
    echo "$comb_ver_v84"; echo "FAIL dhcore-comb --verified --format comb DepTag.deepTwo"; exit 1;
  }
  "$build_dir/dhcore-comb" --verified --entry deepTwo --format comb-print \
    -o "$build_dir/comb-check/deepTwo.verified.comb" "$build_dir/comb-check/DepTag.ohs"
  grep -q 'IO\.print ' "$build_dir/comb-check/deepTwo.verified.comb" || {
    cat "$build_dir/comb-check/deepTwo.verified.comb"; echo "FAIL dhcore-comb --verified --format comb-print DepTag.deepTwo"; exit 1;
  }
  comb_ver_tag=$("$build_dir/dhcore-comb" --verified --entry deepTwo --format eval "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_ver_tag"; exit 1; }
  grep -q 'pipeline:  verified (DHCore.Dep.Comb)' <<<"$comb_ver_tag" &&
    grep -q 'status:    AGREE' <<<"$comb_ver_tag" || {
    echo "$comb_ver_tag"; echo "FAIL dhcore-comb --verified eval DepTag.deepTwo"; exit 1;
  }
  comb_ver_false_halt=$("$build_dir/dhcore-comb" --verified --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    --entry evalCrossModule --format eval --wrap halt "$build_dir/ohs-link/DepLinkDown.ohs") || { echo "$comb_ver_false_halt"; exit 1; }
  grep -q 'pipeline:  verified (DHCore.Dep.Comb)' <<<"$comb_ver_false_halt" &&
    grep -q 'iotaWrap:  halt -> diverged as expected' <<<"$comb_ver_false_halt" &&
    grep -q 'status:    AGREE' <<<"$comb_ver_false_halt" || {
    echo "$comb_ver_false_halt"; echo "FAIL dhcore-comb --verified --wrap halt DepLinkDown.evalCrossModule"; exit 1;
  }
  comb_ver_false_tot=$("$build_dir/dhcore-comb" --verified --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    --entry evalCrossModule --format eval --wrap total "$build_dir/ohs-link/DepLinkDown.ohs") || { echo "$comb_ver_false_tot"; exit 1; }
  grep -q 'iotaWrap:  total -> K ' <<<"$comb_ver_false_tot" &&
    grep -q 'status:    AGREE' <<<"$comb_ver_false_tot" || {
    echo "$comb_ver_false_tot"; echo "FAIL dhcore-comb --verified --wrap total DepLinkDown.evalCrossModule"; exit 1;
  }
  comb_ver_true_halt=$("$build_dir/dhcore-comb" --verified --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    --dep "$build_dir/ohs-link/DepLinkDown.ohs" --entry topBoxHead --format eval --wrap halt \
    "$build_dir/ohs-pin/DepLinkTop.ohs") || { echo "$comb_ver_true_halt"; exit 1; }
  grep -q 'iotaWrap:  halt -> ι ' <<<"$comb_ver_true_halt" &&
    grep -q 'status:    AGREE' <<<"$comb_ver_true_halt" || {
    echo "$comb_ver_true_halt"; echo "FAIL dhcore-comb --verified --wrap halt DepLinkTop.topBoxHead"; exit 1;
  }
  comb_ver_true_tot=$("$build_dir/dhcore-comb" --verified --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    --dep "$build_dir/ohs-link/DepLinkDown.ohs" --entry topBoxHead --format eval --wrap total \
    "$build_dir/ohs-pin/DepLinkTop.ohs") || { echo "$comb_ver_true_tot"; exit 1; }
  grep -q 'iotaWrap:  total -> ι ' <<<"$comb_ver_true_tot" &&
    grep -q 'status:    AGREE' <<<"$comb_ver_true_tot" || {
    echo "$comb_ver_true_tot"; echo "FAIL dhcore-comb --verified --wrap total DepLinkTop.topBoxHead"; exit 1;
  }
  comb_ver_bits=$("$build_dir/dhcore-comb" --verified --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
    --dep "$build_dir/ohs-link/DepLinkDown.ohs" --entry topBoxHead --format iota --wrap halt \
    "$build_dir/ohs-pin/DepLinkTop.ohs") || { echo "$comb_ver_bits"; exit 1; }
  grep -Eq '^[01]+$' <<<"$comb_ver_bits" || {
    echo "$comb_ver_bits"; echo "FAIL dhcore-comb --verified --format iota --wrap halt bit-code"; exit 1;
  }
  if "$build_dir/dhcore-comb" --verified --entry caller --format comb \
    "$build_dir/ohs-assump/OpaqueDependency.ohs" >"$build_dir/comb-check/assumed.log" 2>&1; then
    cat "$build_dir/comb-check/assumed.log"
    echo "FAIL dhcore-comb --verified accepted assumed .ohs environment"
    exit 1
  fi
  grep -q 'assumption-free' "$build_dir/comb-check/assumed.log" || {
    cat "$build_dir/comb-check/assumed.log"
    echo "FAIL dhcore-comb --verified gave unexpected error on assumed .ohs"
    exit 1
  }
  comb_lf_tag=$("$build_dir/dhcore-comb" --cert=lf --entry tag "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_lf_tag"; exit 1; }
  grep -q 'checkLFDag: True' <<<"$comb_lf_tag" &&
    grep -q 'roundtrip: True' <<<"$comb_lf_tag" &&
    grep -q 'reflected: OK' <<<"$comb_lf_tag" &&
    grep -q 'axioms:    logical (EFix-free)' <<<"$comb_lf_tag" || {
    echo "$comb_lf_tag"; echo "FAIL dhcore-comb --cert=lf DepTag.tag"; exit 1
  }
  comb_lf_deep=$("$build_dir/dhcore-comb" --cert=lf --entry deepTwo "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_lf_deep"; exit 1; }
  grep -q 'checkLFDag: True' <<<"$comb_lf_deep" &&
    grep -q 'reflected: OK' <<<"$comb_lf_deep" &&
    grep -q 'axioms:    programmatic (EFix)' <<<"$comb_lf_deep" || {
    echo "$comb_lf_deep"; echo "FAIL dhcore-comb --cert=lf DepTag.deepTwo"; exit 1
  }
  comb_auto_tier=$("$build_dir/dhcore-comb" --cert=auto-tier --entry tag "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_auto_tier"; exit 1; }
  grep -q 'cert-mode: auto-tier' <<<"$comb_auto_tier" &&
    grep -q 'selected:' <<<"$comb_auto_tier" || {
    echo "$comb_auto_tier"; echo "FAIL dhcore-comb --cert=auto-tier DepTag.tag"; exit 1
  }
  comb_auto_size=$("$build_dir/dhcore-comb" --cert=auto-size --entry tag "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_auto_size"; exit 1; }
  grep -q 'cert-mode: auto-size' <<<"$comb_auto_size" &&
    grep -q 'selected:' <<<"$comb_auto_size" || {
    echo "$comb_auto_size"; echo "FAIL dhcore-comb --cert=auto-size DepTag.tag"; exit 1
  }
  if "$build_dir/dhcore-comb" --cert=lf --format bin --entry tag "$build_dir/comb-check/DepTag.ohs" >"$build_dir/comb-check/lf-bin.log" 2>&1; then
    cat "$build_dir/comb-check/lf-bin.log"
    echo "FAIL dhcore-comb --cert=lf --format bin unexpectedly succeeded"
    exit 1
  fi
  comb_syst_iszero=$("$build_dir/dhcore-comb" --cert=system-t --entry isZero "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_syst_iszero"; exit 1; }
  grep -q 'DHCore\.Dep\.Hilbert\.SystemTCompile' <<<"$comb_syst_iszero" &&
    grep -q 'mode:      logical (EFix-free)' <<<"$comb_syst_iszero" &&
    grep -q 'evalSysT:  function (typed SN via HasSysT)' <<<"$comb_syst_iszero" || {
    echo "$comb_syst_iszero"; echo "FAIL dhcore-comb --cert=system-t DepTag.isZero"; exit 1
  }
  comb_syst_tagtwo=$("$build_dir/dhcore-comb" --cert=system-t --entry tagTwo "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_syst_tagtwo"; exit 1; }
  grep -q 'mode:      logical (EFix-free)' <<<"$comb_syst_tagtwo" &&
    grep -q 'evalSysT:  0 (evalSysT == sysTNormalizes HaltsNat' <<<"$comb_syst_tagtwo" &&
    grep -q 'embedSystemTtoIota' <<<"$comb_syst_tagtwo" || {
    echo "$comb_syst_tagtwo"; echo "FAIL dhcore-comb --cert=system-t DepTag.tagTwo"; exit 1
  }
  comb_syst_twiceone=$("$build_dir/dhcore-comb" --cert=system-t --entry twiceOne "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_syst_twiceone"; exit 1; }
  grep -q 'mode:      logical (EFix-free)' <<<"$comb_syst_twiceone" &&
    grep -q 'evalSysT:  0 (evalSysT == sysTNormalizes HaltsNat' <<<"$comb_syst_twiceone" || {
    echo "$comb_syst_twiceone"; echo "FAIL dhcore-comb --cert=system-t DepTag.twiceOne"; exit 1
  }
  comb_syst_deep=$("$build_dir/dhcore-comb" --cert=system-t --entry deep "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_syst_deep"; exit 1; }
  grep -q 'mode:      primrec (Nat TRec)' <<<"$comb_syst_deep" &&
    grep -q 'evalSysT:  function (typed SN via HasSysT)' <<<"$comb_syst_deep" || {
    echo "$comb_syst_deep"; echo "FAIL dhcore-comb --cert=system-t DepTag.deep"; exit 1
  }
  comb_syst_deeptwo=$("$build_dir/dhcore-comb" --cert=system-t --entry deepTwo "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_syst_deeptwo"; exit 1; }
  grep -q 'mode:      primrec (Nat TRec)' <<<"$comb_syst_deeptwo" &&
    grep -q 'evalSysT:  1 (evalSysT == sysTNormalizes HaltsNat' <<<"$comb_syst_deeptwo" &&
    grep -q 'embedSystemTtoIota' <<<"$comb_syst_deeptwo" || {
    echo "$comb_syst_deeptwo"; echo "FAIL dhcore-comb --cert=system-t DepTag.deepTwo"; exit 1
  }
  if "$build_dir/dhcore-comb" --cert=system-t --entry appendV "$build_dir/ohs-link/DepLinkUp.ohs" >"$build_dir/comb-check/syst-appendv.log" 2>&1; then
    cat "$build_dir/comb-check/syst-appendv.log"
    echo "FAIL dhcore-comb --cert=system-t accepted out-of-fragment DepLinkUp.appendV"
    exit 1
  fi
  if "$build_dir/dhcore-comb" --cert=system-t --entry caller "$build_dir/ohs-assump/OpaqueDependency.ohs" >"$build_dir/comb-check/syst-assumed.log" 2>&1; then
    cat "$build_dir/comb-check/syst-assumed.log"
    echo "FAIL dhcore-comb --cert=system-t accepted assumed OpaqueDependency.ohs"
    exit 1
  fi
  grep -q 'assumption-free' "$build_dir/comb-check/syst-assumed.log" || {
    cat "$build_dir/comb-check/syst-assumed.log"
    echo "FAIL dhcore-comb --cert=system-t gave unexpected error on assumed .ohs"
    exit 1
  }
  if "$build_dir/dhcore-comb" --cert=system-t --format bin --entry tag "$build_dir/comb-check/DepTag.ohs" >"$build_dir/comb-check/syst-bin.log" 2>&1; then
    cat "$build_dir/comb-check/syst-bin.log"
    echo "FAIL dhcore-comb --cert=system-t --format bin unexpectedly succeeded"
    exit 1
  fi
  comb_zeta_id=$("$build_dir/dhcore-comb" --cert=zeta --entry idNat "$build_dir/ohs-link/DepLinkUp.ohs") || { echo "$comb_zeta_id"; exit 1; }
  comb_kappa_id=$("$build_dir/dhcore-comb" --cert=kappa --entry idNat "$build_dir/ohs-link/DepLinkUp.ohs") || { echo "$comb_kappa_id"; exit 1; }
  comb_rho_id=$("$build_dir/dhcore-comb" --cert=rho --entry idNat "$build_dir/ohs-link/DepLinkUp.ohs") || { echo "$comb_rho_id"; exit 1; }
  grep -Eq '^[01]+$' <<<"$comb_zeta_id" &&
    grep -Eq '^[01]+$' <<<"$comb_kappa_id" &&
    grep -Eq '^[01]+$' <<<"$comb_rho_id" || {
    echo "FAIL dhcore-comb --cert=zeta|kappa|rho DepLinkUp.idNat"; exit 1
  }
  if "$build_dir/dhcore-comb" --cert=zeta --entry deepTwo "$build_dir/comb-check/DepTag.ohs" >"$build_dir/comb-check/zeta-deep.log" 2>&1; then
    cat "$build_dir/comb-check/zeta-deep.log"
    echo "FAIL dhcore-comb --cert=zeta accepted recursive DepTag.deepTwo"
    exit 1
  fi
  if "$build_dir/dhcore-comb" --cert=kappa --entry deepTwo "$build_dir/comb-check/DepTag.ohs" >"$build_dir/comb-check/kappa-deep.log" 2>&1; then
    cat "$build_dir/comb-check/kappa-deep.log"
    echo "FAIL dhcore-comb --cert=kappa accepted recursive DepTag.deepTwo"
    exit 1
  fi
  comb_sup_deep_eval=$("$build_dir/dhcore-comb" --verified --superopt --cert=blc-opt --format eval \
    --entry deepTwo "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_sup_deep_eval"; exit 1; }
  grep -q 'pipeline:  verified+superopt (DHCore\.Dep\.Superopt)' <<<"$comb_sup_deep_eval" &&
    grep -q 'blcSuper:' <<<"$comb_sup_deep_eval" &&
    grep -q 'status:    AGREE' <<<"$comb_sup_deep_eval" || {
    echo "$comb_sup_deep_eval"; echo "FAIL dhcore-comb --verified --superopt --cert=blc-opt DepTag.deepTwo"; exit 1
  }
  base_blc_deep=$("$build_dir/dhcore-comb" --verified --cert=blc-opt --entry deepTwo "$build_dir/comb-check/DepTag.ohs") || { echo "$base_blc_deep"; exit 1; }
  sup_blc_deep=$("$build_dir/dhcore-comb" --verified --superopt --cert=blc-opt --entry deepTwo "$build_dir/comb-check/DepTag.ohs") || { echo "$sup_blc_deep"; exit 1; }
  if (( ${#sup_blc_deep} >= ${#base_blc_deep} )); then
    echo "FAIL --superopt BLC-opt on DepTag.deepTwo did not shrink (${#sup_blc_deep}b >= ${#base_blc_deep}b)"
    exit 1
  fi
  comb_sup_head_eval=$("$build_dir/dhcore-comb" --verified --superopt --cert=iota --format eval \
    --entry headV "$build_dir/ohs-link/DepLinkUp.ohs") || { echo "$comb_sup_head_eval"; exit 1; }
  grep -q 'pipeline:  verified+superopt (DHCore\.Dep\.Superopt)' <<<"$comb_sup_head_eval" &&
    grep -q 'status:    AGREE' <<<"$comb_sup_head_eval" || {
    echo "$comb_sup_head_eval"; echo "FAIL dhcore-comb --verified --superopt --cert=iota DepLinkUp.headV"; exit 1
  }
  base_iota_head=$("$build_dir/dhcore-comb" --verified --cert=iota --format iota --entry headV "$build_dir/ohs-link/DepLinkUp.ohs") || { echo "$base_iota_head"; exit 1; }
  sup_iota_head=$("$build_dir/dhcore-comb" --verified --superopt --cert=iota --format iota --entry headV "$build_dir/ohs-link/DepLinkUp.ohs") || { echo "$sup_iota_head"; exit 1; }
  if (( ${#sup_iota_head} >= ${#base_iota_head} )); then
    echo "FAIL --superopt Barker iota on DepLinkUp.headV did not shrink (${#sup_iota_head}b >= ${#base_iota_head}b)"
    exit 1
  fi
  comb_sup_lf_head=$("$build_dir/dhcore-comb" --superopt --cert=lf --entry headV "$build_dir/ohs-link/DepLinkUp.ohs") || { echo "$comb_sup_lf_head"; exit 1; }
  grep -q 'superopt:  enabled' <<<"$comb_sup_lf_head" &&
    grep -q 'checkLFDag: True' <<<"$comb_sup_lf_head" &&
    grep -q 'roundtrip: True' <<<"$comb_sup_lf_head" &&
    grep -q 'reflected: OK' <<<"$comb_sup_lf_head" || {
    echo "$comb_sup_lf_head"; echo "FAIL dhcore-comb --superopt --cert=lf DepLinkUp.headV"; exit 1
  }
  comb_sup_lf_deep=$("$build_dir/dhcore-comb" --superopt --cert=lf --entry deepTwo "$build_dir/comb-check/DepTag.ohs") || { echo "$comb_sup_lf_deep"; exit 1; }
  grep -q 'superopt:  enabled' <<<"$comb_sup_lf_deep" &&
    grep -q 'checkLFDag: True' <<<"$comb_sup_lf_deep" &&
    grep -q 'roundtrip: True' <<<"$comb_sup_lf_deep" &&
    grep -q 'reflected: OK' <<<"$comb_sup_lf_deep" || {
    echo "$comb_sup_lf_deep"; echo "FAIL dhcore-comb --superopt --cert=lf DepTag.deepTwo"; exit 1
  }
  if "$build_dir/dhcore-comb" --verified --superopt --entry caller --format comb \
    "$build_dir/ohs-assump/OpaqueDependency.ohs" >"$build_dir/comb-check/superopt-assumed.log" 2>&1; then
    cat "$build_dir/comb-check/superopt-assumed.log"
    echo "FAIL dhcore-comb --verified --superopt accepted assumed .ohs environment"
    exit 1
  fi
  grep -q 'assumption-free' "$build_dir/comb-check/superopt-assumed.log" || {
    cat "$build_dir/comb-check/superopt-assumed.log"
    echo "FAIL dhcore-comb --verified --superopt gave unexpected error on assumed .ohs"
    exit 1
  }
  if [[ -x "$build_dir/comb-check/mhseval" ]]; then
    "$build_dir/dhcore-comb" --verified --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
      --entry evalCrossModule --format comb-print -o "$build_dir/comb-check/evalCrossModule.verified.comb" \
      "$build_dir/ohs-link/DepLinkDown.ohs"
    "$build_dir/dhcore-comb" --verified --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
      --dep "$build_dir/ohs-link/DepLinkDown.ohs" --entry topBoxHead --format comb-print \
      -o "$build_dir/comb-check/topBoxHead.verified.comb" "$build_dir/ohs-pin/DepLinkTop.ohs"
    mhs_false=$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/comb-check/evalCrossModule.verified.comb" -RTS)
    mhs_true=$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/comb-check/topBoxHead.verified.comb" -RTS)
    mhs_tag=$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/comb-check/deepTwo.verified.comb" -RTS)
    if [[ "$mhs_false" != "K" || "$mhs_true" != "A" || "$mhs_tag" != "(U A)" ]]; then
      echo "FAIL external MicroHs eval.c mismatch: false=$mhs_false true=$mhs_true tag=$mhs_tag"
      exit 1
    fi
    echo "PASS external MicroHs eval.c validation (evalCrossModule=$mhs_false, topBoxHead=$mhs_true, deepTwo=$mhs_tag)"
  fi
  echo "PASS MicroHs combinator and Iota compilation, verified --verified/--wrap pipeline, 1-rule eval, and multi-module closure"
}

check_lfdag_boot() {
  local boot_dep_base boot_dep_math boot_dep_trans
  local boot_chk boot_bits_chk boot_auto boot_bits_auto
  local mhs_out fname want runhs
  local base_blc_sz sup_blc_sz base_comb_sz sup_comb_sz base_bits_sz sup_bits_sz
  local boot_flags=()
  echo "=== Self-bootstrapping checkLFDag (.blc / .iota / .comb + live execution + render-htree) ==="
  rm -rf "$build_dir/lfdag-boot"
  mkdir -p "$build_dir/lfdag-boot/hi" "$build_dir/lfdag-boot/deptag-out"
  boot_dep_base=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
  boot_dep_math=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
  boot_dep_trans=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}
  "$build_dir/dhcore-export" \
    -I "$boot_dep_base" -I "$boot_dep_math" -I "$boot_dep_trans" -I "$DHCORE_LIB" -I "$ROOT/src" \
    "$ohs_libdir" "$build_dir/lfdag-boot/hi" 0 \
    "$ROOT/dhcore-lib/src/Data/Logic/LF/Dag/Dependent.hs" "$build_dir/lfdag-boot/LFDagSyntax.ohs" >/dev/null
  "$build_dir/dhcore-export" \
    --dep "$build_dir/lfdag-boot/LFDagSyntax.ohs" \
    -I "$boot_dep_base" -I "$boot_dep_math" -I "$boot_dep_trans" -I "$DHCORE_LIB" -I "$ROOT/src" \
    "$ohs_libdir" "$build_dir/lfdag-boot/hi" 0 \
    "$ROOT/importer/examples/DepLFDagBoot.hs" "$build_dir/lfdag-boot/DepLFDagBoot.ohs" >/dev/null
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/lfdag-boot/deptag-out" 0 \
    "$ROOT/importer/examples/DepTag.hs" "$build_dir/lfdag-boot/DepTag.ohs" >/dev/null
  boot_chk=$("$build_dir/dhcore-check" --no-eval --show-assumptions \
    --entry checkLFDag --bundle "$build_dir/lfdag-boot/checkLFDag.bundle.ohs" \
    "$build_dir/lfdag-boot/LFDagSyntax.ohs" plain) || { echo "$boot_chk"; exit 1; }
  grep -q 'LOCAL ASSUMPTIONS checkLFDag: none' <<<"$boot_chk" &&
    grep -q ', 0 failed,' <<<"$boot_chk" &&
    "$build_dir/dhcore-check" --inspect "$build_dir/lfdag-boot/checkLFDag.bundle.ohs" | grep -q '0 assumed, 0 skipped$' || {
    echo "$boot_chk"; echo "FAIL checkLFDag.bundle.ohs must verify with 0 assumptions"; exit 1;
  }
  boot_bits_chk=$("$build_dir/dhcore-check" --no-eval --show-assumptions \
    --dep "$build_dir/lfdag-boot/LFDagSyntax.ohs" \
    --entry checkLFDagBits --bundle "$build_dir/lfdag-boot/checkLFDagBits.bundle.ohs" \
    "$build_dir/lfdag-boot/DepLFDagBoot.ohs" plain) || { echo "$boot_bits_chk"; exit 1; }
  grep -q 'LOCAL ASSUMPTIONS checkLFDagBits: none' <<<"$boot_bits_chk" &&
    grep -q ', 0 failed,' <<<"$boot_bits_chk" &&
    "$build_dir/dhcore-check" --inspect "$build_dir/lfdag-boot/checkLFDagBits.bundle.ohs" | grep -q '0 assumed, 0 skipped$' || {
    echo "$boot_bits_chk"; echo "FAIL checkLFDagBits.bundle.ohs must verify with 0 assumptions"; exit 1;
  }
  "$build_dir/dhcore-comb" --verified --cert=blc-opt --format bin --entry checkLFDag \
    -o "$build_dir/lfdag-boot/checkLFDag.blc" "$build_dir/lfdag-boot/checkLFDag.bundle.ohs"
  "$build_dir/dhcore-comb" --verified --cert=iota --format bin --entry checkLFDag \
    -o "$build_dir/lfdag-boot/checkLFDag.iota" "$build_dir/lfdag-boot/checkLFDag.bundle.ohs"
  "$build_dir/dhcore-comb" --verified --entry checkLFDag --format comb \
    -o "$build_dir/lfdag-boot/checkLFDag.comb" "$build_dir/lfdag-boot/checkLFDag.bundle.ohs"
  "$build_dir/dhcore-comb" --verified --cert=blc-opt --format bin --entry checkLFDagBits \
    -o "$build_dir/lfdag-boot/checkLFDagBits.blc" "$build_dir/lfdag-boot/checkLFDagBits.bundle.ohs"
  "$build_dir/dhcore-comb" --verified --cert=iota --format bin --entry checkLFDagBits \
    -o "$build_dir/lfdag-boot/checkLFDagBits.iota" "$build_dir/lfdag-boot/checkLFDagBits.bundle.ohs"
  "$build_dir/dhcore-comb" --verified --entry checkLFDagBits --format comb \
    -o "$build_dir/lfdag-boot/checkLFDagBits.comb" "$build_dir/lfdag-boot/checkLFDagBits.bundle.ohs"
  grep -q '^v8\.4$' "$build_dir/lfdag-boot/checkLFDag.comb" &&
    grep -q '^v8\.4$' "$build_dir/lfdag-boot/checkLFDagBits.comb" || {
    echo "FAIL checkLFDag*.comb missing v8.4 header"; exit 1;
  }
  boot_auto=$("$build_dir/dhcore-comb" --cert=auto --entry checkLFDag "$build_dir/lfdag-boot/checkLFDag.bundle.ohs") || { echo "$boot_auto"; exit 1; }
  grep -q 'selected-size: blc-opt' <<<"$boot_auto" || {
    echo "$boot_auto"; echo "FAIL checkLFDag --cert=auto must select blc-opt by size"; exit 1;
  }
  boot_bits_auto=$("$build_dir/dhcore-comb" --cert=auto --entry checkLFDagBits "$build_dir/lfdag-boot/checkLFDagBits.bundle.ohs") || { echo "$boot_bits_auto"; exit 1; }
  grep -q 'selected-size: blc-opt' <<<"$boot_bits_auto" || {
    echo "$boot_bits_auto"; echo "FAIL checkLFDagBits --cert=auto must select blc-opt by size"; exit 1;
  }
  if "$build_dir/dhcore-comb" --cert=system-t --entry checkLFDag "$build_dir/lfdag-boot/checkLFDag.bundle.ohs" >"$build_dir/lfdag-boot/syst-checklfdag.log" 2>&1; then
    cat "$build_dir/lfdag-boot/syst-checklfdag.log"
    echo "FAIL dhcore-comb --cert=system-t accepted general recursive checkLFDag.bundle.ohs"
    exit 1
  fi
  boot_flags=(--only-boot)
  if [[ "$fast_mode" -eq 1 ]]; then
    boot_flags+=(--fast-boot)
  fi
  "$build_dir/test-comb" "${boot_flags[@]}" \
    --lfdag-boot "$build_dir/lfdag-boot/checkLFDag.blc" \
    "$build_dir/lfdag-boot/checkLFDagBits.blc" \
    "$build_dir/lfdag-boot/checkLFDag.bundle.ohs" \
    "$build_dir/lfdag-boot/DepTag.ohs" isZero \
    --emit-boot-comb "$build_dir/lfdag-boot"
  "$build_dir/dhcore-comb" --verified --superopt --cert=blc-opt --format bin --entry checkLFDag \
    -o "$build_dir/lfdag-boot/checkLFDag.super.blc" "$build_dir/lfdag-boot/checkLFDag.bundle.ohs"
  "$build_dir/dhcore-comb" --verified --superopt --entry checkLFDag --format comb \
    -o "$build_dir/lfdag-boot/checkLFDag.super.comb" "$build_dir/lfdag-boot/checkLFDag.bundle.ohs"
  "$build_dir/dhcore-comb" --verified --superopt --cert=blc-opt --format bin --entry checkLFDagBits \
    -o "$build_dir/lfdag-boot/checkLFDagBits.super.blc" "$build_dir/lfdag-boot/checkLFDagBits.bundle.ohs"
  base_blc_sz=$(wc -c < "$build_dir/lfdag-boot/checkLFDag.blc")
  sup_blc_sz=$(wc -c < "$build_dir/lfdag-boot/checkLFDag.super.blc")
  base_comb_sz=$(wc -c < "$build_dir/lfdag-boot/checkLFDag.comb")
  sup_comb_sz=$(wc -c < "$build_dir/lfdag-boot/checkLFDag.super.comb")
  base_bits_sz=$(wc -c < "$build_dir/lfdag-boot/checkLFDagBits.blc")
  sup_bits_sz=$(wc -c < "$build_dir/lfdag-boot/checkLFDagBits.super.blc")
  if (( sup_blc_sz >= base_blc_sz || sup_comb_sz >= base_comb_sz || sup_bits_sz >= base_bits_sz )); then
    echo "FAIL --superopt checkLFDag did not shrink (blc: ${sup_blc_sz}>=${base_blc_sz}, comb: ${sup_comb_sz}>=${base_comb_sz}, bits: ${sup_bits_sz}>=${base_bits_sz})"
    exit 1
  fi
  "$build_dir/test-comb" "${boot_flags[@]}" \
    --lfdag-boot "$build_dir/lfdag-boot/checkLFDag.super.blc" \
    "$build_dir/lfdag-boot/checkLFDagBits.super.blc" \
    "$build_dir/lfdag-boot/checkLFDag.bundle.ohs" \
    "$build_dir/lfdag-boot/DepTag.ohs" isZero
  echo "PASS superoptimized checkLFDag live self-bootstrapping (blc: ${base_blc_sz}B -> ${sup_blc_sz}B, bits: ${base_bits_sz}B -> ${sup_bits_sz}B, comb: ${base_comb_sz}B -> ${sup_comb_sz}B)"
  if [[ -x "$build_dir/comb-check/mhseval" ]]; then
    for pair in \
      "boot_hilbert_ok.comb:A" \
      "boot_hilbert_tamper.comb:K" \
      "boot_core_id_ok.comb:A" \
      "boot_core_id_tamper.comb:K" \
      "boot_deptag_ok.comb:A" \
      "boot_deptag_tamper.comb:K"; do
      IFS=':' read -r fname want <<<"$pair"
      mhs_out=$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/lfdag-boot/$fname" -RTS)
      if [[ "$mhs_out" != "$want" ]]; then
        echo "FAIL external MicroHs eval.c on $fname: expected $want, got $mhs_out"
        exit 1
      fi
    done
    "$build_dir/dhcore-check" --no-eval --dep "$build_dir/lfdag-boot/LFDagSyntax.ohs" \
      --entry bootHilbertBitsOk --bundle "$build_dir/lfdag-boot/bootHilbertBitsOk.bundle.ohs" \
      "$build_dir/lfdag-boot/DepLFDagBoot.ohs" plain >/dev/null
    "$build_dir/dhcore-check" --no-eval --dep "$build_dir/lfdag-boot/LFDagSyntax.ohs" \
      --entry bootHilbertTamperBits --bundle "$build_dir/lfdag-boot/bootHilbertTamperBits.bundle.ohs" \
      "$build_dir/lfdag-boot/DepLFDagBoot.ohs" plain >/dev/null
    "$build_dir/dhcore-comb" --verified --entry bootHilbertBitsOk --format comb-print \
      -o "$build_dir/lfdag-boot/bootHilbertBitsOk.comb" "$build_dir/lfdag-boot/bootHilbertBitsOk.bundle.ohs"
    "$build_dir/dhcore-comb" --verified --entry bootHilbertTamperBits --format comb-print \
      -o "$build_dir/lfdag-boot/bootHilbertTamperBits.comb" "$build_dir/lfdag-boot/bootHilbertTamperBits.bundle.ohs"
    if [[ "$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/lfdag-boot/bootHilbertBitsOk.comb" -RTS)" != "A" ||
          "$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/lfdag-boot/bootHilbertTamperBits.comb" -RTS)" != "K" ]]; then
      echo "FAIL external MicroHs eval.c on DepLFDagBoot bit-codec entries"
      exit 1
    fi
    "$build_dir/dhcore-comb" --verified --superopt --entry bootHilbertBitsOk --format comb-print \
      -o "$build_dir/lfdag-boot/bootHilbertBitsOk.super.comb" "$build_dir/lfdag-boot/bootHilbertBitsOk.bundle.ohs"
    "$build_dir/dhcore-comb" --verified --superopt --entry bootHilbertTamperBits --format comb-print \
      -o "$build_dir/lfdag-boot/bootHilbertTamperBits.super.comb" "$build_dir/lfdag-boot/bootHilbertTamperBits.bundle.ohs"
    if (( $(wc -c < "$build_dir/lfdag-boot/bootHilbertBitsOk.super.comb") >= $(wc -c < "$build_dir/lfdag-boot/bootHilbertBitsOk.comb") )); then
      echo "FAIL --superopt bootHilbertBitsOk.comb did not shrink"
      exit 1
    fi
    if [[ "$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/lfdag-boot/bootHilbertBitsOk.super.comb" -RTS)" != "A" ||
          "$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/lfdag-boot/bootHilbertTamperBits.super.comb" -RTS)" != "K" ]]; then
      echo "FAIL external MicroHs eval.c on --superopt DepLFDagBoot bit-codec entries"
      exit 1
    fi
    echo "PASS external MicroHs eval.c live self-bootstrapping (Hilbert=A/K, Core id=A/K, DepTag.isZero=A/K, DepLFDagBoot bits+superopt=A/K)"
  fi
  "$build_dir/dhcore-comb" --verified --cert=iota --format bin --entry isZero \
    -o "$build_dir/lfdag-boot/isZero.iota" "$build_dir/lfdag-boot/DepTag.ohs"
  runhs=""
  if command -v runhaskell >/dev/null 2>&1; then
    runhs="runhaskell"
  elif [[ -x "$(dirname "$GHC")/runghc" ]]; then
    runhs="$(dirname "$GHC")/runghc"
  elif command -v runghc >/dev/null 2>&1; then
    runhs="runghc"
  fi
  if [[ -n "$runhs" ]]; then
    "$runhs" -package-env=- "$ROOT/scripts/render-htree.hs" \
      "$build_dir/lfdag-boot/isZero.iota" -o "$build_dir/lfdag-boot/isZero.svg"
    grep -q '<title>Barker ι (BCIWK / SK)' "$build_dir/lfdag-boot/isZero.svg" &&
      tail -c 20 "$build_dir/lfdag-boot/isZero.svg" | grep -q '</svg>' || {
      echo "FAIL render-htree.hs smoke produced invalid SVG"
      exit 1
    }
    rm -f "$build_dir/lfdag-boot/isZero.svg"
    echo "PASS render-htree.hs standalone H-tree SVG smoke"
  fi
  echo "PASS self-bootstrapping checkLFDag (.blc / .iota / .comb + live BLC/Comb/eval.c execution + render-htree)"
}

check_ohs_bundle() {
  local auto_top_I auto_top_i comb_auto_top auto_exp_chk auto_imp_chk sub_slash sub_dot
  local full_info shaken_info full_decls shaken_decls full_binds shaken_binds
  local bundle_chk bundle_comb opaque_bundle_chk bundle_opaque clean_info
  echo "=== -I/-i search-path auto-discovery and standalone closed .ohs bundling ==="
  mkdir -p "$build_dir/ohs-bundle/src/Sub" "$build_dir/ohs-bundle/dir-slash/Sub" "$build_dir/ohs-bundle/dir-dot"
  # 1. Zero --dep flags on DepLinkTop via -I and -i in dhcore-check and dhcore-comb.
  #    ohs-pin checks full evaluation of DepLinkTop.ohs and step 4 below checks
  #    full evaluation of DepLinkTop.bundle.ohs; keep -I discovery --no-eval.
  auto_top_I=$("$build_dir/dhcore-check" --no-eval -I "$build_dir/ohs-link" \
    "$build_dir/ohs-pin/DepLinkTop.ohs" plain) || { echo "$auto_top_I"; exit 1; }
  grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$auto_top_I" || {
    echo "$auto_top_I"; echo "FAIL dhcore-check -I DepLinkTop.ohs"; exit 1;
  }
  auto_top_i=$("$build_dir/dhcore-check" --no-eval -i "$build_dir/ohs-link" \
    "$build_dir/ohs-pin/DepLinkTop.ohs" plain) || { echo "$auto_top_i"; exit 1; }
  grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$auto_top_i" || {
    echo "$auto_top_i"; echo "FAIL dhcore-check -i DepLinkTop.ohs"; exit 1;
  }
  comb_auto_top=$("$build_dir/dhcore-comb" -I "$build_dir/ohs-link" \
    --entry topEval --format eval "$build_dir/ohs-pin/DepLinkTop.ohs") || { echo "$comb_auto_top"; exit 1; }
  grep -q 'status:    AGREE' <<<"$comb_auto_top" || {
    echo "$comb_auto_top"; echo "FAIL dhcore-comb -I DepLinkTop.ohs"; exit 1;
  }
  # 2. Transitive -I discovery from a single direct --dep in dhcore-export and dhcore-import-dep.
  "$build_dir/dhcore-export" --dep "$build_dir/ohs-link/DepLinkDown.ohs" \
    -I "$build_dir/ohs-link" -I "$ROOT/importer/examples" \
    "$ohs_libdir" "$build_dir/ohs-bundle/exp-out" 0 \
    "$ROOT/importer/examples/DepLinkTop.hs" "$build_dir/ohs-bundle/DepLinkTop.auto.ohs"
  auto_exp_chk=$("$build_dir/dhcore-check" --no-eval -I "$build_dir/ohs-link" \
    "$build_dir/ohs-bundle/DepLinkTop.auto.ohs" plain) || { echo "$auto_exp_chk"; exit 1; }
  grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$auto_exp_chk" || {
    echo "$auto_exp_chk"; echo "FAIL dhcore-export transitive -I discovery"; exit 1;
  }
  auto_imp_chk=$("$build_dir/dhcore-import-dep" --no-eval --dep "$build_dir/ohs-link/DepLinkDown.ohs" \
    -I "$build_dir/ohs-link" -I "$ROOT/importer/examples" \
    "$ohs_libdir" "$build_dir/ohs-bundle/imp-out" 0 \
    "$ROOT/importer/examples/DepLinkTop.hs") || { echo "$auto_imp_chk"; exit 1; }
  grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$auto_imp_chk" || {
    echo "$auto_imp_chk"; echo "FAIL dhcore-import-dep transitive -I discovery"; exit 1;
  }
  # 3. Hierarchical module discovery (<Mod/Name>.ohs and <Mod.Name>.ohs) + ambiguity rejection.
  cat >"$build_dir/ohs-bundle/src/Sub/Leaf.hs" <<'EOF'
{-# LANGUAGE DependentTypes #-}
module Sub.Leaf (Bit (..), flipBit) where
data Bit = B0 | B1
flipBit :: Bit -> Bit
flipBit B0 = B1
flipBit B1 = B0
EOF
  cat >"$build_dir/ohs-bundle/src/Sub/User.hs" <<'EOF'
{-# LANGUAGE DependentTypes #-}
module Sub.User (usedBit) where
import Sub.Leaf (Bit (..), flipBit)
usedBit :: Bit
usedBit = flipBit B0
EOF
  "$build_dir/dhcore-export" -I "$build_dir/ohs-bundle/src" \
    "$ohs_libdir" "$build_dir/ohs-bundle/sub-out" 0 \
    "$build_dir/ohs-bundle/src/Sub/Leaf.hs" "$build_dir/ohs-bundle/dir-slash/Sub/Leaf.ohs"
  cp "$build_dir/ohs-bundle/dir-slash/Sub/Leaf.ohs" "$build_dir/ohs-bundle/dir-dot/Sub.Leaf.ohs"
  "$build_dir/dhcore-export" --dep "$build_dir/ohs-bundle/dir-slash/Sub/Leaf.ohs" \
    -I "$build_dir/ohs-bundle/src" \
    "$ohs_libdir" "$build_dir/ohs-bundle/sub-out" 0 \
    "$build_dir/ohs-bundle/src/Sub/User.hs" "$build_dir/ohs-bundle/Sub.User.ohs"
  sub_slash=$("$build_dir/dhcore-check" -I "$build_dir/ohs-bundle/dir-slash" \
    "$build_dir/ohs-bundle/Sub.User.ohs" plain) || { echo "$sub_slash"; exit 1; }
  grep -q '^1 checked, 0 failed, 0 outside the subset' <<<"$sub_slash" || {
    echo "$sub_slash"; echo "FAIL hierarchical slashed Sub/Leaf.ohs discovery"; exit 1;
  }
  sub_dot=$("$build_dir/dhcore-check" -i "$build_dir/ohs-bundle/dir-dot" \
    "$build_dir/ohs-bundle/Sub.User.ohs" plain) || { echo "$sub_dot"; exit 1; }
  grep -q '^1 checked, 0 failed, 0 outside the subset' <<<"$sub_dot" || {
    echo "$sub_dot"; echo "FAIL hierarchical dotted Sub.Leaf.ohs discovery"; exit 1;
  }
  expect_ohs_reject "$build_dir/ohs-bundle/ambiguous.log" 'ambiguous .ohs dependency for Sub.Leaf' \
    "$build_dir/dhcore-check" -I "$build_dir/ohs-bundle/dir-slash" -I "$build_dir/ohs-bundle/dir-dot" \
    "$build_dir/ohs-bundle/Sub.User.ohs" plain
  # 4. Standalone closed .ohs bundling with --entry tree-shaking on DepLinkTop.
  "$build_dir/dhcore-check" --no-eval -I "$build_dir/ohs-link" \
    --bundle "$build_dir/ohs-bundle/DepLinkTop.full.ohs" \
    "$build_dir/ohs-pin/DepLinkTop.ohs" plain >/dev/null
  "$build_dir/dhcore-check" --no-eval -I "$build_dir/ohs-link" \
    --entry topEval --bundle "$build_dir/ohs-bundle/DepLinkTop.bundle.ohs" \
    "$build_dir/ohs-pin/DepLinkTop.ohs" plain >/dev/null
  full_info=$("$build_dir/dhcore-check" --inspect "$build_dir/ohs-bundle/DepLinkTop.full.ohs")
  shaken_info=$("$build_dir/dhcore-check" --inspect "$build_dir/ohs-bundle/DepLinkTop.bundle.ohs")
  full_decls=$(sed -n 's/^size: .* \([0-9][0-9]*\) decls.*/\1/p' <<<"$full_info")
  shaken_decls=$(sed -n 's/^size: .* \([0-9][0-9]*\) decls.*/\1/p' <<<"$shaken_info")
  full_binds=$(awk '/^bindings:/ { print $2 + $4 + $6 + $8 }' <<<"$full_info")
  shaken_binds=$(awk '/^bindings:/ { print $2 + $4 + $6 + $8 }' <<<"$shaken_info")
  if [[ -z "$full_decls" || -z "$shaken_decls" || "$shaken_decls" -ge "$full_decls" || "$shaken_binds" -ge "$full_binds" ]] ||
     ! grep -q 'checked=True' <<<"$shaken_info" ||
     ! grep -q '(0 imports,' <<<"$shaken_info" ||
     ! grep -q '0 global imports$' <<<"$shaken_info" ||
     grep -q '^imports:' <<<"$shaken_info"; then
    echo "full: $full_info"
    echo "shaken: $shaken_info"
    echo "FAIL DepLinkTop.bundle.ohs must be closed, checked=True, and strictly smaller than full closure"
    exit 1
  fi
  bundle_chk=$("$build_dir/dhcore-check" "$build_dir/ohs-bundle/DepLinkTop.bundle.ohs" plain) || { echo "$bundle_chk"; exit 1; }
  grep -q ', 0 failed, 0 outside the subset' <<<"$bundle_chk" &&
    grep -Eq 'topEval = ECon .* Zero \[\] \[\] \[\] \[\] \[\]' <<<"$bundle_chk" || {
    echo "$bundle_chk"; echo "FAIL standalone dhcore-check DepLinkTop.bundle.ohs"; exit 1;
  }
  bundle_comb=$("$build_dir/dhcore-comb" --entry topEval --format eval "$build_dir/ohs-bundle/DepLinkTop.bundle.ohs") || { echo "$bundle_comb"; exit 1; }
  grep -q 'status:    AGREE' <<<"$bundle_comb" || {
    echo "$bundle_comb"; echo "FAIL standalone dhcore-comb DepLinkTop.bundle.ohs"; exit 1;
  }
  # Reject unknown --entry, mutate mode bundling, and tampered input before writing bundle.
  expect_ohs_reject "$build_dir/ohs-bundle/unknown-entry.log" 'unknown --entry' \
    "$build_dir/dhcore-check" --no-eval -I "$build_dir/ohs-link" \
    --entry noSuchBinding --bundle "$build_dir/ohs-bundle/should-not-exist.ohs" \
    "$build_dir/ohs-pin/DepLinkTop.ohs" plain
  expect_ohs_reject "$build_dir/ohs-bundle/mutate-bundle.log" 'requires kernel verification' \
    "$build_dir/dhcore-check" --no-eval -I "$build_dir/ohs-link" \
    --bundle "$build_dir/ohs-bundle/should-not-exist.ohs" \
    "$build_dir/ohs-pin/DepLinkTop.ohs" mutate
  rm -f "$build_dir/ohs-bundle/tampered-bundle.ohs"
  if "$build_dir/dhcore-check" --no-eval --bundle "$build_dir/ohs-bundle/tampered-bundle.ohs" \
    "$build_dir/ohs-check/tampered.ohs" plain >"$build_dir/ohs-bundle/tampered-bundle.log" 2>&1; then
    cat "$build_dir/ohs-bundle/tampered-bundle.log"
    echo "FAIL dhcore-check --bundle accepted tampered.ohs"
    exit 1
  fi
  if [[ -e "$build_dir/ohs-bundle/tampered-bundle.ohs" ]]; then
    echo "FAIL dhcore-check --bundle wrote output despite verification failure"
    exit 1
  fi
  # 5. Bundling OpaqueDownstream preserves OhsAssumed and [assumes: ...] on OK lines.
  "$build_dir/dhcore-check" --no-eval -I "$build_dir/ohs-assump" \
    --entry downTransitive --entry downClean \
    --bundle "$build_dir/ohs-bundle/OpaqueDownstream.bundle.ohs" \
    "$build_dir/ohs-assump/OpaqueDownstream.ohs" plain >/dev/null
  opaque_bundle_chk=$("$build_dir/dhcore-check" --no-eval \
    "$build_dir/ohs-bundle/OpaqueDownstream.bundle.ohs" plain) || { echo "$opaque_bundle_chk"; exit 1; }
  bundle_opaque=$(sed -n 's/^OK   downTransitive :: .* \[assumes: \([^]]*\)\]$/\1/p' <<<"$opaque_bundle_chk")
  if [[ "$bundle_opaque" =~ ^OpaqueDependency\.opaque@[0-9]+$ ]] &&
     grep -q '^OK   downClean :: ' <<<"$opaque_bundle_chk" &&
     ! grep -q '^OK   downClean :: .*\[assumes:' <<<"$opaque_bundle_chk"; then
    :
  else
    echo "$opaque_bundle_chk"
    echo "FAIL OpaqueDownstream.bundle.ohs must preserve [assumes: OpaqueDependency.opaque@...] on downTransitive only"
    exit 1
  fi
  "$build_dir/dhcore-check" --no-eval -I "$build_dir/ohs-assump" \
    --entry downClean \
    --bundle "$build_dir/ohs-bundle/OpaqueClean.bundle.ohs" \
    "$build_dir/ohs-assump/OpaqueDownstream.ohs" plain >/dev/null
  clean_info=$("$build_dir/dhcore-check" --inspect "$build_dir/ohs-bundle/OpaqueClean.bundle.ohs")
  grep -q '0 assumed, 0 skipped$' <<<"$clean_info" || {
    echo "$clean_info"; echo "FAIL OpaqueClean.bundle.ohs should tree-shake away unreachable OpaqueDependency.opaque"; exit 1;
  }
  echo "PASS -I/-i auto-discovery, hierarchical paths, standalone closed bundling, tree-shaking, and assumption soundness"
}

export_surface_rt_one() {
  local mod=$1
  mkdir -p "$build_dir/surface-rt/hi-$mod"
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/surface-rt/hi-$mod" 0 \
    "$ROOT/importer/examples/$mod.hs" "$build_dir/surface-rt/$mod.ohs" >/dev/null
}

# ---------------------------------------------------------------------------
# Wave 4 check functions (depend on Wave 3 outputs)
# ---------------------------------------------------------------------------

check_surface_rt_one() {
  local spec=$1
  local rt_name rt_ohs rt_mod rt_reinf rt_dhs rt_out rt_chk rt_dir rt_hs
  IFS=':' read -r rt_name rt_ohs rt_mod rt_reinf <<<"$spec"
  rt_dir="$build_dir/surface-rt/case-$rt_mod"
  mkdir -p "$rt_dir"
  rt_dhs="$rt_dir/$rt_name.dhs"
  rt_out="$rt_dir/$rt_name.rt.ohs"
  "$build_dir/dhcore-surface" --from-ohs "$rt_ohs" -o "$rt_dhs" >/dev/null
  "$build_dir/dhcore-surface" "$rt_dhs" -o "$rt_out" >/dev/null
  rt_chk=$("$build_dir/dhcore-check" --no-eval "$rt_out" plain) || { echo "$rt_chk"; exit 1; }
  grep -q ', 0 failed,' <<<"$rt_chk" || {
    echo "$rt_chk"; echo "FAIL lossless .ohs <-> .dhs round-trip on $rt_name"; exit 1
  }
  if [[ "$rt_name" == "OpaqueDownstream.bundle" ]]; then
    grep -q '^SKIP .*opaque.*assumed ::' <<<"$rt_chk" &&
      grep -q '^OK   downTransitive :: .* \[assumes: .*opaque@' <<<"$rt_chk" &&
      grep -q '^OK   downClean :: ' <<<"$rt_chk" &&
      ! grep -q '^OK   downClean :: .*\[assumes:' <<<"$rt_chk" || {
      echo "$rt_chk"; echo "FAIL OpaqueDownstream.bundle.rt.ohs must preserve assumed dependency on downTransitive only"; exit 1
    }
  fi
  if [[ "$rt_reinf" == "1" ]]; then
    rt_hs="$rt_dir/$rt_mod.hs"
    "$build_dir/dhcore-surface" --emit-hs "$rt_dhs" --module "$rt_mod" -o "$rt_hs" >/dev/null
    if [[ "$rt_name" == "OpaqueDownstream.bundle" ]]; then
      grep -q '^-- ASSUMED: RtOpaqueDownstream\.' "$rt_hs" &&
        grep -q 'error "dhcore-surface: assumed binding RtOpaqueDownstream\..* has no body in this standalone artifact"' "$rt_hs" || {
        cat "$rt_hs"; echo "FAIL OpaqueDownstream --emit-hs missing informative ASSUMED comment/error stub"; exit 1
      }
    fi
    "$GHC" -package-env=- -c -O0 -dcore-lint -dstg-lint -v0 \
      -outputdir "$rt_dir" "$rt_hs"
  fi
}

check_surface_rt_misc() {
  local entry_rt_chk
  # --from-ohs --entry appends main = <entry>; and round-trips to a checked .ohs with main.
  "$build_dir/dhcore-surface" --from-ohs "$build_dir/ohs-bundle/DepLinkTop.bundle.ohs" \
    --entry topEval -o "$build_dir/surface-rt/DepLinkTop.entry.dhs" >/dev/null
  "$build_dir/dhcore-surface" "$build_dir/surface-rt/DepLinkTop.entry.dhs" \
    -o "$build_dir/surface-rt/DepLinkTop.entry.rt.ohs" >/dev/null
  entry_rt_chk=$("$build_dir/dhcore-check" "$build_dir/surface-rt/DepLinkTop.entry.rt.ohs" plain) || { echo "$entry_rt_chk"; exit 1; }
  grep -q ', 0 failed, 0 outside the subset' <<<"$entry_rt_chk" &&
    grep -Eq 'main = ECon .* Zero \[\] \[\] \[\] \[\] \[\]' <<<"$entry_rt_chk" || {
    echo "$entry_rt_chk"; echo "FAIL --from-ohs --entry topEval round-trip"; exit 1
  }
  # Compile a width-independent body with the opposite native target stamp.
  local actual_target wrong_width wrong_target_dir
  actual_target=$("$build_dir/dhcore-check" --inspect "$build_dir/ohs-bundle/DepLinkTop.bundle.ohs" | sed -n 's/^target width: //p')
  case "$actual_target" in
    Int32Bits) wrong_width=64 ;;
    Int64Bits) wrong_width=32 ;;
    *) echo "FAIL expected the native width of DepLinkTop.bundle.ohs"; exit 1 ;;
  esac
  wrong_target_dir="$build_dir/surface-rt/wrong-target"
  mkdir -p "$wrong_target_dir"
  printf '@target %s;\ndef sample :: Matchability = Matchable;\n' "$wrong_width" >"$wrong_target_dir/input.dhs"
  "$build_dir/dhcore-surface" --emit-hs "$wrong_target_dir/input.dhs"     --module SurfaceWrongTarget -o "$wrong_target_dir/SurfaceWrongTarget.hs" >/dev/null
  if "$GHC" -package-env=- -c -O0 -v0 -outputdir "$wrong_target_dir"        "$wrong_target_dir/SurfaceWrongTarget.hs" >"$wrong_target_dir/ghc.log" 2>&1 ||
     ! grep -Fq "dhcore-surface requires a $wrong_width-bit target" "$wrong_target_dir/ghc.log"; then
    cat "$wrong_target_dir/ghc.log"
    echo "FAIL GHC did not reject the declared surface target"
    exit 1
  fi
  # --from-ohs rejects non-standalone .ohs files with unresolved imports.
  expect_ohs_reject "$build_dir/surface-rt/non-standalone.log" 'requires a standalone or bundled .ohs artifact' \
    "$build_dir/dhcore-surface" --from-ohs "$build_dir/ohs-pin/DepLinkTop.ohs" -o "$build_dir/surface-rt/should-not-exist.dhs"
}

# ---------------------------------------------------------------------------
# Wave 0: Prerequisite .ohs artifacts (parallel, ~5-10s) so ohs-pin,
#         ohs-bundle, comb-check, and all examples overlap in Wave 1.
# ---------------------------------------------------------------------------
t_w0_start=$SECONDS
rm -rf "$build_dir/surface-dhs" "$build_dir/surface-rt"
mkdir -p "$build_dir/surface-dhs" "$build_dir/surface-rt" "$build_dir/ohs-pin"

echo "=== parallel wave 0: prerequisite .ohs artifacts ==="
batch_init "$WORK/wave0" "$TEST_JOBS"
batch_add "ohs-decoupled" check_ohs_decoupled
batch_add "ohs-link" check_ohs_link
batch_add "ohs-assump" check_ohs_assump
batch_wait

"$build_dir/dhcore-export" --dep "$build_dir/ohs-link/DepLinkUp.ohs" --dep "$build_dir/ohs-link/DepLinkDown.ohs" \
  "$ohs_libdir" "$build_dir/ohs-pin/top-out" 0 \
  "$ROOT/importer/examples/DepLinkTop.hs" "$build_dir/ohs-pin/DepLinkTop.ohs"
t_w0=$((SECONDS - t_w0_start))

# ---------------------------------------------------------------------------
# Wave 1: All independent examples, raw probes, .ohs suites, combinator/Iota
#         checks, surface frontend checks, and negative controls (parallel).
# ---------------------------------------------------------------------------
t_w1_start=$SECONDS
echo "=== parallel wave 1: examples, .ohs suites, combinators, surface frontend, and negative controls (jobs=$TEST_JOBS) ==="
batch_init "$WORK/wave1" "$TEST_JOBS"
# Submit the longest-running checks first so they overlap from T=0.
batch_add "ohs-pin" check_ohs_pin
batch_add "DepIndexAlias" check_dep_index_alias
batch_add "DepInlineHelperAxiom" check_dep_inline_helper_axiom
for lvl in $(ex_opts 0 1 2); do
  batch_add "DepDepFunCo-O$lvl" check_dep_depfun_opt "$lvl"
done
batch_add "ohs-bundle" check_ohs_bundle
batch_add "ohs-forma-O0" check_ohs_forma_opt 0
batch_add "ohs-forma-O2" check_ohs_forma_opt 2
batch_add "ohs-even-O0" check_ohs_even_opt 0
batch_add "ohs-even-O2" check_ohs_even_opt 2
batch_add "ohs-withheld-O0" check_ohs_withheld_opt 0
batch_add "ohs-withheld-O2" check_ohs_withheld_opt 2
batch_add "ohs-guard-import-dep" check_ohs_guard_and_import_dep
batch_add "ohs-group" check_ohs_group
batch_add "comb-check" check_comb
batch_add "lfdag-boot" check_lfdag_boot
batch_add "surface-rt-export-DepVec" export_surface_rt_one DepVec
batch_add "surface-rt-export-FamilyWitnesses" export_surface_rt_one FamilyWitnesses
batch_add "surface-rt-export-DepSlotTm" export_surface_rt_one DepSlotTm
batch_add "surface-rt-export-DepForAllCo" export_surface_rt_one DepForAllCo
batch_add "raw-checks" check_raw_checks
batch_add "iota-emit" check_iota_emit
batch_add "surface-smoke" check_surface_smoke
for spec in \
  "BoolNot:bool:true:A" \
  "PlusTag:bool:false:K" \
  "VecHead:bool:true:A" \
  "VecTail:bool:true:A" \
  "RetainedCmp:bool:true:A" \
  "NewtypeAge:nat:SZ:" \
  "SysFId:fun::" \
  "Solo:solo::" \
  "FamilyFirst:fun::" \
  "FamilyPromoted:fun::"; do
  IFS=':' read -r dhs_name _ _ _ <<<"$spec"
  batch_add "surface-dhs-$dhs_name" check_surface_dhs_one "$spec"
done
batch_add "surface-dhs-neg" check_surface_dhs_neg
batch_add "DepNewtype" check_dep_newtype
batch_add "DepClass" check_dep_class
batch_add "DepHigherKind" check_dep_higher_kind
batch_add "DepEq" check_dep_eq
batch_add "DepHO" check_dep_ho
batch_add "DepParamIdx" check_dep_param_idx
batch_add "DepTeleKind" check_dep_tele_kind
batch_add "DepSlotTm" check_dep_slottm
batch_add "DepHEq" check_dep_heq
batch_add "DepForAllCo" check_dep_forallco
batch_add "DepExistsDiscard" check_dep_exists_discard
batch_add "DepExistsLibrary" check_dep_exists_library
batch_add "DepPrimitive" check_dep_primitive
batch_add "DepPrimitiveIndex" check_dep_primitive_index
batch_add "DepWordIndex" check_dep_word_index
batch_add "DepStrictPrimitive" check_strict_primitive
batch_add "DepIndexedInt" check_indexed_int_worker
batch_add "DepUnitWorker" check_unit_worker
batch_add "DepSoloWorker" check_solo_worker
batch_add "NativeSoloWire" check_native_solo_wire
batch_add "NativeStateReturn" check_native_state_return
batch_add "NativeEchoWorker" check_native_echo_worker
batch_add "BigMagnitude" check_big_magnitude
batch_add "FamilyWitnesses" check_family_witnesses
batch_add "IndexBoxWitnesses" check_normalized_index_boxes
batch_add "DepRepBinders" check_dep_rep_binders
batch_add "SourceCoherence" check_source_coherence
batch_add "DepPlus" check_dep_plus
batch_add "DepPlusLogical" check_dep_plus_logical
batch_add "DepRetainedFix" check_dep_retained_fix
batch_add "DepDataFix" check_dep_data_fix
batch_add "DeclaredPremises" check_declared_premises
batch_add "SignedBoolTransport" check_signed_transport signed-bool BoolIndexed BoolProvider BoolTransport
batch_add "SignedNatTransport" check_signed_transport signed-nat Indexed Provider DynamicProvider
batch_add "DepVec" check_dep_vec
batch_add "DepTag" check_dep_tag
batch_add "DepLazy" check_dep_lazy
batch_add "DepTele" check_dep_tele
batch_add "DepReject" check_dep_reject
batch_add "DepInstCo" check_dep_instco
batch_add "DepExists" check_dep_exists
batch_add "DepLinear" check_dep_linear
batch_add "DepLogicalMode" check_dep_logical_mode
batch_add "DepSized" check_dep_sized
batch_add "DepFunctionWitness" check_dep_function_witness
batch_add "DepObservedCase" check_dep_observed_case
batch_add "DepExistsBoolCallback" check_dep_exists_bool_callback
batch_add "DepExistsPolymorphic" check_dep_exists_polymorphic
batch_add "DepExistsKindClients" check_dep_exists_kind_clients
batch_add "DepExistsLocalKind" check_dep_exists_local_kind
batch_add "DepExistsIndexConsumer" check_dep_exists_index_consumer
batch_add "NestedIndexCase" check_nested_index_case
batch_add "IndexSelector" check_index_selector
batch_add "DepFloating" check_dep_floating
batch_add "DepGlobalTermVar" check_dep_global_term_var
batch_add "DepMatchFlag" check_dep_match_flag
batch_add "DepRetainedVisibility" check_dep_retained_visibility
batch_add "DepMatchFlagApart" check_dep_match_flag_apart
batch_add "DepScopedMethod" check_dep_scoped_method
batch_add "DepPromotedGadt" check_dep_promoted_gadt
batch_add "DepRetainedSubCast" check_dep_retained_subcast
batch_add "DepOutside" check_dep_outside
batch_add "DepUnliftedData" check_dep_unlifted
batch_add "DepTypeLambda" check_dep_type_lambda
batch_add "DepTypeLambdaSkip" check_dep_type_lambda_skip
batch_add "DepTypeLambdaCase" check_dep_type_lambda_case
batch_add "DepTypeLambdaErased" check_dep_type_lambda_erased
batch_add "plain-demo" check_plain_demo
batch_add "plain-outside" check_plain_outside
batch_add "assumptions" check_assumptions
for neg in "$ROOT/test/negative"/*.hs "$ROOT/test/negative-ct"/*.hs; do
  batch_add "neg-$(basename "$neg" .hs)" check_one_negative "$neg"
done
batch_wait

echo "PASS DepDepFunCo.hs"
echo "PASS a transparent group: L1 cross-module reductions at -O0 and -O2, false reduction rejected, and SlotEq vs SlotVal ABI stability"
echo "PASS export withholding (11g) and -O2 CSE alias unfolding at -O0 and -O2"
echo "PASS declarations over slots (Form A): local/cross-module, lazy EPS, Open Points 1 & 2a, and SlotVal/SlotEq/reorder ABI stability"
echo "PASS Surface Dependent Haskell (.dhs -> .ohs -> dhcore-check -> dhcore-comb/eval.c/Iota + --emit-hs differential GHC check)"
t_w1=$((SECONDS - t_w1_start))

# ---------------------------------------------------------------------------
# Wave 2: Lossless .ohs <-> .dhs round-trips and --emit-hs GHC re-inference
# ---------------------------------------------------------------------------
t_w2_start=$SECONDS
echo "=== Lossless .ohs <-> .dhs (--from-ohs) and real bundle --emit-hs GHC checks ==="
batch_init "$WORK/wave2" "$TEST_JOBS"
for spec in \
  "DepTag:$build_dir/comb-check/DepTag.ohs:RtDepTag:1" \
  "DepVec:$build_dir/surface-rt/DepVec.ohs:RtDepVec:1" \
  "FamilyWitnesses:$build_dir/surface-rt/FamilyWitnesses.ohs:RtFamilyWitnesses:1" \
  "DepLinkTop.bundle:$build_dir/ohs-bundle/DepLinkTop.bundle.ohs:RtDepLinkTop:1" \
  "OpaqueDownstream.bundle:$build_dir/ohs-bundle/OpaqueDownstream.bundle.ohs:RtOpaqueDownstream:1" \
  "DepSlotTm:$build_dir/surface-rt/DepSlotTm.ohs:RtDepSlotTm:0" \
  "DepForAllCo:$build_dir/surface-rt/DepForAllCo.ohs:RtDepForAllCo:0"; do
  IFS=':' read -r rt_name _ _ _ <<<"$spec"
  batch_add "surface-rt-$rt_name" check_surface_rt_one "$spec"
done
batch_add "surface-rt-misc" check_surface_rt_misc
batch_wait
echo "PASS Lossless .ohs <-> .dhs round-trips (7 real modules/bundles) and --emit-hs GHC re-inference (5 real modules/bundles)"
t_w2=$((SECONDS - t_w2_start))

# ---------------------------------------------------------------------------
# Exact TyVarTrap .hi audit (parallelized)
# ---------------------------------------------------------------------------
t_tyvar=0
if [[ "$fast_mode" -eq 0 && "$has_O2" -eq 1 && -d "$build_dir/O2/DHCore" ]]; then
  t_tyvar_start=$SECONDS
  echo "=== exact TyVarTrap .hi audit ==="
  tyvar_hits="$WORK/tyvar-hits.log"
  : >"$tyvar_hits"
  find "$build_dir/O2/DHCore" -name '*.hi' | sort |
    xargs -P "$TEST_JOBS" -I {} bash -c '
      out=$("$1" --show-iface "$2" | grep -E "forall.*::[[:space:]]*\([^)]*->" || true)
      if [[ -n "$out" ]]; then
        printf "TYVAR %s: %s\n" "$2" "$out"
      fi
    ' _ "$GHC" {} >"$tyvar_hits"
  if [[ -s "$tyvar_hits" ]]; then
    cat "$tyvar_hits"
    hits=$(wc -l <"$tyvar_hits")
    echo "FAIL TyVarTrap: $hits interface files with arrow-kinded quantified type variables"
    exit 1
  fi
  echo "PASS TyVarTrap: 0 hits"
  t_tyvar=$((SECONDS - t_tyvar_start))
fi

# ---------------------------------------------------------------------------
# Phase 5: Real-world self-hosting milestones
# ---------------------------------------------------------------------------
t_selfhost=0
if [[ "$fast_mode" -eq 0 ]]; then
  t_sh_start=$SECONDS
  "$ROOT/scripts/import-selfhost.sh"
  t_selfhost=$((SECONDS - t_sh_start))
fi

t_total=$((SECONDS - t_start))
echo "=== gate timings: total=${t_total}s (phase1=${t_p1}s tools=${t_tools}s wave0=${t_w0}s wave1=${t_w1}s wave2=${t_w2}s tyvar=${t_tyvar}s selfhost=${t_selfhost}s) ==="
