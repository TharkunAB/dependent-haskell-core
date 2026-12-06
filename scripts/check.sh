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
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
build_dir=${DHCORE_BUILD_DIR:-$ROOT/_build}
GHC=${DHCORE_GHC:-ghc}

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

mkdir -p "$build_dir"
for lvl in "${levels[@]}"; do
  echo "=== -$lvl ==="
  extra=()
  if [[ "$lvl" == "O0" ]]; then
    # Share one -O0 -dynamic-too build across Main, CompileTime, importers, and negative controls.
    extra=(-dynamic-too)
  fi
  "$ROOT/scripts/ghc.sh" "$lvl" --make "-$lvl" "${extra[@]}" -dcore-lint -dstg-lint -v0 \
    "$ROOT/test/Main.hs" "$ROOT/src/DHCore/Lemmas.hs" -o "$build_dir/main-$lvl"
  "$build_dir/main-$lvl"
done

# The closed evaluator runs the kernel while GHC compiles this module. It
# reuses _build/O0's -dynamic-too objects without rebuilding the kernel.
echo "=== compile-time checks ==="
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 "$ROOT/test/CompileTime.hs" "$ROOT/test/FamilySelect.hs"
echo "PASS CompileTime.hs"

if [[ "$fast_mode" -eq 1 ]]; then
  "$ROOT/scripts/import.sh" "$ROOT/importer/examples/Demo.hs" 0
else
  "$ROOT/scripts/import.sh" "$ROOT/importer/examples/Demo.hs" 0 1 2
fi

# Bindings outside the subset: a group with a call outside the subset stays
# outside the subset, with its members.
echo "=== Outside.hs at -O0 ==="
outside=$("$ROOT/scripts/import.sh" "$ROOT/importer/examples/Outside.hs" 0)
if grep -q "^SKIP pong+ping" <<<"$outside" &&
  grep -q "^4 checked, 0 failed, 8 outside the subset" <<<"$outside"; then
  echo "PASS Outside.hs"
else
  echo "FAIL Outside.hs"
  echo "$outside"
  exit 1
fi

# Helper: opt-level list for an example (0 only in fast mode, full list otherwise).
ex_opts() {
  if [[ "$fast_mode" -eq 1 ]]; then
    echo "0"
  else
    echo "$*"
  fi
}

# The second kernel on the Core of -XDependentTypes modules. The script
# fails when the kernel rejects a translation or accepts a changed binding.
# shellcheck disable=SC2046
source "$ROOT/scripts/import-dep.sh"
build_dep_importer

assumptions_default=$("$build_dir/dhcore-import-dep" --no-eval "$("$GHC" --print-libdir)" "$build_dir/import-assumptions" 0 "$ROOT/importer/examples/OpaqueDependency.hs") || { echo "$assumptions_default"; exit 1; }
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

assumptions=$("$build_dir/dhcore-import-dep" --no-eval --show-assumptions "$("$GHC" --print-libdir)" "$build_dir/import-assumptions" 0 "$ROOT/importer/examples/OpaqueDependency.hs") || { echo "$assumptions"; exit 1; }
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

deptag=$(run_dep_example "$ROOT/importer/examples/DepTag.hs" $(ex_opts 0 1)) || {
  echo "$deptag"
  exit 1
}
echo "$deptag"
if grep -q "^10 checked, 0 failed, 0 outside the subset" <<<"$deptag"; then
  echo "PASS DepTag.hs"
else
  echo "FAIL DepTag.hs: expected 10 bindings in the subset at -O0"
  exit 1
fi

deplazy=$(run_dep_example "$ROOT/importer/examples/DepLazy.hs" 0) || {
  echo "$deplazy"
  exit 1
}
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

# shellcheck disable=SC2046
depvec=$(run_dep_example "$ROOT/importer/examples/DepVec.hs" $(ex_opts 0 1)) || {
  echo "$depvec"
  exit 1
}
echo "$depvec"
if grep -q "^6 checked, 0 failed, 0 outside the subset" <<<"$depvec" &&
  { [[ "$fast_mode" -eq 1 ]] || grep -q "^7 checked, 0 failed, 0 outside the subset" <<<"$depvec"; }; then
  echo "PASS DepVec.hs"
else
  echo "FAIL DepVec.hs: expected 6 bindings at -O0 and 7 at -O1 in the subset"
  exit 1
fi

# shellcheck disable=SC2046
depplus=$(run_dep_example "$ROOT/importer/examples/DepPlus.hs" $(ex_opts 0 1)) || {
  echo "$depplus"
  exit 1
}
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

# shellcheck disable=SC2046
depnewtype=$(run_dep_example "$ROOT/importer/examples/DepNewtype.hs" $(ex_opts 0 1 2)) || {
  echo "$depnewtype"
  exit 1
}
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

deptele=$(run_dep_example "$ROOT/importer/examples/DepTele.hs" 0) || {
  echo "$deptele"
  exit 1
}
echo "$deptele"
depteleomit=$("$build_dir/dhcore-import-dep" "$("$GHC" --print-libdir)" "$build_dir/import-dep-out/O0" 0 "$ROOT/importer/examples/DepTele.hs" omit)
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

echo "=== DepReject.hs at -O0, failing alternatives dropped ==="
depreject=$("$build_dir/dhcore-import-dep" "$("$GHC" --print-libdir)" "$build_dir/import-dep-out/O0" 0 "$ROOT/importer/examples/DepReject.hs" omit)
if grep -q "^OK   noW " <<<"$depreject" &&
  grep -q "^SKIP badW .*omitted alternative without a contradictory equation" <<<"$depreject" &&
  grep -q "^1 checked, 0 failed, 1 outside the subset" <<<"$depreject"; then
  echo "PASS DepReject.hs"
else
  echo "FAIL DepReject.hs"
  echo "$depreject"
  exit 1
fi

# shellcheck disable=SC2046
depeq=$(run_dep_example "$ROOT/importer/examples/DepEq.hs" $(ex_opts 0 1 2)) || {
  echo "$depeq"
  exit 1
}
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

# shellcheck disable=SC2046
depho=$(run_dep_example "$ROOT/importer/examples/DepHO.hs" $(ex_opts 0 1 2)) || {
  echo "$depho"
  exit 1
}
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

# shellcheck disable=SC2046
depparam=$(run_dep_example "$ROOT/importer/examples/DepParamIdx.hs" $(ex_opts 0 1 2)) || {
  echo "$depparam"
  exit 1
}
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

# shellcheck disable=SC2046
deptelekind=$(run_dep_example "$ROOT/importer/examples/DepTeleKind.hs" $(ex_opts 0 1 2)) || {
  echo "$deptelekind"
  exit 1
}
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

# shellcheck disable=SC2046
dephk=$(run_dep_example "$ROOT/importer/examples/DepHigherKind.hs" $(ex_opts 0 1)) || {
  echo "$dephk"
  exit 1
}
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

# shellcheck disable=SC2046
depclass=$(run_dep_example "$ROOT/importer/examples/DepClass.hs" $(ex_opts 0 1 2)) || {
  echo "$depclass"
  exit 1
}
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

# shellcheck disable=SC2046
depdepfun=$(run_dep_example "$ROOT/importer/examples/DepDepFunCo.hs" $(ex_opts 0 1 2)) || {
  echo "$depdepfun"
  exit 1
}
echo "$depdepfun"
if grep -q "^OK   castPiDom " <<<"$depdepfun" &&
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
  grep -Eq "^(15|16) checked, 0 failed, 0 outside the subset" <<<"$depdepfun" &&
  { [[ "$fast_mode" -eq 1 ]] || { grep -Eq "^(17|19) checked, 0 failed, 0 outside the subset" <<<"$depdepfun" && grep -Eq "^(16|19) checked, 0 failed, 0 outside the subset" <<<"$depdepfun"; }; }; then
  echo "PASS DepDepFunCo.hs"
else
  echo "FAIL DepDepFunCo.hs: expected all DepDepFunCo bindings in the subset"
  exit 1
fi

# shellcheck disable=SC2046
depslottm=$(run_dep_example "$ROOT/importer/examples/DepSlotTm.hs" $(ex_opts 0 1 2)) || {
  echo "$depslottm"
  exit 1
}
echo "$depslottm"
if grep -q "^OK   pair " <<<"$depslottm" &&
  grep -q "^OK   unpackTwo " <<<"$depslottm" &&
  grep -q "^OK   useTmBox " <<<"$depslottm" &&
  grep -q "^OK   castTmBox " <<<"$depslottm" &&
  grep -q "^OK   unwrapTmWrap " <<<"$depslottm" &&
  grep -q "^OK   useTmEx " <<<"$depslottm" &&
  grep -q "^OK   evenTag " <<<"$depslottm" &&
  grep -q "^OK   oddTag " <<<"$depslottm" &&
  grep -q "^OK   evalPair " <<<"$depslottm" &&
  grep -q "^OK   evalCastTmBox " <<<"$depslottm" &&
  grep -q "^OK   evalTmWrap " <<<"$depslottm" &&
  grep -q "^OK   evalTmEx " <<<"$depslottm" &&
  grep -q "^OK   evalEvenTag " <<<"$depslottm" &&
  grep -q "^19 checked, 0 failed, 0 outside the subset" <<<"$depslottm" &&
  { [[ "$fast_mode" -eq 1 ]] || grep -Eq "^(16 checked, 0 failed, 4|19 checked, 0 failed, 3) outside the subset" <<<"$depslottm"; }; then
  echo "PASS DepSlotTm.hs"
else
  echo "FAIL DepSlotTm.hs: expected 19 bindings at -O0 and 16 or 19 at -O1/-O2 in the subset"
  exit 1
fi

# shellcheck disable=SC2046
depinstco=$(run_dep_example "$ROOT/importer/examples/DepInstCo.hs" $(ex_opts 0 1 2)) || {
  echo "$depinstco"
  exit 1
}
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

# shellcheck disable=SC2046
depheq=$(run_dep_example "$ROOT/importer/examples/DepHEq.hs" $(ex_opts 0 1 2)) || {
  echo "$depheq"
  exit 1
}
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

for lvl in $(ex_opts 0 1 2); do
  depexists=$(run_dep_example "$ROOT/importer/examples/DepExists.hs" "$lvl") || {
    echo "$depexists"
    exit 1
  }
  echo "$depexists"
  for binding in transportExplicit congImplicit; do
    if ! grep -q "^OK   $binding ::" <<<"$depexists"; then
      echo "FAIL DepExists.hs: missing $binding at -O$lvl"
      exit 1
    fi
  done
done
echo "PASS DepExists.hs"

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
for lvl in $(ex_opts 0 2); do
  observed=$(run_dep_example "$ROOT/importer/examples/DepObservedCase.hs" "$lvl") || { echo "$observed"; exit 1; }
  for binding in callback delay observed delayed; do
    grep -q "^OK   $binding ::" <<<"$observed" || { echo "$observed"; exit 1; }
  done
  grep -q '^OK   callback: the kernel rejects the changed binding' <<<"$observed" || { echo "$observed"; exit 1; }
done
for lvl in $(ex_opts 0 1 2); do
  discarded=$(run_dep_example "$ROOT/importer/examples/DepExistsDiscard.hs" "$lvl") || {
    echo "$discarded"
    exit 1
  }
  echo "$discarded"
  for binding in packExplicit packImplicit discardOuter ignoreLoop visibleClosure repackExplicit delayRepack duplicateRepack repackImplicit usePayload delayDemand twoDemands useWitness useAgain repackWitness witnessOnLoop; do
    if ! grep -q "^OK   $binding ::" <<<"$discarded"; then
      echo "FAIL DepExistsDiscard.hs: missing $binding at -O$lvl"
      exit 1
    fi
  done
done
# Data.Exists.Dependent reexports the installed GHC.Exists operations.
for lvl in $(ex_opts 0 1 2); do
  library=$("$build_dir/dhcore-import-dep" -I "${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}" \
    "$("$GHC" --print-libdir)" "$build_dir/import-dep-out/exists-library-$lvl" "$lvl" "$ROOT/importer/examples/DepExistsLibrary.hs" both) || { echo "$library"; exit 1; }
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
for lvl in $(ex_opts 0 2); do
  kind_clients=$(run_dep_example "$ROOT/importer/examples/DepExistsKindClients.hs" "$lvl") || { echo "$kind_clients"; exit 1; }
  grep -q '^7 checked, 0 failed, 0 outside the subset' <<<"$kind_clients" &&
    grep -q '^7 changed bindings rejected, 0 accepted, 0 not changed' <<<"$kind_clients" || { echo "$kind_clients"; exit 1; }
done
for lvl in $(ex_opts 0 2); do
  local_kind=$(run_dep_example "$ROOT/importer/examples/DepExistsLocalKind.hs" "$lvl") || { echo "$local_kind"; exit 1; }
  for binding in useType useHigher; do
    grep -q "^OK   $binding ::" <<<"$local_kind" && grep -q "^OK   $binding: the kernel rejects" <<<"$local_kind" || { echo "$local_kind"; exit 1; }
  done
  grep -q '^SKIP throughOpaque ' <<<"$local_kind" || { echo "$local_kind"; exit 1; }
done
for lvl in $(ex_opts 0 2); do
  index_case=$(run_dep_example "$ROOT/importer/examples/DepExistsIndexConsumer.hs" "$lvl") || { echo "$index_case"; exit 1; }
  grep -q '^OK   useNonempty ::' <<<"$index_case" && grep -q '^OK   useNonempty: the kernel rejects' <<<"$index_case" || {
    echo "$index_case"; echo "FAIL DepExistsIndexConsumer.useNonempty at -O$lvl"; exit 1;
  }
done
for lvl in $(ex_opts 0 2); do
  nested_case=$(run_dep_example "$ROOT/importer/examples/NestedIndexCase.hs" "$lvl") || { echo "$nested_case"; exit 1; }
  grep -q '^OK   leftFlag ::' <<<"$nested_case" && grep -q '^OK   leftFlag: the kernel rejects' <<<"$nested_case" &&
    grep -q '^OK   repeatPayload ::' <<<"$nested_case" && grep -q '^OK   repeatPayload: the kernel rejects' <<<"$nested_case" || {
    echo "$nested_case"; echo "FAIL NestedIndexCase.leftFlag at -O$lvl"; exit 1;
  }
done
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
# All native probes share one GHC API build and link.
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
  -package ghc -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" -main-is RawChecks "$ROOT/importer/RawChecks.hs" -o "$build_dir/raw-checks"
"$build_dir/raw-checks" "$("$GHC" --print-libdir)" "$build_dir/primitive-index-import" "$ROOT/importer/examples/DepPrimitiveIndex.hs" "$build_dir/scoped-method-import" "$ROOT/importer/examples/DepScopedMethod.hs" "$ROOT/importer/examples/FamilyWitnesses.hs" "$build_dir/family-raw-input" "$build_dir/strict-field-import" "$ROOT/importer/examples/DepStrictPrimitive.hs" "$ROOT/importer/examples/NativePolymorphicNegativeNumeralProvider.hs" "$ROOT/importer/examples/LocalGroups.hs" "$build_dir/scoped-selector-import" "$ROOT/importer/examples/IndexSelector.hs" "$build_dir/withheld-raw-input" "$ROOT/importer/examples/DepWithheldUp.hs" "$ROOT/importer/examples/DepWithheldUn.hs" "$ROOT/importer/examples/DepWithheldUnClient.hs" "$build_dir/raw11g-input" "$ROOT/importer/examples/DepIndexAlias.hs" "$ROOT/importer/examples/DepInlineHelperAxiom.hs" "$ROOT/importer/examples/DepGlobalTermVar.hs"

for lvl in $(ex_opts 0 1 2); do
  primitive=$(run_dep_example "$ROOT/importer/examples/DepPrimitive.hs" "$lvl") || { echo "$primitive"; exit 1; }
  echo "$primitive"
  for binding in signed character selectSigned selectCharacter; do
    grep -q "^OK   $binding ::" <<<"$primitive"
    grep -q "^OK   $binding: the kernel rejects the changed binding" <<<"$primitive"
  done
done
echo "PASS DepPrimitive.hs"

for lvl in $(ex_opts 0 1 2); do
  indices=$(run_dep_example "$ROOT/importer/examples/DepPrimitiveIndex.hs" "$lvl") || { echo "$indices"; exit 1; }
  echo "$indices"
  grep -q '^10 checked, 0 failed, 0 outside the subset' <<<"$indices"
  grep -q '^4 changed bindings rejected, 0 accepted,' <<<"$indices"
done
echo "PASS DepPrimitiveIndex.hs"
for lvl in $(ex_opts 0 1 2); do
  words=$(run_dep_example "$ROOT/importer/examples/DepWordIndex.hs" "$lvl") || { echo "$words"; exit 1; }
  echo "$words"
  grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$words"
  grep -q '^4 changed bindings rejected, 0 accepted,' <<<"$words"
  for name in nonzero atZero unsigned selected observed; do grep -q "^OK   $name ::" <<<"$words"; done
done
echo "PASS DepWordIndex.hs"

for lvl in $(ex_opts 0 1 2); do
  floating=$(run_dep_example "$ROOT/importer/examples/DepFloating.hs" "$lvl") || { echo "$floating"; exit 1; }
  echo "$floating"
  grep -q '^2 checked, 0 failed, 0 outside the subset' <<<"$floating"
  grep -q '^2 changed bindings rejected, 0 accepted,' <<<"$floating"
done
echo "PASS DepFloating.hs"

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

for spec in 'DepMatchFlag promoted matchable unmatchable choose chosen computed otherIndex other inspect' 'DepMatchFlagClient reuse reuseComputed'; do
  read -r -a fields <<<"$spec"
  file="$ROOT/importer/examples/${fields[0]}.hs"
  "$build_dir/dhcore-import-dep" -I "$ROOT/importer/examples" "$("$GHC" --print-libdir)" "$build_dir/match-flag-import" 0 "$file" both > "$build_dir/${fields[0]}.log"
  for binding in "${fields[@]:1}"; do
    grep -q "^OK   $binding ::" "$build_dir/${fields[0]}.log" || { cat "$build_dir/${fields[0]}.log"; exit 1; }
  done
  if [[ ${fields[0]} == DepMatchFlag ]]; then
    grep -Eq 'chosen = .*EMatch Unmatchable' "$build_dir/DepMatchFlag.log" || { cat "$build_dir/DepMatchFlag.log"; exit 1; }
  fi
  echo "PASS ${fields[0]}.hs"
done

# The raw fixture supplies all three Core visibility flags and a divergent cast.
visibility=$("$build_dir/dhcore-import-dep" "$("$GHC" --print-libdir)" "$build_dir/visibility-import" 0 \
  "$ROOT/importer/examples/DepRetainedVisibility.hs" both) || { echo "$visibility"; exit 1; }
echo "$visibility"
grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$visibility"
grep -q '^7 changed bindings rejected, 0 accepted,' <<<"$visibility"
grep -q '^OK   nominalShape ::' <<<"$visibility"
grep -Eq 'chosen = .*ECon' <<<"$visibility"
echo "PASS DepRetainedVisibility.hs"

for lvl in $(ex_opts 0 2); do
  flags=$(run_dep_example "$ROOT/importer/examples/DepMatchFlagApart.hs" "$lvl")
  echo "$flags"
  grep -q '^4 checked, 0 failed, 0 outside the subset' <<<"$flags"
  grep -q '^4 changed bindings rejected, 0 accepted,' <<<"$flags"
done
echo "PASS DepMatchFlagApart.hs"
for lvl in $(ex_opts 0 1 2); do
  methods=$(run_dep_example "$ROOT/importer/examples/DepScopedMethod.hs" "$lvl") || { echo "$methods"; exit 1; }
  echo "$methods"
  grep -q ' checked, 0 failed, 0 outside the subset' <<<"$methods"
  for name in direct curried inherited both observed; do grep -q "^OK   $name ::" <<<"$methods"; done
done
echo "PASS DepScopedMethod.hs"

for lvl in $(ex_opts 0 1 2); do
  promoted=$(run_dep_example "$ROOT/importer/examples/DepPromotedGadt.hs" "$lvl") || { echo "$promoted"; exit 1; }
  grep -q '^3 checked, 0 failed, 0 outside the subset' <<<"$promoted" || { echo "$promoted"; exit 1; }
  grep -q '^1 changed bindings rejected, 0 accepted,' <<<"$promoted"
done
echo "PASS DepPromotedGadt.hs"

for lvl in $(ex_opts 0 2); do
  report=$(run_dep_example "$ROOT/importer/examples/DepRetainedSubCast.hs" "$lvl") || { echo "$report"; exit 1; }
  grep -q '^OK   branch ::' <<<"$report" || { echo "$report"; exit 1; }
  grep -q '^4 checked, 0 failed, 0 outside the subset' <<<"$report" || { echo "$report"; exit 1; }
  grep -q 'changed bindings rejected, 0 accepted,' <<<"$report" || { echo "$report"; exit 1; }
done
echo "PASS DepRetainedSubCast.hs"

for fixture in SourceFunCoherence SourceForAllBody SourceForAllCompose SourceForAllDomain; do
 for lvl in $(ex_opts 0 2); do
  report=$(run_dep_example "$ROOT/importer/examples/$fixture.hs" "$lvl") || { echo "$report"; exit 1; }
  grep -q '^OK   change ::' <<<"$report" || { echo "$report"; exit 1; }
  grep -q 'checked, 0 failed, 0 outside the subset' <<<"$report" || { echo "$report"; exit 1; }
  grep -q 'changed bindings rejected, 0 accepted,' <<<"$report" || { echo "$report"; exit 1; }
done
done
echo "PASS higher-kinded coherence and the dependent forall body"
report=$(run_dep_example "$ROOT/importer/examples/SourceForAllDomainApplied.hs" 0)
grep -q '^SKIP change ' <<<"$report" && grep -q '^0 checked, 0 failed, 1 outside the subset' <<<"$report" || { echo "$report"; exit 1; }


# These workers receive primitive representational evidence through a boxed dictionary.
for lvl in $(ex_opts 0 1 2); do
  for fixture in DepRepBinders DepRepSlots; do
    report=$("$build_dir/dhcore-import-dep" -I "$ROOT/importer/examples" "$("$GHC" --print-libdir)" "$build_dir/import-dep" "$lvl" "$ROOT/importer/examples/$fixture.hs" both) || { echo "$report"; exit 1; }
    n=3
    if [[ $fixture == DepRepBinders ]]; then n=7; fi
    if [[ $lvl != 0 ]]; then n=$((n + 2)); fi
    grep -q "^$n checked, 0 failed, 0 outside the subset" <<< "$report" || { echo "$report"; exit 1; }
    grep -q 'changed bindings rejected, 0 accepted,' <<< "$report" || { echo "$report"; exit 1; }
  done
done
echo "PASS representational evidence in workers and constructor telescopes"

for opt in $(ex_opts 0 2); do
  family=$("$build_dir/dhcore-import-dep" --no-eval "$("$GHC" --print-libdir)" "$build_dir/family-import-$opt" "$opt" "$ROOT/importer/examples/FamilyWitnesses.hs" both) || { echo "$family"; exit 1; }
  echo "$family"
  for binding in haskObject oppAtType1 oppAtType first later; do
    grep -q "^OK   $binding ::" <<<"$family"
  done
  grep -q '^SKIP compatible.*earlier closed family branch has no rigid mismatch' <<<"$family"
  grep -q '^SKIP openCompatible.*overlap' <<<"$family"
  grep -q '^8 changed bindings rejected, 0 accepted,' <<<"$family"
  if [[ $opt == 0 ]]; then
    grep -q '^8 checked, 0 failed, 4 outside the subset' <<<"$family"
  else
    grep -q '^9 checked, 0 failed, 4 outside the subset' <<<"$family"
  fi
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
done
echo "PASS strict primitive constructor fields"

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
    # At -O2, GHC CPR splits nullary Proxy returns into workers returning unboxed (##).
    # Slice 11h skips unlifted datatype results until Slice 11i tracks levity.
    grep -Fq 'SKIP $wnegative: datatype result requires a lifted representation: (##)' <<<"$scoped" || { echo "$scoped"; exit 1; }
    grep -Fq 'datatype result requires a lifted representation: (##)' <<<"$scoped" || { echo "$scoped"; exit 1; }
    grep -q '^0 checked, 0 failed, 4 outside the subset' <<<"$scoped" || { echo "$scoped"; exit 1; }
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

echo "=== DepUnliftedData.hs at -O0 ==="
depunlifted=$(run_dep_example "$ROOT/importer/examples/DepUnliftedData.hs" 0) || {
  echo "$depunlifted"
  exit 1
}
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

echo "=== decoupled .ohs export and GHC-free kernel check ==="
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepCheck.hs" -o "$build_dir/dhcore-check"
if command -v ldd >/dev/null 2>&1 && ldd "$build_dir/dhcore-check" | grep -Eq 'libHSghc-[0-9]'; then
  echo "FAIL dhcore-check: unexpectedly linked libHSghc"
  exit 1
fi
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
  -package ghc -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepExport.hs" -o "$build_dir/dhcore-export"
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" -main-is RawOhs "$ROOT/importer/RawOhs.hs" -o "$build_dir/raw-ohs"
mkdir -p "$build_dir/ohs-check"
"$build_dir/dhcore-export" "$("$GHC" --print-libdir)" "$build_dir/ohs-check/hk-out" 0 \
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

echo "=== multi-module .ohs linking ==="
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" -main-is TestOhsLink "$ROOT/importer/TestOhsLink.hs" -o "$build_dir/test-ohs-link"
if command -v ldd >/dev/null 2>&1 && ldd "$build_dir/test-ohs-link" | grep -Eq 'libHSghc-[0-9]'; then
  echo "FAIL test-ohs-link: unexpectedly linked libHSghc"
  exit 1
fi
mkdir -p "$build_dir/ohs-link"
"$build_dir/dhcore-export" "$("$GHC" --print-libdir)" "$build_dir/ohs-link/o0-out" 0 \
  "$ROOT/importer/examples/DepLinkUp.hs" "$build_dir/ohs-link/DepLinkUp.ohs"
"$build_dir/dhcore-export" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
  "$("$GHC" --print-libdir)" "$build_dir/ohs-link/o0-out" 0 \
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

# Named .ohs per-item ABI stability and 3-module chain.
# Reuses DepLinkUp.ohs and DepLinkDown.ohs from the block above.
echo "=== named .ohs ABI stability (reordering, opaque edits, SlotVal vs SlotEq, 3-module chain) ==="
mkdir -p "$build_dir/ohs-pin/src-abi" "$build_dir/ohs-pin/src-trans" "$build_dir/ohs-pin/src-val" "$build_dir/ohs-pin/src-swap1" "$build_dir/ohs-pin/src-swap2"
ohs_libdir=$("$GHC" --print-libdir)
# expect_ohs_reject LOG PATTERN COMMAND...: COMMAND must fail and print PATTERN.
expect_ohs_reject() {
  local log=$1 pattern=$2
  shift 2
  if "$@" >"$log" 2>&1; then
    cat "$log"; echo "FAIL accepted: $*"; exit 1
  fi
  grep -q "$pattern" "$log" || { cat "$log"; echo "FAIL expected '$pattern': $*"; exit 1; }
}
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
# 5. The 3-module chain DepLinkUp -> DepLinkDown -> DepLinkTop.
"$build_dir/dhcore-export" --dep "$build_dir/ohs-link/DepLinkUp.ohs" --dep "$build_dir/ohs-link/DepLinkDown.ohs" \
  "$ohs_libdir" "$build_dir/ohs-pin/o0-out" 0 \
  "$ROOT/importer/examples/DepLinkTop.hs" "$build_dir/ohs-pin/DepLinkTop.ohs"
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

echo "=== stale --dep artifacts and upstream unfoldings (upstream source newer than its .ohs) ==="
# A copy of DepLinkUp adds the function double after the export of
# DepLinkUp.ohs. So DepLinkUp.ohs has no row for an Id that DepLinkUp
# exports, and the export of a downstream module must stop.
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
# A second copy gives double another type. Its artifact has a row for
# double, but no slot matches the type in the first copy. The export must
# not copy the .hi unfolding of double.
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
# dhcore-import-dep binds the rows of DepLinkUp.ohs as dhcore-export does, and
# checks DepLinkDown in one run. dhcore-check accepts the .ohs that it writes.
import_down=$("$build_dir/dhcore-import-dep" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
  --emit-ohs "$build_dir/ohs-link/DepLinkDown.import.ohs" \
  "$ohs_libdir" "$build_dir/ohs-link/import-out" 0 "$ROOT/importer/examples/DepLinkDown.hs" both) || {
  echo "$import_down"; exit 1;
}
grep -q '^9 checked, 0 failed, 0 outside the subset' <<<"$import_down" &&
  grep -q '^9 changed bindings rejected, 0 accepted,' <<<"$import_down" &&
  grep -Eq 'evalCrossModule = ECon .* Zero \[\] \[\] \[\] \[\] \[\]' <<<"$import_down" || {
  echo "$import_down"; echo "FAIL dhcore-import-dep --dep DepLinkUp.ohs on DepLinkDown.hs"; exit 1;
}
recheck_down=$("$build_dir/dhcore-check" --dep "$build_dir/ohs-link/DepLinkUp.ohs" \
  "$build_dir/ohs-link/DepLinkDown.import.ohs" plain) || { echo "$recheck_down"; exit 1; }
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

echo "=== a --dep group whose member types mention an upstream transparent row ==="
# The member types of pingV and pongV mention plus, a transparent row of
# DepLinkUp.ohs. The member types of pingH and pongH mention plus through the
# copy of the local function halfPlus. The declaration of each group needs a
# parameter for the slot of plus, because the member types are not closed.
# The group pingE+pongE is outside the subset. Its members are assumed rows,
# each with its open type at its own row, and afterE checks.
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

echo "=== a transparent group across modules (L1) and ABI stability ==="
# The group evenN+oddN of DepLinkEven is a transparent group (layout L1):
# the group row g ~ EFix ..., then evenN ~ proj_0 g and oddN ~ proj_1 g, each
# with two entries. evenFour reduces the group in its own module.
# DepLinkEvenDown reduces it through the upstream slots and reduces its own
# group evenAgain+oddAgain, which calls evenN. Both modules run at -O0 and -O2.
# raw-ohs then verifies SlotEq imports and builds two downstream controls over
# the real upstream artifact: evenN 2 ~ True checks, and evenN 1 ~ True fails.
# Finally, editing the group body in DepLinkEven invalidates the SlotEq consumer
# (DepLinkEvenDown) with ABI hash mismatch while keeping a SlotVal-only consumer
# (DepEvenValOnly) valid without re-exporting.
for opt in 0 2; do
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
done
even_dir="$build_dir/ohs-even/O0"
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
echo "PASS a transparent group: L1 cross-module reductions at -O0 and -O2, false reduction rejected, and SlotEq vs SlotVal ABI stability"

echo "=== export withholding (11g) and -O2 CSE alias unfolding ==="
# DepWithheldUp keeps transparent rows for source-table functions (including
# plusW, whose D:T:plusW axiom remains in .hi and is inlined via ownUse at -O2).
# At -O2, GHC CSE aliases plusV = plusW; both ownUseV and DepWithheldClient.reduced
# unfold through the transparent alias. DepWithheldUn exports WithheldBodyId and
# uninterpreted functions as non-transparent opaque rows.
for opt in 0 2; do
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
done
echo "PASS export withholding (11g) and -O2 CSE alias unfolding at -O0 and -O2"

echo "=== declarations over slots (Form A), Open Points 1 & 2a, and ABI stability ==="
# DepFormAUp abstracts local transparent slots (plus, privInc, foo, bar) as
# leading KTy parameters on datatypes, newtypes, and closed type families
# (0 pinned source-table rows). DepFormAValOnly is a SlotVal-only client that
# defines downstream Form A declarations over upstream --dep slots and uses
# PrivBox without importing privInc (lazy EPS BUpSlot). DepFormADown reduces
# plus (SlotEq), shifts SelTyCon indices across slot parameters, and exercises
# RCoCon with nominal and phantom slot roles. DepFormAPin tests the Open Point
# 2a declCoRoots fast-path pin (NeedsRedOpen), and DepFormAFamBad tests Open
# Point 1 fail-closed rejection of dependent family parameter kinds.
for opt in 0 2; do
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
  fa_bad=$("$build_dir/dhcore-check" --no-eval "$fa_dir/DepFormAFamBad.ohs" both) || { echo "$fa_bad"; exit 1; }
  fa_bad_info=$("$build_dir/dhcore-check" --inspect "$fa_dir/DepFormAFamBad.ohs")
  grep -q '^1 checked, 0 failed, 2 outside the subset' <<<"$fa_bad" &&
    grep -q '^SKIP useBadDepFam: type family parameter kind depends on a declaration slot (see PLAN.md Slice 9c): BadDepFam$' <<<"$fa_bad" &&
    grep -q '^bindings: 0 verified, 1 transparent, 0 assumed, 2 skipped' <<<"$fa_bad_info" || {
    echo "$fa_bad"; echo "$fa_bad_info"; echo "FAIL DepFormAFamBad.ohs (-O$opt): must fail closed without pinning plus"; exit 1;
  }
done
# Form A Named .ohs ABI stability:
# 1. Editing the body of DepFormAUp.plus keeps DepFormAValOnly.ohs (SlotVal-only
#    and downstream Form A declarations) valid without re-exporting, while
#    invalidating DepFormADown.ohs (SlotEq consumer) with ABI hash mismatch.
fa_dir="$build_dir/ohs-forma/O0"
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
# 2. Reordering independent upstream slot functions foo and bar keeps BothTag's
#    declaration ABI hash and DepFormAValOnly.ohs valid without re-exporting.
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
echo "PASS declarations over slots (Form A): local/cross-module, lazy EPS, Open Points 1 & 2a, and SlotVal/SlotEq/reorder ABI stability"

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

echo "=== MicroHs combinator and Iota compilation (GHC-free) ==="
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepComb.hs" -o "$build_dir/dhcore-comb"
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/TestComb.hs" -o "$build_dir/test-comb"
if command -v ldd >/dev/null 2>&1 && ldd "$build_dir/dhcore-comb" | grep -Eq 'libHSghc-[0-9]'; then
  echo "FAIL dhcore-comb: unexpectedly linked libHSghc"
  exit 1
fi
if command -v ldd >/dev/null 2>&1 && ldd "$build_dir/test-comb" | grep -Eq 'libHSghc-[0-9]'; then
  echo "FAIL test-comb: unexpectedly linked libHSghc"
  exit 1
fi
mkdir -p "$build_dir/comb-check"
"$build_dir/dhcore-export" "$("$GHC" --print-libdir)" "$build_dir/comb-check/deptag-out" 0 \
  "$ROOT/importer/examples/DepTag.hs" "$build_dir/comb-check/DepTag.ohs"
"$build_dir/test-comb" --ohs "$build_dir/comb-check/DepTag.ohs" deepTwo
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
if [[ -n "${MICROHS_EVAL_C:-}" && -f "${MICROHS_EVAL_C}" ]] && command -v cc >/dev/null 2>&1; then
  mhs_rts=$(dirname "${MICROHS_EVAL_C}")
  cc -O3 -I"$mhs_rts" -I"$mhs_rts/unix" "$mhs_rts/eval.c" "$mhs_rts/comb.c" "$mhs_rts/main.c" -lm \
    -o "$build_dir/comb-check/mhseval"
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

echo "=== -I/-i search-path auto-discovery and standalone closed .ohs bundling ==="
mkdir -p "$build_dir/ohs-bundle/src/Sub" "$build_dir/ohs-bundle/dir-slash/Sub" "$build_dir/ohs-bundle/dir-dot"
# 1. Zero --dep flags on DepLinkTop via -I and -i in dhcore-check and dhcore-comb.
auto_top_I=$("$build_dir/dhcore-check" -I "$build_dir/ohs-link" \
  "$build_dir/ohs-pin/DepLinkTop.ohs" plain) || { echo "$auto_top_I"; exit 1; }
grep -q '^5 checked, 0 failed, 0 outside the subset' <<<"$auto_top_I" &&
  grep -Eq 'topEval = ECon .* Zero \[\] \[\] \[\] \[\] \[\]' <<<"$auto_top_I" || {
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

echo "=== DHCore.Check pure accepts (0 assumed) and disentangled emit-iota.sh ==="
rm -rf "$build_dir/iota-emit"
mkdir -p "$build_dir/iota-emit/hi"
iota_dep_base=${DEPENDENT_BASE:-$ROOT/../dependent-libraries/dependent-base/src}
iota_dep_math=${DEPENDENT_MATH:-$ROOT/../dependent-libraries/dependent-math/src}
iota_dep_trans=${DEPENDENT_TRANSFORMERS:-$ROOT/../dependent-libraries/dependent-transformers/src}
"$build_dir/dhcore-export" \
  -I "$iota_dep_base" -I "$iota_dep_math" -I "$iota_dep_trans" -I "$ROOT/src" \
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
expect_ohs_reject "$build_dir/iota-emit/assumed-reject.log" 'assumed binding' \
  env DHCORE_GHC="$GHC" DHCORE_BIN="$build_dir" "$ROOT/scripts/emit-iota.sh" \
  --ohs "$build_dir/iota-emit/DHCore.Check.ohs" --entry derivSize -o "$build_dir/iota-emit/should-not-exist.iota"
echo "PASS DHCore.Check pure accepts (0 assumed) and disentangled emit-iota.sh (bits, bin, fail-closed)"

echo "=== Surface Dependent Haskell frontend -> .ohs -> dhcore-check -> dhcore-comb -> Iota + --emit-hs differential (GHC-free) ==="
"$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 -dcore-lint -dstg-lint \
  -package array -package binary -package bytestring -package containers \
  -i"$ROOT/importer" "$ROOT/importer/DepSurfaceEmit.hs" -o "$build_dir/dhcore-surface"
if command -v ldd >/dev/null 2>&1 && ldd "$build_dir/dhcore-surface" | grep -Eq 'libHSghc-[0-9]'; then
  echo "FAIL dhcore-surface: unexpectedly linked libHSghc"
  exit 1
fi
rm -rf "$build_dir/surface-smoke" "$build_dir/surface-dhs"
mkdir -p "$build_dir/surface-smoke" "$build_dir/surface-dhs/hi"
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
# Option 2: real .dhs files through BOTH Path A (GHC-free verified -> .ohs -> dhcore-check -> dhcore-comb -> eval.c/Iota)
# and Path B (--emit-hs -> real dependent-ghc typecheck + run + dhcore-export -> dhcore-check).
for spec in \
  "BoolNot:bool:true:A" \
  "PlusTag:bool:false:K" \
  "VecHead:bool:true:A" \
  "VecTail:bool:true:A" \
  "RetainedCmp:bool:true:A" \
  "NewtypeAge:nat:SZ:" \
  "SysFId:fun::"; do
  IFS=':' read -r dhs_name dhs_kind dhs_expect dhs_mhs <<<"$spec"
  dhs_file="$ROOT/examples/surface/$dhs_name.dhs"
  ohs_file="$build_dir/surface-dhs/$dhs_name.ohs"
  hs_file="$build_dir/surface-dhs/Diff$dhs_name.hs"

  # Path A: GHC-free verified kernel parser + elaborator -> .ohs -> dhcore-check both.
  "$build_dir/dhcore-surface" "$dhs_file" -o "$ohs_file" >/dev/null
  dhs_chk=$("$build_dir/dhcore-check" "$ohs_file" both) || { echo "$dhs_chk"; exit 1; }
  grep -q '0 failed, 0 outside the subset' <<<"$dhs_chk" || {
    echo "$dhs_chk"; echo "FAIL dhcore-check on $dhs_name.dhs"; exit 1
  }
  grep -q '0 accepted' <<<"$dhs_chk" || {
    echo "$dhs_chk"; echo "FAIL dhcore-check mutate on $dhs_name.dhs"; exit 1
  }
  if [[ "$dhs_kind" == "bool" ]]; then
    "$build_dir/dhcore-comb" --verified --entry main --format comb-print \
      -o "$build_dir/surface-dhs/$dhs_name.verified.comb" "$ohs_file"
    if [[ -x "$build_dir/comb-check/mhseval" ]]; then
      got_mhs=$("$build_dir/comb-check/mhseval" +RTS -r"$build_dir/surface-dhs/$dhs_name.verified.comb" -RTS)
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
      -o "$build_dir/surface-dhs/$dhs_name.iota" 2>"$build_dir/surface-dhs/$dhs_name.iota.err"
    grep -q 'assumed=0' "$build_dir/surface-dhs/$dhs_name.iota.err" || {
      cat "$build_dir/surface-dhs/$dhs_name.iota.err"
      echo "FAIL emit-iota.sh on $dhs_name.dhs: assumed!=0"
      exit 1
    }
  elif [[ "$dhs_kind" == "nat" ]]; then
    nat_comb=$("$build_dir/dhcore-comb" --verified --entry main --format eval "$ohs_file") || { echo "$nat_comb"; exit 1; }
    grep -q 'status:    AGREE' <<<"$nat_comb" || {
      echo "$nat_comb"; echo "FAIL dhcore-comb --verified on $dhs_name.dhs"; exit 1
    }
  fi

  # Path B: --emit-hs -> real dependent-ghc typecheck + core-lint + dhcore-export -> dhcore-check + runtime agreement.
  "$build_dir/dhcore-surface" --emit-hs "$dhs_file" --module "Diff$dhs_name" --entry surfaceMain -o "$hs_file" >/dev/null
  "$GHC" -package-env=- -c -O0 -dcore-lint -dstg-lint -Werror=incomplete-patterns -v0 \
    -outputdir "$build_dir/surface-dhs/hi" "$hs_file"
  "$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/surface-dhs/hi" 0 \
    "$hs_file" "$build_dir/surface-dhs/Diff$dhs_name.ghc.ohs" >/dev/null
  ghc_chk=$("$build_dir/dhcore-check" "$build_dir/surface-dhs/Diff$dhs_name.ghc.ohs" plain) || { echo "$ghc_chk"; exit 1; }
  grep -q '0 failed, 0 outside the subset' <<<"$ghc_chk" || {
    echo "$ghc_chk"; echo "FAIL dhcore-check on GHC-compiled Diff$dhs_name.hs"; exit 1
  }
  if [[ "$dhs_kind" == "bool" || "$dhs_kind" == "nat" ]]; then
    drv_hs="$build_dir/surface-dhs/Run$dhs_name.hs"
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
    "$GHC" -package-env=- --make -O0 -v0 -i"$build_dir/surface-dhs" -outputdir "$build_dir/surface-dhs/hi" \
      "$drv_hs" -o "$build_dir/surface-dhs/run-$dhs_name"
    got_ghc=$("$build_dir/surface-dhs/run-$dhs_name")
    if [[ "$got_ghc" != "$dhs_expect" ]]; then
      echo "FAIL differential GHC runtime mismatch on $dhs_name.dhs: got $got_ghc expected $dhs_expect"
      exit 1
    fi
  fi
done

# Negative .dhs controls must be rejected by BOTH dhcore-surface and real dependent-ghc (--emit-hs).
for neg_name in BadIllTyped BadBranch; do
  neg_file="$ROOT/examples/surface/$neg_name.dhs"
  if "$build_dir/dhcore-surface" "$neg_file" -o "$build_dir/surface-dhs/$neg_name.ohs" \
    >"$build_dir/surface-dhs/$neg_name.surf.log" 2>&1; then
    cat "$build_dir/surface-dhs/$neg_name.surf.log"
    echo "FAIL dhcore-surface accepted negative control $neg_name.dhs"
    exit 1
  fi
  "$build_dir/dhcore-surface" --emit-hs "$neg_file" --module "Diff$neg_name" --entry surfaceMain \
    -o "$build_dir/surface-dhs/Diff$neg_name.hs" >/dev/null
  if "$GHC" -package-env=- -c -O0 -Werror=incomplete-patterns -v0 -outputdir "$build_dir/surface-dhs/hi" \
    "$build_dir/surface-dhs/Diff$neg_name.hs" >"$build_dir/surface-dhs/$neg_name.ghc.log" 2>&1; then
    echo "FAIL real dependent-ghc accepted negative control $neg_name.dhs"
    exit 1
  fi
done
echo "PASS Surface Dependent Haskell (.dhs -> .ohs -> dhcore-check -> dhcore-comb/eval.c/Iota + --emit-hs differential GHC check)"

echo "=== Lossless .ohs <-> .dhs (--from-ohs) and real bundle --emit-hs GHC checks ==="
rm -rf "$build_dir/surface-rt"
mkdir -p "$build_dir/surface-rt/hi" "$build_dir/surface-rt/reinf"
"$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/surface-rt/hi" 0 \
  "$ROOT/importer/examples/DepVec.hs" "$build_dir/surface-rt/DepVec.ohs" >/dev/null
"$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/surface-rt/hi" 0 \
  "$ROOT/importer/examples/FamilyWitnesses.hs" "$build_dir/surface-rt/FamilyWitnesses.ohs" >/dev/null
"$build_dir/dhcore-export" "$ohs_libdir" "$build_dir/surface-rt/hi" 0 \
  "$ROOT/importer/examples/DepSlotTm.hs" "$build_dir/surface-rt/DepSlotTm.ohs" >/dev/null

for spec in \
  "DepTag:$build_dir/comb-check/DepTag.ohs:RtDepTag:1" \
  "DepVec:$build_dir/surface-rt/DepVec.ohs:RtDepVec:1" \
  "FamilyWitnesses:$build_dir/surface-rt/FamilyWitnesses.ohs:RtFamilyWitnesses:1" \
  "DepLinkTop.bundle:$build_dir/ohs-bundle/DepLinkTop.bundle.ohs:RtDepLinkTop:1" \
  "OpaqueDownstream.bundle:$build_dir/ohs-bundle/OpaqueDownstream.bundle.ohs:RtOpaqueDownstream:1" \
  "DepSlotTm:$build_dir/surface-rt/DepSlotTm.ohs:RtDepSlotTm:0"; do
  IFS=':' read -r rt_name rt_ohs rt_mod rt_reinf <<<"$spec"
  rt_dhs="$build_dir/surface-rt/$rt_name.dhs"
  rt_out="$build_dir/surface-rt/$rt_name.rt.ohs"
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
    rt_hs="$build_dir/surface-rt/reinf/$rt_mod.hs"
    "$build_dir/dhcore-surface" --emit-hs "$rt_dhs" --module "$rt_mod" -o "$rt_hs" >/dev/null
    if [[ "$rt_name" == "OpaqueDownstream.bundle" ]]; then
      grep -q '^-- ASSUMED: RtOpaqueDownstream\.' "$rt_hs" &&
        grep -q 'error "dhcore-surface: assumed binding RtOpaqueDownstream\..* has no body in this standalone artifact"' "$rt_hs" || {
        cat "$rt_hs"; echo "FAIL OpaqueDownstream --emit-hs missing informative ASSUMED comment/error stub"; exit 1
      }
    fi
    "$GHC" -package-env=- -c -O0 -dcore-lint -dstg-lint -v0 \
      -outputdir "$build_dir/surface-rt/reinf" "$rt_hs"
  fi
done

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

# --from-ohs rejects non-standalone .ohs files with unresolved imports.
expect_ohs_reject "$build_dir/surface-rt/non-standalone.log" 'requires a standalone or bundled .ohs artifact' \
  "$build_dir/dhcore-surface" --from-ohs "$build_dir/ohs-pin/DepLinkTop.ohs" -o "$build_dir/surface-rt/should-not-exist.dhs"
echo "PASS Lossless .ohs <-> .dhs round-trips (6 real modules/bundles) and --emit-hs GHC re-inference (5 real modules/bundles)"


echo "=== negative controls ==="
fail=0
# check_negative DIR: each module of DIR must fail with its EXPECT-ERROR code.
# Reuses _build/O0 (-O0 -dynamic-too) so already-built kernel modules are never recompiled.
check_negative() {
  local dir=$1
  local neg expect out
  for neg in "$dir"/*.hs; do
    expect=$(awk '/^-- EXPECT-ERROR:/{print $3; exit}' "$neg")
    if out=$("$ROOT/scripts/ghc.sh" O0 --make -O0 -dynamic-too -v0 "$neg" 2>&1); then
      echo "FAIL $(basename "$neg"): compiled, expected $expect"
      rm -f "$build_dir/O0/$(basename "${neg%.hs}")."{hi,o,dyn_o,gbc}
      fail=1
    elif ! grep -q "$expect" <<<"$out"; then
      echo "FAIL $(basename "$neg"): wrong diagnostic, expected $expect"
      echo "$out"
      fail=1
    else
      echo "PASS $(basename "$neg"): rejected with $expect"
    fi
  done
}
check_negative "$ROOT/test/negative"
check_negative "$ROOT/test/negative-ct"

if [[ "$fast_mode" -eq 0 && -d "$build_dir/O2/DHCore" ]]; then
  echo "=== exact TyVarTrap .hi audit ==="
  hits=0
  for hi in $(find "$build_dir/O2/DHCore" -name '*.hi' | sort); do
    out=$("$GHC" --show-iface "$hi" | grep -E 'forall.*::[[:space:]]*\([^)]*->' || true)
    if [[ -n "$out" ]]; then
      echo "TYVAR $hi: $out"
      hits=$((hits + 1))
    fi
  done
  if [[ "$hits" -ne 0 ]]; then
    echo "FAIL TyVarTrap: $hits interface files with arrow-kinded quantified type variables"
    exit 1
  fi
  echo "PASS TyVarTrap: 0 hits"
fi

if [[ "$fail" -ne 0 ]]; then
  exit "$fail"
fi

if [[ "$fast_mode" -eq 0 ]]; then
  "$ROOT/scripts/import-selfhost.sh"
fi
