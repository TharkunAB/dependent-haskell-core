#!/usr/bin/env bash
# Build the kernels and their tests at -O0 and -O2 with Core Lint and STG
# Lint, and run the tests. Compile the compile-time kernel checks. Run the
# Core importer on the demo module and on the module with bindings outside
# the subset, and the dependent importer on its seven modules and, with the
# failing alternatives dropped, on DepReject.hs. Then check that
# each module in test/negative and test/negative-ct fails to compile with
# the diagnostic code of its "EXPECT-ERROR:" line. Exit with a failure when
# a build, a test, an importer or a negative control fails.
#
# Usage: scripts/check.sh [O0|O2 ...]   (default: O0 O2)
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
levels=("$@")
if [[ ${#levels[@]} -eq 0 ]]; then
  levels=(O0 O2)
fi
mkdir -p "$ROOT/_build"
for lvl in "${levels[@]}"; do
  echo "=== -$lvl ==="
  "$ROOT/scripts/ghc.sh" "$lvl" --make "-$lvl" -dcore-lint -dstg-lint -v0 \
    "$ROOT/test/Main.hs" "$ROOT/src/DHCore/Lemmas.hs" -o "$ROOT/_build/main-$lvl"
  "$ROOT/_build/main-$lvl"
done
# The closed evaluator runs the kernel while GHC compiles this module. It
# loads the dynamic objects of the kernel, so the build needs -dynamic-too.
echo "=== compile-time checks ==="
"$ROOT/scripts/ghc.sh" ct --make -O0 -dynamic-too -v0 "$ROOT/test/CompileTime.hs"
echo "PASS CompileTime.hs"
"$ROOT/scripts/import.sh" "$ROOT/importer/examples/Demo.hs" 0 1 2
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
# The second kernel on the Core of -XDependentTypes modules. The script
# fails when the kernel rejects a translation or accepts a changed binding.
deptag=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepTag.hs" 0 1) || {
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
deplazy=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepLazy.hs" 0) || {
  echo "$deplazy"
  exit 1
}
echo "$deplazy"
if grep -q "^OK   useF " <<<"$deplazy" &&
  grep -q "^OK   congF " <<<"$deplazy" &&
  grep -q "^OK   congF2 " <<<"$deplazy" &&
  grep -q "^OK   congF2b " <<<"$deplazy" &&
  grep -q "^13 checked, 0 failed, 0 outside the subset" <<<"$deplazy"; then
  echo "PASS DepLazy.hs"
else
  echo "FAIL DepLazy.hs: expected 13 bindings in the subset at -O0, including useF and congF*"
  exit 1
fi
depvec=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepVec.hs" 0 1) || {
  echo "$depvec"
  exit 1
}
echo "$depvec"
if grep -q "^6 checked, 0 failed, 0 outside the subset" <<<"$depvec" &&
  grep -q "^7 checked, 0 failed, 0 outside the subset" <<<"$depvec"; then
  echo "PASS DepVec.hs"
else
  echo "FAIL DepVec.hs: expected 6 bindings at -O0 and 7 at -O1 in the subset"
  exit 1
fi
depplus=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepPlus.hs" 0 1) || {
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
  grep -q "^17 checked, 0 failed, 0 outside the subset" <<<"$depplus"; then
  echo "PASS DepPlus.hs"
else
  echo "FAIL DepPlus.hs: expected 15 bindings at -O0 and 17 at -O1 in the subset"
  exit 1
fi
depnewtype=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepNewtype.hs" 0 1 2) || {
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
  grep -q "^53 checked, 0 failed, 0 outside the subset" <<<"$depnewtype" &&
  grep -q "^52 checked, 0 failed, 0 outside the subset" <<<"$depnewtype"; then
  echo "PASS DepNewtype.hs"
else
  echo "FAIL DepNewtype.hs: expected 53 bindings at -O0 and 52 at -O1/-O2 in the subset"
  exit 1
fi
deptele=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepTele.hs" 0) || {
  echo "$deptele"
  exit 1
}
echo "$deptele"
depteleomit=$("$ROOT/_build/dhcore-import-dep" "$("${DHCORE_GHC:-ghc}" --print-libdir)" "$ROOT/_build/import-dep-out/O0" 0 "$ROOT/importer/examples/DepTele.hs" omit)
if grep -q "^SKIP isZero2 .*free or imported variable: patError" <<<"$deptele" &&
  grep -q "^SKIP onlyBRZ .*free or imported variable: patError" <<<"$deptele" &&
  grep -q "^OK   anyBR " <<<"$deptele" &&
  grep -q "^OK   mkIxR " <<<"$deptele" &&
  grep -q "^17 checked, 0 failed, 2 outside the subset" <<<"$deptele" &&
  grep -q "^OK   isZero2" <<<"$depteleomit" &&
  grep -q "^OK   onlyBRZ" <<<"$depteleomit" &&
  grep -q "^19 checked, 0 failed, 0 outside the subset" <<<"$depteleomit"; then
  echo "PASS DepTele.hs"
else
  echo "FAIL DepTele.hs: expected 17 bindings in the subset at -O0, and 19 in the omit mode"
  exit 1
fi
echo "=== DepReject.hs at -O0, failing alternatives dropped ==="
depreject=$("$ROOT/_build/dhcore-import-dep" "$("${DHCORE_GHC:-ghc}" --print-libdir)" "$ROOT/_build/import-dep-out/O0" 0 "$ROOT/importer/examples/DepReject.hs" omit)
if grep -q "^OK   noW " <<<"$depreject" &&
  grep -q "^SKIP badW .*omitted alternative without a contradictory equation" <<<"$depreject" &&
  grep -q "^1 checked, 0 failed, 1 outside the subset" <<<"$depreject"; then
  echo "PASS DepReject.hs"
else
  echo "FAIL DepReject.hs"
  echo "$depreject"
  exit 1
fi
depeq=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepEq.hs" 0 1 2) || {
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
  grep -q "^29 checked, 0 failed, 0 outside the subset" <<<"$depeq"; then
  echo "PASS DepEq.hs"
else
  echo "FAIL DepEq.hs: expected 28 bindings at -O0 and 29 at -O1/-O2 in the subset"
  exit 1
fi
depho=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepHO.hs" 0 1 2) || {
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
  grep -q "^14 checked, 0 failed, 3 outside the subset" <<<"$depho" &&
  grep -q "^24 checked, 0 failed, 0 outside the subset" <<<"$depho"; then
  echo "PASS DepHO.hs"
else
  echo "FAIL DepHO.hs: expected 14 checked (3 outside) at -O0 and 24 at -O1/-O2 in the subset"
  exit 1
fi
depparam=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepParamIdx.hs" 0 1 2) || {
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
  grep -q "^18 checked, 0 failed, 0 outside the subset" <<<"$depparam"; then
  echo "PASS DepParamIdx.hs"
else
  echo "FAIL DepParamIdx.hs: expected 16 bindings at -O0 and 18 at -O1/-O2 in the subset"
  exit 1
fi
deptelekind=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepTeleKind.hs" 0 1 2) || {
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
  grep -q "^17 checked, 0 failed, 0 outside the subset" <<<"$deptelekind" &&
  grep -q "^18 checked, 0 failed, 0 outside the subset" <<<"$deptelekind"; then
  echo "PASS DepTeleKind.hs"
else
  echo "FAIL DepTeleKind.hs: expected 17 bindings at -O0 and 18 at -O1/-O2 in the subset"
  exit 1
fi
dephk=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepHigherKind.hs" 0 1) || {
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
  grep -q "^33 checked, 0 failed, 0 outside the subset" <<<"$dephk"; then
  echo "PASS DepHigherKind.hs"
else
  echo "FAIL DepHigherKind.hs: expected 30 bindings at -O0 and 33 at -O1 in the subset"
  exit 1
fi
echo "=== DepOutside.hs at -O0 ==="
depout=$("$ROOT/scripts/import-dep.sh" "$ROOT/importer/examples/DepOutside.hs" 0)
if grep -q "^SKIP useTmBox" <<<"$depout" &&
  grep -q "^SKIP useTypeFam" <<<"$depout" &&
  grep -q "^SKIP useFlag" <<<"$depout" &&
  grep -q "^2 checked, 0 failed, 4 outside the subset" <<<"$depout"; then
  echo "PASS DepOutside.hs"
else
  echo "FAIL DepOutside.hs"
  echo "$depout"
  exit 1
fi
"$ROOT/scripts/import-selfhost.sh"
echo "=== negative controls ==="
fail=0
# check_negative DIR FLAGS...: each module of DIR must fail with its code.
check_negative() {
  local dir=$1
  shift
  local neg expect out
  for neg in "$dir"/*.hs; do
    expect=$(awk '/^-- EXPECT-ERROR:/{print $3; exit}' "$neg")
    if out=$("$ROOT/scripts/ghc.sh" "$@" "$neg" 2>&1); then
      echo "FAIL $(basename "$neg"): compiled, expected $expect"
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
check_negative "$ROOT/test/negative" neg --make -fno-code -v0
check_negative "$ROOT/test/negative-ct" ct --make -O0 -dynamic-too -v0
exit "$fail"
