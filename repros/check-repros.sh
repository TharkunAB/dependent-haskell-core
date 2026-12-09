#!/usr/bin/env bash
# Run each repro with its documented command, and report whether the
# documented behaviour still occurs: REPRODUCES when the marker text is in
# the output, CHANGED when it is not (for example, after a compiler fix).
#
# Usage: repros/check-repros.sh   (uses DHCORE_GHC, default: ghc on PATH)
#
# The markers are diagnostic codes or ASCII text, so the result does not
# depend on the locale (GHC prints other quotes in the C locale).
set -uo pipefail
DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
GHC=${DHCORE_GHC:-ghc}
WORK=$(mktemp -d)
trap 'rm -rf -- "$WORK"' EXIT

# check NAME MARKER SUBDIR GHC-ARGUMENTS...: compile in SUBDIR and look for
# MARKER in the output.
check() {
  local name=$1 marker=$2 sub=$3
  shift 3
  local out
  out=$(cd "$DIR/$sub" && "$GHC" -package-env - -outputdir "$WORK/$name" "$@" 2>&1)
  if grep -qF -- "$marker" <<<"$out"; then
    echo "REPRODUCES $name"
  else
    echo "CHANGED    $name (no '$marker' in the output)"
  fi
}

check PolyRecAccumNotCertified "GHC-68947" . -fno-code PolyRecAccumNotCertified.hs
check NonRecIndexedNotCertified "GHC-70565" NonRecIndexedNotCertified --make -O0 Client.hs
check PromotedRetainedField "GHC-83605" . -fno-code PromotedRetainedField.hs
check UncalledNotCertified "GHC-70565" UncalledNotCertified --make -O0 Client.hs
check WrapperNotCertified "GHC-70565" WrapperNotCertified --make -O0 WrapClient.hs
check TopLevelConstantIndex "GHC-83605" TopLevelConstantIndex --make -fno-code ClientDep.hs
check RetainedGivenCongruence "GHC-05617" . -fno-code RetainedGivenCongruence.hs
check RetainedNestedList "GHC-83605" . -fno-code RetainedNestedList.hs
check EmptyCaseExpansion "GHC-62161" . -fno-code EmptyCaseExpansion.hs
check RetainedReflGiven "GHC-05617" . -fno-code RetainedReflGiven.hs
check RetainedFieldOrderLint "Core Lint errors" . -O0 -c RetainedFieldOrderLint.hs
check ListLitCert "GHC-83865" . -O1 -c ListLitCert.hs
check DepMatchApp "GHC-62161" . -fno-code DepMatchApp.hs
check NumeralUnderConstructor "GHC-83865" . -fno-code NumeralUnderConstructor.hs
check CaseOnOrderingComputedArg "GHC-83865" CaseOnOrderingComputedArg --make -fno-code Client.hs
check RetainedQuantInFamilyArg "GHC-43582" . -fno-code RetainedQuantInFamilyArg.hs
check TypeAppFunctionVarInType "GHC-20967" . -fno-code TypeAppFunctionVarInType.hs
check ClosedEvalNumeral "The operand has kind Natural" ClosedEvalNumeral --make -O0 -dynamic-too Client.hs
# The constructor variant and the standalone numeral must both typecheck.
if ! (cd "$DIR/ClosedEvalNestedNumeral" && "$GHC" -package-env - \
  -outputdir "$WORK/ClosedEvalNestedNumeralControl" --make -O0 -dynamic-too Client.hs >/dev/null); then
  echo "FAIL       ClosedEvalNestedNumeral constructor control"
  exit 1
fi
check ClosedEvalNestedNumeral "GHC-83865" ClosedEvalNestedNumeral --make -O0 -dynamic-too -DNUMERAL Client.hs

for variant in O0 O2; do
  extra=()
  if [[ $variant == O2 ]]; then extra=(-DKEEP_TAG); fi
  if ! (cd "$DIR/OptimizedFlagEquations" && "$GHC" -package-env - \
    -outputdir "$WORK/OptimizedFlagEquations-$variant" --make "-$variant" "${extra[@]}" Client.hs >/dev/null); then
    echo "FAIL       OptimizedFlagEquations control at -$variant"
    exit 1
  fi
done
check OptimizedFlagEquations "GHC-83865" OptimizedFlagEquations --make -O2 Client.hs
check RetainedFieldIndexedNoTable "GHC-83865" RetainedFieldIndexedNoTable --make -O0 Client.hs
check FixedIndexEqSpecNoTable "GHC-83865" FixedIndexEqSpecNoTable --make -O0 Client.hs
check RetainedSortPickNoTable "GHC-25897" RetainedSortPickNoTable --make -O0 Client.hs
check RetainedSortedDesc "GHC-83865" RetainedSortedDesc --make -O0 Client.hs
check LocalClosedEval "U:addTwo" LocalClosedEval -O0 -dynamic-too -c Local.hs
check KindPolyRetained "GHC-83605" . -fno-code KindPolyRetained.hs
check ConstantInRhsNotCertified "GHC-70565" ConstantInRhsNotCertified --make -O0 Client.hs
check GeneratedInaccessible "GHC-40564" . -fno-code GeneratedInaccessible.hs
check TotalityVsCertification "unknown (mutual recursion)" TotalityVsCertification \
  --make -fno-code -fwrite-interface -ddump-totality TotB.hs
check TotalityListIndexNonPositive "GHC-92841" . \
  -O0 -fno-code -ddump-totality -Wnon-positive-datatypes TotalityListIndexNonPositive.hs
check WriteTotalityUnexportedPanic "urk! lookup local fingerprint" . \
  -O0 -fno-code -fwrite-interface -fwrite-totality WriteTotalityUnexportedPanic.hs
check NestedPatternFailJoinNotCertified "GHC-83605" . \
  -fno-code NestedPatternFailJoinNotCertified.hs
check SameModuleWrapperNotCertified "GHC-83605" . \
  -fno-code SameModuleWrapperNotCertified.hs
check SimplifierFloatRetainedArgLint "Core Lint errors" . \
  -O2 -dcore-lint -c SimplifierFloatRetainedArgLint.hs
check FloatOutBottomCoercionOrderLint "Core Lint errors" . \
  -O2 -dcore-lint -c FloatOutBottomCoercionOrderLint.hs
check MutRecIndexedNotCertified "GHC-83865" MutRecIndexedNotCertified \
  --make -O0 Client.hs
check NonRecPolyAppIndexNotCertified "GHC-83865" NonRecPolyAppIndexNotCertified \
  --make -O0 Client.hs
check RetainedArgNotCertified "GHC-70565" RetainedArgNotCertified \
  --make -O0 Client.hs
check SameModuleIndexedHelperNotCertified "GHC-83865" SameModuleIndexedHelperNotCertified \
  --make -O0 Client.hs
check PromotedRetainedGadtTypeable "GHC-45510" . \
  -O0 -c PromotedRetainedGadtTypeable.hs
check ClosedEvalRetainedCtor "GHC-83865" ClosedEvalRetainedCtor \
  --make -O0 -dynamic-too Client.hs
check TopLevelConstantTypeMismatch "GHC-83865" TopLevelConstantTypeMismatch \
  --make -fno-code Client.hs
check TotalityExistentialNonPositive "GHC-92841" . \
  -O0 -fno-code -ddump-totality -Wnon-positive-datatypes TotalityExistentialNonPositive.hs
check TotalityForeachSubtermNotTracked "GHC-92842" . \
  -O0 -fno-code -ddump-totality -Wnon-total-bindings TotalityForeachSubtermNotTracked.hs
check PartialPromotedCtorIface "Invalid retained constructor fields in interface" PartialPromotedCtorIface \
  --make -O2 Client.hs
check CseListLitCert "GHC-68947" . \
  -O2 -c CseListLitCert.hs
check CorePrepCallIndexDefaultLint "Invalid nominal index alias evidence" CorePrepCallIndexDefaultLint \
  --make -O0 -dcore-lint A.hs B.hs
check CorePrepRetainedCoerceArg "cannot transport constructed retained indices" . \
  -O0 -c CorePrepRetainedCoerceArg.hs
check ExistsPatSynBuilderIface "does not match its declared type" ExistsPatSynBuilderIface \
  --make -O1 Client.hs
check UninterpTableIfaceApplyPanic "applyTypeToArgs" UninterpTableIfaceApplyPanic \
  --make -O1 Client.hs
check WrapperOfImportUnderMatch "GHC-05617" WrapperOfImportUnderMatch \
  --make -O0 -dynamic-too Local.hs
check ConstantInWrapperUnderMatch-Client "GHC-05617" ConstantInWrapperUnderMatch \
  --make -O0 -dynamic-too Client.hs
check ConstantInWrapperUnderMatch-Local "GHC-05617" ConstantInWrapperUnderMatch \
  -O0 -dynamic-too -c Local.hs
check KripkeNonPositive "GHC-92841" KripkeNonPositive \
  -O0 -fno-code -ddump-totality -Wnon-positive-datatypes KripkeNonPositive.hs
check KripkeHoDescentNotTracked "recursion does not decrease" . \
  -O0 -fno-code -ddump-totality KripkeHoDescentNotTracked.hs
check ExistentialForeachMatchability "GHC-25897" . \
  -fno-code ExistentialForeachMatchability.hs
check PromotedGadtFunction "GHC-05617" . \
  -fno-code PromotedGadtFunction.hs
check ForeachBinderFamilyKind "GHC-83865" . \
  -fno-code ForeachBinderFamilyKind.hs
check RetainedIndexCtorNoTable "GHC-83865" . \
  -fno-code RetainedIndexCtorNoTable.hs
check RetainedRefinementUnderCtor "GHC-83605" . \
  -fno-code RetainedRefinementUnderCtor.hs
check RetainedFieldUnchangedNoTable "GHC-83865" RetainedFieldUnchangedNoTable \
  --make -fno-code Client.hs

# Check whether -O0 with -fexpose-all-unfoldings -fno-omit-interface-pragmas drops all unfoldings.
mkdir -p "$WORK/O0DepDropUnfoldings"
if (cd "$DIR" && "$GHC" -package-env - -outputdir "$WORK/O0DepDropUnfoldings" \
  -O0 -fexpose-all-unfoldings -fno-omit-interface-pragmas -c O0DepDropUnfoldings.hs >/dev/null 2>&1); then
  u_count=$("$GHC" --show-iface "$WORK/O0DepDropUnfoldings/O0DepDropUnfoldings.hi" | grep -c "Unfolding:" || true)
  if [[ "$u_count" -eq 0 ]]; then
    echo "REPRODUCES O0DepDropUnfoldings"
  else
    echo "CHANGED    O0DepDropUnfoldings ($u_count unfoldings written)"
  fi
else
  echo "CHANGED    O0DepDropUnfoldings (failed to compile)"
fi

# This repro is a GHC API program: build it, then run it on Mod.hs.
mkdir -p "$WORK/api"
if (cd "$DIR/NoBackendDependentCore" &&
  "$GHC" -package-env - -package ghc -outputdir "$WORK/api" -o "$WORK/api/Api" Api.hs >/dev/null 2>&1); then
  out=$(cd "$DIR/NoBackendDependentCore" && "$WORK/api/Api" "$("$GHC" --print-libdir)" Mod.hs 2>&1)
  if grep -qF "Native dependent Core cannot enter" <<<"$out"; then
    echo "REPRODUCES NoBackendDependentCore"
  else
    echo "CHANGED    NoBackendDependentCore"
  fi
else
  echo "CHANGED    NoBackendDependentCore (Api.hs does not build)"
fi
