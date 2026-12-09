{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Tests for the small theorems of Slice 13a. Each theorem is checked by
the type checker when this module compiles. The runtime list only records
that the theorems exist.
-}
module DepSmallTheorems (
    smallTheoremTests,
) where

import DHCore.Dep.Comb.Nontrivial (combKNotConvS, combNoStep)
import DHCore.Dep.Hilbert.FiniteModels (noBCIDerivK, noBCIDerivW, noBCIWDerivK, noBCKDerivW, noPeirceSK)
import DHCore.Dep.Hilbert.SystemTConfluence (fullTOpenConfluentSN, fullTOpenLocalConfl, fullTOpenTypedConfluent)
import DHCore.Dep.Logical.FixNat (fixNatRed, fixNatRedN, forceNat, natStepEq)
import DHCore.Dep.Logical.Girard (girardCore)
import DHCore.Dep.Logical.SortedComb (argOne, argUnder, argsCons, argsNil, sCon, sTail, sVar)
import DHCore.Dep.Logical.SortedId (headTm4, hitShiftN, lawTm4)
import DHCore.Dep.Logical.SortedIdEntry (idFixes, idSubLogTermsSorted, idSubSorted)
import DHCore.Dep.Logical.SortedIdKernel (fixId, idLawE, idLawK, idLawRArg, idLawTy, tgtId)
import DHCore.Dep.Logical.SortedKernel (kernelSorted)
import DHCore.Dep.Logical.SortedKernelSpec (KernelSorted (..))
import DHCore.Dep.Logical.SortedLogical (sortedLogicalHasType, sortedLogicalKind, sortedLogicalType, sortedLogicalWfCtx)
import DHCore.Dep.Logical.SortedShift (lookupSorted, sortedShift0, sortedUnshift)
import DHCore.Dep.Logical.SortedSubst (substSorted)
import DHCore.Dep.Logical.SortedSubstAll (instCoSorted, instRCoSorted, instTmSorted, instTySorted, lowerTySorted)
import DHCore.Dep.Logical.SortedSubstKernel (substSortedTy, termReplSorted, typeReplSorted)
import DHCore.Dep.Logical.SubActionCompE (actEComp, actRArgComp)
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtLam, actEAtShift, actEntryAtShift, actTyAtPi, actTyAtShift, subOkVar)
import DHCore.Dep.Logical.SubActionExamples (compInScope, compOutOfScope, idFive, idOne, idZero)
import DHCore.Dep.Logical.SubActionHelp (actTyAtConApp, actTyAtInstCo, actTyAtInstRCo, actTyAtInstTm, actTyAtInstTy, actTyAtLower, actTyAtRetFun)
import DHCore.Dep.Logical.SubActionWk (actEntryShift, actTyShiftSL)
import DHCore.Dep.Logical.Subst (closeToSubOk, logicalHasTypeSubstList)
import DHCore.Dep.Logical.SubstCompose (compSubLogTerms, compSubOk)
import DHCore.Dep.Logical.SubstId (hitWk, idSub, idSubLogTerms, wkSub, wkSubLogTerms)
import DHCore.Dep.Logical.SubstTyping (logicalAltsOkSubst, logicalAltsROkSubst, logicalHasTypeSubst, logicalLitBranchesSubst, logicalSlotsOkSubst)
import DHCore.Dep.Logical.Weaken (logicalAltsOkWk, logicalAltsROkWk, logicalHasTypeWk, logicalLitBranchesWk, logicalSlotsOkWk)
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Runtime test list for the Slice 13a small theorems.
smallTheoremTests :: List (Tuple2 String Bool)
smallTheoremTests =
    [ ("K is not convertible to S (combKNotConvS) and a lone combinator does not step (combNoStep)", testNontrivial)
    , ("K, W and Peirce's law are underivable in the closed BCI, BCK, BCIW and SK tiers (resource-semantics models)", testFiniteModels)
    , ("open System T reduction is locally confluent and confluent on strongly normalizing and well-typed terms", testSystemTConfluence)
    , ("a pair tau, sigma with the Girard law is inconsistent (girardCore)", testGirard)
    , ("single-insert weakening of the logical typing judgments (logicalHasTypeWk and its helpers)", testLogicalWeaken)
    , ("single-variable substitution in the logical typing judgments (logicalHasTypeSubst and its helpers)", testLogicalSubst)
    , ("constructor commutations of the list action at a general target length, and the open variable lookup (subOkVar)", testSubActionCon)
    , ("generic identity law of the list action on Tm4 (lawTm4, headTm4)", testSortedId)
    , ("sortedness combinators, the KernelSorted record and the logical results", testSortedLogical)
    , ("substitution preserves sortedness (generic)", testSortedSubst)
    , ("sortedness of result types: shift, unshift, lookup, instantiation (typeOf is a theorem)", testSortedResult)
    , ("identity typed list of a sorted context (idFixes, idSubSorted)", testSortedIdEntry)
    , ("identity law of the list action on kernel syntax for sorted values (idLawTy, idLawE, idLawK, idLawRArg)", testSortedIdKernel)
    , ("composition law of the list action for expressions and evidence (actEComp, actRArgComp)", testSubActionCompE)
    , ("helper commutations of the list action (tConApp, instTm, instTy, instCo, instRCo, lowerTy, mkRetFun)", testSubActionHelp)
    , ("list substitution theorem, closeToSubOk and composition of typed lists (Slice 13b-4 list level)", testSubList)
    , ("a recursor-shaped fixed point over Peano data is reducible (fixNatRed, fixNatRedN, Slice 15 D1)", testFixNat)
    ]

-- | The proofs are in the types, so the test only references them.
testNontrivial :: Bool
testNontrivial = case (combNoStepRef, combKNotConvSRef) of
    (_, _) -> True
  where
    combNoStepRef = combNoStep
    combKNotConvSRef = combKNotConvS

-- | The proofs are in the types, so the test only references them.
testFixNat :: Bool
testFixNat = case (natStepEq, forceNat) of
    (_, _) -> case fixNatRed of
        _ -> case fixNatRedN of
            _ -> True

-- | The proofs are in the types, so the test only references them.
testFiniteModels :: Bool
testFiniteModels = case (noBCIDerivK, noBCIDerivW, noBCKDerivW, noBCIWDerivK, noPeirceSK) of
    (_, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testSystemTConfluence :: Bool
testSystemTConfluence = case (fullTOpenLocalConfl, fullTOpenConfluentSN, fullTOpenTypedConfluent) of
    (_, _, _) -> True

-- | The proof is in the type, so the test only references it.
testGirard :: Bool
testGirard = case girardCore of
    _ -> True

-- | The proofs are in the types, so the test only references them.
testLogicalWeaken :: Bool
testLogicalWeaken = case (logicalHasTypeWk, logicalLitBranchesWk, logicalSlotsOkWk, logicalAltsOkWk, logicalAltsROkWk) of
    (_, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testLogicalSubst :: Bool
testLogicalSubst = case (logicalHasTypeSubst, logicalLitBranchesSubst, logicalSlotsOkSubst, logicalAltsOkSubst, logicalAltsROkSubst) of
    (_, _, _, _, _) -> True

{- | The proofs are in the types, so the test only references them. The
compiled instances check the identity and composition laws by 'Refl'.
-}
testSubList :: Bool
testSubList = case (logicalHasTypeSubstList, closeToSubOk, compSubOk, compSubLogTerms, actEntryShift, actTyShiftSL, hitWk, idSub, idSubLogTerms, wkSub, wkSubLogTerms, idZero, idOne, idFive, compInScope, compOutOfScope) of
    (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testSubActionCon :: Bool
testSubActionCon = case (actEAtLam, actEAtCase, actTyAtPi, actEAtShift, actTyAtShift, actEntryAtShift, subOkVar) of
    (_, _, _, _, _, _, _) -> True

testSubActionHelp :: Bool
testSubActionHelp = case (actTyAtConApp, actTyAtInstTm, actTyAtInstTy, actTyAtInstCo, actTyAtInstRCo, actTyAtLower, actTyAtRetFun) of
    _ -> True

-- | The proofs are in the types, so the test only references them.
testSubActionCompE :: Bool
testSubActionCompE = case (actEComp, actRArgComp) of
    (_, _) -> True

-- | The proofs are in the types, so the test only references them.
testSortedId :: Bool
testSortedId = case (lawTm4, headTm4, hitShiftN) of
    (_, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testSortedIdKernel :: Bool
testSortedIdKernel = case (idLawTy, idLawE, idLawK, idLawRArg, fixId, tgtId) of
    (_, _, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testSortedIdEntry :: Bool
testSortedIdEntry = case (idFixes, idSubSorted, idSubLogTermsSorted) of
    (_, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testSortedLogical :: Bool
testSortedLogical = case (kernelSorted, argOne, argUnder, argsCons, argsNil, sCon, sTail, sVar, sortedLogicalHasType, sortedLogicalType, sortedLogicalKind, sortedLogicalWfCtx) of
    (_, _, _, _, _, _, _, _, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testSortedResult :: Bool
testSortedResult = case (lookupSorted, sortedShift0, sortedUnshift, instTmSorted, instTySorted, instCoSorted, instRCoSorted, lowerTySorted) of
    _ -> True

-- | The proofs are in the types, so the test only references them.
testSortedSubst :: Bool
testSortedSubst = case (substSorted, substSortedTy, termReplSorted, typeReplSorted) of
    (_, _, _, _) -> True
