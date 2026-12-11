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
import DHCore.Dep.Eq (eqE)
import DHCore.Dep.Hilbert.FiniteModels (noBCIDerivK, noBCIDerivW, noBCIWDerivK, noBCKDerivW, noPeirceSK)
import DHCore.Dep.Hilbert.SystemTConfluence (fullTOpenConfluentSN, fullTOpenLocalConfl, fullTOpenTypedConfluent)
import DHCore.Dep.Logical.FixNat (LamB (..), arrsTy, fixNatRed, fixNatRedN, forceNat, natFixN, natStepEq, telLift)
import DHCore.Dep.Logical.FixNatFund (fixNatFund)
import DHCore.Dep.Logical.FixShape (NatFixParts (..), natFixParts)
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
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtLam, actEAtShift, actEntryAtShift, actTyAtPi, actTyAtShift)
import DHCore.Dep.Logical.Subst (subOkVar)
import DHCore.Dep.Logical.SubActionExamples (compInScope, compOutOfScope, idFive, idOne, idZero)
import DHCore.Dep.Logical.SubActionHelp (actTyAtConApp, actTyAtInstCo, actTyAtInstRCo, actTyAtInstTm, actTyAtInstTy, actTyAtLower, actTyAtRetFun)
import DHCore.Dep.Logical.SubActionWk (actEntryShift, actTyShiftSL)
import DHCore.Dep.Logical.Subst (closeToSubOk, logicalHasTypeSubstList)
import DHCore.Dep.Logical.SubstCompose (compSubLogTerms, compSubOk)
import DHCore.Dep.Logical.SubstId (hitWk, idSub, idSubLogTerms, wkSub, wkSubLogTerms)
import DHCore.Dep.Logical.SubstTyping (logicalAltsOkSubst, logicalAltsROkSubst, logicalHasTypeSubst, logicalLitBranchesSubst, logicalSlotsOkSubst)
import DHCore.Dep.Logical.Weaken (logicalAltsOkWk, logicalAltsROkWk, logicalHasTypeWk, logicalLitBranchesWk, logicalSlotsOkWk)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RCo (..), SlotTag (..), TermMode (..), Ty (..))
import Data.Nat.Dependent (Nat (..))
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
        ++ fixShapeTests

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
            _ -> case fixNatFund of
                _ -> True

{- | The D1 shape recognizer (PLAN Slice 15 D1, step 2) on hand-written
terms. Funext review 7a defines the controls. Each negative control is
one change to the term of @plus@.
-}
fixShapeTests :: List (Tuple2 String Bool)
fixShapeTests =
    [ ("D1 shape accepts plus", accepts (shapeOf (var 0) plusStep) (suc (EApp (var 0) (var 2))))
    , ("D1 shape accepts the -O0 form let ds = rec pred", accepts (shapeOf (var 0) (ELet TMultMany natArr (EApp (var 3) (var 0)) (suc (EApp (var 0) (var 2))))) (ELet TMultMany natArr (var 0) (suc (EApp (var 0) (var 3)))))
    , ("D1 shape accepts a cast around rec pred", accepts (shapeOf (var 0) (suc (EApp (ECast (EApp (var 3) (var 0)) (CoRefl natArr)) (var 1)))) (suc (EApp (ECast (var 0) (CoRefl natArr)) (var 2))))
    , ("D1 shape accepts ECastR (rec pred) g", accepts (shapeOf (var 0) (suc (EApp (ECastR (EApp (var 3) (var 0)) (RCoRefl natArr)) (var 1)))) (suc (EApp (ECastR (var 0) (RCoRefl natArr)) (var 2))))
    , ("D1 shape accepts rec pred under a term binder", accepts (shapeOf (var 0) (ELam ModeP TMultMany natT underCall)) (ELam ModeP TMultMany natT underIh))
    , ("D1 shape accepts rec pred under a type binder", accepts (shapeOf (var 0) (ETLam ModeP KType underCall)) (ETLam ModeP KType underIh))
    , ("D1 shape accepts rec pred under a coercion binder", accepts (shapeOf (var 0) (ECoLam natT natT underCall)) (ECoLam natT natT underIh))
    , ("D1 shape accepts rec pred in the ECaseR index (TVar ih)", accepts (shapeOf (var 0) (ECaseR TMultMany (TTm (EApp (var 3) (var 0))) (EApp (var 3) (var 0)) (CoRefl natT) natT [var 1])) (ECaseR TMultMany (TVar Zero) (var 0) (CoRefl natT) natT [var 2]))
    , ("D1 shape rejects rec x", rejects (shapeOf (var 0) (suc (EApp (EApp (var 3) (var 2)) (var 1)))))
    , ("D1 shape rejects rec (S pred)", rejects (shapeOf (var 0) (suc (EApp (EApp (var 3) (suc (var 0))) (var 1)))))
    , ("D1 shape rejects rec in the zero branch", rejects (shapeOf (EApp (EApp (var 2) (var 1)) (var 0)) plusStep))
    , ("D1 shape rejects let r = rec in r pred", rejects (shapeOf (var 0) (ELet TMultMany funT (var 3) (suc (EApp (EApp (var 0) (var 1)) (var 2))))))
    , ("D1 shape rejects map rec xs", rejects (shapeOf (var 0) (EApp (EApp (var 4) (var 3)) (var 1))))
    , ("D1 shape rejects half", rejects (shapeOf (var 0) (ECase TMultMany (var 0) natT [ECon Zero Zero [] [] [] [] [], ELam ModeP TMultMany natT (suc (EApp (EApp (var 4) (var 0)) (var 2)))])))
    , ("D1 shape rejects a Stream producer", rejects (EFix natArr (ELam ModeP TMultMany natT (ECon (Succ Zero) Zero [] [TagTm, TagTm] [] [] [var 0, EApp (var 1) (suc (var 0))]))))
    , ("D1 shape rejects the mkSingleFixCombinator form", rejects (EFix natArr (EApp (var 1) (var 0))))
    , ("D1 shape rejects rec x in a coercion", rejects (shapeOf (var 0) (ECast plusStep (CoRefl (TTm (EApp (var 3) (var 2)))))))
    , ("D1 shape rejects rec x in a type", rejects (shapeOf (var 0) (ELet TMultMany (TTm (EApp (var 3) (var 2))) (var 1) (suc (var 0)))))
    , ("D1 shape rejects rec x in the ECaseR index", rejects (shapeOf (var 0) (ECaseR TMultMany (TTm (EApp (var 3) (var 2))) (var 0) (CoRefl natT) natT [var 1])))
    , ("D1 shape rejects rec x in the ECaseR coercion", rejects (shapeOf (var 0) (ECaseR TMultMany natT (var 0) (CoRefl (TTm (EApp (var 3) (var 2)))) natT [var 1])))
    , ("D1 shape rejects (ECastR rec g) pred", rejects (shapeOf (var 0) (suc (EApp (EApp (ECastR (var 3) (RCoRefl funT)) (var 0)) (var 1)))))
    , ("D1 shape rejects rec (ECastR pred g)", rejects (shapeOf (var 0) (suc (EApp (EApp (var 3) (ECastR (var 0) (RCoRefl natT))) (var 1)))))
    , ("D1 shape rejects rec y under a coercion binder, y at the unshifted index of pred", rejects (shapeOf (var 0) (ECoLam natT natT (EApp (EApp (var 4) (var 0)) (var 2)))))
    , ("D1 rule: plus is natFixN of its parts (eqE)", plusIsNatFixN)
    , ("D1 rule: plus has the arrow type of LTyFixNat", funT == arr natT (arrsTy plusCbs natT))
    , ("D1 shape accepts rec Z in mp", accepted (fixOf (TTm (EApp (var 0) zero)) TMultMany natT TMultMany natT))
    , ("D1 shape accepts rec x in q", accepted (fixOf TMultMany (TTm recX) natT TMultMany natT))
    , ("D1 shape accepts rec x in r", accepted (fixOf TMultMany TMultMany (TTm recX) TMultMany natT))
    , ("D1 shape accepts rec x in mp2", accepted (fixOf TMultMany TMultMany natT (TTm recX) natT))
    , ("D1 shape accepts rec x in a2", accepted (fixOf TMultMany TMultMany natT TMultMany (TTm recX)))
    ]
  where
    natT = TCon Zero
    arr = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany
    natArr = arr natT natT
    funT = arr natT natArr
    suc p = ECon Zero (Succ Zero) [] [TagTm] [] [] [p]
    -- The step branch of plus: pred, m, x and rec are at 0, 1, 2 and 3.
    plusStep = suc (EApp (EApp (var 3) (var 0)) (var 1))
    -- The call rec pred m under one binder, and its step part.
    underCall = EApp (EApp (var 4) (var 1)) (var 2)
    underIh = EApp (var 1) (var 3)
    -- Two leading lambdas, x and m, around a case on x. In the zero branch,
    -- m, x and rec are at 0, 1 and 2.
    shapeOf z t = EFix funT (ELam ModeP TMultMany natT (ELam ModeP TMultMany natT (ECase TMultMany (var 1) natT [z, ELam ModeP TMultMany natT t])))
    stepOf e = case natFixParts e of
        Just (MkNatFixParts _ _ _ _ _ _ _ _ _ _ _ s) -> Just s
        Nothing -> Nothing
    accepts e s = stepOf e == Just s
    rejects e = stepOf e == Nothing
    accepted e = stepOf e /= Nothing
    -- D1 step 3: the term of plus is natFixN of these parts.
    plusCbs = [MkLamB ModeP TMultMany natT]
    plusIsNatFixN = sameE (shapeOf (var 0) plusStep) (natFixN Zero funT ModeP TMultMany (telLift (Succ Zero) plusCbs) TMultMany natT (var 0) ModeP TMultMany natT (suc (EApp (var 0) (var 2))))
    sameE x y = case eqE x y of
        Just _ -> True
        Nothing -> False
    -- Controls: rec in the parts that natFixN takes without a change. The
    -- kernel premise 'HasType' of LTyFixNat types them, and no logical
    -- premise and no step of the semantic proof uses them.
    zero = ECon Zero Zero [] [] [] [] []
    recX = EApp (var 2) (var 1)
    fixOf mp q r mp2 a2 = EFix funT (ELam ModeP mp natT (ELam ModeP TMultMany natT (ECase q (var 1) r [var 0, ELam ModeP mp2 a2 plusStep])))
    var i = EVar (ix i)
    ix :: Int -> Nat
    ix 0 = Zero
    ix i = Succ (ix (i - 1))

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
