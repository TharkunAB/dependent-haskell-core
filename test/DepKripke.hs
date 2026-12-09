{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for the Slice 13b weakenings
("DHCore.Dep.Logical.Wk").

The compile-time checks are closed instances of the action and of the
composition law. They are not proofs of the laws. The runtime checks
compare 'wkVarAt' with logrel-mltt @wkVar@ and test the composition law on
all small weakenings. See Note [Weakenings as one type] in
"DHCore.Dep.Logical.Wk".
-}
module DepKripke (kripkeTests) where

import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.EraseThm (RTerm (..), substRTerm (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstR (..), psubstRApplyOrdNil, psubstRCons, psubstRNil)
import DHCore.Dep.Fresh (FreshTy (..), LetIndexOk (..))
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalHasType0)
import DHCore.Dep.Logical.FixNatAct (actLamsE, actNatCaseAt, actNatFixN)
import DHCore.Dep.Logical.NbE (SubList (..), logicalRegularity0)
import DHCore.Dep.Logical.Neutral (fieldsStuckNoStep, forceNeVal, neStuck, neWkOk, readyNotStuck)
import DHCore.Dep.Logical.Open.Canonical (fieldsStuckClosed, logicalCanonicalDataO, neClosed, red0ConAppClosed)
import DHCore.Dep.Logical.Open.Elim (elimRedArr, elimRedBox, forceMuData, reify0, reify1)
import DHCore.Dep.Logical.Open.EraseRel (PEList (..), ProofErased (..), peErase, relCast, relExpandR, relExpandS)
import DHCore.Dep.Logical.Open.EraseSound (Obs (..), Observed (..), ObservedR (..), RObs (..), RObsList (..), SObs (..), SObsList (..), SomePE (..), eqObs, eraseProofCasesL, eraseSoundB, eraseSoundFO, firstOrder)
import DHCore.Dep.Logical.Open.FixNat (actNatFix, actNatLam, actNatUnfold, fixNatRedO, forceNatO, natIndO, natNeApp, natRedAt)
import DHCore.Dep.Logical.Open.FixNatFund (fixNatFundO, natSuccO, natZeroO, telO)
import DHCore.Dep.Logical.Open.FixNatN (fixNatRedNO, natLeafRedO, natStepEqNO, natTelO, wkNatLeafO)
import DHCore.Dep.Logical.Open.FundBase (logicalRuntimeSubstList, semSubExt, semSubVar, worldHere)
import DHCore.Dep.Logical.Open.FundCase (fundCaseLitO, fundCaseMatchO, litBranchO, reflectAtO)
import DHCore.Dep.Logical.Open.FundCoer (coSkelO, fundCastO, fundCastRO, fundCoAppO, fundCoAppRO, fundCoLamO, fundCoLamRO, rcoSkelO)
import DHCore.Dep.Logical.Open.FundData (evalSlotsO, fundCaseO, fundCaseRO, fundConO, logicalKArgsSubstList)
import DHCore.Dep.Logical.Open.FundErase (NoResult (..), fundE, fundE1, peIs)
import DHCore.Dep.Logical.Open.FundEraseBase (FundE (..), FundE1 (..), RelSub (..), elimRelArr, elimRelBox, elimRelCoArr, elimRelCoArrR, relSubToSubOk, relSubVar)
import DHCore.Dep.Logical.Open.FundEraseL1 (
    elimRelE1All,
    elimRelE1AllIdx,
    elimRelE1Arr,
    elimRelE1CoArr,
    elimRelE1CoArrR,
    elimRelE1Pi,
    fund0To1E,
    fundAppE1,
    fundAppRE1,
    fundCoAppE1,
    fundCoAppRE1,
    fundCoLamE1,
    fundCoLamRE1,
    fundLamE1,
    fundLamRE1,
    fundTAppIdxE1,
    fundTAppTypeE1,
    fundTLamIdxE1,
    fundTLamTypeE1,
    fundVarE1,
 )
import DHCore.Dep.Logical.Open.FundEraseTerm (fundAbsurdE, fundAppE, fundAppRE, fundCastE, fundCastRE, fundCoAppE, fundCoAppRE, fundCoLamE, fundCoLamRE, fundLamE, fundLamRE, fundLitE, fundMatchE, fundMultManyE, fundMultMulE, fundMultOneE, fundTAppIdxE, fundTLamIdxE, fundVarE, fundVarRE, fundVarTRE)
import DHCore.Dep.Logical.Open.FundLeaf (fund0To1O, fundAbsurdO, fundLitO, fundMatchO, fundMultManyO, fundMultMulO, fundMultOneO, fundVarO, fundVarRO, fundVarTRO)
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime, freshInstLower, fundAppO, fundAppRO, fundLamO, fundLamRO, fundLetO, redAtExpandO, redAtToRed1O)
import DHCore.Dep.Logical.Open.FundType (fundTAppIdxO, fundTAppTypeO, fundTLamIdxO, fundTLamTypeO)
import DHCore.Dep.Logical.Open.Fundamental (fundAltsO, fundAltsRO, fundLitsO, fundSlotsO, fundamentalO, logicalWhnf, logicalWhnfClosed)
import DHCore.Dep.Logical.Open.Inhabited (Inh (..), inh)
import DHCore.Dep.Logical.Open.Mono (monoMuData, monoRed0, monoRed1)
import DHCore.Dep.Logical.Open.Regularity (red1ToRed0)
import DHCore.Dep.Logical.Open.Relation (castClosedArr, castClosedMatch, fromInterpPos, red1Expand, toInterpPos)
import DHCore.Dep.Logical.Open.SemSub (semSubId, semSubShift, semSubToSubOk, semSubWk, wkActE, wkActEntry, wkActKind, wkActTy)
import DHCore.Dep.Logical.Open.WhnfSorted (logicalWhnfSorted)
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Skeleton (coPreservesSkelOpen, rcoPreservesSkelOpen, skel0)
import DHCore.Dep.Logical.SubActionAlt (actArgsAtConsCo, actArgsAtConsTy, actArgsAtTyArgs, actEAtBranchAt, actTyAtAltTy, actTyAtFreshZero, actTyAtGAltTy, actTyAtSubstParamsD, actTysAtRevTys, sameLenActFieldPis)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType (..), LogicalKind (..), LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (Wk (..), compWk (..), compWkOk, wkCompE, wkCompEntry, wkCompTy, wkOkChain (..), wkTyAt (..), wkVarAt (..))
import DHCore.Dep.Logical.WkInst (skelWkOk, wkAltTy, wkGAltTy, wkInstTm, wkInstTy, wkTConApp)
import DHCore.Dep.Logical.WkStep (nonCastWkOk, readyWkAt, stepsWkOk, valueWkOk)
import DHCore.Dep.Logical.WkTyping (hasTypeWkOk, logicalHasTypeWkOk, logicalKindWkOk, logicalSlotsOkWkOk, lookupWkOk)
import DHCore.Dep.Prim (PrimTy (..))
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), RoleTable, Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), Kind (..), MatchFlag (..), SlotTag (..), TermMode (..), Ty (..), tConApp)
import DHCore.Dep.Typing (Entry (..), HasKind (KMultMany, KTm), HasType (TyMatch), LookupEntry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3)

-- | Instance: @lift (step id)@ keeps variable 0.
liftStepVar0 :: wkVarAt (WkLift (WkStep WkId)) Zero Zero :~: Zero
liftStepVar0 = Refl

-- | Instance: @lift (step id)@ sends variable 1 to variable 2.
liftStepVar1 :: wkVarAt (WkLift (WkStep WkId)) Zero (Succ Zero) :~: Succ (Succ Zero)
liftStepVar1 = Refl

-- | Instance of the identity law under a lift: @lift id@ does not change a type.
liftIdTy :: wkTyAt (WkLift WkId) Zero (TVar (Succ Zero)) :~: TVar (Succ Zero)
liftIdTy = Refl

-- | Instance of 'compWk' in the Lift after Step case.
compLiftStep :: compWk (WkLift (WkStep WkId)) (WkStep WkId) :~: WkStep (WkStep WkId)
compLiftStep = Refl

-- | Instance of the composition law in the Lift after Step case, on a type with a binder.
compLiftStepTy ::
    wkTyAt (compWk (WkLift (WkStep WkId)) (WkStep WkId)) Zero (TCoArr (TVar Zero) (TVar (Succ Zero)) (TVar (Succ (Succ Zero))))
        :~: wkTyAt (WkLift (WkStep WkId)) Zero (wkTyAt (WkStep WkId) Zero (TCoArr (TVar Zero) (TVar (Succ Zero)) (TVar (Succ (Succ Zero)))))
compLiftStepTy = Refl

-- | logrel-mltt @wkVar@ (Definition/Untyped.agda), as a reference.
refWkVar :: Wk -> Nat -> Nat
refWkVar WkId x = x
refWkVar (WkStep w) x = Succ (refWkVar w x)
refWkVar (WkLift _) Zero = Zero
refWkVar (WkLift w) (Succ x) = Succ (refWkVar w x)

-- | All weakenings with at most @n@ constructors above 'WkId'.
smallWks :: Nat -> List Wk
smallWks Zero = [WkId]
smallWks (Succ n) = WkId : concatMap (\w -> [WkStep w, WkLift w]) (smallWks n)

-- | Sample variables and cutoffs @0..3@.
smallNats :: List Nat
smallNats = [Zero, Succ Zero, Succ (Succ Zero), Succ (Succ (Succ Zero))]

-- | Sample types with free variables at and above a binder.
sampleTys :: List Ty
sampleTys =
    [ TVar Zero
    , TVar (Succ (Succ Zero))
    , TCoArr (TVar Zero) (TVar (Succ Zero)) (TVar (Succ (Succ Zero)))
    ]

-- | 'wkVarAt' at cutoff 0 agrees with logrel-mltt @wkVar@.
testWkVarRef :: Bool
testWkVarRef = and [wkVarAt w Zero x == refWkVar w x | w <- smallWks (Succ (Succ (Succ Zero))), x <- smallNats]

-- | The composition law holds on all small weakenings, cutoffs and sample types.
testWkCompSamples :: Bool
testWkCompSamples =
    and
        [ wkTyAt (compWk w1 w2) c t == wkTyAt w1 c (wkTyAt w2 c t)
        | w1 <- smallWks (Succ (Succ (Succ Zero)))
        , w2 <- smallWks (Succ (Succ (Succ Zero)))
        , c <- smallNats
        , t <- sampleTys
        ]

-- | Force the compile-time instances.
testInstances :: Bool
testInstances = case (liftStepVar0, liftStepVar1, liftIdTy, compLiftStep, compLiftStepTy) of
    (Refl, Refl, Refl, Refl, Refl) -> True

-- | The proofs are in the types, so the test only references them.
testWkLaws :: Bool
testWkLaws = case (wkCompTy, wkCompE, wkCompEntry, compWkOk, wkOkChain) of
    (_, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testWkTyping :: Bool
testWkTyping = case (lookupWkOk, logicalKindWkOk, logicalHasTypeWkOk, logicalSlotsOkWkOk) of
    (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testWkInst :: Bool
testWkInst = case (wkInstTm, wkInstTy, wkTConApp, wkGAltTy, wkAltTy, skelWkOk) of
    (_, _, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testNeutral :: Bool
testNeutral = case (neStuck, fieldsStuckNoStep, readyNotStuck, neWkOk) of
    (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testWkStep :: Bool
testWkStep = case (stepsWkOk, nonCastWkOk, valueWkOk, readyWkAt, hasTypeWkOk) of
    (_, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenRelation :: Bool
testOpenRelation = case (forceNeVal, castClosedMatch, castClosedArr, toInterpPos, fromInterpPos, red1Expand) of
    (_, _, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenMono :: Bool
testOpenMono = case (monoMuData, monoRed0, monoRed1) of
    (_, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenElim :: Bool
testOpenElim = case (elimRedArr, elimRedBox, forceMuData, reify0, reify1) of
    (_, _, _, _, _) -> True

-- | The proof is in the type, so the test only references it.
testOpenRegularity :: Bool
testOpenRegularity = case (red1ToRed0, logicalRegularity0) of
    (_, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFixNat :: Bool
testOpenFixNat = case (actNatFix, actNatLam, actNatUnfold, forceNatO, natIndO, natNeApp, natRedAt, fixNatRedO) of
    (_, _, _, _, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testFixNatAct :: Bool
testFixNatAct = case (actLamsE, actNatCaseAt, actNatFixN) of
    (_, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFixNatFund :: Bool
testOpenFixNatFund = case (telO, natZeroO, natSuccO, fixNatFundO) of
    (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFixNatN :: Bool
testOpenFixNatN = case (natStepEqNO, wkNatLeafO, natLeafRedO, natTelO, fixNatRedNO) of
    (_, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenListD :: Bool
testOpenListD = case (wkActE, wkActTy, wkActKind, wkActEntry) of
    (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenSemSub :: Bool
testOpenSemSub = case (semSubToSubOk, semSubShift, semSubWk, semSubId) of
    (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFundBase :: Bool
testOpenFundBase = case (worldHere, semSubVar, semSubExt, logicalRuntimeSubstList, coPreservesSkelOpen, rcoPreservesSkelOpen) of
    (_, _, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFundamental :: Bool
testOpenFundamental = case (fundamentalO, fundAltsO, fundAltsRO, fundSlotsO, fundLitsO) of
    (_, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenCanonical :: Bool
testOpenCanonical = case (neClosed, fieldsStuckClosed, red0ConAppClosed, logicalCanonicalDataO) of
    (_, _, _, _) -> True

-- | The answer of 'inh': 0 for Yes, 2 for Unknown.
inhTag :: Inh sig t -> Int
inhTag (InhYes _ _) = 0
inhTag InhUnknown = 2

{- | 'inh' at a signature with Void (0), Nat (1), @data Bad = MkBad Bad@ (2),
@data Box a = MkBox a@ (3), a type whose only constructor has an equality
slot (4), and a type with a nullary constructor and a constructor with an
equality slot (5).
-}
inhTags :: foreach (sig :: Sig) -> List Int
inhTags sig =
    [ inhTag (inh sig (TCon (Succ Zero)))
    , inhTag (inh sig (tConApp (Succ (Succ (Succ Zero))) [tConApp (Succ (Succ (Succ Zero))) [tConApp (Succ (Succ (Succ Zero))) [TCon (Succ Zero)]]]))
    , inhTag (inh sig (TPrim PInt))
    , inhTag (inh sig (TCon (Succ (Succ (Succ (Succ Zero))))))
    , inhTag (inh sig (TCon Zero))
    , inhTag (inh sig (TCon (Succ (Succ Zero))))
    , inhTag (inh sig (tConApp (Succ (Succ (Succ Zero))) [TCon Zero]))
    , inhTag (inh sig (TCon (Succ (Succ (Succ (Succ (Succ Zero)))))))
    , inhTag (inh sig (tConApp (Succ (Succ (Succ Zero))) [TCon (Succ (Succ (Succ (Succ (Succ Zero)))))]))
    , inhTag (inh sig (TPrim PChar))
    ]

{- | Yes: Nat, @Box (Box (Box Nat))@ and Int#. Unknown: the equality type,
Void, Bad, @Box Void@, the type with an equality slot in one constructor,
@Box@ of that type, and Char#. See Note [Closed inhabitation] in
"DHCore.Dep.Logical.Open.Inhabited".
-}
testInh :: Bool
testInh =
    inhTags
        [ MkDecl [] []
        , MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon (Succ Zero))]]
        , MkDecl [] [MkCon [SField TMultMany (TCon (Succ (Succ Zero)))]]
        , MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]]
        , MkDecl [] [MkCon [SEq (MkEqn (TCon (Succ Zero)) (TCon Zero))]]
        , MkDecl [] [MkCon [], MkCon [SEq (MkEqn (TCon (Succ Zero)) (TCon Zero))]]
        ]
        == [0, 0, 0, 2, 2, 2, 2, 2, 2, 2]

-- | The number of steps in a reduction.
starLen :: Star step a b -> Int
starLen StarRefl = 0
starLen (StarStep _ rest) = 1 + starLen rest

-- | The number of source steps in an observation, with the fields.
sobsSteps :: SObs sig e o -> Int
sobsSteps (SObsCon st fs) = starLen st + sobsListSteps fs
sobsSteps (SObsLit st) = starLen st
sobsSteps (SObsMatch st) = starLen st
sobsSteps (SObsCast st o) = starLen st + sobsSteps o
sobsSteps (SObsCastR st o) = starLen st + sobsSteps o

-- | 'sobsSteps' over the fields.
sobsListSteps :: SObsList sig es os -> Int
sobsListSteps SObsNil = 0
sobsListSteps (SObsCons o os) = sobsSteps o + sobsListSteps os

-- | The number of runtime steps in an observation, with the fields.
robsSteps :: RObs r o -> Int
robsSteps (RObsCon st fs) = starLen st + robsListSteps fs
robsSteps (RObsLit st) = starLen st

-- | 'robsSteps' over the fields.
robsListSteps :: RObsList rs os -> Int
robsListSteps RObsNil = 0
robsListSteps (RObsCons o os) = robsSteps o + robsListSteps os

{- | Check a closed term, recognize its logical derivation, and observe it
with 'eraseSoundFO'. 'Nothing' if the check or the recognition fails;
@Just Nothing@ if the type is not first-order; else the observation and the
numbers of source and runtime steps.
-}
eraseObs :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Maybe (Tuple3 Obs Int Int))
eraseObs sig e = case checkClosed sig e of
    Nothing -> Nothing
    Just (Checked ws a d) -> case checkLogicalSig sig of
        Nothing -> Nothing
        Just ls -> case inferLeastRoles sig ws of
            HasLeastRoles rt lr -> case recognizeLogicalHasType0 sig e a d of
                Nothing -> Nothing
                Just dl -> case firstOrder sig rt eraseFuel (skel0 sig rt a) of
                    Nothing -> Just Nothing
                    Just fo -> case eraseSoundFO sig rt ws ls lr e a fo dl of
                        Observed o so ro -> Just (Just (o, sobsSteps so, robsSteps ro))

-- | The fuel of 'firstOrder' in the tests: 16.
eraseFuel :: Nat
eraseFuel = iterate Succ Zero !! 16

-- | Nat at index 0 (@Z@, @S n@) and @Box a@ at index 1 (@MkBox a@).
eraseSig :: List Decl
eraseSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]]
    ]

-- | @Z@ in 'eraseSig'.
eraseZ :: Expr
eraseZ = ECon Zero Zero [] [] [] [] []

-- | @S x@ in 'eraseSig'.
eraseS :: Expr -> Expr
eraseS x = ECon Zero (Succ Zero) [] [TagTm] [] [] [x]

-- | @MkBox \@Nat x@ in 'eraseSig'.
eraseBox :: Expr -> Expr
eraseBox x = ECon (Succ Zero) Zero [TCon Zero] [TagTm] [] [] [x]

-- | A function on Nat with the given body.
eraseLam :: Expr -> Expr
eraseLam = ELam ModeP TMultMany (TCon Zero)

{- | 'eraseSoundFO' on @(\\x. S x) (S Z)@, @S ((\\x. x) Z)@ and
@MkBox ((\\x. S x) Z)@ gives the observations @S (S Z)@, @S Z@ and
@MkBox (S Z)@ (runtime tags 1 for Nat and 2 for Box), with source and
runtime steps. The Box case has a field at a base skeleton ('FOPBase').
At @\\x. x@ the type is a function type, so it is not first-order. See
Note [Erasure soundness] in "DHCore.Dep.Logical.Open.EraseSound".
-}
testEraseSound :: Bool
testEraseSound =
    let s1 = OCon (Succ Zero) (Succ Zero)
        z1 = OCon (Succ Zero) Zero []
        box o = OCon (Succ (Succ Zero)) Zero [o]
        observes o e = case eraseObs eraseSig e of
            Just (Just (o', ns, nr)) -> eqObs o o' && ns > 0 && nr > 0
            _ -> False
        notFirstOrder e = case eraseObs eraseSig e of
            Just Nothing -> True
            _ -> False
     in observes (s1 [s1 [z1]]) (EApp (eraseLam (eraseS (EVar Zero))) (eraseS eraseZ))
            && observes (s1 [z1]) (eraseS (EApp (eraseLam (EVar Zero)) eraseZ))
            && observes (box (s1 [z1])) (eraseBox (EApp (eraseLam (eraseS (EVar Zero))) eraseZ))
            && notFirstOrder (eraseLam (EVar Zero))

{- | 'psubstR' on open entries: the entry @RVar 0@ under a binder becomes
@RVar 1@ (no capture), a variable past the end moves down by the length
of the list, and one instance of 'psubstRCons' evaluates on both sides.
See Note [Parallel runtime substitution] in
"DHCore.Dep.EraseThm.RuntimePSubst".
-}
testRuntimePSubst :: Bool
testRuntimePSubst = case (psubstRNil, psubstRCons, psubstRApplyOrdNil) of
    (_, _, _) ->
        let v n = RVar n
            one = Succ Zero
            two = Succ one
            five = Succ (Succ (Succ two))
            a = v five
            es = [v Zero]
            t = RApp (v Zero) (RLam (RApp (v Zero) (v two)))
         in psubstR Zero [v Zero] (RLam (v one)) == RLam (v one)
                && psubstR Zero [RAbsurd] (v two) == v one
                && substRTerm Zero a (psubstR one es t) == psubstR Zero (a : es) t
                && psubstR Zero (a : es) t == RApp a (RLam (RApp (v Zero) (v one)))

-- | The proofs are in the types, so the test only references them.
testEraseRel :: Bool
testEraseRel = case (relCast, relExpandS, relExpandR, peErase) of
    (_, _, _, _) -> True

{- | 'fundMultMulE' as a 'FundE' result at the erasures of @One@ and
@Many@. The runtime indices of the factors occur in the result only
under 'psubstR', which is not injective. Thus this definition type
checks only if the lemma takes the indices as arguments.
-}
fundMultMulAt :: FundE sig rt [] (EMultMul EMultOne EMultMany) TMultiplicity (RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [RCon Zero (Succ (Succ Zero)) [] [], RCon Zero (Succ (Succ (Succ Zero))) [] []])
fundMultMulAt = FundE (\sl _ rs -> fundMultMulE sl EMultOne EMultMany (RCon Zero (Succ (Succ Zero)) [] []) (RCon Zero (Succ (Succ (Succ Zero))) [] []) rs)

{- | The proofs are in the types, so the test references the lemmas. It
also applies 'fundMultMulAt' at the empty substitution.
-}
testFundEraseTerm :: Bool
testFundEraseTerm = case (relSubToSubOk, relSubVar, elimRelArr, elimRelBox, elimRelCoArr, elimRelCoArrR) of
    (_, _, _, _, _, _) -> case (fundVarE, fundVarRE, fundVarTRE, fundMatchE, fundMultOneE, fundMultManyE, fundMultMulE, fundLitE, fundAbsurdE) of
        (_, _, _, _, _, _, _, _, _) -> case (fundLamE, fundLamRE, fundAppE, fundAppRE, fundTLamIdxE, fundTAppIdxE) of
            (_, _, _, _, _, _) -> case (fundCoLamE, fundCoLamRE, fundCoAppE, fundCoAppRE, fundCastE, fundCastRE) of
                (_, _, _, _, _, _) -> case fundMultMulAt of
                    FundE f -> f SLNil [] RSubNil `seq` True

{- | The polymorphic identity at Level 1 as a 'FundE1' result, built
from 'fundTLamTypeE1', 'fundLamE1' and 'fundVarE1'. The runtime indices occur in the results only under 'psubstR', which is not
injective. Thus this definition type checks only if the lemmas take the
indices as arguments.
-}
fundIdAt ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    FundE1
        sig
        rt
        []
        (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero)))
        (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
        (RBox (RLam (RVar Zero)))
fundIdAt sig rt =
    FundE1
        ( \sl rl rs ->
            fundTLamTypeE1
                sig
                rt
                sl
                rl
                ModeP
                (ELam ModeP TMultMany (TVar Zero) (EVar Zero))
                (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))
                (RLam (RVar Zero))
                rs
                ( FundE1
                    ( \sl1 rl1 rs1 ->
                        fundLamE1
                            sig
                            rt
                            [EType KType]
                            sl1
                            rl1
                            ModeP
                            TMultMany
                            (TVar Zero)
                            (EVar Zero)
                            (TVar (Succ Zero))
                            (RVar Zero)
                            rs1
                            (LKVarT EHere)
                            (FreshTyFlag Zero (TVar (Succ Zero)) Refl)
                            (FundE1 (\sl2 _ rs2 -> fundVarE1 [ETerm (TVar Zero), EType KType] sl2 Zero rs2 EHere))
                    )
                )
        )

{- | The proofs are in the types, so the test references the Level 1
lemmas. It also applies 'fundIdAt' at the empty substitution.
-}
testFundEraseL1 :: Bool
testFundEraseL1 = case (elimRelE1Arr, elimRelE1Pi, elimRelE1AllIdx, elimRelE1All, elimRelE1CoArr, elimRelE1CoArrR) of
    (_, _, _, _, _, _) -> case (fundVarE1, fund0To1E, fundLamE1, fundLamRE1, fundAppE1, fundAppRE1) of
        (_, _, _, _, _, _) -> case (fundTLamIdxE1, fundTLamTypeE1, fundTAppIdxE1, fundTAppTypeE1) of
            (_, _, _, _) -> case (fundCoLamE1, fundCoLamRE1, fundCoAppE1, fundCoAppRE1) of
                (_, _, _, _) -> case fundIdAt eraseSig [] of
                    FundE1 f -> f SLNil [] RSubNil `seq` True

-- | 'eraseSig' with @Unit@ at index 2: one constructor without fields.
fundEraseSig :: List Decl
fundEraseSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]]
    , MkDecl [] [MkCon []]
    ]

{- | Run 'fundE' on a closed term with the given erasure. Apply a result
at the empty substitution and force it. 'Nothing': the term does not
check at Level 0. @Just Nothing@: a result. @Just (Just nr)@: no result.
-}
fundEraseRun :: foreach (sig :: Sig) (e :: Expr) -> ProofErased sig e r -> Maybe (Maybe NoResult)
fundEraseRun sig e pe = case checkClosed sig e of
    Nothing -> Nothing
    Just (Checked ws a d) -> case checkLogicalSig sig of
        Nothing -> Nothing
        Just ls -> case inferLeastRoles sig ws of
            HasLeastRoles rt lr -> case recognizeLogicalHasType0 sig e a d of
                Nothing -> Nothing
                Just dl -> case peIs e pe of
                    Is r -> case fundE sig rt ws ls lr [] e a r dl pe of
                        Left nr -> Just (Just nr)
                        Right (FundE f) -> f SLNil [] RSubNil `seq` Just Nothing

{- | 'fundE' on @(\\x. S x) (S Z)@ and on @case MkUnit of MkUnit -> Z@
with the ordinary erasure gives a result. The Pass C1 erasure of the
Unit case gives a result at the slot order @[]@ and 'C1Mismatch' at
@[TagTm]@. The Pass C1 erasure of @case MkBox Z of MkBox x -> x@ gives
'C1Mismatch', because the constructor has a field. See Note [Erasure
with proof cases] in "DHCore.Dep.Logical.Open.EraseRel". The terms are
written out in constructors, because the index of a 'ProofErased'
witness must match the term, and a helper such as 'eraseLam' does not
reduce in a type.
-}
testFundErase :: Bool
testFundErase =
    let result x = case x of
            Just Nothing -> True
            _ -> False
        c1 x = case x of
            Just (Just C1Mismatch) -> True
            _ -> False
     in result (fundEraseRun fundEraseSig (EApp (ELam ModeP TMultMany (TCon Zero) (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero])) (ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []])) (PEApp (PELam (PECon (PECons PEVar PENil))) (PECon (PECons (PECon PENil) PENil))))
            && result (fundEraseRun fundEraseSig (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []]) (PECase (PECon PENil) (PECons (PECon PENil) PENil)))
            && result (fundEraseRun fundEraseSig (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []]) (PECaseProof [] (PECon PENil) (PECon PENil)))
            && c1 (fundEraseRun fundEraseSig (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []]) (PECaseProof [TagTm] (PECon PENil) (PECon PENil)))
            && c1 (fundEraseRun fundEraseSig (ECase TMultMany (ECon (Succ Zero) Zero [TCon Zero] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]) (TCon Zero) [ELam ModeP TMultMany (TCon Zero) (EVar Zero)]) (PECaseProof [TagTm] (PECon (PECons (PECon PENil) PENil)) (PELam PEVar)))

-- | The kinding of @forall a. a -> a@ at Level 1.
kIdAll :: LogicalKind sig g L1 (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) KType
kIdAll = LKAllType (KTm TyMatch Refl) (LK0To1 (LKArr (KTm TyMatch Refl) KMultMany (LKVarT EHere) (LKVarT EHere)))

-- | The polymorphic identity @/\\a. \\x. x@ at Level 1.
dIdAll :: LogicalHasType sig g L1 (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
dIdAll =
    LTyTLamType
        (LK0To1 (LKArr (KTm TyMatch Refl) KMultMany (LKVarT EHere) (LKVarT EHere)))
        (LTyLam KMultMany (LKVarT EHere) (LTyVar EHere (LLiftedResult (LK0To1 (LKVarT (EThere EHere))))) (FreshTyFlag Zero (TVar (Succ Zero)) Refl))

-- | @let i = /\\a. \\x. x in i \@Multiplicity Many@: a Level 1 bound term and a Level 1 body.
dLetIdApp :: LogicalHasType sig [] L1 (ELet TMultMany (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (EApp (ETApp (EVar Zero) TMultiplicity) EMultMany)) TMultiplicity
dLetIdApp =
    LTyLet
        KMultMany
        kIdAll
        dIdAll
        (LTyApp (LTyTAppType (LTyVar EHere (LLiftedResult kIdAll)) LKMultiplicity) LTyMultMany)
        (FreshTyFlag Zero TMultiplicity Refl)
        LetIndexMany

-- | @let i = /\\a. \\x. x in Many@: a Level 1 bound term and a Level 0 body.
dLetIdDead :: LogicalHasType sig [] L0 (ELet TMultMany (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) EMultMany) TMultiplicity
dLetIdDead = LTyLet KMultMany kIdAll dIdAll LTyMultMany (FreshTyFlag Zero TMultiplicity Refl) LetIndexMany

{- | Run 'fundE' on a closed term with a given derivation at Level 0 and
the given erasure. The results are those of 'fundEraseRun'.
-}
fundERun0 :: foreach (sig :: Sig) (e :: Expr) (a :: Ty) -> LogicalHasType sig [] L0 e a -> ProofErased sig e r -> Maybe (Maybe NoResult)
fundERun0 sig e a dl pe = case wfSig sig of
    Nothing -> Nothing
    Just ws -> case checkLogicalSig sig of
        Nothing -> Nothing
        Just ls -> case inferLeastRoles sig ws of
            HasLeastRoles rt lr -> case peIs e pe of
                Is r -> case fundE sig rt ws ls lr [] e a r dl pe of
                    Left nr -> Just (Just nr)
                    Right (FundE f) -> f SLNil [] RSubNil `seq` Just Nothing

-- | 'fundERun0' at Level 1, with 'fundE1'.
fundERun1 :: foreach (sig :: Sig) (e :: Expr) (a :: Ty) -> LogicalHasType sig [] L1 e a -> ProofErased sig e r -> Maybe (Maybe NoResult)
fundERun1 sig e a dl pe = case wfSig sig of
    Nothing -> Nothing
    Just ws -> case checkLogicalSig sig of
        Nothing -> Nothing
        Just ls -> case inferLeastRoles sig ws of
            HasLeastRoles rt lr -> case peIs e pe of
                Is r -> case fundE1 sig rt ws ls lr [] e a r dl pe of
                    Left nr -> Just (Just nr)
                    Right (FundE1 f) -> f SLNil [] RSubNil `seq` Just Nothing

{- | A 'let' with a bound term at Level 1 gives a result: 'fundE1' on
'dLetIdApp' and 'fundE' on 'dLetIdDead'. The derivations are written by
hand, because the recognizer gives Level 0 derivations only.
-}
testFundEraseLet1 :: Bool
testFundEraseLet1 =
    let result x = case x of
            Just Nothing -> True
            _ -> False
     in result (fundERun1 fundEraseSig (ELet TMultMany (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (EApp (ETApp (EVar Zero) TMultiplicity) EMultMany)) TMultiplicity dLetIdApp (PELet (PETLam (PELam PEVar)) (PEApp (PETApp PEVar) PEMultMany)))
            && result (fundERun0 fundEraseSig (ELet TMultMany (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) EMultMany) TMultiplicity dLetIdDead (PELet (PETLam (PELam PEVar)) PEMultMany))

{- | Check a closed term, recognize its logical derivation, and observe it
with 'eraseSoundB' at the erasure that the function gives ('SomePE'
hides its runtime term). 'Nothing' if
the check or the recognition fails; @Just Nothing@ if the type is not
first-order; @Just (Just (Left nr))@ if 'fundE' gives no result; else the
observation and the numbers of source and runtime steps.
-}
eraseObsB :: foreach (sig :: Sig) (e :: Expr) -> (forall (a :: Ty). LogicalHasType sig [] L0 e a -> SomePE sig e) -> Maybe (Maybe (Either NoResult (Tuple3 Obs Int Int)))
eraseObsB sig e mkPe = case checkClosed sig e of
    Nothing -> Nothing
    Just (Checked ws a d) -> case checkLogicalSig sig of
        Nothing -> Nothing
        Just ls -> case inferLeastRoles sig ws of
            HasLeastRoles rt lr -> case recognizeLogicalHasType0 sig e a d of
                Nothing -> Nothing
                Just dl -> case firstOrder sig rt eraseFuel (skel0 sig rt a) of
                    Nothing -> Just Nothing
                    Just fo -> case mkPe dl of
                        SomePE pe -> case peIs e pe of
                            Is r -> case eraseSoundB sig rt ws ls lr e a r fo dl pe of
                                Left nr -> Just (Just (Left nr))
                                Right (ObservedR o so ro) -> Just (Just (Right (o, sobsSteps so, robsSteps ro)))

{- | 'eraseSoundB' at the ordinary erasure ('peErase') gives the
observations of 'testEraseSound', with source and runtime steps. On
@case MkUnit of MkUnit -> Z@, the ordinary erasure and the Pass C1 erasure
both give @Z@. The Pass C1 erasure has no runtime step, because it removes
the case. At the slot order @[TagTm]@ the Pass C1 erasure gives
'C1Mismatch'. See Note [Erasure soundness] in
"DHCore.Dep.Logical.Open.EraseSound".
-}
testEraseSoundB :: Bool
testEraseSoundB =
    let s1 = OCon (Succ Zero) (Succ Zero)
        z1 = OCon (Succ Zero) Zero []
        box o = OCon (Succ (Succ Zero)) Zero [o]
        observes o x = case x of
            Just (Just (Right (o', ns, nr))) -> eqObs o o' && ns > 0 && nr > 0
            _ -> False
        observesNoRuntimeStep o x = case x of
            Just (Just (Right (o', ns, nr))) -> eqObs o o' && ns > 0 && nr == 0
            _ -> False
        c1 x = case x of
            Just (Just (Left C1Mismatch)) -> True
            _ -> False
        notFirstOrder x = case x of
            Just Nothing -> True
            _ -> False
     in observes (s1 [s1 [z1]]) (eraseObsB eraseSig (EApp (eraseLam (eraseS (EVar Zero))) (eraseS eraseZ)) (SomePE . peErase))
            && observes (s1 [z1]) (eraseObsB eraseSig (eraseS (EApp (eraseLam (EVar Zero)) eraseZ)) (SomePE . peErase))
            && observes (box (s1 [z1])) (eraseObsB eraseSig (eraseBox (EApp (eraseLam (eraseS (EVar Zero))) eraseZ)) (SomePE . peErase))
            && notFirstOrder (eraseObsB eraseSig (eraseLam (EVar Zero)) (SomePE . peErase))
            && observes z1 (eraseObsB fundEraseSig (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []]) (\_ -> SomePE (PECase (PECon PENil) (PECons (PECon PENil) PENil))))
            && observesNoRuntimeStep z1 (eraseObsB fundEraseSig (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []]) (\_ -> SomePE (PECaseProof [] (PECon PENil) (PECon PENil))))
            && c1 (eraseObsB fundEraseSig (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []]) (\_ -> SomePE (PECaseProof [TagTm] (PECon PENil) (PECon PENil))))

{- | The pipeline of Pass C1: 'eraseProofCasesL' gives the erasure, and
'eraseSoundB' observes it. On @case MkUnit of MkUnit -> Z@ the pass uses
the proof case: the runtime term has no step. On @case MkBox Z of MkBox x
-> x@ the constructor has a field, so the pass keeps the case: the
runtime term takes steps. Both observe @Z@ and give no 'C1Mismatch'. See
Note [Erasure soundness] in "DHCore.Dep.Logical.Open.EraseSound".
-}
testEraseProofCases :: Bool
testEraseProofCases =
    let z1 = OCon (Succ Zero) Zero []
        observes noStep o x = case x of
            Just (Just (Right (o', ns, nr))) -> eqObs o o' && ns > 0 && (if noStep then nr == 0 else nr > 0)
            _ -> False
     in observes True z1 (eraseObsB fundEraseSig (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []]) (eraseProofCasesL fundEraseSig))
            && observes False z1 (eraseObsB fundEraseSig (ECase TMultMany (ECon (Succ Zero) Zero [TCon Zero] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]) (TCon Zero) [ELam ModeP TMultMany (TCon Zero) (EVar Zero)]) (eraseProofCasesL fundEraseSig))

-- | The proofs are in the types, so the test only references them.
testOpenWhnf :: Bool
testOpenWhnf = case (logicalWhnf, logicalWhnfClosed, logicalWhnfSorted) of
    (_, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFundTerm :: Bool
testOpenFundTerm = case (redAtExpandO, arrCodRuntime, fundLamO, fundAppO, redAtToRed1O) of
    (_, _, _, _, _) -> case (freshInstLower, fundLamRO, fundAppRO, fundLetO) of
        (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFundType :: Bool
testOpenFundType = case (fundTLamIdxO, fundTAppIdxO, fundTLamTypeO, fundTAppTypeO) of
    (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFundCoer :: Bool
testOpenFundCoer = case (fundCoLamO, fundCoLamRO, fundCoAppO, fundCoAppRO) of
    (_, _, _, _) -> case (coSkelO, rcoSkelO, fundCastO, fundCastRO) of
        (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFundCase :: Bool
testOpenFundCase = case (reflectAtO, fundCaseMatchO, litBranchO, fundCaseLitO) of
    (_, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFundData :: Bool
testOpenFundData = case (logicalKArgsSubstList, evalSlotsO, fundConO, fundCaseO, fundCaseRO) of
    (_, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testOpenFundLeaf :: Bool
testOpenFundLeaf = case (fundVarO, fundVarRO, fundVarTRO, fund0To1O, fundAbsurdO) of
    (_, _, _, _, _) -> case (fundMatchO, fundMultOneO, fundMultManyO, fundMultMulO, fundLitO) of
        (_, _, _, _, _) -> True

-- | The proofs are in the types, so the test only references them.
testSubActionAlt :: Bool
testSubActionAlt = case (actTyAtGAltTy, actTyAtAltTy, actTyAtSubstParamsD, actArgsAtTyArgs, actTysAtRevTys, actArgsAtConsTy, actArgsAtConsCo, actTyAtFreshZero, actEAtBranchAt, sameLenActFieldPis) of
    (_, _, _, _, _, _, _, _, _, _) -> True

-- | The Slice 13b weakening tests.
kripkeTests :: List (Tuple2 String Bool)
kripkeTests =
    [ ("Wk: closed instances of the action and of compWk reduce in types", testInstances)
    , ("Wk: wkVarAt at cutoff 0 agrees with logrel-mltt wkVar", testWkVarRef)
    , ("Wk: composition law on all weakenings of depth <= 3, cutoffs 0..3", testWkCompSamples)
    , ("Wk: composition laws and typed weakenings (wkComp*, compWkOk, wkOkChain)", testWkLaws)
    , ("WkTyping: logical judgments weaken along WkOk (folds of the single-insert lemmas)", testWkTyping)
    , ("WkInst: weakening moves into instantiation and the derived type forms; skel0 is invariant", testWkInst)
    , ("Neutral: a neutral term does not step (neStuck); neutral terms weaken along WkOk", testNeutral)
    , ("WkStep: reduction, values and kernel typing weaken along WkOk", testWkStep)
    , ("Open.Relation: the open relation, its cast closure and the InterpPos conversions", testOpenRelation)
    , ("Open.Mono: the open relation is monotone along a World", testOpenMono)
    , ("Open.Elim: cast closure, forcing, the Level-0 eliminators, reflection and reification at a context", testOpenElim)
    , ("Open.Regularity: a Level-1 witness at a Level-0 type projects to Level 0; regularity at a context", testOpenRegularity)
    , ("Open.SemSub: list D, an extension of the target commutes with the list action", testOpenListD)
    , ("Open.SemSub: semantic substitutions, their weakening along a World and the identity", testOpenSemSub)
    , ("Open.Fundamental: the dispatcher of the open fundamental theorem", testOpenFundamental)
    , ("Open.Fundamental, Open.WhnfSorted: weak head normalization at a context, at the empty context, and from sortedness", testOpenWhnf)
    , ("Open.Canonical: closed canonicity of datatypes from the open fundamental theorem", testOpenCanonical)
    , ("Open.Inhabited: inh gives Yes with a witness on Nat, Box (Box (Box Nat)) and Int#, and Unknown outside the hereditary universe or without an inhabitant", testInh)
    , ("Open.EraseSound: a closed logical term at a first-order type and its erasure give the same observation (beta at the root, in a field, and in a field at a base skeleton); a function type is not first-order", testEraseSound)
    , ("EraseThm.RuntimePSubst: parallel runtime substitution avoids capture, lowers the tail and composes with one beta step", testRuntimePSubst)
    , ("Open.EraseRel: the binary erasure relation, its cast closure and its expansion on each side; eraseTerm is a ProofErased erasure (peErase)", testEraseRel)
    , ("Open.FundEraseTerm: the binary fundamental lemma for the leaves, the term, type and coercion abstractions, their eliminators and the casts", testFundEraseTerm)
    , ("Open.FundEraseL1: the binary fundamental lemma at Level 1 for the variable, the embedding of Level 0, the term, type and coercion abstractions and their eliminators; the polymorphic identity at the empty substitution", testFundEraseL1)
    , ("Open.FundErase: the binary fundamental lemma before substitution, at the empty substitution: an ordinary erasure gives a result; a Pass C1 erasure gives a result at the right slot order and C1Mismatch at a wrong slot order or for a constructor with a field", testFundErase)
    , ("Open.FundErase: a let with a bound term at Level 1 gives a result, with a Level 1 body (fundE1) and with a Level 0 body (fundE); hand-built derivations", testFundEraseLet1)
    , ("Open.EraseSound (eraseSoundB): erasure soundness with proof cases; the ordinary erasure gives the observations of eraseSoundFO; the Pass C1 erasure of a Unit case gives the same observation with no runtime step, and C1Mismatch at a wrong slot order", testEraseSoundB)
    , ("Open.EraseSound: Pass C1 on a derivation (eraseProofCasesL) then eraseSoundB: the proof case at a field-free single constructor (no runtime step), the ordinary case for a constructor with a field", testEraseProofCases)
    , ("Open.FundTerm: the open fundamental theorem for LTyLam, LTyLamR, LTyApp, LTyAppR and LTyLet", testOpenFundTerm)
    , ("Open.FixNat: the open fundamental theorem at a fixed point of recursor shape over a Peano datatype; the list action commutes with natFix; induction on the open semantic numeral has a neutral case", testOpenFixNat)
    , ("FixNatAct: the list action commutes with natFixN at any depth, with leading lambdas", testFixNatAct)
    , ("Open.FixNatN: the open reducibility of a fixed point of recursor shape with more leading lambdas; the telescope relation moves along worlds; the step body gets rec p for ih", testOpenFixNatN)
    , ("Open.FixNatFund: the open fundamental theorem at LTyFixNat; the induction hypotheses of z and s give the telescope relation of fixNatRedNO", testOpenFixNatFund)
    , ("Open.FundType: the open fundamental theorem for LTyTLamIdx, LTyTAppIdx, LTyTLamType and LTyTAppType", testOpenFundType)
    , ("Open.FundCoer: the open fundamental theorem for the coercion binders, their eliminators and the casts", testOpenFundCoer)
    , ("Open.FundCase: the open fundamental theorem for LTyCaseMatch and LTyCaseLit", testOpenFundCase)
    , ("Open.FundData: the open fundamental theorem for LTyCon, LTyCase and LTyCaseR", testOpenFundData)
    , ("Open.FundLeaf: the open fundamental theorem for variables, literals, matchabilities, multiplicities, the change of level and EAbsurd", testOpenFundLeaf)
    , ("Open.FundBase: variable lookup and extension of a semantic substitution, runtime types along a list, skeletons along open coercions", testOpenFundBase)
    , ("SubActionAlt: the list action commutes with galtTy, altTy, substParamsD, tyArgs, revTys, the heads of environments, freshness at Zero and branchAt, and keeps the field multiplicities", testSubActionAlt)
    ]
