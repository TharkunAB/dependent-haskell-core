{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Kernel-level proof-carrying tests for contextual superoptimization
("DHCore.Dep.Superopt").

Tests cover every pass and guardrail:

  * Pass A ('pruneDeadCase', 'superLowerVerified', 'deadBranchTerm'):
    'Apart'-refuted GADT branch pruning on @Vec a (S n)@ with scoped
    2-bit @LVar 0@ dead-branch lowering at depth > 0 and closed 4-bit
    @lId@ at depth 0.
  * Pass B1 ('specKnownCase'): known-constructor and 'EMatch' specialization.
  * Pass B3 ('elimPhantomRebox'): single-constructor phantom-index rebox
    elimination on @Tag n -> Tag m@ via 'RolesSig', plus negative control
    on nominal @Vec@.
  * Pass B4 ('fuseCaseOfCase'): non-duplicating @Maybe@ case-of-case fusion,
    plus Guardrail #4 negative control rejecting duplication of a non-trivial
    outer branch.
  * Pass C1/C2 ('eraseProofCase', 'elimInvariantCase'): termination-guarded
    proof and invariant-case elimination, plus explicit divergence controls
    for 'efixReflCaseExpr' and 'keepBotCaseExpr'.
  * Pass D1 ('stripCaseRAlts', 'superLowerVerified'): dead refinement-coercion
    stripping on retained 'ECaseR' matches.
  * Pass D2 ('applyHoistPlan', 'verifySuperoptBLCWithPlan'): arbitrary-scope
    verified CSE hoisting with strict bit-length drop and adversarial-plan
    monotonicity guard.
  * Pass D3 ('foldClosedSteps', 'superoptToBLCWithPlan'): bounded closed
    constant folding and full end-to-end Core -> BLC certificate generation.
-}
module DepSuperopt (superoptTests) where

import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Comb.BLC (NoProbeLam (..), pureLamToNoProbe, rtermToLamNoProbe)
import DHCore.Dep.Comb.BLCSyntax (blcBitLen, decodeBLC, elimYLam, encodeBLC, hoistDup, optLamIter)
import DHCore.Dep.Comb.Lambda (LTerm (..), rtermToLam)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Force (derivSize, wfSigSize)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.Dep.Step (Value (..))
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldsReady (..))
import DHCore.Dep.Superopt
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    tConApp,
 )
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

n0, n1, n2, n3, n4, n5 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4

natTy, boolTy :: Ty
natTy = TCon n0
boolTy = TCon n1

proZ :: Ty
proZ = TPro n0 n0 [] []

proS :: Ty -> Ty
proS x = TPro n0 n1 [] [x]

tagTy :: Ty -> Ty
tagTy n = tConApp n2 [n]

vecTy :: Ty -> Ty -> Ty
vecTy a n = tConApp n3 [a, n]

maybeTy :: Ty -> Ty
maybeTy a = tConApp n4 [a]

triTy :: Ty
triTy = TCon (Succ n4)

{- | Test signature:
  0: Nat = Z | S Nat
  1: Bool = False | True
  2: Tag (n :: Nat) = MkTag Bool          (phantom index)
  3: Vec (a :: Type) (n :: Nat) = VNil | VCons  (nominal GADT index)
  4: Maybe (a :: Type) = Nothing | Just a
  5: Tri = T0 | T1 | T2
-}
superSig :: Sig
superSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]]
    , MkDecl [] [MkCon [], MkCon []]
    , MkDecl [KTy natTy] [MkCon [SField TMultMany boolTy]]
    , MkDecl
        [KType, KTy natTy]
        [ MkCon [SEq (MkEqn (TVar n0) proZ)]
        , MkCon [SEx (KTy natTy), SEq (MkEqn (TVar n1) (proS (TVar n0))), SField TMultMany (TVar n3), SField TMultMany (vecTy (TVar n4) (TVar n2))]
        ]
    , MkDecl [KType] [MkCon [], MkCon [SField TMultMany (TVar n0)]]
    , MkDecl [] [MkCon [], MkCon [], MkCon []]
    ]

falseE, trueE :: Expr
falseE = ECon n1 n0 [] [] [] [] []
trueE = ECon n1 n1 [] [] [] [] []

-- | Helper: count BLC bits of a baseline 'LTerm' through standard 'BLC-opt'.
baseOptBits :: LTerm -> Int
baseOptBits t = natToInt (blcBitLen (hoistDup (optLamIter n4 (elimYLam t))))

-- | Helper: run standard check + 'superoptClosedCore' and return @(eOpt, derivSize)@.
runCoreOpt :: Sig -> Nat -> Expr -> Maybe (Tuple2 Expr Int)
runCoreOpt sig fuel e = case checkClosed sig e of
    Just (Checked ws _ d) -> case superoptClosedCore sig ws fuel e d of
        MkSuperoptCore eOpt dOpt -> Just (eOpt, wfSigSize ws `seq` derivSize dOpt)
    Nothing -> Nothing

-- | Helper: check expression and compare baseline BLC-opt bits vs 'superoptToBLCWithPlan' bits.
runBLCCompare :: Sig -> Nat -> HoistPlan -> Expr -> Maybe (Tuple2 Int Int)
runBLCCompare sig fuel plan e = case checkClosed sig e of
    Just (Checked ws _ d) ->
        let baseBits = baseOptBits (rtermToLam sig (eraseTerm e))
         in case superoptToBLCWithPlan sig ws fuel plan e d of
                MkSuperoptBLCResult _ dOpt _ (MkVerifiedSuperoptBLC (Is opt) _ _ _ Refl) ->
                    derivSize dOpt `seq` Just (baseBits, natToInt (blcBitLen opt))
    Nothing -> Nothing

-- | Pass A test: @headV :: forall a (n :: Nat). Vec a (S n) -> a@ with bulky dead VNil branch.
headVExpr :: Expr
headVExpr =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            (KTy natTy)
            ( ELam
                ModeP
                TMultMany
                (vecTy (TVar n1) (proS (TVar n0)))
                ( ECase
                    TMultMany
                    (EVar n0)
                    (TVar n2)
                    [ ECoLam
                        (proS (TVar n1))
                        proZ
                        (ELet TMultMany (TVar n3) (EAbsurd (TVar n3) (CoVar n0)) (EVar n0))
                    , ETLam
                        ModeP
                        (KTy natTy)
                        ( ECoLam
                            (proS (TVar n2))
                            (proS (TVar n0))
                            (ELam ModeP TMultMany (TVar n4) (ELam ModeP TMultMany (vecTy (TVar n5) (TVar n2)) (EVar n1)))
                        )
                    ]
                )
            )
        )

-- | Pass B1 test: @case True of { False -> False; True -> True }@.
knownCaseExpr :: Expr
knownCaseExpr = ECase TMultMany trueE boolTy [falseE, trueE]

-- | Pass B1 test: @caseMatch Matchable of { Matchable -> True; Unmatchable -> False }@.
knownMatchExpr :: Expr
knownMatchExpr = ECaseMatch (EMatch Matchable) boolTy trueE falseE

-- | Pass B3 test: @retag :: forall (n :: Nat) (m :: Nat). Tag n -> Tag m@ reboxing via 'ELam'.
retagExpr :: Expr
retagExpr =
    ETLam
        ModeP
        (KTy natTy)
        ( ETLam
            ModeP
            (KTy natTy)
            ( ELam
                ModeP
                TMultMany
                (tagTy (TVar n1))
                ( ECase
                    TMultMany
                    (EVar n0)
                    (tagTy (TVar n1))
                    [ELam ModeP TMultMany boolTy (ECon n2 n0 [TVar n2] [TagTm] [] [] [EVar n0])]
                )
            )
        )

-- | Pass B3 negative control: single-constructor rebox on @Tag@ when field is NOT identity-forwarded.
retagNonIdExpr :: Expr
retagNonIdExpr =
    ETLam
        ModeP
        (KTy natTy)
        ( ETLam
            ModeP
            (KTy natTy)
            ( ELam
                ModeP
                TMultMany
                (tagTy (TVar n1))
                ( ECase
                    TMultMany
                    (EVar n0)
                    (tagTy (TVar n1))
                    [ELam ModeP TMultMany boolTy (ECon n2 n0 [TVar n2] [TagTm] [] [] [trueE])]
                )
            )
        )

-- | Pass B4 test: non-duplicating @Maybe Bool@ case-of-case fusion.
fuseMaybeExpr :: Expr
fuseMaybeExpr =
    ELam
        ModeP
        TMultMany
        boolTy
        ( ECase
            TMultMany
            ( ECase
                TMultMany
                (EVar n0)
                (maybeTy boolTy)
                [ ECon n4 n0 [boolTy] [] [] [] []
                , ECon n4 n1 [boolTy] [TagTm] [] [] [trueE]
                ]
            )
            boolTy
            [ falseE
            , ELam ModeP TMultMany boolTy (EVar n0)
            ]
        )

-- | Pass B4 Guardrail #4 negative control: two branches target @Just@ with a non-trivial outer @Just@ arm.
fuseBlowupGuardExpr :: Expr
fuseBlowupGuardExpr =
    ELam
        ModeP
        TMultMany
        triTy
        ( ECase
            TMultMany
            ( ECase
                TMultMany
                (EVar n0)
                (maybeTy boolTy)
                [ ECon n4 n0 [boolTy] [] [] [] []
                , ECon n4 n1 [boolTy] [TagTm] [] [] [falseE]
                , ECon n4 n1 [boolTy] [TagTm] [] [] [trueE]
                ]
            )
            boolTy
            [ falseE
            , ELam ModeP TMultMany boolTy (ECase TMultMany (EVar n0) boolTy [trueE, falseE])
            ]
        )

-- | Pass D1 test: retained 'ECaseR' on @Nat@ where refinement coercion is unused in both branches.
caseRUnusedCoExpr :: Expr
caseRUnusedCoExpr =
    ELamR
        ModeP
        Required
        TMultMany
        natTy
        ( ECaseR
            TMultMany
            (TVar n0)
            (EVar n0)
            (CoRefl (TVar n0))
            boolTy
            [ ECoLam (TVar n0) proZ trueE
            , ELamR ModeP Required TMultMany natTy (ECoLam (TVar n1) (proS (TVar n0)) falseE)
            ]
        )

-- | Pass D3 test: closed nested redex @(\x -> case x of { False -> True; True -> False }) False@.
closedFoldExpr :: Expr
closedFoldExpr =
    EApp
        (ELam ModeP TMultMany boolTy (ECase TMultMany (EVar n0) boolTy [trueE, falseE]))
        falseE

-- | All kernel tests for contextual, proof-carrying superoptimization.
superoptTests :: List (Tuple2 String Bool)
superoptTests =
    [
        ( "superopt Pass A: deadBranchTerm scoping at depth 0 (closed lId) and depth > 0 (LVar 0)"
        , deadBranchTerm n0 == LLam (LVar n0)
            && varsBelowL n0 (deadBranchTerm n0)
            && deadBranchTerm n1 == LVar n0
            && varsBelowL n1 (deadBranchTerm n1)
        )
    ,
        ( "superopt Pass A: pruneDeadCase collapses bulky dead VNil branch and shrinks BLC bits"
        , case (runCoreOpt superSig n0 headVExpr, runBLCCompare superSig n0 (HPHere []) headVExpr) of
            (Just (ETLam _ _ (ETLam _ _ (ELam _ _ _ (ECase _ _ _ [ECoLam _ _ (EAbsurd _ (CoVar Zero)), _]))), sz), Just (baseB, optB)) ->
                sz > 0 && optB < baseB
            _ -> False
        )
    ,
        ( "superopt Pass B1: specKnownCase folds known ECon and EMatch scrutinees"
        , case (runCoreOpt superSig n0 knownCaseExpr, runCoreOpt superSig n0 knownMatchExpr) of
            (Just (e1, sz1), Just (e2, sz2)) -> sz1 > 0 && sz2 > 0 && e1 == trueE && e2 == trueE
            _ -> False
        )
    ,
        ( "superopt Pass B3: elimPhantomRebox turns Tag phantom rebox into ECastR and shrinks BLC bits"
        , case (runCoreOpt superSig n0 retagExpr, runBLCCompare superSig n0 (HPHere []) retagExpr) of
            (Just (ETLam _ _ (ETLam _ _ (ELam _ _ _ (ECastR (EVar Zero) _))), sz), Just (baseB, optB)) ->
                sz > 0 && optB < baseB
            _ -> False
        )
    ,
        ( "superopt Pass B3 Guardrail #3: non-identity Tag rebox is NOT eliminated"
        , case runCoreOpt superSig n0 retagNonIdExpr of
            Just (ETLam _ _ (ETLam _ _ (ELam _ _ _ (ECase _ _ _ _))), sz) -> sz > 0
            _ -> False
        )
    ,
        ( "superopt Pass B4: fuseCaseOfCase fuses nested Maybe case-of-case into single ECase and shrinks BLC bits"
        , case (runCoreOpt superSig n0 fuseMaybeExpr, runBLCCompare superSig n0 (HPHere []) fuseMaybeExpr) of
            (Just (ELam _ _ _ (ECase _ (EVar Zero) _ [_, _]), sz), Just (baseB, optB)) ->
                sz > 0 && optB < baseB
            _ -> False
        )
    ,
        ( "superopt Pass B4 Guardrail #4: rejects fusion when non-trivial outer branch would be duplicated"
        , case runCoreOpt superSig n0 fuseBlowupGuardExpr of
            Just (ELam _ _ _ (ECase _ (ECase _ (EVar Zero) _ _) _ _), sz) -> sz > 0
            _ -> False
        )
    ,
        ( "superopt Pass C1: termination-guarded eraseProofCase reduces closed Refl match to True"
        , case checkClosed
            efixReflSig
            ( ECase
                TMultMany
                (ECon n1 n0 [TPro n0 n1 [] [], TPro n0 n1 [] []] [TagCo] [] [RANom (CoRefl (TPro n0 n1 [] []))] [])
                (TCon n0)
                [ECoLam (TPro n0 n1 [] []) (TPro n0 n1 [] []) (ECon n0 n1 [] [] [] [] [])]
            ) of
            Just (Checked ws _ d) ->
                case eraseProofCase
                    efixReflSig
                    ws
                    TMultMany
                    (ECon n1 n0 [TPro n0 n1 [] [], TPro n0 n1 [] []] [TagCo] [] [RANom (CoRefl (TPro n0 n1 [] []))] [])
                    (TCon n0)
                    (ECoLam (TPro n0 n1 [] []) (TPro n0 n1 [] []) (ECon n0 n1 [] [] [] [] []))
                    d
                    (TermValue (VCon (ReadyErased EraseCo ReadyEnd))) of
                    MkClosedSuperopt eOpt dOpt _ ->
                        derivSize dOpt > 0 && eOpt == ECon n0 n1 [] [] [] [] []
            Nothing -> False
        )
    ,
        ( "superopt Pass C2: termination-guarded elimInvariantCase reduces terminating Nat match to True"
        , case checkClosed
            keepBotSig
            ( ECase
                TMultMany
                (ECon n0 n0 [] [] [] [] [])
                (TCon n1)
                [ECon n1 n1 [] [] [] [] [], ELam ModeP TMultMany (TCon n0) (ECon n1 n1 [] [] [] [] [])]
            ) of
            Just (Checked ws _ d) ->
                case elimInvariantCase
                    keepBotSig
                    ws
                    TMultMany
                    (ECon n0 n0 [] [] [] [] [])
                    (TCon n1)
                    [ECon n1 n1 [] [] [] [] [], ELam ModeP TMultMany (TCon n0) (ECon n1 n1 [] [] [] [] [])]
                    d
                    (TermValue (VCon ReadyEnd)) of
                    MkClosedSuperopt eOpt dOpt _ ->
                        derivSize dOpt > 0 && eOpt == ECon n1 n1 [] [] [] [] []
            Nothing -> False
        )
    ,
        ( "superopt Pass C counterexamples: efixReflCaseExpr and keepBotCaseExpr both diverge (OutOfFuel)"
        , let sz1 = wfSigSize wfEfixReflSig + derivSize efixReflLoopTyped + derivSize efixReflCaseTyped
              sz2 = wfSigSize wfKeepBotSig + derivSize keepBotLoopTyped + derivSize keepBotCaseTyped
              div1 = case eval efixReflSig wfEfixReflSig n4 efixReflCaseExpr efixReflCaseTyped of
                OutOfFuel _ _ _ -> True
                Evaluated _ _ _ _ -> False
              div2 = case eval keepBotSig wfKeepBotSig n4 keepBotCaseExpr keepBotCaseTyped of
                OutOfFuel _ _ _ -> True
                Evaluated _ _ _ _ -> False
           in sz1 > 0 && sz2 > 0 && div1 && div2
        )
    ,
        ( "superopt Pass D1: stripCaseR drops unused refinement-coercion lambda and trailing lId, shrinking BLC bits"
        , case runBLCCompare superSig n0 (HPHere []) caseRUnusedCoExpr of
            Just (baseB, optB) -> optB < baseB
            Nothing -> False
        )
    ,
        ( "superopt Pass D2: applyHoistPlan strictly shrinks cross-lambda repeated subterms that hoistDup misses"
        , let big = LLam (LLam (LApp (LApp (LVar n1) (LVar n0)) (LApp (LVar n0) (LVar n1))))
              plan = HPLam [] (HPHere [big])
              arm = LLam (LApp (LVar n0) big)
              baseB = baseOptBits (LLam (LApp (LApp (LVar n0) arm) (LApp arm arm)))
              npBig = NPLLam (NPLLam (NPLApp (NPLApp NPLVar NPLVar) (NPLApp NPLVar NPLVar)))
              npArm = NPLLam (NPLApp NPLVar npBig)
           in case verifySuperoptBLCWithPlan
                plan
                ( LLam
                    ( LApp
                        ( LApp
                            (LVar n0)
                            (LLam (LApp (LVar n0) (LLam (LLam (LApp (LApp (LVar n1) (LVar n0)) (LApp (LVar n0) (LVar n1)))))))
                        )
                        ( LApp
                            (LLam (LApp (LVar n0) (LLam (LLam (LApp (LApp (LVar n1) (LVar n0)) (LApp (LVar n0) (LVar n1)))))))
                            (LLam (LApp (LVar n0) (LLam (LLam (LApp (LApp (LVar n1) (LVar n0)) (LApp (LVar n0) (LVar n1)))))))
                        )
                    )
                )
                (rtermToLamNoProbe superSig (eraseTerm trueE) `seq` pureLamToNoProbe (deadBranchTermPure n0) `seq` NPLLam (NPLApp (NPLApp NPLVar npArm) (NPLApp npArm npArm))) of
                MkVerifiedSuperoptBLC (Is opt) _ _ _ eqRt ->
                    case eqRt of
                        Refl -> natToInt (blcBitLen opt) < baseB && decodeBLC (encodeBLC opt) == Just opt
        )
    ,
        ( "superopt Pass D2 monotonicity: adversarial bloat HoistPlan never increases BLC bit length"
        , let badPlan = HPLam [] (HPHere [LVar n0])
              baseB = baseOptBits (LLam (LApp (LVar n0) (LVar n0)))
           in case verifySuperoptBLCWithPlan badPlan (LLam (LApp (LVar n0) (LVar n0))) (NPLLam (NPLApp NPLVar NPLVar)) of
                MkVerifiedSuperoptBLC (Is opt) _ _ _ Refl -> natToInt (blcBitLen opt) <= baseB
        )
    ,
        ( "superopt Pass D3: foldClosedSteps folds closed beta+case redex to True"
        , case runCoreOpt superSig n4 closedFoldExpr of
            Just (eOpt, sz) -> sz > 0 && eOpt == trueE
            _ -> False
        )
    ]
