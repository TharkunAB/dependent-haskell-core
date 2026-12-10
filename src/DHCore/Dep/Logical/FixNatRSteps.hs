{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Step traces for the branches of a retained Peano case.
module DHCore.Dep.Logical.FixNatRSteps (
    RetNatBranch (..),
    natCaseZeroSteps,
    natCaseSuccSteps,
    natCaseNeutral,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..))
import DHCore.Dep.Logical.Open.Steps (CaseRScrutSteps (..), ncsSingle, ncsTrans, stepsCaseRScrut)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Sig (AlgEq (..), Lookup (..), Sig, lookupAlgInd, lookupAlgUnique)
import DHCore.Dep.Step (stepTarget)
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (Co, Expr (..), RArg, RetVis, SlotTag (..), TermMode, Ty (..), coerRepl (..), reflect (..), shiftRepl (..), substE (..), termRepl (..))
import DHCore.Dep.Typing (CoHas, Entry, HasType (..), KArgs (..), NonCastSteps (..), SlotsOk (..), Star (..), Step (..), StepsTo, WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | A trace to a branch instantiated by the case equation. The step
branch also has its predecessor substituted before this equation.
-}
type RetNatBranch :: Sig -> List Entry -> Expr -> Ty -> Ty -> Expr -> Type
data RetNatBranch sig g e i y body where
    RetNatBranch ::
        foreach (co :: Co) ->
        CoHas sig g co i y ->
        NonCastSteps sig g e (substE Zero (coerRepl co) body) ->
        RetNatBranch sig g e i y body

-- | Preserve the type along a trace whose end is an erased index.
stepsTyping ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    StepsTo sig g e v ->
    HasType sig g v a
stepsTyping _ _ _ _ de StarRefl = de
stepsTyping sig g ws e de (StarStep st rest) = case stepTarget sig g e st of
    Is next -> stepsTyping sig g ws next (preserveOpen sig g ws e de st) rest

-- | Case reduction on zero, followed by application of its equation.
natCaseZeroSteps ::
    forall (m :: Ty) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (d :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    foreach (q :: Ty) (i :: Ty) (w :: Expr) (co :: Co) (r :: Ty) (lhs :: Ty) (rhs :: Ty) (z :: Expr) (alt :: Expr) ->
    HasType sig g w (TCon d) ->
    CoHas sig g co i (reflect w) ->
    StepsTo sig g w (ECon d Zero ts [] xs kos []) ->
    RetNatBranch sig g (ECaseR q i w co r [ECoLam lhs rhs z, alt]) i (TPro d Zero [] []) z
natCaseZeroSteps sig g ws d lNat q i w co r lhs rhs z alt dw hco trace =
    case stepsTyping sig g ws w dw trace of
        TyCon ld LHere ka slots ->
            case lookupAlgUnique (lookupAlgInd lNat) ld of
                AlgEq Refl Refl -> case ka of
                    KArgsNil -> case slots of
                        SlotsNil ->
                            case stepsCaseRScrut sig g q i w (ECon d Zero [] [] [] [] []) co r [ECoLam lhs rhs z, alt] ws dw hco trace of
                                CaseRScrutSteps co' ch steps ->
                                    RetNatBranch co' ch (ncsTrans steps (NCSStep Refl (SCaseR ReadyEnd LHere) (ncsSingle Refl SCoBeta)))

{- | Case reduction on a successor, followed by field and equation
substitution. The trace is valid at every open context.
-}
natCaseSuccSteps ::
    forall (m :: Ty) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (d :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    foreach (q :: Ty) (i :: Ty) (w :: Expr) (co :: Co) (r :: Ty) (z :: Expr) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (lhs :: Ty) (rhs :: Ty) (body :: Expr) (p :: Expr) ->
    HasType sig g w (TCon d) ->
    CoHas sig g co i (reflect w) ->
    StepsTo sig g w (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
    RetNatBranch
        sig
        g
        (ECaseR q i w co r [z, ELamR tm vis mp a (ECoLam lhs rhs body)])
        i
        (TPro d (Succ Zero) [] [reflect p])
        (substE (Succ Zero) (shiftRepl Zero (termRepl p)) body)
natCaseSuccSteps sig g ws d lNat q i w co r z tm vis mp a lhs rhs body p dw hco trace =
    case stepsTyping sig g ws w dw trace of
        TyCon ld (LThere LHere) ka slots ->
            case lookupAlgUnique (lookupAlgInd lNat) ld of
                AlgEq Refl Refl -> case ka of
                    KArgsNil -> case slots of
                        SlotsField _ SlotsNil ->
                            case stepsCaseRScrut sig g q i w (ECon d (Succ Zero) [] [TagTm] [] [] [p]) co r [z, ELamR tm vis mp a (ECoLam lhs rhs body)] ws dw hco trace of
                                CaseRScrutSteps co' ch steps ->
                                    RetNatBranch
                                        co'
                                        ch
                                        ( ncsTrans
                                            steps
                                            ( NCSStep
                                                Refl
                                                (SCaseR (ReadyLazy LazyTm ReadyEnd) (LThere LHere))
                                                (NCSStep Refl (SCoAppL SBetaR) (ncsSingle Refl SCoBeta))
                                            )
                                        )

{- | A retained case on a neutral remains neutral. Its scrutinee trace
still contributes to the equation carried by the case.
-}
natCaseNeutral ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (q :: Ty) (i :: Ty) (w :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    HasType sig g w a ->
    CoHas sig g co i (reflect w) ->
    NeReach sig g w ->
    NeVal sig g (ECaseR q i w co r alts)
natCaseNeutral sig g ws q i w co r alts dw hco (NeReach v trace ne) =
    case stepsCaseRScrut sig g q i w v co r alts ws dw hco trace of
        CaseRScrutSteps co' _ steps ->
            NVBase (ECaseR q i v co' r alts) (NeCaseR ne) steps
