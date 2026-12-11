{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Step traces for the branches of a retained Peano case.
module DHCore.Dep.Logical.FixNatRSteps (
    RetNatBranch (..),
    RetCaseProof (..),
    proveRetCase,
    natCaseZeroSteps,
    natCaseSuccSteps,
    natCaseNeutral,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatRUnfold (actNatCaseR)
import DHCore.Dep.Logical.FixNatSyntax (NatDecl, natCaseR (..), natStepBodyR (..))
import DHCore.Dep.Logical.NbE (DummyK, SubList (..), lenEntries (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..))
import DHCore.Dep.Logical.Open.Steps (CaseRScrutSteps (..), ncsSingle, ncsTrans, stepsCaseRScrut)
import DHCore.Dep.Logical.SubAction (actCoAt (..), actEAt (..), actTyAt (..), lenSL (..))
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Sig (AlgEq (..), Lookup (..), Sig, lookupAlgInd, lookupAlgUnique)
import DHCore.Dep.Step (stepTarget)
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), RetVis, SlotTag (..), TermMode (..), Ty (..), coerRepl (..), reflect (..), shiftRepl (..), shiftTy (..), substE (..), termRepl (..))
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

-- | The three possible continuations at the typed leaf of the telescope.
type RetCaseProof :: Sig -> List Entry -> Nat -> SubList -> Expr -> Expr -> SubList -> Ty -> Expr -> Expr -> Expr -> Type
data RetCaseProof sig g d ys w f sl i z s cas where
    RetCaseProof ::
        ( forall (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
          StepsTo sig g w (ECon d Zero ts [] xs kos []) ->
          RetNatBranch
            sig
            g
            cas
            (actTyAt (lenEntries g) Zero (appSL ys (SLCons DummyK w sl)) i)
            (TPro d Zero [] [])
            (actEAt (lenEntries g) (Succ Zero) (appSL ys (SLCons DummyK w sl)) z)
        ) ->
        ( forall (p :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
          Is p ->
          StepsTo sig g w (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
          RetNatBranch
            sig
            g
            cas
            (actTyAt (lenEntries g) Zero (appSL ys (SLCons DummyK w sl)) i)
            (TPro d (Succ Zero) [] [reflect p])
            ( substE
                (Succ Zero)
                (shiftRepl Zero (termRepl p))
                (actEAt (lenEntries g) (Succ (Succ Zero)) (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) (natStepBodyR (lenSL ys) s))
            )
        ) ->
        (NeReach sig g w -> NeVal sig g cas) ->
        RetCaseProof sig g d ys w f sl i z s cas

-- | Recover the starting equation from the case typing before following the scrutinee trace.
proveRetCase ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (d :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    foreach (ys :: SubList) (w :: Expr) (f :: Expr) (sl :: SubList) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    HasType sig g w (TCon d) ->
    HasType sig g (actEAt (lenEntries g) Zero (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) (natCaseR d (lenSL ys) q i co r z tm2 vis2 mp2 a2 s)) a ->
    RetCaseProof sig g d ys w f sl i z s (actEAt (lenEntries g) Zero (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) (natCaseR d (lenSL ys) q i co r z tm2 vis2 mp2 a2 s))
proveRetCase sig g ws d lNat ys w f sl q i co r z tm2 vis2 mp2 a2 s dw der =
    case actNatCaseR (lenEntries g) ys w f sl d q i co r z tm2 vis2 mp2 a2 s of
        Refl -> case der of
            TyCaseR _ _ _ hco _ _ _ _ ->
                case Is (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) of
                    Is k -> case Is (appSL ys (SLCons k w (SLCons k f sl))) of
                        Is full -> case Is (appSL ys (SLCons k w sl)) of
                            Is short ->
                                case Is (actTyAt (lenEntries g) Zero full q) of
                                    Is qs -> case Is (actTyAt (lenEntries g) Zero short i) of
                                        Is ix -> case Is (actCoAt (lenEntries g) Zero full co) of
                                            Is eq -> case Is (actTyAt (lenEntries g) Zero full r) of
                                                Is rs -> case Is (actEAt (lenEntries g) (Succ Zero) short z) of
                                                    Is zb -> case Is (actTyAt (lenEntries g) Zero full mp2) of
                                                        Is mp -> case Is (actTyAt (lenEntries g) Zero full a2) of
                                                            Is a -> case Is (actEAt (lenEntries g) (Succ (Succ Zero)) full (natStepBodyR (lenSL ys) s)) of
                                                                Is sb ->
                                                                    RetCaseProof
                                                                        ( natCaseZeroSteps
                                                                            sig
                                                                            g
                                                                            ws
                                                                            d
                                                                            lNat
                                                                            qs
                                                                            ix
                                                                            w
                                                                            eq
                                                                            rs
                                                                            ix
                                                                            (TPro d Zero [] [])
                                                                            zb
                                                                            (ELamR tm2 vis2 mp a (ECoLam (shiftTy Zero ix) (TPro d (Succ Zero) [] [TVar Zero]) sb))
                                                                            dw
                                                                            hco
                                                                        )
                                                                        ( \(Is p) ->
                                                                            natCaseSuccSteps
                                                                                sig
                                                                                g
                                                                                ws
                                                                                d
                                                                                lNat
                                                                                qs
                                                                                ix
                                                                                w
                                                                                eq
                                                                                rs
                                                                                (ECoLam ix (TPro d Zero [] []) zb)
                                                                                tm2
                                                                                vis2
                                                                                mp
                                                                                a
                                                                                (shiftTy Zero ix)
                                                                                (TPro d (Succ Zero) [] [TVar Zero])
                                                                                sb
                                                                                p
                                                                                dw
                                                                                hco
                                                                        )
                                                                        ( natCaseNeutral
                                                                            sig
                                                                            g
                                                                            ws
                                                                            qs
                                                                            ix
                                                                            w
                                                                            eq
                                                                            rs
                                                                            [ ECoLam ix (TPro d Zero [] []) zb
                                                                            , ELamR tm2 vis2 mp a (ECoLam (shiftTy Zero ix) (TPro d (Succ Zero) [] [TVar Zero]) sb)
                                                                            ]
                                                                            dw
                                                                            hco
                                                                        )
