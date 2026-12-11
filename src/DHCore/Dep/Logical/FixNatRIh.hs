{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The type of the induction hypothesis of retained structural recursion.
module DHCore.Dep.Logical.FixNatRIh (
    RetIhTy,
    retIhTy,
    actRetIhTy,
    shiftRetIhTy,
    substRetIhTy,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatAct (actReplAtTerm)
import DHCore.Dep.Logical.FixNatRTransport (shiftRetIhTy, substRetIhTy)
import DHCore.Dep.Logical.FixNatSyntax (RetIhTy, shiftIhTy (..))
import DHCore.Dep.Logical.NbE (DummyK, SubList (..), shiftRArgN (..))
import DHCore.Dep.Logical.Open.FixNat (actTyAtConsShift)
import DHCore.Dep.Logical.Open.FixNatN (actEAtPos)
import DHCore.Dep.Logical.SubAction (actTyAt (..), actTyShift, actTySubst, lenSL (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), TermMode (..), Ty (..), cohEvidence (..), instTm (..), shiftEN (..), shiftTy (..), termRepl (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | The singleton form of the induction-hypothesis type.
retIhTy :: foreach (n :: Nat) (b :: Ty) -> Is (RetIhTy n b)
retIhTy n b = Is (shiftTy Zero (instTm (shiftIhTy (Succ (Succ n)) b) (EVar Zero)))

type CoDummy = ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))

-- | A prefix of arguments cancels the type shifts under the result binder.
dropIhArgs ::
    foreach (n :: Nat) (args :: SubList) (rest :: SubList) (t :: Ty) ->
    actTyAt n (Succ Zero) (appSL args rest) (shiftIhTy (lenSL args) t) :~: actTyAt n (Succ Zero) rest t
dropIhArgs _ SLNil _ _ = Refl
dropIhArgs n (SLCons k e args) rest t =
    case actTyShift (Succ Zero) (Succ Zero) n (LESucc LEZero) (appSL args rest) (shiftIhTy (lenSL args) t) of
        Refl -> case substShiftTy
            (Succ Zero)
            (cohEvidence (shiftRArgN (Succ Zero) k) (shiftEN (Succ Zero) e))
            (actTyAt n (Succ Zero) (appSL args rest) (shiftIhTy (lenSL args) t)) of
            Refl -> dropIhArgs n args rest t

{- | The action on the induction hypothesis type gives application of the
substituted codomain to the argument that the retained case supplies.
-}
actRetIhTy ::
    foreach (n :: Nat) (args :: SubList) (w :: Expr) (p :: Expr) (co :: Co) (sl :: SubList) (b :: Ty) ->
    actTyAt n Zero (SLCons (RANom co) CoDummy (SLCons DummyK p (appSL args (SLCons DummyK w sl)))) (RetIhTy (lenSL args) b)
        :~: instTm (actTyAt n (Succ Zero) sl b) p
actRetIhTy n args w p co sl b =
    case Is (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) of
        Is k -> case Is (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) of
            Is ce -> case Is (SLCons k p (appSL args (SLCons k w sl))) of
                Is rest -> case actTyAtConsShift n (RANom co) ce rest (instTm (shiftIhTy (Succ (Succ (lenSL args))) b) (EVar Zero)) of
                    Refl -> case actTySubst Zero Zero n LEZero rest (termRepl (EVar Zero)) (shiftIhTy (Succ (Succ (lenSL args))) b) of
                        Refl -> case actReplAtTerm n Zero rest (EVar Zero) of
                            Refl -> case actEAtPos n SLNil k p (appSL args (SLCons k w sl)) of
                                Refl -> case dropIhArgs n (SLCons k p (appSL args (SLCons k w SLNil))) sl b of
                                    Refl -> case lenSnocArgs args k w of
                                        Refl -> case appendSnocArgs args k w sl of
                                            Refl -> Refl

-- | A scrutinee adds one entry to the prefix.
lenSnocArgs ::
    foreach (args :: SubList) (k :: RArg) (w :: Expr) ->
    lenSL (appSL args (SLCons k w SLNil)) :~: Succ (lenSL args)
lenSnocArgs SLNil _ _ = Refl
lenSnocArgs (SLCons _ _ args) k w = case lenSnocArgs args k w of Refl -> Refl

-- | Append the ambient substitution after the scrutinee.
appendSnocArgs ::
    foreach (args :: SubList) (k :: RArg) (w :: Expr) (sl :: SubList) ->
    appSL (appSL args (SLCons k w SLNil)) sl :~: appSL args (SLCons k w sl)
appendSnocArgs SLNil _ _ _ = Refl
appendSnocArgs (SLCons _ _ args) k w sl = case appendSnocArgs args k w sl of Refl -> Refl
