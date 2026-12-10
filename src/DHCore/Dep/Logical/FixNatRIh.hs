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

import DHCore.Arith (LE (..), leSuccR)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Lemmas (shiftInstTy, shiftShiftTy, shiftSubstTy, substShiftTy, substSubstTy)
import DHCore.Dep.Logical.FixNat (appSL (..), shiftReplLow)
import DHCore.Dep.Logical.FixNatAct (actReplAtTerm)
import DHCore.Dep.Logical.NbE (DummyK, SubList (..), shiftRArgN (..))
import DHCore.Dep.Logical.Open.FixNat (actTyAtConsShift)
import DHCore.Dep.Logical.Open.FixNatN (actEAtPos)
import DHCore.Dep.Logical.SubAction (actTyAt (..), actTyShift, actTySubst, lenSL (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), Repl, TermMode (..), Ty (..), cohEvidence (..), instTm (..), shiftEN (..), shiftRepl (..), shiftReplN (..), shiftTy (..), substTy (..), termRepl (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))

{- | Shift the free variables of the codomain under a binder. Keep the
codomain's bound index at zero during all the shifts.
-}
shiftIhTy :: Nat -> Ty -> Ty
shiftIhTy Zero t = t
shiftIhTy (Succ n) t = shiftTy (Succ Zero) (shiftIhTy n t)

{- | The codomain of the retained fixed point at its predecessor. The
substitution starts with the equation, the predecessor, @n@ trailing
arguments and the original scrutinee. Keep the bound variable at zero
until the predecessor replaces it.
-}
type RetIhTy n b = shiftTy Zero (instTm (shiftIhTy (Succ (Succ n)) b) (EVar Zero))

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

-- | An ambient weakening passes the shifts of the codomain's context.
shiftIhTyComm ::
    foreach (n :: Nat) (c :: Nat) ->
    LE (Succ Zero) c ->
    foreach (t :: Ty) ->
    shiftTy (plus n c) (shiftIhTy n t) :~: shiftIhTy n (shiftTy c t)
shiftIhTyComm Zero _ _ _ = Refl
shiftIhTyComm (Succ n) c le t =
    case shiftShiftTy @(Succ Zero) @(plus n c) (leShiftIh n c le) (shiftIhTy n t) of
        Refl -> case shiftIhTyComm n c le t of Refl -> Refl

-- | The ambient cutoff remains past the retained index after each shift.
leShiftIh :: foreach (n :: Nat) (c :: Nat) -> LE (Succ Zero) c -> LE (Succ Zero) (plus n c)
leShiftIh Zero _ le = le
leShiftIh (Succ n) c le = leSuccR (leShiftIh n c le)

-- | Shift the ambient context of the type of the induction hypothesis.
shiftRetIhTy ::
    foreach (n :: Nat) (c :: Nat) (b :: Ty) ->
    shiftTy (Succ (Succ (plus n (Succ c)))) (RetIhTy n b) :~: RetIhTy n (shiftTy (Succ c) b)
shiftRetIhTy n c b =
    case shiftShiftTy @Zero @(Succ (plus n (Succ c)))
        LEZero
        (instTm (shiftIhTy (Succ (Succ n)) b) (EVar Zero)) of
        Refl -> case shiftInstTy Zero (Succ (plus n (Succ c))) LEZero (termRepl (EVar Zero)) (shiftIhTy (Succ (Succ n)) b) of
            Refl -> case shiftIhTyComm (Succ (Succ n)) (Succ c) (LESucc LEZero) b of
                Refl -> Refl

{- | Substitution in the ambient context passes the shifts beneath the
codomain's retained binder.
-}
substIhTyComm ::
    foreach (n :: Nat) (c :: Nat) ->
    LE (Succ Zero) c ->
    foreach (rp :: Repl) (t :: Ty) ->
    substTy (plus n c) (shiftReplN (Succ n) rp) (shiftIhTy n t)
        :~: shiftIhTy n (substTy c (shiftRepl Zero rp) t)
substIhTyComm Zero _ _ _ _ = Refl
substIhTyComm (Succ n) c le rp t =
    case shiftReplLow (Succ Zero) (Succ n) (LESucc LEZero) rp of
        Refl -> case shiftSubstTy (Succ Zero) (plus n c) (leShiftIh n c le) (shiftReplN (Succ n) rp) (shiftIhTy n t) of
            Refl -> case substIhTyComm n c le rp t of
                Refl -> Refl

{- | Substitute a variable of the ambient context in the type of the
induction hypothesis. The equation and predecessor positions stay fixed.
-}
substRetIhTy ::
    foreach (n :: Nat) (c :: Nat) (rp :: Repl) (b :: Ty) ->
    substTy (Succ (Succ (plus n (Succ c)))) (shiftReplN (Succ (Succ (Succ n))) rp) (RetIhTy n b)
        :~: RetIhTy n (substTy (Succ c) (shiftRepl Zero rp) b)
substRetIhTy n c rp b =
    case shiftSubstTy
        Zero
        (Succ (plus n (Succ c)))
        LEZero
        (shiftReplN (Succ (Succ n)) rp)
        (instTm (shiftIhTy (Succ (Succ n)) b) (EVar Zero)) of
        Refl -> case substSubstTy Zero (Succ (plus n (Succ c))) LEZero (shiftReplN (Succ (Succ n)) rp) (termRepl (EVar Zero)) (shiftIhTy (Succ (Succ n)) b) of
            Refl -> case substIhTyComm (Succ (Succ n)) (Succ c) (LESucc LEZero) rp b of
                Refl -> Refl
