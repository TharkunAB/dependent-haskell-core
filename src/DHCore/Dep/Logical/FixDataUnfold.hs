{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Substitute the selected recursive calls in the active branch.
module DHCore.Dep.Logical.FixDataUnfold (unfoldDirectCalls) where

import DHCore.Arith (LE (..), leRefl, plusSucc, plusZero)
import DHCore.Dep.Lemmas (substShiftE)
import DHCore.Dep.Logical.FixDataAct (BoundFields (..), boundTerms (..), recursiveArgs (..))
import DHCore.Dep.Logical.FixDataSyntax (applyDirectCalls (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatAct (actReplAtTerm)
import DHCore.Dep.Logical.NbE (DummyK, SubList (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.Open.FixNatN (actEAtPos)
import DHCore.Dep.Logical.SubAction (actEAt (..), actEShift, actEShiftN, lenSL (..))
import DHCore.Dep.Logical.SubActionCompE (actESubst)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtVarZero)
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Extending a substitution keeps all indexed bindings of its prefix.
extendLookup ::
    foreach (before :: SubList) (rest :: SubList) ->
    Lookup (boundTerms before) p e ->
    Lookup (boundTerms (appSL before rest)) p e
extendLookup SLNil _ l = case l of {}
extendLookup (SLCons _ _ _) _ LHere = LHere
extendLookup (SLCons _ _ before) rest (LThere l) = LThere (extendLookup before rest l)

-- | A bound term replaces its variable at cutoff zero.
actBoundTerm ::
    foreach (n :: Nat) (sl :: SubList) (p :: Nat) (e :: Expr) ->
    Lookup (boundTerms sl) p e ->
    actEAt n Zero sl (EVar p) :~: e
actBoundTerm _ SLNil _ _ l = case l of {}
actBoundTerm n (SLCons _ _ rest) Zero _ LHere =
    case actEAtVarZero n Zero rest of Refl -> Refl
actBoundTerm n (SLCons k e0 rest) (Succ p) e (LThere l) =
    case actEShift Zero Zero n LEZero rest (EVar p) of
        Refl -> case actBoundTerm n rest p e l of
            Refl -> substShiftE Zero (cohEvidence k e0) e

-- | A variable shifted over an ambient prefix.
shiftVariable :: foreach (c :: Nat) (p :: Nat) -> shiftEN c (EVar p) :~: EVar (plus c p)
shiftVariable Zero _ = Refl
shiftVariable (Succ c) p = case shiftVariable c p of Refl -> Refl

-- | Move a known variable lookup under @c@ binders.
underLookup ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (p :: Nat) (e :: Expr) ->
    actEAt n Zero sl (EVar p) :~: e ->
    actEAt n c sl (EVar (plus c p)) :~: shiftEN c e
underLookup n c sl p _ eq =
    case shiftVariable c p of
        Refl -> case actEShiftN n c sl (EVar p) of
            Refl -> case eq of
                Refl -> Refl

-- | A shifted application keeps its operator and operand.
shiftApplication ::
    foreach (c :: Nat) (f :: Expr) (e :: Expr) ->
    shiftEN c (EApp f e) :~: EApp (shiftEN c f) (shiftEN c e)
shiftApplication Zero _ _ = Refl
shiftApplication (Succ c) f e = case shiftApplication c f e of Refl -> Refl

-- | A shift fixes the dummy coercion component of a term replacement.
shiftDummy :: foreach (c :: Nat) -> shiftRArgN c DummyK :~: DummyK
shiftDummy Zero = Refl
shiftDummy (Succ c) = case shiftDummy c of Refl -> Refl

{- | When a shift inserts an unused variable, removing the corresponding
entry gives the same action on the term before the shift.
-}
dropInjected ::
    foreach (n :: Nat) (c :: Nat) (before :: SubList) (k :: RArg) (f :: Expr) (rest :: SubList) (e :: Expr) ->
    actEAt n c (appSL before (SLCons k f rest)) (shiftE (plus c (lenSL before)) e)
        :~: actEAt n c (appSL before rest) e
dropInjected n c SLNil k f rest e =
    case plusZero c of
        Refl -> case actEShift c c n (leRefl c) rest e of
            Refl -> substShiftE c (cohEvidence (shiftRArgN c k) (shiftEN c f)) (actEAt n c rest e)
dropInjected n c (SLCons _ _ before) k f rest e =
    case plusSucc c (lenSL before) of
        Refl -> case dropInjected n (Succ c) before k f rest e of
            Refl -> Refl

{- | Closing a branch replaces each inserted recursive call by the call on
the actual field, and removes the fixed-point binder from the substitution.
-}
unfoldDirectCalls ::
    foreach (n :: Nat) (c :: Nat) (before :: SubList) (k :: RArg) (f :: Expr) (rest :: SubList) (ps :: List Nat) (es :: List Expr) (body :: Expr) ->
    BoundFields before ps es ->
    actEAt n c (appSL before (SLCons k f rest)) (applyDirectCalls c (lenSL before) ps body)
        :~: actEAt n c (recursiveArgs es f (appSL before rest)) body
unfoldDirectCalls n c before k f rest [] [] body NoBoundFields =
    dropInjected n c before k f rest body
unfoldDirectCalls n c before k f rest (p : ps) (e : es) body (BoundField at more) =
    let sl = appSL before (SLCons k f rest)
        fn = EVar (plus c (lenSL before))
        arg = EVar (plus c p)
     in case actESubst c c n (leRefl c) sl (termRepl (EApp fn arg)) (applyDirectCalls (Succ c) (lenSL before) ps body) of
            Refl -> case actReplAtTerm n c sl (EApp fn arg) of
                Refl -> case actEAtApp n c sl fn arg of
                    Refl -> case underLookup n c sl (lenSL before) f (actEAtPos n before k f rest) of
                        Refl -> case underLookup n c sl p e (actBoundTerm n sl p e (extendLookup before (SLCons k f rest) at)) of
                            Refl -> case shiftDummy c of
                                Refl -> case shiftApplication c f e of
                                    Refl -> case unfoldDirectCalls n (Succ c) before k f rest ps es body more of
                                        Refl -> Refl
