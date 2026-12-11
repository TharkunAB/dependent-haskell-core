{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Transport a structural branch below its field and hypothesis binders.
module DHCore.Dep.Logical.FixDataTransport (
    BaseSub (..),
    substBase,
    actWeakLamBs,
    actSubLamBs,
    branchCutoffTransport,
    shiftEntryN (..),
    telBaseK,
    telBaseE,
    ihInsert,
    ihUnder,
) where

import DHCore.Arith (plusAssoc)
import DHCore.Dep.Context (Insert)
import DHCore.Dep.Logical.FixDataAct (hypothesisCutoff (..))
import DHCore.Dep.Logical.FixDataShape (actShiftedTy, cutoffArgLen)
import DHCore.Dep.Logical.FixDataSyntax (ihContext (..), positionCount (..))
import DHCore.Dep.Logical.FixNat (insTerm, lamsLenPlus, shiftTyNComm)
import DHCore.Dep.Logical.FixNatAct (actLamBs (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsLen (..), shiftLamBs (..), substLamBs (..), telE (..), telK (..))
import DHCore.Dep.Logical.NbE (SubList (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction (actTyAt (..))
import DHCore.Dep.Sig (Is (..), Is2 (..), Sig)
import DHCore.Dep.StepLemmas (shiftCohEvidence)
import DHCore.Dep.Subst (SubstAt (..), hitKE, under)
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing (Entry (..), shiftEntry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The term and evidence of a single substitution before lifting it under binders.
type BaseSub :: Nat -> RArg -> Expr -> Type
data BaseSub c k e where
    BaseSub :: Is baseK -> Is baseE -> BaseSub c (shiftRArgN c baseK) (shiftEN c baseE)

-- | Peel the binders over the replaced variable.
substBase ::
    foreach (sig :: Sig) (g :: List Entry) ->
    SubstAt sig c g g' k e h ->
    BaseSub c k e
substBase _ (_ : _) (SZ _ hit) = case hitKE hit of
    Is2 k e -> BaseSub (Is k) (Is e)
substBase sig (_ : g) (SS _ _ rest) = case substBase sig g rest of
    BaseSub k e -> BaseSub k e

-- | A single ambient shift acts on each field binder's annotation.
actWeakLamBs ::
    foreach (c :: Nat) (bs :: List LamB) ->
    actLamBs (Succ Zero) c SLNil bs :~: shiftLamBs c bs
actWeakLamBs _ [] = Refl
actWeakLamBs c (MkLamB _ _ _ : bs) = case actWeakLamBs (Succ c) bs of Refl -> Refl

-- | A single ambient replacement acts on each field binder's annotation.
actSubLamBs ::
    foreach (c :: Nat) (k :: RArg) (e :: Expr) (bs :: List LamB) ->
    actLamBs Zero c (SLCons k e SLNil) bs :~: substLamBs c (cohEvidence (shiftRArgN c k) (shiftEN c e)) bs
actSubLamBs _ _ _ [] = Refl
actSubLamBs c k e (MkLamB _ _ _ : bs) =
    case actSubLamBs (Succ c) k e bs of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k) (shiftEN c e) of Refl -> Refl

-- | The ambient cutoff is above the scrutinee, fields and hypotheses.
branchCutoffTransport ::
    foreach (base :: Nat) (c :: Nat) (bs :: List LamB) (ps :: List Nat) ->
    hypothesisCutoff Zero (lamsLen (plus base c) bs) ps :~: plus (plus (positionCount ps) (lamsLen base bs)) c
branchCutoffTransport base c bs ps =
    case cutoffArgLen Zero (lamsLen (plus base c) bs) ps of
        Refl -> case lamsLenPlus base c bs of
            Refl -> case plusAssoc (positionCount ps) (lamsLen base bs) c of Refl -> Refl

-- | Keep the insertion below each recursive result binder.
ihInsert ::
    foreach (c :: Nat) (k :: Nat) (b :: Ty) (h :: Nat) ->
    Insert (plus k c) en g g' ->
    Insert (plus h (plus k c)) en (ihContext k b h g) (ihContext k (shiftTy c b) h g')
ihInsert _ _ _ Zero ins = ins
ihInsert c k b (Succ h) ins =
    case plusAssoc h k c of
        Refl -> case shiftTyNComm (plus h k) c b of Refl -> insTerm (shiftTyN (plus h k) b) (ihInsert c k b h ins)

-- | Lift a context entry under the added hypothesis binders.
shiftEntryN :: Nat -> Entry -> Entry
shiftEntryN Zero en = en
shiftEntryN (Succ k) en = shiftEntry Zero (shiftEntryN k en)

-- | Keep the substitution below each recursive result binder.
ihUnder ::
    forall g h0.
    foreach (sig :: Sig) (c :: Nat) (k :: Nat) (b :: Ty) (h :: Nat) (g' :: List Entry) (baseK :: RArg) (baseE :: Expr) ->
    SubstAt sig (plus k c) g g' (shiftRArgN (plus k c) baseK) (shiftEN (plus k c) baseE) h0 ->
    SubstAt
        sig
        (plus h (plus k c))
        (ihContext k b h g)
        (ihContext k (actTyAt Zero c (SLCons baseK baseE SLNil) b) h g')
        (shiftRArgN (plus h (plus k c)) baseK)
        (shiftEN (plus h (plus k c)) baseE)
        (shiftEntryN h h0)
ihUnder _ _ _ _ Zero _ _ _ sub = sub
ihUnder sig c k b (Succ h) g' baseK baseE sub =
    case plusAssoc h k c of
        Refl -> case actShiftedTy Zero c (plus h k) (SLCons baseK baseE SLNil) b of
            Refl ->
                under @(ETerm (shiftTyN (plus h k) b))
                    sig
                    (plus h (plus k c))
                    (ihContext k (actTyAt Zero c (SLCons baseK baseE SLNil) b) h g')
                    (ihUnder sig c k b h g' baseK baseE sub)

-- | Lift the original evidence through the whole field telescope.
telBaseK :: foreach (c :: Nat) (k :: RArg) (bs :: List LamB) -> telK bs (shiftRArgN c k) :~: shiftRArgN (lamsLen c bs) k
telBaseK _ _ [] = Refl
telBaseK c k (_ : bs) = telBaseK (Succ c) k bs

-- | Lift the original expression through the whole field telescope.
telBaseE :: foreach (c :: Nat) (e :: Expr) (bs :: List LamB) -> telE bs (shiftEN c e) :~: shiftEN (lamsLen c bs) e
telBaseE _ _ [] = Refl
telBaseE c e (_ : bs) = telBaseE (Succ c) e bs
