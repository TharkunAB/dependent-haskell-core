{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Insertion and substitution in a finite typing telescope.
module DHCore.Dep.Indexed.Context.Action where

import qualified DHCore.Dep.Context as C
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Indexed.Context
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Sig (Is (..), Sig)
import qualified DHCore.Dep.Subst as S
import qualified DHCore.Dep.Typing as R
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | The cutoff determines which entry annotations cross the new binder.
type Insertion :: forall {n :: Nat}. Fin (Succ n) -> Context n -> Context (Succ n) -> R.Entry -> Type
data Insertion c g out entry where
    InsertHere :: Insertion FZ g (Extend en g) (forgetEntry en)
    InsertUnder :: Is (c :: Fin (Succ n)) -> Is (en :: Entry n) -> Insertion c g out entry -> Insertion (FS c) (Extend en g) (Extend (weakenEntry c en) out) entry

-- | Interpret a finite insertion in the raw weakening theorem.
forgetInsertion :: Insertion c g out en -> C.Insert (finToNat c) en (forgetContext g) (forgetContext out)
forgetInsertion InsertHere = C.InsZ
forgetInsertion (InsertUnder (Is c) (Is en) rest) = case forgetWeakenEntry c en of
    Refl -> C.InsS (forgetInsertion rest)

-- | A substitution replaces one checked entry. Crossing a binder shifts its evidence.
type Substitution :: forall {n :: Nat}. Sig -> Fin (Succ n) -> Context (Succ n) -> Context n -> I.RArg (Local n) -> I.Expr (Local n) -> R.Entry -> Type
data Substitution sig c g out k v h where
    ReplaceHere :: Is (en :: Entry n) -> S.Hit sig (forgetContext out) (I.forgetRArg k) (I.forgetE v) (forgetEntry en) -> Substitution sig FZ (Extend en out) out k v (forgetEntry en)
    ReplaceUnder :: Is (c :: Fin (Succ n)) -> Is (en :: Entry (Succ n)) -> Is (out :: Context n) -> Is (k :: I.RArg (Local n)) -> Is (v :: I.Expr (Local n)) -> Substitution sig c g out k v h -> Substitution sig (FS c) (Extend en g) (Extend (substEntry c (O.cohEvidence k v) en) out) (O.shiftRArg FZ FZ k) (O.shiftE FZ FZ v) (R.shiftEntry Zero h)

-- | Interpret the substitution without rechecking an entry or its replacement.
forgetSubstitution :: foreach (sig :: Sig) -> Substitution sig c g out k v h -> S.SubstAt sig (finToNat c) (forgetContext g) (forgetContext out) (I.forgetRArg k) (I.forgetE v) h
forgetSubstitution _ (ReplaceHere (Is en) hit) = S.SZ (Is (forgetEntry en)) hit
forgetSubstitution sig (ReplaceUnder (Is c) (Is en) (Is out) (Is k) (Is v) rest) = case forgetSubstEntry c (O.cohEvidence k v) en of
    Refl -> case O.forgetCohEvidence k v of
        Refl -> case O.forgetShiftRArg FZ FZ Refl k of
            Refl -> case O.forgetShiftE FZ FZ Refl v of
                Refl -> S.under @(forgetEntry en) sig (finToNat c) (forgetContext out) (forgetSubstitution sig rest)
