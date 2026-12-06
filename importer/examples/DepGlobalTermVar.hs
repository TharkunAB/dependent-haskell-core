{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

{- | Global 'R.TermVarTy' indices (top-level value and function identifiers),
type-family cast-proof bridging ('CoFamilyCong'), and call-argument apartness
in omitted alternatives (Slice 11g).
-}
module DepGlobalTermVar (
    Nat (..),
    Tag (..),
    Higher (..),
    Keep (..),
    FamKeep,
    useBeforeVal,
    globalVal,
    globalInc (..),
    mkGlobalTag,
    mkHigherInc,
    plus (..),
    plusZero,
    castFamStep,
    Entry2 (..),
    NoE2 (..),
    HasE2 (..),
    shiftE2 (..),
    absurdCallApart,
    testGlobalTermVar,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (U)

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

data Higher (f :: Nat %U -> Nat) = MkHigher Bool

data Keep (n :: Nat) (t :: Tag n) = MkKeep Bool

-- | Closed type family wrapping a lifted type, for 'CoFamilyCong' cast-proof bridging.
type family FamKeep (a :: Type) :: Type where
    FamKeep a = a

-- | Reference 'globalVal' in a type before its definition to test topological ordering.
useBeforeVal :: Tag globalVal -> Tag globalVal
useBeforeVal x = x

-- | Closed top-level value identifier referenced via global 'R.TermVarTy'.
{-# NOINLINE globalVal #-}
globalVal :: Nat
globalVal = Z

-- | Closed top-level function identifier passed unapplied via global 'R.TermVarTy'.
globalInc :: Nat -> Nat
globalInc n = S n

mkGlobalTag :: Tag globalVal
mkGlobalTag = MkTag True

mkHigherInc :: Higher globalInc
mkHigherInc = MkHigher True

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

plusZero :: foreach (n :: Nat) -> plus n Z :~: n
plusZero Z = Refl
plusZero (S n) = case plusZero n of
    Refl -> Refl

-- | Cast through a type family over a dependent index cast ('bridgeCastTy' / 'CoFamilyCong').
castFamStep ::
    foreach (n :: Nat) ->
    (foreach (x :: Tag (plus n Z)) -> FamKeep (Keep (plus n Z) x)) ->
    (foreach (y :: Tag n) -> FamKeep (Keep n y))
castFamStep n f = case plusZero n of
    Refl -> f

-- | Omitted GADT alternative whose contradiction goes through a transparent call on a variable.
data Entry2 = E2A Nat | E2B Nat

shiftE2 :: Entry2 -> Entry2
shiftE2 (E2A n) = E2A (S n)
shiftE2 (E2B n) = E2B (S n)

data NoE2 (e :: Entry2) where
    MkNoE2 :: forall (n :: Nat). NoE2 (E2A n)

data HasE2 (e :: Entry2) (target :: Entry2) where
    MkHasE2 :: forall (e :: Entry2). HasE2 e (shiftE2 e)

-- | Empty match on @HasE2 e (E2B m)@ when @NoE2 e@ forces @e ~ E2A n@ and @shiftE2 (E2A n) ~ E2A (S n)@.
absurdCallApart ::
    forall (e :: Entry2) (m :: Nat) (r :: Type).
    NoE2 e ->
    HasE2 e (E2B m) ->
    r
absurdCallApart MkNoE2 h = case h of {}

testGlobalTermVar :: Bool
testGlobalTermVar = case useBeforeVal mkGlobalTag of
    MkTag b1 -> case mkHigherInc of
        MkHigher b2 -> case b1 of
            True -> b2
            False -> False
