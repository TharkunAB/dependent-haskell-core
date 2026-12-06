{-# LANGUAGE DependentTypes #-}

{- | Functions without source-table axioms: 'halfW' gets @WithheldBodyId@,
'halfU' gets an uninterpreted family @U:halfU@, 'uninterpTy' gets an
uninterpreted lifted-kind family @U:uninterpTy@, and 'halfV' is exported with
@(..)@ without a source table.
-}
module DepWithheldUn (
    Nat (..),
    Tag (..),
    predN,
    halfW,
    halfU,
    halfV (..),
    ownHalfU,
    uninterpTy,
    ownUninterp,
) where

import Data.Kind (Type)

-- | Peano natural numbers.
data Nat = Z | S Nat

-- | A phantom tag indexed by a natural number.
data Tag (n :: Nat) = MkTag

-- | Predecessor (structurally recursive; has a source table).
predN :: Nat -> Nat
predN Z = Z
predN (S n) = n

-- | Non-structural recursion without a source table, exported withheld (@WithheldBodyId@).
halfW :: Nat -> Nat
halfW Z = Z
halfW n = S (halfW (predN (predN n)))

-- | Non-structural recursion used in an open type, creating @U:halfU@ and withholding its body.
halfU :: Nat -> Nat
halfU Z = Z
halfU n = S (halfU (predN (predN n)))

-- | Open type use of 'halfU' so the interface records @U:halfU@.
ownHalfU :: forall (n :: Nat) -> Tag (halfU n) -> Tag (halfU n)
ownHalfU _ t = t

-- | Non-structural recursion without a source table, exported with @(..)@.
halfV :: Nat -> Nat
halfV Z = Z
halfV n = S (halfV (predN (predN n)))

-- | Uninterpreted type-returning function without a source table, exported withheld.
uninterpTy :: Nat -> Type
uninterpTy Z = Nat
uninterpTy n = uninterpTy (predN (predN n))

-- | Open type use of 'uninterpTy' (opaque @U:uninterpTy@ family of result kind @Type@).
ownUninterp :: forall (n :: Nat) -> uninterpTy n -> uninterpTy n
ownUninterp _ x = x
