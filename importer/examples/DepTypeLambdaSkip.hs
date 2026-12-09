{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LogicalTypes #-}

{- | Type lambdas outside the subset. The importer must skip each binding
with its reason. See Note [Type-level lambdas] in "DHCore.DepImport".
-}
module DepTypeLambdaSkip where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Types (Matchability (Unmatchable))

data Nat = Z | S Nat

data Box (f :: Nat %Unmatchable -> Nat) = Box

data TBox (f :: Nat %Unmatchable -> Type) = TBox

data P (n :: Nat) = P

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

-- | A codomain of kind Type has no term form.
tboxed :: TBox (\y -> P y)
tboxed = TBox

-- | A lambda over a case gives a family with two equations.
predBox :: Box (\y -> case y of { Z -> Z; S k -> k })
predBox = Box

-- | Eta needs a kernel rule that does not exist.
etaL :: foreach (f :: Nat -> Nat) -> (\y -> f y) :~: f
etaL _ = Refl

{- | A capture whose kind has an inferred matchability. The family kind is
@forall {t :: Matchability}. (Nat %t -> Nat) -> Nat -> Nat@. The binder @t@
is an index, and a later binder depends on it. The importer stops there,
before it sees the eta equation.
-}
etaErased :: forall (f :: Nat -> Nat). (\y -> f y) :~: f
etaErased = Refl

-- | A lambda in a datatype field.
data T = MkT (Box (\y -> plus y Z))

-- | The declaration walkers do not visit the lambda equation yet.
mkT :: T
mkT = MkT Box

-- | A binding without a type lambda.
plain :: Nat
plain = S Z
