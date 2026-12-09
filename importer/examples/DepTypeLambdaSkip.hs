{-# LANGUAGE DependentTypes #-}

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

data TB (f :: Type %Unmatchable -> Nat) = TB

data P (n :: Nat) = P

-- | A codomain of kind Type has no term form.
tboxed :: TBox (\y -> P y)
tboxed = TBox

-- | A case without an equation for each constructor.
partial :: Box (\y -> case y of {Z -> Z})
partial = Box

{- | A case on a binder of kind Type. The kind @Type %Unmatchable -> Nat@ of
the parameter of @TB@ has no kernel form, so the importer stops at the
datatype.
-}
typeCase :: TB (\(a :: Type) -> case a of {Bool -> Z; _ -> S Z})
typeCase = TB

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

-- | A binding without a type lambda.
plain :: Nat
plain = S Z
