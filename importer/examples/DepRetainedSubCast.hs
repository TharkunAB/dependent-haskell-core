{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}

{- | A retained argument under a @Sub@ cast. In each arm of @branch@, GHC
passes @xs |> Sub delta@ to @observe@, and the call has the type
@Bits (xs |> delta)@. The importer must give the argument as a nominal
cast. See Note [Retained arguments under a Sub cast] in "DHCore.DepImport".
-}
module DepRetainedSubCast where

import Data.Kind (Type)

data Nat = Z | S Nat

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

type Bits :: forall n. Vec Bool n -> Type
data Bits xs where
    Bits :: Bits xs

observe :: forall n. foreach (xs :: Vec Bool n) -> Bits xs
observe _ = Bits

-- | The index of @xs@ reduces in each arm, so GHC casts @xs@.
branch :: forall m. foreach (cut :: Nat) -> foreach (xs :: Vec Bool (plus cut m)) -> Bits xs
branch Z xs = observe @m xs
branch (S k) xs = observe @(S (plus k m)) xs

-- | The same call without a cast.
same :: forall n. foreach (xs :: Vec Bool n) -> Bits xs
same xs = observe @n xs
