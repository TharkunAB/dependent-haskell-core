{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

-- | Upstream Dependent Haskell module for multi-module @.ohs@ linking tests.
module DepLinkUp (
    Nat (..),
    Vec (..),
    Tag (..),
    plus (..),
    idNat,
    headV,
    tailV,
    replicateV,
    appendV,
    tag,
    retag,
    plusZeroR,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))

-- | Peano natural numbers.
data Nat = Z | S Nat

-- | Addition on Peano natural numbers, used at both term and type level.
plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

-- | Identity function on 'Nat'.
idNat :: Nat -> Nat
idNat n = n

-- | Length-indexed vectors.
data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

-- | Return the first element of a non-empty vector.
headV :: Vec a (S n) -> a
headV (VCons x _) = x

-- | Return the tail of a non-empty vector.
tailV :: Vec a (S n) -> Vec a n
tailV (VCons _ xs) = xs

-- | Construct a vector of length @n@ filled with one element.
replicateV :: forall a. foreach (n :: Nat) -> a -> Vec a n
replicateV Z _ = VNil
replicateV (S m) x = VCons x (replicateV m x)

-- | Concatenate two length-indexed vectors.
appendV :: Vec a n -> Vec a m -> Vec a (plus n m)
appendV VNil ys = ys
appendV (VCons x xs) ys = VCons x (appendV xs ys)

-- | Boolean value indexed by a natural number.
data Tag (n :: Nat) = MkTag Bool

-- | Build a 'Tag' whose boolean marks zero.
tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

-- | Extract the boolean payload from a 'Tag'.
retag :: forall (n :: Nat). Tag n -> Bool
retag (MkTag b) = b

-- | Prove right identity of 'plus' by induction on @n@.
plusZeroR :: foreach (n :: Nat) -> plus n Z :~: n
plusZeroR Z = Refl
plusZeroR (S m) = case plusZeroR m of
    Refl -> Refl
