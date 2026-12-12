{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | A family whose parameter and capture kinds use the slot for 'plus'.
module DepFormAFamBad (
    Nat (..),
    Tag (..),
    BadDepFam,
    plus (..),
    useBadDepFam,
    useOpenDepFam,
) where

import Data.Kind (Type)

data Nat = Z | S Nat

data Tag (n :: Nat) where
    MkTag :: forall (n :: Nat). Tag n

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

type family BadDepFam (n :: Nat) (t :: Tag (plus n Z)) :: Type where
    BadDepFam n t = Tag n

useBadDepFam :: BadDepFam Z (MkTag @Z) -> Tag Z
useBadDepFam t = t

-- | Reduce the family with its input index and witness still abstract.
useOpenDepFam :: forall (n :: Nat) (t :: Tag (plus n Z)). BadDepFam n t -> Tag n
useOpenDepFam t = t
