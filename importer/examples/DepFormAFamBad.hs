{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

{- | Open Point 1 fail-closed control: a type family whose parameter kind
depends on an unpinned slot fails closed without silently pinning the slot.
-}
module DepFormAFamBad (
    Nat (..),
    Tag (..),
    BadDepFam,
    plus (..),
    useBadDepFam,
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
