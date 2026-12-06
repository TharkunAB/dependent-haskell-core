{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}

{- | Open Point 2a fast-path control: a declaration whose constructor reduces a
local source-table function via @D:T:plus@ keeps that function pinned.
-}
module DepFormAPin (
    Nat (..),
    Tag (..),
    NeedsRedOpen (..),
    plus (..),
    useNRO,
) where

data Nat = Z | S Nat

data Tag (n :: Nat) where
    MkTag :: forall (n :: Nat). Tag n

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

data NeedsRedOpen (n :: Nat) (t :: Tag (plus (S Z) n)) where
    MkNRO :: forall (n :: Nat) -> NeedsRedOpen n (MkTag @(S n))

useNRO :: forall (n :: Nat) -> NeedsRedOpen n (MkTag @(S n))
useNRO n = MkNRO n
