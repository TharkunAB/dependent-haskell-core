{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}

{- | Downstream module for the test of upstream unfoldings in @--dep@ exports.

It uses @double@, a function that @scripts/check.sh@ adds to a copy of
"DepLinkUp" after it exports @DepLinkUp.ohs@. Thus @DepLinkUp.ohs@ has no
binding for @double@. This module does not compile against
@importer/examples/DepLinkUp.hs@.
-}
module DepLinkStale (
    doubleTwo,
    tagDouble,
    headDouble,
) where

import DepLinkUp (Nat (..), Tag (..), Vec (..), double (..), headV, retag)

-- | A term occurrence of @double@.
doubleTwo :: Nat
doubleTwo = double (S Z)

-- | A type-level occurrence of @double@ through its source table.
tagDouble :: foreach (n :: Nat) -> Tag (double n) -> Bool
tagDouble _ t = retag t

-- | A type-level occurrence of @double@ that must reduce.
headDouble :: forall a. Vec a (double (S Z)) -> a
headDouble xs = headV xs
