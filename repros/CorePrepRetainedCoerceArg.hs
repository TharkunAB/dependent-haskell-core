{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}

{- | Minimal repro: CorePrep crashes with sorry! when a coerce-casted
dependent function is applied directly to an inline constructed retained
argument (@MkTag False@). Binding @tagFalse = MkTag False@ at top level
compiles cleanly.
-}
module CorePrepRetainedCoerceArg where

import Data.Coerce (coerce)

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

data Keep (n :: Nat) (t :: Tag n) = MkKeep Bool

newtype BoxKeep (n :: Nat) (t :: Tag n) = MkBoxKeep (Keep n t)

unwrap ::
    foreach (n :: Nat) ->
    (foreach (y :: Tag n) -> BoxKeep n y) ->
    (foreach (y :: Tag n) -> Keep n y)
unwrap _ = coerce

test :: Bool
test = case unwrap (S Z) (\_ -> MkBoxKeep (MkKeep True)) (MkTag False) of
    MkKeep b -> b
