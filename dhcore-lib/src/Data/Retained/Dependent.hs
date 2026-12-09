{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Retained copies of erased values.

A retained copy ('Is', 'Is2') keeps a value that a type index would
otherwise erase. A proof can then pass the value as a term argument.

See Note [Upstreaming to dependent-math] in
"Data.Algebra.Combinatory.Dependent".
-}
module Data.Retained.Dependent (
    Is (..),
    Is2 (..),
) where

import Data.Kind (Type)

-- | A retained copy of an erased value of any type.
type Is :: forall a. a -> Type
data Is x where
    Is :: foreach (y :: a) -> Is y

-- | A retained copy of two erased values.
type Is2 :: forall a b. a -> b -> Type
data Is2 x y where
    Is2 :: foreach (u :: a) (v :: b) -> Is2 u v
