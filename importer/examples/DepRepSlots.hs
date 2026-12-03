{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module DepRepSlots where

import Data.Coerce (Coercible, coerce)
import DepRepBinders (Mark (Mark))

data Mixed a b where
    Mixed :: foreach (m :: Bool) -> forall (n :: Bool). (n ~ m, Coercible a b) => Mark n -> a -> Mixed a b

{-# NOINLINE project #-}
project :: Mixed a b -> b
project (Mixed _ _ value) = coerce value

{-# NOINLINE make #-}
make :: forall a b. (Coercible a b) => a -> Mixed a b
make = Mixed True @True Mark

-- A live term argument precedes the representational equality worker argument.
{-# NOINLINE choose #-}
choose :: Bool -> (Coercible a b) => a -> a -> b
choose pick x y = if pick then coerce x else coerce y
