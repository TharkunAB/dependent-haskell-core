{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module DepRepBinders where

import Data.Coerce (Coercible, coerce)
import Data.Kind (Type)
import Data.Type.Coercion (Coercion (Coercion))

newtype Age = Age Bool

-- A downstream worker must receive the equality evidence.
{-# NOINLINE convert #-}
convert :: forall a b. (Coercible a b) => a -> b
convert x = coerce x

{-# NOINLINE relay #-}
relay :: forall a b. (Coercible a b) => a -> b
relay x = convert @a @b x

unAge :: Age -> Bool
unAge = relay @Age @Bool

data Mark (m :: Bool) = Mark

data Witness a b where
    Witness :: foreach (m :: Bool) -> (Coercible a b) => Mark m -> a -> Witness a b

{-# NOINLINE unpack #-}
unpack :: Witness a b -> b
unpack (Witness _ _ x) = coerce x

{-# NOINLINE build #-}
build :: (Coercible a b) => a -> Witness a b
build x = Witness True Mark x

-- The equality dictionary can also be introduced by matching its source-level witness.
fromWitness :: Coercion a b -> a -> b
fromWitness Coercion = relay
