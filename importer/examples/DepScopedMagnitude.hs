{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NegativeLiterals #-}

module DepScopedMagnitude where

import Data.Proxy (Proxy (..))

-- | The signed operand uses the dictionary in the surrounding scope.
{-# NOINLINE indexed #-}
indexed :: forall a. (Num a) => foreach (n :: Integer) -> Proxy (fromInteger @a n)
indexed _ = Proxy

negative :: forall a. (Num a) => foreach (_x :: Bool) -> Proxy (-1208925819614629174706179 :: a)
negative _ = indexed @a (-1208925819614629174706179 :: Integer)
