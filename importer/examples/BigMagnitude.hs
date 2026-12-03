{-# LANGUAGE MagicHash #-}
{-# LANGUAGE NegativeLiterals #-}

module BigMagnitude where

import GHC.Internal.Bignum.Integer (Integer (..))

small :: Integer
small = -3

positive :: Integer
positive = 1208925819614629174706177

negative :: Integer
negative = -1208925819614629174706179

large :: Bool -> Integer
large True = positive
large False = negative

-- | Observe the constructor of a magnitude supplied by the caller.
hasNegativeMagnitude :: Integer -> Bool
hasNegativeMagnitude (IN _) = True
hasNegativeMagnitude _ = False
