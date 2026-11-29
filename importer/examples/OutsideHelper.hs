{-# LANGUAGE NoImplicitPrelude #-}

{- | A function outside the subset (it has an 'Int' argument), in another
module so that GHC at -O0 does not inline it into "Outside".
-}
module OutsideHelper (Nat (..), fromLit) where

import GHC.Types (Int)

data Nat = Z | S Nat

-- | Ignore the argument.
fromLit :: Int -> Nat
fromLit _ = Z
{-# NOINLINE fromLit #-}
