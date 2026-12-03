{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeFamilies #-}

module Provider (N (..), Box (..), twoMore (..)) where

import GHC.TypeNats.Experimental (FromNatural)

-- | The index kind of the test numeral.
data N = Z | S N

type instance FromNatural N 1 = S Z

-- | A constructor that contains the index.
data Box = MkBox N

-- | Apply a function twice.
twice :: (a -> a) -> a -> a
twice f x = f (f x)

-- | Use a higher-order call to exercise closed evaluation.
twoMore :: Box -> N
twoMore (MkBox n) = twice S n
