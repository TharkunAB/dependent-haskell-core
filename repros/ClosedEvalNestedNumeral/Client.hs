{-# LANGUAGE CPP #-}
{-# LANGUAGE DependentTypes #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider (Box (..), N (..), twoMore (..))

-- | The numeral reduces at its declared kind.
literalAlone :: (1 :: N) :~: S Z
literalAlone = Refl

-- | Compile with -DNUMERAL to place the literal inside the constructor.
#ifdef NUMERAL
test :: twoMore (MkBox 1) :~: S (S (S Z))
#else
test :: twoMore (MkBox (S Z)) :~: S (S (S Z))
#endif
test = Refl
