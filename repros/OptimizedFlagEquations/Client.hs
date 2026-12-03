{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider (singleton (..), tag (..))

proof :: foreach (f :: Bool) -> singleton (Just f) :~: [tag f]
proof _ = Refl
