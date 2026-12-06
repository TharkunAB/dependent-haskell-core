{-# LANGUAGE DependentTypes #-}

-- | Loads 'Mid.mk' from @Mid.hi@ at -O1 and triggers an @applyTypeToArgs@ panic.
module Client (call) where

import Defs (Nat (..))
import Mid (G (..), mk)

-- | Inlines 'Mid.mk' while @Defs.f@ is loaded as a 'VanillaId' from @Defs.hi@.
call :: foreach (n :: Nat) -> Maybe (G n)
call n = mk n
