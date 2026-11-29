{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -O0 -dynamic-too Client.hs (compiles)
module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider

same :: addTwo (S Z) :~: S (S (S Z))
same = Refl
