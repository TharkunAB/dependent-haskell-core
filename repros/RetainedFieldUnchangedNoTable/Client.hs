{-# LANGUAGE DependentTypes #-}

{- | 'same' in Defs.hs passes a retained field that is not an index
unchanged to the same constructor, and gets no checked equations. With
'S m' in the field, 'changed' has checked equations.

Expected: Client.hs compiles.
Actual:   'sameOk' fails with GHC-83865; 'changedOk' compiles.
-}
module Client where

import Data.Type.Equality ((:~:) (Refl))
import Defs

sameOk :: same (MkB Z) :~: MkB Z
sameOk = Refl

changedOk :: changed (MkB Z) :~: MkB (S Z)
changedOk = Refl
