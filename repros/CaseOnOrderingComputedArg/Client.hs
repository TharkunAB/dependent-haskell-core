{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -fno-code Client.hs
--
-- Expected: all three signatures compile (2 * 1 = 2).
-- Actual:   'okLit' and 'okRec' compile. 'badCase' fails with GHC-83865:
--           the call of 'eqCase' on the computed argument 'mulP ...' stays
--           stuck, although both arguments print as the same normal form.
module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider

okLit :: eqCase (MkP (S Z) Z) (MkP (S Z) Z) :~: True
okLit = Refl

okRec :: eqRec (mulP (MkP (S (S Z)) Z) (MkP (S Z) Z)) (MkP (S (S Z)) Z) :~: True
okRec = Refl

badCase :: eqCase (mulP (MkP (S (S Z)) Z) (MkP (S Z) Z)) (MkP (S (S Z)) Z) :~: True
badCase = Refl
