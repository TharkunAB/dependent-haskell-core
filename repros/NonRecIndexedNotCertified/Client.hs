{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -O0 Client.hs
--
-- Expected: all four signatures compile.
-- Actual:   'okParam' compiles. The other three fail with GHC-70565
--           ("Cannot evaluate ... in a type"). The interface of Provider
--           has "SourceTable T:nrParam" and no other table. In the module
--           Provider itself, such uses compile.
module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider

okParam :: forall a (x :: a). nrParam (MkBox x) :~: MkBox x
okParam = Refl

badNested :: forall n (a :: Ty n) (b :: Ty n). nrNested (Arr a b) :~: Arr b a
badNested = Refl

badRegular :: forall n (x :: Nat) (xs :: L n). nrRegular (LCons x xs) :~: LCons (S x) xs
badRegular = Refl

badGadt :: forall n (x :: Fin n). nrGadt (FS x) :~: FS (FS x)
badGadt = Refl
