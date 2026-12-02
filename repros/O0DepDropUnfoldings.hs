{-# LANGUAGE DependentTypes #-}

{- | Minimal repro for O0DepFunTySkipsSimpleOptAndDropsUnfoldings (-O0 only):
a module whose Core contains a genuine DepFunTy (@foreach (x :: a) -> x :~: x@)
skips both @Desugar (after optimization)@ (@simpleOptPgm@) and @Simplifier@
at -O0, leaving all top-level bindings in Desugar's monolithic @Rec@ block so
@CoreTidy@ writes 0 unfoldings to the interface file even when
@-fexpose-all-unfoldings -fno-omit-interface-pragmas@ are passed. Even
completely unrelated ordinary functions (@f :: Bool -> Bool@) in the same
module lose their unfoldings.

Expected: @ghc -O0 -fexpose-all-unfoldings -fno-omit-interface-pragmas -c@
writes unfoldings for @f@ and @g@ to @O0DepDropUnfoldings.hi@.
Actual (Wave 12, 0f45ea860f): @ghc --show-iface O0DepDropUnfoldings.hi@
contains 0 @Unfolding:@ entries.
-}
module O0DepDropUnfoldings (
    f,
    g,
) where

import Data.Type.Equality ((:~:) (..))

f :: Bool -> Bool
f True = False
f False = True

g :: forall a. foreach (x :: a) -> x :~: x
g _ = Refl
