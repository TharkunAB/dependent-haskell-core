{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -O0 -dynamic-too Client.hs
--
-- The wrapper `wrapC t = pick c t` mentions the top-level constant `c`.
-- It reduces in a type at top level (`atTop`). It does not reduce under
-- the given equality of a `foreach` match (`underMatch`). The wrapper
-- `wrapA t = pick A t` has no constant, and the same match compiles
-- (`underMatchNoConst`). Local.hs shows the same result in one module.
--
-- Expected: all bindings compile.
-- Actual:   `underMatch` fails with GHC-05617 ("Could not deduce
--           'wrapC A ~ A' from the context: t ~ A").
module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider

data P (a :: T) where
    MkP :: P a

atTop :: wrapC (B A) :~: B A
atTop = Refl

underMatchNoConst :: foreach (t :: T) -> P (wrapA t)
underMatchNoConst A = MkP @A
underMatchNoConst (B t) = MkP @(B (pick A t))

underMatch :: foreach (t :: T) -> P (wrapC t)
underMatch A = MkP @A
underMatch (B t) = MkP @(B (pick c t))
