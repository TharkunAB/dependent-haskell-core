{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -O0 -dynamic-too Local.hs
--
-- A non-recursive wrapper `wrap t = pick A t` around the imported
-- recursive function `pick` reduces in a type of its own module at top
-- level (`atTop`). It does not reduce under the given equality of a
-- `foreach` match (`underMatch`). The same match with `pick A t` written
-- out compiles (`underMatchDirect`). When `pick` is in the same module as
-- `wrap`, or when another module imports `wrap (..)`, `underMatch`
-- compiles.
--
-- Expected: all bindings compile.
-- Actual:   `underMatch` fails with GHC-05617 ("Could not deduce
--           'wrap A ~ A' from the context: t ~ A").
module Local where

import Data.Type.Equality ((:~:) (Refl))
import Lib

wrap :: T -> T
wrap t = pick A t

data P (a :: T) where
    MkP :: P a

atTop :: wrap (B A) :~: B A
atTop = Refl

underMatchDirect :: foreach (t :: T) -> P (pick A t)
underMatchDirect A = MkP @A
underMatchDirect (B t) = MkP @(B (pick A t))

underMatch :: foreach (t :: T) -> P (wrap t)
underMatch A = MkP @A
underMatch (B t) = MkP @(B (pick A t))
