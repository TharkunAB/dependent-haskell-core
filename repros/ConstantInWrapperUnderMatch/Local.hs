{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc -O0 -dynamic-too -c Local.hs
--
-- The definitions of Provider.hs and the checks of Client.hs in one module.
--
-- Expected: all bindings compile.
-- Actual:   `underMatch` fails with GHC-05617 ("Could not deduce
--           'wrapC A ~ A' from the context: t ~ A").
module Local where

import Data.Type.Equality ((:~:) (Refl))

data T = A | B T

c :: T
c = B A

pick :: T -> T -> T
pick _ A = A
pick x (B t) = B (pick x t)

wrapA :: T -> T
wrapA t = pick A t

wrapC :: T -> T
wrapC t = pick c t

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
