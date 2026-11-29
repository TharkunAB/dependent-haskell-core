{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Wincomplete-patterns #-}
-- GHC expands an equation with a wildcard for a retained argument to one
-- alternative for each constructor, and copies the right-hand side into each
-- alternative. An empty case in that right-hand side is then checked also
-- in the alternatives where an earlier pattern of the equation is
-- impossible, and the pattern checker reports it as incomplete.
--
-- 'withErased' is the same function with an erased argument; it compiles
-- without a warning.
--
-- Expected: no warning.
-- Actual:   for 'withRetained', -Winaccessible-code (GHC-40564) and
--           -Wincomplete-patterns (GHC-62161): "Patterns of type
--           'Deriv (MkP F _)' not matched: NotT", at the empty case.
--           With -Werror=incomplete-patterns, the module does not compile.
--           Naming the constructor (MkP T _) in the equation avoids it.
module EmptyCaseExpansion where

data B = T | F

data P = MkP B B

-- | A step that forces the first component to 'T'.
data Step (p :: P) where
  OnlyT :: Step (MkP T b)
  Other :: Step p

-- | A derivation that is empty when the first component is 'T'.
data Deriv (p :: P) where
  NotT :: Deriv (MkP F b)

data R (p :: P) where
  R :: R p

withRetained :: foreach (p :: P) -> Step p -> Deriv p -> R p
withRetained (MkP T T) Other _ = R
withRetained (MkP _ _) OnlyT d = case d of {}
withRetained (MkP _ _) Other _ = R

withErased :: forall (p :: P). Step p -> Deriv p -> R p
withErased OnlyT d = case d of {}
withErased Other _ = R
