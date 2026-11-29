{-# LANGUAGE DependentTypes #-}
-- A match on a constructor with a retained field fails Core Lint when the
-- field types mention the type parameters in another order than the data
-- declaration. GHC runs this Lint pass also without -dcore-lint, so the
-- module does not compile.
--
-- Compile with: ghc -O0 -c RetainedFieldOrderLint.hs
--
-- Expected: the module compiles.
-- Actual:   "Core Lint errors : in result of Desugar (before optimization)"
--           in 'proj': "Argument value doesn't match argument type:
--           Expected arg type: P a v / Actual arg type: P e v".
--           With "data R e a" (the order of the fields) or with an erased
--           field (forall v), the module compiles.
module RetainedFieldOrderLint where

import Data.Kind (Type)

data Nat = Z | S Nat

type P :: Nat -> Nat -> Type
data P x y where
  MkP :: P x y

-- The parameters are (a, e); the field types mention e first.
type R :: Nat -> Nat -> Type
data R a e where
  MkR :: foreach (v :: Nat) -> P e v -> P a v -> R a e

proj :: R a e -> Nat
proj (MkR v _ _) = v
