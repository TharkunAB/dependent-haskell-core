{-# LANGUAGE DependentTypes #-}

-- EXPECT-ERROR: GHC-83865
-- A false compile-time claim: the kernel rejects a constructor that the
-- datatype does not have, so 'accepts' is False.
module NegAcceptsWrong where

import DHCore.Check (accepts)
import DHCore.Expr (Expr (..))
import DHCore.Typing (Decl (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

wrong :: accepts [MkDecl Zero [[], []]] (ECon Zero (Succ (Succ Zero)) [] []) :~: True
wrong = Refl
