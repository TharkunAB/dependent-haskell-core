{-# LANGUAGE DependentTypes #-}
-- Not minimised. WrapType, WrapExpr and WrapSubst are copies of the kernel
-- modules DHCore.Type, DHCore.Expr and DHCore.Subst (with a local Nat and
-- without the decision procedures).
--
-- Compile with: ghc --make -O0 WrapClient.hs
--
-- Expected: both signatures compile.
-- Actual:   'okSubst' compiles. 'badBeta' fails with GHC-70565 ("Cannot
--           evaluate 'betaE' in a type"). The interface of WrapSubst has
--           source tables for 'substE', 'substTE' and the other recursive
--           functions, and none for the wrappers 'betaE' and 'tbetaE'
--           (which are only `betaE b e = substE Zero e b`). A smaller copy
--           with fewer constructors did not show the problem.
module WrapClient where

import WrapType (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import WrapExpr (Expr (..))
import WrapSubst

okSubst :: forall (s :: Expr). substE Zero s (EVar Zero) :~: s
okSubst = Refl

badBeta :: forall (s :: Expr). betaE (EVar Zero) s :~: s
badBeta = Refl
