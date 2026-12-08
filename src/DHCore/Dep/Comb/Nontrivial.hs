{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Non-triviality of the combinator calculus: a lone combinator does not
step, and @K@ is not convertible to @S@.

See Note [K is not convertible to S].
-}
module DHCore.Dep.Comb.Nontrivial (
    combNoStep (..),
    combKNotConvS (..),
) where

import DHCore.Dep.Comb.Confluence (
    CombConv,
    CombStep (..),
    combChurchRosser,
 )
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Void (Void)

{- Note [K is not convertible to S]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every 'CombStep' constructor has an application as its source term.
Hence a lone combinator @CComb op@ has no step ('combNoStep').

Assume @CComb CK@ and @CComb CS@ are convertible. Church-Rosser
('combChurchRosser') gives a join: two reduction sequences to one term.
Both sequences are empty, because neither term steps. The common
endpoint is then both @CComb CK@ and @CComb CS@. This is impossible, so
the case is inaccessible.

Lean counterpart: paperlib, @PaperLib/Computability/Realizability/Defs.lean@,
theorem @Realizability.PartialCombinatoryAlgebra.kComb_ne_sComb@.
-}

-- | A lone combinator does not step.
combNoStep :: CombStep (CComb op) y -> Void
combNoStep st = case st of {}

-- | @K@ is not convertible to @S@.
combKNotConvS :: CombConv (CComb CK) (CComb CS) -> Void
combKNotConvS conv = case combChurchRosser conv of
    MkJoin (StarStep st _) _ -> combNoStep st
    MkJoin StarRefl (StarStep st _) -> combNoStep st
