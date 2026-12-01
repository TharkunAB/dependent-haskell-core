{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

{- | Strictly positive GADT indexed by a first-order datatype that contains
a 'List' is reported as non-positive by GHC's totality checker (GHC-92841).

In 'GHC.Tc.Gen.Totality.kindHoldsTypes', @holdsByField@ inspects the
uninstantiated 'dataConOrigArgTys' of 'List', sees its polymorphic field
@a :: Type@, and concludes that @Tree@ can hold a @Type@. The existential
@b :: Tree@ in @SCons@ is then marked risky, and @Star@ is rejected as
non-positive. Replacing @List Tree@ with a monomorphic list datatype makes
@Star@ strictly positive and @starLen@ total.

Compiler: dependent-haskell 79e8d2325e (GHC 10.1.20261115.1).
Command: ghc -O0 -fno-code -ddump-totality -Wnon-positive-datatypes TotalityListIndexNonPositive.hs
-}
module TotalityListIndexNonPositive where

import Data.Kind (Type)
import GHC.List (List)

data N = Z | S N

-- A first-order datatype that contains a List of itself (no Type fields).
data Tree = Leaf | Node (List Tree)

-- Strictly positive GADT indexed by Tree.
data Rel :: Tree -> Tree -> Type where
    RRefl :: Rel a a
    RNode :: Rel a b -> Rel (Node (a : [])) (Node (b : []))

-- Strictly positive reflexive-transitive closure of Rel.
data Star :: Tree -> Tree -> Type where
    SNil :: Star a a
    SCons :: Rel a b -> Star b c -> Star a c

starLen :: Star a b -> N
starLen SNil = Z
starLen (SCons _ rest) = S (starLen rest)
