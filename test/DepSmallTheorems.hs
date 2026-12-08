{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Tests for the small theorems of Slice 13a. Each theorem is checked by
the type checker when this module compiles. The runtime list only records
that the theorems exist.
-}
module DepSmallTheorems (
    smallTheoremTests,
) where

import DHCore.Dep.Comb.Nontrivial (combKNotConvS, combNoStep)
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Runtime test list for the Slice 13a small theorems.
smallTheoremTests :: List (Tuple2 String Bool)
smallTheoremTests =
    [ ("K is not convertible to S (combKNotConvS) and a lone combinator does not step (combNoStep)", testNontrivial)
    ]

-- | The proofs are in the types, so the test only references them.
testNontrivial :: Bool
testNontrivial = case (combNoStepRef, combKNotConvSRef) of
    (_, _) -> True
  where
    combNoStepRef = combNoStep
    combKNotConvSRef = combKNotConvS
