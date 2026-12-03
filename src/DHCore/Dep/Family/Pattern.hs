{-# LANGUAGE DependentTypes #-}

-- | Linear patterns for saturated family equations.
module DHCore.Dep.Family.Pattern (FamilyPat (..), FamilyMode (..)) where

import Data.Nat.Dependent (Nat)
import GHC.List (List)

-- | Each capture binds a distinct argument. Captures are ordered left to right.
data FamilyPat = Capture | Constructor Nat (List FamilyPat)
    deriving (Eq, Show)

-- | Open equations are disjoint. Closed equations keep their declaration order.
data FamilyMode = OpenEquations | ClosedEquations deriving (Eq, Show)
