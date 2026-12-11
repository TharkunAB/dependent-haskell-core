{-# LANGUAGE Logical #-}

-- | The logical tag for the shared combinator type.
module Data.Combinator.Tag.Dependent (opTagL) where

import Data.Combinator.Dependent (CombOp, opTag)
import Data.Nat.Dependent (Nat)

-- | Return the ordinary tag under a logical operand premise.
opTagL :: CombOp %L -> Nat
opTagL op = opTag op
