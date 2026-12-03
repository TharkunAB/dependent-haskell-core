{-# LANGUAGE DataKinds, DependentTypes, GADTs, PolyKinds, TypeApplications #-}

-- | Saturated promoted constructors carrying existential and equation slots.
module DepPromotedGadt where

data Index = A | B

data Term (i :: Index) where
    Leaf :: Term A
    Node :: forall i j. Term i -> Term j -> Term j

data Mark (x :: Term i) = Mark

-- | The first operand introduces an existential index.
node :: forall i j (x :: Term i) (y :: Term j). Mark (Node x y)
node = Mark

-- | Both leaf operands use the constructor's result equation.
closed :: Mark (Node Leaf Leaf)
closed = Mark

-- | Force the constructor of the term indexed by the promoted node.
observe :: Mark (Node Leaf Leaf) -> Bool
observe Mark = True
