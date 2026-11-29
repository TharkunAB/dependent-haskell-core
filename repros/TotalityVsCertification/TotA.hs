{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -fno-code -fwrite-interface -ddump-totality TotB.hs
-- and look at "ghc --show-iface TotA.hi" and "TotB.hi" for SourceTable lines.
--
-- The totality check and the source-table certifier disagree:
--   * 'shiftT' and 'shiftTs' (mutual recursion): -ddump-totality says
--     "unknown (mutual recursion)", but both get a SourceTable.
--   * 'double' in TotB calls 'inc' from this module: -ddump-totality says
--     "unknown (imports external function)", although 'inc' is
--     "checked-structural" here, and 'double' gets a SourceTable.
module TotA where

import GHC.List (List)

data Nat = Z | S Nat

data T = Leaf Nat | Node (List T)

inc :: Nat -> Nat
inc Z = S Z
inc (S n) = S (inc n)

shiftT :: T -> T
shiftT (Leaf n) = Leaf (S n)
shiftT (Node ts) = Node (shiftTs ts)

shiftTs :: List T -> List T
shiftTs [] = []
shiftTs (t : ts) = shiftT t : shiftTs ts
