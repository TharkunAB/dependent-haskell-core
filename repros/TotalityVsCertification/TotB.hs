{-# LANGUAGE DependentTypes #-}
module TotB where

import TotA

double :: Nat -> Nat
double Z = Z
double (S n) = inc (inc (double n))
