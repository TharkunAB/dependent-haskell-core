{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Upstream Dependent Haskell module for multi-module @.ohs@ linking tests.
'evenN' and 'oddN' are a mutually recursive group with source tables. The
module exports their bodies, so a client can reduce them in its types.
-}
module DepLinkEven (
    Nat (..),
    IsTrue (..),
    evenN (..),
    oddN (..),
    evenFour,
) where

-- | Peano natural numbers.
data Nat = Z | S Nat

-- | A proof that a boolean is 'True'.
data IsTrue (b :: Bool) where
    Yes :: IsTrue True

-- | 'True' for an even number.
evenN :: Nat -> Bool
evenN Z = True
evenN (S n) = oddN n

-- | 'True' for an odd number.
oddN :: Nat -> Bool
oddN Z = False
oddN (S n) = evenN n

-- | A reduction of the group in the module that defines it.
evenFour :: IsTrue (evenN (S (S (S (S Z)))))
evenFour = Yes
