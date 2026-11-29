{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc --make -O0 -dynamic-too Client.hs
--
-- Expected: all three signatures compile.
-- Actual:   'okCons' and 'okNumeral' compile. 'badNumeral' fails with GHC-70565 ("Cannot
--           evaluate 'addTwo' in a type. The operand has kind Natural,
--           which does not match the declared input type Nat."). Inside a
--           constructor argument, the message is "The checked argument
--           does not represent a supported closed value."
module Client where

import Data.Type.Equality ((:~:) (Refl))
import Provider

okCons :: addTwo (S Z) :~: S (S (S Z))
okCons = Refl

-- A numeral in a type without the closed evaluator.
okNumeral :: (1 :: Nat) :~: S Z
okNumeral = Refl

badNumeral :: addTwo 1 :~: S (S (S Z))
badNumeral = Refl
