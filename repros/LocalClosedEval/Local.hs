{-# LANGUAGE DependentTypes #-}
-- Compile with: ghc -O0 -dynamic-too -c Local.hs
--
-- A type-level call of a function without a source table runs the closed
-- evaluator when the function comes from another module (see Client.hs).
-- In the defining module, the call becomes an equationless family
-- 'U:addTwo', with no message about the closed evaluator.
--
-- Expected: 'same' compiles, or an error that says that the closed
--           evaluator cannot run a function of the current module.
-- Actual:   GHC-83865 "Couldn't match type 'U:addTwo (S Z)' with
--           'S (S (S Z))'". The same signature in Client.hs compiles.
module Local where

import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

twice :: (a -> a) -> a -> a
twice f x = f (f x)

-- A higher-order call: no source table.
addTwo :: Nat -> Nat
addTwo n = twice S n

same :: addTwo (S Z) :~: S (S (S Z))
same = Refl
