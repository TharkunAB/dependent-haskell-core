{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | A function gets no checked equations when two of its arguments have
types that share an index ('A2 n p', 'A2 m n') and it matches both on a
constructor whose retained fields are the indices ('MkA2'). A match alone
is enough ('shared'). With independent indices the same match reduces
('independent'). Found as 'compNatLE' of dependent-math.

Expected: the module compiles.
Actual:   'sharedOk' fails with GHC-83865: "No checked equations are
          available for this call to 'shared'".
-}
module RetainedIndexCtorNoTable where

import Data.Type.Equality ((:~:) (Refl))

data N = Z | S N

data A2 (m :: N) (n :: N) where
    MkA2 :: foreach (m :: N) -> foreach (n :: N) -> A2 m n

shared :: A2 n p -> A2 m n -> N
shared (MkA2 _ _) (MkA2 _ _) = Z

independent :: A2 a b -> A2 c d -> N
independent (MkA2 _ _) (MkA2 _ _) = Z

sharedOk :: shared (MkA2 (S Z) Z) (MkA2 Z (S Z)) :~: Z
sharedOk = Refl

independentOk :: independent (MkA2 (S Z) Z) (MkA2 Z (S Z)) :~: Z
independentOk = Refl
