{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | A function gets no checked equations when two of its arguments have
types that share an index ('Cat n p', 'Cat m n') and it matches both on a
constructor whose retained fields are the indices ('MkCat'). 'comp' has
overlapping equations and reduces ('compOk'). 'compCat' only wraps 'comp'
and does not reduce ('catOk').

Expected: the module compiles.
Actual:   'catOk' fails with GHC-83865: "No checked equations are
          available for this call to 'compCat'".
-}
module RetainedIndexCtorNoTable where

import Data.Type.Equality ((:~:) (Refl))

data N = Z | S N

data Mor (m :: N) (n :: N) where
    Id :: Mor a a
    Step :: Mor a b

comp :: Mor n p -> Mor m n -> Mor m p
comp Id f = f
comp g Id = g
comp Step Step = Step

data Cat (m :: N) (n :: N) where
    MkCat :: foreach (m :: N) -> foreach (n :: N) -> Mor m n -> Cat m n

compCat :: Cat n p -> Cat m n -> Cat m p
compCat (MkCat _ p g) (MkCat m _ f) = MkCat m p (comp g f)

compOk :: comp (Id :: Mor Z Z) (Id :: Mor Z Z) :~: Id
compOk = Refl

catOk :: compCat (MkCat Z Z Id) (MkCat Z Z Id) :~: MkCat Z Z Id
catOk = Refl
