{-# LANGUAGE DependentTypes #-}

{- | GADT Core for the second kernel (slice 2): a GADT of vectors, matches
that bind existential types and equation coercions, an omitted impossible
alternative (@headV@, @tailV@, @noOne@), a decomposition (@SelCo@ in
@tailV@), and
construction through the constructor wrappers (@replicateV@). Each binding
is in the subset of the importer at -O0.
-}
module DepVec where

import Data.Kind (Type)

data Nat = Z | S Nat

data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

headV :: Vec a (S n) -> a
headV (VCons x _) = x

tailV :: Vec a (S n) -> Vec a n
tailV (VCons _ xs) = xs

replicateV :: forall a. foreach (n :: Nat) -> a -> Vec a n
replicateV Z _ = VNil
replicateV (S m) x = VCons x (replicateV m x)

lengthV :: Vec a n -> Nat
lengthV VNil = Z
lengthV (VCons _ xs) = S (lengthV xs)

data Two (n :: Nat) where
    Zero2 :: Two Z
    Two2 :: Two (S (S n))

{- | Both alternatives are omitted. The equation of @Two2@ is @S Z ~ S (S n)@,
whose contradiction is one level down (@Z ~ S n@).
-}
noOne :: Two (S Z) -> Bool
noOne x = case x of {}

-- | A closed value, for the evaluator.
lengthTwo :: Nat
lengthTwo = lengthV (replicateV (S (S Z)) True)
