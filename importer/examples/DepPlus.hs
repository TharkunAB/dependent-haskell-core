{-# LANGUAGE DependentTypes #-}

{- | Dependent Core with source tables (slice 3): calls of @plus@ and @half@
in types, and casts by their axioms. The importer translates each reference
to a function with a source table into its definition, and each axiom into
a chain of reduction steps that the kernel checks. @append@ is outside the
subset until checkpoint 2 of slice 3: its type has a call over erased
variables.
-}
module DepPlus where

import Data.Kind (Type)

data Nat = Z | S Nat

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

half :: Nat -> Nat
half Z = Z
half (S Z) = Z
half (S (S n)) = S (half n)

data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

-- | Casts by the axioms of @plus@ under a GADT refinement.
append :: Vec a n -> Vec a m -> Vec a (plus n m)
append VNil ys = ys
append (VCons x xs) ys = VCons x (append xs ys)

data Tag (n :: Nat) = MkTag Bool

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

retag :: forall (n :: Nat). Tag n -> Bool
retag (MkTag b) = b

-- | A call in an expression whose type form is the call in the GHC type.
tagPlus :: foreach (n :: Nat) (m :: Nat) -> Tag (plus n m)
tagPlus n m = tag (plus n m)

-- | A cast by three instances of the axioms of @half@ under congruences.
halfFour :: Tag (half (S (S (S (S Z)))))
halfFour = tag (S (S Z))

-- | A cast by an axiom of @plus@ over retained variables.
tagSucc :: foreach (n :: Nat) (m :: Nat) -> Tag (plus (S n) m) -> Bool
tagSucc n m t = retag @(S (plus n m)) t

-- | A closed use, for the evaluator.
tagSuccOne :: Bool
tagSuccOne = tagSucc Z (S Z) (tag (plus (S Z) (S Z)))
