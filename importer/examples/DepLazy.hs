{-# LANGUAGE DependentTypes #-}

{- | Dependent Core with expressions in types (slice 1b): a retained
function applied to a computed argument (@tag (double n)@, whose case
binder has the type @Tag (T:double n)@), an ordinary binder that occurs in
the types of its body, a lambda applied to a computed argument, and an
ordinary field that occurs in types. Each binding is in the subset of the
importer at -O0.
-}
module DepLazy where

import Data.Kind (Type)

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a m -> Vec a (S m)

tag :: foreach (n :: Nat) -> Tag n
tag Z = MkTag True
tag (S _) = MkTag False

untag :: forall (n :: Nat). Tag n -> Bool
untag (MkTag b) = b

double :: Nat -> Nat
double Z = Z
double (S n) = S (S (double n))

plus1 :: Nat -> Nat -> Nat
plus1 Z m = S m
plus1 (S n) m = S (plus1 n m)

-- | A retained call with a computed argument.
tagDouble :: Nat -> Bool
tagDouble n = case tag (double n) of
    MkTag b -> b

-- | An ordinary binder in the types of its body.
useInType :: Nat -> Bool
useInType n = untag @n (tag n)

-- | A lambda whose binder occurs in types, applied to a computed argument.
callComputed :: Nat -> Bool
callComputed m = (\(n :: Nat) -> untag @n (tag n)) (plus1 m m)

-- | A field of an ordinary match in types.
fieldTag :: Maybe Nat -> Bool
fieldTag Nothing = True
fieldTag (Just k) = untag @k (tag k)

-- | A retained function variable, applied, in a type.
useF :: foreach (f :: Nat -> Nat) -> Tag (f Z)
useF f = tag (f Z)

-- | Congruence into a call of a retained function variable ('TermAppCo').
congF :: foreach (f :: Nat -> Nat) -> forall (n :: Nat). Vec Bool n -> Tag (f Z) -> Tag (f n)
congF _ v t = case v of
    VNil -> t
    VCons _ _ -> MkTag False

-- | Curried congruence on both arguments ('AppCo' over 'TermAppCo').
congF2 :: foreach (f :: Nat -> Nat -> Nat) -> forall (n :: Nat) (m :: Nat). Vec Bool n -> Vec Bool m -> Tag (f Z Z) -> Tag (f n m)
congF2 _ v1 v2 t = case v1 of
    VNil -> case v2 of
        VNil -> t
        VCons _ _ -> MkTag False
    VCons _ _ -> MkTag False

-- | Curried congruence on the second argument ('AppCo' over reflexive 'TermAppTy').
congF2b :: foreach (f :: Nat -> Nat -> Nat) -> forall (n :: Nat) (m :: Nat). Vec Bool m -> Tag (f n Z) -> Tag (f n m)
congF2b _ v t = case v of
    VNil -> t
    VCons _ _ -> MkTag False

-- | A closed value, for the evaluator.
tagDoubleOne :: Bool
tagDoubleOne = tagDouble (S Z)
