{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeOperators #-}

{- | Dependent Core with propositional equality ('Data.Type.Equality.:~:')
and boxed equality constraints (@(~)@) at both index kinds and kind 'Type',
nominal arrow congruence/decomposition, kind-'Type' GADTs and 'ApartCon'/'ApartHead'
omitted alternatives, plus partial retained constructor applications and
inductive proofs over source-table functions.
-}
module DepEq where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))

data Nat = Z | S Nat

data Bit = F | T

plus :: Nat -> Nat -> Nat
plus Z y = y
plus (S x) y = S (plus x y)

notB :: Bit -> Bit
notB F = T
notB T = F

-- | Right identity of 'plus', proved by induction on @n@.
plusZero :: foreach (n :: Nat) -> plus n Z :~: n
plusZero Z = Refl
plusZero (S k) = case plusZero k of
    Refl -> Refl

-- | Concrete instantiation of 'plusZero', eliminated and evaluated inside the kernel.
checkPlusZero2 :: Bool
checkPlusZero2 = case plusZero (S (S Z)) of
    Refl -> True

-- | Pulls a successor out of the second argument of 'plus'.
plusSucc :: foreach (n :: Nat) (m :: Nat) -> plus n (S m) :~: S (plus n m)
plusSucc Z _ = Refl
plusSucc (S k) m = case plusSucc k m of
    Refl -> Refl

-- | Associativity of 'plus'.
plusAssoc :: foreach (a :: Nat) (b :: Nat) (c :: Nat) -> plus (plus a b) c :~: plus a (plus b c)
plusAssoc Z _ _ = Refl
plusAssoc (S k) b c = case plusAssoc k b c of
    Refl -> Refl

-- | Double negation on 'Bit' is the identity.
notInvolutive :: foreach (b :: Bit) -> notB (notB b) :~: b
notInvolutive F = Refl
notInvolutive T = Refl

-- | Congruence of 'S' on propositional equality.
congSucc :: forall (a :: Nat) (b :: Nat). a :~: b -> S a :~: S b
congSucc Refl = Refl

-- | Injectivity of 'S' via 'SelCo'.
succInjective :: forall (a :: Nat) (b :: Nat). S a :~: S b -> a :~: b
succInjective Refl = Refl

-- | Symmetry of '(:~:)' at kind 'Nat'.
symNat :: forall (a :: Nat) (b :: Nat). a :~: b -> b :~: a
symNat Refl = Refl

-- | Transitivity of '(:~:)' at kind 'Nat'.
transNat :: forall (a :: Nat) (b :: Nat) (c :: Nat). a :~: b -> b :~: c -> a :~: c
transNat Refl Refl = Refl

-- | Boxed equality constraint @(~)@ eliminated via @eq_sel@.
useBoxedEq :: forall (a :: Nat) (b :: Nat). (a ~ b) => a :~: b
useBoxedEq = Refl

-- | Boxed equality constraint @(~)@ introduced via @Eq#@.
mkBoxedEq :: forall (a :: Nat) (b :: Nat) (r :: Type). a :~: b -> ((a ~ b) => r) -> r
mkBoxedEq Refl k = k

data Lt :: Nat -> Nat -> Type where
    LtZ :: forall (n :: Nat). Lt Z (S n)
    LtS :: forall (m :: Nat) (n :: Nat). Lt m n -> Lt (S m) (S n)

data Witness :: Nat -> Type where
    MkWitness :: foreach (n :: Nat) -> Lt Z (S n) -> Witness n

-- | Saturated retained constructor application.
partialWitness :: foreach (n :: Nat) -> Lt Z (S n) -> Witness n
partialWitness n w = MkWitness n w

-- | Partial retained constructor application (with @sub-mult@ cast).
partialWitness1 :: foreach (n :: Nat) -> Lt Z (S n) -> Witness n
partialWitness1 n = MkWitness n

data TB (a :: Type) where
    MkTB :: TB Bool

-- | GADT match refining an equation at kind 'Type'.
useTB :: TB Bool -> Bool
useTB MkTB = True

-- | Concrete evaluation of a kind-'Type' GADT match.
checkUseTB :: Bool
checkUseTB = useTB MkTB

-- | Omitted alternative proved impossible by 'ApartCon' (@Nat ~ Bool@).
impossibleTB :: TB Nat -> Bool
impossibleTB x = case x of {}

-- | Omitted alternative proved impossible by 'ApartHead' (@(Nat -> Nat) ~ Bool@).
impossibleArrCon :: (Nat -> Nat) :~: Bool -> Bool
impossibleArrCon x = case x of {}

-- | Transport along propositional equality at kind 'Type'.
castTypeEq :: forall (a :: Type) (b :: Type). a :~: b -> a -> b
castTypeEq Refl x = x

-- | Symmetry of '(:~:)' at kind 'Type'.
symTypeEq :: forall (a :: Type) (b :: Type). a :~: b -> b :~: a
symTypeEq Refl = Refl

-- | Nominal arrow congruence ('CoArr') on '(:~:)' at kind 'Type'.
arrCongType :: forall (a :: Type) (b :: Type). a :~: b -> (a -> Bool) :~: (b -> Bool)
arrCongType Refl = Refl

-- | Nominal arrow domain decomposition ('CoDom') on '(:~:)' at kind 'Type'.
arrDomType :: forall (a :: Type) (b :: Type) (c :: Type) (d :: Type). (a -> b) :~: (c -> d) -> a :~: c
arrDomType Refl = Refl

-- | Nominal arrow codomain decomposition ('CoCod') on '(:~:)' at kind 'Type'.
arrCodType :: forall (a :: Type) (b :: Type) (c :: Type) (d :: Type). (a -> b) :~: (c -> d) -> b :~: d
arrCodType Refl = Refl

-- | Boxed equality constraint @(~)@ at kind 'Type' eliminated via @eq_sel@.
useBoxedEqType :: forall (a :: Type) (b :: Type). (a ~ b) => a :~: b
useBoxedEqType = Refl

-- | Boxed equality constraint @(~)@ at kind 'Type' introduced via @Eq#@.
mkBoxedEqType :: forall (a :: Type) (b :: Type) (r :: Type). a :~: b -> ((a ~ b) => r) -> r
mkBoxedEqType Refl k = k

-- | Concrete boxed equality constraint at kind 'Type'.
boxedEqAtType :: (Bool ~ Bool) => Bool
boxedEqAtType = True
