{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

{- | Type-class dictionaries, superclasses, higher-kinded classes, constrained
GADTs/existentials, dependent-indexed classes, and equality superclasses (slice 8a).
-}
module DepClass where

import Data.Kind (Constraint, Type)
import Data.Type.Equality (type (~))

data Nat = Z | S Nat

notB :: Bool -> Bool
notB True = False
notB False = True

andB :: Bool -> Bool -> Bool
andB True b = b
andB False _ = False

-- | Unary class (represented by GHC's UnaryClassTyCon).
class Flag a where
    flagOf :: a -> Bool

instance Flag Bool where
    flagOf x = x

instance Flag Nat where
    flagOf Z = False
    flagOf (S _) = True

useFlag :: forall (a :: Type). (Flag a) => a -> Bool
useFlag = flagOf

evalFlagBool :: Bool
evalFlagBool = useFlag True

evalFlagNat :: Bool
evalFlagNat = useFlag (S Z)

-- | Multi-method class with a default method and polymorphic instance.
class MyEq a where
    myEq :: a -> a -> Bool
    myNeq :: a -> a -> Bool
    myNeq x y = notB (myEq x y)

instance MyEq Bool where
    myEq True True = True
    myEq False False = True
    myEq _ _ = False

instance MyEq Nat where
    myEq Z Z = True
    myEq (S m) (S n) = myEq m n
    myEq _ _ = False

instance (MyEq a) => MyEq (Maybe a) where
    myEq Nothing Nothing = True
    myEq (Just x) (Just y) = myEq x y
    myEq _ _ = False

diffMaybe :: forall a. (MyEq a) => Maybe a -> Maybe a -> Bool
diffMaybe = myNeq

evalEqMaybe :: Bool
evalEqMaybe = myEq (Just Z) (Just (S Z))

evalNeqMaybe :: Bool
evalNeqMaybe = diffMaybe (Just Z) (Just (S Z))

-- | Superclass hierarchy (FTF_C_C dictionary transformer and superclass selector).
class (MyEq a) => MyOrd a where
    myLe :: a -> a -> Bool

instance MyOrd Nat where
    myLe Z _ = True
    myLe (S _) Z = False
    myLe (S m) (S n) = myLe m n

eqViaOrd :: forall a. (MyOrd a) => a -> a -> Bool
eqViaOrd = myEq

ltViaOrd :: forall a. (MyOrd a) => a -> a -> Bool
ltViaOrd x y = andB (myLe x y) (myNeq x y)

evalLtOrd :: Bool
evalLtOrd = ltViaOrd Z (S Z)

-- | Higher-kinded class (f :: Type -> Type).
class MyFunctor (f :: Type -> Type) where
    myMap :: forall a b. (a -> b) -> f a -> f b

instance MyFunctor Maybe where
    myMap _ Nothing = Nothing
    myMap f (Just x) = Just (f x)

evalMyMap :: Maybe Bool
evalMyMap = myMap notB (Just True)

-- | Reified constraint dictionary (Constraint -> Type).
data Dict (c :: Constraint) where
    MkDict :: (c) => Dict c

withDict :: forall (c :: Constraint) r. Dict c -> ((c) => r) -> r
withDict MkDict k = k

evalDict :: Bool
evalDict = withDict (MkDict @(MyEq Nat)) (myEq Z Z)

-- | Existential GADT carrying a class constraint.
data EqBox where
    MkEqBox :: (MyEq a) => a -> a -> EqBox

checkEqBox :: EqBox -> Bool
checkEqBox (MkEqBox x y) = myEq x y

evalEqBox :: Bool
evalEqBox = checkEqBox (MkEqBox (S Z) (S Z))

-- | GADT with both an index equation (EqSpec) and a class constraint (theta).
data ConstrainedG a where
    MkCG :: (MyEq b) => b -> b -> ConstrainedG (Maybe b)

useCG :: forall a. ConstrainedG a -> Bool
useCG (MkCG x y) = myEq x y

evalCG :: Bool
evalCG = useCG (MkCG Z Z)

-- | Class with an equality superclass (~).
class (a ~ b) => Same a b where
    sameTag :: Bool

instance Same a a where
    sameTag = True

castBySame :: forall a b. (Same a b) => a -> b
castBySame x = x

evalSame :: Bool
evalSame = castBySame True

-- | Dependent-indexed class over a promoted Nat.
class IsZero (n :: Nat) where
    isZeroFlag :: Bool

instance IsZero Z where
    isZeroFlag = True

instance IsZero (S n) where
    isZeroFlag = False

evalIsZero :: Bool
evalIsZero = isZeroFlag @Z

evalIsNotZero :: Bool
evalIsNotZero = isZeroFlag @(S Z)
