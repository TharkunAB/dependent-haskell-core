{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeOperators #-}

{- | Higher-order algebraic datatype fields ('NoTmTy' in constructor slots)
and lambda casts pushed via @SCastLam -> ECastR v (RCoSub co)@ and
@SPushRApp@ / @SPushRTApp@ / @SPushRAppR@.
-}
module DepHO where

import Data.Coerce (coerce)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))

data Nat = Z | S Nat

data Bit = F | T

data Void

data Tag (n :: Nat) = MkTag Bool

plus :: Nat -> Nat -> Nat
plus Z y = y
plus (S x) y = S (plus x y)

plusZero :: foreach (n :: Nat) -> plus n Z :~: n
plusZero Z = Refl
plusZero (S k) = case plusZero k of
    Refl -> Refl

-- | Basic higher-order constructor field.
data FunBox = MkFunBox (Nat -> Nat)

applyFunBox :: FunBox -> Nat -> Nat
applyFunBox (MkFunBox f) n = f n

-- | Decidability datatype with a function field @a -> Void@.
data Dec (a :: Type)
    = Yes a
    | No (a -> Void)

decBit :: foreach (a :: Bit) (b :: Bit) -> Dec (a :~: b)
decBit F F = Yes Refl
decBit T T = Yes Refl
decBit F T = No (\case {})
decBit T F = No (\case {})

checkDecBitEq :: Bool
checkDecBitEq = case decBit T T of
    Yes Refl -> True
    No _ -> False

checkDecBitNeq :: Bool
checkDecBitNeq = case decBit F T of
    Yes _ -> False
    No _ -> True

-- | Isomorphism record with two function fields.
data Iso (a :: Type) (b :: Type) = MkIso (a -> b) (b -> a)

isoRefl :: forall (a :: Type). Iso a a
isoRefl = MkIso (\x -> x) (\x -> x)

isoSym :: forall (a :: Type) (b :: Type). Iso a b -> Iso b a
isoSym (MkIso f g) = MkIso g f

isoComp :: forall (a :: Type) (b :: Type) (c :: Type). Iso a b -> Iso b c -> Iso a c
isoComp (MkIso f g) (MkIso h k) = MkIso (\x -> h (f x)) (\z -> g (k z))

isoTo :: forall (a :: Type) (b :: Type). Iso a b -> a -> b
isoTo (MkIso f _) x = f x

-- | Polymorphic function field ('TAll' in a constructor slot).
data PolyBox = MkPolyBox (forall (a :: Type). a -> a)

usePolyBox :: PolyBox -> Bool
usePolyBox (MkPolyBox f) = f True

-- | Dependent function field ('TPi' in a constructor slot).
data DepFunBox = MkDepFunBox (foreach (n :: Nat) -> Tag n)

useDepFunBox :: DepFunBox -> Tag (S Z)
useDepFunBox (MkDepFunBox f) = f (S Z)

-- | Indexed datatype with a higher-order field mentioning the index parameter.
data HOBox (n :: Nat) = MkHOBox (Tag n -> Bool)

-- | Nominal cast of a higher-order indexed ADT, pushing 'CoField' onto the function field.
castHOBox :: foreach (n :: Nat) -> HOBox (plus n Z) -> HOBox n
castHOBox n box = case plusZero n of
    Refl -> box

-- | Evaluates the pushed nominal cast through 'SCastLam' and 'SPushRApp' inside the kernel.
evalCastHOBox :: Bool
evalCastHOBox = case castHOBox (S Z) (MkHOBox (\(MkTag b) -> b)) of
    MkHOBox f -> f (MkTag True)

-- | Representational coercion of a higher-order ADT via 'RCoCon' and 'RCoField'.
newtype Age = MkAge Nat

data FunWrap (a :: Type) = MkFunWrap (a -> a)

coerceFunWrap :: FunWrap Age -> FunWrap Nat
coerceFunWrap = coerce

evalCoerceFunWrap :: Nat
evalCoerceFunWrap = case coerceFunWrap (MkFunWrap (\(MkAge n) -> MkAge (S n))) of
    MkFunWrap f -> f Z
