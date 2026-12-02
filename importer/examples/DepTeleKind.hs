{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Dependent declaration parameter kinds, dependent existential slot kinds
('TagTyK'), open retained constructor fields, and native kind-polymorphic
equality (slice 6b).
-}
module DepTeleKind where

import Data.Coerce (coerce)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

data List a = Nil | Cons a (List a)

newtype Age = MkAge Nat

-- | Polymorphic equality symmetry (single native declaration for @(:~:)@).
symPoly :: forall (k :: Type) (a :: k) (b :: k). (a :~: b) -> (b :~: a)
symPoly Refl = Refl

-- | Polymorphic equality transitivity.
transPoly :: forall (k :: Type) (a :: k) (b :: k) (c :: k). (a :~: b) -> (b :~: c) -> (a :~: c)
transPoly Refl Refl = Refl

-- | Polymorphic equality congruence.
congPoly ::
    forall (a :: Type) (b :: Type) (x :: a) (y :: a).
    foreach (f :: a -> b) ->
    (x :~: y) ->
    (f x :~: f y)
congPoly _ Refl = Refl

-- | Native dependent parameter kind: @x :: a@ depends on earlier @a :: Type@.
data DepTag (a :: Type) (x :: a) = MkDepTag Bool

-- | Polymorphic boxed equality @(~)@ at arbitrary kind @k :: Type@.
usePolyBoxedEq :: forall (k :: Type) (a :: k) (b :: k). (a ~ b) => DepTag k a -> DepTag k b
usePolyBoxedEq (MkDepTag flag) = MkDepTag flag

-- | Native @Is@: dependent parameter kind and open retained constructor field @y :: a@.
data Is (a :: Type) (x :: a) where
    MkIs :: foreach (y :: a) -> Is a y

unIs :: forall (a :: Type) (x :: a). Is a x -> a
unIs (MkIs y) = y

useIsZ :: Nat
useIsZ = unIs (MkIs Z)

-- | Open retained constructor field without equality: representational in @a@.
data OpenRet (a :: Type) where
    MkOpenRet :: foreach (x :: a) -> OpenRet a

unOpenRet :: forall (a :: Type). OpenRet a -> a
unOpenRet (MkOpenRet x) = x

coerceOpenRet :: OpenRet Age -> OpenRet Nat
coerceOpenRet = coerce

evalCoerceOpenRet :: Nat
evalCoerceOpenRet = unOpenRet (coerceOpenRet (MkOpenRet (MkAge Z)))

-- | Dependent existential slot kind @SEx (KTy (TVar 0))@ ('TagTyK').
data DepEx (a :: Type) where
    MkDepEx :: forall (a :: Type) (x :: a). DepTag a x -> DepEx a

unDepEx :: forall (a :: Type). DepEx a -> Bool
unDepEx (MkDepEx (MkDepTag b)) = b

evalDepEx :: Bool
evalDepEx = unDepEx (MkDepEx (MkDepTag True))

-- | Native @Lookup@ with dependent parameter kinds @xs :: List a@ and @x :: a@.
data Lookup (a :: Type) (xs :: List a) (n :: Nat) (x :: a) where
    LHere :: forall (a :: Type) (x :: a) (xs :: List a). Lookup a (Cons x xs) Z x
    LThere ::
        forall (a :: Type) (y :: a) (xs :: List a) (n :: Nat) (x :: a).
        Lookup a xs n x ->
        Lookup a (Cons y xs) (S n) x

lookupVal :: forall (a :: Type) (xs :: List a) (n :: Nat) (x :: a). foreach (ys :: List a) -> (ys :~: xs) -> Lookup a xs n x -> Is a x
lookupVal Nil Refl l = case l of {}
lookupVal (Cons y _) Refl LHere = MkIs y
lookupVal (Cons _ ys) Refl (LThere l) = lookupVal ys Refl l

evalLookup :: Nat
evalLookup = unIs (lookupVal (Cons Z (Cons (S Z) Nil)) Refl (LThere LHere))

-- | Closed equality check using polymorphic @symPoly@.
evalSymPoly :: Nat :~: Nat
evalSymPoly = Refl

-- | Closed equality check on @Nat@ values via @symPoly@.
evalSymPolyZ :: Z :~: Z
evalSymPolyZ = symPoly Refl
