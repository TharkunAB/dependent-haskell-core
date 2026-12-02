{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Real Dependent Core exercising Slice 7: higher-kinded type constructor
parameters (@f :: Type -> Type@, @f :: Nat -> Type@, dependent kind arrows
@f :: forall (a :: Type) -> a -> Type@ and @p :: a -> Type@), curried
@TCon@/@TApp@, @CoApp@/@CoAppL@/@CoAppR@, partial @TyConApp@/@TyConAppCo@,
GHC-exact roles (@RTDApp@ vs @RTApp@), and higher-kinded existentials
(@TagTyArr@).
-}
module DepHigherKind where

import Data.Coerce (coerce)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))

data Nat = Z | S Nat

data L a = Nil | Cons a (L a)

data Tag (n :: Nat) = MkTag Bool

plus :: Nat -> Nat -> Nat
plus Z y = y
plus (S x) y = S (plus x y)

plusZero :: foreach (n :: Nat) -> plus n Z :~: n
plusZero Z = Refl
plusZero (S k) = case plusZero k of
    Refl -> Refl

-- | Higher-kinded parameter @f :: Type -> Type@.
data HK (f :: Type -> Type) (a :: Type) = MkHK (f a)

useHK :: forall (a :: Type). HK Maybe a -> Bool
useHK (MkHK Nothing) = False
useHK (MkHK (Just _)) = True

evalUseHK :: Bool
evalUseHK = useHK (MkHK (Just True))

-- | Natural transformation over a higher-kinded container.
mapHK ::
    forall (f :: Type -> Type) (g :: Type -> Type) (a :: Type).
    (forall (x :: Type). f x -> g x) ->
    HK f a ->
    HK g a
mapHK nt (MkHK fx) = MkHK (nt fx)

maybeToL :: forall (x :: Type). Maybe x -> L x
maybeToL Nothing = Nil
maybeToL (Just x) = Cons x Nil

evalMapHK :: Bool
evalMapHK = case mapHK maybeToL (MkHK (Just True)) of
    MkHK Nil -> False
    MkHK (Cons b _) -> b

-- | Higher-kinded parameter indexed by a term (@f :: Nat -> Type@).
data NatF (f :: Nat -> Type) (n :: Nat) = MkNatF (f n)

useNatF :: forall (n :: Nat). NatF Tag n -> Bool
useNatF (MkNatF (MkTag b)) = b

evalNatF :: Bool
evalNatF = useNatF (MkNatF (MkTag True))

-- | Dependent kind arrow @f :: forall (a :: Type) -> a -> Type@.
data PairDep (a :: Type) (x :: a) = MkPairDep Bool

data DepHK (f :: forall (a :: Type) -> a -> Type) (a :: Type) (x :: a) = MkDepHK (f a x)

useDepHK :: forall (a :: Type) (x :: a). DepHK PairDep a x -> Bool
useDepHK (MkDepHK (MkPairDep b)) = b

evalDepHK :: Bool
evalDepHK = useDepHK (MkDepHK (MkPairDep True :: PairDep Nat Z))

-- | Dependent higher-kinded predicate over a list (@p :: a -> Type@).
data All (a :: Type) (p :: a -> Type) (xs :: L a) where
    ANil :: All a p Nil
    ACons :: p x -> All a p xs -> All a p (Cons x xs)

headAll :: forall (a :: Type) (p :: a -> Type) (x :: a) (xs :: L a). All a p (Cons x xs) -> p x
headAll (ACons px _) = px

mapAll ::
    forall (a :: Type) (p :: a -> Type) (q :: a -> Type) (xs :: L a).
    (forall (x :: a). p x -> q x) ->
    All a p xs ->
    All a q xs
mapAll _ ANil = ANil
mapAll f (ACons px pxs) = ACons (f px) (mapAll f pxs)

evalAll :: Bool
evalAll = case headAll (mapAll (\(MkTag b) -> MkTag b) (ACons (MkTag True :: Tag Z) ANil)) of
    MkTag b -> b

-- | Nominal congruence on type applications ('CoApp') with both function and argument equalities.
congApp :: forall (f :: Type -> Type) (a :: Type) (b :: Type). (a :~: b) -> (f a :~: f b)
congApp Refl = Refl

congFun :: forall (f :: Type -> Type) (g :: Type -> Type) (a :: Type). (f :~: g) -> (f a :~: g a)
congFun Refl = Refl

-- | Cast through a higher-kinded type variable using 'CoApp' and a computed index equality.
castNatF :: forall (f :: Nat -> Type). foreach (n :: Nat) -> f (plus n Z) -> f n
castNatF n x = case plusZero n of
    Refl -> x

evalCastNatF :: Bool
evalCastNatF = case castNatF (S Z) (MkTag True :: Tag (plus (S Z) Z)) of
    MkTag b -> b

-- | Absurdity on curried applications of distinct type constructors ('CoAppL' + 'ApartCon').
impossibleHK :: forall (a :: Type) (b :: Type). (Maybe a :~: L b) -> Bool
impossibleHK = \case {}

-- | Partial type constructors and GHC-exact representational coercions.
newtype Age = MkAge Nat

data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

data MaybeBox (a :: Type) = MkMaybeBox (Maybe a)

coerceMaybeBox :: MaybeBox Age -> MaybeBox Nat
coerceMaybeBox = coerce

evalCoerceMaybeBox :: Nat
evalCoerceMaybeBox = case coerceMaybeBox (MkMaybeBox (Just (MkAge (S Z)))) of
    MkMaybeBox Nothing -> Z
    MkMaybeBox (Just n) -> n

data PartialBox (f :: Nat -> Type) = MkPartialBox (f Z)

-- | Uses partial @TyConApp@ (@Vec Age :: Nat -> Type@) and partial @TyConAppCo Representational@.
coercePartial :: PartialBox (Vec Age) -> PartialBox (Vec Nat)
coercePartial = coerce

evalCoercePartial :: Bool
evalCoercePartial = case coercePartial (MkPartialBox (VNil :: Vec Age Z)) of
    MkPartialBox VNil -> True

data FlipApp (f :: Type -> Type) (a :: Type) = MkFlipApp (f Bool)

coerceFlip :: FlipApp Maybe Age -> FlipApp Maybe Nat
coerceFlip = coerce

evalCoerceFlip :: Bool
evalCoerceFlip = case coerceFlip (MkFlipApp (Just True)) of
    MkFlipApp Nothing -> False
    MkFlipApp (Just b) -> b

-- | Higher-kinded existential ('SEx (KFun KType KType)', 'TagTyArr').
data HKEx (a :: Type) where
    MkHKEx :: forall (a :: Type) (f :: Type -> Type). f a -> HKEx a

useHKEx :: forall (a :: Type). HKEx a -> Bool
useHKEx (MkHKEx _) = True

evalHKEx :: Bool
evalHKEx = useHKEx (MkHKEx (Just True))
