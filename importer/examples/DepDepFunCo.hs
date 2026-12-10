{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LogicalTypes #-}
{-# LANGUAGE TypeOperators #-}

{- | Non-reflexive dependent function coercions ('CoPiD', 'RCoPiD', 'CoPiDom')
and nominal casts inside types ('R.CastTy') in real GHC Core (slice 8b).
-}
module DepDepFunCo where

import Data.Coerce (coerce)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

plus :: Nat -> Nat -> Nat
plus Z y = y
plus (S x) y = S (plus x y)

plusZero :: foreach (n :: Nat) -> plus n Z :~: n
plusZero Z = Refl
plusZero (S m) = case plusZero m of
    Refl -> Refl

data Tag (n :: Nat) = MkTag Bool

data Keep (n :: Nat) (t :: Tag n) = MkKeep Bool

data PolyTag (a :: Type) (x :: a) = MkPolyTag Bool

newtype BoxKeep (n :: Nat) (t :: Tag n) = MkBoxKeep (Keep n t)

-- | Cast a dependent function's abstract domain along @a :~: b@ (non-reflexive DepFunCo).
castPiDom ::
    forall (a :: Type) (b :: Type).
    a :~: b ->
    (foreach (x :: a) -> Bool) ->
    (foreach (y :: b) -> Bool)
castPiDom Refl f = f

-- | Cast a dependent function whose codomain depends on both the type and retained binder.
castPiPoly ::
    forall (a :: Type) (b :: Type).
    a :~: b ->
    (foreach (x :: a) -> PolyTag a x) ->
    (foreach (y :: b) -> PolyTag b y)
castPiPoly Refl f = f

-- | Cast a dependent function's indexed domain along a source-table equation @plus n Z :~: n@.
castPiStep ::
    foreach (n :: Nat) ->
    (foreach (x :: Tag (plus n Z)) -> Keep (plus n Z) x) ->
    (foreach (y :: Tag n) -> Keep n y)
castPiStep n f = case plusZero n of
    Refl -> f

-- | Same cast, using a GADT-boxed dependent function to force a real DepFunCo cast at -O0/-O1.
data PiBox (f :: Type) = MkPiBox f

castPiBox ::
    forall (a :: Type) (b :: Type).
    a :~: b ->
    PiBox (foreach (x :: a) -> PolyTag a x) ->
    PiBox (foreach (y :: b) -> PolyTag b y)
castPiBox Refl box = box

castPiBoxStep ::
    foreach (n :: Nat) ->
    PiBox (foreach (x :: Tag (plus n Z)) -> Keep (plus n Z) x) ->
    PiBox (foreach (y :: Tag n) -> Keep n y)
castPiBoxStep n box = case plusZero n of
    Refl -> box

-- | Unwrap a dependent newtype under a dependent function binder.
unwrapBoxKeep ::
    foreach (n :: Nat) ->
    (foreach (y :: Tag n) -> BoxKeep n y) ->
    (foreach (y :: Tag n) -> Keep n y)
unwrapBoxKeep _ = coerce

-- | Combine a non-reflexive nominal DepFunCo cast with a dependent newtype codomain coercion.
castPiStepAndNewtype ::
    foreach (n :: Nat) ->
    (foreach (x :: Tag (plus n Z)) -> BoxKeep (plus n Z) x) ->
    (foreach (y :: Tag n) -> Keep n y)
castPiStepAndNewtype n f =
    unwrapBoxKeep n (case plusZero n of Refl -> f)

-- | Closed evaluation tests.
evalCastPiDom :: Bool
evalCastPiDom = castPiDom (Refl @Nat) (\_ -> True) (S Z)

evalCastPiPoly :: Bool
evalCastPiPoly = case castPiPoly (Refl @Nat) (\_ -> MkPolyTag True) (S Z) of
    MkPolyTag b -> b

evalCastPiStep :: Bool
evalCastPiStep = case castPiStep (S Z) (\_ -> MkKeep True) (MkTag False) of
    MkKeep b -> b

evalCastPiBoxStep :: Bool
evalCastPiBoxStep = case castPiBoxStep (S Z) (MkPiBox (\_ -> MkKeep True)) of
    MkPiBox f -> case f (MkTag False) of
        MkKeep b -> b

evalCastPiStepAndNewtype :: Bool
evalCastPiStepAndNewtype =
    case castPiStepAndNewtype (S Z) (\_ -> MkBoxKeep (MkKeep True)) (MkTag False) of
        MkKeep b -> b

-- | The same proof with a logical retained recursion argument.
plusZeroL :: foreach (n %L :: Nat) -> plus n Z :~: n
plusZeroL Z = Refl
plusZeroL (S n) = case plusZeroL n of Refl -> Refl
