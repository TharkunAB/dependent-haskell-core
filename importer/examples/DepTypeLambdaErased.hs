{-# LANGUAGE DependentTypes #-}

{- | Type lambdas that capture erased variables whose kinds give the lambda
family a dependent index binder. A capture of a matchable arrow kind gives
an inferred matchability binder. A capture @i :: Fin n@ gives the binder
@n@. The importer translates each such binder to 'ETLam'. See Note
[Type-level lambdas] in "DHCore.DepImport".
-}
module DepTypeLambdaErased where

import Data.Proxy (Proxy)
import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

data P (n :: Nat) = P

-- | An indexed datatype.
data Fin (n :: Nat) = FZ | FS (Fin n)

toN :: Fin n -> Nat
toN FZ = Z
toN (FS i) = S (toN i)

-- | Two lambdas that capture an erased f of a matchable arrow kind.
lamEqM :: forall (f :: Nat -> Nat). Proxy f -> (\y -> f y) :~: (\y -> f y)
lamEqM _ = Refl

-- | A beta step under the same capture: a cast.
betaM :: forall (f :: Nat -> Nat). P ((\y -> f (S y)) Z) -> P (f (S Z))
betaM p = p

-- | A case lambda under the same capture.
caseM :: forall (f :: Nat -> Nat). Proxy f -> P ((\y -> case y of {Z -> f Z; S k -> f k}) (S Z)) -> P (f Z)
caseM _ p = p

-- | Two captures, so two inferred matchability binders.
twoM :: forall (f :: Nat -> Nat) (g :: Nat -> Nat). Proxy f -> Proxy g -> P ((\y -> f (g y)) Z) -> P (f (g Z))
twoM _ _ p = p

-- | A capture @i :: Fin n@: the binder @n@ is visible, and the body uses it as a type argument.
finCap :: forall (n :: Nat) (i :: Fin n). Proxy i -> P ((\y -> plus y (toN i)) Z) -> P (toN i)
finCap _ p = p
