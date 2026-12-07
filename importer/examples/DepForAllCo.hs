{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

{- | Real GHC Core example for Slice 9b item 3: heterogeneous nominal equality
binders, kind coercions ('KCo'), non-reflexive 'ForAllCo' ('CoAllD' /
'RCoAllD'), and heterogeneous application ('CoApp').
-}
module DepForAllCo (
    Nat (..),
    Tag (..),
    Box (..),
    ProxyK (..),
    HetFunEq (..),
    WrapIndex (..),
    WrapIndexRep (..),
    WrapConst (..),
    WrapConstRep (..),
    WrapHigher (..),
    WrapHigherRep (..),
    WrapHigherConst (..),
    WrapHigherConstRep (..),
    WrapIndexLHS (..),
    WrapIndexRHS (..),
    WrapConstLHS (..),
    WrapConstRHS (..),
    WrapHigherLHS (..),
    WrapHigherRHS (..),
    idNat,
    forAllIndexDep,
    forAllHigherDep,
    hetApp,
    hetEqBinder,
    hetCoArrTransport,
    coerceWrapIndex,
    coerceWrapConst,
    coerceWrapHigher,
    coerceWrapHigherConst,
    coerceWrapIndexStep,
    coerceWrapHigherStep,
    coerceForAllIndex,
    coerceForAllConst,
    coerceForAllHigher,
    wrapIndexUnwrap,
    wrapHigherUnwrap,
    useForAllIndexDep,
    useForAllHigherDep,
    useHetApp,
) where

import Data.Coerce (coerce)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..), (:~~:) (..), type (~~))

data Nat = Z | S Nat

data Tag (n :: Nat) = MkTag Bool

data Box (a :: Type) (x :: a) = MkBox Bool | EmptyBox

data ProxyK (k :: Type) (f :: k -> Type) = MkProxyK Bool

-- | Heterogeneous equality between higher-kinded type constructors @f :: Tag n -> Type@ and @g :: Tag m -> Type@.
type HetFunEq :: forall (n :: Nat) (m :: Nat) -> (Tag n -> Type) -> (Tag m -> Type) -> Type
data HetFunEq n m f g where
    HetFunRefl :: HetFunEq n n f f

-- | Retained identity function on 'Nat' for reduction-driven kind coercions.
idNat :: foreach (n :: Nat) -> Nat
idNat Z = Z
idNat (S n) = S n

-- | Newtype over an index-kinded universal: coercing across @n ~ m@ emits non-reflexive 'ForAllCo'.
newtype WrapIndex (n :: Nat) = MkWrapIndex (forall (x :: Tag n). Box (Tag n) x -> Bool)

-- | Second newtype with the same representation, forcing representational 'ForAllCo' ('RCoAllD').
newtype WrapIndexRep (n :: Nat) = MkWrapIndexRep (forall (x :: Tag n). Box (Tag n) x -> Bool)

-- | Constant-body newtype over an index-kinded universal.
newtype WrapConst (n :: Nat) = MkWrapConst (forall (x :: Tag n). Bool)

-- | Second constant-body newtype over an index-kinded universal.
newtype WrapConstRep (n :: Nat) = MkWrapConstRep (forall (x :: Tag n). Bool)

-- | Newtype over a higher-kinded universal whose function-kind domain depends on @n@.
newtype WrapHigher (n :: Nat) = MkWrapHigher (forall (f :: Tag n -> Type). ProxyK (Tag n) f -> Bool)

-- | Second higher-kinded newtype with the same representation.
newtype WrapHigherRep (n :: Nat) = MkWrapHigherRep (forall (f :: Tag n -> Type). ProxyK (Tag n) f -> Bool)

-- | Constant-body newtype over a higher-kinded universal.
newtype WrapHigherConst (n :: Nat) = MkWrapHigherConst (forall (f :: Tag n -> Type). Bool)

-- | Second constant-body higher-kinded newtype.
newtype WrapHigherConstRep (n :: Nat) = MkWrapHigherConstRep (forall (f :: Tag n -> Type). Bool)

-- | Nullary newtypes forcing GHC to emit genuine non-reflexive 'ForAllCo' ('RCoAllD') across @idNat Z ~ Z@.
newtype WrapIndexLHS = MkWrapIndexLHS (forall (x :: Tag (idNat Z)). Box (Tag (idNat Z)) x -> Bool)

newtype WrapIndexRHS = MkWrapIndexRHS (forall (x :: Tag Z). Box (Tag Z) x -> Bool)

newtype WrapConstLHS = MkWrapConstLHS (forall (x :: Tag (idNat Z)). Bool)

newtype WrapConstRHS = MkWrapConstRHS (forall (x :: Tag Z). Bool)

newtype WrapHigherLHS = MkWrapHigherLHS (forall (f :: Tag (idNat Z) -> Type). ProxyK (Tag (idNat Z)) f -> Bool)

newtype WrapHigherRHS = MkWrapHigherRHS (forall (f :: Tag Z -> Type). ProxyK (Tag Z) f -> Bool)

-- | Dependent-body transport across a changed index kind.
{-# NOINLINE forAllIndexDep #-}
forAllIndexDep ::
    forall (n :: Nat) (m :: Nat).
    n :~: m ->
    (forall (x :: Tag n). Box (Tag n) x -> Bool) ->
    (forall (x :: Tag m). Box (Tag m) x -> Bool)
forAllIndexDep Refl g = g

-- | Dependent-body transport across a changed higher-kinded function kind.
{-# NOINLINE forAllHigherDep #-}
forAllHigherDep ::
    forall (n :: Nat) (m :: Nat).
    n :~: m ->
    (forall (f :: Tag n -> Type). ProxyK (Tag n) f -> Bool) ->
    (forall (f :: Tag m -> Type). ProxyK (Tag m) f -> Bool)
forAllHigherDep Refl g = g

-- | Heterogeneous type application across a changed function-kind domain.
{-# NOINLINE hetApp #-}
hetApp ::
    forall (n :: Nat) (m :: Nat) (f :: Tag n -> Type) (g :: Tag m -> Type) (x :: Tag n) (y :: Tag m).
    HetFunEq n m f g ->
    x :~~: y ->
    f x ->
    g y
hetApp HetFunRefl HRefl v = v

-- | Direct heterogeneous nominal equality binder @(x ~~ y) => ...@ in a function type.
{-# NOINLINE hetEqBinder #-}
hetEqBinder ::
    forall (a :: Type) (b :: Type) (x :: a) (y :: b).
    (x ~~ y) =>
    Box a x ->
    Box b y
hetEqBinder (MkBox b) = MkBox b
hetEqBinder EmptyBox = EmptyBox

-- | Transporting a coercion-abstracted type across an endpoint equality.
{-# NOINLINE hetCoArrTransport #-}
hetCoArrTransport ::
    forall (n :: Nat) (m :: Nat) (x :: Tag n) (y :: Tag m).
    n :~: m ->
    x :~~: y ->
    ((x ~~ y) => Bool) ->
    ((y ~~ y) => Bool)
hetCoArrTransport Refl HRefl f = f

-- | Representational non-reflexive 'ForAllCo' ('RCoAllD' + 'KCoTy') via 'coerce'.
{-# NOINLINE coerceWrapIndex #-}
coerceWrapIndex :: forall (n :: Nat) (m :: Nat). n :~: m -> WrapIndex n -> WrapIndexRep m
coerceWrapIndex Refl = coerce

-- | Constant-body representational non-reflexive 'ForAllCo' ('RCoAllD' + 'KCoTy').
{-# NOINLINE coerceWrapConst #-}
coerceWrapConst :: forall (n :: Nat) (m :: Nat). n :~: m -> WrapConst n -> WrapConstRep m
coerceWrapConst Refl = coerce

-- | Higher-kinded representational non-reflexive 'ForAllCo' ('RCoAllD' + 'KCoFunK' + 'KCoTy').
{-# NOINLINE coerceWrapHigher #-}
coerceWrapHigher :: forall (n :: Nat) (m :: Nat). n :~: m -> WrapHigher n -> WrapHigherRep m
coerceWrapHigher Refl = coerce

-- | Constant-body higher-kinded representational non-reflexive 'ForAllCo'.
{-# NOINLINE coerceWrapHigherConst #-}
coerceWrapHigherConst :: forall (n :: Nat) (m :: Nat). n :~: m -> WrapHigherConst n -> WrapHigherConstRep m
coerceWrapHigherConst Refl = coerce

-- | Closed step-driven non-reflexive 'ForAllCo' over @idNat Z ~ Z@.
coerceWrapIndexStep :: WrapIndex (idNat Z) -> WrapIndexRep Z
coerceWrapIndexStep = coerce

-- | Closed step-driven higher-kinded non-reflexive 'ForAllCo' over @idNat Z ~ Z@.
coerceWrapHigherStep :: WrapHigher (idNat Z) -> WrapHigherRep Z
coerceWrapHigherStep = coerce

-- | Genuine real-Core non-reflexive 'ForAllCo' ('RCoAllD' + 'KCoTy') with dependent body.
coerceForAllIndex :: WrapIndexLHS -> WrapIndexRHS
coerceForAllIndex = coerce

-- | Genuine real-Core non-reflexive 'ForAllCo' ('RCoAllD' + 'KCoTy') with constant body.
coerceForAllConst :: WrapConstLHS -> WrapConstRHS
coerceForAllConst = coerce

-- | Genuine real-Core non-reflexive 'ForAllCo' ('RCoAllD' + 'KCoFunK' + 'KCoTy') with dependent body.
coerceForAllHigher :: WrapHigherLHS -> WrapHigherRHS
coerceForAllHigher = coerce

-- | Unwrapping 'WrapIndex' across @idNat Z ~ Z@.
wrapIndexUnwrap :: WrapIndex (idNat Z) -> forall (x :: Tag Z). Box (Tag Z) x -> Bool
wrapIndexUnwrap (MkWrapIndex f) = f

-- | Unwrapping 'WrapHigher' across @idNat Z ~ Z@.
wrapHigherUnwrap :: WrapHigher (idNat Z) -> forall (f :: Tag Z -> Type). ProxyK (Tag Z) f -> Bool
wrapHigherUnwrap (MkWrapHigher f) = f

-- | Closed caller of 'forAllIndexDep' across @idNat Z ~ Z@.
useForAllIndexDep :: (forall (x :: Tag (idNat Z)). Box (Tag (idNat Z)) x -> Bool) -> Bool
useForAllIndexDep f = forAllIndexDep @(idNat Z) @Z Refl f @(MkTag True) (MkBox True)

-- | Closed caller of 'forAllHigherDep' across @idNat Z ~ Z@.
useForAllHigherDep :: (forall (f :: Tag (idNat Z) -> Type). ProxyK (Tag (idNat Z)) f -> Bool) -> Bool
useForAllHigherDep f = forAllHigherDep @(idNat Z) @Z Refl f @(Box (Tag Z)) (MkProxyK True)

-- | Closed caller of 'hetApp' across @idNat Z ~ Z@.
useHetApp ::
    forall (x :: Tag (idNat Z)) (y :: Tag Z).
    x :~~: y ->
    Box (Tag (idNat Z)) x ->
    Box (Tag Z) y
useHetApp eq = hetApp @(idNat Z) @Z @(Box (Tag (idNat Z))) @(Box (Tag Z)) @x @y HetFunRefl eq
