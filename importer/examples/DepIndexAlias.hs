{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeOperators #-}

{- | Computed-index @DEFAULT [cv]@ alias proofs ('isNativeIndexAliasAlt') and
dead trailing proof binders on non-vanilla GADT alternatives (Slice 11g).
-}
module DepIndexAlias (
    Nat (..),
    Ord3 (..),
    OrdW (..),
    isNotG (..),
    cmpOrdW,
    transOrd,
    GHeap (..),
    SomeGHeap (..),
    mergeGHeap,
    cmpNat (..),
    testAlias,
    testMerge,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (U)

data Nat = Z | S Nat

data Ord3 = L3 | E3 | G3

data OrdW (o :: Ord3) where
    LW :: OrdW L3
    EW :: OrdW E3
    GW :: OrdW G3

-- | Whether an ordering result is not 'G3'.
isNotG :: Ord3 -> Bool
isNotG L3 = True
isNotG E3 = True
isNotG G3 = False

-- | Inspect a computed comparison @cmp x y@ with a single @DEFAULT [cv]@ alias.
cmpOrdW ::
    forall (a :: Type).
    foreach (cmp :: a -> a -> Ord3) ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    OrdW (cmp x y)
cmpOrdW cmp x y = case cmp x y of
    L3 -> LW
    E3 -> EW
    G3 -> GW

-- | Nested computed-index cases chaining two @DEFAULT [cv]@ alias proofs.
transOrd ::
    forall (a :: Type).
    foreach (cmp :: a -> a -> Ord3) ->
    (foreach (u :: a) -> foreach (v :: a) -> foreach (w :: a) -> cmp u v :~: L3 -> cmp v w :~: L3 -> cmp u w :~: L3) ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    foreach (z :: a) ->
    isNotG (cmp x y) :~: True ->
    isNotG (cmp y z) :~: True ->
    (foreach (u :: a) -> foreach (v :: a) -> cmp u v :~: E3 -> u :~: v) ->
    isNotG (cmp x z) :~: True
transOrd cmp tr x y z eqXY eqYZ eqRefl = case cmp x y of
    L3 -> case cmp y z of
        L3 -> case tr x y z Refl Refl of Refl -> Refl
        E3 -> case eqRefl y z Refl of Refl -> Refl
        G3 -> case eqYZ of {}
    E3 -> case eqRefl x y Refl of Refl -> eqYZ
    G3 -> case eqXY of {}

-- | Non-vanilla GADT with a retained field whose empty alternative binds a dead trailing proof.
data GHeap (cmp :: a %U -> a %U -> Ord3) (lo :: a) (r :: Nat) where
    GEmpty :: forall (a :: Type) (cmp :: a %U -> a %U -> Ord3) (lo :: a). GHeap cmp lo Z
    GNode ::
        forall (a :: Type) (cmp :: a %U -> a %U -> Ord3) (lo :: a) (r :: Nat).
        foreach (x :: a) ->
        forall (r' :: Nat).
        (r ~ S r', isNotG (cmp lo x) ~ True) =>
        GHeap cmp x r' ->
        GHeap cmp lo r

-- | Existential rank wrapper over 'GHeap'.
data SomeGHeap (cmp :: a %U -> a %U -> Ord3) (lo :: a) where
    MkSomeGHeap :: forall (a :: Type) (cmp :: a %U -> a %U -> Ord3) (lo :: a) (r :: Nat). GHeap cmp lo r -> SomeGHeap cmp lo

-- | Match a non-vanilla GADT (dead trailing proof on 'GEmpty') and branch on computed @cmp x y@.
mergeGHeap ::
    forall (a :: Type) (r1 :: Nat) (r2 :: Nat).
    foreach (cmp :: a -> a -> Ord3) ->
    (foreach (u :: a) -> foreach (v :: a) -> cmp u v :~: G3 -> cmp v u :~: L3) ->
    foreach (lo :: a) ->
    GHeap cmp lo r1 ->
    GHeap cmp lo r2 ->
    SomeGHeap cmp lo
mergeGHeap cmp flipG _ h1 h2 = case h1 of
    GEmpty -> MkSomeGHeap h2
    GNode x t1 -> case h2 of
        GEmpty -> MkSomeGHeap h1
        GNode y t2 -> case cmp x y of
            L3 -> MkSomeGHeap (GNode x (GNode y t2))
            E3 -> MkSomeGHeap (GNode x (GNode y t2))
            G3 -> case flipG x y Refl of
                Refl -> MkSomeGHeap (GNode y (GNode x t1))

cmpNat :: Nat -> Nat -> Ord3
cmpNat Z Z = E3
cmpNat Z (S _) = L3
cmpNat (S _) Z = G3
cmpNat (S m) (S n) = cmpNat m n

flipNat :: foreach (u :: Nat) -> foreach (v :: Nat) -> cmpNat u v :~: G3 -> cmpNat v u :~: L3
flipNat Z Z eq = case eq of {}
flipNat Z (S _) eq = case eq of {}
flipNat (S _) Z Refl = Refl
flipNat (S m) (S n) eq = flipNat m n eq

ordWIsL :: forall (o :: Ord3). OrdW o -> Bool
ordWIsL LW = True
ordWIsL EW = False
ordWIsL GW = False

testAlias :: Bool
testAlias = ordWIsL (cmpOrdW cmpNat Z (S Z))

testMerge :: Bool
testMerge = case mergeGHeap cmpNat flipNat Z (GNode (S Z) GEmpty) (GNode Z GEmpty) of
    MkSomeGHeap (GNode Z (GNode (S Z) GEmpty)) -> True
    _ -> False
