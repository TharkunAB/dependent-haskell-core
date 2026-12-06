{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

{- | Real GHC Core example for Slice 9b-1: constructor coercion existentials
in worker telescopes ('HEq#', 'HRefl', and user heterogeneous GADTs).
-}
module DepHEq (
    Nat (..),
    Vec (..),
    heqRefl,
    heqCast,
    heqSym,
    heqTrans,
    heqVecRefl,
    heqVecSym,
    heqVecLen,
    heqDict,
    useHeqDict,
    heqDictCast,
    useHeqDictCast,
    MyHEq (..),
    useMyHEq,
    MyHEqVal (..),
    mkMyHEqVal,
    useMyHEqVal,
    TagH (..),
    tagHRefl,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..), (:~~:) (..), type (~~))

data Nat = Z | S Nat

data Vec a (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

-- | Polymorphic heterogeneous reflexivity via '$WHRefl'.
heqRefl :: forall (a :: Type) (x :: a). x :~~: x
heqRefl = HRefl

-- | Kind equality projection out of 'HRefl'.
heqCast :: forall (a :: Type) (b :: Type) (x :: a) (y :: b). x :~~: y -> a :~: b
heqCast HRefl = Refl

-- | Symmetry of '(:~~:)' via 'HRefl' kind and transported index proofs.
heqSym :: forall (a :: Type) (b :: Type) (x :: a) (y :: b). x :~~: y -> y :~~: x
heqSym HRefl = HRefl

-- | Transitivity of '(:~~:)'.
heqTrans ::
    forall (a :: Type) (b :: Type) (c :: Type) (x :: a) (y :: b) (z :: c).
    x :~~: y -> y :~~: z -> x :~~: z
heqTrans HRefl HRefl = HRefl

-- | Polymorphic vector heterogeneous reflexivity.
heqVecRefl :: forall (a :: Type) (n :: Nat) (xs :: Vec a n). xs :~~: xs
heqVecRefl = HRefl

-- | Heterogeneous symmetry on indexed vectors.
heqVecSym ::
    forall (a :: Type) (n :: Nat) (m :: Nat) (xs :: Vec a n) (ys :: Vec a m).
    xs :~~: ys -> ys :~~: xs
heqVecSym HRefl = HRefl

-- | Project length equality from a heterogeneous vector equality.
heqVecLen ::
    forall (a :: Type) (n :: Nat) (m :: Nat) (xs :: Vec a n) (ys :: Vec a m).
    xs :~~: ys -> n :~: m
heqVecLen HRefl = Refl

-- | Eliminate a boxed '(~~)' ('HEq#') dictionary into '(:~~:)'.
{-# NOINLINE heqDict #-}
heqDict :: forall (a :: Type) (b :: Type) (x :: a) (y :: b). (x ~~ y) => x :~~: y
heqDict = HRefl

-- | Construct a boxed '(~~)' dictionary via the 'HEq#' worker.
useHeqDict :: forall (a :: Type) (x :: a). x :~~: x
useHeqDict = heqDict @a @a @x @x

-- | Project kind equality from a boxed '(~~)' ('HEq#') dictionary.
{-# NOINLINE heqDictCast #-}
heqDictCast :: forall (a :: Type) (b :: Type) (x :: a) (y :: b). (x ~~ y) => a :~: b
heqDictCast = Refl

-- | Call a '(~~)'-constrained function via 'HEq#'.
useHeqDictCast :: forall (a :: Type) (x :: a). a :~: a
useHeqDictCast = heqDictCast @a @a @x @x

-- | User-defined heterogeneous equality GADT.
type MyHEq :: forall (a :: Type) (b :: Type). a -> b -> Type
data MyHEq x y where
    MkMyHEq :: forall (a :: Type) (x :: a). MyHEq x x

useMyHEq :: forall (a :: Type) (b :: Type) (x :: a) (y :: b). MyHEq x y -> a :~: b
useMyHEq MkMyHEq = Refl

-- | User-defined heterogeneous GADT with a payload field after the kind and index proofs.
type MyHEqVal :: forall (a :: Type) (b :: Type). a -> b -> Type
data MyHEqVal x y where
    MkMyHEqVal :: forall (a :: Type) (x :: a). a -> MyHEqVal x x

mkMyHEqVal :: forall (a :: Type) (x :: a). a -> MyHEqVal x x
mkMyHEqVal = MkMyHEqVal

useMyHEqVal :: forall (a :: Type) (b :: Type) (x :: a) (y :: b). MyHEqVal x y -> b
useMyHEqVal (MkMyHEqVal v) = v

-- | Promoted 'HRefl' constructor in a type index.
data TagH (a :: Type) (b :: Type) (x :: a) (y :: b) (p :: x :~~: y) = MkTagH

tagHRefl :: forall (a :: Type) (x :: a). TagH a a x x 'HRefl
tagHRefl = MkTagH
