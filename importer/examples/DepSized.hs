{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE SizedTypes #-}
{-# LANGUAGE TypeApplications #-}

{- | Self-contained SizedTypes (@Size@/@ExtSize@, @<#@/@<=#@, @Delayed@,
@delay@/@force@, coinductive datatypes, and @coerceSize@) example.

Includes 'widenSListPhase2' as a fail-closed control verifying that
@DepImport@ fails closed on Phase-2 @sizeSubCov#@ (tracked as Merge #25b).
-}
module DepSized (
    Bool' (..),
    SNat (..),
    SList (..),
    ESList (..),
    CoBox (..),
    emptySList,
    singletonSList,
    consSList,
    headOrSList,
    emptyESList,
    consESList,
    unCoBox,
    mkDelayedPoly,
    forceDelayedPoly,
    coerceReflSList,
    coerceDelayedSub,
    widenSListPhase2,
) where

import Data.Kind (Type)
import GHC.Matchability (U)
import GHC.Size

data Bool' = F | T

data SNat (i :: Size) where
    SZ :: forall (i :: Size). SNat i
    SS :: forall (i :: Size) (j :: Size). (j <# i) => SNat j -> SNat i

data SList (i :: Size) a where
    SNil :: forall (i :: Size) a. SList i a
    SCons :: forall (i :: Size) (j :: Size) a. (j <# i) => a -> SList j a -> SList i a

data ESList (s :: ExtSize) a where
    ESNil :: forall (s :: ExtSize) a. ESList s a
    ESCons :: forall (s :: ExtSize) (j :: Size) a. (j <# s) => a -> ESList (Fin j) a -> ESList s a

{-# COINDUCTIVE CoBox #-}
data CoBox (i :: Size) a = MkCoBox a

emptySList :: forall (i :: Size) a. SList i a
emptySList = SNil

singletonSList :: forall a. a -> SList (SizeUp Size0) a
singletonSList x = SCons x (SNil @Size0)

consSList :: forall (i :: Size) a. a -> SList i a -> SList (SizeUp i) a
consSList x xs = SCons x xs

headOrSList :: forall (i :: Size) a. a -> SList i a -> a
headOrSList d SNil = d
headOrSList _ (SCons x _) = x

emptyESList :: forall a. ESList Infty a
emptyESList = ESNil

consESList :: forall (j :: Size) a. a -> ESList (Fin j) a -> ESList Infty a
consESList x xs = ESCons x xs

unCoBox :: forall (i :: Size) a. CoBox i a -> a
unCoBox (MkCoBox x) = x

mkDelayedPoly ::
    forall (i :: Size) (f :: Size %U -> Type).
    (forall (j :: Size). (j <# i) => f j) ->
    Delayed i f
mkDelayedPoly mk = delay @i (\ @j -> mk @j)

forceDelayedPoly ::
    forall (i :: Size) (j :: Size) (f :: Size %U -> Type).
    (j <# i) =>
    Delayed i f ->
    f j
forceDelayedPoly d = force @i @j d

coerceReflSList :: forall (i :: Size) a. SList i a -> SList i a
coerceReflSList xs = coerceSize @(SList i a) @(SList i a) xs

coerceDelayedSub ::
    forall (i :: Size) (j :: Size) (f :: Size %U -> Type).
    (j <=# i) =>
    Delayed i f ->
    Delayed j f
coerceDelayedSub d = coerceSize @(Delayed i f) @(Delayed j f) d

-- Phase-2 covariant datatype subtyping (sizeSubCov#): DepImport must fail closed.
widenSListPhase2 :: forall (i :: Size) (j :: Size) a. (i <=# j) => SList i a -> SList j a
widenSListPhase2 xs = coerceSize @(SList i a) @(SList j a) xs
