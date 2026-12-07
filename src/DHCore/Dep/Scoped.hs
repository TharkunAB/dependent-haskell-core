{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Declaration scope evidence and its forcing functions.

See Note [Bounds of declaration syntax] in "DHCore.Dep.Indexed.Syntax" and
Note [Scope-indexed Desc transport] in "DHCore.Dep.Indexed.Desc".
-}
module DHCore.Dep.Scoped (
    indexTypeScope,
    ScopedK,
    checkScopedK,
    scopedKSize,
    ScopedKCo,
    checkScopedKCo,
    scopedKCoSize,
    ScopedTy,
    checkScopedTy,
    scopedTySize,
    ScopedTys,
    checkScopedTys,
    scopedTysSize,
    ScopedCo,
    checkScopedCo,
    scopedCoSize,
    ScopedCos,
    checkScopedCos,
    scopedCosSize,
    ScopedRCo,
    checkScopedRCo,
    scopedRCoSize,
    ScopedRArg,
    checkScopedRArg,
    scopedRArgSize,
    ScopedRArgs,
    checkScopedRArgs,
    scopedRArgsSize,
    ScopedSubMultCo,
    checkScopedSubMultCo,
    scopedSubMultCoSize,
    ScopedE,
    checkScopedE,
    scopedESize,
    ScopedEs,
    checkScopedEs,
    scopedEsSize,
) where

import DHCore.Dep.Indexed (ScopedK, ScopedTy, indexTypeScope)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Indexed.Desc (ssizeTm4, ssizeTms4)
import DHCore.Dep.Indexed.View (
    toSDescCo,
    toSDescCos,
    toSDescE,
    toSDescEs,
    toSDescK,
    toSDescKCo,
    toSDescRArg,
    toSDescRArgs,
    toSDescRCo,
    toSDescSubMultCo,
    toSDescTy,
    toSDescTys,
 )
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Check the scope of a raw Kind.
checkScopedK :: foreach (d :: Nat) (n :: Nat) (t :: Kind) -> Maybe (ScopedK d n t)
checkScopedK = I.elaborateK

-- | Force the checked Kind and its equality proof.
scopedKSize :: ScopedK d n t -> Int
scopedKSize (I.ImageK (Is t) Refl) = ssizeTm4 (toSDescK t)

-- | A scoped KCo together with its raw projection.
type ScopedKCo :: Nat -> Nat -> KCo -> Type
type ScopedKCo d n = I.ImageKCo (I.Bounds d n)

-- | Check the scope of a raw KCo.
checkScopedKCo :: foreach (d :: Nat) (n :: Nat) (t :: KCo) -> Maybe (ScopedKCo d n t)
checkScopedKCo = I.elaborateKCo

-- | Force the checked KCo and its equality proof.
scopedKCoSize :: ScopedKCo d n t -> Int
scopedKCoSize (I.ImageKCo (Is t) Refl) = ssizeTm4 (toSDescKCo t)

-- | Check the scope of a raw Ty.
checkScopedTy :: foreach (d :: Nat) (n :: Nat) (t :: Ty) -> Maybe (ScopedTy d n t)
checkScopedTy = I.elaborateTy

-- | Force the checked Ty and its equality proof.
scopedTySize :: ScopedTy d n t -> Int
scopedTySize (I.ImageTy (Is t) Refl) = ssizeTm4 (toSDescTy t)

-- | A scoped List Ty together with its raw projection.
type ScopedTys :: Nat -> Nat -> List Ty -> Type
type ScopedTys d n = I.ImageTys (I.Bounds d n)

-- | Check the scope of a raw List Ty.
checkScopedTys :: foreach (d :: Nat) (n :: Nat) (t :: List Ty) -> Maybe (ScopedTys d n t)
checkScopedTys = I.elaborateTys

-- | Force the checked List Ty and its equality proof.
scopedTysSize :: ScopedTys d n t -> Int
scopedTysSize (I.ImageTys (Is t) Refl) = ssizeTms4 (toSDescTys t)

-- | A scoped Co together with its raw projection.
type ScopedCo :: Nat -> Nat -> Co -> Type
type ScopedCo d n = I.ImageCo (I.Bounds d n)

-- | Check the scope of a raw Co.
checkScopedCo :: foreach (d :: Nat) (n :: Nat) (t :: Co) -> Maybe (ScopedCo d n t)
checkScopedCo = I.elaborateCo

-- | Force the checked Co and its equality proof.
scopedCoSize :: ScopedCo d n t -> Int
scopedCoSize (I.ImageCo (Is t) Refl) = ssizeTm4 (toSDescCo t)

-- | A scoped List Co together with its raw projection.
type ScopedCos :: Nat -> Nat -> List Co -> Type
type ScopedCos d n = I.ImageCos (I.Bounds d n)

-- | Check the scope of a raw List Co.
checkScopedCos :: foreach (d :: Nat) (n :: Nat) (t :: List Co) -> Maybe (ScopedCos d n t)
checkScopedCos = I.elaborateCos

-- | Force the checked List Co and its equality proof.
scopedCosSize :: ScopedCos d n t -> Int
scopedCosSize (I.ImageCos (Is t) Refl) = ssizeTms4 (toSDescCos t)

-- | A scoped RCo together with its raw projection.
type ScopedRCo :: Nat -> Nat -> RCo -> Type
type ScopedRCo d n = I.ImageRCo (I.Bounds d n)

-- | Check the scope of a raw RCo.
checkScopedRCo :: foreach (d :: Nat) (n :: Nat) (t :: RCo) -> Maybe (ScopedRCo d n t)
checkScopedRCo = I.elaborateRCo

-- | Force the checked RCo and its equality proof.
scopedRCoSize :: ScopedRCo d n t -> Int
scopedRCoSize (I.ImageRCo (Is t) Refl) = ssizeTm4 (toSDescRCo t)

-- | A scoped RArg together with its raw projection.
type ScopedRArg :: Nat -> Nat -> RArg -> Type
type ScopedRArg d n = I.ImageRArg (I.Bounds d n)

-- | Check the scope of a raw RArg.
checkScopedRArg :: foreach (d :: Nat) (n :: Nat) (t :: RArg) -> Maybe (ScopedRArg d n t)
checkScopedRArg = I.elaborateRArg

-- | Force the checked RArg and its equality proof.
scopedRArgSize :: ScopedRArg d n t -> Int
scopedRArgSize (I.ImageRArg (Is t) Refl) = ssizeTm4 (toSDescRArg t)

-- | A scoped List RArg together with its raw projection.
type ScopedRArgs :: Nat -> Nat -> List RArg -> Type
type ScopedRArgs d n = I.ImageRArgs (I.Bounds d n)

-- | Check the scope of a raw List RArg.
checkScopedRArgs :: foreach (d :: Nat) (n :: Nat) (t :: List RArg) -> Maybe (ScopedRArgs d n t)
checkScopedRArgs = I.elaborateRArgs

-- | Force the checked List RArg and its equality proof.
scopedRArgsSize :: ScopedRArgs d n t -> Int
scopedRArgsSize (I.ImageRArgs (Is t) Refl) = ssizeTms4 (toSDescRArgs t)

-- | A scoped SubMultCo together with its raw projection.
type ScopedSubMultCo :: Nat -> Nat -> SubMultCo -> Type
type ScopedSubMultCo d n = I.ImageSubMultCo (I.Bounds d n)

-- | Check the scope of a raw SubMultCo.
checkScopedSubMultCo :: foreach (d :: Nat) (n :: Nat) (t :: SubMultCo) -> Maybe (ScopedSubMultCo d n t)
checkScopedSubMultCo = I.elaborateSubMultCo

-- | Force the checked SubMultCo and its equality proof.
scopedSubMultCoSize :: ScopedSubMultCo d n t -> Int
scopedSubMultCoSize (I.ImageSubMultCo (Is t) Refl) = ssizeTm4 (toSDescSubMultCo t)

-- | A scoped Expr together with its raw projection.
type ScopedE :: Nat -> Nat -> Expr -> Type
type ScopedE d n = I.ImageE (I.Bounds d n)

-- | Check the scope of a raw Expr.
checkScopedE :: foreach (d :: Nat) (n :: Nat) (t :: Expr) -> Maybe (ScopedE d n t)
checkScopedE = I.elaborateE

-- | Force the checked Expr and its equality proof.
scopedESize :: ScopedE d n t -> Int
scopedESize (I.ImageE (Is t) Refl) = ssizeTm4 (toSDescE t)

-- | A scoped List Expr together with its raw projection.
type ScopedEs :: Nat -> Nat -> List Expr -> Type
type ScopedEs d n = I.ImageEs (I.Bounds d n)

-- | Check the scope of a raw List Expr.
checkScopedEs :: foreach (d :: Nat) (n :: Nat) (t :: List Expr) -> Maybe (ScopedEs d n t)
checkScopedEs = I.elaborateEs

-- | Force the checked List Expr and its equality proof.
scopedEsSize :: ScopedEs d n t -> Int
scopedEsSize (I.ImageEs (Is t) Refl) = ssizeTms4 (toSDescEs t)
