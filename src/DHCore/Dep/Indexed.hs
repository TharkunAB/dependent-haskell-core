{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Intrinsically scoped syntax and its elaboration from raw Core.

The concrete scope-indexed datatypes and their 'forgetK'..'forgetEs'
projections live in "DHCore.Dep.Indexed.Syntax". Elaboration transports
generically from "DHCore.Dep.Indexed.Desc" through "DHCore.Dep.Indexed.View".
See Note [Scope-indexed Desc transport] in "DHCore.Dep.Indexed.Desc".
-}
module DHCore.Dep.Indexed (
    module DHCore.Dep.Indexed.Syntax,
    elaborateK,
    elaborateKCo,
    elaborateTy,
    elaborateCo,
    elaborateRCo,
    elaborateRArg,
    elaborateSubMultCo,
    elaborateSizeOrd,
    elaborateSizeSub,
    elaborateE,
    elaborateTys,
    elaborateCos,
    elaborateRArgs,
    elaborateEs,
) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Indexed.Desc (elaborateTm4, elaborateTms4)
import DHCore.Dep.Indexed.Syntax
import DHCore.Dep.Indexed.View (
    liftImageCo,
    liftImageCos,
    liftImageE,
    liftImageEs,
    liftImageK,
    liftImageKCo,
    liftImageRArg,
    liftImageRArgs,
    liftImageRCo,
    liftImageSizeOrd,
    liftImageSizeSub,
    liftImageSubMultCo,
    liftImageTy,
    liftImageTys,
 )
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Syntax.Desc (
    toDescCo (..),
    toDescCos (..),
    toDescE (..),
    toDescEs (..),
    toDescK (..),
    toDescKCo (..),
    toDescRArg (..),
    toDescRArgs (..),
    toDescRCo (..),
    toDescSizeOrd (..),
    toDescSizeSub (..),
    toDescSubMultCo (..),
    toDescTy (..),
    toDescTys (..),
 )
import Data.Nat.Dependent (Nat)
import GHC.List (List)

-- | Elaborate raw K and establish its round trip.
elaborateK :: foreach (d :: Nat) (n :: Nat) (raw :: R.Kind) -> Maybe (ImageK (Bounds d n) raw)
elaborateK d n raw = elaborateTm4 d n (toDescK raw) >>=? \img -> Just (liftImageK raw img)

-- | Elaborate raw KCo and establish its round trip.
elaborateKCo :: foreach (d :: Nat) (n :: Nat) (raw :: R.KCo) -> Maybe (ImageKCo (Bounds d n) raw)
elaborateKCo d n raw = elaborateTm4 d n (toDescKCo raw) >>=? \img -> Just (liftImageKCo raw img)

-- | Elaborate raw Ty and establish its round trip.
elaborateTy :: foreach (d :: Nat) (n :: Nat) (raw :: R.Ty) -> Maybe (ImageTy (Bounds d n) raw)
elaborateTy d n raw = elaborateTm4 d n (toDescTy raw) >>=? \img -> Just (liftImageTy raw img)

-- | Elaborate raw Co and establish its round trip.
elaborateCo :: foreach (d :: Nat) (n :: Nat) (raw :: R.Co) -> Maybe (ImageCo (Bounds d n) raw)
elaborateCo d n raw = elaborateTm4 d n (toDescCo raw) >>=? \img -> Just (liftImageCo raw img)

-- | Elaborate raw RCo and establish its round trip.
elaborateRCo :: foreach (d :: Nat) (n :: Nat) (raw :: R.RCo) -> Maybe (ImageRCo (Bounds d n) raw)
elaborateRCo d n raw = elaborateTm4 d n (toDescRCo raw) >>=? \img -> Just (liftImageRCo raw img)

-- | Elaborate raw RArg and establish its round trip.
elaborateRArg :: foreach (d :: Nat) (n :: Nat) (raw :: R.RArg) -> Maybe (ImageRArg (Bounds d n) raw)
elaborateRArg d n raw = elaborateTm4 d n (toDescRArg raw) >>=? \img -> Just (liftImageRArg raw img)

-- | Elaborate raw SubMultCo and establish its round trip.
elaborateSubMultCo :: foreach (d :: Nat) (n :: Nat) (raw :: R.SubMultCo) -> Maybe (ImageSubMultCo (Bounds d n) raw)
elaborateSubMultCo d n raw = elaborateTm4 d n (toDescSubMultCo raw) >>=? \img -> Just (liftImageSubMultCo raw img)

-- | Elaborate raw SizeOrdEv and establish its round trip.
elaborateSizeOrd :: foreach (d :: Nat) (n :: Nat) (raw :: R.SizeOrdEv) -> Maybe (ImageSizeOrd (Bounds d n) raw)
elaborateSizeOrd d n raw = elaborateTm4 d n (toDescSizeOrd raw) >>=? \img -> Just (liftImageSizeOrd raw img)

-- | Elaborate raw SizeSubEv and establish its round trip.
elaborateSizeSub :: foreach (d :: Nat) (n :: Nat) (raw :: R.SizeSubEv) -> Maybe (ImageSizeSub (Bounds d n) raw)
elaborateSizeSub d n raw = elaborateTm4 d n (toDescSizeSub raw) >>=? \img -> Just (liftImageSizeSub raw img)

-- | Elaborate raw E and establish its round trip.
elaborateE :: foreach (d :: Nat) (n :: Nat) (raw :: R.Expr) -> Maybe (ImageE (Bounds d n) raw)
elaborateE d n raw = elaborateTm4 d n (toDescE raw) >>=? \img -> Just (liftImageE raw img)

-- | Elaborate raw Tys and establish its round trip.
elaborateTys :: foreach (d :: Nat) (n :: Nat) (raw :: List R.Ty) -> Maybe (ImageTys (Bounds d n) raw)
elaborateTys d n raw = elaborateTms4 d n (toDescTys raw) >>=? \img -> Just (liftImageTys raw img)

-- | Elaborate raw Cos and establish its round trip.
elaborateCos :: foreach (d :: Nat) (n :: Nat) (raw :: List R.Co) -> Maybe (ImageCos (Bounds d n) raw)
elaborateCos d n raw = elaborateTms4 d n (toDescCos raw) >>=? \img -> Just (liftImageCos raw img)

-- | Elaborate raw RArgs and establish its round trip.
elaborateRArgs :: foreach (d :: Nat) (n :: Nat) (raw :: List R.RArg) -> Maybe (ImageRArgs (Bounds d n) raw)
elaborateRArgs d n raw = elaborateTms4 d n (toDescRArgs raw) >>=? \img -> Just (liftImageRArgs raw img)

-- | Elaborate raw Es and establish its round trip.
elaborateEs :: foreach (d :: Nat) (n :: Nat) (raw :: List R.Expr) -> Maybe (ImageEs (Bounds d n) raw)
elaborateEs d n raw = elaborateTms4 d n (toDescEs raw) >>=? \img -> Just (liftImageEs raw img)
