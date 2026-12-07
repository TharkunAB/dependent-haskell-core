{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Syntactic equality of the kinds, types, coercions and expressions of the
second kernel, transported generically from "DHCore.Dep.Desc".

See Note [Multi-sorted Desc transport] in "DHCore.Dep.Desc".
-}
module DHCore.Dep.Eq (
    eqKind,
    eqMatchFlag (..),
    eqRetVis (..),
    eqTags,
    eqTy,
    eqTys,
    eqCo,
    eqCos,
    eqKCo,
    eqRCo,
    eqRArg,
    eqRArgs,
    eqE,
    eqEs,
) where

import DHCore.Dep.Desc (eqTm4, eqTms4)
import DHCore.Dep.Syntax (Co, Expr, KCo, Kind, RArg, RCo, Ty)
import DHCore.Dep.Syntax.Desc (
    eqMatchFlag (..),
    eqRetVis (..),
    eqSynTag,
    eqTags (..),
    toDescCo (..),
    toDescCoInj,
    toDescCos (..),
    toDescCosInj,
    toDescE (..),
    toDescEInj,
    toDescEs (..),
    toDescEsInj,
    toDescK (..),
    toDescKCo (..),
    toDescKCoInj,
    toDescKInj,
    toDescRArg (..),
    toDescRArgInj,
    toDescRArgs (..),
    toDescRArgsInj,
    toDescRCo (..),
    toDescRCoInj,
    toDescTy (..),
    toDescTyInj,
    toDescTys (..),
    toDescTysInj,
 )
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Syntactic equality of kinds.
eqKind :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)
eqKind a b = case eqTm4 eqSynTag (toDescK a) (toDescK b) of
    Just eq -> Just (toDescKInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of types.
eqTy :: foreach (a :: Ty) (b :: Ty) -> Maybe (a :~: b)
eqTy a b = case eqTm4 eqSynTag (toDescTy a) (toDescTy b) of
    Just eq -> Just (toDescTyInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of lists of types.
eqTys :: foreach (a :: List Ty) (b :: List Ty) -> Maybe (a :~: b)
eqTys a b = case eqTms4 eqSynTag (toDescTys a) (toDescTys b) of
    Just eq -> Just (toDescTysInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of nominal coercions.
eqCo :: foreach (a :: Co) (b :: Co) -> Maybe (a :~: b)
eqCo a b = case eqTm4 eqSynTag (toDescCo a) (toDescCo b) of
    Just eq -> Just (toDescCoInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of lists of nominal coercions.
eqCos :: foreach (a :: List Co) (b :: List Co) -> Maybe (a :~: b)
eqCos a b = case eqTms4 eqSynTag (toDescCos a) (toDescCos b) of
    Just eq -> Just (toDescCosInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of kind coercions.
eqKCo :: foreach (a :: KCo) (b :: KCo) -> Maybe (a :~: b)
eqKCo a b = case eqTm4 eqSynTag (toDescKCo a) (toDescKCo b) of
    Just eq -> Just (toDescKCoInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of representational coercions.
eqRCo :: foreach (a :: RCo) (b :: RCo) -> Maybe (a :~: b)
eqRCo a b = case eqTm4 eqSynTag (toDescRCo a) (toDescRCo b) of
    Just eq -> Just (toDescRCoInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of representational constructor arguments.
eqRArg :: foreach (a :: RArg) (b :: RArg) -> Maybe (a :~: b)
eqRArg a b = case eqTm4 eqSynTag (toDescRArg a) (toDescRArg b) of
    Just eq -> Just (toDescRArgInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of lists of representational constructor arguments.
eqRArgs :: foreach (a :: List RArg) (b :: List RArg) -> Maybe (a :~: b)
eqRArgs a b = case eqTms4 eqSynTag (toDescRArgs a) (toDescRArgs b) of
    Just eq -> Just (toDescRArgsInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of expressions.
eqE :: foreach (a :: Expr) (b :: Expr) -> Maybe (a :~: b)
eqE a b = case eqTm4 eqSynTag (toDescE a) (toDescE b) of
    Just eq -> Just (toDescEInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of lists of expressions.
eqEs :: foreach (a :: List Expr) (b :: List Expr) -> Maybe (a :~: b)
eqEs a b = case eqTms4 eqSynTag (toDescEs a) (toDescEs b) of
    Just eq -> Just (toDescEsInj a b eq)
    Nothing -> Nothing
