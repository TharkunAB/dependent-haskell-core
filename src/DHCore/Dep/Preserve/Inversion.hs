{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Invert kinding and typing derivations.
module DHCore.Dep.Preserve.Inversion (
    SplitAppKind (..),
    AppChain (..),
    splitAppKind (..),
    NominalCastTyping (..),
    nominalCastTyping,
    RepCastTyping (..),
    repCastTyping,
) where

import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr (..), Kind (..), Ty (..), applyTyArgs (..), substKind (..), typeRepl (..))
import DHCore.Dep.Typing (CoHas, Entry (..), HasKind (..), HasType (..), RCoHas, TypeRetKind)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Chain of 'KApp' kinding steps over an argument list @ts@.
type AppChain :: Sig -> List Entry -> Ty -> Kind -> List Ty -> Kind -> Type
data AppChain sig g f kf ts k where
    ACNil :: AppChain sig g f k [] k
    ACCons ::
        HasKind sig g a k1 ->
        TypeRetKind k2 ->
        AppChain sig g (TApp f a) (substKind Zero (typeRepl a) k2) ts k ->
        AppChain sig g f (KFun m k1 k2) (a : ts) k

-- | Result of splitting @HasKind sig g (applyTyArgs f ts) k@ into head and argument chain.
type SplitAppKind :: Sig -> List Entry -> Ty -> List Ty -> Kind -> Type
data SplitAppKind sig g f ts k where
    SplitAppKind ::
        HasKind sig g f kf ->
        AppChain sig g f kf ts k ->
        SplitAppKind sig g f ts k

-- | Split a kinding derivation of a curried type application @applyTyArgs f ts@.
splitAppKind ::
    forall sig g k.
    foreach (f :: Ty) (ts :: List Ty) ->
    HasKind sig g (applyTyArgs f ts) k ->
    SplitAppKind sig g f ts k
splitAppKind _ [] hk = SplitAppKind hk ACNil
splitAppKind f (t : ts) hk = case splitAppKind (TApp f t) ts hk of
    SplitAppKind (KApp kf ka trk) chain -> SplitAppKind kf (ACCons ka trk chain)

-- | The operand and coercion of a nominal cast with any result layout.
data NominalCastTyping sig g e co t where
    NominalCastTyping :: HasType sig g e s -> CoHas sig g co s t -> NominalCastTyping sig g e co t

-- | Invert a typed nominal cast.
nominalCastTyping :: HasType sig g (ECast e co) t -> NominalCastTyping sig g e co t
nominalCastTyping (TyCast de co _) = NominalCastTyping de co
nominalCastTyping (TyCastPrim de co) = NominalCastTyping de co
nominalCastTyping (TyCastSolo de co _) = NominalCastTyping de co

-- | The operand and coercion of a representational cast with any result layout.
data RepCastTyping sig g e co t where
    RepCastTyping :: HasType sig g e s -> RCoHas sig g co s t -> RepCastTyping sig g e co t

-- | Invert a typed representational cast.
repCastTyping :: HasType sig g (ECastR e co) t -> RepCastTyping sig g e co t
repCastTyping (TyCastR de co _) = RepCastTyping de co
repCastTyping (TyCastRPrim de co) = RepCastTyping de co
repCastTyping (TyCastRSolo de co _) = RepCastTyping de co
