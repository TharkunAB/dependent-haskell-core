{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Instantiate the shipped combinators while the predicates and flags remain bound.
module DepExistsKindClients where

import Data.Kind (Type)
import qualified GHC.Exists as G
import GHC.Internal.Types (Matchability)

higherWithExists ::
    forall {m :: Matchability} (p :: (Type -> Type) %m -> Type) r.
    (exists (x :: (Type -> Type)) | p x) ->
    (forall (x :: (Type -> Type)) -> p x -> r) ->
    r
higherWithExists = G.withExists

higherMapExists ::
    forall
        {mp :: Matchability}
        {mq :: Matchability}
        (p :: (Type -> Type) %mp -> Type)
        (q :: (Type -> Type) %mq -> Type).
    (forall (x :: (Type -> Type)) -> p x -> q x) ->
    (exists (x :: (Type -> Type)) | p x) ->
    (exists (x :: (Type -> Type)) | q x)
higherMapExists = G.mapExists

higherUncurryExists ::
    forall
        {m1 :: Matchability}
        {m2 :: Matchability}
        (p :: (Type -> Type) %m1 -> (Type -> Type) %m2 -> Type)
        r.
    (exists (x :: (Type -> Type)) (y :: (Type -> Type)) | p x y) ->
    (forall (x :: (Type -> Type)) (y :: (Type -> Type)) -> p x y -> r) ->
    r
higherUncurryExists = G.uncurryExists

-- | An arbitrary erased witness can leave scope if the callback ignores it.
ignoredAtAnyKind ::
    forall {k} {m :: Matchability} (p :: k %m -> Type).
    (exists (x :: k) | p x) -> Bool
ignoredAtAnyKind pkg = G.withExists @p pkg (\(type _) _ -> True)

-- | Return the untouched package at the original erased witness.
unchangedAtAnyKind ::
    forall {k} {m :: Matchability} (p :: k %m -> Type).
    (exists (x :: k) | p x) -> (exists (x :: k) | p x)
unchangedAtAnyKind = G.mapExists @p @p (\(type _) field -> field)

-- | Leave both packages suspended when the callback ignores the field.
ignoredAtAnyTwoKinds ::
    forall {k} {l} {m :: Matchability} {n :: Matchability} (p :: k %m -> l %n -> Type).
    (exists (x :: k) (y :: l) | p x y) -> Bool
ignoredAtAnyTwoKinds pkg = G.uncurryExists @p pkg (\(type _) (type _) _ -> True)
