{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE NoImplicitPrelude #-}

-- | Refer to the installed library definitions at their original polymorphic types.
module DepExistsPolymorphic where

import Data.Kind (Type)
import qualified GHC.Exists as G
import GHC.Internal.Types (Matchability)

wholeWith ::
    forall {k} {m :: Matchability} (p :: k %m -> Type) r.
    (exists (x :: k) | p x) -> (forall (x :: k) -> p x -> r) -> r
wholeWith = G.withExists

wholeMap ::
    forall {k} {m :: Matchability} {n :: Matchability} (p :: k %m -> Type) (q :: k %n -> Type).
    (forall (x :: k) -> p x -> q x) -> (exists (x :: k) | p x) -> (exists (x :: k) | q x)
wholeMap = G.mapExists

wholeUncurry ::
    forall {k} {l} {m :: Matchability} {n :: Matchability} (p :: k %m -> l %n -> Type) r.
    (exists (x :: k) (y :: l) | p x y) -> (forall (x :: k) (y :: l) -> p x y -> r) -> r
wholeUncurry = G.uncurryExists
