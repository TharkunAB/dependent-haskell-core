{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module DepExistsLocalKind where

import Data.Kind (Type)
import qualified GHC.Exists as G
import GHC.Internal.Types (Matchability)

-- | The simplifier retains direct calls to this local definition.
wholeDiscard ::
    forall {k} {m :: Matchability} (p :: k %m -> Type).
    (exists (x :: k) | p x) -> Bool
wholeDiscard pkg = G.withExists @p pkg (\(type _) _ -> True)
{-# NOINLINE wholeDiscard #-}

data BoolBox (x :: Bool) = BoolBox
data TypeBox (x :: Type) = TypeBox
data HigherBox (x :: Type -> Type) = HigherBox

useBool :: (exists (x :: Bool) | BoolBox x) -> Bool
useBool = wholeDiscard @BoolBox

useType :: (exists (x :: Type) | TypeBox x) -> Bool
useType = wholeDiscard @TypeBox

useHigher :: (exists (x :: Type -> Type) | HigherBox x) -> Bool
useHigher = wholeDiscard @HigherBox

-- | The result exposes the selected constructor during runtime checking.
observedLocal :: Bool
observedLocal = useType (G.Pack (type Bool) TypeBox)

-- | A same-named argument has no local definition to specialize.
throughOpaque ::
    ( forall {k} {m :: Matchability} (p :: k %m -> Type).
      (exists (x :: k) | p x) -> Bool
    ) ->
    (exists (x :: Type) | TypeBox x) ->
    Bool
throughOpaque wholeDiscard pkg = wholeDiscard @TypeBox pkg
