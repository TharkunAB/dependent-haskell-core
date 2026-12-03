{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

-- | GHC inserts representational casts at invisible retained function boundaries.
module DepRetainedVisibility where

import Data.Type.Equality ((:~:) (Refl))

{-# NOINLINE hidden #-}
hidden :: forall. foreach (b :: Bool). Bool
hidden @b = b

inferred :: forall. foreach {b :: Bool}. Bool
inferred = b

visible :: Bool -> Bool
visible b = hidden @(data b)

sameHidden :: (foreach (b :: Bool). Bool) :~: (foreach {b :: Bool}. Bool)
sameHidden = Refl @(foreach (b :: Bool). Bool)

chosen :: Bool
chosen = visible True

data Tag (b :: Bool) = Tag

always :: Bool -> Bool
always _ = True

-- | The body conversion removes the visible binder from one endpoint.
nominalShape :: (foreach (b :: Bool) -> Tag (always b)) :~: (Bool -> Tag True)
nominalShape = Refl
