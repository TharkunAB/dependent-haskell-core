{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module DepObservedCase where

import qualified GHC.Exists as G

data Label (a :: Bool) = Label Bool
type Hidden = exists (a :: Bool) | Label a

-- | The continuation can inspect the same field again at its original private index.
{-# NOINLINE callback #-}
callback :: (forall (a :: Bool). Label a -> Bool) -> Hidden -> Bool
callback k pkg = case pkg of
    G.Pack (type a) x -> case x of
        Label b -> if b then k @a x else False

{-# NOINLINE looping #-}
looping :: Hidden
looping = looping

sample :: Hidden
sample = G.Pack (type True) (Label True)

{-# NOINLINE delay #-}
delay :: Hidden -> Bool -> Bool
delay p enabled = if enabled then callback (\(Label b) -> b) p else True

observed :: Bool
observed = callback (\(Label b) -> b) sample

delayed :: Bool
delayed = delay looping False
