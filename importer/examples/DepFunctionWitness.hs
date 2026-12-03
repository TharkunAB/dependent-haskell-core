{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module DepFunctionWitness where

import Data.Kind (Type)
import qualified GHC.Exists as Exists

data H a = H a
data Tag (f :: Type -> Type) = Tag

type Hidden = exists (f :: Type -> Type) | Tag f

pack :: Hidden
pack = Exists.Pack (type H) Tag

{-# NOINLINE use #-}
use :: (forall (f :: Type -> Type). Bool -> Bool) -> Hidden -> Bool
use k pkg = case pkg of
    Exists.Pack (type f) _ -> k @f True

{-# NOINLINE useField #-}
useField :: (forall (f :: Type -> Type). Tag f -> Bool) -> Hidden -> Bool
useField k pkg = case pkg of
    Exists.Pack (type f) field -> k @f field

{-# NOINLINE loop #-}
loop :: Hidden
loop = loop

test :: Bool
test = use (\b -> b) loop

testField :: Bool
testField = useField (\_ -> True) loop
