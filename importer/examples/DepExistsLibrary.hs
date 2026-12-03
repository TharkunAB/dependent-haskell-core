{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Closed applications of the shipped explicit existential combinators.
module DepExistsLibrary where

import qualified Data.Exists.Dependent as D
import Data.Kind (Type)
import qualified GHC.Exists as G

data Box a = Box Bool
data Two a b = Two Bool
data Doubled a = Doubled (Box a) (Box a)
data Later a = Later (Bool -> Box a)

type Hidden = exists (a :: Type) | Box a
type Nested = exists (a :: Type) (b :: Type) | Two a b
type DoubleHidden = exists (a :: Type) | Doubled a
type LaterHidden = exists (a :: Type) | Later a

withIgnore :: Hidden -> Bool
withIgnore p = G.withExists @Box p (\(type _) _ -> True)

withDuplicate :: Hidden -> (Hidden, Hidden)
withDuplicate p = G.withExists @Box @(Hidden, Hidden) p (\(type a) v -> (G.Pack (type a) v, G.Pack (type a) v))

withDelay :: Hidden -> Bool -> Hidden
withDelay p = G.withExists @Box @(Bool -> Hidden) p (\(type a) v _ -> G.Pack (type a) v)

withDemand :: Hidden -> Bool
withDemand p = G.withExists @Box p (\(type _) v -> case v of Box b -> b)

mapIdentity :: Hidden -> Hidden
mapIdentity p = G.mapExists @Box @Box (\(type _) v -> v) p

mapIgnore :: Hidden -> Hidden
mapIgnore p = G.mapExists @Box @Box (\(type _) _ -> Box True) p

mapDuplicate :: Hidden -> DoubleHidden
mapDuplicate p = G.mapExists @Box @Doubled (\(type _) v -> Doubled v v) p

mapDelay :: Hidden -> LaterHidden
mapDelay p = G.mapExists @Box @Later (\(type _) v -> Later (\_ -> v)) p

mapDemand :: Hidden -> Hidden
mapDemand p = G.mapExists @Box @Box (\(type _) v -> case v of Box _ -> Box True) p

uncurryIgnore :: Nested -> Bool
uncurryIgnore p = G.uncurryExists @Two p (\(type _) (type _) _ -> True)

uncurryDuplicate :: Nested -> (Nested, Nested)
uncurryDuplicate p = G.uncurryExists @Two @(Nested, Nested) p (\(type a) (type b) v -> (G.Pack (type a) (G.Pack (type b) v), G.Pack (type a) (G.Pack (type b) v)))

uncurryDelay :: Nested -> Bool -> Nested
uncurryDelay p = G.uncurryExists @Two @(Bool -> Nested) p (\(type a) (type b) v _ -> G.Pack (type a) (G.Pack (type b) v))

uncurryDemand :: Nested -> Bool
uncurryDemand p = G.uncurryExists @Two p (\(type _) (type _) v -> case v of Two b -> b)

reexportWith :: Hidden -> Bool
reexportWith p = D.withExists @Box p (\(type _) _ -> False)

reexportMap :: Hidden -> Hidden
reexportMap p = D.mapExists @Box @Box (\(type _) v -> v) p

reexportUncurry :: Nested -> Bool
reexportUncurry p = D.uncurryExists @Two p (\(type _) (type _) _ -> False)

-- | A partial application retains its actual kind and matchability arguments in Core.
partialMap :: Hidden -> Hidden
partialMap = G.mapExists @Box @Box (\(type _) v -> v)

-- | Both packages are visible at this closed call.
visibleNested :: Bool -> Bool
visibleNested b = G.uncurryExists @Two @Bool (G.Pack (type Bool) (G.Pack (type Bool) (Two b))) (\(type _) (type _) v -> case v of Two result -> result)
