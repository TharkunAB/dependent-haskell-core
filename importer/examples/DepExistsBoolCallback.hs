{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module DepExistsBoolCallback where

import qualified GHC.Exists as G

data Label (a :: Bool) = Label Bool
data PairLabel (a :: Bool) (b :: Bool) = PairLabel Bool

type Hidden = exists (a :: Bool) | Label a
type Nested = exists (a :: Bool) (b :: Bool) | PairLabel a b
type ReadLabel = forall (a :: Bool) -> Label a -> Bool
type ChangeLabel = forall (a :: Bool) -> Label a -> Label a
type ReadPair = forall (a :: Bool) (b :: Bool) -> PairLabel a b -> Bool

-- | These calls keep an arbitrary callback and a concrete, promoted Bool witness kind.
{-# NOINLINE arbitraryWith #-}
arbitraryWith :: Bool -> Hidden -> ReadLabel -> Bool
arbitraryWith enabled x f = if enabled then G.withExists @Label x f else False

{-# NOINLINE arbitraryMap #-}
arbitraryMap :: Bool -> ChangeLabel -> Hidden -> Hidden
arbitraryMap enabled f x = if enabled then G.mapExists @Label @Label f x else x

{-# NOINLINE arbitraryUncurry #-}
arbitraryUncurry :: Bool -> Nested -> ReadPair -> Bool
arbitraryUncurry enabled x k = if enabled then G.uncurryExists @PairLabel x k else False

{-# NOINLINE afterWith #-}
afterWith :: Hidden -> ReadLabel -> Bool
afterWith pkg k = G.withExists @Label pkg (\(type a) v -> case v of Label b -> if b then k a v else False)

{-# NOINLINE afterMap #-}
afterMap :: ChangeLabel -> Hidden -> Hidden
afterMap f pkg = G.mapExists @Label @Label (\(type a) v -> case v of Label b -> if b then f a v else Label False) pkg

{-# NOINLINE afterUncurry #-}
afterUncurry :: Nested -> ReadPair -> Bool
afterUncurry pkg k = G.uncurryExists @PairLabel pkg (\(type a) (type b) v -> case v of PairLabel flag -> if flag then k a b v else False)

-- | The new payload contains no occurrence of the original payload.
{-# NOINLINE afterUncurryFresh #-}
afterUncurryFresh :: Nested -> ReadPair -> Bool
afterUncurryFresh pkg k = G.uncurryExists @PairLabel pkg (\(type a) (type b) v -> case v of PairLabel flag -> if flag then k a b (PairLabel False) else False)

{-# NOINLINE diverging #-}
diverging :: Hidden
diverging = diverging

ignored :: Bool
ignored = arbitraryWith True diverging (\(type _) _ -> True)

observedMap :: Bool
observedMap = case afterMap (\(type _) _ -> Label False) (G.Pack (type True) (Label True)) of
    G.Pack (type _) (Label flag) -> flag
