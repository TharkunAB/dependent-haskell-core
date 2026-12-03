{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Compare a known consumer that cases on the payload with an opaque callback.
module DepExistsIndexConsumer where

import qualified GHC.Exists as G

data Count = Z | S Count
data Row (n :: Count) where
    End :: Row 'Z
    More :: Row n -> Row ('S n)
type SomeRow = exists (n :: Count) | Row n

{-# NOINLINE nonempty #-}
nonempty :: forall n. Row n -> Bool
nonempty End = False
nonempty (More _) = True

useNonempty :: SomeRow -> Bool
useNonempty packed = case packed of
    G.Pack (type n) row -> nonempty @n row

useCallback :: (forall n. Row n -> Bool) -> SomeRow -> Bool
useCallback callback packed = case packed of
    G.Pack (type n) row -> callback @n row
