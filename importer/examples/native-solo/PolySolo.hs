{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE UnboxedTuples #-}

module PolySolo where

import GHC.Exts (RuntimeRep, TYPE)

poly :: forall (rep :: RuntimeRep) (a :: TYPE rep). a -> (# a #)
poly a = (# a #)
