{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE UnboxedTuples #-}
-- Keep the unit call and the outer lifted match for the importer.
{-# OPTIONS_GHC -fno-strictness -fno-worker-wrapper #-}

module DepUnitWorker where

data Flag (b :: Bool) where
    Flag :: Flag b

{-# NOINLINE unitWorker #-}
unitWorker :: forall (b :: Bool). (# #) -> (# #)
unitWorker _ = (# #)

{-# NOINLINE consume #-}
consume :: forall (b :: Bool). Flag b -> Bool
consume Flag = case unitWorker @b (# #) of
    (# #) -> True

{-# NOINLINE bottomFlag #-}
bottomFlag :: Flag 'True
bottomFlag = bottomFlag

finite :: Bool
finite = consume (Flag @'True)

demanded :: Bool
demanded = consume bottomFlag

{-# NOINLINE ignore #-}
ignore :: Bool -> Bool
ignore _ = True

ignored :: Bool
ignored = ignore (consume bottomFlag)
