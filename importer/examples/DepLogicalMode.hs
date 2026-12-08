{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LogicalTypes #-}
{-# LANGUAGE NoImplicitPrelude #-}

{- | Self-contained LogicalTypes (@%L@/@%P@) example exercising static
termination modes across structural first-order, higher-order, dependent,
and mixed-mode functions.
-}
module DepLogicalMode (
    Bool' (..),
    Nat (..),
    Pair (..),
    Tag (..),
    idBoolLog,
    notLog,
    andPairLog,
    applyLog,
    chooseLog,
    mixedMode,
    succLog,
    isZeroLog,
    tagBoolLog,
    useTagLog,
) where

data Bool' = F | T

data Nat = Z | S Nat

data Pair a b = MkPair a b

data Tag (b :: Bool') where
    TagF :: Tag F
    TagT :: Tag T

idBoolLog :: Bool' %L -> Bool'
idBoolLog x = x

notLog :: Bool' %L -> Bool'
notLog b = case b of
    F -> T
    T -> F

andPairLog :: Pair Bool' Bool' %L -> Bool'
andPairLog p = case p of
    MkPair F _ -> F
    MkPair T y -> y

applyLog :: (Bool' %L -> Bool') -> Bool' %L -> Bool'
applyLog f x = f x

chooseLog :: (Bool' %L -> Bool') -> (Bool' %L -> Bool') -> Bool' %L -> Bool'
chooseLog f g x = case x of
    F -> f F
    T -> g x

mixedMode :: Bool' -> Bool' %L -> Bool'
mixedMode c y = case c of
    F -> y
    T -> notLog y

succLog :: Nat %L -> Nat
succLog n = S n

isZeroLog :: Nat %L -> Bool'
isZeroLog n = case n of
    Z -> T
    S _ -> F

tagBoolLog :: foreach (b :: Bool') -> Tag b
tagBoolLog F = TagF
tagBoolLog T = TagT

useTagLog :: Bool' %L -> Bool'
useTagLog b = case tagBoolLog b of
    TagF -> F
    TagT -> T
