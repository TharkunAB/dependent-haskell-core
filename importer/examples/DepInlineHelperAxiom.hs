{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE TypeOperators #-}

{- | Source-table axiom reductions across inlined transparent helpers
(Slice 11g: @D:T:f@ retains a helper call that GHC inlines into @f@'s Core).
-}
module DepInlineHelperAxiom (
    Nat (..),
    Opt (..),
    PairB (..),
    wrapOpt (..),
    thick2 (..),
    thick2Eq,
    lookupInner (..),
    lookupWrap (..),
    lookupWrapNone,
    notB (..),
    andB (..),
    diffPair (..),
    diffPairSelf,
    testInlineHelper,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

data Opt (a :: Type) = None | Some a

data PairB = MkPairB Bool Bool

-- | Small transparent helper that GHC inlines into 'thick2'.
wrapOpt :: Opt Nat -> Opt Nat
wrapOpt None = None
wrapOpt (Some n) = Some (S n)

-- | Recursive source-table function whose fourth equation calls 'wrapOpt'.
thick2 :: Nat -> Nat -> Opt Nat
thick2 Z Z = None
thick2 Z (S n) = Some n
thick2 (S _) Z = Some Z
thick2 (S c) (S n) = wrapOpt (thick2 c n)

-- | Proof exercising @D:T:thick2[3]@ where GHC inlines 'wrapOpt'.
thick2Eq :: foreach (c :: Nat) -> thick2 c c :~: None
thick2Eq Z = Refl
thick2Eq (S c) = case thick2Eq c of
    Refl -> Refl

-- | Small transparent helper that GHC inlines into 'lookupWrap'.
lookupInner :: Opt Nat -> Opt Nat -> Opt Nat
lookupInner None fallback = fallback
lookupInner (Some n) _ = Some n

-- | Non-recursive wrapper whose equation retains 'lookupInner'.
lookupWrap :: Nat -> Opt Nat -> Opt Nat
lookupWrap n fallback = lookupInner (thick2 n n) fallback

-- | Proof exercising @D:T:lookupWrap[0]@ where GHC inlines 'lookupInner'.
lookupWrapNone :: foreach (n :: Nat) -> lookupWrap n None :~: None
lookupWrapNone n = case thick2Eq n of
    Refl -> Refl

notB :: Bool -> Bool
notB False = True
notB True = False

andB :: Bool -> Bool -> Bool
andB False _ = False
andB True b = b

-- | Constructor-field helper calls that GHC inlines into nested 'ECase' terms.
diffPair :: PairB -> PairB -> PairB
diffPair (MkPairB a b) (MkPairB c d) = MkPairB (andB a (notB c)) (andB b (notB d))

andNotSelf :: foreach (x :: Bool) -> andB x (notB x) :~: False
andNotSelf False = Refl
andNotSelf True = Refl

-- | Proof exercising @D:T:diffPair[0]@ through constructor fields and case congruence.
diffPairSelf :: foreach (a :: Bool) -> foreach (b :: Bool) -> diffPair (MkPairB a b) (MkPairB a b) :~: MkPairB False False
diffPairSelf a b = case andNotSelf a of
    Refl -> case andNotSelf b of
        Refl -> Refl

testInlineHelper :: Bool
testInlineHelper = case thick2Eq (S Z) of
    Refl -> case lookupWrapNone (S Z) of
        Refl -> case diffPairSelf True False of
            Refl -> True
