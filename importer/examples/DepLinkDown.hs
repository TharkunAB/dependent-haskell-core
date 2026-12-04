{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

{- | Downstream Dependent Haskell module importing datatypes, functions, and
proofs from "DepLinkUp" for multi-module @.ohs@ linking tests.
-}
module DepLinkDown (
    Box (..),
    Switch (..),
    headOfRep,
    succViaId,
    tailOfTwo,
    concatHead,
    transportPlusZero,
    switchToBool,
    boxAppend,
    boxHead,
    evalCrossModule,
) where

import Data.Type.Equality ((:~:) (..))
import DepLinkUp (
    Nat (..),
    Tag (..),
    Vec (..),
    appendV,
    headV,
    idNat,
    plus (..),
    plusZeroR,
    replicateV,
    retag,
    tag,
    tailV,
 )

-- | Local indexed datatype referencing imported 'Nat' and 'Vec'.
data Box (n :: Nat) where
    MkBox :: Vec Bool n -> Box n

-- | Local enumeration matching the structure of 'Bool' to test index separation.
data Switch = Off | On

-- | Call imported 'headV' and 'replicateV' without re-inlining 'replicateV'.
headOfRep :: forall a. a -> a
headOfRep x = headV (replicateV (S Z) x)

-- | Apply imported 'idNat' at value level across the module boundary.
succViaId :: Nat -> Nat
succViaId n = S (idNat n)

-- | Compose imported 'headV' and 'tailV' across the module boundary.
tailOfTwo :: forall a. a -> a -> a
tailOfTwo x y = headV (tailV (VCons x (VCons y VNil)))

-- | Combine imported 'appendV' and 'headV' using an imported source-table step.
concatHead :: forall a (n :: Nat) (m :: Nat). Vec a (S n) -> Vec a m -> a
concatHead xs ys = headV (appendV xs ys)

-- | Transport a 'Tag' index using the imported inductive proof 'plusZeroR'.
transportPlusZero :: foreach (n :: Nat) -> Tag (plus n Z) -> Tag n
transportPlusZero n t = case plusZeroR n of
    Refl -> t

-- | Convert the local 'Switch' enumeration to 'Bool'.
switchToBool :: Switch -> Bool
switchToBool Off = False
switchToBool On = True

-- | Lift imported 'appendV' into the local indexed 'Box' datatype.
boxAppend :: forall (n :: Nat) (m :: Nat). Box n -> Box m -> Box (plus n m)
boxAppend (MkBox xs) (MkBox ys) = MkBox (appendV xs ys)

-- | Extract the first element from a non-empty 'Box' using imported 'headV'.
boxHead :: forall (n :: Nat). Box (S n) -> Bool
boxHead (MkBox xs) = headV xs

-- | Closed cross-module expression for kernel evaluation.
evalCrossModule :: Bool
evalCrossModule =
    retag @(S (S Z))
        ( transportPlusZero
            (S (S Z))
            (tag (plus (S (S Z)) Z))
        )
