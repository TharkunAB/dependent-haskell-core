{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitForAll #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Use the same matchability index in kind arrows, terms and promoted constructors.
module DepMatchFlag (
    Token (..),
    Seen (..),
    At (..),
    Other (..),
    OtherIndex (..),
    promoted,
    matchable,
    unmatchable,
    choose (..),
    chosen,
    computed,
    other,
    otherIndex,
    inspect,
) where

import Data.Kind (Type)
import GHC.Matchability (M, Matchability (..), U)

data Token (m :: Matchability) (f :: Type %m -> Type) = MkToken

data Seen (m :: Matchability) (f :: Type %m -> Type) (x :: Token m f) = Seen

-- | Expose both arguments of the promoted constructor under their binders.
promoted :: forall (m :: Matchability) (f :: Type %m -> Type). Seen m f ('MkToken @m @f)
promoted = Seen

-- | Instantiate an open flag with M and a concrete datatype constructor.
matchable :: Seen M Maybe ('MkToken @M @Maybe)
matchable = promoted @M @Maybe

-- | Instantiate the same flag with U.
unmatchable :: forall (f :: Type %U -> Type). Seen U f ('MkToken @U @f)
unmatchable = promoted @U @f

-- | Return the wired-in value from either Boolean branch.
choose :: Bool -> Matchability
choose True = Matchable
choose False = Unmatchable

-- | Replay the closed result through the importer as an unmatchable literal.
chosen :: Matchability
chosen = choose False

data At (b :: Bool) = At

-- | Use a certified call in the function kind and both constructor parameters.
computed :: forall (b :: Bool) (f :: Type %(choose b) -> Type). At b -> Token (choose b) f
computed _ = MkToken

data Other = First | Second

data OtherIndex (o :: Other) = OtherIndex

-- | A promoted constructor from a different enumeration keeps its datatype.
otherIndex :: OtherIndex First
otherIndex = OtherIndex

-- | An ordinary two-constructor datatype keeps its own constructors.
other :: Other -> Bool
other First = True
other Second = False

-- | Inspect a value with the wired-in datatype's ordinary case expression.
inspect :: Matchability -> Bool
inspect Matchable = True
inspect Unmatchable = False
