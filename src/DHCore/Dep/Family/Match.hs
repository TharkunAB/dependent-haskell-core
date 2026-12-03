{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Family pattern matches and rigid mismatches on erased nominal spines.
module DHCore.Dep.Family.Match (
    MatchU (..),
    MatchesU (..),
    MissU (..),
    MissesU (..),
) where

import DHCore.Dep.Family.Pattern
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Untyped
import Data.Kind (Type)
import Data.Nat.Order.Dependent (Neq)
import Data.Type.Equality.Dependent ((:~:))
import GHC.List (List)

-- | Match one pattern and prepend its leaves to the capture suffix.
type MatchU :: FamilyPat -> U -> List U -> List U -> Type
data MatchU p u suf env where
    MatchCapture :: MatchU Capture u suf (u : suf)
    MatchCon :: Is args -> uConSpine u :~: IsUConSpine d args -> MatchesU ps args suf env -> MatchU (Constructor d ps) u suf env

-- | Match equally long lists. The right-hand pattern sees the original suffix.
type MatchesU :: List FamilyPat -> List U -> List U -> List U -> Type
data MatchesU ps us suf env where
    MatchNil :: MatchesU [] [] suf suf
    MatchCons :: Is mid -> MatchU p u mid env -> MatchesU ps us suf mid -> MatchesU (p : ps) (u : us) suf env

-- | A mismatch identifies unequal nominal constructor heads at a shared position.
type MissU :: FamilyPat -> U -> Type
data MissU p u where
    MissHead :: Is args -> uConSpine u :~: IsUConSpine e args -> Neq d e -> MissU (Constructor d ps) u
    MissBelow :: Is args -> uConSpine u :~: IsUConSpine d args -> MissesU ps args -> MissU (Constructor d ps) u

-- | A rigid mismatch in a vector of known arguments.
type MissesU :: List FamilyPat -> List U -> Type
data MissesU ps us where
    MissHere :: MissU p u -> MissesU (p : ps) (u : us)
    MissThere :: MissesU ps us -> MissesU (p : ps) (u : us)
