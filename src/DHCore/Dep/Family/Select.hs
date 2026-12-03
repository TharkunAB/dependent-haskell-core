{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Left-to-right family selection by stable nominal constructor mismatch.
module DHCore.Dep.Family.Select (
    ChosenRhs (..),
    OrderedMatch (..),
    Choice (..),
    findBranch (..),
    selectBranch,
    reflectBranch,
    SelectedAt (..),
    selectAt,
    forgetIndex,
) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Family.Decide
import DHCore.Dep.Family.Equality (sameUs)
import DHCore.Dep.Family.Equation
import DHCore.Dep.Family.Match
import DHCore.Dep.Family.Pattern
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.Syntax (Ty)
import DHCore.Dep.Untyped (U)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import GHC.List (List)

-- | Return the uninstantiated result and all captures of the selected equation.
data ChosenRhs = MkChosenRhs Ty (List U)

-- | A selected clause matches, and every preceding clause has a rigid mismatch.
type OrderedMatch :: List FamilyRule -> List U -> Ty -> List U -> Type
data OrderedMatch rs us rhs env where
    MatchHere :: MatchesU ps us [] env -> OrderedMatch (MkFamilyRule ks ps rhs : rs) us rhs env
    SkipMiss :: MissesU ps us -> OrderedMatch rs us rhs env -> OrderedMatch (MkFamilyRule ks ps other : rs) us rhs env

-- | Select one clause, keeping a family stuck until an earlier candidate is excluded.
findBranch :: List FamilyRule -> List U -> Maybe ChosenRhs
findBranch [] _ = Nothing
findBranch (MkFamilyRule _ ps rhs : rs) us = findAfter (excludesUs ps us) ps rhs rs us

findAfter :: Bool -> List FamilyPat -> Ty -> List FamilyRule -> List U -> Maybe ChosenRhs
findAfter True _ _ rs us = findBranch rs us
findAfter False ps rhs _ us = foundRhs rhs (capturesUs ps us [])

foundRhs :: Ty -> Maybe (List U) -> Maybe ChosenRhs
foundRhs _ Nothing = Nothing
foundRhs rhs (Just env) = Just (MkChosenRhs rhs env)

-- | A positive result includes the capture and priority evidence.
type Choice :: List FamilyRule -> List U -> Maybe ChosenRhs -> Type
data Choice rs us result where
    Waiting :: Choice rs us Nothing
    Chosen :: Is rhs -> Is env -> OrderedMatch rs us rhs env -> Choice rs us (Just (MkChosenRhs rhs env))

selectBranch :: foreach (rs :: List FamilyRule) (us :: List U) -> Choice rs us (findBranch rs us)
selectBranch [] _ = Waiting
selectBranch (MkFamilyRule _ ps rhs : rs) us = case excludingUs ps us of
    HasClash m -> case selectBranch rs us of
        Waiting -> Waiting
        Chosen r env chosen -> Chosen r env (SkipMiss m chosen)
    NoClash -> case matchingUs ps us [] of
        NoCapture -> Waiting
        HasCapture env m -> Chosen (Is rhs) env (MatchHere m)

-- | Every permitted reduction selects this single branch and substitution.
reflectBranch :: foreach (rs :: List FamilyRule) (us :: List U) -> OrderedMatch rs us rhs env -> findBranch rs us :~: Just (MkChosenRhs rhs env)
reflectBranch (MkFamilyRule _ ps _ : _) us (MatchHere m) = case matchExcludesNone ps us m of
    Refl -> case reflectsMatches ps us [] m of Refl -> Refl
reflectBranch (MkFamilyRule _ ps _ : rs) us (SkipMiss m chosen) = case reflectsMisses ps us m of
    Refl -> reflectBranch rs us chosen

-- | Bind the source axiom index to its verified match and all earlier mismatches.
type SelectedAt :: List FamilyRule -> Nat -> List U -> Ty -> List U -> Type
data SelectedAt rules i args rhs env where
    AtFirst :: MatchesU ps args [] env -> SelectedAt (MkFamilyRule ks ps rhs : rs) Zero args rhs env
    AtLater :: MissesU ps args -> SelectedAt rs i args rhs env -> SelectedAt (MkFamilyRule ks ps other : rs) (Succ i) args rhs env

forgetIndex :: SelectedAt rules i args rhs env -> OrderedMatch rules args rhs env
forgetIndex (AtFirst m) = MatchHere m
forgetIndex (AtLater m rest) = SkipMiss m (forgetIndex rest)

-- | Verify the requested branch and the exact substitution in its native certificate.
selectAt ::
    foreach (rules :: List FamilyRule) (i :: Nat) (args :: List U) (env :: List U) ->
    Lookup rules i (MkFamilyRule ks ps rhs) -> Maybe (SelectedAt rules i args rhs env)
selectAt (MkFamilyRule _ ps _ : _) Zero args env LHere = case matchingUs ps args [] of
    NoCapture -> Nothing
    HasCapture (Is got) m -> sameUs got env >>=? \Refl -> Just (AtFirst m)
selectAt (MkFamilyRule _ ps _ : rs) (Succ i) args env (LThere l) = case excludingUs ps args of
    NoClash -> Nothing
    HasClash m -> selectAt rs i args env l >>=? \rest -> Just (AtLater m rest)
