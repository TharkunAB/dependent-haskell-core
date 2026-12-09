{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Confluence of full non-deterministic reduction on open System T
combinator terms ('FullTOpenStep'), by Newman's lemma.

See Note [Confluence of System T by Newman's lemma].
-}
module Data.Logic.SystemT.Confluence.Dependent (
    starAppL (..),
    starAppR (..),
    fullTOpenRootS (..),
    fullTOpenRootK (..),
    fullTOpenRootRecZ (..),
    fullTOpenRootRecS (..),
    fullTOpenLocalConfl (..),
    fullTOpenConfluentSN (..),
    fullTOpenTypedConfluent (..),
) where

import Data.Logic.Hilbert.OnePoint.Dependent (TTy)
import Data.Logic.SystemT.Open.Dependent (TOpen (..))
import Data.Logic.SystemT.Relation.Dependent (HasTOpen)
import Data.Logic.SystemT.StrongNormalization.Dependent (FullTOpenStep (..), SNTOpen, openSysTStronglyNormalizes)
import Data.Relation.Rewriting.Dependent (Join (..), LocalConfluent, Star (..), joinRefl, joinSym, newmanAcc, starSingle)
import GHC.List (List)

{- Note [Confluence of System T by Newman's lemma]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Claim: 'FullTOpenStep' is confluent on strongly normalizing terms.

Newman (1942), "On theories with a combinatorial definition of
equivalence": a terminating, locally confluent relation is confluent.
Huet (1980), "Confluent reductions": a left-linear system is locally
confluent when every critical pair joins.

The four rules (S, K and the two recursor rules) are left-linear.
They do not overlap. Hence a peak is one of these:

  1. Two congruence steps. Use induction, or let the two steps commute
     when they act in different arguments.
  2. A root step and a step inside an argument of the redex. The inner
     step is erased (K), kept once (K, S, recursor rules), or duplicated
     (S duplicates its last argument. The successor rule of the recursor
     duplicates the recursor term). The join takes zero, one or two steps
     on one side.
  3. Two root steps. Only the same rule applies to the same term, and
     both steps then have the same target.

This module replaces a Takahashi proof (parallel reduction). The
well-founded order comes from 'SNTOpen' (see
'Data.Logic.SystemT.StrongNormalization.Dependent.openSysTStronglyNormalizes'). So
Newman's lemma ('newmanAcc') is enough.
-}

-- | Lift a multi-step reduction through the function side of an application.
starAppL :: Star FullTOpenStep f f' -> Star FullTOpenStep (TOApp f a) (TOApp f' a)
starAppL StarRefl = StarRefl
starAppL (StarStep st rest) = StarStep (FTOStepAppL st) (starAppL rest)

-- | Lift a multi-step reduction through the argument side of an application.
starAppR :: Star FullTOpenStep a a' -> Star FullTOpenStep (TOApp f a) (TOApp f a')
starAppR StarRefl = StarRefl
starAppR (StarStep st rest) = StarStep (FTOStepAppR st) (starAppR rest)

-- | Peaks with the S rule at the root.
fullTOpenRootS :: FullTOpenStep (TOApp (TOApp (TOApp TOS x) y) z) w -> Join FullTOpenStep (TOApp (TOApp x z) (TOApp y z)) w
fullTOpenRootS FTOStepS = joinRefl
fullTOpenRootS (FTOStepAppR sz) =
    MkJoin
        (StarStep (FTOStepAppL (FTOStepAppR sz)) (starSingle (FTOStepAppR (FTOStepAppR sz))))
        (starSingle FTOStepS)
fullTOpenRootS (FTOStepAppL (FTOStepAppR sy)) =
    MkJoin (starSingle (FTOStepAppR (FTOStepAppL sy))) (starSingle FTOStepS)
fullTOpenRootS (FTOStepAppL (FTOStepAppL (FTOStepAppR sx))) =
    MkJoin (starSingle (FTOStepAppL (FTOStepAppL sx))) (starSingle FTOStepS)
fullTOpenRootS (FTOStepAppL (FTOStepAppL (FTOStepAppL s))) = case s of {}

-- | Peaks with the K rule at the root.
fullTOpenRootK :: FullTOpenStep (TOApp (TOApp TOK x) y) w -> Join FullTOpenStep x w
fullTOpenRootK FTOStepK = joinRefl
fullTOpenRootK (FTOStepAppR _) = MkJoin StarRefl (starSingle FTOStepK)
fullTOpenRootK (FTOStepAppL (FTOStepAppR sx)) = MkJoin (starSingle sx) (starSingle FTOStepK)
fullTOpenRootK (FTOStepAppL (FTOStepAppL s)) = case s of {}

-- | Peaks with the zero rule of the recursor at the root.
fullTOpenRootRecZ :: FullTOpenStep (TOApp (TOApp (TOApp TORec z) s) TOZ) w -> Join FullTOpenStep z w
fullTOpenRootRecZ FTOStepRecZ = joinRefl
fullTOpenRootRecZ (FTOStepAppL (FTOStepAppR _)) = MkJoin StarRefl (starSingle FTOStepRecZ)
fullTOpenRootRecZ (FTOStepAppL (FTOStepAppL (FTOStepAppR sz))) = MkJoin (starSingle sz) (starSingle FTOStepRecZ)
fullTOpenRootRecZ (FTOStepAppR s) = case s of {}
fullTOpenRootRecZ (FTOStepAppL (FTOStepAppL (FTOStepAppL s))) = case s of {}

-- | Peaks with the successor rule of the recursor at the root.
fullTOpenRootRecS :: FullTOpenStep (TOApp (TOApp (TOApp TORec z) s) (TOApp TOSucc m)) w -> Join FullTOpenStep (TOApp (TOApp s m) (TOApp (TOApp (TOApp TORec z) s) m)) w
fullTOpenRootRecS FTOStepRecS = joinRefl
fullTOpenRootRecS (FTOStepAppR (FTOStepAppR sm)) =
    MkJoin
        (StarStep (FTOStepAppL (FTOStepAppR sm)) (starSingle (FTOStepAppR (FTOStepAppR sm))))
        (starSingle FTOStepRecS)
fullTOpenRootRecS (FTOStepAppL (FTOStepAppR ss)) =
    MkJoin
        (StarStep (FTOStepAppL (FTOStepAppL ss)) (starSingle (FTOStepAppR (FTOStepAppL (FTOStepAppR ss)))))
        (starSingle FTOStepRecS)
fullTOpenRootRecS (FTOStepAppL (FTOStepAppL (FTOStepAppR sz))) =
    MkJoin (starSingle (FTOStepAppR (FTOStepAppL (FTOStepAppL (FTOStepAppR sz))))) (starSingle FTOStepRecS)
fullTOpenRootRecS (FTOStepAppR (FTOStepAppL s)) = case s of {}
fullTOpenRootRecS (FTOStepAppL (FTOStepAppL (FTOStepAppL s))) = case s of {}

-- | Local confluence of 'FullTOpenStep'.
fullTOpenLocalConfl :: LocalConfluent FullTOpenStep
fullTOpenLocalConfl FTOStepS s2 = fullTOpenRootS s2
fullTOpenLocalConfl FTOStepK s2 = fullTOpenRootK s2
fullTOpenLocalConfl FTOStepRecZ s2 = fullTOpenRootRecZ s2
fullTOpenLocalConfl FTOStepRecS s2 = fullTOpenRootRecS s2
fullTOpenLocalConfl s1 FTOStepS = joinSym (fullTOpenRootS s1)
fullTOpenLocalConfl s1 FTOStepK = joinSym (fullTOpenRootK s1)
fullTOpenLocalConfl s1 FTOStepRecZ = joinSym (fullTOpenRootRecZ s1)
fullTOpenLocalConfl s1 FTOStepRecS = joinSym (fullTOpenRootRecS s1)
fullTOpenLocalConfl (FTOStepAppL a1) (FTOStepAppL a2) = case fullTOpenLocalConfl a1 a2 of
    MkJoin p q -> MkJoin (starAppL p) (starAppL q)
fullTOpenLocalConfl (FTOStepAppL a1) (FTOStepAppR b2) =
    MkJoin (starSingle (FTOStepAppR b2)) (starSingle (FTOStepAppL a1))
fullTOpenLocalConfl (FTOStepAppR b1) (FTOStepAppL a2) =
    MkJoin (starSingle (FTOStepAppL a2)) (starSingle (FTOStepAppR b1))
fullTOpenLocalConfl (FTOStepAppR b1) (FTOStepAppR b2) = case fullTOpenLocalConfl b1 b2 of
    MkJoin p q -> MkJoin (starAppR p) (starAppR q)

-- | Confluence of 'FullTOpenStep' on strongly normalizing open terms.
fullTOpenConfluentSN ::
    forall {x :: TOpen} {y :: TOpen} {z :: TOpen}.
    SNTOpen x ->
    Star FullTOpenStep x y ->
    Star FullTOpenStep x z ->
    Join FullTOpenStep y z
fullTOpenConfluentSN sn xy xz = newmanAcc fullTOpenLocalConfl sn xy xz

-- | Confluence of 'FullTOpenStep' for well-typed open System T terms.
fullTOpenTypedConfluent ::
    forall {y :: TOpen} {z :: TOpen}.
    foreach (g :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen g o ty ->
    Star FullTOpenStep o y ->
    Star FullTOpenStep o z ->
    Join FullTOpenStep y z
fullTOpenTypedConfluent g o ty h = fullTOpenConfluentSN (openSysTStronglyNormalizes g o ty h)
