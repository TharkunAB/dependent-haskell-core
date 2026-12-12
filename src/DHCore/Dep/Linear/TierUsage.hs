{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Agreement between the tier of a lambda binder and its saturated usage.
module DHCore.Dep.Linear.TierUsage (
    binderUsageAllowed,
    binderOkToUsage,
    binderUsageToOk,
    classifiedBinderUsage,
) where

import DHCore.Dep.Hilbert.Substructural (BinderOk (..), InTier (..))
import DHCore.Dep.Hilbert.SubstructuralSyntax (countFreeP (..))
import DHCore.Dep.Linear.Mult (Mult (..), Usage (..), countUsage (..))
import Data.Logic.Hilbert.Dependent (PTerm (..), Tier (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- Note [Binder tiers and saturated usage]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A zero count needs weakening. A single use needs neither weakening nor
contraction. More uses need contraction. The tier classifies a binder by
these alternatives. The grade table uses the corresponding saturated
grades. Call-site scaling requires a separate usage proof.
-}

-- | Test the closed grades permitted for a binder in the given tier.
binderUsageAllowed :: Tier -> Usage -> Bool
binderUsageAllowed TierBCI (UMult MOne) = True
binderUsageAllowed TierBCK UZero = True
binderUsageAllowed TierBCK (UMult MOne) = True
binderUsageAllowed TierBCIW (UMult MOne) = True
binderUsageAllowed TierBCIW (UMult MMany) = True
binderUsageAllowed TierSK UZero = True
binderUsageAllowed TierSK (UMult MOne) = True
binderUsageAllowed TierSK (UMult MMany) = True
binderUsageAllowed _ _ = False

-- | A valid occurrence count has an allowed saturated grade.
binderOkToUsage ::
    foreach (n :: Nat) ->
    BinderOk tier n ->
    binderUsageAllowed tier (countUsage n) :~: True
binderOkToUsage (Succ Zero) BO_BCI = Refl
binderOkToUsage Zero BO_BCK0 = Refl
binderOkToUsage (Succ Zero) BO_BCK1 = Refl
binderOkToUsage (Succ Zero) BO_BCIW = Refl
binderOkToUsage (Succ (Succ _)) BO_BCIW = Refl
binderOkToUsage Zero BO_SK = Refl
binderOkToUsage (Succ Zero) BO_SK = Refl
binderOkToUsage (Succ (Succ _)) BO_SK = Refl

-- | An allowed saturated grade gives the tier witness for its occurrence count.
binderUsageToOk ::
    foreach (tier :: Tier) (n :: Nat) ->
    binderUsageAllowed tier (countUsage n) :~: True ->
    BinderOk tier n
binderUsageToOk TierBCI Zero impossible = case impossible of {}
binderUsageToOk TierBCI (Succ Zero) Refl = BO_BCI
binderUsageToOk TierBCI (Succ (Succ _)) impossible = case impossible of {}
binderUsageToOk TierBCK Zero Refl = BO_BCK0
binderUsageToOk TierBCK (Succ Zero) Refl = BO_BCK1
binderUsageToOk TierBCK (Succ (Succ _)) impossible = case impossible of {}
binderUsageToOk TierBCIW Zero impossible = case impossible of {}
binderUsageToOk TierBCIW (Succ Zero) Refl = BO_BCIW
binderUsageToOk TierBCIW (Succ (Succ _)) Refl = BO_BCIW
binderUsageToOk TierSK _ _ = BO_SK

-- | Read the saturated grade of the outer binder from a classified lambda.
classifiedBinderUsage ::
    foreach (body :: PTerm) ->
    InTier tier (PLam body) ->
    binderUsageAllowed tier (countUsage (countFreeP Zero body)) :~: True
classifiedBinderUsage body (ITLam binder _) = binderOkToUsage (countFreeP Zero body) binder
