{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Structural laws for the retained trace of a suspended package occurrence.
module DHCore.Dep.Trace (traceShift (..), traceSubst (..), witnessShift (..), witnessSubst (..)) where

import DHCore.Dep.EraseThm.Step (stepTarget)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (PackedWitness (..), StepsTo)
import DHCore.Dep.StepLemmas (shiftPackWitness, stepShift, stepSubst, substPackWitness, valueShift, valueSubst)
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat)
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Weaken a package evaluation trace at the given depth.
traceShift :: foreach (sig :: Sig) (c :: Nat) (p :: Expr) -> StepsTo sig p q -> StepsTo sig (shiftE c p) (shiftE c q)
traceShift _ _ _ StarRefl = StarRefl
traceShift sig c p (StarStep s rest) = case stepTarget sig p s of Is q -> StarStep (stepShift sig c p s) (traceShift sig c q rest)

-- | Coherently substitute under every step in the package trace.
traceSubst :: foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) (p :: Expr) -> unreflect (reflect e0) :~: e0 -> StepsTo sig p q -> StepsTo sig (substE c (cohEvidence k0 e0) p) (substE c (cohEvidence k0 e0) q)
traceSubst _ _ _ _ _ _ StarRefl = StarRefl
traceSubst sig c k0 e0 p ur (StarStep s rest) = case stepTarget sig p s of Is q -> StarStep (stepSubst sig c k0 e0 ur p s) (traceSubst sig c k0 e0 q ur rest)

-- | A package observation keeps its witness under weakening.
witnessShift :: foreach (sig :: Sig) (c :: Nat) (p :: Expr) (schema :: Ty) -> PackedWitness sig p schema w -> PackedWitness sig (shiftE c p) (shiftTy c schema) (shiftTy c w)
witnessShift sig c (EPack _ _ e) _ (BareWitness v) = BareWitness (valueShift sig c e v)
witnessShift sig c (ECastR pkg@(EPack (TExists _ k1 _) w e) co) (TExists _ k _) (CastWitness v) = case shiftPackWitness c k w (RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k TMatchability) pkg co) of Refl -> CastWitness (valueShift sig c e v)

-- | A package observation keeps its witness under substitution.
witnessSubst :: foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) (p :: Expr) (schema :: Ty) -> unreflect (reflect e0) :~: e0 -> PackedWitness sig p schema w -> PackedWitness sig (substE c (cohEvidence k0 e0) p) (substTy c (cohEvidence k0 e0) schema) (substTy c (cohEvidence k0 e0) w)
witnessSubst sig c k0 e0 (EPack _ _ e) _ ur (BareWitness v) = BareWitness (valueSubst sig c k0 e0 ur e v)
witnessSubst sig c k0 e0 (ECastR pkg@(EPack (TExists _ k1 _) w e) co) (TExists _ k _) ur (CastWitness v) = case substPackWitness c k0 e0 k w (RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k TMatchability) pkg co) ur of Refl -> CastWitness (valueSubst sig c k0 e0 ur e v)
