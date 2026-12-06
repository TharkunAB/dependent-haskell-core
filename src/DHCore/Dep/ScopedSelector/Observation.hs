{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Recover the actual closed package required by a field observation.
module DHCore.Dep.ScopedSelector.Observation (WitnessAt (..), observeHead (..)) where

import DHCore.Arith (LE, ltLeTrans)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Eval (Progress (..), VisiblePackage (..), observePackage, progress)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.Step (PackedWitness, StepsTo)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl, ltSuccToLe, notLtZero)
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))

-- | The terminal witness belongs to the actual package reached from the source.
data WitnessAt sig p schema where
    WitnessAt ::
        foreach (terminal :: Expr) ->
        StepsTo sig [] p terminal ->
        HasType sig [] terminal schema ->
        PackedWitness sig [] terminal schema w ->
        eraseTerm p :~: eraseTerm terminal ->
        WitnessAt sig p schema

-- | A runtime value has no step, so every remaining typed step strictly lowers the cast weight.
observeBound ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (p :: Expr) ->
    LE (headCastWeight p) n ->
    HasType sig [] p (TExists f k a) ->
    RValue (eraseTerm p) ->
    WitnessAt sig p (TExists f k a)
observeBound sig ws n f k a p le dp ready = case progress sig ws p dp of
    Done v -> case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case observePackage sig rt ws lr f k a p v dp of
            VisiblePackage obs -> WitnessAt p StarRefl dp obs Refl
    Next p' st -> case eraseStepW sig p dp st of
        SimOneW rs -> case rValueNoStep ready rs of {}
        SimZeroW Refl lt -> case n of
            Zero -> case notLtZero (ltLeTrans lt le) of {}
            Succ n' -> case observeBound sig ws n' f k a p' (ltSuccToLe (ltLeTrans lt le)) (preserve sig ws p dp st) ready of
                WitnessAt terminal steps dt obs eq -> WitnessAt terminal (StarStep st steps) dt obs eq

-- | A closed package whose erasure is a runtime value reaches a bare or cast package with the same erasure.
observeHead ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (f :: ExistsFlag) (k :: Kind) (a :: Ty) (p :: Expr) ->
    HasType sig [] p (TExists f k a) -> RValue (eraseTerm p) -> WitnessAt sig p (TExists f k a)
observeHead sig ws f k a p = observeBound sig ws (headCastWeight p) f k a p (leRefl (headCastWeight p))
