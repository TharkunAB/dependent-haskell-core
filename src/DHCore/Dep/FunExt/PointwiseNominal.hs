{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Match an actual retained pointwise proof and transport its result.
'pointwiseMatchObservations' uses nominal completeness in the current kernel.
The selected coercion relates the result indices of one application.
-}
module DHCore.Dep.FunExt.PointwiseNominal (
    NominalEqualityDecl,
    PointwiseMatch (..),
    logicalPointwiseMatch,
    pointwiseMatchObservations,
    pointwisePairCast,
) where

import DHCore.Dep.Complete (completeN)
import DHCore.Dep.Context (NoCoer (NCNil))
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.FunExt.Observation (observeJoin)
import DHCore.Dep.FunExt.Tree (AllObservations)
import DHCore.Dep.Logical.Fundamental (logicalCanonicalData)
import DHCore.Dep.Logical.NbE (CanonicalData (..), ClosedSteps, ncsToSteps, preserveSteps, stepsCaseScrut)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalHasType (LTyAppR), LogicalWfSig (..), logicalToHasType)
import DHCore.Dep.Par (joinNomSym)
import DHCore.Dep.Sig (AlgEq (..), Con (MkCon), Decl (MkDecl), Eqn (MkEqn), Lookup (..), Sig, Slot (SEq), lookupAlgInd, lookupAlgUnique)
import DHCore.Dep.Syntax (Co (CoCon, CoSym), Expr (..), Kind (..), RArg (RANom), RCo (RCoSub), SlotTag (TagCo), TermMode (ModeL), Ty (..), coerRepl (..), instTm (..), substE (..), tConApp (..))
import DHCore.Dep.Typing (CoArgs (..), CoHas (CCon, CSym), HasKind, HasType (TyCastR, TyCon), RCoHas (RCSub), SlotsOk (SlotsEq, SlotsNil), Step (SCase, SCoBeta))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))

-- | The kernel declaration imported for @(:~:)@. Its evidence is right to left.
type NominalEqualityDecl =
    MkDecl
        [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))]
        [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]

-- | The case obtains the pointwise coercion and enters its typed arm with it.
type PointwiseMatch :: Sig -> Ty -> Expr -> Expr -> Ty -> Ty -> Ty -> Expr -> Type
data PointwiseMatch sig q proof arg out lhs rhs arm where
    PointwiseMatch ::
        forall sig q proof arg out lhs rhs arm.
        foreach (co :: Co) ->
        CoHas sig [] co rhs lhs ->
        ClosedSteps sig (ECase q (EApp proof arg) out [ECoLam rhs lhs arm]) (substE Zero (coerRepl co) arm) ->
        HasType sig [] (substE Zero (coerRepl co) arm) out ->
        PointwiseMatch sig q proof arg out lhs rhs arm

{- | Run the actual retained application, take its Refl arm and bind the
selected evidence. The checked case supplies the typing of the continuation.
The signature and proof supply only equality at the instantiated endpoints.
-}
logicalPointwiseMatch ::
    forall mp vis body.
    foreach (sig :: Sig) (d :: Nat) (q :: Ty) (proof :: Expr) (arg :: Expr) (out :: Ty) (a :: Ty) (lhs :: Ty) (rhs :: Ty) (arm :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d NominalEqualityDecl ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp a body) ->
    LogicalHasType sig [] L0 arg a ->
    instTm body arg :~: tConApp d [a, lhs, rhs] ->
    HasType sig [] (ECase q (EApp proof arg) out [ECoLam rhs lhs arm]) out ->
    PointwiseMatch sig q proof arg out lhs rhs arm
logicalPointwiseMatch sig d q proof arg out a lhs rhs arm wf@(MkLogicalWfSig _ ws _ _) decl typedProof typedArg Refl typedCase =
    case logicalCanonicalData
        sig
        d
        [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))]
        [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]
        [a, lhs, rhs]
        (EApp proof arg)
        wf
        decl
        (LTyAppR typedProof typedArg) of
        CanonicalData _ xs kos es LHere steps ready ->
            case preserveSteps sig ws (EApp proof arg) (ECon d Zero [a, lhs, rhs] [TagCo] xs kos es) (logicalToHasType sig (LTyAppR typedProof typedArg)) steps of
                TyCon ld lcon _ slots -> case lookupAlgUnique (lookupAlgInd decl) ld of
                    AlgEq Refl Refl -> case lcon of
                        LHere -> case slots of
                            SlotsEq evidence SlotsNil -> case kos of
                                one : _ -> case one of
                                    RANom co ->
                                        let trace = starTrans (ncsToSteps (stepsCaseScrut steps)) (StarStep (SCase ready LHere) (StarStep SCoBeta StarRefl))
                                         in PointwiseMatch
                                                co
                                                evidence
                                                trace
                                                (preserveSteps sig ws (ECase q (EApp proof arg) out [ECoLam rhs lhs arm]) (substE Zero (coerRepl co) arm) typedCase trace)
        CanonicalData _ _ _ _ (LThere impossible) _ _ -> case impossible of {}

-- | The selected closed coercion establishes observations at its pointwise endpoints.
pointwiseMatchObservations ::
    foreach (sig :: Sig) (lhs :: Ty) (rhs :: Ty) ->
    LogicalWfSig sig ->
    PointwiseMatch sig q proof arg out lhs rhs arm ->
    AllObservations sig (eraseTy lhs) (eraseTy rhs)
pointwiseMatchObservations sig lhs rhs (MkLogicalWfSig rt ws _ lr) (PointwiseMatch co evidence _ _) depth =
    observeJoin sig depth (eraseTy lhs) (eraseTy rhs) (joinNomSym (completeN sig rt [] co ws lr NCNil evidence))

-- | Type the residual Pair cast with the two selected pointwise coercions.
pointwisePairCast ::
    HasType sig g pair (tConApp d [lhs1, lhs2]) ->
    HasKind sig g (tConApp d [lhs1, lhs2]) KType ->
    HasKind sig g (tConApp d [rhs1, rhs2]) KType ->
    CoHas sig g co1 rhs1 lhs1 ->
    CoHas sig g co2 rhs2 lhs2 ->
    HasType sig g (ECastR pair (RCoSub (CoCon d [CoSym co1, CoSym co2]))) (tConApp d [rhs1, rhs2])
pointwisePairCast pair from to first second =
    TyCastR pair (RCSub (CCon (CoArgsCons (CSym first) (CoArgsCons (CSym second) CoArgsNil)) from to)) to
