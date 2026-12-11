{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Closed Bool observations and retained witness cases. These proofs use
closed canonicity under a validated 'LogicalWfSig'. Use them within the
NoFunExt fragment if a kernel extension admits nominal function equality.
-}
module DHCore.Dep.FunExt.ClosedEnum (
    logicalBoolSettlement,
    logicalBoolApplicationObservations,
    PointwiseCase (..),
    logicalPointwiseCase,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.FunExt.GroundArrow (GroundDatatype (..), GroundDecl (..), GroundRelatedApplications, GroundSettlement (..), GroundValue (..), groundApplicationObservations)
import DHCore.Dep.FunExt.Tree (AllObservations)
import DHCore.Dep.Logical.Fundamental (logicalCanonicalData)
import DHCore.Dep.Logical.NbE (CanonicalData (..), ClosedSteps, ncsToSteps, stepsCaseScrut)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType (LTyAppR), LogicalWfSig, logicalToHasType)
import DHCore.Dep.Par (ParNomStar, stepParNom)
import DHCore.Dep.Sig (Con (..), Decl (..), Lookup (..), Sig, Slot, slotOrder (..))
import DHCore.Dep.Step (applyOrd (..), stepTarget)
import DHCore.Dep.Syntax (Expr (..), Kind, RArg, TermMode (ModeL), Ty (..), instTm (..), tConApp (..))
import DHCore.Dep.Typing (Step (SCase))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Erase a closed source trace to nominal parallel reduction.
eraseClosedSteps ::
    foreach (sig :: Sig) (e :: Expr) ->
    ClosedSteps sig e end ->
    ParNomStar sig (eraseE e) (eraseE end)
eraseClosedSteps _ _ StarRefl = StarRefl
eraseClosedSteps sig e (StarStep step rest) =
    case stepTarget sig [] e step of
        Is next -> StarStep (stepParNom sig e step) (eraseClosedSteps sig next rest)

-- | The erasure of a closed logical Bool reaches one of its two constructors.
logicalBoolSettlement ::
    foreach (sig :: Sig) (d :: Nat) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl [] [MkCon [], MkCon []]) ->
    LogicalHasType sig [] L0 e (TCon d) ->
    GroundSettlement sig BoolDatatype d (eraseE e) (eraseE e)
logicalBoolSettlement sig d e wf decl typed =
    case logicalCanonicalData sig d [] [MkCon [], MkCon []] [] e wf decl typed of
        CanonicalData _ _ _ _ LHere steps _ ->
            let trace = eraseClosedSteps sig e steps
             in GroundSettlement (ECon d Zero [] [] [] [] []) (GroundBoolDecl decl) BoolFalse trace trace
        CanonicalData _ _ _ _ (LThere LHere) steps _ ->
            let trace = eraseClosedSteps sig e steps
             in GroundSettlement (ECon d (Succ Zero) [] [] [] [] []) (GroundBoolDecl decl) BoolTrue trace trace
        CanonicalData _ _ _ _ (LThere (LThere impossible)) _ _ -> case impossible of {}

{- | The related applications agree at the original closed logical Bool.
The application premise must supply reductions of those applications. This
lemma does not replace the input by its constructor or remove a witness case.
-}
logicalBoolApplicationObservations ::
    foreach (sig :: Sig) (b :: Nat) (c :: Nat) (f :: Expr) (g :: Expr) (arg :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig b (MkDecl [] [MkCon [], MkCon []]) ->
    LogicalHasType sig [] L0 arg (TCon b) ->
    GroundRelatedApplications sig BoolDatatype b codomain c f g ->
    AllObservations sig (eraseE (EApp f arg)) (eraseE (EApp g arg))
logicalBoolApplicationObservations sig b c f g arg wf decl typed =
    groundApplicationObservations
        sig
        c
        f
        g
        arg
        (logicalToHasType sig typed)
        (logicalBoolSettlement sig b arg wf decl typed)

-- | A trace through the witness case to its selected arm with the actual fields.
type PointwiseCase :: Sig -> List Slot -> Ty -> Expr -> Expr -> Ty -> Expr -> Type
data PointwiseCase sig slots q proof arg r arm where
    PointwiseCase ::
        forall sig slots q proof arg r arm.
        foreach (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
        ClosedSteps sig (ECase q (EApp proof arg) r [arm]) (applyOrd (slotOrder slots) arm xs kos es) ->
        PointwiseCase sig slots q proof arg r arm

{- | A checked retained application reaches the constructor of a one-arm case.
The trace steps the actual proof application before entering the arm. It uses
whatever demand the proof has on the original argument. The arm needs its own
typing derivation, with the pointwise coercion bound by the constructor slot.
-}
logicalPointwiseCase ::
    forall q r arm vis mp a body.
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (slots :: List Slot) (ts :: List Ty) (proof :: Expr) (arg :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl ks [MkCon slots]) ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp a body) ->
    LogicalHasType sig [] L0 arg a ->
    instTm body arg :~: tConApp d ts ->
    PointwiseCase sig slots q proof arg r arm
logicalPointwiseCase sig d ks slots ts proof arg wf decl typedProof typedArg Refl =
    case logicalCanonicalData sig d ks [MkCon slots] ts (EApp proof arg) wf decl (LTyAppR typedProof typedArg) of
        CanonicalData _ xs kos es LHere steps ready ->
            PointwiseCase xs kos es (starTrans (ncsToSteps (stepsCaseScrut steps)) (StarStep (SCase ready LHere) StarRefl))
        CanonicalData _ _ _ _ (LThere impossible) _ _ -> case impossible of {}
