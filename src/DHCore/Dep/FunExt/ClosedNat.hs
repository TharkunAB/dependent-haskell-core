{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Finite numeral settlement for the existing closed logical fragment.
The closed fundamental theorem and preservation use the current consistency
proof. In an extended kernel, use this bridge within the NoFunExt fragment.
-}
module DHCore.Dep.FunExt.ClosedNat (logicalNatSettlement) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.FunExt.GroundArrow (GroundDatatype (..), GroundDecl (..), GroundSettlement (..), GroundValue (..))
import DHCore.Dep.FunExt.Nat (natValue (..))
import DHCore.Dep.Logical.FixNat (NatCodes, NatForced (..), forceNat, natCodes)
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Logical.Fundamental (logicalFundamentalClosed)
import DHCore.Dep.Logical.NbE (CastStack (..), ClosedSteps, InterpFields (..), InterpPos (..), MuData (..), skel0ConAppEq, wrapCS (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalWfSig (..), logicalToHasType)
import DHCore.Dep.Par (ParNomStar, parsNomStarCon, starArgsNomToPars, stepParNom)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Sig (AlgEq (..), Con (..), Decl (..), Lookup (..), Slot (..), RoleTable, Sig, lookupAlgInd, lookupAlgUnique, lookupVal)
import DHCore.Dep.Step (stepTarget)
import DHCore.Dep.Syntax (Expr (..), Ty (..))
import DHCore.Dep.Typing (HasType (..), KArgs (..), SlotsOk (..), WfSig)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Tuple (Tuple2)

-- | Preserve the target's type and erase each step to nominal parallel reduction.
typedNominalSteps ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e t ->
    ClosedSteps sig e end ->
    Tuple2 (HasType sig [] end t) (ParNomStar sig (eraseE e) (eraseE end))
typedNominalSteps _ _ _ typed StarRefl = (typed, StarRefl)
typedNominalSteps sig ws e typed (StarStep step rest) =
    case stepTarget sig [] e step of
        Is next -> case typedNominalSteps sig ws next (preserve sig ws e typed step) rest of
            (typedEnd, trace) -> (typedEnd, StarStep (stepParNom sig e step) trace)

-- | Recursively settle the predecessor after forcing the outer constructor.
settleMuNat ::
    forall (rt :: RoleTable) env.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (cs :: CastStack) (e :: Expr) ->
    HasType sig [] (wrapCS cs e) (TCon d) ->
    MuData sig rt d env NatCodes e ->
    GroundSettlement sig NatDatatype d (eraseE (wrapCS cs e)) (eraseE (wrapCS cs e))
settleMuNat sig ws d m decl cs e typed (MkMuData j ts ord xs kos es _ LHere cv IFNil) =
    case forceNat sig ws d m decl cs e j ts ord xs kos es typed cv of
        NFZero steps -> case typedNominalSteps sig ws (wrapCS cs e) typed steps of
            (TyCon ld _ args slots, trace) -> case lookupAlgUnique (lookupAlgInd decl) ld of
                AlgEq Refl Refl -> case args of
                    KArgsNil -> case slots of
                        SlotsNil -> GroundSettlement (natValue d Zero) (GroundNatDecl decl) (NatValue Zero) trace trace
settleMuNat sig ws d m decl cs e typed (MkMuData j ts ord xs kos es _ (LThere LHere) cv (IFCons (IPSelf smaller) IFNil)) =
    case es of
        p : _ -> case forceNat sig ws d m decl cs e j ts ord xs kos es typed cv of
            NFSucc (Is castField) steps typedField -> case typedNominalSteps sig ws (wrapCS cs e) typed steps of
                (TyCon ld _ args slots, trace) -> case lookupAlgUnique (lookupAlgInd decl) ld of
                    AlgEq Refl Refl -> case args of
                        KArgsNil -> case slots of
                            SlotsField _ SlotsNil -> case settleMuNat sig ws d m decl castField p typedField smaller of
                                GroundSettlement _ _ (NatValue n) fieldTrace _ ->
                                    let fields = starArgsNomToPars [eraseE (wrapCS castField p)] (ACons2 fieldTrace ANil2)
                                        fullTrace = starTrans trace (parsNomStarCon fields)
                                     in GroundSettlement (natValue d (Succ n)) (GroundNatDecl decl) (NatValue (Succ n)) fullTrace fullTrace
settleMuNat _ _ _ _ _ _ _ _ (MkMuData _ _ _ _ _ _ _ (LThere (LThere absent)) _ _) = case absent of {}

-- | The erasure of a closed Level-0 logical Nat term reaches a finite numeral.
logicalNatSettlement ::
    foreach (sig :: Sig) (d :: Nat) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (NatDecl m d) ->
    LogicalHasType sig [] L0 e (TCon d) ->
    GroundSettlement sig NatDatatype d (eraseE e) (eraseE e)
logicalNatSettlement sig d e (MkLogicalWfSig rt ws ls lr) decl typed =
    case skel0ConAppEq sig rt d [] decl of
        Refl -> case natCodes sig rt d decl of
            Refl -> case lookupVal sig decl of
                Is (MkDecl [] [MkCon [], MkCon [SField m _]]) ->
                    settleMuNat sig ws d m decl CSNone e (logicalToHasType sig typed) (logicalFundamentalClosed sig rt ws ls lr L0 e (TCon d) typed)
