{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The closed constructor branch of structural fixed-point reduction.
module DHCore.Dep.Logical.FixDataCaseClosed (ClosedBodyAt, closedStructuralCase) where

import DHCore.Dep.Logical.FixDataAct (BoundFields, recursiveArgs (..))
import DHCore.Dep.Logical.FixDataApplication (ClosedCall)
import DHCore.Dep.Logical.FixDataBranch (ActiveCase, FieldIHs, FieldSpineTyping, StructuralBranch (..), structuralBranch)
import DHCore.Dep.Logical.FixDataFields (BranchShape (..), FieldChoice, FixAltsShape, OrdinaryCon (..), constructorChoice, ordinaryCon, selectBranchShape)
import DHCore.Dep.Logical.FixDataForce (CastIH, ForcedFields (..), sameConstructorFields)
import DHCore.Dep.Logical.FixDataInduction (DirectIH)
import DHCore.Dep.Logical.FixDataSteps (LamArgs, bindArg (..), bindArgs (..))
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB)
import DHCore.Dep.Logical.NbE (BareMuData (..), InterpFields, MuData, Red0, Red0List, SubList (..), allCastClosedRed0, muDataBareAtConApp, preserveSteps, red0Expand, tConAppInj)
import DHCore.Dep.Logical.Skeleton (PosCode, SkelTy (SKCon), declBases (..), declCodes (..), instOpenSkels (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), lenSL (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Lookup, RoleTable, Sig, Slot, lookupUnique, lookupVal)
import DHCore.Dep.Syntax (Expr (..), RArg, SlotTag, Ty, revTys (..), tConApp (..), tyArgs (..))
import DHCore.Dep.Typing (AlgEq (..), HasType (..), SlotsOk, WfSig, lookupAlgInd, lookupAlgUnique)
import Data.List.Dependent.All (All2)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The datatype's interpretation of its constructor fields.
type ClosedEnv sig rt d kept = Red0List sig rt (instOpenSkels kept (declBases sig rt d))

-- | A branch premise in a closing substitution extended by its fields and calls.
type ClosedBodyAt v sig rt sk skB ys d args kept cs f lam alts =
    foreach (bs :: List LamB) (ps :: List Nat) (e :: Expr) (fs :: List Expr) (recs :: List Expr) (codes :: List PosCode) ->
    foreach (j :: Nat) (slots :: List Slot) ->
    forall mask.
    Lookup cs j (MkCon slots) ->
    Lookup alts j (MkDataFixAlt bs ps e) ->
    HasType sig [] v (tConApp d args) ->
    MuData sig rt d (ClosedEnv sig rt d kept) (declCodes sig rt d) v ->
    SlotsOk sig [] slots [] [] fs (tyArgs (revTys args)) ->
    Lookup (declCodes sig rt d) j codes ->
    InterpFields sig (ClosedEnv sig rt d kept) (Red0 sig rt (SKCon d kept)) codes fs ->
    FieldIHs sig [] (tConApp d args) (ClosedCall sig rt sk f lam) mask fs recs ->
    FieldSpineTyping sig [] ys bs v f fs ->
    BoundFields (bindArgs fs (appSL ys (bindArg v SLNil))) ps recs ->
    FieldChoice d slots mask ->
    LamArgs bs fs ->
    Red0 sig rt skB (actEAt Zero Zero (recursiveArgs recs f (appSL (bindArgs fs (appSL ys (bindArg v SLNil))) SLNil)) e)

-- | Select, type, and reduce the branch reached by the closed scrutinee.
closedStructuralCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List Ty) (kept :: List SkelTy) (sk :: SkelTy) (skB :: SkelTy) (ys :: SubList) (f :: Expr) (lam :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    WfSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    FixAltsShape d (tConApp d args) (lenSL ys) cs alts ->
    forall v.
    ClosedBodyAt v sig rt sk skB ys d args kept cs f lam alts ->
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (codes :: List PosCode) ->
    Lookup (declCodes sig rt d) j codes ->
    InterpFields sig (ClosedEnv sig rt d kept) (MuData sig rt d (ClosedEnv sig rt d kept) (declCodes sig rt d)) codes es ->
    All2 (DirectIH (CastIH sig [] (tConApp d args) (ClosedCall sig rt sk f lam))) codes es ->
    Is v ->
    HasType sig [] v (tConApp d args) ->
    ForcedFields sig [] d v j ord es ->
    MuData sig rt d (ClosedEnv sig rt d kept) (declCodes sig rt d) v ->
    HasType sig [] (ActiveCase ys v f q r alts) res ->
    Red0 sig rt skB (ActiveCase ys v f q r alts)
closedStructuralCase sig rt d args kept _ skB ys f _ q r alts ws ld shapes eval j _ ord _ _ es _ lcode _ ih (Is v) dv (ForcedFields ts xs kos fs steps ready cast) related dc =
    case muDataBareAtConApp sig rt d args v ws (allCastClosedRed0 sig rt (instOpenSkels kept (declBases sig rt d))) dv related of
        BareMuData j2 ts2 ord2 xs2 kos2 fs2 co2 lcode2 st2 rdy2 ifields ->
            case sameConstructorFields steps ready st2 rdy2 of
                Refl -> case lookupUnique lcode lcode2 of
                    Refl -> case preserveSteps sig ws v (ECon d j ts ord xs kos fs) dv steps of
                        TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                            AlgEq Refl Refl -> case tConAppInj d ts args Refl of
                                Refl -> case selectBranchShape alts lcon shapes of
                                    BranchShape (Is bs) (Is ps) (Is e) at fields uniform ->
                                        case ordinaryCon fields uniform okCon of
                                            OrdinaryCon lamArgs ->
                                                case structuralBranch sig [] ys ws (tConApp d args) q r alts bs ps e v f es fs at (constructorChoice sig rt d ld lcon lcode fields) uniform lamArgs cast ih steps ready dc of
                                                    StructuralBranch recs rr typed binding st ->
                                                        case lookupVal sig ld of
                                                            Is (MkDecl _ cs) -> case lookupVal cs lcon of
                                                                Is (MkCon slots) -> red0Expand sig rt skB st (eval bs ps e fs recs co2 j slots lcon at dv related okCon lcode2 ifields rr typed binding fields lamArgs)
