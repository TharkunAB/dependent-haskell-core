{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The open constructor branch of structural fixed-point reduction.
module DHCore.Dep.Logical.FixDataCaseOpen (OpenBodyAt, openStructuralCase) where

import DHCore.Dep.Context (NoCoer)
import DHCore.Dep.Logical.FixDataAct (BoundFields, recursiveArgs (..))
import DHCore.Dep.Logical.FixDataApplication (OpenCall)
import DHCore.Dep.Logical.FixDataBranch (ActiveCase, FieldIHs, FieldSpineTyping, StructuralBranch (..), structuralBranch)
import DHCore.Dep.Logical.FixDataFields (BranchShape (..), FieldChoice, FixAltsShape, OrdinaryCon (..), constructorChoice, ordinaryCon, selectBranchShape)
import DHCore.Dep.Logical.FixDataForce (CastIH, ForcedFields (..), sameConstructorFields)
import DHCore.Dep.Logical.FixDataInduction (DirectIH)
import DHCore.Dep.Logical.FixDataSteps (LamArgs, bindArg (..), bindArgs (..), reflectDataCaseAt)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB)
import DHCore.Dep.Logical.NbE (SubList (..), tConAppInj)
import DHCore.Dep.Logical.Open.Elim (allCastClosedRed0)
import DHCore.Dep.Logical.Open.FundData (BareMuDataO (..), muDataBareAtConAppO)
import DHCore.Dep.Logical.Open.Relation (InterpFieldsO, MuDataO, Red0ListO, Red0O, red0Expand)
import DHCore.Dep.Logical.Open.Steps (preserveSteps)
import DHCore.Dep.Logical.Skeleton (PosCode, SkelTy (SKCon), declBases (..), declCodes (..), instOpenSkels (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), lenSL (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Lookup, RoleTable, Sig, Slot, lookupUnique, lookupVal)
import DHCore.Dep.Syntax (Expr (..), RArg, SlotTag, Ty, revTys (..), tConApp (..), tyArgs (..))
import DHCore.Dep.Typing (AlgEq (..), Entry, HasType (..), SlotsOk, WfSig, lookupAlgInd, lookupAlgUnique)
import Data.List.Dependent.All (All2)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The datatype's interpretation of its constructor fields.
type OpenEnv sig rt d kept = Red0ListO sig rt (instOpenSkels kept (declBases sig rt d))

-- | A branch premise in a closing substitution extended by its fields and calls.
type OpenBodyAt v sig rt sk skB ys g d args kept cs f lam alts =
    foreach (bs :: List LamB) (ps :: List Nat) (e :: Expr) (fs :: List Expr) (recs :: List Expr) (codes :: List PosCode) ->
    foreach (j :: Nat) (slots :: List Slot) ->
    forall mask.
    Lookup cs j (MkCon slots) ->
    Lookup alts j (MkDataFixAlt bs ps e) ->
    HasType sig g v (tConApp d args) ->
    MuDataO sig rt d (OpenEnv sig rt d kept) (declCodes sig rt d) g v ->
    SlotsOk sig g slots [] [] fs (tyArgs (revTys args)) ->
    Lookup (declCodes sig rt d) j codes ->
    InterpFieldsO sig (OpenEnv sig rt d kept) (Red0O sig rt (SKCon d kept)) codes g fs ->
    FieldIHs sig g (tConApp d args) (OpenCall sig rt sk g f lam) mask fs recs ->
    FieldSpineTyping sig g ys bs v f fs ->
    BoundFields (bindArgs fs (appSL ys (bindArg v SLNil))) ps recs ->
    FieldChoice d slots mask ->
    LamArgs bs fs ->
    Red0O sig rt skB g (actEAt Zero Zero (recursiveArgs recs f (appSL (bindArgs fs (appSL ys (bindArg v SLNil))) SLNil)) e)

-- | Select, type, and reduce the branch reached by the open scrutinee.
openStructuralCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (d :: Nat) (args :: List Ty) (kept :: List SkelTy) (sk :: SkelTy) (skB :: SkelTy) (ys :: SubList) (f :: Expr) (lam :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    WfSig sig ->
    NoCoer g ->
    Lookup sig d (MkDecl ks cs) ->
    FixAltsShape d (tConApp d args) (lenSL ys) cs alts ->
    forall v.
    OpenBodyAt v sig rt sk skB ys g d args kept cs f lam alts ->
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (codes :: List PosCode) ->
    Lookup (declCodes sig rt d) j codes ->
    InterpFieldsO sig (OpenEnv sig rt d kept) (MuDataO sig rt d (OpenEnv sig rt d kept) (declCodes sig rt d)) codes g es ->
    All2 (DirectIH (CastIH sig g (tConApp d args) (OpenCall sig rt sk g f lam))) codes es ->
    Is v ->
    HasType sig g v (tConApp d args) ->
    ForcedFields sig g d v j ord es ->
    MuDataO sig rt d (OpenEnv sig rt d kept) (declCodes sig rt d) g v ->
    HasType sig g (ActiveCase ys v f q r alts) res ->
    Red0O sig rt skB g (ActiveCase ys v f q r alts)
openStructuralCase sig rt g d args kept _ skB ys f _ q r alts ws nc ld shapes eval j _ ord _ _ es _ lcode _ ih (Is v) dv (ForcedFields ts xs kos fs steps ready cast) related dc =
    case muDataBareAtConAppO sig rt g d args v ws nc (allCastClosedRed0 sig rt (instOpenSkels kept (declBases sig rt d)) g) dv related of
        BareMuNe nr -> reflectDataCaseAt sig rt skB ys q r alts v f nr
        BareMuDataO j2 ts2 ord2 xs2 kos2 fs2 co2 lcode2 st2 rdy2 ifields ->
            case sameConstructorFields steps ready st2 rdy2 of
                Refl -> case lookupUnique lcode lcode2 of
                    Refl -> case preserveSteps sig g ws v (ECon d j ts ord xs kos fs) dv steps of
                        TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                            AlgEq Refl Refl -> case tConAppInj d ts args Refl of
                                Refl -> case selectBranchShape alts lcon shapes of
                                    BranchShape (Is bs) (Is ps) (Is e) at fields uniform ->
                                        case ordinaryCon fields uniform okCon of
                                            OrdinaryCon lamArgs ->
                                                case structuralBranch sig g ys ws (tConApp d args) q r alts bs ps e v f es fs at (constructorChoice sig rt d ld lcon lcode fields) uniform lamArgs cast ih steps ready dc of
                                                    StructuralBranch recs rr typed binding st ->
                                                        case lookupVal sig ld of
                                                            Is (MkDecl _ cs) -> case lookupVal cs lcon of
                                                                Is (MkCon slots) -> red0Expand sig rt skB st (eval bs ps e fs recs co2 j slots lcon at dv related okCon lcode2 ifields rr typed binding fields lamArgs)
