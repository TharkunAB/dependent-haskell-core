{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The open constructor branch of structural fixed-point reduction.
module DHCore.Dep.Logical.FixDataCaseOpen (OpenBody, openStructuralCase) where

import DHCore.Dep.Context (NoCoer)
import DHCore.Dep.Logical.FixDataAct (BoundFields, recursiveArgs (..))
import DHCore.Dep.Logical.FixDataApplication (OpenCall, OpenCase)
import DHCore.Dep.Logical.FixDataBranch (ActiveCase, FieldIHs, FieldSpineTyping, StructuralBranch (..), structuralBranch)
import DHCore.Dep.Logical.FixDataFields (BranchShape (..), FieldChoice, FixAltsShape, OrdinaryCon (..), constructorChoice, ordinaryCon, selectBranchShape)
import DHCore.Dep.Logical.FixDataForce (ForcedFields (..), sameConstructorFields)
import DHCore.Dep.Logical.FixDataSteps (LamArgs, bindArg (..), bindArgs (..), reflectStructuralCase)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), dataFixAlts (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB)
import DHCore.Dep.Logical.NbE (SubList (..), tConAppInj)
import DHCore.Dep.Logical.Neutral (NeReach)
import DHCore.Dep.Logical.Open.Elim (allCastClosedRed0)
import DHCore.Dep.Logical.Open.FundData (BareMuDataO (..), muDataBareAtConAppO)
import DHCore.Dep.Logical.Open.Relation (InterpFieldsO, MuDataO, Red0ListO, Red0O, red0Expand)
import DHCore.Dep.Logical.Open.Steps (preserveSteps)
import DHCore.Dep.Logical.Skeleton (PosCode, SkelTy (SKCon), declBases (..), declCodes (..), instOpenSkels (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEsAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtVarZero)
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Lookup, RoleTable, Sig, Slot, lookupUnique, lookupVal)
import DHCore.Dep.Syntax (Expr (..), Ty, revTys (..), tConApp (..), tyArgs (..))
import DHCore.Dep.Typing (AlgEq (..), Entry, HasType (..), SlotsOk, WfSig, lookupAlgInd, lookupAlgUnique)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The datatype's interpretation of its constructor fields.
type OpenEnv sig rt d kept = Red0ListO sig rt (instOpenSkels kept (declBases sig rt d))

-- | A branch premise in a closing substitution extended by its fields and calls.
type OpenBody sig rt sk g d args kept cs f lam alts =
    foreach (v :: Expr) (bs :: List LamB) (ps :: List Nat) (e :: Expr) (fs :: List Expr) (recs :: List Expr) (codes :: List PosCode) ->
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
    FieldSpineTyping sig g bs v f fs ->
    BoundFields (bindArgs fs (bindArg v SLNil)) ps recs ->
    FieldChoice d slots mask ->
    LamArgs bs fs ->
    Red0O sig rt sk g (actEAt Zero Zero (recursiveArgs recs f (appSL (bindArgs fs (bindArg v SLNil)) SLNil)) e)

-- | Select, type, and reduce the branch reached by the open scrutinee.
openStructuralCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (d :: Nat) (args :: List Ty) (kept :: List SkelTy) (sk :: SkelTy) (f :: Expr) (lam :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    WfSig sig ->
    NoCoer g ->
    Lookup sig d (MkDecl ks cs) ->
    FixAltsShape d (tConApp d args) Zero cs alts ->
    OpenBody sig rt sk g d args kept cs f lam alts ->
    OpenCase sig rt sk g d args (OpenEnv sig rt d kept) (declCodes sig rt d) f lam q r alts res
openStructuralCase sig rt g d args kept sk f _ q r alts ws nc ld shapes eval j _ ord _ _ es _ lcode _ ih (Is v) dv (ForcedFields ts xs kos fs steps ready cast) related dc =
    case muDataBareAtConAppO sig rt g d args v ws nc (allCastClosedRed0 sig rt (instOpenSkels kept (declBases sig rt d)) g) dv related of
        BareMuNe nr -> reflectActiveCase sig rt sk v f q r alts nr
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
                                                case structuralBranch sig g ws (tConApp d args) q r alts bs ps e v f es fs at (constructorChoice sig rt d ld lcon lcode fields) uniform lamArgs cast ih steps ready dc of
                                                    StructuralBranch recs rr typed binding st ->
                                                        case lookupVal sig ld of
                                                            Is (MkDecl _ cs) -> case lookupVal cs lcon of
                                                                Is (MkCon slots) -> red0Expand sig rt sk st (eval v bs ps e fs recs co2 j slots lcon at dv related okCon lcode2 ifields rr typed binding fields lamArgs)

-- | In an open world a neutral scrutinee leaves the active case neutral.
reflectActiveCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (sk :: SkelTy) (v :: Expr) (f :: Expr) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    NeReach sig g v ->
    Red0O sig rt sk g (ActiveCase v f q r alts)
reflectActiveCase sig rt sk v f q r alts neutral =
    let sl = bindArg v (bindArg f SLNil)
        aes = dataFixAlts Zero alts
     in case actEAtCase Zero Zero sl q (EVar Zero) r aes of
            Refl -> case actEAtVarZero Zero Zero (bindArg f SLNil) of
                Refl -> reflectStructuralCase sig rt sk (actTyAt Zero Zero sl q) (actTyAt Zero Zero sl r) (actEsAt Zero Zero sl aes) neutral
