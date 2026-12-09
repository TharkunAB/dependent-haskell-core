{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The case rules of the binary fundamental lemma for erasure (step
13b-5b): 'LTyCase', 'LTyCaseR', and 'LTyCase' with the scrutinee removed
by Pass C1 ('PECaseProof'). See Note [The binary fundamental lemma] in
"DHCore.Dep.Logical.Open.FundEraseBase" and Note [Open case alternatives]
in "DHCore.Dep.Logical.Open.FundData".
-}
module DHCore.Dep.Logical.Open.FundEraseAlt (
    -- * Alternatives
    AltsE (..),
    AltsRE (..),

    -- * Proof cases
    NoFieldSlots (..),
    noFieldSlots,

    -- * Cases
    fundCaseE,
    fundCaseRE,
    fundCaseProofE,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseInstCo, eraseInstRCo, eraseInstTm, eraseInstTy, eraseShiftTy, eraseTy (..), eraseTys (..))
import DHCore.Dep.EraseThm (RStep (..), RTerm (..), rApplyOrd (..), shiftRTerm (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstR (..), psubstRApplyOrdNil, psubstRs (..))
import DHCore.Dep.Fresh (fTyTPrim)
import DHCore.Dep.Hilbert.SystemTCompileCore (rStepsCaseRScrut, rStepsCaseScrut)
import DHCore.Dep.Lemmas (substShiftTy (..), substShiftTys (..))
import DHCore.Dep.Logical.NbE (
    FieldsOfEmpty (..),
    SameLenTy (..),
    SubList (..),
    applyOrdFieldsOf,
    applyOrdSlotOrder,
    fieldsOfVal,
    fieldsOfZeroExCo,
    logicalRegularity0 (..),
    logicalRuntimeToValidU,
    plusSuccR',
    plusZeroR',
    sameLenFieldMults,
    sameLenSubstFieldPis,
    skel0ConAppEq,
    substGAltTyEnv',
    tConAppInj,
    validUNotConApp,
 )
import DHCore.Dep.Logical.Open.EraseRel (InterpFieldsE (..), InterpPosE, MuDataE (..), RelArr (..), RelE0, RelE0List, fromInterpPosE, relExpandR, relExpandS)
import DHCore.Dep.Logical.Open.FundBase (logicalRuntimeSubstList)
import DHCore.Dep.Logical.Open.FundData (logicalKArgsSubstList)
import DHCore.Dep.Logical.Open.FundEraseBase
import DHCore.Dep.Logical.Open.FundEraseForce (BareE (..), bareAtConAppE)
import DHCore.Dep.Logical.Open.Relation (ArrValO (..))
import DHCore.Dep.Logical.Open.Steps (CaseRScrutSteps (..), ncsSingle, ncsTrans, preserveNcs, preserveSteps, stepsCaseRScrut, stepsCaseScrut)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (
    CompiledSlotsRes (..),
    DeclBoundPosCode (..),
    NoTypeVarCtx (..),
    PosCode (..),
    SkelTy (..),
    SlotsCodeMatch (..),
    ValidU (..),
    declBases (..),
    evalCompiledSlotsOpen,
    evalPosCode (..),
    instOpenSkels (..),
    keepParamList (..),
    lenSig (..),
    primFromTagTag (..),
    skel0 (..),
    skelUEnvIndep,
    skelUSubst,
    skelUWith (..),
    skelUWithDropShift,
    skelUsWith (..),
    validUSubst,
 )
import DHCore.Dep.Logical.SubAction (actCoAt (..), actEAt (..), actEsAt (..), actTyAt (..), actTysAt (..))
import DHCore.Dep.Logical.SubActionAlt (actArgsAtTyArgs, actFieldPisAt (..), actSlotPisAt (..), actTyAtAltTy, actTyAtGAltTy, actTysAtRevTys, sameLenActFieldPis)
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtCaseR, actEsAtCons, actTysAtNil)
import DHCore.Dep.Logical.SubActionHelp (actTyAtConApp)
import DHCore.Dep.Logical.SubstCompose (actTyReflect, coHasSubstList, hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKArgs (..), logicalKArgsToKArgs, logicalToHasType)
import DHCore.Dep.Meta (applyFunction, kindedCanon, substAltTy, typedCanon)
import DHCore.Dep.Params (substShiftArgs)
import DHCore.Dep.Prim (PrimLit, litType (..))
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, mkRetFun (..), retFunView, retFunction)
import DHCore.Dep.Sig
import DHCore.Dep.Step (applySlots (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax hiding (RCoApp, shiftEN)
import DHCore.Dep.Typing
import DHCore.Dep.Untyped (substShiftU)
import DHCore.Dep.Weaken (tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

--------------------------------------------------------------------------------
-- Alternatives
--------------------------------------------------------------------------------

-- | 'LogicalAltsOk' with the result of each alternative, before any substitution.
type AltsE :: Sig -> RoleTable -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> List RTerm -> Type
data AltsE sig rt g q alts cs ts r ralts where
    AENil :: AltsE sig rt g q [] [] ts r []
    AECons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        LogicalHasType sig g L0 alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        FundE sig rt g alt (galtTy slots pis (tyArgs (revTys ts)) r) ralt ->
        AltsE sig rt g q alts cs ts r ralts ->
        AltsE sig rt g q (alt : alts) (MkCon slots : cs) ts r (ralt : ralts)

-- | 'LogicalAltsROk' with the result of each alternative, before any substitution.
type AltsRE :: Sig -> RoleTable -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> List RTerm -> Type
data AltsRE sig rt g q alts cs ts i d j r ralts where
    ARENil :: AltsRE sig rt g q [] [] ts i d j r []
    ARECons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        LogicalHasType sig g L0 alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        FundE sig rt g alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ralt ->
        AltsRE sig rt g q alts cs ts i d (Succ j) r ralts ->
        AltsRE sig rt g q (alt : alts) (MkCon slots : cs) ts i d j r (ralt : ralts)

-- | The alternative of 'LTyCase' for constructor @j@, on both sides.
type EvalAltE :: Sig -> RoleTable -> List Expr -> List RTerm -> Nat -> List Slot -> List Ty -> Ty -> Type
data EvalAltE sig rt alts ralts j slots ts r where
    EvalAltE ::
        foreach (pis :: List Ty) (alt :: Expr) (ralt :: RTerm) ->
        Lookup alts j alt ->
        Lookup ralts j ralt ->
        HasType sig [] alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        ValidU sig rt (eraseTy (galtTy slots pis (tyArgs (revTys ts)) r)) ->
        RelE0 sig rt (skel0 sig rt (galtTy slots pis (tyArgs (revTys ts)) r)) alt ralt ->
        EvalAltE sig rt alts ralts j slots ts r

-- | Select the alternative of 'LTyCase' for constructor @j@ and its relation, as 'selectAltO'.
selectAltE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (q :: Ty) (j :: Nat) (alts :: List Expr) (cs :: List Con) (slots :: List Slot) (ts :: List Ty) (r :: Ty) (ralts :: List RTerm) ->
    RelSub sig rt g sl rl ->
    Lookup cs j (MkCon slots) ->
    AltsE sig rt g q alts cs ts r ralts ->
    EvalAltE sig rt (actEsAt Zero Zero sl alts) (psubstRs Zero rl ralts) j slots (actTysAt Zero Zero sl ts) (actTyAt Zero Zero sl r)
selectAltE sig rt rsig g sl rl q Zero (alt : alts) (MkCon slots : _) _ ts r (ralt : _) rsub LHere (AECons sm dalt (FundE fa) _) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case actEsAtCons Zero Zero sl alt alts of
            Refl -> case actTyAtGAltTy sig [] g Zero sl slots pis ts r (relSubToSubOk rsub) of
                Refl ->
                    EvalAltE
                        (actSlotPisAt Zero Zero sl slots pis)
                        (actEAt Zero Zero sl alt)
                        (psubstR Zero rl ralt)
                        LHere
                        LHere
                        (hasTypeSubstList sig [] g sl [] alt (relSubToSubOk rsub) (logicalToHasType sig dalt))
                        ( logicalRuntimeToValidU
                            sig
                            rt
                            rsig
                            (galtTy slots (actSlotPisAt Zero Zero sl slots pis) (tyArgs (revTys (actTysAt Zero Zero sl ts))) (actTyAt Zero Zero sl r))
                            NTVNil
                            (logicalRuntimeSubstList sig [] g sl [] (galtTy slots pis (tyArgs (revTys ts)) r) (relSubToSubOk rsub) (logicalRegularity0 sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) dalt))
                        )
                        (fa sl rl rsub)
selectAltE sig rt rsig g sl rl q (Succ j) (alt : alts) (_ : cs) slots ts r (_ : ralts) rsub (LThere lcon) (AECons _ _ _ rest) =
    case actEsAtCons Zero Zero sl alt alts of
        Refl -> case selectAltE sig rt rsig g sl rl q j alts cs slots ts r ralts rsub lcon rest of
            EvalAltE pis alt' ralt' lalt lralt dalt' vAlt relAlt -> EvalAltE pis alt' ralt' (LThere lalt) (LThere lralt) dalt' vAlt relAlt

-- | The alternative of 'LTyCaseR' for constructor @j@, on both sides.
type EvalAltRE :: Sig -> RoleTable -> List Expr -> List RTerm -> Nat -> List Slot -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data EvalAltRE sig rt alts ralts j slots ts i d k r where
    EvalAltRE ::
        foreach (mpis :: List Ty) (fs :: List Ty) (pis :: List Ty) (alt :: Expr) (ralt :: RTerm) ->
        SameLenTy pis fs ->
        FieldsOf slots mpis fs ->
        Lookup alts j alt ->
        Lookup ralts j ralt ->
        HasType sig [] alt (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r []) ->
        ValidU sig rt (eraseTy (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r [])) ->
        RelE0 sig rt (skel0 sig rt (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r [])) alt ralt ->
        EvalAltRE sig rt alts ralts j slots ts i d k r

-- | Select the alternative of 'LTyCaseR' for constructor @j@ and its relation, as 'selectAltRO'.
selectAltRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (q :: Ty) (j :: Nat) (alts :: List Expr) (cs :: List Con) (slots :: List Slot) (ts :: List Ty) (i :: Ty) (d :: Nat) (k :: Nat) (r :: Ty) (ralts :: List RTerm) ->
    RelSub sig rt g sl rl ->
    Lookup cs j (MkCon slots) ->
    AltsRE sig rt g q alts cs ts i d k r ralts ->
    EvalAltRE sig rt (actEsAt Zero Zero sl alts) (psubstRs Zero rl ralts) j slots (actTysAt Zero Zero sl ts) (actTyAt Zero Zero sl i) d k (actTyAt Zero Zero sl r)
selectAltRE sig rt rsig g sl rl q Zero (alt : alts) (MkCon slots : _) _ ts i d k r (ralt : _) rsub LHere (ARECons fo fm dalt (FundE fa) _) =
    case actEsAtCons Zero Zero sl alt alts of
        Refl -> case fieldsOfVal slots fo of
            Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
                Is pis -> case actTyAtAltTy @d @k sig [] g Zero sl pis fs (tyArgs (revTys ts)) i ts r [] (relSubToSubOk rsub) of
                    Refl -> case actArgsAtTyArgs Zero Zero sl (revTys ts) of
                        Refl -> case actTysAtRevTys Zero Zero sl ts of
                            Refl -> case actTysAtNil Zero Zero sl of
                                Refl ->
                                    EvalAltRE
                                        mpis
                                        fs
                                        (actFieldPisAt Zero Zero sl pis)
                                        (actEAt Zero Zero sl alt)
                                        (psubstR Zero rl ralt)
                                        (sameLenActFieldPis Zero Zero sl pis fs (sameLenFieldMults fo fm))
                                        fo
                                        LHere
                                        LHere
                                        (hasTypeSubstList sig [] g sl [] alt (relSubToSubOk rsub) (logicalToHasType sig dalt))
                                        ( logicalRuntimeToValidU
                                            sig
                                            rt
                                            rsig
                                            (altTy (actFieldPisAt Zero Zero sl pis) fs (tyArgs (revTys (actTysAt Zero Zero sl ts))) (actTyAt Zero Zero sl i) d k (actTysAt Zero Zero sl ts) (actTyAt Zero Zero sl r) [])
                                            NTVNil
                                            (logicalRuntimeSubstList sig [] g sl [] (altTy pis fs (tyArgs (revTys ts)) i d k ts r []) (relSubToSubOk rsub) (logicalRegularity0 sig g alt (altTy pis fs (tyArgs (revTys ts)) i d k ts r []) dalt))
                                        )
                                        (fa sl rl rsub)
selectAltRE sig rt rsig g sl rl q (Succ j) (alt : alts) (_ : cs) slots ts i d k r (_ : ralts) rsub (LThere lcon) (ARECons _ _ _ _ rest) =
    case actEsAtCons Zero Zero sl alt alts of
        Refl -> case selectAltRE sig rt rsig g sl rl q j alts cs slots ts i d (Succ k) r ralts rsub lcon rest of
            EvalAltRE mpis fs pis alt' ralt' slen fo lalt lralt dalt' vAlt relAlt -> case plusSuccR' j k of
                Refl -> EvalAltRE mpis fs pis alt' ralt' slen fo (LThere lalt) (LThere lralt) dalt' vAlt relAlt

--------------------------------------------------------------------------------
-- Application of an alternative to the fields
--------------------------------------------------------------------------------

{- | The thunk of a literal field on both sides, as 'litThunkO'. The
runtime thunk binds a variable that its body does not use.
-}
litThunkE ::
    foreach (sig :: Sig) (rt :: RoleTable) (l :: PrimLit) (rr :: RTerm) ->
    RelE0 sig rt (skel0 sig rt (TPrim (litType l))) (ELit l) rr ->
    RelE0 sig rt (skel0 sig rt (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim (litType l)))) (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l))) (RLam (shiftRTerm Zero rr))
litThunkE sig rt l rr rel =
    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (TPrim (litType l))) of
        Refl -> case primFromTagTag (litType l) of
            Refl ->
                RelArr
                    (AVBareLam (Is ModeP) (Is TMultMany) (Is TMatchability) (Is (shiftE Zero (ELit l))) StarRefl)
                    StarRefl
                    ( \_ (Is ru) _ _ -> case substShiftRTerm Zero ru rr of
                        Refl -> relExpandS sig rt (SKPrim (litType l)) (ncsSingle Refl SBeta) rel
                    )

-- | A type slot gives 'RUnbox' on the runtime side, at each kind.
rApplyOrdEx :: foreach (k :: Kind) (slots :: List Slot) (racc :: RTerm) (rs :: List RTerm) -> rApplyOrd (slotOrder (SEx k : slots)) racc rs :~: rApplyOrd (slotOrder slots) (RUnbox racc) rs
rApplyOrdEx KType _ _ _ = Refl
rApplyOrdEx (KUnboxed _) _ _ _ = Refl
rApplyOrdEx (KTy _) _ _ _ = Refl
rApplyOrdEx (KFun _ _ _) _ _ _ = Refl
rApplyOrdEx (KCoFun _ _ _) _ _ _ = Refl

-- | Eliminate the relation of an ordinary case alternative across all constructor arguments, as 'applyRedGAltO'.
applyRelGAltE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (pis :: List Ty) (acc :: Expr) (racc :: RTerm) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rs :: List RTerm) (env :: List Arg) (r :: Ty) (conCodes :: List PosCode) ->
    HasType sig [] acc (galtTy slots pis env r) ->
    ValidU sig rt (eraseTy (galtTy slots pis env r)) ->
    SlotsOk sig [] slots xs kos es env ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsCodeMatch sig rt d keptArgs slots xs kos es env conCodes ->
    InterpFieldsE sig (RelE0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (RelE0 sig rt (SKCon d keptArgs)) conCodes es rs ->
    RelE0 sig rt (skel0 sig rt (galtTy slots pis env r)) acc racc ->
    RelE0 sig rt (skel0 sig rt r) (applySlots slots acc xs kos es) (rApplyOrd (slotOrder slots) racc rs)
applyRelGAltE _ _ _ _ _ [] _ _ _ [] [] [] _ _ _ _ _ _ SlotsNil ReadyEnd SCMNil IFNilE rAcc = rAcc
applyRelGAltE sig rt ws d keptArgs (SEx k : slots) pis acc racc (x : xs) kos es rs env r conCodes dAcc vAcc (SlotsEx kx restOk) rdy (SCMEx restScm) ifields rAcc =
    case rApplyOrdEx k slots racc rs of
        Refl -> case rdy of
            ReadyLazy lz _ -> case lz of {}
            ReadyErased _ rdy' -> case vAcc of
                VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                VUBox _ vBody ->
                    let rStep =
                            elimRelBox
                                sig
                                rt
                                ws
                                (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                                acc
                                x
                                (TyTApp dAcc kx)
                                rAcc
                     in case kindedCanon x kx of
                            Refl ->
                                case substGAltTyEnv'
                                    Zero
                                    (RANom (CoRefl unitBody))
                                    (unreflect x)
                                    Refl
                                    slots
                                    pis
                                    (ArgTy (TVar Zero) : shiftArgs Zero env)
                                    (shiftTy Zero r) of
                                    Refl -> case substShiftArgs Zero (typeRepl x) env of
                                        Refl -> case substShiftTy Zero (typeRepl x) r of
                                            Refl -> case eraseInstTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) x of
                                                Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                                    Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy x) [] vBody of
                                                        Refl ->
                                                            applyRelGAltE
                                                                sig
                                                                rt
                                                                ws
                                                                d
                                                                keptArgs
                                                                slots
                                                                (substSlotPis Zero (typeRepl x) slots pis)
                                                                (ETApp acc x)
                                                                (RUnbox racc)
                                                                xs
                                                                kos
                                                                es
                                                                rs
                                                                (ArgTy x : env)
                                                                r
                                                                conCodes
                                                                (TyTApp dAcc kx)
                                                                (validUSubst Zero (eraseTy x) vBody)
                                                                restOk
                                                                rdy'
                                                                restScm
                                                                ifields
                                                                rStep
applyRelGAltE sig rt ws d keptArgs (SEq _ : slots) pis acc racc xs (RANom k : kos) es rs env r conCodes dAcc vAcc (SlotsEq dk restOk) rdy (SCMEq restScm) ifields rAcc =
    case rdy of
        ReadyLazy lz _ -> case lz of {}
        ReadyErased _ rdy' -> case vAcc of
            VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUCoArr _ vBody ->
                let rStep =
                        elimRelCoArr
                            sig
                            rt
                            ws
                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                            acc
                            k
                            (TyCoApp dAcc dk)
                            rAcc
                 in case substGAltTyEnv'
                        Zero
                        (RANom k)
                        (ETy unitBody)
                        Refl
                        slots
                        pis
                        (ArgCo (CoVar Zero) : shiftArgs Zero env)
                        (shiftTy Zero r) of
                        Refl -> case substShiftArgs Zero (coerRepl k) env of
                            Refl -> case substShiftTy Zero (coerRepl k) r of
                                Refl -> case eraseInstCo (galtTy slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) k of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy unitBody) [] vBody of
                                            Refl ->
                                                applyRelGAltE
                                                    sig
                                                    rt
                                                    ws
                                                    d
                                                    keptArgs
                                                    slots
                                                    (substSlotPis Zero (coerRepl k) slots pis)
                                                    (ECoApp acc k)
                                                    (RCoApp racc)
                                                    xs
                                                    kos
                                                    es
                                                    rs
                                                    (ArgCo k : env)
                                                    r
                                                    conCodes
                                                    (TyCoApp dAcc dk)
                                                    (validUSubst Zero (eraseTy unitBody) vBody)
                                                    restOk
                                                    rdy'
                                                    restScm
                                                    ifields
                                                    rStep
applyRelGAltE sig rt ws d keptArgs (SEqR _ : slots) pis acc racc xs (RARep k : kos) es rs env r conCodes dAcc vAcc (SlotsEqR dk restOk) rdy (SCMEqR restScm) ifields rAcc =
    case rdy of
        ReadyLazy lz _ -> case lz of {}
        ReadyErased _ rdy' -> case vAcc of
            VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
            VUCoArrR _ vBody ->
                let rStep =
                        elimRelCoArrR
                            sig
                            rt
                            ws
                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (shiftArgs Zero env) (shiftTy Zero r))))
                            acc
                            k
                            (TyCoAppR dAcc dk)
                            rAcc
                 in case substGAltTyEnv'
                        Zero
                        (RARep k)
                        (ETy unitBody)
                        Refl
                        slots
                        pis
                        (shiftArgs Zero env)
                        (shiftTy Zero r) of
                        Refl -> case substShiftArgs Zero (repRepl k) env of
                            Refl -> case substShiftTy Zero (repRepl k) r of
                                Refl -> case eraseInstRCo (galtTy slots pis (shiftArgs Zero env) (shiftTy Zero r)) k of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy unitBody) [] vBody of
                                            Refl ->
                                                applyRelGAltE
                                                    sig
                                                    rt
                                                    ws
                                                    d
                                                    keptArgs
                                                    slots
                                                    (substSlotPis Zero (repRepl k) slots pis)
                                                    (ECoAppR acc k)
                                                    (RCoApp racc)
                                                    xs
                                                    kos
                                                    es
                                                    rs
                                                    env
                                                    r
                                                    conCodes
                                                    (TyCoAppR dAcc dk)
                                                    (validUSubst Zero (eraseTy unitBody) vBody)
                                                    restOk
                                                    rdy'
                                                    restScm
                                                    ifields
                                                    rStep
applyRelGAltE sig rt ws d keptArgs (SPrimField p : slots) pis acc racc xs kos (e : es) (rr : rs) env r (_ : conCodes) dAcc vAcc (SlotsPrim de restOk) rdy (SCMPrim dbpc eqCode restScm) (IFConsE ip irest) rAcc =
    case rdy of
        ReadyErased er _ -> case er of {}
        ReadyLazy lz _ -> case lz of {}
        ReadyPrim rdy' -> case e of
            ELit l -> case de of
                TyLit -> case vAcc of
                    VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                    VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                    VUArr _ _ _ vBodyShift ->
                        let dThunk = TyLam KMultMany KMatchability (tyWk sig Zero [] (ELit l) InsZ de) (fTyTPrim p)
                         in case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (galtTy slots pis env r)) of
                                Refl -> case substShiftU Zero (eraseTy TMatchability) (eraseTy (galtTy slots pis env r)) of
                                    Refl ->
                                        applyRelGAltE
                                            sig
                                            rt
                                            ws
                                            d
                                            keptArgs
                                            slots
                                            pis
                                            (EApp acc (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l))))
                                            (RApp racc (RLam (shiftRTerm Zero rr)))
                                            xs
                                            kos
                                            es
                                            rs
                                            env
                                            r
                                            conCodes
                                            (TyApp dAcc dThunk)
                                            (validUSubst Zero (eraseTy TMatchability) vBodyShift)
                                            restOk
                                            rdy'
                                            restScm
                                            irest
                                            ( elimRelArr
                                                sig
                                                rt
                                                ws
                                                (skel0 sig rt (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim p)))
                                                (skel0 sig rt (galtTy slots pis env r))
                                                acc
                                                (ELam ModeP TMultMany TMatchability (shiftE Zero (ELit l)))
                                                (RLam (shiftRTerm Zero rr))
                                                (TyApp dAcc dThunk)
                                                rAcc
                                                (litThunkE sig rt l rr (case eqCode of Refl -> fromInterpPosE sig rt d keptArgs dbpc ip))
                                            )
applyRelGAltE sig rt ws d keptArgs (SField _ f : slots) (altPi : pis) acc racc xs kos (e : es) (rr : rs) env r (_ : conCodes) dAcc vAcc (SlotsField de restOk) rdy (SCMField dbpc eqCode restScm) (IFConsE ip irest) rAcc =
    applyRelGAltFieldE sig rt ws d keptArgs f slots altPi pis acc racc xs kos e es rr rs env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc
applyRelGAltE sig rt ws d keptArgs (SField _ f : slots) [] acc racc xs kos (e : es) (rr : rs) env r (_ : conCodes) dAcc vAcc (SlotsField de restOk) rdy (SCMField dbpc eqCode restScm) (IFConsE ip irest) rAcc =
    applyRelGAltFieldE sig rt ws d keptArgs f slots TMultMany [] acc racc xs kos e es rr rs env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc

-- | The field step of 'applyRelGAltE', as 'applyRedGAltFieldO'.
applyRelGAltFieldE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (keptArgs :: List SkelTy) (f :: Ty) (slots :: List Slot) (altPi :: Ty) (pis :: List Ty) (acc :: Expr) (racc :: RTerm) (xs :: List Ty) (kos :: List RArg) (e :: Expr) (es :: List Expr) (rr :: RTerm) (rs :: List RTerm) (env :: List Arg) (r :: Ty) (conCodes :: List PosCode) ->
    HasType sig [] acc (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) ->
    ValidU sig rt (eraseTy (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) ->
    HasType sig [] e (substParamsD Zero env f) ->
    SlotsOk sig [] slots xs kos es (ArgTy (reflect e) : env) ->
    FieldsReady ELit (TagTm : slotOrder slots) (e : es) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    skel0 sig rt (substParamsD Zero env f) :~: evalPosCode (instOpenSkels keptArgs (declBases sig rt d)) (SKCon d keptArgs) code ->
    SlotsCodeMatch sig rt d keptArgs slots xs kos es (ArgTy (reflect e) : env) conCodes ->
    InterpPosE sig (RelE0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (RelE0 sig rt (SKCon d keptArgs)) code e rr ->
    InterpFieldsE sig (RelE0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (RelE0 sig rt (SKCon d keptArgs)) conCodes es rs ->
    RelE0 sig rt (skel0 sig rt (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) acc racc ->
    RelE0 sig rt (skel0 sig rt r) (applySlots slots (EApp acc e) xs kos es) (rApplyOrd (slotOrder slots) (RApp racc rr) rs)
applyRelGAltFieldE sig rt ws d keptArgs f slots altPi pis acc racc xs kos e es rr rs env r conCodes dAcc vAcc de restOk rdy dbpc eqCode restScm ip irest rAcc =
    case rdy of
        ReadyErased er _ -> case er of {}
        ReadyLazy _ rdy' ->
            let re :: RelE0 sig rt (skel0 sig rt (substParamsD Zero env f)) e rr
                re = case eqCode of
                    Refl -> fromInterpPosE sig rt d keptArgs dbpc ip
                dApp = applyFunction (mkRetFun ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) e (retFunction ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) dAcc de
             in case substGAltTyEnv'
                    Zero
                    (RANom (CoRefl unitBody))
                    e
                    (typedCanon sig e de)
                    slots
                    pis
                    (ArgTy (TVar Zero) : shiftArgs Zero env)
                    (shiftTy Zero r) of
                    Refl -> case substShiftArgs Zero (termRepl e) env of
                        Refl -> case substShiftTy Zero (termRepl e) r of
                            Refl -> case retFunView ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
                                RequiredUnused fr ->
                                    case vAcc of
                                        VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                                        VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                                        VUArr _ _ _ vLowerShift ->
                                            case lowerFresh (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) fr of
                                                Refl -> case substShiftTy Zero (termRepl e) (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))) of
                                                    Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) of
                                                        Refl -> case substShiftU Zero (eraseTy TMatchability) (eraseTy (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)))) of
                                                            Refl ->
                                                                applyRelGAltE
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    d
                                                                    keptArgs
                                                                    slots
                                                                    (substSlotPis Zero (termRepl e) slots pis)
                                                                    (EApp acc e)
                                                                    (RApp racc rr)
                                                                    xs
                                                                    kos
                                                                    es
                                                                    rs
                                                                    (ArgTy (reflect e) : env)
                                                                    r
                                                                    conCodes
                                                                    dApp
                                                                    (validUSubst Zero (eraseTy TMatchability) vLowerShift)
                                                                    restOk
                                                                    rdy'
                                                                    restScm
                                                                    irest
                                                                    ( elimRelArr
                                                                        sig
                                                                        rt
                                                                        ws
                                                                        (skel0 sig rt (substParamsD Zero env f))
                                                                        (skel0 sig rt (lowerTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                                                                        acc
                                                                        e
                                                                        rr
                                                                        dApp
                                                                        rAcc
                                                                        re
                                                                    )
                                KeptRetained ->
                                    case vAcc of
                                        VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                                        VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
                                        VUArr _ _ _ vBody ->
                                            let rStep =
                                                    elimRelArr
                                                        sig
                                                        rt
                                                        ws
                                                        (skel0 sig rt (substParamsD Zero env f))
                                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r))))
                                                        acc
                                                        e
                                                        rr
                                                        dApp
                                                        rAcc
                                                        re
                                             in case eraseInstTm (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) e of
                                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                                        Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy (TTm e)) [] vBody of
                                                            Refl ->
                                                                applyRelGAltE
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    d
                                                                    keptArgs
                                                                    slots
                                                                    (substSlotPis Zero (termRepl e) slots pis)
                                                                    (EApp acc e)
                                                                    (RApp racc rr)
                                                                    xs
                                                                    kos
                                                                    es
                                                                    rs
                                                                    (ArgTy (reflect e) : env)
                                                                    r
                                                                    conCodes
                                                                    dApp
                                                                    (validUSubst Zero (eraseTy (TTm e)) vBody)
                                                                    restOk
                                                                    rdy'
                                                                    restScm
                                                                    irest
                                                                    rStep

-- | Eliminate the relation of a retained case alternative across all fields, as 'applyRedAltO'.
applyRelAltE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (j :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (acc :: Expr) (racc :: RTerm) (i :: Ty) (ts :: List Ty) (r :: Ty) (accTys :: List Ty) (es :: List Expr) (rs :: List RTerm) (conCodes :: List PosCode) ->
    SameLenTy pis fs ->
    FieldsOf slots mpis fs ->
    HasType sig [] acc (altTy pis fs env i d j ts r accTys) ->
    ValidU sig rt (eraseTy (altTy pis fs env i d j ts r accTys)) ->
    SlotsOk sig [] slots [] [] es env ->
    SlotsCodeMatch sig rt d keptArgs slots [] [] es env conCodes ->
    InterpFieldsE sig (RelE0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (RelE0 sig rt (SKCon d keptArgs)) conCodes es rs ->
    RelE0 sig rt (skel0 sig rt (altTy pis fs env i d j ts r accTys)) acc racc ->
    RelE0 sig rt (SKCoArr (skel0 sig rt r)) (applyArgs acc es) (rApplyOrd (slotOrder slots) racc rs)
applyRelAltE sig rt _ _ _ _ [] [] [] _ _ _ _ _ r _ [] [] [] SLTyNil FieldsOfNil _ _ SlotsNil SCMNil IFNilE rAcc =
    case eraseShiftTy Zero r of
        Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy r) of
            Refl -> rAcc
applyRelAltE sig rt ws d j keptArgs (SField _ f : slots) (_ : pis) (_ : fs) env acc racc i ts r accTys (e : es) (rr : rs) (_ : conCodes) (SLTyCons slen) (FieldsOfCons fo) dAcc vAcc (SlotsField de restOk) (SCMField dbpc eqCode restScm) (IFConsE ip irest) rAcc =
    case vAcc of
        VUDecl (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
        VUNew (Is d0) (Is as0) _ _ -> validUNotConApp d0 as0 Refl
        VUArr _ _ _ vBody ->
            let re = case eqCode of
                    Refl -> fromInterpPosE sig rt d keptArgs dbpc ip
                rStep =
                    elimRelArr
                        sig
                        rt
                        ws
                        (skel0 sig rt (substParamsD Zero env f))
                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (altTy pis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) d j (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero accTys))))
                        acc
                        e
                        rr
                        (TyAppR dAcc de)
                        rAcc
                        re
             in case substAltTy @d @j
                    Zero
                    (RANom (CoRefl unitBody))
                    e
                    (typedCanon sig e de)
                    pis
                    fs
                    (ArgTy (TVar Zero) : shiftArgs Zero env)
                    (shiftTy Zero i)
                    (shiftTys Zero ts)
                    (shiftTy Zero r)
                    (TVar Zero : shiftTys Zero accTys) of
                    Refl -> case substShiftArgs Zero (termRepl e) env of
                        Refl -> case substShiftTy Zero (termRepl e) i of
                            Refl -> case substShiftTys Zero (termRepl e) ts of
                                Refl -> case substShiftTy Zero (termRepl e) r of
                                    Refl -> case substShiftTys Zero (termRepl e) accTys of
                                        Refl -> case eraseInstTm (altTy pis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero i) d j (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero accTys)) e of
                                            Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vBody of
                                                Refl -> case skelUSubst sig rt (lenSig sig) Zero (eraseTy (TTm e)) [] vBody of
                                                    Refl ->
                                                        applyRelAltE
                                                            sig
                                                            rt
                                                            ws
                                                            d
                                                            j
                                                            keptArgs
                                                            slots
                                                            (substFieldPis Zero (termRepl e) pis)
                                                            fs
                                                            (ArgTy (reflect e) : env)
                                                            (EApp acc e)
                                                            (RApp racc rr)
                                                            i
                                                            ts
                                                            r
                                                            (reflect e : accTys)
                                                            es
                                                            rs
                                                            conCodes
                                                            (sameLenSubstFieldPis Zero (termRepl e) pis fs slen)
                                                            fo
                                                            (TyAppR dAcc de)
                                                            (validUSubst Zero (eraseTy (TTm e)) vBody)
                                                            restOk
                                                            restScm
                                                            irest
                                                            rStep

--------------------------------------------------------------------------------
-- Cases
--------------------------------------------------------------------------------

-- | 'LTyCase' at Level 0, as 'fundCaseO'. Both sides select the same alternative and apply it to the related fields.
fundCaseE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (q :: Ty) (e :: Expr) (r :: Ty) (alts :: List Expr) (ralts :: List RTerm) (d :: Nat) (ts :: List Ty) (re :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 e (tConApp d ts) ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig g ts ks [] ->
    RelRes sig rt sl rl e (tConApp d ts) re ->
    AltsE sig rt g q alts cs ts r ralts ->
    RelRes sig rt sl rl (ECase q e r alts) r (RCase re ralts)
fundCaseE sig rt ws ls rsig g sl rl q e r alts ralts d ts _ rsub de ld lka relE aes =
    case lookupVal sig ld of
        Is (MkDecl ks csCons) -> case actEAtCase Zero Zero sl q e r alts of
            Refl -> case actTyAtConApp Zero Zero sl d ts of
                Refl -> case actTysAtNil Zero Zero sl of
                    Refl -> case skel0ConAppEq sig rt d (actTysAt Zero Zero sl ts) ld of
                        Refl -> case bareAtConAppE sig rt d (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (actTysAt Zero Zero sl ts)))) (declBases sig rt d)) ws (actTysAt Zero Zero sl ts) (actEAt Zero Zero sl e) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rsub) (logicalToHasType sig de)) relE of
                            BareE j0 ord rs conCodes ts2 xs kos es lcode rst rrdy st rdy ifields ->
                                case preserveSteps sig [] ws (actEAt Zero Zero sl e) (ECon d j0 ts2 ord xs kos es) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rsub) (logicalToHasType sig de)) st of
                                    TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                                        AlgEq Refl Refl -> case tConAppInj d ts2 (actTysAt Zero Zero sl ts) Refl of
                                            Refl -> case lookupVal csCons lcon of
                                                Is (MkCon slots) ->
                                                    case evalCompiledSlotsOpen sig rt d j0 ks ts2 slots xs kos es ws ls rsig NTVNil ld lcon (logicalKArgsSubstList sig [] g sl ts ks [] (relSubToSubOk rsub) lka) okCon of
                                                        CompiledSlotsRes _ lcode' scm -> case lookupUnique lcode lcode' of
                                                            Refl -> case selectAltE sig rt rsig g sl rl q j0 alts csCons slots ts r ralts rsub lcon aes of
                                                                EvalAltE pis alt' ralt' lalt lralt dalt' vAlt relAlt -> case applyOrdSlotOrder slots alt' xs kos es of
                                                                    Refl ->
                                                                        relExpandR
                                                                            sig
                                                                            rt
                                                                            (skel0 sig rt (actTyAt Zero Zero sl r))
                                                                            (starTrans (rStepsCaseScrut rst) (starSingle (RSCase rrdy lralt)))
                                                                            ( relExpandS
                                                                                sig
                                                                                rt
                                                                                (skel0 sig rt (actTyAt Zero Zero sl r))
                                                                                (ncsTrans (stepsCaseScrut st) (ncsSingle Refl (SCase rdy lalt)))
                                                                                ( applyRelGAltE
                                                                                    sig
                                                                                    rt
                                                                                    ws
                                                                                    d
                                                                                    (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts2)))
                                                                                    slots
                                                                                    pis
                                                                                    alt'
                                                                                    ralt'
                                                                                    xs
                                                                                    kos
                                                                                    es
                                                                                    rs
                                                                                    (tyArgs (revTys ts2))
                                                                                    (actTyAt Zero Zero sl r)
                                                                                    conCodes
                                                                                    dalt'
                                                                                    vAlt
                                                                                    okCon
                                                                                    rdy
                                                                                    scm
                                                                                    ifields
                                                                                    relAlt
                                                                                )
                                                                            )

-- | 'LTyCaseR' at Level 0, as 'fundCaseRO'. The runtime case wraps the applied alternative in 'RCoApp'.
fundCaseRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (q :: Ty) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) (ralts :: List RTerm) (d :: Nat) (ts :: List Ty) (re :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 (ECaseR q i e co r alts) r ->
    LogicalHasType sig g L0 e (tConApp d ts) ->
    CoHas sig g co i (reflect e) ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig g ts ks [] ->
    RelRes sig rt sl rl e (tConApp d ts) re ->
    AltsRE sig rt g q alts cs ts i d Zero r ralts ->
    RelRes sig rt sl rl (ECaseR q i e co r alts) r (RCaseR re ralts)
fundCaseRE sig rt ws ls rsig g sl rl q i e co r alts ralts d ts _ rsub der de hco ld lka relE ares =
    case lookupVal sig ld of
        Is (MkDecl ks csCons) -> case actEAtCaseR Zero Zero sl q i e co r alts of
            Refl -> case actTyAtConApp Zero Zero sl d ts of
                Refl -> case actTysAtNil Zero Zero sl of
                    Refl -> case actTyReflect Zero Zero sl e of
                        Refl -> case skel0ConAppEq sig rt d (actTysAt Zero Zero sl ts) ld of
                            Refl -> case bareAtConAppE sig rt d (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (actTysAt Zero Zero sl ts)))) (declBases sig rt d)) ws (actTysAt Zero Zero sl ts) (actEAt Zero Zero sl e) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rsub) (logicalToHasType sig de)) relE of
                                BareE j0 ord rs conCodes ts2 xs kos es lcode rst rrdy st rdy ifields ->
                                    case preserveSteps sig [] ws (actEAt Zero Zero sl e) (ECon d j0 ts2 ord xs kos es) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rsub) (logicalToHasType sig de)) st of
                                        TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                                            AlgEq Refl Refl -> case tConAppInj d ts2 (actTysAt Zero Zero sl ts) Refl of
                                                Refl -> case lookupVal csCons lcon of
                                                    Is (MkCon slots) -> case selectAltRE sig rt rsig g sl rl q j0 alts csCons slots ts i d Zero r ralts rsub lcon ares of
                                                        EvalAltRE _ fs pis alt' ralt' slen fo lalt lralt dalt' vAlt relAlt -> case plusZeroR' j0 of
                                                            Refl -> case fieldsOfZeroExCo fo okCon of
                                                                FieldsOfEmpty Refl Refl ->
                                                                    case evalCompiledSlotsOpen sig rt d j0 ks ts2 slots [] [] es ws ls rsig NTVNil ld lcon (logicalKArgsSubstList sig [] g sl ts ks [] (relSubToSubOk rsub) lka) okCon of
                                                                        CompiledSlotsRes _ lcode' scm -> case lookupUnique lcode lcode' of
                                                                            Refl -> case stepsCaseRScrut
                                                                                sig
                                                                                []
                                                                                (actTyAt Zero Zero sl q)
                                                                                (actTyAt Zero Zero sl i)
                                                                                (actEAt Zero Zero sl e)
                                                                                (ECon d j0 ts2 (slotOrder slots) [] [] es)
                                                                                (actCoAt Zero Zero sl co)
                                                                                (actTyAt Zero Zero sl r)
                                                                                (actEsAt Zero Zero sl alts)
                                                                                ws
                                                                                (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rsub) (logicalToHasType sig de))
                                                                                (coHasSubstList sig [] g sl [] co (relSubToSubOk rsub) hco)
                                                                                st of
                                                                                CaseRScrutSteps coFinal _ stepsScrut -> case applyOrdFieldsOf slots alt' es fo okCon of
                                                                                    Refl ->
                                                                                        relExpandR
                                                                                            sig
                                                                                            rt
                                                                                            (skel0 sig rt (actTyAt Zero Zero sl r))
                                                                                            (starTrans (rStepsCaseRScrut rst) (starSingle (RSCaseR rrdy lralt)))
                                                                                            ( relExpandS
                                                                                                sig
                                                                                                rt
                                                                                                (skel0 sig rt (actTyAt Zero Zero sl r))
                                                                                                (ncsTrans stepsScrut (ncsSingle Refl (SCaseR rdy lalt)))
                                                                                                ( elimRelCoArr
                                                                                                    sig
                                                                                                    rt
                                                                                                    ws
                                                                                                    (skel0 sig rt (actTyAt Zero Zero sl r))
                                                                                                    (applyArgs alt' es)
                                                                                                    coFinal
                                                                                                    ( preserveNcs
                                                                                                        sig
                                                                                                        []
                                                                                                        ws
                                                                                                        (ECaseR (actTyAt Zero Zero sl q) (actTyAt Zero Zero sl i) (actEAt Zero Zero sl e) (actCoAt Zero Zero sl co) (actTyAt Zero Zero sl r) (actEsAt Zero Zero sl alts))
                                                                                                        (ECoApp (applyArgs alt' es) coFinal)
                                                                                                        (hasTypeSubstList sig [] g sl [] (ECaseR q i e co r alts) (relSubToSubOk rsub) (logicalToHasType sig der))
                                                                                                        (ncsTrans stepsScrut (ncsSingle Refl (SCaseR rdy lalt)))
                                                                                                    )
                                                                                                    ( applyRelAltE
                                                                                                        sig
                                                                                                        rt
                                                                                                        ws
                                                                                                        d
                                                                                                        j0
                                                                                                        (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts2)))
                                                                                                        slots
                                                                                                        pis
                                                                                                        fs
                                                                                                        (tyArgs (revTys ts2))
                                                                                                        alt'
                                                                                                        ralt'
                                                                                                        (actTyAt Zero Zero sl i)
                                                                                                        ts2
                                                                                                        (actTyAt Zero Zero sl r)
                                                                                                        []
                                                                                                        es
                                                                                                        rs
                                                                                                        conCodes
                                                                                                        slen
                                                                                                        fo
                                                                                                        dalt'
                                                                                                        vAlt
                                                                                                        okCon
                                                                                                        scm
                                                                                                        ifields
                                                                                                        relAlt
                                                                                                    )
                                                                                                )
                                                                                            )

--------------------------------------------------------------------------------
-- Proof cases
--------------------------------------------------------------------------------

-- | The telescope has no term field and no primitive field. See Note [Erasure with proof cases] in "DHCore.Dep.Logical.Open.EraseRel".
type NoFieldSlots :: List Slot -> Type
data NoFieldSlots slots where
    NFNil :: NoFieldSlots []
    NFEx :: NoFieldSlots slots -> NoFieldSlots (SEx k : slots)
    NFEq :: NoFieldSlots slots -> NoFieldSlots (SEq eqn : slots)
    NFEqR :: NoFieldSlots slots -> NoFieldSlots (SEqR eqn : slots)
    NFSizeOrd :: NoFieldSlots slots -> NoFieldSlots (SSizeOrd a b c e : slots)

-- | Decide 'NoFieldSlots'.
noFieldSlots :: foreach (slots :: List Slot) -> Maybe (NoFieldSlots slots)
noFieldSlots [] = Just NFNil
noFieldSlots (SEx _ : slots) = case noFieldSlots slots of
    Just nf -> Just (NFEx nf)
    Nothing -> Nothing
noFieldSlots (SEq _ : slots) = case noFieldSlots slots of
    Just nf -> Just (NFEq nf)
    Nothing -> Nothing
noFieldSlots (SEqR _ : slots) = case noFieldSlots slots of
    Just nf -> Just (NFEqR nf)
    Nothing -> Nothing
noFieldSlots (SSizeOrd _ _ _ _ : slots) = case noFieldSlots slots of
    Just nf -> Just (NFSizeOrd nf)
    Nothing -> Nothing
noFieldSlots (SPrimField _ : _) = Nothing
noFieldSlots (SField _ _ : _) = Nothing

-- | Without term and primitive fields, the application of an alternative does not read the runtime fields.
rApplyOrdNoFields :: foreach (slots :: List Slot) (racc :: RTerm) (rs :: List RTerm) -> NoFieldSlots slots -> rApplyOrd (slotOrder slots) racc rs :~: rApplyOrd (slotOrder slots) racc []
rApplyOrdNoFields [] _ _ NFNil = Refl
rApplyOrdNoFields (SEx KType : slots) racc rs (NFEx nf) = rApplyOrdNoFields slots (RUnbox racc) rs nf
rApplyOrdNoFields (SEx (KUnboxed _) : slots) racc rs (NFEx nf) = rApplyOrdNoFields slots (RUnbox racc) rs nf
rApplyOrdNoFields (SEx (KTy _) : slots) racc rs (NFEx nf) = rApplyOrdNoFields slots (RUnbox racc) rs nf
rApplyOrdNoFields (SEx (KFun _ _ _) : slots) racc rs (NFEx nf) = rApplyOrdNoFields slots (RUnbox racc) rs nf
rApplyOrdNoFields (SEx (KCoFun _ _ _) : slots) racc rs (NFEx nf) = rApplyOrdNoFields slots (RUnbox racc) rs nf
rApplyOrdNoFields (SEq _ : slots) racc rs (NFEq nf) = rApplyOrdNoFields slots (RCoApp racc) rs nf
rApplyOrdNoFields (SEqR _ : slots) racc rs (NFEqR nf) = rApplyOrdNoFields slots (RCoApp racc) rs nf
rApplyOrdNoFields (SSizeOrd _ _ _ _ : slots) racc rs (NFSizeOrd nf) = rApplyOrdNoFields slots (RCoApp racc) rs nf

{- | 'LTyCase' with one alternative whose constructor has no term field
and no primitive field, under 'PECaseProof'. The source reduces the
case; the runtime term is the alternative applied to the type and
coercion markers. See Note [Erasure with proof cases] in
"DHCore.Dep.Logical.Open.EraseRel".
-}
fundCaseProofE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (q :: Ty) (e :: Expr) (r :: Ty) (alt :: Expr) (ra :: RTerm) (slots :: List Slot) (d :: Nat) (ts :: List Ty) (re :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 e (tConApp d ts) ->
    Lookup sig d (MkDecl ks [MkCon slots]) ->
    LogicalKArgs sig g ts ks [] ->
    NoFieldSlots slots ->
    RelRes sig rt sl rl e (tConApp d ts) re ->
    AltsE sig rt g q [alt] [MkCon slots] ts r [ra] ->
    RelRes sig rt sl rl (ECase q e r [alt]) r (rApplyOrd (slotOrder slots) ra [])
fundCaseProofE sig rt ws ls rsig g sl rl q e r alt ra slots d ts _ rsub de ld lka nf relE aes =
    case lookupVal sig ld of
        Is (MkDecl ks csCons) -> case actEAtCase Zero Zero sl q e r [alt] of
            Refl -> case actTyAtConApp Zero Zero sl d ts of
                Refl -> case actTysAtNil Zero Zero sl of
                    Refl -> case skel0ConAppEq sig rt d (actTysAt Zero Zero sl ts) ld of
                        Refl -> case psubstRApplyOrdNil Zero rl (slotOrder slots) ra of
                            Refl -> case bareAtConAppE sig rt d (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (actTysAt Zero Zero sl ts)))) (declBases sig rt d)) ws (actTysAt Zero Zero sl ts) (actEAt Zero Zero sl e) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rsub) (logicalToHasType sig de)) relE of
                                BareE j0 ord rs conCodes ts2 xs kos es lcode _ _ st rdy ifields ->
                                    case preserveSteps sig [] ws (actEAt Zero Zero sl e) (ECon d j0 ts2 ord xs kos es) (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rsub) (logicalToHasType sig de)) st of
                                        TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                                            AlgEq Refl Refl -> case tConAppInj d ts2 (actTysAt Zero Zero sl ts) Refl of
                                                Refl -> case lcon of
                                                    LThere l0 -> case l0 of {}
                                                    LHere ->
                                                        case evalCompiledSlotsOpen sig rt d j0 ks ts2 slots xs kos es ws ls rsig NTVNil ld lcon (logicalKArgsSubstList sig [] g sl ts ks [] (relSubToSubOk rsub) lka) okCon of
                                                            CompiledSlotsRes _ lcode' scm -> case lookupUnique lcode lcode' of
                                                                Refl -> case selectAltE sig rt rsig g sl rl q j0 [alt] csCons slots ts r [ra] rsub lcon aes of
                                                                    EvalAltE pis alt' ralt' lalt LHere dalt' vAlt relAlt -> case applyOrdSlotOrder slots alt' xs kos es of
                                                                        Refl -> case rApplyOrdNoFields slots ralt' rs nf of
                                                                            Refl ->
                                                                                relExpandS
                                                                                    sig
                                                                                    rt
                                                                                    (skel0 sig rt (actTyAt Zero Zero sl r))
                                                                                    (ncsTrans (stepsCaseScrut st) (ncsSingle Refl (SCase rdy lalt)))
                                                                                    ( applyRelGAltE
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        d
                                                                                        (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts2)))
                                                                                        slots
                                                                                        pis
                                                                                        alt'
                                                                                        ralt'
                                                                                        xs
                                                                                        kos
                                                                                        es
                                                                                        rs
                                                                                        (tyArgs (revTys ts2))
                                                                                        (actTyAt Zero Zero sl r)
                                                                                        conCodes
                                                                                        dalt'
                                                                                        vAlt
                                                                                        okCon
                                                                                        rdy
                                                                                        scm
                                                                                        ifields
                                                                                        relAlt
                                                                                    )
