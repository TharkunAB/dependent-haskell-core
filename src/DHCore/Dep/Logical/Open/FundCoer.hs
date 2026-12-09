{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The cases of the open fundamental theorem for the coercion binders,
their eliminators and the casts (step 13b-3e). See Note [The open
fundamental theorem] in "DHCore.Dep.Logical.Open.FundBase".
-}
module DHCore.Dep.Logical.Open.FundCoer (
    fundCoLamO,
    fundCoLamRO,
    fundCoAppO,
    fundCoAppRO,
    coSkelO,
    rcoSkelO,
    fundCastO,
    fundCastRO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..), logicalKindSubst (..), logicalRegularity0 (..), tConAppAbsurd (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..), forceNeVal (..))
import DHCore.Dep.Logical.Open.Elim (applyCastNom, applyCastRep, castClosedRed0, elimRedCoArr, elimRedCoArrR)
import DHCore.Dep.Logical.Open.FundBase (FundIH, FundRes, logicalRuntimeSubstList, semSubExt, worldHere)
import DHCore.Dep.Logical.Open.FundTerm (redAtExpandO)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk, wkActE, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Open.Steps (CastStack (..), ncsSingle, preserveNcs, stepsCoAppL, stepsCoAppRL)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), SkelTy (..), coPreservesSkelOpen, lenSig (..), logicalKindToValidU, rcoPreservesSkelOpen, skel0 (..), skelSubstCo, skelSubstRCo, skelUEnvIndep, skelUWith (..))
import DHCore.Dep.Logical.SubAction (actCoAt (..), actEAt (..), actRCoAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtCast, actEAtCastR, actEAtCoApp, actEAtCoAppR, actEAtCoLam, actEAtCoLamR, actTyAtCoArr, actTyAtCoArrR)
import DHCore.Dep.Logical.SubActionHelp (actTyAtInstCo, actTyAtInstRCo)
import DHCore.Dep.Logical.SubstCompose (actKindType, coHasSubstList, hasTypeSubstList, logicalKindSubstList, rcoHasSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKind (..), LogicalRuntimeType (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..), WkOk (..), wkEAt (..), wkTyAt (..))
import DHCore.Dep.Logical.WkCommute (wkEAtCoLam, wkEAtCoLamR, wkEntryAtCoer, wkEntryAtCoerR)
import DHCore.Dep.Logical.WkInst (skelWkOk)
import DHCore.Dep.Logical.WkTyping (logicalKindWkOk)
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..), SubstAt (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | The Kripke field of a nominal coercion lambda: the body at the
semantic substitution extended by the coercion hit, expanded by one
beta step.
-}
coLamKripkeO ::
    forall w g'.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (t1 :: Ty) (t2 :: Ty) (body :: Expr) (b :: Ty) (co :: Co) ->
    SemSub sig rt gt sl g ->
    FundIH sig rt (ECoer t1 t2 : g) lvl body b ->
    World sig w g' gt ->
    CoHas sig g' co (wkTyAt w Zero (actTyAt (lenEntries gt) Zero sl t1)) (wkTyAt w Zero (actTyAt (lenEntries gt) Zero sl t2)) ->
    RedAtO
        sig
        rt
        lvl
        (instCo (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) co)
        g'
        (ECoApp (wkEAt w Zero (ECoLam (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) (actEAt (lenEntries gt) (Succ Zero) sl body))) co)
coLamKripkeO sig rt rsig gt g sl lvl t1 t2 body b co ss ih wd hco = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case worldTarget gt wd of
            Is g1 -> case wkEAtCoLam @Zero @(actTyAt (lenEntries gt) Zero sl t1) @(actTyAt (lenEntries gt) Zero sl t2) @(actEAt (lenEntries gt) (Succ Zero) sl body) w of
                Refl -> case wkEntryAtCoer @Zero @(actTyAt (lenEntries gt) Zero sl t1) @(actTyAt (lenEntries gt) Zero sl t2) w of
                    Refl -> case wkActE gt (Succ Zero) sl body we of
                        Refl -> case wkActTy gt (Succ Zero) sl b we of
                            Refl ->
                                redAtExpandO
                                    sig
                                    rt
                                    lvl
                                    (instCo (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) co)
                                    (ncsSingle Refl SCoBeta)
                                    (ih g1 (SLCons (RANom co) (ETy unitBody) (wkSL w sl)) (worldHere wd) (semSubExt sig rt rsig gt g sl (ECoer t1 t2) wd ss (SemHitO (HitCoer (Is co) hco) LTHCoer SPCoer)))

-- | The Kripke field of a representational coercion lambda. See 'coLamKripkeO'.
coLamRKripkeO ::
    forall w g'.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (t1 :: Ty) (t2 :: Ty) (body :: Expr) (b :: Ty) (rco :: RCo) ->
    SemSub sig rt gt sl g ->
    FundIH sig rt (ECoerR t1 t2 : g) lvl body b ->
    World sig w g' gt ->
    RCoHas sig g' rco (wkTyAt w Zero (actTyAt (lenEntries gt) Zero sl t1)) (wkTyAt w Zero (actTyAt (lenEntries gt) Zero sl t2)) ->
    RedAtO
        sig
        rt
        lvl
        (instRCo (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) rco)
        g'
        (ECoAppR (wkEAt w Zero (ECoLamR (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) (actEAt (lenEntries gt) (Succ Zero) sl body))) rco)
coLamRKripkeO sig rt rsig gt g sl lvl t1 t2 body b rco ss ih wd hrco = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case worldTarget gt wd of
            Is g1 -> case wkEAtCoLamR @Zero @(actTyAt (lenEntries gt) Zero sl t1) @(actTyAt (lenEntries gt) Zero sl t2) @(actEAt (lenEntries gt) (Succ Zero) sl body) w of
                Refl -> case wkEntryAtCoerR @Zero @(actTyAt (lenEntries gt) Zero sl t1) @(actTyAt (lenEntries gt) Zero sl t2) w of
                    Refl -> case wkActE gt (Succ Zero) sl body we of
                        Refl -> case wkActTy gt (Succ Zero) sl b we of
                            Refl ->
                                redAtExpandO
                                    sig
                                    rt
                                    lvl
                                    (instRCo (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) rco)
                                    (ncsSingle Refl SCoBetaR)
                                    (ih g1 (SLCons (RARep rco) (ETy unitBody) (wkSL w sl)) (worldHere wd) (semSubExt sig rt rsig gt g sl (ECoerR t1 t2) wd ss (SemHitO (HitRep (Is rco) hrco) LTHCoerR SPCoerR)))

-- | 'LTyCoLam'.
fundCoLamO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (t1 :: Ty) (t2 :: Ty) (body :: Expr) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalKind sig (ECoer t1 t2 : g) lvl b KType ->
    FundIH sig rt (ECoer t1 t2 : g) lvl body b ->
    FundRes sig rt gt sl lvl (ECoLam t1 t2 body) (TCoArr t1 t2 b)
fundCoLamO sig rt rsig gt g sl lvl t1 t2 body b wd ss kb ih =
    case actEAtCoLam (lenEntries gt) Zero sl t1 t2 body of
        Refl -> case actTyAtCoArr (lenEntries gt) Zero sl t1 t2 b of
            Refl -> case lvl of
                L0 -> case actKindType (lenEntries gt) (Succ Zero) sl of
                    Refl -> case skelUEnvIndep
                        sig
                        rt
                        (lenSig sig)
                        [SKMatch]
                        []
                        ( logicalKindToValidU
                            sig
                            rt
                            rsig
                            (actTyAt (lenEntries gt) (Succ Zero) sl b)
                            (NTVCoer (worldNoTypeVar wd))
                            (logicalKindSubstList sig gt g sl [ECoer t1 t2] b (semSubToSubOk ss) kb)
                        ) of
                        Refl ->
                            RedCoArrO
                                (Is (ECoLam (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) (actEAt (lenEntries gt) (Succ Zero) sl body)))
                                (CAVBare (Is (actTyAt (lenEntries gt) Zero sl t1)) (Is (actTyAt (lenEntries gt) Zero sl t2)) (Is (actEAt (lenEntries gt) (Succ Zero) sl body)) StarRefl)
                                ( \wd1 (Is co) dCoApp -> case worldWk wd1 of
                                    Is w -> case wkEAtCoLam @Zero @(actTyAt (lenEntries gt) Zero sl t1) @(actTyAt (lenEntries gt) Zero sl t2) @(actEAt (lenEntries gt) (Succ Zero) sl body) w of
                                        Refl -> case wkEntryAtCoer @Zero @(actTyAt (lenEntries gt) Zero sl t1) @(actTyAt (lenEntries gt) Zero sl t2) w of
                                            Refl -> case dCoApp of
                                                TyCoApp (TyCoLam _ _ _ _) hco -> case skelWkOk
                                                    sig
                                                    rt
                                                    rsig
                                                    (WkLift w)
                                                    (ECoer (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) : gt)
                                                    (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                    (WkOkLift (worldOk wd1))
                                                    (NTVCoer (worldNoTypeVar wd1))
                                                    (logicalKindSubstList sig gt g sl [ECoer t1 t2] b (semSubToSubOk ss) kb) of
                                                    Refl -> case skelSubstCo
                                                        sig
                                                        rt
                                                        rsig
                                                        co
                                                        (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b))
                                                        (NTVCoer (worldNoTypeVar wd1))
                                                        ( logicalKindWkOk
                                                            sig
                                                            (WkLift w)
                                                            (ECoer (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) : gt)
                                                            (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                            (WkOkLift (worldOk wd1))
                                                            (logicalKindSubstList sig gt g sl [ECoer t1 t2] b (semSubToSubOk ss) kb)
                                                        ) of
                                                        Refl -> coLamKripkeO sig rt rsig gt g sl L0 t1 t2 body b co ss ih wd1 hco
                                )
                L1 ->
                    R1CoArr
                        (Is (actEAt (lenEntries gt) (Succ Zero) sl body))
                        StarRefl
                        (\wd1 (Is co) hco _ -> coLamKripkeO sig rt rsig gt g sl L1 t1 t2 body b co ss ih wd1 hco)

-- | 'LTyCoLamR'.
fundCoLamRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (t1 :: Ty) (t2 :: Ty) (body :: Expr) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalKind sig (ECoerR t1 t2 : g) lvl b KType ->
    FundIH sig rt (ECoerR t1 t2 : g) lvl body b ->
    FundRes sig rt gt sl lvl (ECoLamR t1 t2 body) (TCoArrR t1 t2 b)
fundCoLamRO sig rt rsig gt g sl lvl t1 t2 body b wd ss kb ih =
    case actEAtCoLamR (lenEntries gt) Zero sl t1 t2 body of
        Refl -> case actTyAtCoArrR (lenEntries gt) Zero sl t1 t2 b of
            Refl -> case lvl of
                L0 -> case actKindType (lenEntries gt) (Succ Zero) sl of
                    Refl -> case skelUEnvIndep
                        sig
                        rt
                        (lenSig sig)
                        [SKMatch]
                        []
                        ( logicalKindToValidU
                            sig
                            rt
                            rsig
                            (actTyAt (lenEntries gt) (Succ Zero) sl b)
                            (NTVCoerR (worldNoTypeVar wd))
                            (logicalKindSubstList sig gt g sl [ECoerR t1 t2] b (semSubToSubOk ss) kb)
                        ) of
                        Refl ->
                            RedCoArrRO
                                (Is (ECoLamR (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) (actEAt (lenEntries gt) (Succ Zero) sl body)))
                                (CARBare (Is (actTyAt (lenEntries gt) Zero sl t1)) (Is (actTyAt (lenEntries gt) Zero sl t2)) (Is (actEAt (lenEntries gt) (Succ Zero) sl body)) StarRefl)
                                ( \wd1 (Is rco) dCoAppR -> case worldWk wd1 of
                                    Is w -> case wkEAtCoLamR @Zero @(actTyAt (lenEntries gt) Zero sl t1) @(actTyAt (lenEntries gt) Zero sl t2) @(actEAt (lenEntries gt) (Succ Zero) sl body) w of
                                        Refl -> case wkEntryAtCoerR @Zero @(actTyAt (lenEntries gt) Zero sl t1) @(actTyAt (lenEntries gt) Zero sl t2) w of
                                            Refl -> case dCoAppR of
                                                TyCoAppR (TyCoLamR _ _ _ _) hrco -> case skelWkOk
                                                    sig
                                                    rt
                                                    rsig
                                                    (WkLift w)
                                                    (ECoerR (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) : gt)
                                                    (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                    (WkOkLift (worldOk wd1))
                                                    (NTVCoerR (worldNoTypeVar wd1))
                                                    (logicalKindSubstList sig gt g sl [ECoerR t1 t2] b (semSubToSubOk ss) kb) of
                                                    Refl -> case skelSubstRCo
                                                        sig
                                                        rt
                                                        rsig
                                                        rco
                                                        (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b))
                                                        (NTVCoerR (worldNoTypeVar wd1))
                                                        ( logicalKindWkOk
                                                            sig
                                                            (WkLift w)
                                                            (ECoerR (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) : gt)
                                                            (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                            (WkOkLift (worldOk wd1))
                                                            (logicalKindSubstList sig gt g sl [ECoerR t1 t2] b (semSubToSubOk ss) kb)
                                                        ) of
                                                        Refl -> coLamRKripkeO sig rt rsig gt g sl L0 t1 t2 body b rco ss ih wd1 hrco
                                )
                L1 ->
                    R1CoArrR
                        (Is (actEAt (lenEntries gt) (Succ Zero) sl body))
                        StarRefl
                        (\wd1 (Is rco) hrco _ -> coLamRKripkeO sig rt rsig gt g sl L1 t1 t2 body b rco ss ih wd1 hrco)

-- | 'LTyCoApp'.
fundCoAppO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (f :: Expr) (co :: Co) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl (ECoApp f co) (instCo b co) ->
    LogicalHasType sig g lvl f (TCoArr t1 t2 b) ->
    CoHas sig g co t1 t2 ->
    FundRes sig rt gt sl lvl f (TCoArr t1 t2 b) ->
    FundRes sig rt gt sl lvl (ECoApp f co) (instCo b co)
fundCoAppO sig rt ws rsig gt g sl lvl f co t1 t2 b wd ss der df hco rf =
    case actEAtCoApp (lenEntries gt) Zero sl f co of
        Refl -> case actTyAtCoArr (lenEntries gt) Zero sl t1 t2 b of
            Refl -> case actTyAtInstCo (lenEntries gt) Zero sl b co of
                Refl -> case lvl of
                    L0 -> case logicalRuntimeSubstList sig gt g sl [] (TCoArr t1 t2 b) (semSubToSubOk ss) (logicalRegularity0 sig g f (TCoArr t1 t2 b) df) of
                        LLiftedResult kFun -> case kFun of
                            LKCoArr _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVCoer (worldNoTypeVar wd)) kb') of
                                Refl -> case skelSubstCo sig rt rsig (actCoAt (lenEntries gt) Zero sl co) (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVCoer (worldNoTypeVar wd)) kb' of
                                    Refl ->
                                        elimRedCoArr
                                            sig
                                            rt
                                            gt
                                            ws
                                            wd
                                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                            (actEAt (lenEntries gt) Zero sl f)
                                            (actCoAt (lenEntries gt) Zero sl co)
                                            (hasTypeSubstList sig gt g sl [] (ECoApp f co) (semSubToSubOk ss) (logicalToHasType sig der))
                                            rf
                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                    L1 -> case rf of
                        R1Base lrtFun r0Fun -> case lrtFun of
                            LLiftedResult kFun -> case kFun of
                                LKCoArr _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVCoer (worldNoTypeVar wd)) kb') of
                                    Refl -> case skelSubstCo sig rt rsig (actCoAt (lenEntries gt) Zero sl co) (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVCoer (worldNoTypeVar wd)) kb' of
                                        Refl ->
                                            R1Base
                                                ( LLiftedResult
                                                    ( logicalKindSubst
                                                        sig
                                                        Zero
                                                        (ECoer (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) : gt)
                                                        gt
                                                        (RANom (actCoAt (lenEntries gt) Zero sl co))
                                                        (ETy unitBody)
                                                        (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                        ( SZ
                                                            (Is (ECoer (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2)))
                                                            (HitCoer (Is (actCoAt (lenEntries gt) Zero sl co)) (coHasSubstList sig gt g sl [] co (semSubToSubOk ss) hco))
                                                        )
                                                        LTHCoer
                                                        kb'
                                                    )
                                                )
                                                ( elimRedCoArr
                                                    sig
                                                    rt
                                                    gt
                                                    ws
                                                    wd
                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                                    (actEAt (lenEntries gt) Zero sl f)
                                                    (actCoAt (lenEntries gt) Zero sl co)
                                                    (hasTypeSubstList sig gt g sl [] (ECoApp f co) (semSubToSubOk ss) (logicalToHasType sig der))
                                                    r0Fun
                                                )
                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                        R1CoArr (Is body) st fn ->
                            red1Expand
                                sig
                                rt
                                (instCo (actTyAt (lenEntries gt) (Succ Zero) sl b) (actCoAt (lenEntries gt) Zero sl co))
                                (stepsCoAppL st)
                                ( fn
                                    wd
                                    (Is (actCoAt (lenEntries gt) Zero sl co))
                                    (coHasSubstList sig gt g sl [] co (semSubToSubOk ss) hco)
                                    ( preserveNcs
                                        sig
                                        gt
                                        ws
                                        (ECoApp (actEAt (lenEntries gt) Zero sl f) (actCoAt (lenEntries gt) Zero sl co))
                                        (ECoApp (ECoLam (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) body) (actCoAt (lenEntries gt) Zero sl co))
                                        (hasTypeSubstList sig gt g sl [] (ECoApp f co) (semSubToSubOk ss) (logicalToHasType sig der))
                                        (stepsCoAppL st)
                                    )
                                )
                        R1Ne nv -> case forceNeVal CSNone nv of
                            NeReach n st ne -> R1Ne (NVBase (ECoApp n (actCoAt (lenEntries gt) Zero sl co)) (NeCoApp ne) (stepsCoAppL st))

-- | 'LTyCoAppR'.
fundCoAppRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (f :: Expr) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl (ECoAppR f rco) (instRCo b rco) ->
    LogicalHasType sig g lvl f (TCoArrR t1 t2 b) ->
    RCoHas sig g rco t1 t2 ->
    FundRes sig rt gt sl lvl f (TCoArrR t1 t2 b) ->
    FundRes sig rt gt sl lvl (ECoAppR f rco) (instRCo b rco)
fundCoAppRO sig rt ws rsig gt g sl lvl f rco t1 t2 b wd ss der df hrco rf =
    case actEAtCoAppR (lenEntries gt) Zero sl f rco of
        Refl -> case actTyAtCoArrR (lenEntries gt) Zero sl t1 t2 b of
            Refl -> case actTyAtInstRCo (lenEntries gt) Zero sl b rco of
                Refl -> case lvl of
                    L0 -> case logicalRuntimeSubstList sig gt g sl [] (TCoArrR t1 t2 b) (semSubToSubOk ss) (logicalRegularity0 sig g f (TCoArrR t1 t2 b) df) of
                        LLiftedResult kFun -> case kFun of
                            LKCoArrR _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVCoerR (worldNoTypeVar wd)) kb') of
                                Refl -> case skelSubstRCo sig rt rsig (actRCoAt (lenEntries gt) Zero sl rco) (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVCoerR (worldNoTypeVar wd)) kb' of
                                    Refl ->
                                        elimRedCoArrR
                                            sig
                                            rt
                                            gt
                                            ws
                                            wd
                                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                            (actEAt (lenEntries gt) Zero sl f)
                                            (actRCoAt (lenEntries gt) Zero sl rco)
                                            (hasTypeSubstList sig gt g sl [] (ECoAppR f rco) (semSubToSubOk ss) (logicalToHasType sig der))
                                            rf
                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                    L1 -> case rf of
                        R1Base lrtFun r0Fun -> case lrtFun of
                            LLiftedResult kFun -> case kFun of
                                LKCoArrR _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVCoerR (worldNoTypeVar wd)) kb') of
                                    Refl -> case skelSubstRCo sig rt rsig (actRCoAt (lenEntries gt) Zero sl rco) (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVCoerR (worldNoTypeVar wd)) kb' of
                                        Refl ->
                                            R1Base
                                                ( LLiftedResult
                                                    ( logicalKindSubst
                                                        sig
                                                        Zero
                                                        (ECoerR (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) : gt)
                                                        gt
                                                        (RARep (actRCoAt (lenEntries gt) Zero sl rco))
                                                        (ETy unitBody)
                                                        (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                        ( SZ
                                                            (Is (ECoerR (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2)))
                                                            (HitRep (Is (actRCoAt (lenEntries gt) Zero sl rco)) (rcoHasSubstList sig gt g sl [] rco (semSubToSubOk ss) hrco))
                                                        )
                                                        LTHCoerR
                                                        kb'
                                                    )
                                                )
                                                ( elimRedCoArrR
                                                    sig
                                                    rt
                                                    gt
                                                    ws
                                                    wd
                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                                    (actEAt (lenEntries gt) Zero sl f)
                                                    (actRCoAt (lenEntries gt) Zero sl rco)
                                                    (hasTypeSubstList sig gt g sl [] (ECoAppR f rco) (semSubToSubOk ss) (logicalToHasType sig der))
                                                    r0Fun
                                                )
                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                        R1CoArrR (Is body) st fn ->
                            red1Expand
                                sig
                                rt
                                (instRCo (actTyAt (lenEntries gt) (Succ Zero) sl b) (actRCoAt (lenEntries gt) Zero sl rco))
                                (stepsCoAppRL st)
                                ( fn
                                    wd
                                    (Is (actRCoAt (lenEntries gt) Zero sl rco))
                                    (rcoHasSubstList sig gt g sl [] rco (semSubToSubOk ss) hrco)
                                    ( preserveNcs
                                        sig
                                        gt
                                        ws
                                        (ECoAppR (actEAt (lenEntries gt) Zero sl f) (actRCoAt (lenEntries gt) Zero sl rco))
                                        (ECoAppR (ECoLamR (actTyAt (lenEntries gt) Zero sl t1) (actTyAt (lenEntries gt) Zero sl t2) body) (actRCoAt (lenEntries gt) Zero sl rco))
                                        (hasTypeSubstList sig gt g sl [] (ECoAppR f rco) (semSubToSubOk ss) (logicalToHasType sig der))
                                        (stepsCoAppRL st)
                                    )
                                )
                        R1Ne nv -> case forceNeVal CSNone nv of
                            NeReach n st ne -> R1Ne (NVBase (ECoAppR n (actRCoAt (lenEntries gt) Zero sl rco)) (NeCoAppR ne) (stepsCoAppRL st))

-- | A nominal coercion from a runtime type keeps the skeleton, at the target of a world.
coSkelO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    World sig WkId gt gt ->
    LogicalRuntimeType sig gt L0 t1 ->
    LogicalKind sig gt L0 t2 k2 ->
    CoHas sig gt co t1 t2 ->
    skel0 sig rt t1 :~: skel0 sig rt t2
coSkelO sig rt ws ls lr gt co t1 t2 wd (LLiftedResult kt1) kt2 hco =
    coPreservesSkelOpen sig rt gt co t1 t2 ws ls lr (worldNoCoer wd) (worldNoTypeVar wd) kt1 kt2 hco
coSkelO sig rt ws ls lr gt co t1 t2 wd LPrimitiveResult kt2 hco =
    coPreservesSkelOpen sig rt gt co t1 t2 ws ls lr (worldNoCoer wd) (worldNoTypeVar wd) LKPrim kt2 hco

-- | A representational coercion from a runtime type keeps the skeleton, at the target of a world.
rcoSkelO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    World sig WkId gt gt ->
    LogicalRuntimeType sig gt L0 t1 ->
    LogicalKind sig gt L0 t2 k2 ->
    RCoHas sig gt rco t1 t2 ->
    skel0 sig rt t1 :~: skel0 sig rt t2
rcoSkelO sig rt ws ls lr gt rco t1 t2 wd (LLiftedResult kt1) kt2 hrco =
    rcoPreservesSkelOpen sig rt gt rco t1 t2 ws ls lr (worldNoCoer wd) (worldNoTypeVar wd) kt1 kt2 hrco
rcoSkelO sig rt ws ls lr gt rco t1 t2 wd LPrimitiveResult kt2 hrco =
    rcoPreservesSkelOpen sig rt gt rco t1 t2 ws ls lr (worldNoCoer wd) (worldNoTypeVar wd) LKPrim kt2 hrco

{- | 'LTyCast' and 'LTyCastPrim'. The two rules differ only in the kinding
of the target type, which is an argument here.
-}
fundCastO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (e :: Expr) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g L0 (ECast e co) t2 ->
    LogicalHasType sig g L0 e t1 ->
    CoHas sig g co t1 t2 ->
    LogicalKind sig g L0 t2 k2 ->
    FundRes sig rt gt sl L0 e t1 ->
    FundRes sig rt gt sl L0 (ECast e co) t2
fundCastO sig rt ws ls lr gt g sl e co t1 t2 wd ss der de hco kt2 re =
    case actEAtCast (lenEntries gt) Zero sl e co of
        Refl -> case coSkelO
            sig
            rt
            ws
            ls
            lr
            gt
            (actCoAt (lenEntries gt) Zero sl co)
            (actTyAt (lenEntries gt) Zero sl t1)
            (actTyAt (lenEntries gt) Zero sl t2)
            wd
            (logicalRuntimeSubstList sig gt g sl [] t1 (semSubToSubOk ss) (logicalRegularity0 sig g e t1 de))
            (logicalKindSubstList sig gt g sl [] t2 (semSubToSubOk ss) kt2)
            (coHasSubstList sig gt g sl [] co (semSubToSubOk ss) hco) of
            Refl ->
                applyCastNom
                    (castClosedRed0 sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl t1)) gt)
                    (actEAt (lenEntries gt) Zero sl e)
                    (actCoAt (lenEntries gt) Zero sl co)
                    (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de))
                    (coHasSubstList sig gt g sl [] co (semSubToSubOk ss) hco)
                    (hasTypeSubstList sig gt g sl [] (ECast e co) (semSubToSubOk ss) (logicalToHasType sig der))
                    re

-- | 'LTyCastR' and 'LTyCastRPrim'. See 'fundCastO'.
fundCastRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (e :: Expr) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g L0 (ECastR e rco) t2 ->
    LogicalHasType sig g L0 e t1 ->
    RCoHas sig g rco t1 t2 ->
    LogicalKind sig g L0 t2 k2 ->
    FundRes sig rt gt sl L0 e t1 ->
    FundRes sig rt gt sl L0 (ECastR e rco) t2
fundCastRO sig rt ws ls lr gt g sl e rco t1 t2 wd ss der de hrco kt2 re =
    case actEAtCastR (lenEntries gt) Zero sl e rco of
        Refl -> case rcoSkelO
            sig
            rt
            ws
            ls
            lr
            gt
            (actRCoAt (lenEntries gt) Zero sl rco)
            (actTyAt (lenEntries gt) Zero sl t1)
            (actTyAt (lenEntries gt) Zero sl t2)
            wd
            (logicalRuntimeSubstList sig gt g sl [] t1 (semSubToSubOk ss) (logicalRegularity0 sig g e t1 de))
            (logicalKindSubstList sig gt g sl [] t2 (semSubToSubOk ss) kt2)
            (rcoHasSubstList sig gt g sl [] rco (semSubToSubOk ss) hrco) of
            Refl ->
                applyCastRep
                    (castClosedRed0 sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl t1)) gt)
                    (actEAt (lenEntries gt) Zero sl e)
                    (actRCoAt (lenEntries gt) Zero sl rco)
                    (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de))
                    (rcoHasSubstList sig gt g sl [] rco (semSubToSubOk ss) hrco)
                    (hasTypeSubstList sig gt g sl [] (ECastR e rco) (semSubToSubOk ss) (logicalToHasType sig der))
                    re
