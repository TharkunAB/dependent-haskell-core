{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The cases of the open fundamental theorem for the type binders and
their eliminators (step 13b-3e). See Note [The open fundamental theorem]
in "DHCore.Dep.Logical.Open.FundBase".
-}
module DHCore.Dep.Logical.Open.FundType (
    fundTLamIdxO,
    fundTAppIdxO,
    fundTLamTypeO,
    fundTAppTypeO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..), logicalKindSubst (..), logicalRegularity0 (..), tConAppAbsurd (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..), forceNeVal (..))
import DHCore.Dep.Logical.Open.Elim (elimRedBox)
import DHCore.Dep.Logical.Open.FundBase (FundIH, FundRes, logicalRuntimeSubstList, semSubExt, worldHere)
import DHCore.Dep.Logical.Open.FundTerm (redAtExpandO)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk, wkActE, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Open.Steps (CastStack (..), ncsSingle, preserveNcs, stepsTAppL)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), SkelTy (..), lenSig (..), logicalKindToValidU, skelSubstIdxTy, skelUEnvIndep, skelUWith (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actKindAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtTApp, actEAtTLam, actKindAtTy, actTyAtAll)
import DHCore.Dep.Logical.SubActionHelp (actTyAtInstTy)
import DHCore.Dep.Logical.SubstCompose (actKindType, hasKindSubstList, hasTypeSubstList, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKind (..), LogicalRuntimeType (..), logicalToHasKind, logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..), WkOk (..), wkEAt (..), wkEntryAt (..), wkTyAt (..))
import DHCore.Dep.Logical.WkCommute (wkEAtTLam, wkEntryAtType, wkKindAtTy, wkKindAtType)
import DHCore.Dep.Logical.WkInst (skelWkOk)
import DHCore.Dep.Logical.WkTyping (logicalKindWkOk)
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..), SubstAt (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | The Kripke field of a type lambda: the body at the semantic
substitution extended by the hit of the type argument, expanded by one
beta step.
-}
tlamKripkeO ::
    forall w g'.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (tm :: TermMode) (k :: Kind) (body :: Expr) (b :: Ty) (t :: Ty) ->
    SemSub sig rt gt sl g ->
    FundIH sig rt (EType k : g) lvl body b ->
    World sig w g' gt ->
    SemHitO sig rt g' (RANom (CoRefl unitBody)) (unreflect t) (wkEntryAt w Zero (EType (actKindAt (lenEntries gt) Zero sl k))) ->
    RedAtO
        sig
        rt
        lvl
        (instTy (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) t)
        g'
        (ETApp (wkEAt w Zero (ETLam tm (actKindAt (lenEntries gt) Zero sl k) (actEAt (lenEntries gt) (Succ Zero) sl body))) t)
tlamKripkeO sig rt rsig gt g sl lvl tm k body b t ss ih wd hit = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case worldTarget gt wd of
            Is g1 -> case wkEAtTLam @Zero @tm @(actKindAt (lenEntries gt) Zero sl k) @(actEAt (lenEntries gt) (Succ Zero) sl body) w of
                Refl -> case wkActE gt (Succ Zero) sl body we of
                    Refl -> case wkActTy gt (Succ Zero) sl b we of
                        Refl ->
                            redAtExpandO
                                sig
                                rt
                                lvl
                                (instTy (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) t)
                                (ncsSingle Refl STBeta)
                                (ih g1 (SLCons (RANom (CoRefl unitBody)) (unreflect t) (wkSL w sl)) (worldHere wd) (semSubExt sig rt rsig gt g sl (EType k) wd ss hit))

-- | 'LTyTLamIdx' at an index kind @KTy a@.
fundTLamIdxO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (tm :: TermMode) (a :: Ty) (body :: Expr) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalKind sig (EType (KTy a) : g) lvl b KType ->
    FundIH sig rt (EType (KTy a) : g) lvl body b ->
    FundRes sig rt gt sl lvl (ETLam tm (KTy a) body) (TAll tm (TTm (EMatch Unmatchable)) (KTy a) b)
fundTLamIdxO sig rt rsig gt g sl lvl tm a body b wd ss kb ih =
    case actEAtTLam (lenEntries gt) Zero sl tm (KTy a) body of
        Refl -> case actTyAtAll (lenEntries gt) Zero sl tm (TTm (EMatch Unmatchable)) (KTy a) b of
            Refl -> case actKindAtTy (lenEntries gt) Zero sl a of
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
                                (NTVTypeIdx (worldNoTypeVar wd))
                                (logicalKindSubstList sig gt g sl [EType (KTy a)] b (semSubToSubOk ss) kb)
                            ) of
                            Refl ->
                                RedBoxO
                                    (Is (ETLam tm (KTy (actTyAt (lenEntries gt) Zero sl a)) (actEAt (lenEntries gt) (Succ Zero) sl body)))
                                    (BVBare (Is tm) (Is (actTyAt (lenEntries gt) Zero sl a)) (Is (actEAt (lenEntries gt) (Succ Zero) sl body)) StarRefl)
                                    ( \wd1 (Is t) dTApp -> case worldWk wd1 of
                                        Is w -> case wkEAtTLam @Zero @tm @(KTy (actTyAt (lenEntries gt) Zero sl a)) @(actEAt (lenEntries gt) (Succ Zero) sl body) w of
                                            Refl -> case wkKindAtTy @Zero @(actTyAt (lenEntries gt) Zero sl a) w of
                                                Refl -> case wkEntryAtType @Zero @(KTy (actTyAt (lenEntries gt) Zero sl a)) w of
                                                    Refl -> case dTApp of
                                                        TyTApp (TyTLam _ _ _) kt -> case skelWkOk
                                                            sig
                                                            rt
                                                            rsig
                                                            (WkLift w)
                                                            (EType (KTy (actTyAt (lenEntries gt) Zero sl a)) : gt)
                                                            (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                            (WkOkLift (worldOk wd1))
                                                            (NTVTypeIdx (worldNoTypeVar wd1))
                                                            (logicalKindSubstList sig gt g sl [EType (KTy a)] b (semSubToSubOk ss) kb) of
                                                            Refl -> case skelSubstIdxTy
                                                                sig
                                                                rt
                                                                rsig
                                                                t
                                                                (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b))
                                                                (NTVTypeIdx (worldNoTypeVar wd1))
                                                                ( logicalKindWkOk
                                                                    sig
                                                                    (WkLift w)
                                                                    (EType (KTy (actTyAt (lenEntries gt) Zero sl a)) : gt)
                                                                    (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                                    (WkOkLift (worldOk wd1))
                                                                    (logicalKindSubstList sig gt g sl [EType (KTy a)] b (semSubToSubOk ss) kb)
                                                                ) of
                                                                Refl -> tlamKripkeO sig rt rsig gt g sl L0 tm (KTy a) body b t ss ih wd1 (SemHitO (HitType (Is t) kt) LTHIdx SPType)
                                    )
                    L1 ->
                        R1AllIdx
                            (Is tm)
                            (Is (actEAt (lenEntries gt) (Succ Zero) sl body))
                            StarRefl
                            ( \wd1 (Is t) kt _ -> case worldWk wd1 of
                                Is w -> case wkEntryAtType @Zero @(KTy (actTyAt (lenEntries gt) Zero sl a)) w of
                                    Refl -> case wkKindAtTy @Zero @(actTyAt (lenEntries gt) Zero sl a) w of
                                        Refl -> tlamKripkeO sig rt rsig gt g sl L1 tm (KTy a) body b t ss ih wd1 (SemHitO (HitType (Is t) kt) LTHIdx SPType)
                            )

-- | 'LTyTLamType': a type lambda over @KType@, at Level 1.
fundTLamTypeO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (tm :: TermMode) (body :: Expr) (b :: Ty) ->
    SemSub sig rt gt sl g ->
    FundIH sig rt (EType KType : g) L1 body b ->
    FundRes sig rt gt sl L1 (ETLam tm KType body) (TAll tm (TTm (EMatch Unmatchable)) KType b)
fundTLamTypeO sig rt rsig gt g sl tm body b ss ih =
    case actEAtTLam (lenEntries gt) Zero sl tm KType body of
        Refl -> case actTyAtAll (lenEntries gt) Zero sl tm (TTm (EMatch Unmatchable)) KType b of
            Refl -> case actKindType (lenEntries gt) Zero sl of
                Refl ->
                    R1AllType
                        (Is tm)
                        (Is (actEAt (lenEntries gt) (Succ Zero) sl body))
                        StarRefl
                        ( \wd1 (Is u) ku _ -> case worldWk wd1 of
                            Is w -> case wkEntryAtType @Zero @KType w of
                                Refl -> case wkKindAtType @Zero w of
                                    Refl ->
                                        tlamKripkeO
                                            sig
                                            rt
                                            rsig
                                            gt
                                            g
                                            sl
                                            L1
                                            tm
                                            KType
                                            body
                                            b
                                            u
                                            ss
                                            ih
                                            wd1
                                            (SemHitO (HitType (Is u) (logicalToHasKind sig ku)) (LTHType (Is u) (kindedCanon u (logicalToHasKind sig ku)) ku) SPType)
                        )

-- | 'LTyTAppIdx': the function result, eliminated at the index type.
fundTAppIdxO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (f :: Expr) (t :: Ty) (tm :: TermMode) (mf :: Ty) (a :: Ty) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl (ETApp f t) (instTy b t) ->
    LogicalHasType sig g lvl f (TAll tm mf (KTy a) b) ->
    HasKind sig g t (KTy a) ->
    FundRes sig rt gt sl lvl f (TAll tm mf (KTy a) b) ->
    FundRes sig rt gt sl lvl (ETApp f t) (instTy b t)
fundTAppIdxO sig rt ws rsig gt g sl lvl f t tm mf a b wd ss der df kt rf =
    case actEAtTApp (lenEntries gt) Zero sl f t of
        Refl -> case actTyAtAll (lenEntries gt) Zero sl tm mf (KTy a) b of
            Refl -> case actKindAtTy (lenEntries gt) Zero sl a of
                Refl -> case actTyAtInstTy sig gt g Zero sl b t (semSubToSubOk ss) of
                    Refl -> case lvl of
                        L0 -> case logicalRuntimeSubstList sig gt g sl [] (TAll tm mf (KTy a) b) (semSubToSubOk ss) (logicalRegularity0 sig g f (TAll tm mf (KTy a) b) df) of
                            LLiftedResult kFun -> case kFun of
                                LKAllIdx _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVTypeIdx (worldNoTypeVar wd)) kb') of
                                    Refl -> case skelSubstIdxTy sig rt rsig (actTyAt (lenEntries gt) Zero sl t) (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVTypeIdx (worldNoTypeVar wd)) kb' of
                                        Refl ->
                                            elimRedBox
                                                sig
                                                rt
                                                gt
                                                ws
                                                wd
                                                (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                                (actEAt (lenEntries gt) Zero sl f)
                                                (actTyAt (lenEntries gt) Zero sl t)
                                                (hasTypeSubstList sig gt g sl [] (ETApp f t) (semSubToSubOk ss) (logicalToHasType sig der))
                                                rf
                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                        L1 -> case rf of
                            R1Base lrtFun r0Fun -> case lrtFun of
                                LLiftedResult kFun -> case kFun of
                                    LKAllIdx _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVTypeIdx (worldNoTypeVar wd)) kb') of
                                        Refl -> case skelSubstIdxTy sig rt rsig (actTyAt (lenEntries gt) Zero sl t) (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVTypeIdx (worldNoTypeVar wd)) kb' of
                                            Refl ->
                                                R1Base
                                                    ( LLiftedResult
                                                        ( logicalKindSubst
                                                            sig
                                                            Zero
                                                            (EType (KTy (actTyAt (lenEntries gt) Zero sl a)) : gt)
                                                            gt
                                                            (RANom (CoRefl unitBody))
                                                            (unreflect (actTyAt (lenEntries gt) Zero sl t))
                                                            (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                            ( SZ
                                                                (Is (EType (KTy (actTyAt (lenEntries gt) Zero sl a))))
                                                                (HitType (Is (actTyAt (lenEntries gt) Zero sl t)) (hasKindSubstList sig gt g sl [] t (semSubToSubOk ss) kt))
                                                            )
                                                            LTHIdx
                                                            kb'
                                                        )
                                                    )
                                                    ( elimRedBox
                                                        sig
                                                        rt
                                                        gt
                                                        ws
                                                        wd
                                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                                        (actEAt (lenEntries gt) Zero sl f)
                                                        (actTyAt (lenEntries gt) Zero sl t)
                                                        (hasTypeSubstList sig gt g sl [] (ETApp f t) (semSubToSubOk ss) (logicalToHasType sig der))
                                                        r0Fun
                                                    )
                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                            R1AllIdx (Is _) (Is body) st fn ->
                                red1Expand
                                    sig
                                    rt
                                    (instTy (actTyAt (lenEntries gt) (Succ Zero) sl b) (actTyAt (lenEntries gt) Zero sl t))
                                    (stepsTAppL st)
                                    ( fn
                                        wd
                                        (Is (actTyAt (lenEntries gt) Zero sl t))
                                        (hasKindSubstList sig gt g sl [] t (semSubToSubOk ss) kt)
                                        ( preserveNcs
                                            sig
                                            gt
                                            ws
                                            (ETApp (actEAt (lenEntries gt) Zero sl f) (actTyAt (lenEntries gt) Zero sl t))
                                            (ETApp (ETLam tm (KTy (actTyAt (lenEntries gt) Zero sl a)) body) (actTyAt (lenEntries gt) Zero sl t))
                                            (hasTypeSubstList sig gt g sl [] (ETApp f t) (semSubToSubOk ss) (logicalToHasType sig der))
                                            (stepsTAppL st)
                                        )
                                    )
                            R1Ne nv -> case forceNeVal CSNone nv of
                                NeReach n st ne -> R1Ne (NVBase (ETApp n (actTyAt (lenEntries gt) Zero sl t)) (NeTApp ne) (stepsTAppL st))

-- | 'LTyTAppType': the function result at Level 1, applied to a type of kind @KType@.
fundTAppTypeO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (f :: Expr) (t :: Ty) (tm :: TermMode) (mf :: Ty) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g L1 (ETApp f t) (instTy b t) ->
    LogicalKind sig g L0 t KType ->
    FundRes sig rt gt sl L1 f (TAll tm mf KType b) ->
    FundRes sig rt gt sl L1 (ETApp f t) (instTy b t)
fundTAppTypeO sig rt ws gt g sl f t tm mf b wd ss der kt rf =
    case actEAtTApp (lenEntries gt) Zero sl f t of
        Refl -> case actTyAtAll (lenEntries gt) Zero sl tm mf KType b of
            Refl -> case actKindType (lenEntries gt) Zero sl of
                Refl -> case actTyAtInstTy sig gt g Zero sl b t (semSubToSubOk ss) of
                    Refl -> case rf of
                        R1Base lrtFun _ -> case lrtFun of
                            LLiftedResult kFun -> case kFun of
                                LKAllIdx _ wk _ -> case wk of {}
                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                        R1AllType (Is _) (Is body) st fn ->
                            red1Expand
                                sig
                                rt
                                (instTy (actTyAt (lenEntries gt) (Succ Zero) sl b) (actTyAt (lenEntries gt) Zero sl t))
                                (stepsTAppL st)
                                ( fn
                                    wd
                                    (Is (actTyAt (lenEntries gt) Zero sl t))
                                    (logicalKindSubstList sig gt g sl [] t (semSubToSubOk ss) kt)
                                    ( preserveNcs
                                        sig
                                        gt
                                        ws
                                        (ETApp (actEAt (lenEntries gt) Zero sl f) (actTyAt (lenEntries gt) Zero sl t))
                                        (ETApp (ETLam tm KType body) (actTyAt (lenEntries gt) Zero sl t))
                                        (hasTypeSubstList sig gt g sl [] (ETApp f t) (semSubToSubOk ss) (logicalToHasType sig der))
                                        (stepsTAppL st)
                                    )
                                )
                        R1Ne nv -> case forceNeVal CSNone nv of
                            NeReach n st ne -> R1Ne (NVBase (ETApp n (actTyAt (lenEntries gt) Zero sl t)) (NeTApp ne) (stepsTAppL st))
