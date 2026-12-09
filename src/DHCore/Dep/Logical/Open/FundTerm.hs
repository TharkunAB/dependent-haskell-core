{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The cases of the open fundamental theorem for the term binders and
their eliminators (step 13b-3e). See Note [The open fundamental theorem]
in "DHCore.Dep.Logical.Open.FundBase".
-}
module DHCore.Dep.Logical.Open.FundTerm (
    redAtExpandO,
    arrCodRuntime,
    fundLamO,
    fundAppO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Fresh (FreshTy)
import DHCore.Dep.Lemmas (substShiftTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..), logicalRegularity0 (..), tConAppAbsurd (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..), forceNeVal (..))
import DHCore.Dep.Logical.Open.Elim (elimRedArr)
import DHCore.Dep.Logical.Open.FundBase (FundIH, logicalRuntimeSubstList, semSubExt, worldHere)
import DHCore.Dep.Logical.Open.Mono (skelWkRuntime)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk, wkActE, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Open.Steps (CastStack (..), ncsSingle, preserveNcs, stepsAppL)
import DHCore.Dep.Logical.Skeleton (SkelTy (..), lenSig (..), skel0 (..), skelUWithDropShift)
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionAlt (actTyAtFreshZero)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtLam, actTyAtArr)
import DHCore.Dep.Logical.SubActionHelp (actTyAtLower)
import DHCore.Dep.Logical.SubstCompose (actKindType, hasTypeSubstList, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKind (..), LogicalRuntimeType (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), wkEAt (..), wkTyAt (..))
import DHCore.Dep.Logical.WkCommute (wkEAtLam, wkEntryAtTerm, wkKindAtType)
import DHCore.Dep.Logical.WkInst (wkFreshTyZero, wkLowerTy)
import DHCore.Dep.Logical.WkTyping (logicalKindWkOk)
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | 'red0Expand' and 'red1Expand' at a level.
redAtExpandO ::
    foreach (sig :: Sig) (rt :: RoleTable) (lvl :: Level) (t :: Ty) ->
    NonCastSteps sig g e1 e2 ->
    RedAtO sig rt lvl t g e2 ->
    RedAtO sig rt lvl t g e1
redAtExpandO sig rt L0 t s r = red0Expand sig rt (skel0 sig rt t) s r
redAtExpandO sig rt L1 t s r = red1Expand sig rt t s r

-- | The codomain of a function type of Level 0 is a runtime type.
arrCodRuntime :: LogicalRuntimeType sig g L0 (TArr tm mf mp a b) -> LogicalRuntimeType sig g L0 b
arrCodRuntime (LLiftedResult k) = case k of
    LKArr _ _ _ kb -> LLiftedResult kb
    LKArrPrim _ _ _ -> LPrimitiveResult
    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl

{- | The Kripke field of 'fundLamO': the body at the extended semantic
substitution, expanded by one beta step.
-}
lamKripkeO ::
    forall w g' res.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (tm :: TermMode) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) (u :: Expr) ->
    SemSub sig rt gt sl g ->
    LogicalKind sig gt L0 (actTyAt (lenEntries gt) Zero sl a) KType ->
    FreshTy Zero b ->
    FundIH sig rt (ETerm a : g) lvl body b ->
    World sig w g' gt ->
    HasType sig g' (EApp (wkEAt w Zero (ELam tm (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body))) u) res ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a)) g' u ->
    RedAtO
        sig
        rt
        lvl
        (wkTyAt w Zero (lowerTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
        g'
        (EApp (wkEAt w Zero (ELam tm (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body))) u)
lamKripkeO sig rt rsig gt g sl lvl tm mp a body b u ss ka' fr ih wd dApp ru = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case worldTarget gt wd of
            Is g1 -> case wkEAtLam @Zero @tm @(actTyAt (lenEntries gt) Zero sl mp) @(actTyAt (lenEntries gt) Zero sl a) @(actEAt (lenEntries gt) (Succ Zero) sl body) w of
                Refl -> case dApp of
                    TyAppR dLam _ -> case dLam of {}
                    TyApp (TyLam _ _ _ _) du ->
                        case wkEntryAtTerm @Zero @(actTyAt (lenEntries gt) Zero sl a) w of
                            Refl -> case wkKindAtType @Zero w of
                                Refl -> case skelWkRuntime sig rt rsig w gt (actTyAt (lenEntries gt) Zero sl a) wd (LLiftedResult ka') of
                                    Refl -> case wkActE gt (Succ Zero) sl body we of
                                        Refl -> case wkActTy gt (Succ Zero) sl b we of
                                            Refl -> case lowerFresh (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) (wkFreshTyZero w Zero (actTyAtFreshZero (lenEntries gt) Zero sl b fr)) of
                                                Refl -> case substShiftTy Zero (termRepl u) (lowerTy (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b))) of
                                                    Refl -> case wkLowerTy w Zero (actTyAt (lenEntries gt) (Succ Zero) sl b) of
                                                        Refl ->
                                                            redAtExpandO
                                                                sig
                                                                rt
                                                                lvl
                                                                (lowerTy (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                                                (ncsSingle Refl SBeta)
                                                                ( ih
                                                                    g1
                                                                    (SLCons (RANom (CoRefl unitBody)) u (wkSL w sl))
                                                                    (worldHere wd)
                                                                    ( semSubExt
                                                                        sig
                                                                        rt
                                                                        rsig
                                                                        gt
                                                                        g
                                                                        sl
                                                                        (ETerm a)
                                                                        wd
                                                                        ss
                                                                        ( SemHitO
                                                                            (HitTerm (Is u) du)
                                                                            LTHTerm
                                                                            (SPTerm (R1Base (LLiftedResult (logicalKindWkOk sig w gt (actTyAt (lenEntries gt) Zero sl a) (worldOk wd) ka')) ru))
                                                                        )
                                                                    )
                                                                )

-- | 'LTyLam'. See Note [The open fundamental theorem] in "DHCore.Dep.Logical.Open.FundBase".
fundLamO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (tm :: TermMode) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) ->
    SemSub sig rt gt sl g ->
    LogicalKind sig g L0 a KType ->
    FreshTy Zero b ->
    LogicalHasType sig g lvl (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b)) ->
    FundIH sig rt (ETerm a : g) lvl body b ->
    RedAtO sig rt lvl (actTyAt (lenEntries gt) Zero sl (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))) gt (actEAt (lenEntries gt) Zero sl (ELam tm mp a body))
fundLamO sig rt rsig gt g sl lvl tm mp a body b ss ka fr der ih =
    case actEAtLam (lenEntries gt) Zero sl tm mp a body of
        Refl -> case actTyAtArr (lenEntries gt) Zero sl tm (TTm (EMatch Unmatchable)) mp a (lowerTy b) of
            Refl -> case actTyAtLower (lenEntries gt) Zero sl b of
                Refl -> case actKindType (lenEntries gt) Zero sl of
                    Refl -> case lvl of
                        L0 -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (actTyAt (lenEntries gt) (Succ Zero) sl b))) of
                            Refl ->
                                RedArrO
                                    (Is (ELam tm (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body)))
                                    (AVBareLam (Is tm) (Is (actTyAt (lenEntries gt) Zero sl mp)) (Is (actTyAt (lenEntries gt) Zero sl a)) (Is (actEAt (lenEntries gt) (Succ Zero) sl body)) StarRefl)
                                    ( \wd (Is u) dApp ru -> case worldWk wd of
                                        Is w -> case skelWkRuntime
                                            sig
                                            rt
                                            rsig
                                            w
                                            gt
                                            (lowerTy (actTyAt (lenEntries gt) (Succ Zero) sl b))
                                            wd
                                            ( arrCodRuntime
                                                ( logicalRuntimeSubstList
                                                    sig
                                                    gt
                                                    g
                                                    sl
                                                    []
                                                    (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))
                                                    (semSubToSubOk ss)
                                                    (logicalRegularity0 sig g (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b)) der)
                                                )
                                            ) of
                                            Refl ->
                                                lamKripkeO
                                                    sig
                                                    rt
                                                    rsig
                                                    gt
                                                    g
                                                    sl
                                                    L0
                                                    tm
                                                    mp
                                                    a
                                                    body
                                                    b
                                                    u
                                                    ss
                                                    (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                                    fr
                                                    ih
                                                    wd
                                                    dApp
                                                    ru
                                    )
                        L1 ->
                            R1Arr
                                (Is (ELam tm (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body)))
                                (BAVLam (Is tm) (Is (actTyAt (lenEntries gt) Zero sl mp)) (Is (actTyAt (lenEntries gt) Zero sl a)) (Is (actEAt (lenEntries gt) (Succ Zero) sl body)) StarRefl)
                                (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                ( \wd (Is u) dApp ru ->
                                    lamKripkeO
                                        sig
                                        rt
                                        rsig
                                        gt
                                        g
                                        sl
                                        L1
                                        tm
                                        mp
                                        a
                                        body
                                        b
                                        u
                                        ss
                                        (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                        fr
                                        ih
                                        wd
                                        dApp
                                        ru
                                )

-- | 'LTyApp': the function and the argument results, eliminated.
fundAppO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (f :: Expr) (u :: Expr) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl (EApp f u) b ->
    RedAtO sig rt lvl (actTyAt (lenEntries gt) Zero sl (TArr tm mf mp a b)) gt (actEAt (lenEntries gt) Zero sl f) ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a)) gt (actEAt (lenEntries gt) Zero sl u) ->
    RedAtO sig rt lvl (actTyAt (lenEntries gt) Zero sl b) gt (actEAt (lenEntries gt) Zero sl (EApp f u))
fundAppO sig rt ws gt g sl lvl f u tm mf mp a b wd ss der rf ru =
    case actEAtApp (lenEntries gt) Zero sl f u of
        Refl -> case actTyAtArr (lenEntries gt) Zero sl tm mf mp a b of
            Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (actTyAt (lenEntries gt) Zero sl b)) of
                Refl -> case lvl of
                    L0 ->
                        elimRedArr
                            sig
                            rt
                            gt
                            ws
                            wd
                            (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a))
                            (skel0 sig rt (actTyAt (lenEntries gt) Zero sl b))
                            (actEAt (lenEntries gt) Zero sl f)
                            (actEAt (lenEntries gt) Zero sl u)
                            (hasTypeSubstList sig gt g sl [] (EApp f u) (semSubToSubOk ss) (logicalToHasType sig der))
                            rf
                            ru
                    L1 -> case rf of
                        R1Base lrtFun r0Fun ->
                            R1Base
                                (arrCodRuntime lrtFun)
                                ( elimRedArr
                                    sig
                                    rt
                                    gt
                                    ws
                                    wd
                                    (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a))
                                    (skel0 sig rt (actTyAt (lenEntries gt) Zero sl b))
                                    (actEAt (lenEntries gt) Zero sl f)
                                    (actEAt (lenEntries gt) Zero sl u)
                                    (hasTypeSubstList sig gt g sl [] (EApp f u) (semSubToSubOk ss) (logicalToHasType sig der))
                                    r0Fun
                                    ru
                                )
                        R1Arr (Is lam) bav _ fn ->
                            let stepsL = case bav of
                                    BAVLam _ _ _ _ st -> stepsAppL st
                                    BAVLamR _ _ _ _ _ st -> stepsAppL st
                             in red1Expand
                                    sig
                                    rt
                                    (actTyAt (lenEntries gt) Zero sl b)
                                    stepsL
                                    ( fn
                                        wd
                                        (Is (actEAt (lenEntries gt) Zero sl u))
                                        ( preserveNcs
                                            sig
                                            gt
                                            ws
                                            (EApp (actEAt (lenEntries gt) Zero sl f) (actEAt (lenEntries gt) Zero sl u))
                                            (EApp lam (actEAt (lenEntries gt) Zero sl u))
                                            (hasTypeSubstList sig gt g sl [] (EApp f u) (semSubToSubOk ss) (logicalToHasType sig der))
                                            stepsL
                                        )
                                        ru
                                    )
                        R1Ne nv -> case forceNeVal CSNone nv of
                            NeReach n st ne -> R1Ne (NVBase (EApp n (actEAt (lenEntries gt) Zero sl u)) (NeApp ne) (stepsAppL st))
