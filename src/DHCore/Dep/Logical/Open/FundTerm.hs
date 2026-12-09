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
    redAtToRed1O,
    arrCodRuntime,
    freshInstLower,
    fundLamO,
    fundAppO,
    fundLamRO,
    fundAppRO,
    fundLetO,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Fresh (FreshTy)
import DHCore.Dep.Lemmas (substShiftTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..), logicalKindSubst (..), logicalRegularity0 (..), tConAppAbsurd (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..), forceNeVal (..))
import DHCore.Dep.Logical.Open.Elim (elimRedArr)
import DHCore.Dep.Logical.Open.FundBase (FundIH, FundRes, logicalRuntimeSubstList, semSubExt, worldHere)
import DHCore.Dep.Logical.Open.Mono (skelWkRuntime)
import DHCore.Dep.Logical.Open.Regularity (appLamRArg)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk, wkActE, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Open.Steps (CastStack (..), ncsSingle, preserveNcs, stepsAppL)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), SkelTy (..), lenSig (..), logicalKindToValidU, skel0 (..), skelSubstIndex, skelUEnvIndep, skelUWith (..), skelUWithDropShift)
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionAlt (actTyAtFreshZero)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtLam, actEAtLamR, actEAtLet, actTyAtArr, actTyAtPi)
import DHCore.Dep.Logical.SubActionHelp (actTyAtInstTm, actTyAtLower, actTyAtRetFun)
import DHCore.Dep.Logical.SubstCompose (actKindType, hasTypeSubstList, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKind (..), LogicalRuntimeType (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), WkOk (..), wkEAt (..), wkTyAt (..))
import DHCore.Dep.Logical.WkCommute (wkEAtLam, wkEAtLamR, wkEntryAtRet, wkEntryAtTerm, wkKindAtType)
import DHCore.Dep.Logical.WkInst (skelWkOk, wkFreshTyZero, wkLowerTy)
import DHCore.Dep.Logical.WkTyping (logicalKindWkOk)
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, mkRetFun (..), retFunView)
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..), SubstAt (..))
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

-- | A result at a level, at Level 1, given the kinding of its type.
redAtToRed1O ::
    foreach (sig :: Sig) (rt :: RoleTable) (lvl :: Level) (t :: Ty) ->
    LogicalKind sig g lvl t KType ->
    RedAtO sig rt lvl t g e ->
    Red1O sig rt t g e
redAtToRed1O _ _ L0 _ k r = R1Base (LLiftedResult k) r
redAtToRed1O _ _ L1 _ _ r = r

{- | The Kripke field of 'fundLamRO': the body at the extended semantic
substitution, expanded by one beta step.
-}
lamRKripkeO ::
    forall w g' res.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) (u :: Expr) ->
    SemSub sig rt gt sl g ->
    LogicalKind sig gt L0 (actTyAt (lenEntries gt) Zero sl a) KType ->
    FundIH sig rt (ERet a : g) lvl body b ->
    World sig w g' gt ->
    HasType sig g' (EApp (wkEAt w Zero (ELamR tm vis (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body))) u) res ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a)) g' u ->
    RedAtO
        sig
        rt
        lvl
        (instTm (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) u)
        g'
        (EApp (wkEAt w Zero (ELamR tm vis (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body))) u)
lamRKripkeO sig rt rsig gt g sl lvl tm vis mp a body b u ss ka' ih wd dApp ru = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case worldTarget gt wd of
            Is g1 -> case wkEAtLamR @Zero @tm @vis @(actTyAt (lenEntries gt) Zero sl mp) @(actTyAt (lenEntries gt) Zero sl a) @(actEAt (lenEntries gt) (Succ Zero) sl body) w of
                Refl -> case wkEntryAtRet @Zero @(actTyAt (lenEntries gt) Zero sl a) w of
                    Refl -> case wkKindAtType @Zero w of
                        Refl -> case skelWkRuntime sig rt rsig w gt (actTyAt (lenEntries gt) Zero sl a) wd (LLiftedResult ka') of
                            Refl -> case wkActE gt (Succ Zero) sl body we of
                                Refl -> case wkActTy gt (Succ Zero) sl b we of
                                    Refl ->
                                        redAtExpandO
                                            sig
                                            rt
                                            lvl
                                            (instTm (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b)) u)
                                            (ncsSingle Refl SBetaR)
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
                                                    (ERet a)
                                                    wd
                                                    ss
                                                    ( SemHitO
                                                        ( HitRet
                                                            (Is u)
                                                            ( appLamRArg
                                                                sig
                                                                g1
                                                                tm
                                                                vis
                                                                (wkTyAt w Zero (actTyAt (lenEntries gt) Zero sl mp))
                                                                (wkTyAt w Zero (actTyAt (lenEntries gt) Zero sl a))
                                                                (wkEAt w (Succ Zero) (actEAt (lenEntries gt) (Succ Zero) sl body))
                                                                dApp
                                                            )
                                                        )
                                                        LTHRet
                                                        (SPRet (logicalKindWkOk sig w gt (actTyAt (lenEntries gt) Zero sl a) (worldOk wd) ka') ru)
                                                    )
                                                )
                                            )

-- | 'LTyLamR'. See Note [The open fundamental theorem] in "DHCore.Dep.Logical.Open.FundBase".
fundLamRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalKind sig g L0 a KType ->
    LogicalKind sig (ERet a : g) lvl b KType ->
    LogicalHasType sig g lvl (ELamR tm vis mp a body) (mkRetFun tm vis mp a b) ->
    FundIH sig rt (ERet a : g) lvl body b ->
    FundRes sig rt gt sl lvl (ELamR tm vis mp a body) (mkRetFun tm vis mp a b)
fundLamRO sig rt rsig gt g sl lvl tm vis mp a body b wd ss ka kb der ih =
    case actEAtLamR (lenEntries gt) Zero sl tm vis mp a body of
        Refl -> case actTyAtRetFun (lenEntries gt) Zero sl tm vis mp a b of
            Refl -> case actKindType (lenEntries gt) Zero sl of
                Refl -> case retFunView tm vis (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actTyAt (lenEntries gt) (Succ Zero) sl b) of
                    RequiredUnused fr -> case lvl of
                        L0 -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (actTyAt (lenEntries gt) (Succ Zero) sl b))) of
                            Refl ->
                                RedArrO
                                    (Is (ELamR tm vis (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body)))
                                    (AVBareLamR (Is tm) (Is vis) (Is (actTyAt (lenEntries gt) Zero sl mp)) (Is (actTyAt (lenEntries gt) Zero sl a)) (Is (actEAt (lenEntries gt) (Succ Zero) sl body)) StarRefl)
                                    ( \wd1 (Is u) dApp ru -> case worldWk wd1 of
                                        Is w -> case skelWkRuntime
                                            sig
                                            rt
                                            rsig
                                            w
                                            gt
                                            (lowerTy (actTyAt (lenEntries gt) (Succ Zero) sl b))
                                            wd1
                                            ( arrCodRuntime
                                                ( logicalRuntimeSubstList
                                                    sig
                                                    gt
                                                    g
                                                    sl
                                                    []
                                                    (mkRetFun tm vis mp a b)
                                                    (semSubToSubOk ss)
                                                    (logicalRegularity0 sig g (ELamR tm vis mp a body) (mkRetFun tm vis mp a b) der)
                                                )
                                            ) of
                                            Refl -> case freshInstLower w (actTyAt (lenEntries gt) (Succ Zero) sl b) u fr of
                                                Refl ->
                                                    lamRKripkeO
                                                        sig
                                                        rt
                                                        rsig
                                                        gt
                                                        g
                                                        sl
                                                        L0
                                                        tm
                                                        vis
                                                        mp
                                                        a
                                                        body
                                                        b
                                                        u
                                                        ss
                                                        (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                                        ih
                                                        wd1
                                                        dApp
                                                        ru
                                    )
                        L1 ->
                            R1Arr
                                (Is (ELamR tm vis (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body)))
                                (BAVLamR (Is tm) (Is vis) (Is (actTyAt (lenEntries gt) Zero sl mp)) (Is (actTyAt (lenEntries gt) Zero sl a)) (Is (actEAt (lenEntries gt) (Succ Zero) sl body)) StarRefl)
                                (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                ( \wd1 (Is u) dApp ru -> case worldWk wd1 of
                                    Is w -> case freshInstLower w (actTyAt (lenEntries gt) (Succ Zero) sl b) u fr of
                                        Refl ->
                                            lamRKripkeO
                                                sig
                                                rt
                                                rsig
                                                gt
                                                g
                                                sl
                                                L1
                                                tm
                                                vis
                                                mp
                                                a
                                                body
                                                b
                                                u
                                                ss
                                                (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                                ih
                                                wd1
                                                dApp
                                                ru
                                )
                    KeptRetained -> case lvl of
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
                                    (NTVRet (worldNoTypeVar wd))
                                    (logicalKindSubstList sig gt g sl [ERet a] b (semSubToSubOk ss) kb)
                                ) of
                                Refl ->
                                    RedArrO
                                        (Is (ELamR tm vis (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) (actEAt (lenEntries gt) (Succ Zero) sl body)))
                                        (AVBareLamR (Is tm) (Is vis) (Is (actTyAt (lenEntries gt) Zero sl mp)) (Is (actTyAt (lenEntries gt) Zero sl a)) (Is (actEAt (lenEntries gt) (Succ Zero) sl body)) StarRefl)
                                        ( \wd1 (Is u) dApp ru -> case worldWk wd1 of
                                            Is w -> case wkEntryAtRet @Zero @(actTyAt (lenEntries gt) Zero sl a) w of
                                                Refl -> case skelWkOk
                                                    sig
                                                    rt
                                                    rsig
                                                    (WkLift w)
                                                    (ERet (actTyAt (lenEntries gt) Zero sl a) : gt)
                                                    (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                    (WkOkLift (worldOk wd1))
                                                    (NTVRet (worldNoTypeVar wd1))
                                                    (logicalKindSubstList sig gt g sl [ERet a] b (semSubToSubOk ss) kb) of
                                                    Refl -> case skelSubstIndex
                                                        sig
                                                        rt
                                                        rsig
                                                        u
                                                        (wkTyAt w (Succ Zero) (actTyAt (lenEntries gt) (Succ Zero) sl b))
                                                        (NTVRet (worldNoTypeVar wd1))
                                                        ( logicalKindWkOk
                                                            sig
                                                            (WkLift w)
                                                            (ERet (actTyAt (lenEntries gt) Zero sl a) : gt)
                                                            (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                            (WkOkLift (worldOk wd1))
                                                            (logicalKindSubstList sig gt g sl [ERet a] b (semSubToSubOk ss) kb)
                                                        ) of
                                                        Refl ->
                                                            lamRKripkeO
                                                                sig
                                                                rt
                                                                rsig
                                                                gt
                                                                g
                                                                sl
                                                                L0
                                                                tm
                                                                vis
                                                                mp
                                                                a
                                                                body
                                                                b
                                                                u
                                                                ss
                                                                (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                                                ih
                                                                wd1
                                                                dApp
                                                                ru
                                        )
                        L1 ->
                            R1Pi
                                (Is tm)
                                (Is (actEAt (lenEntries gt) (Succ Zero) sl body))
                                StarRefl
                                (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                ( \wd1 (Is u) dApp ru ->
                                    lamRKripkeO
                                        sig
                                        rt
                                        rsig
                                        gt
                                        g
                                        sl
                                        L1
                                        tm
                                        vis
                                        mp
                                        a
                                        body
                                        b
                                        u
                                        ss
                                        (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka)
                                        ih
                                        wd1
                                        dApp
                                        ru
                                )

{- | A type that does not use the variable 0 has the same instance at each
term after a weakening under the binder: the lowered type, weakened.
-}
freshInstLower ::
    foreach (w :: Wk) (b :: Ty) (u :: Expr) ->
    FreshTy Zero b ->
    instTm (wkTyAt w (Succ Zero) b) u :~: wkTyAt w Zero (lowerTy b)
freshInstLower w b u fr = case lowerFresh (wkTyAt w (Succ Zero) b) (wkFreshTyZero w Zero fr) of
    Refl -> case substShiftTy Zero (termRepl u) (lowerTy (wkTyAt w (Succ Zero) b)) of
        Refl -> case wkLowerTy w Zero b of
            Refl -> Refl

-- | 'LTyAppR': the function and the argument results, eliminated.
fundAppRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (f :: Expr) (u :: Expr) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl (EApp f u) (instTm b u) ->
    LogicalHasType sig g lvl f (TPi tm vis mp a b) ->
    LogicalHasType sig g L0 u a ->
    FundRes sig rt gt sl lvl f (TPi tm vis mp a b) ->
    FundRes sig rt gt sl L0 u a ->
    FundRes sig rt gt sl lvl (EApp f u) (instTm b u)
fundAppRO sig rt ws rsig gt g sl lvl f u tm vis mp a b wd ss der df de rf ru =
    case actEAtApp (lenEntries gt) Zero sl f u of
        Refl -> case actTyAtPi (lenEntries gt) Zero sl tm vis mp a b of
            Refl -> case actTyAtInstTm (lenEntries gt) Zero sl b u of
                Refl -> case lvl of
                    L0 -> case logicalRuntimeSubstList sig gt g sl [] (TPi tm vis mp a b) (semSubToSubOk ss) (logicalRegularity0 sig g f (TPi tm vis mp a b) df) of
                        LLiftedResult kFun -> case kFun of
                            LKPi _ _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVRet (worldNoTypeVar wd)) kb') of
                                Refl -> case skelSubstIndex sig rt rsig (actEAt (lenEntries gt) Zero sl u) (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVRet (worldNoTypeVar wd)) kb' of
                                    Refl ->
                                        elimRedArr
                                            sig
                                            rt
                                            gt
                                            ws
                                            wd
                                            (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a))
                                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                            (actEAt (lenEntries gt) Zero sl f)
                                            (actEAt (lenEntries gt) Zero sl u)
                                            (hasTypeSubstList sig gt g sl [] (EApp f u) (semSubToSubOk ss) (logicalToHasType sig der))
                                            rf
                                            ru
                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                    L1 -> case rf of
                        R1Base lrtFun r0Fun -> case lrtFun of
                            LLiftedResult kFun -> case kFun of
                                LKPi _ _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVRet (worldNoTypeVar wd)) kb') of
                                    Refl -> case skelSubstIndex sig rt rsig (actEAt (lenEntries gt) Zero sl u) (actTyAt (lenEntries gt) (Succ Zero) sl b) (NTVRet (worldNoTypeVar wd)) kb' of
                                        Refl ->
                                            R1Base
                                                ( LLiftedResult
                                                    ( logicalKindSubst
                                                        sig
                                                        Zero
                                                        (ERet (actTyAt (lenEntries gt) Zero sl a) : gt)
                                                        gt
                                                        (RANom (CoRefl unitBody))
                                                        (actEAt (lenEntries gt) Zero sl u)
                                                        (actTyAt (lenEntries gt) (Succ Zero) sl b)
                                                        ( SZ
                                                            (Is (ERet (actTyAt (lenEntries gt) Zero sl a)))
                                                            (HitRet (Is (actEAt (lenEntries gt) Zero sl u)) (hasTypeSubstList sig gt g sl [] u (semSubToSubOk ss) (logicalToHasType sig de)))
                                                        )
                                                        LTHRet
                                                        kb'
                                                    )
                                                )
                                                ( elimRedArr
                                                    sig
                                                    rt
                                                    gt
                                                    ws
                                                    wd
                                                    (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a))
                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt (lenEntries gt) (Succ Zero) sl b)))
                                                    (actEAt (lenEntries gt) Zero sl f)
                                                    (actEAt (lenEntries gt) Zero sl u)
                                                    (hasTypeSubstList sig gt g sl [] (EApp f u) (semSubToSubOk ss) (logicalToHasType sig der))
                                                    r0Fun
                                                    ru
                                                )
                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                        R1Pi (Is _) (Is body) st _ fn ->
                            red1Expand
                                sig
                                rt
                                (instTm (actTyAt (lenEntries gt) (Succ Zero) sl b) (actEAt (lenEntries gt) Zero sl u))
                                (stepsAppL st)
                                ( fn
                                    wd
                                    (Is (actEAt (lenEntries gt) Zero sl u))
                                    ( preserveNcs
                                        sig
                                        gt
                                        ws
                                        (EApp (actEAt (lenEntries gt) Zero sl f) (actEAt (lenEntries gt) Zero sl u))
                                        (EApp (ELamR tm vis (actTyAt (lenEntries gt) Zero sl mp) (actTyAt (lenEntries gt) Zero sl a) body) (actEAt (lenEntries gt) Zero sl u))
                                        (hasTypeSubstList sig gt g sl [] (EApp f u) (semSubToSubOk ss) (logicalToHasType sig der))
                                        (stepsAppL st)
                                    )
                                    ru
                                )
                        R1Ne nv -> case forceNeVal CSNone nv of
                            NeReach n st ne -> R1Ne (NVBase (EApp n (actEAt (lenEntries gt) Zero sl u)) (NeApp ne) (stepsAppL st))

-- | 'LTyLet': the body at the semantic substitution extended by the bound term, expanded by the let step.
fundLetO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl1 :: Level) (lvl :: Level) (mp :: Ty) (a :: Ty) (e :: Expr) (body :: Expr) (r :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalKind sig g lvl1 a KType ->
    LogicalHasType sig g lvl1 e a ->
    FreshTy Zero r ->
    FundRes sig rt gt sl lvl1 e a ->
    FundIH sig rt (ETerm a : g) lvl body r ->
    FundRes sig rt gt sl lvl (ELet mp a e body) (lowerTy r)
fundLetO sig rt gt g sl lvl1 lvl mp a e body r wd ss ka de fr re ih =
    case actEAtLet (lenEntries gt) Zero sl mp a e body of
        Refl -> case actTyAtLower (lenEntries gt) Zero sl r of
            Refl -> case actKindType (lenEntries gt) Zero sl of
                Refl -> case lowerFresh (actTyAt (lenEntries gt) (Succ Zero) sl r) (actTyAtFreshZero (lenEntries gt) Zero sl r fr) of
                    Refl -> case substShiftTy Zero (termRepl (actEAt (lenEntries gt) Zero sl e)) (lowerTy (actTyAt (lenEntries gt) (Succ Zero) sl r)) of
                        Refl ->
                            redAtExpandO
                                sig
                                rt
                                lvl
                                (lowerTy (actTyAt (lenEntries gt) (Succ Zero) sl r))
                                (ncsSingle Refl SLet)
                                ( ih
                                    gt
                                    (SLCons (RANom (CoRefl unitBody)) (actEAt (lenEntries gt) Zero sl e) sl)
                                    wd
                                    ( SSCons
                                        ss
                                        ( SemHitO
                                            (HitTerm (Is (actEAt (lenEntries gt) Zero sl e)) (hasTypeSubstList sig gt g sl [] e (semSubToSubOk ss) (logicalToHasType sig de)))
                                            LTHTerm
                                            (SPTerm (redAtToRed1O sig rt lvl1 (actTyAt (lenEntries gt) Zero sl a) (logicalKindSubstList sig gt g sl [] a (semSubToSubOk ss) ka) re))
                                        )
                                    )
                                )
