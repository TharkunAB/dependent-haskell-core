{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The open fundamental theorem of Slice 13b-3 (step 13b-3e): the
dispatcher 'fundamentalO' and the functions on the list judgments that
are mutually recursive with it, and weak head normalization
('logicalWhnf'). See Note [The open fundamental theorem] in
"DHCore.Dep.Logical.Open.FundBase" and Note [Open weak head
normalization].
-}
module DHCore.Dep.Logical.Open.Fundamental (
    fundamentalO,
    fundAltsO,
    fundAltsRO,
    fundSlotsO,
    fundLitsO,
    logicalWhnf,
    logicalWhnfClosed,
) where

import DHCore.Dep.Context
import DHCore.Dep.Logical.FixDataFundOpen (BranchOpenIH (..), fixDataFundOpen)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), DataPremises (..), ihContext (..), positionCount (..))
import DHCore.Dep.Logical.FixNat (arrDomKind, arrsTy (..), lamsLen (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.FixNatSyntax (retSuccCtx (..), retZeroCtx (..))
import DHCore.Dep.Logical.NbE (SubList (..), isLevel, lenEntries (..))
import DHCore.Dep.Logical.Neutral (Whnf)
import DHCore.Dep.Logical.Open.Elim (reify0, reify1)
import DHCore.Dep.Logical.Open.FixNatFund (fixNatFundO)
import DHCore.Dep.Logical.Open.FixNatRFund (fixNatFundRO)
import DHCore.Dep.Logical.Open.FundBase (AltsIH (..), AltsRIH (..), FundRes, LitIH (..), SlotsIH (..))
import DHCore.Dep.Logical.Open.FundCase (fundCaseLitO, fundCaseMatchO)
import DHCore.Dep.Logical.Open.FundCoer (fundCastO, fundCastRO, fundCoAppO, fundCoAppRO, fundCoLamO, fundCoLamRO)
import DHCore.Dep.Logical.Open.FundData (fundCaseO, fundCaseRO, fundConO)
import DHCore.Dep.Logical.Open.FundLeaf
import DHCore.Dep.Logical.Open.FundTerm (
    arrCodRuntime,
    fundAppO,
    fundAppRO,
    fundLamO,
    fundLamRO,
    fundLetO,
 )
import DHCore.Dep.Logical.Open.FundType (fundTAppIdxO, fundTAppTypeO, fundTLamIdxO, fundTLamTypeO)
import DHCore.Dep.Logical.Open.Relation (World (..), worldId)
import DHCore.Dep.Logical.Open.SemSub (SemSub (..), semSubId)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubstIdList (IdFixes (..), idSL (..))
import DHCore.Dep.Logical.Typing (
    FieldKinds,
    Level (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalBranch (..),
    LogicalHasType (..),
    LogicalKind (..),
    LogicalLitBranches (..),
    LogicalRuntimeType (..),
    LogicalSlotsOk (..),
    LogicalWfCtx (..),
    LogicalWfSig (..),
    logicalToHasType,
 )
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The open fundamental theorem. See Note [The open fundamental theorem] in "DHCore.Dep.Logical.Open.FundBase".
fundamentalO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl e a ->
    FundRes sig rt gt sl lvl e a
fundamentalO sig rt _ _ (MkLeastRoles rsig _) gt g sl lvl (EVar x) a wd ss (LTyVar l lrt) =
    fundVarO sig rt rsig gt g sl lvl x a wd ss l lrt
fundamentalO sig rt _ _ _ gt g sl L0 (EVar x) _ _ ss (LTyVarR l _) = fundVarRO sig rt gt g sl x ss l
fundamentalO sig rt _ _ _ gt g sl L0 (EVar x) _ _ ss (LTyVarTR l _) = fundVarTRO sig rt gt g sl x ss l
fundamentalO sig rt _ _ _ gt _ sl L0 (EMatch m) _ _ _ LTyMatch = fundMatchO sig rt gt sl m
fundamentalO sig rt _ _ _ gt _ sl L0 EMultOne _ _ _ LTyMultOne = fundMultOneO sig rt gt sl
fundamentalO sig rt _ _ _ gt _ sl L0 EMultMany _ _ _ LTyMultMany = fundMultManyO sig rt gt sl
fundamentalO sig rt _ _ _ gt _ sl L0 (EMultMul p q) _ _ _ (LTyMultMul _ _) = fundMultMulO sig rt gt sl p q
fundamentalO sig rt _ _ _ gt _ sl L0 (ELit l) _ _ _ LTyLit = fundLitO sig rt gt sl l
fundamentalO sig rt ws ls lr gt g sl L1 e a wd ss (LTy0To1 d0) =
    fund0To1O sig rt gt g sl e a ss d0 (fundamentalO sig rt ws ls lr gt g sl L0 e a wd ss d0)
fundamentalO sig rt ws _ lr gt g sl _ (EAbsurd r co) _ wd ss der@(LTyAbsurd _ _ _) =
    fundAbsurdO sig rt ws lr gt g sl r co wd ss der
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (ELam tm mp a body) _ _ ss der@(LTyLam _ ka de fr) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
        Is b ->
            fundLamO sig rt rsig gt g sl lvl tm mp a body b ss ka fr der (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (ETerm a : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr gt g sl lvl (EApp f u) b wd ss der@(LTyApp df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp a _) ->
            fundAppO
                sig
                rt
                ws
                gt
                g
                sl
                lvl
                f
                u
                tm
                mf
                mp
                a
                b
                wd
                ss
                der
                (fundamentalO sig rt ws ls lr gt g sl lvl f (TArr tm mf mp a b) wd ss df)
                (fundamentalO sig rt ws ls lr gt g sl L0 u a wd ss de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (ELamR tm vis mp a body) _ wd ss der@(LTyLamR _ ka kb de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b ->
            fundLamRO sig rt rsig gt g sl lvl tm vis mp a body b wd ss ka kb der (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (ERet a : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (EApp f u) _ wd ss der@(LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) ->
            fundAppRO
                sig
                rt
                ws
                rsig
                gt
                g
                sl
                lvl
                f
                u
                tm
                vis
                mp
                a
                b
                wd
                ss
                der
                df
                de
                (fundamentalO sig rt ws ls lr gt g sl lvl f (TPi tm vis mp a b) wd ss df)
                (fundamentalO sig rt ws ls lr gt g sl L0 u a wd ss de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (ETLam tm k body) _ wd ss (LTyTLamIdx lwik kb de) = case k of
    KType -> case lwik of {}
    KUnboxed _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
    KTy a -> case typeOfD sig (EType (KTy a) : g) body (logicalToHasType sig de) of
        Is b -> fundTLamIdxO sig rt rsig gt g sl lvl tm a body b wd ss kb (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (EType (KTy a) : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (ETApp e0 t) _ wd ss der@(LTyTAppIdx de kt) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is (TAll tm mf (KTy a) b) -> fundTAppIdxO sig rt ws rsig gt g sl lvl e0 t tm mf a b wd ss der de kt (fundamentalO sig rt ws ls lr gt g sl lvl e0 (TAll tm mf (KTy a) b) wd ss de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl L1 (ETLam tm _ body) _ wd ss (LTyTLamType _ de) =
    case typeOfD sig (EType KType : g) body (logicalToHasType sig de) of
        Is b -> fundTLamTypeO sig rt rsig gt g sl tm body b ss (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (EType KType : g) sl1 L1 body b wd1 ss1 de)
fundamentalO sig rt ws ls lr gt g sl L1 (ETApp e0 t) _ wd ss der@(LTyTAppType de kt) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is (TAll tm mf KType b) -> fundTAppTypeO sig rt ws gt g sl e0 t tm mf b wd ss der kt (fundamentalO sig rt ws ls lr gt g sl L1 e0 (TAll tm mf KType b) wd ss de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (ECoLam t1 t2 body) _ wd ss (LTyCoLam _ _ kb de) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> fundCoLamO sig rt rsig gt g sl lvl t1 t2 body b wd ss kb (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (ECoer t1 t2 : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (ECoLamR t1 t2 body) _ wd ss (LTyCoLamR _ _ kb de) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> fundCoLamRO sig rt rsig gt g sl lvl t1 t2 body b wd ss kb (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (ECoerR t1 t2 : g) sl1 lvl body b wd1 ss1 de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (ECoApp f co) _ wd ss der@(LTyCoApp df hco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr t1 t2 b) -> fundCoAppO sig rt ws rsig gt g sl lvl f co t1 t2 b wd ss der df hco (fundamentalO sig rt ws ls lr gt g sl lvl f (TCoArr t1 t2 b) wd ss df)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl lvl (ECoAppR f rco) _ wd ss der@(LTyCoAppR df hrco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> fundCoAppRO sig rt ws rsig gt g sl lvl f rco t1 t2 b wd ss der df hrco (fundamentalO sig rt ws ls lr gt g sl lvl f (TCoArrR t1 t2 b) wd ss df)
fundamentalO sig rt ws ls lr gt g sl L0 (ECast e0 co) a wd ss der@(LTyCastPrim de hco) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> fundCastO sig rt ws ls lr gt g sl e0 co te a wd ss der de hco LKPrim (fundamentalO sig rt ws ls lr gt g sl L0 e0 te wd ss de)
fundamentalO sig rt ws ls lr gt g sl L0 (ECast e0 co) a wd ss der@(LTyCast de hco kt2) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> fundCastO sig rt ws ls lr gt g sl e0 co te a wd ss der de hco kt2 (fundamentalO sig rt ws ls lr gt g sl L0 e0 te wd ss de)
fundamentalO sig rt ws ls lr gt g sl L0 (ECastR e0 rco) a wd ss der@(LTyCastRPrim de hrco) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> fundCastRO sig rt ws ls lr gt g sl e0 rco te a wd ss der de hrco LKPrim (fundamentalO sig rt ws ls lr gt g sl L0 e0 te wd ss de)
fundamentalO sig rt ws ls lr gt g sl L0 (ECastR e0 rco) a wd ss der@(LTyCastR de hrco kt2) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> fundCastRO sig rt ws ls lr gt g sl e0 rco te a wd ss der de hrco kt2 (fundamentalO sig rt ws ls lr gt g sl L0 e0 te wd ss de)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl L0 (ECon d j ts _ xs kos es) _ wd ss der@(LTyCon ld lcon lka slots) =
    fundConO sig rt ws ls rsig gt g sl d j ts xs kos es wd ss ld lcon lka der (fundSlotsO sig rt ws ls lr gt g sl es wd ss slots)
fundamentalO sig rt ws ls lr gt g sl lvl (ECaseMatch e0 _ m u) r wd ss (LTyCaseMatch de _ dm du) =
    fundCaseMatchO
        sig
        rt
        gt
        sl
        lvl
        e0
        r
        m
        u
        (fundamentalO sig rt ws ls lr gt g sl L0 e0 TMatchability wd ss de)
        (fundamentalO sig rt ws ls lr gt g sl lvl m r wd ss dm)
        (fundamentalO sig rt ws ls lr gt g sl lvl u r wd ss du)
fundamentalO sig rt ws ls lr gt g sl lvl (ECaseLit e0 _ ks arms def) r wd ss (LTyCaseLit de _ _ lbs ddef) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is (TPrim p) ->
            fundCaseLitO
                sig
                rt
                ws
                gt
                g
                sl
                lvl
                p
                e0
                r
                ks
                arms
                def
                wd
                ss
                de
                (fundamentalO sig rt ws ls lr gt g sl L0 e0 (TPrim p) wd ss de)
                (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (ETerm (TPrim p) : g) sl1 lvl def (shiftTy Zero r) wd1 ss1 ddef)
                (\gt1 sl1 wd1 ss1 -> fundLitsO sig rt ws ls lr gt1 (ETerm (TPrim p) : g) sl1 lvl arms wd1 ss1 lbs)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl L0 (ECase q e0 r alts) _ wd ss (LTyCase _ de ld lka _ lalts) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te ->
            fundCaseO sig rt ws ls rsig gt g sl q e0 r alts wd ss de ld lka (fundamentalO sig rt ws ls lr gt g sl L0 e0 te wd ss de) (fundAltsO sig rt ws ls lr gt g sl alts wd ss lalts)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl L0 (ECaseR q i e0 co r alts) _ wd ss der@(LTyCaseR _ de _ hco ld lka _ lalts) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te ->
            fundCaseRO sig rt ws ls rsig gt g sl q i e0 co r alts wd ss der de hco ld lka (fundamentalO sig rt ws ls lr gt g sl L0 e0 te wd ss de) (fundAltsRO sig rt ws ls lr gt g sl alts wd ss lalts)
fundamentalO sig rt ws ls lr gt g sl lvl (ELet mp a e0 body) _ wd ss (LTyLet _ ka de db fr _) =
    case isLevel ka of
        Is lvl1 -> case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
            Is r ->
                fundLetO
                    sig
                    rt
                    gt
                    g
                    sl
                    lvl1
                    lvl
                    mp
                    a
                    e0
                    body
                    r
                    wd
                    ss
                    ka
                    de
                    fr
                    (fundamentalO sig rt ws ls lr gt g sl lvl1 e0 a wd ss de)
                    (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (ETerm a : g) sl1 lvl body r wd1 ss1 db)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl L0 (EFix _ _) _ _ ss (LTyFixData (Is d) (Is ks) (Is ts) (Is cbs) (Is b) (Is a) (Is dom) (Is tm) (Is mp) (Is q) (Is r) (Is alts) (Is tmA) (Is mfA) (Is mpA) ld df kf lka shape branches) =
    fixDataFundOpen
        sig
        rt
        d
        ks
        ts
        cbs
        b
        gt
        g
        sl
        a
        dom
        tm
        mp
        q
        r
        alts
        tmA
        mfA
        mpA
        ws
        ls
        rsig
        ld
        lka
        (LLiftedResult (arrDomKind (LLiftedResult kf)))
        (arrCodRuntime (LLiftedResult kf))
        ss
        shape
        df
        (openStructuralPremises sig rt ws ls lr (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : g)) (lamsLen (Succ Zero) cbs) (arrsTy cbs b) b alts branches)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl L0 (EFix _ _) _ wd ss (LTyFixNatR (Is d) (Is m) (Is a) (Is tm) (Is vis) (Is mp) (Is cbs) (Is rB) (Is q) (Is i) (Is co) (Is r) (Is z) (Is tm2) (Is vis2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is visA) (Is mpA) lNat dF kF dz ds) =
    fixNatFundRO
        sig
        rt
        ws
        rsig
        d
        m
        lNat
        gt
        g
        sl
        a
        tm
        vis
        mp
        cbs
        rB
        q
        i
        co
        r
        z
        tm2
        vis2
        mp2
        a2
        s
        tmA
        visA
        mpA
        wd
        ss
        dF
        kF
        (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (retZeroCtx d cbs i g) sl1 L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) wd1 ss1 dz)
        (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (retSuccCtx d cbs i rB g) sl1 L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) wd1 ss1 ds)
fundamentalO sig rt ws ls lr@(MkLeastRoles rsig _) gt g sl L0 (EFix _ _) _ _ ss (LTyFixNat (Is d) (Is m) (Is a) (Is tm) (Is mp) (Is cbs) (Is rB) (Is q) (Is r) (Is z) (Is tm2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is mfA) (Is mpA) lNat dF kF dz ds) =
    fixNatFundO
        sig
        rt
        ws
        rsig
        d
        m
        lNat
        gt
        g
        sl
        a
        tm
        mp
        cbs
        rB
        q
        r
        z
        tm2
        mp2
        a2
        s
        tmA
        mfA
        mpA
        ss
        dF
        kF
        (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) sl1 L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) wd1 ss1 dz)
        (\gt1 sl1 wd1 ss1 -> fundamentalO sig rt ws ls lr gt1 (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) sl1 L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) wd1 ss1 ds)

-- | The alternatives of 'LTyCase' with their results.
fundAltsO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (alts :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalAltsOk sig g q alts cs ts r ->
    AltsIH sig rt gt sl g q alts cs ts r
fundAltsO _ _ _ _ _ _ _ _ [] _ _ LAltsNil = AIHNil
fundAltsO sig rt ws ls lr gt g sl (alt : alts) wd ss (LAltsCons sm da rest) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> AIHCons sm da (fundamentalO sig rt ws ls lr gt g sl L0 alt ta wd ss da) (fundAltsO sig rt ws ls lr gt g sl alts wd ss rest)

-- | The alternatives of 'LTyCaseR' with their results.
fundAltsRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (alts :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    AltsRIH sig rt gt sl g q alts cs ts i d j r
fundAltsRO _ _ _ _ _ _ _ _ [] _ _ LAltsRNil = ARIHNil
fundAltsRO sig rt ws ls lr gt g sl (alt : alts) wd ss (LAltsRCons fo fm da rest) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> ARIHCons fo fm da (fundamentalO sig rt ws ls lr gt g sl L0 alt ta wd ss da) (fundAltsRO sig rt ws ls lr gt g sl alts wd ss rest)

-- | The slots of 'LTyCon' with the results of the fields.
fundSlotsO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (es :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalSlotsOk sig g slots xs kos es env ->
    SlotsIH sig rt gt sl g slots xs kos es env
fundSlotsO _ _ _ _ _ _ _ _ [] _ _ LSlotsNil = SIHNil
fundSlotsO sig rt ws ls lr gt g sl es wd ss (LSlotsExIdx kx rest) =
    SIHExIdx kx (fundSlotsO sig rt ws ls lr gt g sl es wd ss rest)
fundSlotsO sig rt ws ls lr gt g sl es wd ss (LSlotsEq kco rest) =
    SIHEq kco (fundSlotsO sig rt ws ls lr gt g sl es wd ss rest)
fundSlotsO sig rt ws ls lr gt g sl es wd ss (LSlotsEqR kco rest) =
    SIHEqR kco (fundSlotsO sig rt ws ls lr gt g sl es wd ss rest)
fundSlotsO sig rt ws ls lr gt g sl (e : es) wd ss (LSlotsPrim de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> SIHPrim de (fundamentalO sig rt ws ls lr gt g sl L0 e te wd ss de) (fundSlotsO sig rt ws ls lr gt g sl es wd ss rest)
fundSlotsO sig rt ws ls lr gt g sl (e : es) wd ss (LSlotsField de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> SIHField de (fundamentalO sig rt ws ls lr gt g sl L0 e te wd ss de) (fundSlotsO sig rt ws ls lr gt g sl es wd ss rest)

-- | The literal branches of 'LTyCaseLit' with their results.
fundLitsO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (es :: List Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalLitBranches sig g lvl ks es t ->
    LitIH sig rt gt sl g lvl ks es t
fundLitsO _ _ _ _ _ _ _ _ _ [] _ _ LLBNil = LIHNil
fundLitsO sig rt ws ls lr gt g sl lvl (e : es) wd ss (LLBCons de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> LIHCons de (fundamentalO sig rt ws ls lr gt g sl lvl e te wd ss de) (fundLitsO sig rt ws ls lr gt g sl lvl es wd ss rest)

{- Note [Open weak head normalization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'logicalWhnf' gives a weak head normal form for each well-typed term at
a context without coercion variables. It applies 'fundamentalO' at the
identity semantic substitution ('semSubId'). It then rewrites the result
with the two identity equations of the action, and reifies it ('reify0'
at 'L0', 'reify1' at 'L1').

The identity equations and 'IdFixes' are hypotheses. Follow-up 13b-4b
proves them from the sortedness of the kernel judgments. At the empty
context they hold by computation, so 'logicalWhnfClosed' needs no
hypotheses.

The premises 'NoTypeVarCtx', 'LogicalWfCtx' and 'NoCoer' make the
identity world. A context that binds a coercion variable is outside the
theorem, as in the thesis.
-}

-- | A weak head normal form for each well-typed term. See Note [Open weak head normalization].
logicalWhnf ::
    foreach (sig :: Sig) (g :: List Entry) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    NoTypeVarCtx g ->
    LogicalWfCtx sig g ->
    NoCoer g ->
    IdFixes g ->
    actEAt (lenEntries g) Zero (idSL g) e :~: e ->
    actTyAt (lenEntries g) Zero (idSL g) a :~: a ->
    LogicalHasType sig g lvl e a ->
    Whnf sig g e
logicalWhnf sig g lvl e a (MkLogicalWfSig rt ws ls lr@(MkLeastRoles rsig _)) ntv wf nc ifs eqE eqA der =
    case eqE of
        Refl -> case eqA of
            Refl -> case lvl of
                L0 ->
                    reify0
                        sig
                        rt
                        g
                        ws
                        nc
                        (skel0 sig rt a)
                        e
                        (logicalToHasType sig der)
                        (fundamentalO sig rt ws ls lr g g (idSL g) L0 e a (worldId wf ntv nc) (semSubId sig rt rsig g (worldId wf ntv nc) ifs) der)
                L1 ->
                    reify1
                        sig
                        rt
                        g
                        ws
                        nc
                        a
                        e
                        (logicalToHasType sig der)
                        (fundamentalO sig rt ws ls lr g g (idSL g) L1 e a (worldId wf ntv nc) (semSubId sig rt rsig g (worldId wf ntv nc) ifs) der)

-- | 'logicalWhnf' at the empty context. See Note [Open weak head normalization].
logicalWhnfClosed ::
    foreach (sig :: Sig) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] lvl e a ->
    Whnf sig [] e
logicalWhnfClosed sig lvl e a lws der = logicalWhnf sig [] lvl e a lws NTVNil LWCNil NCNil IFNil Refl Refl der

-- | The open induction hypotheses of the original structural alternatives.
openStructuralPremises ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (base :: Nat) (rec :: Ty) (b :: Ty) (alts :: List DataFixAlt) ->
    DataPremises (FieldKinds sig) (LogicalBranch sig) base rec b g alts ->
    DataPremises (FieldKinds sig) (BranchOpenIH sig rt) base rec b g alts
openStructuralPremises _ _ _ _ _ _ _ _ _ [] PremisesEnd = PremisesEnd
openStructuralPremises sig rt ws ls lr g base rec b (MkDataFixAlt bs ps e : alts) (PremiseCons kinds (LogicalBranch de) rest) =
    PremiseCons
        kinds
        ( BranchOpenIH
            ( \gt sl wd ss ->
                fundamentalO
                    sig
                    rt
                    ws
                    ls
                    lr
                    gt
                    (ihContext (lamsLen base bs) rec (positionCount ps) (telCtx bs g))
                    sl
                    L0
                    e
                    (shiftTyN (plus (positionCount ps) (lamsLen base bs)) b)
                    wd
                    ss
                    de
            )
        )
        (openStructuralPremises sig rt ws ls lr g base rec b alts rest)
