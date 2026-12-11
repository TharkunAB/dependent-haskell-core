{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The open fundamental theorem at a retained Peano fixed point.
module DHCore.Dep.Logical.Open.FixNatRFund (
    fixNatFundRO,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (appSL (..), arrsTy (..), lamsLen (..), lamsLenTelLift, shiftLamBs (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.FixNatAct (actTyAtTCon)
import DHCore.Dep.Logical.FixNatRSteps (RetCaseProof (..), proveRetCase)
import DHCore.Dep.Logical.FixNatSyntax (LamB, NatDecl, RetSuccCtx, RetZeroCtx, natCaseR (..), natFixR (..))
import DHCore.Dep.Logical.NbE (DummyK, LogicalTypeHit (..), SubList (..), lenEntries (..), skel0ConAppEq)
import DHCore.Dep.Logical.Neutral (NeReach (..), neWkOk)
import DHCore.Dep.Logical.Open.Elim (reflect0)
import DHCore.Dep.Logical.Open.FixNat (wkTyAtTCon)
import DHCore.Dep.Logical.Open.FixNatFund (InvRes (..), arrsRuntimeCod)
import DHCore.Dep.Logical.Open.FixNatN (wkSuccTrace, wkZeroTrace)
import DHCore.Dep.Logical.Open.FixNatR (RetTelRedO (..), fixNatRedRO)
import DHCore.Dep.Logical.Open.FixNatRBranch (succLeafO, zeroLeafO)
import DHCore.Dep.Logical.Open.FixNatRTel (retInvBase, retPiCod, retTelO, skelArrsR, skelsR (..))
import DHCore.Dep.Logical.Open.FundBase (FundIH, FundRes, semSubExt, worldHere)
import DHCore.Dep.Logical.Open.Mono (monoRed0, monoRed1)
import DHCore.Dep.Logical.Open.Relation (Red0O, Red1O (..), World (..), worldNoTypeVar, worldOk, worldTarget, worldWk)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub, semSubToSubOk, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), SkelTy (..), lenSig (..), logicalKindToValidU, skel0 (..), skelUEnvIndep)
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actTyAtPi)
import DHCore.Dep.Logical.SubstCompose (actKindType, hasTypeSubstList, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalKArgs (..), LogicalKind (..), LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (Wk (..), wkEAt (..))
import DHCore.Dep.Logical.WkCommute (wkEAtApp, wkEntryAtRet)
import DHCore.Dep.Logical.WkInst (wkInstTm)
import DHCore.Dep.Logical.WkStep (stepsWkOk)
import DHCore.Dep.Logical.WkTyping (hasTypeWkOk)
import DHCore.Dep.Sig (Lookup, RoleTable, Sig)
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), RetVis, SlotTag (..), TermMode (..), Ty (..), instTm (..), shiftTyN (..))
import DHCore.Dep.Typing (Entry (..), HasType, RolesSig, StepsTo, WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Facts about the scrutinee and the recursive result at a target world.
type RetRunO :: Sig -> RoleTable -> Nat -> Ty -> List Entry -> Expr -> Expr -> SubList -> Type
data RetRunO sig rt d b g u f sl where
    ROZero ::
        HasType sig g u (TCon d) ->
        StepsTo sig g u (ECon d Zero ts [] xs kos []) ->
        RetRunO sig rt d b g u f sl
    ROSucc ::
        Is p ->
        HasType sig g u (TCon d) ->
        HasType sig g p (TCon d) ->
        Red0O sig rt (SKCon d []) g p ->
        HasType sig g (EApp f p) (instTm (actTyAt (lenEntries g) (Succ Zero) sl b) p) ->
        Red1O sig rt (instTm (actTyAt (lenEntries g) (Succ Zero) sl b) p) g (EApp f p) ->
        StepsTo sig g u (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
        RetRunO sig rt d b g u f sl
    RONeutral ::
        HasType sig g u (TCon d) ->
        NeReach sig g u ->
        RetRunO sig rt d b g u f sl

-- | Carry the scrutinee facts through a world extension.
moveRetO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (d :: Nat) (b :: Ty) (g :: List Entry) (u :: Expr) (f :: Expr) (sl :: SubList) ->
    World sig w g' g ->
    RetRunO sig rt d b g u f sl ->
    RetRunO sig rt d b g' (wkEAt w Zero u) (wkEAt w Zero f) (wkSL w sl)
moveRetO sig rt rsig d b g u f sl wd run = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case wkTyAtTCon w Zero d of
            Refl -> case run of
                ROZero du st -> ROZero (hasTypeWkOk sig w g u (worldOk wd) du) (wkZeroTrace sig w g u (worldOk wd) st)
                ROSucc (Is p) du dp rp dh rh st ->
                    case wkEAtApp @Zero @f @p w of
                        Refl -> case wkInstTm w Zero (actTyAt (lenEntries g) (Succ Zero) sl b) p of
                            Refl -> case wkActTy g (Succ Zero) sl b we of
                                Refl ->
                                    ROSucc
                                        (Is (wkEAt w Zero p))
                                        (hasTypeWkOk sig w g u (worldOk wd) du)
                                        (hasTypeWkOk sig w g p (worldOk wd) dp)
                                        (monoRed0 sig rt (SKCon d []) w g p wd rp)
                                        (hasTypeWkOk sig w g (EApp f p) (worldOk wd) dh)
                                        (monoRed1 sig rt rsig (instTm (actTyAt (lenEntries g) (Succ Zero) sl b) p) w g (EApp f p) wd rh)
                                        (wkSuccTrace sig w g u (worldOk wd) st)
                RONeutral du (NeReach n st ne) ->
                    RONeutral
                        (hasTypeWkOk sig w g u (worldOk wd) du)
                        (NeReach (wkEAt w Zero n) (stepsWkOk sig w g u (worldOk wd) st) (neWkOk w g (worldOk wd) ne))

-- | Interpret each path through the case with its typed scrutinee equation.
retBranchTelO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (cbs :: List LamB) (rB :: Ty) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (u :: Expr) (f :: Expr) ->
    World sig w g1 gt ->
    SemSub sig rt gt sl g ->
    SemSub sig rt g1 (SLCons DummyK u (wkSL w sl)) (ERet (TCon d) : g) ->
    LogicalRuntimeType sig (ERet (TCon d) : g) L0 (arrsTy cbs rB) ->
    RetRunO sig rt d (arrsTy cbs rB) g1 u f (wkSL w sl) ->
    FundIH sig rt (RetZeroCtx d cbs i g) L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
    FundIH sig rt (RetSuccCtx d cbs i rB g) L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
    RetTelRedO
        sig
        rt
        (shiftLamBs (Succ Zero) (telLift Zero cbs))
        (skelsR sig rt (lenEntries gt) sl cbs)
        (skel0 sig rt (actTyAt (lenEntries gt) (Succ Zero) sl rB))
        g1
        (SLCons DummyK u (SLCons DummyK f (wkSL w sl)))
        (natCaseR d (lamsLen Zero cbs) q i co r z tm2 vis2 mp2 a2 s)
retBranchTelO sig rt ws rsig d _ lNat gt g sl cbs rB q i co r z tm2 vis2 mp2 a2 s u f wd ss ssu karr run iz istep =
    case worldWk wd of
        Is w -> case worldTarget gt wd of
            Is g1 ->
                case Is (skel0 sig rt (actTyAt (lenEntries gt) (Succ Zero) sl rB)) of
                    Is skB -> case Is (arrsTy cbs rB) of
                        Is b ->
                            retTelO
                                sig
                                rt
                                rsig
                                (ERet (TCon d) : g)
                                gt
                                sl
                                skB
                                (natCaseR d (lamsLen Zero cbs) q i co r z tm2 vis2 mp2 a2 s)
                                cbs
                                rB
                                (ERet (TCon d) : g)
                                g1
                                SLNil
                                u
                                f
                                (wkSL w sl)
                                karr
                                (worldHere wd)
                                (retInvBase sig rt rsig gt g sl d u wd ss ssu)
                                ssu
                                run
                                (moveRetO sig rt rsig d b)
                                ( \g2 ys u2 f2 sl2 Refl wd2 inv ss2 run2 ->
                                    RTROLeaf
                                        ( \dc ->
                                            case inv (Is rB) (arrsRuntimeCod cbs karr) of
                                                InvRes _ eqB -> case eqB of
                                                    Refl -> case run2 of
                                                        ROZero du st -> case proveRetCase sig g2 ws d lNat ys u2 f2 sl2 q i co r z tm2 vis2 mp2 a2 s du dc of
                                                            RetCaseProof zcase _ _ ->
                                                                zeroLeafO sig rt g2 (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u2 sl2)) d i (shiftTyN (lenSL ys) rB) z wd2 ss2 (\g3 sl3 wd3 ss3 -> iz g3 sl3 wd3 ss3) (zcase st)
                                                        ROSucc (Is p) du dp rp dh rh st -> case proveRetCase sig g2 ws d lNat ys u2 f2 sl2 q i co r z tm2 vis2 mp2 a2 s du dc of
                                                            RetCaseProof _ scase _ -> case skel0ConAppEq sig rt d [] lNat of
                                                                Refl ->
                                                                    succLeafO sig rt g2 (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) ys u2 f2 sl2 d i b (shiftTyN (lenSL ys) rB) s p wd2 ss2 dp (LKConApp (Is d) (Is []) lNat LKArgsNil) rp dh rh (\g3 sl3 wd3 ss3 -> istep g3 sl3 wd3 ss3) (scase (Is p) st)
                                                        RONeutral du ne -> case proveRetCase sig g2 ws d lNat ys u2 f2 sl2 q i co r z tm2 vis2 mp2 a2 s du dc of
                                                            RetCaseProof _ _ ncase -> reflect0 sig rt skB (ncase ne)
                                        )
                                )

-- | Extend the semantic list with a typed and reducible retained scrutinee.
extendNat ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (d :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (u :: Expr) ->
    World sig w g1 gt ->
    SemSub sig rt gt sl g ->
    HasType sig g1 u (TCon d) ->
    Red0O sig rt (SKCon d []) g1 u ->
    SemSub sig rt g1 (SLCons DummyK u (wkSL w sl)) (ERet (TCon d) : g)
extendNat sig rt rsig d lNat gt g sl u wd ss du ru =
    case worldWk wd of
        Is w -> case actTyAtTCon (lenEntries gt) Zero sl d of
            Refl -> case wkEntryAtRet @Zero @(TCon d) w of
                Refl -> case wkTyAtTCon w Zero d of
                    Refl -> case skel0ConAppEq sig rt d [] lNat of
                        Refl ->
                            semSubExt
                                sig
                                rt
                                rsig
                                gt
                                g
                                sl
                                (ERet (TCon d))
                                wd
                                ss
                                (SemHitO (HitRet (Is u) du) LTHRet (SPRet (LKConApp (Is d) (Is []) lNat LKArgsNil) ru))

-- | Interpret the retained fixed point at any semantic substitution.
fixNatFundRO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (cbs :: List LamB) (rB :: Ty) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (tmA :: TermMode) (visA :: RetVis) (mpA :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    HasType sig g (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) ->
    LogicalKind sig g L0 (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) KType ->
    FundIH sig rt (RetZeroCtx d cbs i g) L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
    FundIH sig rt (RetSuccCtx d cbs i rB g) L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
    FundRes sig rt gt sl L0 (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tmA visA mpA (TCon d) (arrsTy cbs rB))
fixNatFundRO sig rt ws rsig d m lNat gt g sl a tm vis mp cbs rB q i co r z tm2 vis2 mp2 a2 s tmA visA mpA wd0 ss df kf iz istep =
    case retPiCod kf of
        kb ->
            case Is (arrsTy cbs rB) of
                Is b -> case Is (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) of
                    Is f -> case actTyAtPi (lenEntries gt) Zero sl tmA visA mpA (TCon d) b of
                        Refl -> case actTyAtTCon (lenEntries gt) Zero sl d of
                            Refl -> case skel0ConAppEq sig rt d [] lNat of
                                Refl -> case actKindType (lenEntries gt) (Succ Zero) sl of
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
                                            (NTVRet (worldNoTypeVar wd0))
                                            (logicalKindSubstList sig gt g sl [ERet (TCon d)] b (semSubToSubOk ss) kb)
                                        ) of
                                        Refl -> case skelArrsR sig rt (lenEntries gt) sl cbs rB of
                                            Refl -> case lamsLenTelLift Zero Zero cbs of
                                                Refl ->
                                                    fixNatRedRO
                                                        sig
                                                        rt
                                                        ws
                                                        d
                                                        m
                                                        lNat
                                                        gt
                                                        sl
                                                        a
                                                        tm
                                                        vis
                                                        mp
                                                        (telLift Zero cbs)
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
                                                        b
                                                        (skelsR sig rt (lenEntries gt) sl cbs)
                                                        (skel0 sig rt (actTyAt (lenEntries gt) (Succ Zero) sl rB))
                                                        (hasTypeSubstList sig gt g sl [] f (semSubToSubOk ss) df)
                                                        ( \wd (Is u) du ru st -> case worldWk wd of
                                                            Is w -> case worldTarget gt wd of
                                                                Is g1 ->
                                                                    retBranchTelO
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
                                                                        u
                                                                        (actEAt (lenEntries g1) Zero (wkSL w sl) f)
                                                                        wd
                                                                        ss
                                                                        (extendNat sig rt rsig d lNat gt g sl u wd ss du ru)
                                                                        (LLiftedResult kb)
                                                                        (ROZero du st)
                                                                        iz
                                                                        istep
                                                        )
                                                        ( \wd (Is u) du ru (Is p) dp rp dh rh st -> case worldWk wd of
                                                            Is w -> case worldTarget gt wd of
                                                                Is g1 -> case retInvBase
                                                                    sig
                                                                    rt
                                                                    rsig
                                                                    gt
                                                                    g
                                                                    sl
                                                                    d
                                                                    p
                                                                    wd
                                                                    ss
                                                                    (extendNat sig rt rsig d lNat gt g sl p wd ss dp rp)
                                                                    (Is b)
                                                                    (LLiftedResult kb) of
                                                                    InvRes kh eqH -> case eqH of
                                                                        Refl ->
                                                                            retBranchTelO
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
                                                                                u
                                                                                (actEAt (lenEntries g1) Zero (wkSL w sl) f)
                                                                                wd
                                                                                ss
                                                                                (extendNat sig rt rsig d lNat gt g sl u wd ss du ru)
                                                                                (LLiftedResult kb)
                                                                                (ROSucc (Is p) du dp rp dh (R1Base kh rh) st)
                                                                                iz
                                                                                istep
                                                        )
                                                        ( \wd (Is u) du ru ne -> case worldWk wd of
                                                            Is w -> case worldTarget gt wd of
                                                                Is g1 ->
                                                                    retBranchTelO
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
                                                                        u
                                                                        (actEAt (lenEntries g1) Zero (wkSL w sl) f)
                                                                        wd
                                                                        ss
                                                                        (extendNat sig rt rsig d lNat gt g sl u wd ss du ru)
                                                                        (LLiftedResult kb)
                                                                        (RONeutral du ne)
                                                                        iz
                                                                        istep
                                                        )
