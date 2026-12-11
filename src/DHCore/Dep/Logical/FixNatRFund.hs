{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The closed fundamental theorem at a retained Peano fixed point.
module DHCore.Dep.Logical.FixNatRFund (
    fixNatFundR,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Logical.FixNat (appSL (..), arrsTy (..), closeTAtTCon, lamsLen (..), lamsLenTelLift, telCtx (..), telLift (..))
import DHCore.Dep.Logical.FixNatAct (actTyAtTCon)
import DHCore.Dep.Logical.FixNatFund (ClosedIH)
import DHCore.Dep.Logical.FixNatRBranch (succLeaf, zeroLeaf)
import DHCore.Dep.Logical.FixNatRClosed (RetTelRed (..), fixNatRedR)
import DHCore.Dep.Logical.FixNatRSteps (RetCaseProof (..), proveRetCase)
import DHCore.Dep.Logical.FixNatRTel (retInvBaseC, retTel)
import DHCore.Dep.Logical.FixNatSyntax (LamB, NatDecl, RetSuccCtx, RetZeroCtx, natCaseR (..), natFixR (..))
import DHCore.Dep.Logical.NbE (CloseSub (..), DummyK, Red0, Red1 (..), SemHit (..), SubList (..), closeE (..), closeEntryAtRet, closeHasType, closeKAtType, closeLogicalKindPre, closeT (..), skel0ConAppEq)
import DHCore.Dep.Logical.Open.FixNatFund (InvRes (..), arrsRuntimeCod)
import DHCore.Dep.Logical.Open.FixNatRTel (retPiCod, skelArrsR, skelsR (..))
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), SkelTy (..), lenSig (..), logicalKindToValidU, skel0 (..), skelUEnvIndep, skelUWith (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), closeEAtEq, closeTAtEq, lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actTyAtPi)
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind, LogicalRuntimeType (..))
import DHCore.Dep.Sig (Lookup, RoleTable, Sig)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), RetVis, TermMode (..), Ty (..), shiftTyN (..))
import DHCore.Dep.Typing (Entry (..), HasType, RolesSig, WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Interpret a retained case at the closing list of the surrounding context.
fixNatFundR ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (g :: List Entry) (sl :: SubList) (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (cbs :: List LamB) (rB :: Ty) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (tmA :: TermMode) (visA :: RetVis) (mpA :: Ty) ->
    CloseSub sig rt g sl ->
    HasType sig g (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) ->
    LogicalKind sig g L0 (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) KType ->
    ClosedIH sig rt (RetZeroCtx d cbs i g) z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
    ClosedIH sig rt (RetSuccCtx d cbs i rB g) s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
    Red0 sig rt (skel0 sig rt (closeT sl (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)))) (closeE sl (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s))
fixNatFundR sig rt ws rsig d m lNat g sl a tm vis mp cbs rB q i co r z tm2 vis2 mp2 a2 s tmA visA mpA cs df kf iz istep =
    case retPiCod kf of
        kb ->
            case Is (arrsTy cbs rB) of
                Is b -> case Is (TPi tmA visA mpA (TCon d) b) of
                    Is tf -> case Is (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) of
                        Is raw -> case closeTAtEq Zero sl tf of
                            Refl -> case closeEAtEq Zero sl raw of
                                Refl -> case Is (actEAt Zero Zero sl raw) of
                                    Is f -> case actTyAtPi Zero Zero sl tmA visA mpA (TCon d) b of
                                        Refl -> case actTyAtTCon Zero Zero sl d of
                                            Refl -> case closeEntryAtRet Zero sl (TCon d) of
                                                Refl -> case closeTAtTCon Zero sl d of
                                                    Refl -> case skel0ConAppEq sig rt d [] lNat of
                                                        Refl -> case skelArrsR sig rt Zero sl cbs rB of
                                                            Refl -> case retPiSkelC sig rt rsig g sl d b cs kb of
                                                                Refl -> case lamsLenTelLift Zero Zero cbs of
                                                                    Refl -> case Is (natCaseR d (lamsLen Zero cbs) q i co r z tm2 vis2 mp2 a2 s) of
                                                                        Is cas -> case Is (skel0 sig rt (actTyAt Zero (Succ Zero) sl rB)) of
                                                                            Is skB ->
                                                                                let karr = LLiftedResult kb
                                                                                 in fixNatRedR
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        d
                                                                                        m
                                                                                        lNat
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
                                                                                        (skelsR sig rt Zero sl cbs)
                                                                                        skB
                                                                                        (closeHasType sig rt g sl raw tf cs df)
                                                                                        ( \(Is u) du ru trace ->
                                                                                            let csu = closeNat sig rt g sl d u cs du ru
                                                                                             in retTel
                                                                                                    sig
                                                                                                    rt
                                                                                                    (ERet (TCon d) : g)
                                                                                                    sl
                                                                                                    skB
                                                                                                    cas
                                                                                                    cbs
                                                                                                    rB
                                                                                                    (ERet (TCon d) : g)
                                                                                                    SLNil
                                                                                                    u
                                                                                                    f
                                                                                                    karr
                                                                                                    (retInvBaseC sig rt rsig g sl d u cs csu)
                                                                                                    csu
                                                                                                    ( \ys Refl inv csb ->
                                                                                                        RTRLeaf
                                                                                                            ( \dc ->
                                                                                                                case inv (Is rB) (arrsRuntimeCod cbs karr) of
                                                                                                                    InvRes _ eqB -> case eqB of
                                                                                                                        Refl -> case proveRetCase sig [] ws d lNat ys u f sl q i co r z tm2 vis2 mp2 a2 s du dc of
                                                                                                                            RetCaseProof zcase _ _ ->
                                                                                                                                zeroLeaf sig rt (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)) d i (shiftTyN (lenSL ys) rB) z csb iz (zcase trace)
                                                                                                            )
                                                                                                    )
                                                                                        )
                                                                                        ( \(Is u) du ru (Is p) dp rp dh rh trace ->
                                                                                            let csu = closeNat sig rt g sl d u cs du ru
                                                                                                csp = closeNat sig rt g sl d p cs dp rp
                                                                                             in case retInvBaseC sig rt rsig g sl d p cs csp (Is b) karr of
                                                                                                    InvRes kh eqH -> case eqH of
                                                                                                        Refl ->
                                                                                                            retTel
                                                                                                                sig
                                                                                                                rt
                                                                                                                (ERet (TCon d) : g)
                                                                                                                sl
                                                                                                                skB
                                                                                                                cas
                                                                                                                cbs
                                                                                                                rB
                                                                                                                (ERet (TCon d) : g)
                                                                                                                SLNil
                                                                                                                u
                                                                                                                f
                                                                                                                karr
                                                                                                                (retInvBaseC sig rt rsig g sl d u cs csu)
                                                                                                                csu
                                                                                                                ( \ys Refl inv csb ->
                                                                                                                    RTRLeaf
                                                                                                                        ( \dc ->
                                                                                                                            case inv (Is rB) (arrsRuntimeCod cbs karr) of
                                                                                                                                InvRes _ eqB -> case eqB of
                                                                                                                                    Refl -> case proveRetCase sig [] ws d lNat ys u f sl q i co r z tm2 vis2 mp2 a2 s du dc of
                                                                                                                                        RetCaseProof _ scase _ ->
                                                                                                                                            succLeaf sig rt (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) ys u f sl d i b (shiftTyN (lenSL ys) rB) s p csb dp rp dh (R1Base kh rh) istep (scase (Is p) trace)
                                                                                                                        )
                                                                                                                )
                                                                                        )

-- | The bound retained index does not affect the result skeleton.
retPiSkelC ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (d :: Nat) (b :: Ty) ->
    CloseSub sig rt g sl ->
    LogicalKind sig (ERet (TCon d) : g) L0 b KType ->
    skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt Zero (Succ Zero) sl b))
        :~: skel0 sig rt (actTyAt Zero (Succ Zero) sl b)
retPiSkelC sig rt rsig g sl d b cs kb =
    case closeTAtEq (Succ Zero) sl b of
        Refl -> case closeEntryAtRet Zero sl (TCon d) of
            Refl -> case closeTAtTCon Zero sl d of
                Refl -> case closeKAtType (Succ Zero) sl of
                    Refl ->
                        skelUEnvIndep
                            sig
                            rt
                            (lenSig sig)
                            [SKMatch]
                            []
                            ( logicalKindToValidU
                                sig
                                rt
                                rsig
                                (actTyAt Zero (Succ Zero) sl b)
                                (NTVRet NTVNil)
                                (closeLogicalKindPre sig rt g sl [ERet (TCon d)] b KType cs kb)
                            )

-- | Add the retained scrutinee to a closing list.
closeNat ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (d :: Nat) (u :: Expr) ->
    CloseSub sig rt g sl ->
    HasType sig [] u (TCon d) ->
    Red0 sig rt (skel0 sig rt (TCon d)) u ->
    CloseSub sig rt (ERet (TCon d) : g) (SLCons DummyK u sl)
closeNat _ _ _ sl d u cs du ru =
    case closeEntryAtRet Zero sl (TCon d) of
        Refl -> case closeTAtTCon Zero sl d of
            Refl -> CSCons cs (SHRet (Is u) du ru)
