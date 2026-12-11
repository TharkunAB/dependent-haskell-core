{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Closing substitution through the lambdas after a retained argument.
module DHCore.Dep.Logical.FixNatRTel (
    retTel,
    retInvBaseC,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (appSL (..), arrDomKind, arrsTy (..), closeTAtTCon, lamsLen (..), shiftLamBs (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.FixNatRClosed (RetTelRed (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..))
import DHCore.Dep.Logical.NbE (CloseSub (..), DummyK, Red1 (..), SemHit (..), SubList (..), closeEntryAtRet, closeEntryAtTerm, closeKAtType, closeLogicalKindPre, closeLogicalRuntime, closeTAtPrim)
import DHCore.Dep.Logical.Open.FixNat (actTyAtConsShift)
import DHCore.Dep.Logical.Open.FixNatFund (InvRes (..), TelInvAt)
import DHCore.Dep.Logical.Open.FixNatN (dropTyF)
import DHCore.Dep.Logical.Open.FixNatRTel (skelsR (..))
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..), SkelTy, skelSubstIndex)
import DHCore.Dep.Logical.SubAction (actTyAt (..), closeTAtEq, lenSL (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalRuntimeType (..))
import DHCore.Dep.Sig (RoleTable, Sig)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), TermMode (..), Ty (..), shiftTyN (..))
import DHCore.Dep.Typing (Entry (..), RolesSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Separate the closing substitution from the retained scrutinee.
retInvBaseC ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (d :: Nat) (u :: Expr) ->
    CloseSub sig rt g sl ->
    CloseSub sig rt (ERet (TCon d) : g) (SLCons DummyK u sl) ->
    forall t.
    Is t ->
    LogicalRuntimeType sig (ERet (TCon d) : g) L0 t ->
    InvRes
        sig
        rt
        []
        (actTyAt Zero Zero (SLCons DummyK u sl) t)
        (actTyAt Zero (Succ Zero) sl t)
retInvBaseC sig rt rsig g sl d u cs cs1 (Is t) kt =
    case Is (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl) of
        Is lst -> case closeTAtEq Zero lst t of
            Refl -> case closeTAtEq (Succ Zero) sl t of
                Refl ->
                    let k1 = closeLogicalRuntime sig rt (ERet (TCon d) : g) lst t cs1 kt
                     in case kt of
                            LPrimitiveResult -> case t of
                                TPrim p -> case closeTAtPrim (Succ Zero) sl p of
                                    Refl -> InvRes k1 Refl
                            LLiftedResult kt0 -> case closeEntryAtRet Zero sl (TCon d) of
                                Refl -> case closeTAtTCon Zero sl d of
                                    Refl -> case closeKAtType (Succ Zero) sl of
                                        Refl -> case skelSubstIndex
                                            sig
                                            rt
                                            rsig
                                            u
                                            (actTyAt Zero (Succ Zero) sl t)
                                            (NTVRet NTVNil)
                                            (closeLogicalKindPre sig rt g sl [ERet (TCon d)] t KType cs kt0) of
                                            Refl -> InvRes k1 Refl

-- | Carry the closing substitution of the branches past each trailing binder.
retTel ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (skB :: SkelTy) (cas :: Expr) ->
    foreach (cbs :: List LamB) (rB :: Ty) (gp :: List Entry) (ys :: SubList) (u :: Expr) (f :: Expr) ->
    LogicalRuntimeType sig g L0 (arrsTy cbs rB) ->
    TelInvAt sig rt g [] (Succ Zero) sl [] (appSL ys (SLCons DummyK u sl)) (lenSL ys) ->
    CloseSub sig rt gp (appSL ys (SLCons DummyK u sl)) ->
    ( foreach (ys2 :: SubList) ->
      lamsLen (lenSL ys) cbs :~: lenSL ys2 ->
      TelInvAt sig rt g [] (Succ Zero) sl [] (appSL ys2 (SLCons DummyK u sl)) (lenSL ys2) ->
      CloseSub sig rt (telCtx (telLift (lenSL ys) cbs) gp) (appSL ys2 (SLCons DummyK u sl)) ->
      RetTelRed sig rt [] [] skB (appSL ys2 (SLCons DummyK u (SLCons DummyK f sl))) cas
    ) ->
    RetTelRed
        sig
        rt
        (shiftLamBs (Succ (lenSL ys)) (telLift (lenSL ys) cbs))
        (skelsR sig rt Zero sl cbs)
        skB
        (appSL ys (SLCons DummyK u (SLCons DummyK f sl)))
        cas
retTel _ _ _ _ _ _ [] _ _ ys _ _ _ inv cs leaf = leaf ys Refl inv cs
retTel sig rt g sl skB cas (MkLamB _ _ a : cbs) rB gp ys u f karr inv cs leaf =
    RTRCons
        ( \(Is v) dv rv -> case Is (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) of
            Is k -> case Is (appSL ys (SLCons k u sl)) of
                Is rest -> case dropTyF Zero Zero ys k u k f sl (shiftTyN (lenSL ys) a) of
                    Refl -> case inv (Is a) (LLiftedResult (arrDomKind karr)) of
                        InvRes ka eq -> case eq of
                            Refl -> case closeEntryAtTerm Zero rest (shiftTyN (lenSL ys) a) of
                                Refl -> case closeTAtEq Zero rest (shiftTyN (lenSL ys) a) of
                                    Refl ->
                                        retTel
                                            sig
                                            rt
                                            g
                                            sl
                                            skB
                                            cas
                                            cbs
                                            rB
                                            (ETerm (shiftTyN (lenSL ys) a) : gp)
                                            (SLCons k v ys)
                                            u
                                            f
                                            (arrCodRuntime karr)
                                            ( \(Is t) kt -> case actTyAtConsShift Zero k v rest (shiftTyN (lenSL ys) t) of
                                                Refl -> inv (Is t) kt
                                            )
                                            (CSCons cs (SHTerm (Is v) dv (R1Base ka rv)))
                                            leaf
        )
