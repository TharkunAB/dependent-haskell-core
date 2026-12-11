{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The branch induction hypotheses at a retained Peano case.
module DHCore.Dep.Logical.Open.FixNatRBranch (
    zeroLeafO,
    succLeafO,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatAct (actTyAtTCon)
import DHCore.Dep.Logical.FixNatRAct (actNatSuccIx, actNatZeroIx)
import DHCore.Dep.Logical.FixNatRIh (RetIhTy, actRetIhTy)
import DHCore.Dep.Logical.FixNatRSteps (RetNatBranch (..))
import DHCore.Dep.Logical.FixNatRUnfold (natSuccEqR, natZeroEqR)
import DHCore.Dep.Logical.FixNatSyntax (natStepBodyR (..))
import DHCore.Dep.Logical.NbE (DummyK, LogicalTypeHit (..), SubList (..), lenEntries (..))
import DHCore.Dep.Logical.Open.FixNat (actTyAtConsShift)
import DHCore.Dep.Logical.Open.FundBase (FundIH)
import DHCore.Dep.Logical.Open.Relation (Red0O, Red1O (..), World, red0Expand)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..))
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), actTyShift, lenSL (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind)
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.Sig (RoleTable, Sig)
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), TermMode (..), Ty (..), instTm (..), reflect (..), shiftRepl (..), shiftTy (..), substE (..), termRepl (..))
import DHCore.Dep.Typing (Entry (..), HasType)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Use the zero branch at the world with the equation supplied by the case.
zeroLeafO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (gp :: List Entry) (sl :: SubList) (d :: Nat) (i :: Ty) (bz :: Ty) (z :: Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl gp ->
    FundIH sig rt (ECoer i (TPro d Zero [] []) : gp) L0 z (shiftTy Zero bz) ->
    RetNatBranch sig gt e (actTyAt (lenEntries gt) Zero sl i) (TPro d Zero [] []) (actEAt (lenEntries gt) (Succ Zero) sl z) ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl bz)) gt e
zeroLeafO sig rt gt _ sl d i bz z wd ss iz (RetNatBranch co hco tr) =
    case actNatZeroIx (lenEntries gt) Zero sl d of
        Refl -> case actTyAtConsShift (lenEntries gt) (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl bz of
            Refl -> case natZeroEqR (lenEntries gt) sl co z of
                Refl ->
                    red0Expand
                        sig
                        rt
                        (skel0 sig rt (actTyAt (lenEntries gt) Zero sl bz))
                        tr
                        (iz gt (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl) wd (SSCons ss (SemHitO (HitCoer (Is co) hco) LTHCoer SPCoer)))

-- | Use the successor branch with the predecessor, equation and induction hypothesis.
succLeafO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (gp :: List Entry) (ys :: SubList) (w :: Expr) (f :: Expr) (sl :: SubList) (d :: Nat) (i :: Ty) (b :: Ty) (bz :: Ty) (s :: Expr) (p :: Expr) ->
    World sig WkId gt gt ->
    SemSub sig rt gt (appSL ys (SLCons DummyK w sl)) gp ->
    HasType sig gt p (TCon d) ->
    LogicalKind sig gt L0 (TCon d) KType ->
    Red0O sig rt (skel0 sig rt (TCon d)) gt p ->
    HasType sig gt (EApp f p) (instTm (actTyAt (lenEntries gt) (Succ Zero) sl b) p) ->
    Red1O sig rt (instTm (actTyAt (lenEntries gt) (Succ Zero) sl b) p) gt (EApp f p) ->
    FundIH
        sig
        rt
        (ETerm (RetIhTy (lenSL ys) b) : ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : gp)
        L0
        s
        (shiftTy Zero (shiftTy Zero (shiftTy Zero bz))) ->
    RetNatBranch
        sig
        gt
        e
        (actTyAt (lenEntries gt) Zero (appSL ys (SLCons DummyK w sl)) i)
        (TPro d (Succ Zero) [] [reflect p])
        ( substE
            (Succ Zero)
            (shiftRepl Zero (termRepl p))
            (actEAt (lenEntries gt) (Succ (Succ Zero)) (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) (natStepBodyR (lenSL ys) s))
        ) ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero (appSL ys (SLCons DummyK w sl)) bz)) gt e
succLeafO sig rt gt _ ys w f sl d i b bz s p wd ss dp kp rp dh rh istep (RetNatBranch co hco tr) =
    case Is (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) of
        Is k -> case Is (appSL ys (SLCons k w sl)) of
            Is rest -> case Is (SLCons k p rest) of
                Is sp -> case Is (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sp) of
                    Is sc -> case actTyAtTCon (lenEntries gt) Zero rest d of
                        Refl -> case actTyAtConsShift (lenEntries gt) k p rest i of
                            Refl -> case actNatSuccIx (lenEntries gt) (Succ Zero) rest d (LESucc LEZero) of
                                Refl -> case actRetIhTy (lenEntries gt) ys w p co sl b of
                                    Refl -> case actTyAtConsShift (lenEntries gt) k p rest bz of
                                        Refl -> case actTyAtConsShift (lenEntries gt) (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sp (shiftTy Zero bz) of
                                            Refl -> case actTyAtConsShift (lenEntries gt) k (EApp f p) sc (shiftTy Zero (shiftTy Zero bz)) of
                                                Refl -> case natSuccEqR (lenEntries gt) ys w f sl p co s of
                                                    Refl ->
                                                        red0Expand
                                                            sig
                                                            rt
                                                            (skel0 sig rt (actTyAt (lenEntries gt) Zero rest bz))
                                                            tr
                                                            ( istep
                                                                gt
                                                                (SLCons k (EApp f p) sc)
                                                                wd
                                                                ( SSCons
                                                                    ( SSCons
                                                                        (SSCons ss (SemHitO (HitRet (Is p) dp) LTHRet (SPRet kp rp)))
                                                                        (SemHitO (HitCoer (Is co) hco) LTHCoer SPCoer)
                                                                    )
                                                                    (SemHitO (HitTerm (Is (EApp f p)) dh) LTHTerm (SPTerm rh))
                                                                )
                                                            )
