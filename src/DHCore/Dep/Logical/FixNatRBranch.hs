{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Closing the premises of a retained Peano case.
module DHCore.Dep.Logical.FixNatRBranch (
    zeroLeaf,
    succLeaf,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (appSL (..), closeTAtTCon)
import DHCore.Dep.Logical.FixNatFund (ClosedIH)
import DHCore.Dep.Logical.FixNatRAct (actNatSuccIx, actNatZeroIx)
import DHCore.Dep.Logical.FixNatRIh (RetIhTy, actRetIhTy, retIhTy)
import DHCore.Dep.Logical.FixNatRSteps (RetNatBranch (..))
import DHCore.Dep.Logical.FixNatRUnfold (natSuccEqR, natZeroEqR)
import DHCore.Dep.Logical.FixNatSyntax (natStepBodyR (..))
import DHCore.Dep.Logical.NbE (CloseSub (..), DummyK, Red0, Red1, SemHit (..), SubList (..), closeEntryAtCoer, closeEntryAtRet, closeEntryAtTerm, red0Expand)
import DHCore.Dep.Logical.Open.FixNat (actTyAtConsShift)
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), closeEAtEq, closeTAtEq, lenSL (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), TermMode (..), Ty (..), instTm (..), reflect (..), shiftRepl (..), shiftTy (..), substE (..), termRepl (..))
import DHCore.Dep.Typing (Entry (..), HasType)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Close the zero branch with the equation supplied by the case.
zeroLeaf ::
    foreach sig rt gp (sl :: SubList) (d :: Nat) (i :: Ty) (bz :: Ty) (z :: Expr) ->
    CloseSub sig rt gp sl ->
    ClosedIH sig rt (ECoer i (TPro d Zero [] []) : gp) z (shiftTy Zero bz) ->
    RetNatBranch sig [] e (actTyAt Zero Zero sl i) (TPro d Zero [] []) (actEAt Zero (Succ Zero) sl z) ->
    Red0 sig rt (skel0 sig rt (actTyAt Zero Zero sl bz)) e
zeroLeaf sig rt _ sl d i bz z ss iz (RetNatBranch co hco tr) =
    case Is (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl) of
        Is sc -> case closeEntryAtCoer Zero sl i (TPro d Zero [] []) of
            Refl -> case closeTAtEq Zero sl i of
                Refl -> case closeTAtEq Zero sl (TPro d Zero [] []) of
                    Refl -> case actNatZeroIx Zero Zero sl d of
                        Refl -> case closeTAtEq Zero sc (shiftTy Zero bz) of
                            Refl -> case actTyAtConsShift Zero (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl bz of
                                Refl -> case closeEAtEq Zero sc z of
                                    Refl -> case natZeroEqR Zero sl co z of
                                        Refl -> red0Expand sig rt (skel0 sig rt (actTyAt Zero Zero sl bz)) tr (iz (Is sc) (CSCons ss (SHCoer (Is co) hco)))

-- | Close the successor branch with the predecessor, equation and induction hypothesis.
succLeaf ::
    foreach sig rt gp (ys :: SubList) (w :: Expr) (f :: Expr) (sl :: SubList) (d :: Nat) (i :: Ty) (b :: Ty) (bz :: Ty) (s :: Expr) (p :: Expr) ->
    CloseSub sig rt gp (appSL ys (SLCons DummyK w sl)) ->
    HasType sig [] p (TCon d) ->
    Red0 sig rt (skel0 sig rt (TCon d)) p ->
    HasType sig [] (EApp f p) (instTm (actTyAt Zero (Succ Zero) sl b) p) ->
    Red1 sig rt (instTm (actTyAt Zero (Succ Zero) sl b) p) (EApp f p) ->
    ClosedIH
        sig
        rt
        (ETerm (RetIhTy (lenSL ys) b) : ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : gp)
        s
        (shiftTy Zero (shiftTy Zero (shiftTy Zero bz))) ->
    RetNatBranch
        sig
        []
        e
        (actTyAt Zero Zero (appSL ys (SLCons DummyK w sl)) i)
        (TPro d (Succ Zero) [] [reflect p])
        ( substE
            (Succ Zero)
            (shiftRepl Zero (termRepl p))
            (actEAt Zero (Succ (Succ Zero)) (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) (natStepBodyR (lenSL ys) s))
        ) ->
    Red0 sig rt (skel0 sig rt (actTyAt Zero Zero (appSL ys (SLCons DummyK w sl)) bz)) e
succLeaf sig rt _ ys w f sl d i b bz s p ss dp rp dh rh istep (RetNatBranch co hco tr) =
    case Is (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) of
        Is k -> case Is (appSL ys (SLCons k w sl)) of
            Is rest -> case Is (SLCons k p rest) of
                Is sp -> case Is (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sp) of
                    Is sc -> case Is (SLCons k (EApp f p) sc) of
                        Is sh -> case closeEntryAtRet Zero rest (TCon d) of
                            Refl -> case closeTAtTCon Zero rest d of
                                Refl -> case closeEntryAtCoer Zero sp (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) of
                                    Refl -> case closeTAtEq Zero sp (shiftTy Zero i) of
                                        Refl -> case actTyAtConsShift Zero k p rest i of
                                            Refl -> case closeTAtEq Zero sp (TPro d (Succ Zero) [] [TVar Zero]) of
                                                Refl -> case actNatSuccIx Zero (Succ Zero) rest d (LESucc LEZero) of
                                                    Refl -> case retIhTy (lenSL ys) b of
                                                        Is ih -> case closeEntryAtTerm Zero sc ih of
                                                            Refl -> case closeTAtEq Zero sc ih of
                                                                Refl -> case actRetIhTy Zero ys w p co sl b of
                                                                    Refl -> case closeTAtEq Zero sh (shiftTy Zero (shiftTy Zero (shiftTy Zero bz))) of
                                                                        Refl -> case actTyAtConsShift Zero k p rest bz of
                                                                            Refl -> case actTyAtConsShift Zero (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sp (shiftTy Zero bz) of
                                                                                Refl -> case actTyAtConsShift Zero k (EApp f p) sc (shiftTy Zero (shiftTy Zero bz)) of
                                                                                    Refl -> case closeEAtEq Zero sh s of
                                                                                        Refl -> case natSuccEqR Zero ys w f sl p co s of
                                                                                            Refl ->
                                                                                                red0Expand
                                                                                                    sig
                                                                                                    rt
                                                                                                    (skel0 sig rt (actTyAt Zero Zero rest bz))
                                                                                                    tr
                                                                                                    (istep (Is sh) (CSCons (CSCons (CSCons ss (SHRet (Is p) dp rp)) (SHCoer (Is co) hco)) (SHTerm (Is (EApp f p)) dh rh)))
