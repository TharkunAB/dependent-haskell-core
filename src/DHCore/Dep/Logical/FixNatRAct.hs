{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The list action on retained structural recursion over Peano data.
module DHCore.Dep.Logical.FixNatRAct (
    actNatFixR,
    actNatZeroIx,
    actNatSuccIx,
) where

import DHCore.Arith (LE (..), leSuccR, shiftVarLt, thickLt)
import DHCore.Dep.Logical.FixNat (lamsE (..), lamsLen (..), lamsLenMono, lamsLenSucc, shiftLamBs (..))
import DHCore.Dep.Logical.FixNatAct (actEAtFix, actEAtVarLt, actLamBs (..), actLamsE, actReplAtTerm, actTyAtTCon, lamsLenAct)
import DHCore.Dep.Logical.FixNatSyntax (LamB, natCaseR (..), natFixR (..), natStepBodyR (..))
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.SubAction (actCoAt (..), actEAt (..), actEShift, actTyAt (..), actTyShift)
import DHCore.Dep.Logical.SubActionCompE (actESubst)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtCaseR, actEAtCoLam, actEAtLamR, actEsAtCons, actEsAtNil)
import DHCore.Dep.Syntax (Co, Expr (..), RetVis, TermMode, Ty (..), shiftE (..), shiftTy (..), substE (..), termRepl (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The action fixes the zero index.
actNatZeroIx :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) -> actTyAt n c sl (TPro d Zero [] []) :~: TPro d Zero [] []
actNatZeroIx Zero _ SLNil _ = Refl
actNatZeroIx (Succ n) c SLNil d = case actNatZeroIx n c SLNil d of Refl -> Refl
actNatZeroIx n c (SLCons _ _ sl) d = case actNatZeroIx n (Succ c) sl d of Refl -> Refl

-- | The action fixes the predecessor in the successor index.
actNatSuccIx :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) -> LE (Succ Zero) c -> actTyAt n c sl (TPro d (Succ Zero) [] [TVar Zero]) :~: TPro d (Succ Zero) [] [TVar Zero]
actNatSuccIx Zero _ SLNil _ _ = Refl
actNatSuccIx (Succ n) c SLNil d le = case actNatSuccIx n c SLNil d le of
    Refl -> case shiftVarLt c Zero le of Refl -> Refl
actNatSuccIx n c (SLCons _ _ sl) d le = case actNatSuccIx n (Succ c) sl d (leSuccR le) of
    Refl -> case thickLt c Zero le of Refl -> Refl

{- Note [The list action on retained fixed points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The case is at depth e + 1, including rec. The case index is at depth e,
without rec. The zero body is also at depth e + 1: the equation takes the
place of rec. The successor body is at depth e + 3. It has a predecessor
and an equation as well as ih. The call replaces ih after the syntax
inserts rec at its position.
-}

-- | The action under the successor's field and equation.
actNatStepR ::
    foreach (n :: Nat) (e :: Nat) (sl :: SubList) (k :: Nat) (s :: Expr) ->
    LE (Succ k) e ->
    actEAt n (Succ (Succ (Succ e))) sl (natStepBodyR k s)
        :~: natStepBodyR k (actEAt n (Succ (Succ (Succ e))) sl s)
actNatStepR n e sl k s le =
    case actESubst Zero (Succ (Succ (Succ e))) n LEZero sl (termRepl (EApp (EVar (Succ (Succ (Succ k)))) (EVar (Succ Zero)))) (shiftE (Succ (Succ (Succ (Succ k)))) s) of
        Refl -> case actReplAtTerm n (Succ (Succ (Succ e))) sl (EApp (EVar (Succ (Succ (Succ k)))) (EVar (Succ Zero))) of
            Refl -> case actEAtApp n (Succ (Succ (Succ e))) sl (EVar (Succ (Succ (Succ k)))) (EVar (Succ Zero)) of
                Refl -> case actEAtVarLt n (Succ (Succ (Succ e))) sl (Succ (Succ (Succ k))) (LESucc (LESucc (LESucc le))) of
                    Refl -> case actEAtVarLt n (Succ (Succ (Succ e))) sl (Succ Zero) (LESucc (LESucc LEZero)) of
                        Refl -> case actEShift (Succ (Succ (Succ (Succ k)))) (Succ (Succ (Succ e))) n (LESucc (LESucc (LESucc le))) sl s of
                            Refl -> Refl

-- | The action on a retained case at depth @Succ e@. See Note [The list action on retained fixed points].
actNatCaseR ::
    foreach (n :: Nat) (e :: Nat) (sl :: SubList) (d :: Nat) (k :: Nat) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    LE (Succ k) e ->
    actEAt n (Succ e) sl (natCaseR d k q i co r z tm2 vis2 mp2 a2 s)
        :~: natCaseR
                d
                k
                (actTyAt n (Succ e) sl q)
                (actTyAt n e sl i)
                (actCoAt n (Succ e) sl co)
                (actTyAt n (Succ e) sl r)
                (actEAt n (Succ e) sl z)
                tm2
                vis2
                (actTyAt n (Succ e) sl mp2)
                (actTyAt n (Succ e) sl a2)
                (actEAt n (Succ (Succ (Succ e))) sl s)
actNatCaseR n e sl d k q i co r z tm2 vis2 mp2 a2 s le =
    case actEAtCaseR
        n
        (Succ e)
        sl
        q
        (shiftTy (Succ k) i)
        (EVar k)
        co
        r
        [ ECoLam (shiftTy (Succ k) i) (TPro d Zero [] []) (shiftE (Succ (Succ k)) z)
        , ELamR tm2 vis2 mp2 a2 (ECoLam (shiftTy Zero (shiftTy (Succ k) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR k s))
        ] of
        Refl -> case actEAtVarLt n (Succ e) sl k (leSuccR le) of
            Refl -> case actEsAtCons
                n
                (Succ e)
                sl
                (ECoLam (shiftTy (Succ k) i) (TPro d Zero [] []) (shiftE (Succ (Succ k)) z))
                [ELamR tm2 vis2 mp2 a2 (ECoLam (shiftTy Zero (shiftTy (Succ k) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR k s))] of
                Refl -> case actEsAtCons n (Succ e) sl (ELamR tm2 vis2 mp2 a2 (ECoLam (shiftTy Zero (shiftTy (Succ k) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR k s))) [] of
                    Refl -> case actEsAtNil n (Succ e) sl of
                        Refl -> case actEAtCoLam n (Succ e) sl (shiftTy (Succ k) i) (TPro d Zero [] []) (shiftE (Succ (Succ k)) z) of
                            Refl -> case actNatZeroIx n (Succ e) sl d of
                                Refl -> case actEShift (Succ (Succ k)) (Succ e) n (LESucc le) sl z of
                                    Refl -> case actEAtLamR n (Succ e) sl tm2 vis2 mp2 a2 (ECoLam (shiftTy Zero (shiftTy (Succ k) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR k s)) of
                                        Refl -> case actEAtCoLam n (Succ (Succ e)) sl (shiftTy Zero (shiftTy (Succ k) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR k s) of
                                            Refl -> case actTyShift Zero (Succ e) n LEZero sl (shiftTy (Succ k) i) of
                                                Refl -> case actTyShift (Succ k) e n le sl i of
                                                    Refl -> case actNatSuccIx n (Succ (Succ e)) sl d (LESucc LEZero) of
                                                        Refl -> case actNatStepR n e sl k s le of
                                                            Refl -> Refl

-- | The list action commutes with the retained fixed point.
actNatFixR ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    actEAt n c sl (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s)
        :~: natFixR
                d
                (actTyAt n c sl a)
                tm
                vis
                (actTyAt n (Succ c) sl mp)
                (actLamBs n (Succ c) sl bs)
                (actTyAt n (Succ (lamsLen (Succ c) bs)) sl q)
                (actTyAt n (lamsLen (Succ c) bs) sl i)
                (actCoAt n (Succ (lamsLen (Succ c) bs)) sl co)
                (actTyAt n (Succ (lamsLen (Succ c) bs)) sl r)
                (actEAt n (Succ (lamsLen (Succ c) bs)) sl z)
                tm2
                vis2
                (actTyAt n (Succ (lamsLen (Succ c) bs)) sl mp2)
                (actTyAt n (Succ (lamsLen (Succ c) bs)) sl a2)
                (actEAt n (Succ (Succ (Succ (lamsLen (Succ c) bs)))) sl s)
actNatFixR n c sl d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s =
    case actEAtFix n c sl a (ELamR tm vis mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s))) of
        Refl -> case actEAtLamR n (Succ c) sl tm vis mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s)) of
            Refl -> case actTyAtTCon n (Succ c) sl d of
                Refl -> case actLamsE n (Succ c) (Succ Zero) sl bs (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) (LESucc LEZero) of
                    Refl -> case lamsLenSucc (Succ c) bs of
                        Refl -> case lamsLenAct Zero n (Succ c) sl bs of
                            Refl -> case lamsLenSucc Zero bs of
                                Refl -> case actNatCaseR n (lamsLen (Succ c) bs) sl d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s (lamsLenMono (Succ Zero) (Succ c) bs (LESucc LEZero)) of
                                    Refl -> Refl
