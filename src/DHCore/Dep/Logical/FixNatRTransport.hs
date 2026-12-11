{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Ambient insertion and substitution on retained Peano recursors.
module DHCore.Dep.Logical.FixNatRTransport (
    shiftNatFixR,
    substNatFixR,
    shiftRetIhTy,
    substRetIhTy,
) where

import DHCore.Arith (LE (..), leRefl, leSuccR)
import DHCore.Dep.Lemmas (shiftInstE, shiftInstTy, shiftShiftE, shiftShiftRepl, shiftShiftTy, shiftSubstE, shiftSubstTy, substSubstE, substSubstTy)
import DHCore.Dep.Logical.FixNat (lamsLenMono, lamsLenShift, lamsLenSubst, lamsLenSucc, shiftLamsE, shiftReplLow, shiftReplNSucc, shiftShiftLamBs, shiftSubstLamBs, substLamsE)
import DHCore.Dep.Logical.FixNatSyntax (LamB, RetIhTy, lamsLen (..), natCaseR (..), natFixR (..), shiftIhTy (..), shiftLamBs (..), substLamBs (..))
import DHCore.Dep.Syntax (Co, Expr (..), Repl, RetVis, TermMode, Ty (..), instTm (..), shiftCo (..), shiftE (..), shiftRepl (..), shiftReplN (..), shiftTy (..), substCo (..), substE (..), substTy (..), termRepl (..))
import Data.List.Thinning.Dependent (shiftVarLtE, thickLtE)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Inserting an entry acts on each part of the retained fixed point at its own cutoff.
shiftNatFixR ::
    foreach (c :: Nat) (d :: Nat) (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    shiftE c (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s)
        :~: natFixR
                d
                (shiftTy c a)
                tm
                vis
                (shiftTy (Succ c) mp)
                (shiftLamBs (Succ c) bs)
                (shiftTy (Succ (lamsLen (Succ c) bs)) q)
                (shiftTy (lamsLen (Succ c) bs) i)
                (shiftCo (Succ (lamsLen (Succ c) bs)) co)
                (shiftTy (Succ (lamsLen (Succ c) bs)) r)
                (shiftE (Succ (lamsLen (Succ c) bs)) z)
                tm2
                vis2
                (shiftTy (Succ (lamsLen (Succ c) bs)) mp2)
                (shiftTy (Succ (lamsLen (Succ c) bs)) a2)
                (shiftE (Succ (Succ (Succ (lamsLen (Succ c) bs)))) s)
shiftNatFixR c d _ _ _ _ bs q i co r z tm2 vis2 mp2 a2 s =
    case shiftLamsE (Succ (Succ c)) (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) of
        Refl -> case shiftShiftLamBs @(Succ Zero) @(Succ c) (LESucc LEZero) bs of
            Refl -> case lamsLenShift (Succ (Succ c)) (Succ Zero) bs of
                Refl -> case lamsLenShift Zero (Succ c) bs of
                    Refl -> case lamsLenSucc c bs of
                        Refl -> case lamsLenSucc (Succ c) bs of
                            Refl -> case shiftNatCaseR (lamsLen Zero bs) (lamsLen c bs) (lamsLenMono Zero c bs LEZero) d q i co r z tm2 vis2 mp2 a2 s of
                                Refl -> Refl

-- | Shift the ambient context beyond the scrutinee and recursive binder.
shiftNatCaseR ::
    foreach (n :: Nat) (c :: Nat) ->
    LE n c ->
    foreach (d :: Nat) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    shiftE (Succ (Succ c)) (natCaseR d n q i co r z tm2 vis2 mp2 a2 s)
        :~: natCaseR
                d
                n
                (shiftTy (Succ (Succ c)) q)
                (shiftTy (Succ c) i)
                (shiftCo (Succ (Succ c)) co)
                (shiftTy (Succ (Succ c)) r)
                (shiftE (Succ (Succ c)) z)
                tm2
                vis2
                (shiftTy (Succ (Succ c)) mp2)
                (shiftTy (Succ (Succ c)) a2)
                (shiftE (Succ (Succ (Succ (Succ c)))) s)
shiftNatCaseR n c le _ _ i _ _ z _ _ _ _ s =
    case shiftVarLtE (LESucc (leSuccR le)) of
        Refl -> case shiftShiftTy @(Succ n) @(Succ c) (LESucc le) i of
            Refl -> case shiftShiftTy @Zero @(Succ (Succ c)) LEZero (shiftTy (Succ n) i) of
                Refl -> case shiftShiftE @(Succ (Succ n)) @(Succ (Succ c)) (LESucc (LESucc le)) z of
                    Refl -> case shiftInstE
                        Zero
                        (Succ (Succ (Succ (Succ c))))
                        LEZero
                        (termRepl (EApp (EVar (Succ (Succ (Succ n)))) (EVar (Succ Zero))))
                        (shiftE (Succ (Succ (Succ (Succ n)))) s) of
                        Refl -> case shiftVarLtE (LESucc (LESucc (LESucc (LESucc le)))) of
                            Refl -> case shiftVarLtE (LESucc (LESucc (LESucc (LESucc (leRefl c))))) of
                                Refl -> case shiftShiftE @(Succ (Succ (Succ (Succ n)))) @(Succ (Succ (Succ (Succ c)))) (LESucc (LESucc (LESucc (LESucc le)))) s of
                                    Refl -> Refl

-- | Substitute beyond the active scrutinee and recursive binder of the case.
substNatCaseR ::
    foreach (n :: Nat) (c :: Nat) ->
    LE n c ->
    foreach (rp :: Repl) (d :: Nat) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) (natCaseR d n q i co r z tm2 vis2 mp2 a2 s)
        :~: natCaseR
                d
                n
                (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) q)
                (substTy (Succ c) (shiftReplN (Succ n) rp) i)
                (substCo (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) co)
                (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) r)
                (substE (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) z)
                tm2
                vis2
                (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) mp2)
                (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) a2)
                (substE (Succ (Succ (Succ (Succ c)))) (shiftReplN (Succ (Succ (Succ (Succ n)))) rp) s)
substNatCaseR n c le rp _ _ i _ _ z _ _ _ _ s =
    case thickLtE (LESucc (leSuccR le)) of
        Refl -> case shiftReplLow (Succ n) (Succ n) (leRefl (Succ n)) rp of
            Refl -> case shiftSubstTy (Succ n) (Succ c) (LESucc le) (shiftReplN (Succ n) rp) i of
                Refl -> case shiftSubstTy Zero (Succ (Succ c)) LEZero (shiftReplN (Succ (Succ n)) rp) (shiftTy (Succ n) i) of
                    Refl -> case shiftReplLow (Succ (Succ n)) (Succ (Succ n)) (leRefl (Succ (Succ n))) rp of
                        Refl -> case shiftSubstE (Succ (Succ n)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftReplN (Succ (Succ n)) rp) z of
                            Refl -> case substSubstE
                                Zero
                                (Succ (Succ (Succ (Succ c))))
                                LEZero
                                (shiftReplN (Succ (Succ (Succ (Succ n)))) rp)
                                (termRepl (EApp (EVar (Succ (Succ (Succ n)))) (EVar (Succ Zero))))
                                (shiftE (Succ (Succ (Succ (Succ n)))) s) of
                                Refl -> case thickLtE (LESucc (LESucc (LESucc (LESucc le)))) of
                                    Refl -> case thickLtE (LESucc (LESucc (LESucc (LESucc (leRefl c))))) of
                                        Refl -> case shiftReplLow
                                            (Succ (Succ (Succ (Succ n))))
                                            (Succ (Succ (Succ (Succ n))))
                                            (leRefl (Succ (Succ (Succ (Succ n)))))
                                            rp of
                                            Refl -> case shiftSubstE
                                                (Succ (Succ (Succ (Succ n))))
                                                (Succ (Succ (Succ (Succ c))))
                                                (LESucc (LESucc (LESucc (LESucc le))))
                                                (shiftReplN (Succ (Succ (Succ (Succ n)))) rp)
                                                s of
                                                Refl -> Refl

-- | Substitution commutes with the retained fixed point.
substNatFixR ::
    foreach (c :: Nat) (rp :: Repl) (d :: Nat) (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE c rp (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s)
        :~: natFixR
                d
                (substTy c rp a)
                tm
                vis
                (substTy (Succ c) (shiftReplN (Succ Zero) rp) mp)
                (substLamBs (Succ c) (shiftReplN (Succ Zero) rp) bs)
                (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) q)
                (substTy (lamsLen (Succ c) bs) (shiftReplN (lamsLen (Succ Zero) bs) rp) i)
                (substCo (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) co)
                (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) r)
                (substE (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) z)
                tm2
                vis2
                (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) mp2)
                (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) a2)
                (substE (lamsLen (Succ (Succ (Succ (Succ c)))) bs) (shiftReplN (lamsLen (Succ (Succ (Succ (Succ Zero)))) bs) rp) s)
substNatFixR c rp d _ _ _ _ bs q i co r z tm2 vis2 mp2 a2 s =
    case substLamsE (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero rp)) (shiftLamBs (Succ Zero) bs) (natCaseR d (lamsLen Zero bs) q i co r z tm2 vis2 mp2 a2 s) of
        Refl -> case shiftShiftRepl @Zero @Zero LEZero rp of
            Refl -> case shiftSubstLamBs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero rp) bs of
                Refl -> case lamsLenShift (Succ (Succ c)) (Succ Zero) bs of
                    Refl -> case lamsLenShift Zero (Succ Zero) bs of
                        Refl -> case lamsLenSubst Zero (Succ c) (shiftRepl Zero rp) bs of
                            Refl -> case shiftReplNSucc (lamsLen Zero bs) (shiftRepl Zero rp) of
                                Refl -> case shiftReplNSucc (lamsLen Zero bs) rp of
                                    Refl -> case lamsLenSucc Zero bs of
                                        Refl -> case lamsLenSucc (Succ Zero) bs of
                                            Refl -> case lamsLenSucc (Succ (Succ Zero)) bs of
                                                Refl -> case lamsLenSucc (Succ (Succ (Succ Zero))) bs of
                                                    Refl -> case lamsLenSucc c bs of
                                                        Refl -> case lamsLenSucc (Succ c) bs of
                                                            Refl -> case lamsLenSucc (Succ (Succ c)) bs of
                                                                Refl -> case lamsLenSucc (Succ (Succ (Succ c))) bs of
                                                                    Refl -> case substNatCaseR (lamsLen Zero bs) (lamsLen c bs) (lamsLenMono Zero c bs LEZero) rp d q i co r z tm2 vis2 mp2 a2 s of
                                                                        Refl -> Refl

-- | An ambient weakening passes the shifts of the codomain's context.
shiftIhTyComm ::
    foreach (n :: Nat) (c :: Nat) ->
    LE (Succ Zero) c ->
    foreach (t :: Ty) ->
    shiftTy (plus n c) (shiftIhTy n t) :~: shiftIhTy n (shiftTy c t)
shiftIhTyComm Zero _ _ _ = Refl
shiftIhTyComm (Succ n) c le t =
    case shiftShiftTy @(Succ Zero) @(plus n c) (leShiftIh n c le) (shiftIhTy n t) of
        Refl -> case shiftIhTyComm n c le t of Refl -> Refl

-- | The ambient cutoff remains past the retained index after each shift.
leShiftIh :: foreach (n :: Nat) (c :: Nat) -> LE (Succ Zero) c -> LE (Succ Zero) (plus n c)
leShiftIh Zero _ le = le
leShiftIh (Succ n) c le = leSuccR (leShiftIh n c le)

-- | Shift the ambient context of the type of the induction hypothesis.
shiftRetIhTy ::
    foreach (n :: Nat) (c :: Nat) (b :: Ty) ->
    shiftTy (Succ (Succ (plus n (Succ c)))) (RetIhTy n b) :~: RetIhTy n (shiftTy (Succ c) b)
shiftRetIhTy n c b =
    case shiftShiftTy @Zero @(Succ (plus n (Succ c)))
        LEZero
        (instTm (shiftIhTy (Succ (Succ n)) b) (EVar Zero)) of
        Refl -> case shiftInstTy Zero (Succ (plus n (Succ c))) LEZero (termRepl (EVar Zero)) (shiftIhTy (Succ (Succ n)) b) of
            Refl -> case shiftIhTyComm (Succ (Succ n)) (Succ c) (LESucc LEZero) b of
                Refl -> Refl

{- | Substitution in the ambient context passes the shifts beneath the
codomain's retained binder.
-}
substIhTyComm ::
    foreach (n :: Nat) (c :: Nat) ->
    LE (Succ Zero) c ->
    foreach (rp :: Repl) (t :: Ty) ->
    substTy (plus n c) (shiftReplN (Succ n) rp) (shiftIhTy n t)
        :~: shiftIhTy n (substTy c (shiftRepl Zero rp) t)
substIhTyComm Zero _ _ _ _ = Refl
substIhTyComm (Succ n) c le rp t =
    case shiftReplLow (Succ Zero) (Succ n) (LESucc LEZero) rp of
        Refl -> case shiftSubstTy (Succ Zero) (plus n c) (leShiftIh n c le) (shiftReplN (Succ n) rp) (shiftIhTy n t) of
            Refl -> case substIhTyComm n c le rp t of
                Refl -> Refl

{- | Substitute a variable of the ambient context in the type of the
induction hypothesis. The equation and predecessor positions stay fixed.
-}
substRetIhTy ::
    foreach (n :: Nat) (c :: Nat) (rp :: Repl) (b :: Ty) ->
    substTy (Succ (Succ (plus n (Succ c)))) (shiftReplN (Succ (Succ (Succ n))) rp) (RetIhTy n b)
        :~: RetIhTy n (substTy (Succ c) (shiftRepl Zero rp) b)
substRetIhTy n c rp b =
    case shiftSubstTy
        Zero
        (Succ (plus n (Succ c)))
        LEZero
        (shiftReplN (Succ (Succ n)) rp)
        (instTm (shiftIhTy (Succ (Succ n)) b) (EVar Zero)) of
        Refl -> case substSubstTy Zero (Succ (plus n (Succ c))) LEZero (shiftReplN (Succ (Succ n)) rp) (termRepl (EVar Zero)) (shiftIhTy (Succ (Succ n)) b) of
            Refl -> case substIhTyComm (Succ (Succ n)) (Succ c) (LESucc LEZero) rp b of
                Refl -> Refl
