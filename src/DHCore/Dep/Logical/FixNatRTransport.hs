{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Ambient insertion and substitution on retained Peano recursors.
module DHCore.Dep.Logical.FixNatRTransport (
    shiftNatFixR,
    substNatFixR,
) where

import DHCore.Arith (LE (..), leRefl, leSuccR)
import Data.List.Thinning.Dependent (thickLtE)
import DHCore.Dep.Lemmas (shiftShiftRepl, shiftSubstE, shiftSubstTy, substSubstE)
import DHCore.Dep.Logical.FixNat (lamsLenShift, lamsLenSubst, lamsLenSucc, lamsLenMono, shiftReplLow, shiftReplNSucc, shiftSubstLamBs, substLamsE)
import DHCore.Dep.Logical.FixNatAct (actLamBs (..))
import DHCore.Dep.Logical.FixNatRAct (actNatFixR)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsLen (..), natCaseR (..), natFixR (..), shiftLamBs (..), substLamBs (..))
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.SubAction (actCoAt (..), actEAt (..), actTyAt (..))
import DHCore.Dep.Syntax (Co, Expr (..), Repl, RetVis, TermMode, Ty (..), shiftCo (..), shiftE (..), shiftRepl (..), shiftReplN (..), shiftTy (..), substCo (..), substE (..), substTy (..), termRepl (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Inserting an entry acts on each part of the retained fixed point at its own cutoff.
shiftNatFixR ::
    foreach (c :: Nat) (d :: Nat) (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    shiftE c (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s)
        :~: natFixR
            d (shiftTy c a) tm vis (shiftTy (Succ c) mp)
            (shiftLamBs (Succ c) bs)
            (shiftTy (Succ (lamsLen (Succ c) bs)) q)
            (shiftTy (lamsLen (Succ c) bs) i)
            (shiftCo (Succ (lamsLen (Succ c) bs)) co)
            (shiftTy (Succ (lamsLen (Succ c) bs)) r)
            (shiftE (Succ (lamsLen (Succ c) bs)) z)
            tm2 vis2
            (shiftTy (Succ (lamsLen (Succ c) bs)) mp2)
            (shiftTy (Succ (lamsLen (Succ c) bs)) a2)
            (shiftE (Succ (Succ (Succ (lamsLen (Succ c) bs)))) s)
shiftNatFixR c d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s =
    case actNatFixR (Succ Zero) c SLNil d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s of
        Refl -> case shiftActLamBs (Succ c) bs of Refl -> Refl

-- | With the empty substitution, the list action shifts the ambient scope.
shiftActLamBs :: foreach (c :: Nat) (bs :: List LamB) -> actLamBs (Succ Zero) c SLNil bs :~: shiftLamBs c bs
shiftActLamBs _ [] = Refl
shiftActLamBs c (MkLamB _ _ _ : bs) = case shiftActLamBs (Succ c) bs of Refl -> Refl

-- | Substitute beyond the active scrutinee and recursive binder of the case.
substNatCaseR ::
    foreach (n :: Nat) (c :: Nat) ->
    LE n c ->
    foreach (rp :: Repl) (d :: Nat) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) (natCaseR d n q i co r z tm2 vis2 mp2 a2 s)
        :~: natCaseR d n
            (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) q)
            (substTy (Succ c) (shiftReplN (Succ n) rp) i)
            (substCo (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) co)
            (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) r)
            (substE (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) z)
            tm2 vis2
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
                            Refl -> case substSubstE Zero (Succ (Succ (Succ (Succ c)))) LEZero
                                (shiftReplN (Succ (Succ (Succ (Succ n)))) rp)
                                (termRepl (EApp (EVar (Succ (Succ (Succ n)))) (EVar (Succ Zero))))
                                (shiftE (Succ (Succ (Succ (Succ n)))) s) of
                                Refl -> case thickLtE (LESucc (LESucc (LESucc (LESucc le)))) of
                                    Refl -> case thickLtE (LESucc (LESucc (LESucc (LESucc (leRefl c))))) of
                                        Refl -> case shiftReplLow (Succ (Succ (Succ (Succ n)))) (Succ (Succ (Succ (Succ n))))
                                            (leRefl (Succ (Succ (Succ (Succ n))))) rp of
                                            Refl -> case shiftSubstE (Succ (Succ (Succ (Succ n)))) (Succ (Succ (Succ (Succ c))))
                                                (LESucc (LESucc (LESucc (LESucc le)))) (shiftReplN (Succ (Succ (Succ (Succ n)))) rp) s of
                                                Refl -> Refl

-- | Substitution commutes with the retained fixed point.
substNatFixR ::
    foreach (c :: Nat) (rp :: Repl) (d :: Nat) (a :: Ty) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (bs :: List LamB) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE c rp (natFixR d a tm vis mp bs q i co r z tm2 vis2 mp2 a2 s)
        :~: natFixR d (substTy c rp a) tm vis
            (substTy (Succ c) (shiftReplN (Succ Zero) rp) mp)
            (substLamBs (Succ c) (shiftReplN (Succ Zero) rp) bs)
            (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) q)
            (substTy (lamsLen (Succ c) bs) (shiftReplN (lamsLen (Succ Zero) bs) rp) i)
            (substCo (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) co)
            (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) r)
            (substE (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) z)
            tm2 vis2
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
