{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The branch substitutions of a retained Peano case.
module DHCore.Dep.Logical.FixNatRUnfold (
    actNatCaseR,
    natZeroEqR,
    natSuccEqR,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatAct (actReplAtTerm)
import DHCore.Dep.Logical.FixNatRAct (actNatSuccIx, actNatZeroIx)
import DHCore.Dep.Logical.FixNatSyntax (natCaseR (..), natStepBodyR (..))
import DHCore.Dep.Logical.NbE (DummyK, SubList (..))
import DHCore.Dep.Logical.Open.FixNatN (actEAtPos, actEAtPosF, dropEF, dropTyF)
import DHCore.Dep.Logical.SubAction (actCoAt (..), actEAt (..), actEShift, actTyAt (..), actTyShift, lenSL (..))
import DHCore.Dep.Logical.SubActionCompE (actESubst)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtCaseR, actEAtCoLam, actEAtLamR, actEsAtCons, actEsAtNil)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), RetVis, TermMode (..), Ty (..), coerRepl (..), shiftE (..), shiftRepl (..), shiftTy (..), substE (..), termRepl (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusComm, plusSucc, plusZero)
import Data.Type.Equality ((:~:) (Refl))

-- | A prefix of length one increases the offset by one.
plusOneL :: foreach (k :: Nat) -> plus (Succ Zero) k :~: Succ k
plusOneL k = case plusComm (Succ Zero) k of
    Refl -> case plusSucc k Zero of
        Refl -> case plusZero k of Refl -> Refl

{- | Unfold the list action on the case at the foot of the telescope.
The fixed point is at the end of @ys ++ [w, f]@ and is absent from the
scope of the case index.
-}
actNatCaseR ::
    foreach (n :: Nat) (ys :: SubList) (w :: Expr) (f :: Expr) (sl :: SubList) (d :: Nat) (q :: Ty) (i :: Ty) (co :: Co) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (vis2 :: RetVis) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    actEAt n Zero (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) (natCaseR d (lenSL ys) q i co r z tm2 vis2 mp2 a2 s)
        :~: ECaseR
                (actTyAt n Zero (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) q)
                (actTyAt n Zero (appSL ys (SLCons DummyK w sl)) i)
                w
                (actCoAt n Zero (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) co)
                (actTyAt n Zero (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) r)
                [ ECoLam
                    (actTyAt n Zero (appSL ys (SLCons DummyK w sl)) i)
                    (TPro d Zero [] [])
                    (actEAt n (Succ Zero) (appSL ys (SLCons DummyK w sl)) z)
                , ELamR
                    tm2
                    vis2
                    (actTyAt n Zero (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) mp2)
                    (actTyAt n Zero (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) a2)
                    ( ECoLam
                        (shiftTy Zero (actTyAt n Zero (appSL ys (SLCons DummyK w sl)) i))
                        (TPro d (Succ Zero) [] [TVar Zero])
                        (actEAt n (Succ (Succ Zero)) (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) (natStepBodyR (lenSL ys) s))
                    )
                ]
actNatCaseR n ys w f sl d q i co r z tm2 vis2 mp2 a2 s =
    case actEAtCaseR
        n
        Zero
        (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl)))
        q
        (shiftTy (Succ (lenSL ys)) i)
        (EVar (lenSL ys))
        co
        r
        [ ECoLam (shiftTy (Succ (lenSL ys)) i) (TPro d Zero [] []) (shiftE (Succ (Succ (lenSL ys))) z)
        , ELamR tm2 vis2 mp2 a2 (ECoLam (shiftTy Zero (shiftTy (Succ (lenSL ys)) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR (lenSL ys) s))
        ] of
        Refl -> case actEAtPos n ys (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl) of
            Refl -> case actEsAtCons
                n
                Zero
                (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl)))
                (ECoLam (shiftTy (Succ (lenSL ys)) i) (TPro d Zero [] []) (shiftE (Succ (Succ (lenSL ys))) z))
                [ELamR tm2 vis2 mp2 a2 (ECoLam (shiftTy Zero (shiftTy (Succ (lenSL ys)) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR (lenSL ys) s))] of
                Refl -> case actEsAtCons n Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) (ELamR tm2 vis2 mp2 a2 (ECoLam (shiftTy Zero (shiftTy (Succ (lenSL ys)) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR (lenSL ys) s))) [] of
                    Refl -> case actEsAtNil n Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) of
                        Refl -> case actEAtCoLam n Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) (shiftTy (Succ (lenSL ys)) i) (TPro d Zero [] []) (shiftE (Succ (Succ (lenSL ys))) z) of
                            Refl -> case actNatZeroIx n Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) d of
                                Refl -> case plusOneL (Succ (lenSL ys)) of
                                    Refl -> case dropEF n (Succ Zero) ys (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl z of
                                        Refl -> case actEAtLamR n Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) tm2 vis2 mp2 a2 (ECoLam (shiftTy Zero (shiftTy (Succ (lenSL ys)) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR (lenSL ys) s)) of
                                            Refl -> case actEAtCoLam n (Succ Zero) (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) (shiftTy Zero (shiftTy (Succ (lenSL ys)) i)) (TPro d (Succ Zero) [] [TVar Zero]) (natStepBodyR (lenSL ys) s) of
                                                Refl -> case actTyShift Zero Zero n LEZero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) (shiftTy (Succ (lenSL ys)) i) of
                                                    Refl -> case dropTyF n Zero ys (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl i of
                                                        Refl -> case actNatSuccIx n (Succ Zero) (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) d (LESucc LEZero) of
                                                            Refl -> Refl

-- | Place the case equation at the head of the zero branch's substitution.
natZeroEqR ::
    foreach (n :: Nat) (sl :: SubList) (co :: Co) (z :: Expr) ->
    substE Zero (coerRepl co) (actEAt n (Succ Zero) sl z)
        :~: actEAt n Zero (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl) z
natZeroEqR _ _ _ _ = Refl

{- | Substitute the predecessor and equation, then identify the recursive
call with the induction hypothesis. The final environment has @ih@,
the equation, the predecessor, the telescope and the scrutinee.
-}
natSuccEqR ::
    foreach (n :: Nat) (ys :: SubList) (w :: Expr) (f :: Expr) (sl :: SubList) (p :: Expr) (co :: Co) (s :: Expr) ->
    substE
        Zero
        (coerRepl co)
        ( substE
            (Succ Zero)
            (shiftRepl Zero (termRepl p))
            (actEAt n (Succ (Succ Zero)) (appSL ys (SLCons DummyK w (SLCons DummyK f sl))) (natStepBodyR (lenSL ys) s))
        )
        :~: actEAt n Zero (SLCons DummyK (EApp f p) (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) (SLCons DummyK p (appSL ys (SLCons DummyK w sl))))) s
natSuccEqR n ys w f sl p co s =
    case shiftReflect Zero p of
        Refl -> case actESubst
            Zero
            Zero
            n
            LEZero
            (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl)))))
            (termRepl (EApp (EVar (Succ (Succ (Succ (lenSL ys))))) (EVar (Succ Zero))))
            (shiftE (Succ (Succ (Succ (Succ (lenSL ys))))) s) of
            Refl -> case actReplAtTerm
                n
                Zero
                (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl)))))
                (EApp (EVar (Succ (Succ (Succ (lenSL ys))))) (EVar (Succ Zero))) of
                Refl -> case actEAtApp
                    n
                    Zero
                    (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl)))))
                    (EVar (Succ (Succ (Succ (lenSL ys)))))
                    (EVar (Succ Zero)) of
                    Refl -> case actEAtPosF n (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p ys)) w f sl of
                        Refl -> case actEAtPos n (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) SLNil) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl))) of
                            Refl -> case plusOneL (Succ (Succ (Succ (lenSL ys)))) of
                                Refl -> case dropEF n (Succ Zero) (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p ys)) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f sl s of
                                    Refl -> Refl
