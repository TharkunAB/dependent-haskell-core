{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The list action on the syntax of recursor-shaped fixed points (PLAN.md,
Slice 15, D1, step 3).

See Note [The list action on recursor-shaped fixed points].
-}
module DHCore.Dep.Logical.FixNatAct (
    -- * Action lemmas on the syntax
    actEAtFix,
    actTyAtTCon,
    actReplAtTerm,
    actEAtVarLt,

    -- * The leading lambdas
    actLamBs (..),
    lamsLenAct,
    actLamsE,

    -- * The fixed point
    actNatCaseAt,
    actNatFixN,

    -- * Closing
    closeLamBsAct,
    closeNatFixN,
) where

import DHCore.Arith (LE (..), LTNat, leSuccR, shiftVarLt, thickLt)
import DHCore.Dep.Logical.FixNat (LamB (..), closeLamBs (..), lamsE (..), lamsLen (..), lamsLenMono, lamsLenSucc, natCaseN (..), natFixN (..), shiftLamBs (..))
import DHCore.Dep.Logical.NbE (SubList (..), closeEAt (..), closeTAt (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEShift, actReplAt (..), actReplAtCoh, actTyAt (..), actTyShift, closeEAtEq, closeTAtEq)
import DHCore.Dep.Logical.SubActionCompE (actESubst)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtCase, actEAtLam, actEAtVarZero, actEsAtCons, actEsAtNil)
import DHCore.Dep.Logical.SubstCompose (actCoRefl, actRArgNom, actTyUnit)
import DHCore.Dep.Reflect (shiftCohEvidence (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [The list action on recursor-shaped fixed points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'actNatFixN' pushes the list action @actEAt n c sl@ through the syntax of
'natFixN'. The result is 'natFixN' again, with each part under the action at
its own depth. Let @k = lamsLen Zero bs@ be the number of leading lambdas.

  * The annotation @a@ of the fixed point is at depth @c@.
  * The annotation @mp@ of the scrutinee lambda is at depth @c + 1@.
  * Binder @j@ of @bs@ is at depth @c + 1 + j@ ('actLamBs'). In the term,
    'shiftLamBs' shifts binder @j@ at the cutoff @1 + j@, and the binder
    is at depth @c + 2 + j@. 'actTyShift' moves the action past this
    shift ('actLamsE').
  * The case is at depth @c + 2 + k@. The scrutinee @EVar k@ is below that
    depth, so the action fixes it ('actEAtVarLt').
  * The zero branch @z@ is at depth @c + 1 + k@. In the term it is shifted
    at the cutoff @k + 1@ ('actEShift').
  * The step body @s@ is at depth @c + 3 + k@. In the term it is shifted at
    the cutoff @k + 3@, and the recursive call @EVar (k + 2)@ and the
    predecessor @EVar 0@ replace its variable 0.

'actNatCaseAt' states the case at the depth @Succ e@ with @Succ k <= e@.
'actNatFixN' takes @e = lamsLen (Succ c) bs@, and 'lamsLenSucc' gives
@lamsLen (Succ (Succ c)) bs = Succ e@.
-}

-- | The list action on 'EFix'.
actEAtFix :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (a :: Ty) (e :: Expr) -> actEAt n c sl (EFix a e) :~: EFix (actTyAt n c sl a) (actEAt n (Succ c) sl e)
actEAtFix Zero _ SLNil _ _ = Refl
actEAtFix (Succ n) c SLNil a e = case actEAtFix n c SLNil a e of Refl -> Refl
actEAtFix n c (SLCons k0 e0 rest) a e =
    case actEAtFix n (Succ c) rest a e of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

-- | The list action fixes a datatype without arguments.
actTyAtTCon :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) -> actTyAt n c sl (TCon d) :~: TCon d
actTyAtTCon Zero _ SLNil _ = Refl
actTyAtTCon (Succ n) c SLNil d = case actTyAtTCon n c SLNil d of Refl -> Refl
actTyAtTCon n c (SLCons _ _ rest) d = case actTyAtTCon n (Succ c) rest d of Refl -> Refl

-- | The list action on the replacement of a term.
actReplAtTerm :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (x :: Expr) -> actReplAt n c sl (termRepl x) :~: termRepl (actEAt n c sl x)
actReplAtTerm n c sl x =
    case actReplAtCoh n c sl (RANom (CoRefl unitBody)) x of
        Refl -> case actRArgNom n c sl (CoRefl unitBody) of
            Refl -> case actCoRefl n c sl unitBody of
                Refl -> case actTyUnit n c sl of
                    Refl -> Refl

-- | The list action fixes a variable below the cutoff.
actEAtVarLt :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (x :: Nat) -> LTNat x c -> actEAt n c sl (EVar x) :~: EVar x
actEAtVarLt Zero _ SLNil _ _ = Refl
actEAtVarLt (Succ n) c SLNil x lt =
    case actEAtVarLt n c SLNil x lt of
        Refl -> case shiftVarLt c x lt of Refl -> Refl
actEAtVarLt n c (SLCons _ _ rest) x lt =
    case actEAtVarLt n (Succ c) rest x (leSuccR lt) of
        Refl -> case thickLt c x lt of Refl -> Refl

-- | The list action on each binder of a telescope. Binder @j@ is at depth @c + j@.
actLamBs :: Nat -> Nat -> SubList -> List LamB -> List LamB
actLamBs _ _ _ [] = []
actLamBs n c sl (MkLamB tm mp a : bs) = MkLamB tm (actTyAt n c sl mp) (actTyAt n c sl a) : actLamBs n (Succ c) sl bs

-- | 'actLamBs' keeps the length.
lamsLenAct :: foreach (m :: Nat) (n :: Nat) (c :: Nat) (sl :: SubList) (bs :: List LamB) -> lamsLen m (actLamBs n c sl bs) :~: lamsLen m bs
lamsLenAct _ _ _ _ [] = Refl
lamsLenAct m n c sl (MkLamB _ _ _ : bs) = lamsLenAct (Succ m) n (Succ c) sl bs

{- | The list action on leading lambdas whose binders are shifted at the
cutoff @i <= c@. See Note [The list action on recursor-shaped fixed points].
-}
actLamsE ::
    foreach (n :: Nat) (c :: Nat) (i :: Nat) (sl :: SubList) (bs :: List LamB) (b :: Expr) ->
    LE i c ->
    actEAt n (Succ c) sl (lamsE (shiftLamBs i bs) b) :~: lamsE (shiftLamBs i (actLamBs n c sl bs)) (actEAt n (lamsLen (Succ c) bs) sl b)
actLamsE _ _ _ _ [] _ _ = Refl
actLamsE n c i sl (MkLamB tm mp a : bs) b le =
    case actEAtLam n (Succ c) sl tm (shiftTy i mp) (shiftTy i a) (lamsE (shiftLamBs (Succ i) bs) b) of
        Refl -> case actTyShift i c n le sl mp of
            Refl -> case actTyShift i c n le sl a of
                Refl -> case actLamsE n (Succ c) (Succ i) sl bs b (LESucc le) of
                    Refl -> Refl

{- | 'natCaseN' under the list action at the depth @Succ e@, with the
scrutinee @k@ below @e@. See Note [The list action on recursor-shaped fixed
points].
-}
actNatCaseAt ::
    foreach (n :: Nat) (e :: Nat) (sl :: SubList) (k :: Nat) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    LE (Succ k) e ->
    actEAt n (Succ e) sl (natCaseN k q r z tm2 mp2 a2 s)
        :~: natCaseN k (actTyAt n (Succ e) sl q) (actTyAt n (Succ e) sl r) (actEAt n e sl z) tm2 (actTyAt n (Succ e) sl mp2) (actTyAt n (Succ e) sl a2) (actEAt n (Succ (Succ e)) sl s)
actNatCaseAt n e sl k q r z tm2 mp2 a2 s le =
    case actEAtCase n (Succ e) sl q (EVar k) r [shiftE (Succ k) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ k))) (EVar Zero))) (shiftE (Succ (Succ (Succ k))) s))] of
        Refl -> case actEsAtCons n (Succ e) sl (shiftE (Succ k) z) [ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ k))) (EVar Zero))) (shiftE (Succ (Succ (Succ k))) s))] of
            Refl -> case actEsAtCons n (Succ e) sl (ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ k))) (EVar Zero))) (shiftE (Succ (Succ (Succ k))) s))) [] of
                Refl -> case actEsAtNil n (Succ e) sl of
                    Refl -> case actEAtLam n (Succ e) sl tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ k))) (EVar Zero))) (shiftE (Succ (Succ (Succ k))) s)) of
                        Refl -> case actEAtVarLt n (Succ e) sl k (leSuccR le) of
                            Refl -> case actEShift (Succ k) e n le sl z of
                                Refl -> case actESubst Zero (Succ (Succ e)) n LEZero sl (termRepl (EApp (EVar (Succ (Succ k))) (EVar Zero))) (shiftE (Succ (Succ (Succ k))) s) of
                                    Refl -> case actReplAtTerm n (Succ (Succ e)) sl (EApp (EVar (Succ (Succ k))) (EVar Zero)) of
                                        Refl -> case actEAtApp n (Succ (Succ e)) sl (EVar (Succ (Succ k))) (EVar Zero) of
                                            Refl -> case actEAtVarLt n (Succ (Succ e)) sl (Succ (Succ k)) (LESucc (LESucc le)) of
                                                Refl -> case actEAtVarZero n (Succ e) sl of
                                                    Refl -> case actEShift (Succ (Succ (Succ k))) (Succ (Succ e)) n (LESucc (LESucc le)) sl s of
                                                        Refl -> Refl

-- | The scrutinee @lamsLen Zero bs@ is below the depth of the zero branch.
leLamsLen :: foreach (c :: Nat) (bs :: List LamB) -> LE (Succ (lamsLen Zero bs)) (lamsLen (Succ c) bs)
leLamsLen c bs = case lamsLenSucc Zero bs of
    Refl -> lamsLenMono (Succ Zero) (Succ c) bs (LESucc LEZero)

{- | 'natFixN' under the list action. See Note [The list action on
recursor-shaped fixed points].
-}
actNatFixN ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) (a :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    actEAt n c sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)
        :~: natFixN
                d
                (actTyAt n c sl a)
                tm
                (actTyAt n (Succ c) sl mp)
                (actLamBs n (Succ c) sl bs)
                (actTyAt n (lamsLen (Succ (Succ c)) bs) sl q)
                (actTyAt n (lamsLen (Succ (Succ c)) bs) sl r)
                (actEAt n (lamsLen (Succ c) bs) sl z)
                tm2
                (actTyAt n (lamsLen (Succ (Succ c)) bs) sl mp2)
                (actTyAt n (lamsLen (Succ (Succ c)) bs) sl a2)
                (actEAt n (Succ (lamsLen (Succ (Succ c)) bs)) sl s)
actNatFixN n c sl d a tm mp bs q r z tm2 mp2 a2 s =
    case actEAtFix n c sl a (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s))) of
        Refl -> case actEAtLam n (Succ c) sl tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)) of
            Refl -> case actTyAtTCon n (Succ c) sl d of
                Refl -> case actLamsE n (Succ c) (Succ Zero) sl bs (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s) (LESucc LEZero) of
                    Refl -> case lamsLenSucc (Succ c) bs of
                        Refl -> case lamsLenAct Zero n (Succ c) sl bs of
                            Refl -> case actNatCaseAt n (lamsLen (Succ c) bs) sl (lamsLen Zero bs) q r z tm2 mp2 a2 s (leLamsLen c bs) of
                                Refl -> Refl

-- | 'closeLamBs' is the list action at depth zero.
closeLamBsAct :: foreach (c :: Nat) (sl :: SubList) (bs :: List LamB) -> closeLamBs c sl bs :~: actLamBs Zero c sl bs
closeLamBsAct _ _ [] = Refl
closeLamBsAct c sl (MkLamB _ mp a : bs) =
    case closeTAtEq c sl mp of
        Refl -> case closeTAtEq c sl a of
            Refl -> case closeLamBsAct (Succ c) sl bs of
                Refl -> Refl

{- | Closing commutes with 'natFixN': 'actNatFixN' at depth zero. See Note
[Syntax operations on recursor-shaped fixed points] in
"DHCore.Dep.Logical.FixNat".
-}
closeNatFixN ::
    foreach (c :: Nat) (sl :: SubList) (d :: Nat) (a :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    closeEAt c sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)
        :~: natFixN
                d
                (closeTAt c sl a)
                tm
                (closeTAt (Succ c) sl mp)
                (closeLamBs (Succ c) sl bs)
                (closeTAt (lamsLen (Succ (Succ c)) bs) sl q)
                (closeTAt (lamsLen (Succ (Succ c)) bs) sl r)
                (closeEAt (lamsLen (Succ c) bs) sl z)
                tm2
                (closeTAt (lamsLen (Succ (Succ c)) bs) sl mp2)
                (closeTAt (lamsLen (Succ (Succ c)) bs) sl a2)
                (closeEAt (lamsLen (Succ (Succ (Succ c))) bs) sl s)
closeNatFixN c sl d a tm mp bs q r z tm2 mp2 a2 s =
    case closeEAtEq c sl (natFixN d a tm mp bs q r z tm2 mp2 a2 s) of
        Refl -> case actNatFixN Zero c sl d a tm mp bs q r z tm2 mp2 a2 s of
            Refl -> case closeTAtEq c sl a of
                Refl -> case closeTAtEq (Succ c) sl mp of
                    Refl -> case closeLamBsAct (Succ c) sl bs of
                        Refl -> case closeTAtEq (lamsLen (Succ (Succ c)) bs) sl q of
                            Refl -> case closeTAtEq (lamsLen (Succ (Succ c)) bs) sl r of
                                Refl -> case closeEAtEq (lamsLen (Succ c) bs) sl z of
                                    Refl -> case closeTAtEq (lamsLen (Succ (Succ c)) bs) sl mp2 of
                                        Refl -> case closeTAtEq (lamsLen (Succ (Succ c)) bs) sl a2 of
                                            Refl -> case lamsLenSucc (Succ (Succ c)) bs of
                                                Refl -> case closeEAtEq (lamsLen (Succ (Succ (Succ c))) bs) sl s of
                                                    Refl -> Refl
