{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Weakening the target of a list]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A weakening of the target context by one new entry at its head makes every
target variable move up by one. 'shiftSL' shifts the replacements of a list at
cutoff 'Zero'. The law, for the sorts Kind, Ty, Expr and RArg and for
'Entry' ('actEntryShift'), is

  actXAt (Succ n) c (shiftSL sl) x = shiftX c (actXAt n c sl x)

The target length is explicit: it grows from @n@ to @Succ n@. The new
target variable lies at index @c@ of the result, because the target
variables of the action at cutoff @c@ start at index @c@.

Hand check, by induction on @sl@. The nil clause is
@shiftXAtN (Succ n) c x = shiftX c (shiftXAtN n c x)@, which is the
definition. For @SLCons k0 e0 rest@ write @R = cohEvidence (shiftRArgN c k0)
(shiftEN c e0)@ and @z = actXAt n (Succ c) rest x@. The left side is
@substX c R' (actXAt (Succ n) (Succ c) (shiftSL rest) x)@ with
@R' = cohEvidence (shiftRArgN c (shiftRArg 0 k0)) (shiftEN c (shiftE 0 e0))@.
By the induction hypothesis at @Succ c@ the inner term is @shiftX (Succ c) z@.
'shiftInst' at @j = c@ gives
@shiftX c (substX c R z) = substX c (shiftRepl c R) (shiftX (Succ c) z)@.
The two replacements agree, because @shiftRepl c R = R'@
('shiftReplSL'): 'shiftCohEvidence' shifts both parts, and
@shiftE c (shiftEN c e) = shiftEN c (shiftE 0 e)@ ('shiftEShiftEN'): both
sides are @shiftEN (Succ c) e@, by 'shiftShiftEN' at @i = c@ and by the
commutation of the shifts at cutoff 'Zero' ('shiftENShift0').

The commutation of a weakening at position @i <= n@ is not needed here.
It follows from this law at @i = 0@ and the weakening of the typed list.
-}
module DHCore.Dep.Logical.SubActionWk (
    shiftSL (..),
    shiftENShift0 (..),
    shiftRArgNShift0 (..),
    shiftEShiftEN (..),
    shiftRArgShiftRArgN (..),
    shiftReplSL (..),
    actKindShiftSL (..),
    actTyShiftSL (..),
    actEShiftSL (..),
    actRArgShiftSL (..),
    actEntryShift (..),
) where

import DHCore.Arith (leRefl)
import DHCore.Dep.Lemmas
import DHCore.Dep.Logical.NbE (SubList (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Reflect (shiftCohEvidence (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing (Entry (..), shiftEntry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Shift the replacements of a list at cutoff 'Zero'.
shiftSL :: SubList -> SubList
shiftSL SLNil = SLNil
shiftSL (SLCons k0 e0 rest) = SLCons (shiftRArg Zero k0) (shiftE Zero e0) (shiftSL rest)

-- | Iterated shifts at cutoff 'Zero' commute with one more such shift.
shiftENShift0 :: foreach (c :: Nat) (e :: Expr) -> shiftEN c (shiftE Zero e) :~: shiftE Zero (shiftEN c e)
shiftENShift0 Zero _ = Refl
shiftENShift0 (Succ c) e = case shiftENShift0 c e of Refl -> Refl

-- | 'shiftENShift0' for 'RArg'.
shiftRArgNShift0 :: foreach (c :: Nat) (k :: RArg) -> shiftRArgN c (shiftRArg Zero k) :~: shiftRArg Zero (shiftRArgN c k)
shiftRArgNShift0 Zero _ = Refl
shiftRArgNShift0 (Succ c) k = case shiftRArgNShift0 c k of Refl -> Refl

-- | Shifting at cutoff @c@ after @c@ shifts at 'Zero' is @c@ shifts of the shifted term.
shiftEShiftEN :: foreach (c :: Nat) (e :: Expr) -> shiftE c (shiftEN c e) :~: shiftEN c (shiftE Zero e)
shiftEShiftEN c e = case shiftShiftEN c c (leRefl c) e of
    Refl -> case shiftENShift0 c e of Refl -> Refl

-- | 'shiftEShiftEN' for 'RArg'.
shiftRArgShiftRArgN :: foreach (c :: Nat) (k :: RArg) -> shiftRArg c (shiftRArgN c k) :~: shiftRArgN c (shiftRArg Zero k)
shiftRArgShiftRArgN c k = case shiftShiftRArgN c c (leRefl c) k of
    Refl -> case shiftRArgNShift0 c k of Refl -> Refl

-- | The shift of a replacement of the list at cutoff @c@ is the replacement of the shifted list.
shiftReplSL :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> shiftRepl c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) :~: (cohEvidence (shiftRArgN c (shiftRArg Zero k0)) (shiftEN c (shiftE Zero e0)))
shiftReplSL c k0 e0 =
    case shiftCohEvidence c (shiftRArgN c k0) (shiftEN c e0) of
        Refl -> case shiftRArgShiftRArgN c k0 of
            Refl -> case shiftEShiftEN c e0 of Refl -> Refl

-- | The list action commutes with the weakening of the target. See Note [Weakening the target of a list].
actKindShiftSL :: foreach (c :: Nat) (n :: Nat) (sl :: SubList) (x :: Kind) -> actKindAt (Succ n) c (shiftSL sl) x :~: shiftKind c (actKindAt n c sl x)
actKindShiftSL _ _ SLNil _ = Refl
actKindShiftSL c n (SLCons k0 e0 rest) x =
    case actKindShiftSL (Succ c) n rest x of
        Refl -> case shiftReplSL c k0 e0 of
            Refl -> case shiftInstK c c (leRefl c) ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actKindAt n (Succ c) rest x) of Refl -> Refl

-- | The list action commutes with the weakening of the target. See Note [Weakening the target of a list].
actTyShiftSL :: foreach (c :: Nat) (n :: Nat) (sl :: SubList) (x :: Ty) -> actTyAt (Succ n) c (shiftSL sl) x :~: shiftTy c (actTyAt n c sl x)
actTyShiftSL _ _ SLNil _ = Refl
actTyShiftSL c n (SLCons k0 e0 rest) x =
    case actTyShiftSL (Succ c) n rest x of
        Refl -> case shiftReplSL c k0 e0 of
            Refl -> case shiftInstTy c c (leRefl c) ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actTyAt n (Succ c) rest x) of Refl -> Refl

-- | The list action commutes with the weakening of the target. See Note [Weakening the target of a list].
actEShiftSL :: foreach (c :: Nat) (n :: Nat) (sl :: SubList) (x :: Expr) -> actEAt (Succ n) c (shiftSL sl) x :~: shiftE c (actEAt n c sl x)
actEShiftSL _ _ SLNil _ = Refl
actEShiftSL c n (SLCons k0 e0 rest) x =
    case actEShiftSL (Succ c) n rest x of
        Refl -> case shiftReplSL c k0 e0 of
            Refl -> case shiftInstE c c (leRefl c) ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actEAt n (Succ c) rest x) of Refl -> Refl

-- | The list action commutes with the weakening of the target. See Note [Weakening the target of a list].
actRArgShiftSL :: foreach (c :: Nat) (n :: Nat) (sl :: SubList) (x :: RArg) -> actRArgAt (Succ n) c (shiftSL sl) x :~: shiftRArg c (actRArgAt n c sl x)
actRArgShiftSL _ _ SLNil _ = Refl
actRArgShiftSL c n (SLCons k0 e0 rest) x =
    case actRArgShiftSL (Succ c) n rest x of
        Refl -> case shiftReplSL c k0 e0 of
            Refl -> case shiftInstRArg c c (leRefl c) ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actRArgAt n (Succ c) rest x) of Refl -> Refl

-- | The list action on entries commutes with the weakening of the target.
actEntryShift :: foreach (c :: Nat) (n :: Nat) (sl :: SubList) (en :: Entry) -> actEntryAt (Succ n) c (shiftSL sl) en :~: shiftEntry c (actEntryAt n c sl en)
actEntryShift c n sl (EType k) = case actKindShiftSL c n sl k of Refl -> Refl
actEntryShift c n sl (ETerm a) = case actTyShiftSL c n sl a of Refl -> Refl
actEntryShift c n sl (ERet a) = case actTyShiftSL c n sl a of Refl -> Refl
actEntryShift c n sl (ETypeR a) = case actTyShiftSL c n sl a of Refl -> Refl
actEntryShift c n sl (ECoer t1 t2) = case actTyShiftSL c n sl t1 of
    Refl -> case actTyShiftSL c n sl t2 of Refl -> Refl
actEntryShift c n sl (ECoerR t1 t2) = case actTyShiftSL c n sl t1 of
    Refl -> case actTyShiftSL c n sl t2 of Refl -> Refl
actEntryShift c n sl (ESizeOrd p) = case actTyShiftSL c n sl p of Refl -> Refl
actEntryShift c n sl (ESizeSub a b) = case actTyShiftSL c n sl a of
    Refl -> case actTyShiftSL c n sl b of Refl -> Refl
