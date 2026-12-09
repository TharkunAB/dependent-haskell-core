{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Composition for expressions and evidence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"DHCore.Dep.Logical.SubAction" proves the composition law of the list action
for 'Kind' and 'Ty'. The replacements of a list are 'RArg' and 'Expr' values.
So the identity-fixed fragment (see Note [The identity typed list] in
"DHCore.Dep.Logical.SubstId") needs the same law for these two sorts. The
proofs are the 'Ty' proofs with the kernel lemmas of the matching sort.
-}
module DHCore.Dep.Logical.SubActionCompE (
    shiftEAtNSubst (..),
    actESubst (..),
    actENil (..),
    actEComp (..),
    shiftRArgAtNSubst (..),
    actRArgSubst (..),
    actRArgNil (..),
    actRArgComp (..),
) where

import DHCore.Arith (LE (..), leRefl, leSuccR)
import DHCore.Dep.Lemmas
import DHCore.Dep.Logical.NbE (SubList (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Syntax hiding (shiftEN)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | @shiftEAtN n d (subst j r y) == subst j (shiftReplAtN n d r) (shiftEAtN n (Succ d) y)@ for @j <= d@.
shiftEAtNSubst :: foreach (j :: Nat) (d :: Nat) (n :: Nat) -> LE j d -> foreach (r :: Repl) (y :: Expr) -> shiftEAtN n d (substE j r y) :~: substE j (shiftReplAtN n d r) (shiftEAtN n (Succ d) y)
shiftEAtNSubst _ _ Zero _ _ _ = Refl
shiftEAtNSubst j d (Succ n) le r y = case shiftEAtNSubst j d n le r y of
    Refl -> shiftInstE j d le (shiftReplAtN n d r) (shiftEAtN n (Succ d) y)

-- | The action at cutoff @d@ commutes with a substitution at @j <= d@.
actESubst :: foreach (j :: Nat) (d :: Nat) (n :: Nat) -> LE j d -> foreach (sl :: SubList) (r :: Repl) (y :: Expr) -> actEAt n d sl (substE j r y) :~: substE j (actReplAt n d sl r) (actEAt n (Succ d) sl y)
actESubst j d n le SLNil r y = shiftEAtNSubst j d n le r y
actESubst j d n le (SLCons k0 e0 rest) r y =
    case actESubst j (Succ d) n (leSuccR le) rest r y of
        Refl -> case shiftReplAt j d le k0 e0 of
            Refl -> substSubstE j d le ((cohEvidence (shiftRArgN d k0) (shiftEN d e0))) (actReplAt n (Succ d) rest r) (actEAt n (Succ (Succ d)) rest y)

-- | Acting with a list on a value that was shifted by the length of the list gives the shift by the target length.
actENil :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (x :: Expr) -> actEAt n c sl (shiftEAtN (lenSL sl) c x) :~: shiftEAtN n c x
actENil _ _ SLNil _ = Refl
actENil n c (SLCons k0 e0 rest) x =
    case actEShift c c n (leRefl c) rest (shiftEAtN (lenSL rest) c x) of
        Refl -> case actENil n c rest x of
            Refl -> substShiftE c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (shiftEAtN n c x)

-- | The composition law of the list action. See Note [Composing list actions].
actEComp :: foreach (c :: Nat) (n3 :: Nat) (sl1 :: SubList) (sl2 :: SubList) (x :: Expr) -> actEAt n3 c (compSL n3 sl1 sl2) x :~: actEAt n3 c sl2 (actEAt (lenSL sl2) c sl1 x)
actEComp c n3 SLNil sl2 x = case actENil n3 c sl2 x of Refl -> Refl
actEComp c n3 (SLCons k0 e0 rest) sl2 x =
    case actEComp (Succ c) n3 rest sl2 x of
        Refl -> case actESubst c c n3 (leRefl c) sl2 ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actEAt (lenSL sl2) (Succ c) rest x) of
            Refl -> case actReplAtAs n3 c sl2 k0 e0 of Refl -> Refl

-- | @shiftRArgAtN n d (subst j r y) == subst j (shiftReplAtN n d r) (shiftRArgAtN n (Succ d) y)@ for @j <= d@.
shiftRArgAtNSubst :: foreach (j :: Nat) (d :: Nat) (n :: Nat) -> LE j d -> foreach (r :: Repl) (y :: RArg) -> shiftRArgAtN n d (substRArg j r y) :~: substRArg j (shiftReplAtN n d r) (shiftRArgAtN n (Succ d) y)
shiftRArgAtNSubst _ _ Zero _ _ _ = Refl
shiftRArgAtNSubst j d (Succ n) le r y = case shiftRArgAtNSubst j d n le r y of
    Refl -> shiftInstRArg j d le (shiftReplAtN n d r) (shiftRArgAtN n (Succ d) y)

-- | The action at cutoff @d@ commutes with a substitution at @j <= d@.
actRArgSubst :: foreach (j :: Nat) (d :: Nat) (n :: Nat) -> LE j d -> foreach (sl :: SubList) (r :: Repl) (y :: RArg) -> actRArgAt n d sl (substRArg j r y) :~: substRArg j (actReplAt n d sl r) (actRArgAt n (Succ d) sl y)
actRArgSubst j d n le SLNil r y = shiftRArgAtNSubst j d n le r y
actRArgSubst j d n le (SLCons k0 e0 rest) r y =
    case actRArgSubst j (Succ d) n (leSuccR le) rest r y of
        Refl -> case shiftReplAt j d le k0 e0 of
            Refl -> substSubstRArg j d le ((cohEvidence (shiftRArgN d k0) (shiftEN d e0))) (actReplAt n (Succ d) rest r) (actRArgAt n (Succ (Succ d)) rest y)

-- | Acting with a list on a value that was shifted by the length of the list gives the shift by the target length.
actRArgNil :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (x :: RArg) -> actRArgAt n c sl (shiftRArgAtN (lenSL sl) c x) :~: shiftRArgAtN n c x
actRArgNil _ _ SLNil _ = Refl
actRArgNil n c (SLCons k0 e0 rest) x =
    case actRArgShift c c n (leRefl c) rest (shiftRArgAtN (lenSL rest) c x) of
        Refl -> case actRArgNil n c rest x of
            Refl -> substShiftRArg c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (shiftRArgAtN n c x)

-- | The composition law of the list action. See Note [Composing list actions].
actRArgComp :: foreach (c :: Nat) (n3 :: Nat) (sl1 :: SubList) (sl2 :: SubList) (x :: RArg) -> actRArgAt n3 c (compSL n3 sl1 sl2) x :~: actRArgAt n3 c sl2 (actRArgAt (lenSL sl2) c sl1 x)
actRArgComp c n3 SLNil sl2 x = case actRArgNil n3 c sl2 x of Refl -> Refl
actRArgComp c n3 (SLCons k0 e0 rest) sl2 x =
    case actRArgComp (Succ c) n3 rest sl2 x of
        Refl -> case actRArgSubst c c n3 (leRefl c) sl2 ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actRArgAt (lenSL sl2) (Succ c) rest x) of
            Refl -> case actReplAtAs n3 c sl2 k0 e0 of Refl -> Refl
