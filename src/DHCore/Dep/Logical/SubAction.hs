{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [The list action]
~~~~~~~~~~~~~~~~~~~~~~~~~
A 'SubList' holds one coherent replacement @(k0, e0)@ for each entry of a
source context @g@, head first. The replacements live in a target context of
length @n@. @actXAt n c sl x@ applies the list to @x@ at cutoff @c@:

  actXAt n c SLNil x                = shiftXAtN n c x
  actXAt n c (SLCons k0 e0 rest) x  = substX c R (actXAt n (Succ c) rest x)
      where R = cohEvidence (shiftRArgN c k0) (shiftEN c e0)

There is one action for each sort of "DHCore.Dep.Syntax" (Kind, Ty, Co, RCo,
RArg, Expr, Arg, Repl, and the lists of them) and one for 'Entry'. Each
sort has its own n-fold shift @shiftXAtN n c@.

The tail goes first, at cutoff @Succ c@. Then the head replaces the variable
@c@ and closes the gap. In terms of variables, for a list of length @m@:

  * a variable below @c@ is bound and stays;
  * the variable @c + i@ with @i < m@ becomes the @i@-th replacement, shifted
    @c@ times, so that its target variables lie at @c .. c + n - 1@;
  * the variable @c + m + i@ is out of scope in @g@. It becomes
    @c + n + i@. This is the clause for 'SLNil': it shifts by the target
    length @n@ at cutoff @c@.

Reason for the target length. At the empty target context the nil clause is
the identity, and @actXAt Zero c sl x@ is @closeXAt c sl x@ of
"DHCore.Dep.Logical.NbE" (the lemmas @closeEAtEq@, @closeTAtEq@ and so on,
by induction on the list). So 'CloseSub' is the instance of this action at
target length 'Zero'. An open target needs the nil clause, because the
replacements bring target variables into the term. Without the shift, the
out-of-scope variables of the source would collide with them. No law of this
module needs "a shift at or above the scope is the identity". The nil clause
avoids it.

Reason for the iterated form. The action is a sequence of single-variable
operations. So each law follows by induction on the list from the laws of
"DHCore.Dep.Lemmas" (@shiftShift@, @shiftSubst@, @shiftInst@, @substShift@ and
@substSubst@), with no case on the syntax. A generic parallel action over
"DHCore.Dep.Desc" was considered and rejected (PLAN, Slice 13b-4).

Source: the substitution typing @Delta |- sigma : Gamma@ of logrel-mltt
(Abel, Oehman and Vezzosi, "Decidability of conversion for type theory in
type theory", POPL 2018), with the single-variable substitution of Pico
(Eisenberg, thesis, chapter 5) as its step.
-}

{- Note [Composing list actions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'compSL' @n3 sl1 sl2@ acts with @sl2@ (target length @n3@) on each replacement
of @sl1@. The law is, for each of the sorts 'Kind' and 'Ty' (and so for
'Entry', by 'actEntryComp'):

  actXAt n3 c (compSL n3 sl1 sl2) x = actXAt n3 c sl2 (actXAt (lenSL sl2) c sl1 x)

The inner action has target length @lenSL sl2@, because @sl2@ has one entry
for each variable of the middle context.

Hand check, by induction on @sl1@, at each cutoff @c@. Write @A@ for
@actXAt n3@ and @R c s@ for the replacement of the head @s@ at cutoff @c@.

  * 'SLNil'. The left side is @shift^n3_c x@. The right side is
    @A c sl2 (shift^m_c x)@ with @m = lenSL sl2@. 'actKindNil' and 'actTyNil'
    show that this is @shift^n3_c x@, by induction on @sl2@. The step uses
    'actTyShift' at @i = c@, which moves @A (Succ c) rest@ past @shift c@,
    and then @substShift@, which removes @R c s@ against the same shift.
  * @SLCons s rest@ with @s = (k0, e0)@. The left side is
    @substX c (R c s') (A (Succ c) (compSL n3 rest sl2) x)@, where
    @s' = (A 0 sl2 k0, A 0 sl2 e0)@. The induction hypothesis at @Succ c@
    changes the inner term to @A (Succ c) sl2 y@ with
    @y = actXAt m (Succ c) rest x@. The right side is
    @A c sl2 (substX c (R c s) y)@. 'actTySubst' at @j = d = c@ moves the
    substitution out of the action:
    @substX c (actReplAt n3 c sl2 (R c s)) (A (Succ c) sl2 y)@. Then
    'actReplAtAs' gives @actReplAt n3 c sl2 (R c s) = R c s'@. The two
    sides are equal.
  * 'actTySubst' is by induction on its list. The nil case is @n@ uses of
    @shiftInst@. The cons case is @substSubst@ at @j <= d@, after the
    induction hypothesis at @Succ d@. It needs that the replacement shifted
    at @j <= d@ moves from cutoff @d@ to @Succ d@ ('shiftReplAt').
  * 'actTyShift' is by induction on its list. The nil case is @n@ uses of
    @shiftShift@. The cons case is @shiftSubst@ and 'shiftReplAt'.

Example. @sl1@ takes a one-entry context to a two-entry context with the
replacement @EVar 1@. @sl2@ takes a two-entry context to a three-entry
context with the replacements @EVar 2@ and @EVar 0@. Then 'compSL' 3 gives
the replacement @EVar 0@. The out-of-scope variable @EVar 4@ goes to
@EVar 5@ under @sl1@, to @EVar 6@ under @sl2@, and to @EVar 6@ under the
composite. "DHCore.Dep.Logical.SubActionExamples" checks this by 'Refl'.

Identity. The identity list of a context has, for the entry at depth @j@,
the variable @j@ in the form of the sort of its entry. A term entry has
@(RANom (CoRefl unitBody), EVar j)@. A type entry has @unreflect (TVar j)@ as
expression, and a coercion entry has the variable coercion as argument and
@ETy unitBody@ as expression (see 'Hit' in "DHCore.Dep.Subst"). The untyped
law "the identity list acts as the identity" is false. A replacement has
one slot for each variable sort, and 'cohEvidence' fills only the slot of
its own entry. A coercion variable at the index of a term entry meets the
dummy coercion in that slot. So the law holds only for syntax that is well
sorted against the context. The kernel has no sortedness predicate.
Slice 13b-4 therefore states no untyped identity law, except the nil-clause
form of the examples. An identity substitution needs the obligation
@IdFixes@ (the identity law on the entries of the context). It holds for
well-sorted syntax. To discharge it for every well-formed logical context is
follow-up 13b-4b. A further need is the weakening commutation of Note
[The action and weakening of the target], to weaken a typed list by one entry.
-}

{- Note [The action and weakening of the target]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A weakening of the target context inserts one entry among the @n@ target
entries, at position @i <= n@. Seen from the result of the action at cutoff
@c@, it is a shift at cutoff @c + i@. The law at the head of the target (@i = 0@) is proved in
"DHCore.Dep.Logical.SubActionWk". The general law is, for each sort:

  shiftX (plus c i) (actXAt n c sl x) = actXAt (Succ n) c (shiftSL i sl) x   for i <= n

where @shiftSL i@ maps each replacement @(k0, e0)@ to
@(shiftRArg i k0, shiftE i e0)@. The target length is explicit: it grows by
one. Hand check, by induction on @sl@. The nil case is @shiftX (c + i)@ after
@n@ shifts at @c@: each variable at or above @c@ moved up by @n@ and so lies
at or above @c + i@, because @i <= n@. So it moves once more, which is the
shift by @Succ n@. The cons case uses @shiftInst@ at @c <= c + i@, the
induction hypothesis at @Succ c@, and @shiftE (plus c i) (shiftEN c e) = shiftEN c (shiftE i e)@
for the replacement.
-}

module DHCore.Dep.Logical.SubAction (
    lenSL (..),
    compSL (..),
    shiftKindAtN (..),
    actKindAt (..),
    shiftTyAtN (..),
    actTyAt (..),
    shiftTysAtN (..),
    actTysAt (..),
    shiftCoAtN (..),
    actCoAt (..),
    shiftRCoAtN (..),
    actRCoAt (..),
    shiftRArgAtN (..),
    actRArgAt (..),
    shiftRArgsAtN (..),
    actRArgsAt (..),
    shiftEAtN (..),
    actEAt (..),
    shiftEsAtN (..),
    actEsAt (..),
    shiftArgsAtN (..),
    actArgsAt (..),
    shiftReplAtN (..),
    actReplAt (..),
    actEntryAt (..),
    closeEAtEq (..),
    closeEsAtEq (..),
    closeTAtEq (..),
    closeTsAtEq (..),
    closeKAtEq (..),
    closeCoAtEq (..),
    closeRCoAtEq (..),
    closeRArgsAtEq (..),
    closeArgsAtEq (..),
    closeEntryAtType (..),
    closeEntryAtTerm (..),
    closeEntryAtRet (..),
    closeEntryAtTypeR (..),
    closeEntryAtCoer (..),
    closeEntryAtCoerR (..),
    closeEntryAtSizeOrd (..),
    closeEntryAtSizeSub (..),
    closeEntryAtEq (..),
    shiftShiftEN (..),
    shiftShiftRArgN (..),
    shiftReplAt (..),
    shiftReplAtNCoh (..),
    actReplAtCoh (..),
    actEShiftN (..),
    actRArgShiftN (..),
    actReplAtAs (..),
    shiftEAtNShift (..),
    actEShift (..),
    shiftRArgAtNShift (..),
    actRArgShift (..),
    shiftKindAtNShift (..),
    actKindShift (..),
    shiftKindAtNSubst (..),
    actKindSubst (..),
    actKindNil (..),
    actKindComp (..),
    shiftTyAtNShift (..),
    actTyShift (..),
    shiftTyAtNSubst (..),
    actTySubst (..),
    actTyNil (..),
    actTyComp (..),
    actEntryComp (..),
) where

import DHCore.Arith (LE (..), leRefl, leSuccR)
import DHCore.Dep.Lemmas
import DHCore.Dep.Logical.NbE (SubList (..), closeArgsAt (..), closeCoAt (..), closeEAt (..), closeEntryAt (..), closeEsAt (..), closeKAt (..), closeRArgsAt (..), closeRCoAt (..), closeTAt (..), closeTsAt (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Reflect (shiftCohEvidence (..))
import DHCore.Dep.StepLemmas (substReflect (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing (Entry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The number of replacements of a 'SubList'.
lenSL :: SubList -> Nat
lenSL SLNil = Zero
lenSL (SLCons _ _ rest) = Succ (lenSL rest)

-- | Compose two lists: act with @sl2@ (target length @n3@) on each replacement of @sl1@.
compSL :: Nat -> SubList -> SubList -> SubList
compSL _ SLNil _ = SLNil
compSL n3 (SLCons k0 e0 rest) sl2 = SLCons (actRArgAt n3 Zero sl2 k0) (actEAt n3 Zero sl2 e0) (compSL n3 rest sl2)

-- | Shift a value of sort @Kind@ @n@ times at cutoff @c@.
shiftKindAtN :: Nat -> Nat -> Kind -> Kind
shiftKindAtN Zero _ x = x
shiftKindAtN (Succ n) c x = shiftKind c (shiftKindAtN n c x)

-- | The list action on a value of sort @Kind@ at cutoff @c@, with target length @n@.
actKindAt :: Nat -> Nat -> SubList -> Kind -> Kind
actKindAt n c SLNil x = shiftKindAtN n c x
actKindAt n c (SLCons k0 e0 rest) x = substKind c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actKindAt n (Succ c) rest x)

-- | Shift a value of sort @Ty@ @n@ times at cutoff @c@.
shiftTyAtN :: Nat -> Nat -> Ty -> Ty
shiftTyAtN Zero _ x = x
shiftTyAtN (Succ n) c x = shiftTy c (shiftTyAtN n c x)

-- | The list action on a value of sort @Ty@ at cutoff @c@, with target length @n@.
actTyAt :: Nat -> Nat -> SubList -> Ty -> Ty
actTyAt n c SLNil x = shiftTyAtN n c x
actTyAt n c (SLCons k0 e0 rest) x = substTy c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actTyAt n (Succ c) rest x)

-- | Shift a value of sort @List Ty@ @n@ times at cutoff @c@.
shiftTysAtN :: Nat -> Nat -> List Ty -> List Ty
shiftTysAtN Zero _ x = x
shiftTysAtN (Succ n) c x = shiftTys c (shiftTysAtN n c x)

-- | The list action on a value of sort @List Ty@ at cutoff @c@, with target length @n@.
actTysAt :: Nat -> Nat -> SubList -> List Ty -> List Ty
actTysAt n c SLNil x = shiftTysAtN n c x
actTysAt n c (SLCons k0 e0 rest) x = substTys c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actTysAt n (Succ c) rest x)

-- | Shift a value of sort @Co@ @n@ times at cutoff @c@.
shiftCoAtN :: Nat -> Nat -> Co -> Co
shiftCoAtN Zero _ x = x
shiftCoAtN (Succ n) c x = shiftCo c (shiftCoAtN n c x)

-- | The list action on a value of sort @Co@ at cutoff @c@, with target length @n@.
actCoAt :: Nat -> Nat -> SubList -> Co -> Co
actCoAt n c SLNil x = shiftCoAtN n c x
actCoAt n c (SLCons k0 e0 rest) x = substCo c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actCoAt n (Succ c) rest x)

-- | Shift a value of sort @RCo@ @n@ times at cutoff @c@.
shiftRCoAtN :: Nat -> Nat -> RCo -> RCo
shiftRCoAtN Zero _ x = x
shiftRCoAtN (Succ n) c x = shiftRCo c (shiftRCoAtN n c x)

-- | The list action on a value of sort @RCo@ at cutoff @c@, with target length @n@.
actRCoAt :: Nat -> Nat -> SubList -> RCo -> RCo
actRCoAt n c SLNil x = shiftRCoAtN n c x
actRCoAt n c (SLCons k0 e0 rest) x = substRCo c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actRCoAt n (Succ c) rest x)

-- | Shift a value of sort @RArg@ @n@ times at cutoff @c@.
shiftRArgAtN :: Nat -> Nat -> RArg -> RArg
shiftRArgAtN Zero _ x = x
shiftRArgAtN (Succ n) c x = shiftRArg c (shiftRArgAtN n c x)

-- | The list action on a value of sort @RArg@ at cutoff @c@, with target length @n@.
actRArgAt :: Nat -> Nat -> SubList -> RArg -> RArg
actRArgAt n c SLNil x = shiftRArgAtN n c x
actRArgAt n c (SLCons k0 e0 rest) x = substRArg c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actRArgAt n (Succ c) rest x)

-- | Shift a value of sort @List RArg@ @n@ times at cutoff @c@.
shiftRArgsAtN :: Nat -> Nat -> List RArg -> List RArg
shiftRArgsAtN Zero _ x = x
shiftRArgsAtN (Succ n) c x = shiftRArgs c (shiftRArgsAtN n c x)

-- | The list action on a value of sort @List RArg@ at cutoff @c@, with target length @n@.
actRArgsAt :: Nat -> Nat -> SubList -> List RArg -> List RArg
actRArgsAt n c SLNil x = shiftRArgsAtN n c x
actRArgsAt n c (SLCons k0 e0 rest) x = substRArgs c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actRArgsAt n (Succ c) rest x)

-- | Shift a value of sort @Expr@ @n@ times at cutoff @c@.
shiftEAtN :: Nat -> Nat -> Expr -> Expr
shiftEAtN Zero _ x = x
shiftEAtN (Succ n) c x = shiftE c (shiftEAtN n c x)

-- | The list action on a value of sort @Expr@ at cutoff @c@, with target length @n@.
actEAt :: Nat -> Nat -> SubList -> Expr -> Expr
actEAt n c SLNil x = shiftEAtN n c x
actEAt n c (SLCons k0 e0 rest) x = substE c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actEAt n (Succ c) rest x)

-- | Shift a value of sort @List Expr@ @n@ times at cutoff @c@.
shiftEsAtN :: Nat -> Nat -> List Expr -> List Expr
shiftEsAtN Zero _ x = x
shiftEsAtN (Succ n) c x = shiftEs c (shiftEsAtN n c x)

-- | The list action on a value of sort @List Expr@ at cutoff @c@, with target length @n@.
actEsAt :: Nat -> Nat -> SubList -> List Expr -> List Expr
actEsAt n c SLNil x = shiftEsAtN n c x
actEsAt n c (SLCons k0 e0 rest) x = substEs c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actEsAt n (Succ c) rest x)

-- | Shift a value of sort @List Arg@ @n@ times at cutoff @c@.
shiftArgsAtN :: Nat -> Nat -> List Arg -> List Arg
shiftArgsAtN Zero _ x = x
shiftArgsAtN (Succ n) c x = shiftArgs c (shiftArgsAtN n c x)

-- | The list action on a value of sort @List Arg@ at cutoff @c@, with target length @n@.
actArgsAt :: Nat -> Nat -> SubList -> List Arg -> List Arg
actArgsAt n c SLNil x = shiftArgsAtN n c x
actArgsAt n c (SLCons k0 e0 rest) x = substArgs c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actArgsAt n (Succ c) rest x)

-- | Shift a value of sort @Repl@ @n@ times at cutoff @c@.
shiftReplAtN :: Nat -> Nat -> Repl -> Repl
shiftReplAtN Zero _ x = x
shiftReplAtN (Succ n) c x = shiftRepl c (shiftReplAtN n c x)

-- | The list action on a value of sort @Repl@ at cutoff @c@, with target length @n@.
actReplAt :: Nat -> Nat -> SubList -> Repl -> Repl
actReplAt n c SLNil x = shiftReplAtN n c x
actReplAt n c (SLCons k0 e0 rest) x = substRepl c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actReplAt n (Succ c) rest x)

-- | The list action on a context entry.
actEntryAt :: Nat -> Nat -> SubList -> Entry -> Entry
actEntryAt n c sl (EType k) = EType (actKindAt n c sl k)
actEntryAt n c sl (ETerm a) = ETerm (actTyAt n c sl a)
actEntryAt n c sl (ERet a) = ERet (actTyAt n c sl a)
actEntryAt n c sl (ETypeR a) = ETypeR (actTyAt n c sl a)
actEntryAt n c sl (ECoer t1 t2) = ECoer (actTyAt n c sl t1) (actTyAt n c sl t2)
actEntryAt n c sl (ECoerR t1 t2) = ECoerR (actTyAt n c sl t1) (actTyAt n c sl t2)
actEntryAt n c sl (ESizeOrd p) = ESizeOrd (actTyAt n c sl p)
actEntryAt n c sl (ESizeSub a b) = ESizeSub (actTyAt n c sl a) (actTyAt n c sl b)

-- | The 'SubList' action at target length 'Zero' is @closeEAt@.
closeEAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: Expr) -> closeEAt c sl x :~: actEAt Zero c sl x
closeEAtEq _ SLNil _ = Refl
closeEAtEq c (SLCons _ _ rest) x = case closeEAtEq (Succ c) rest x of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeEsAt@.
closeEsAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: List Expr) -> closeEsAt c sl x :~: actEsAt Zero c sl x
closeEsAtEq _ SLNil _ = Refl
closeEsAtEq c (SLCons _ _ rest) x = case closeEsAtEq (Succ c) rest x of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeTAt@.
closeTAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: Ty) -> closeTAt c sl x :~: actTyAt Zero c sl x
closeTAtEq _ SLNil _ = Refl
closeTAtEq c (SLCons _ _ rest) x = case closeTAtEq (Succ c) rest x of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeTsAt@.
closeTsAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: List Ty) -> closeTsAt c sl x :~: actTysAt Zero c sl x
closeTsAtEq _ SLNil _ = Refl
closeTsAtEq c (SLCons _ _ rest) x = case closeTsAtEq (Succ c) rest x of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeKAt@.
closeKAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: Kind) -> closeKAt c sl x :~: actKindAt Zero c sl x
closeKAtEq _ SLNil _ = Refl
closeKAtEq c (SLCons _ _ rest) x = case closeKAtEq (Succ c) rest x of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeCoAt@.
closeCoAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: Co) -> closeCoAt c sl x :~: actCoAt Zero c sl x
closeCoAtEq _ SLNil _ = Refl
closeCoAtEq c (SLCons _ _ rest) x = case closeCoAtEq (Succ c) rest x of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeRCoAt@.
closeRCoAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: RCo) -> closeRCoAt c sl x :~: actRCoAt Zero c sl x
closeRCoAtEq _ SLNil _ = Refl
closeRCoAtEq c (SLCons _ _ rest) x = case closeRCoAtEq (Succ c) rest x of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeRArgsAt@.
closeRArgsAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: List RArg) -> closeRArgsAt c sl x :~: actRArgsAt Zero c sl x
closeRArgsAtEq _ SLNil _ = Refl
closeRArgsAtEq c (SLCons _ _ rest) x = case closeRArgsAtEq (Succ c) rest x of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeArgsAt@.
closeArgsAtEq :: foreach (c :: Nat) (sl :: SubList) (x :: List Arg) -> closeArgsAt c sl x :~: actArgsAt Zero c sl x
closeArgsAtEq _ SLNil _ = Refl
closeArgsAtEq c (SLCons _ _ rest) x = case closeArgsAtEq (Succ c) rest x of Refl -> Refl

-- | 'closeEntryAt' on each constructor of 'Entry'.
closeEntryAtType :: foreach (c :: Nat) (sl :: SubList) (k :: Kind) -> closeEntryAt c sl (EType k) :~: EType (closeKAt c sl k)
closeEntryAtType _ SLNil _ = Refl
closeEntryAtType c (SLCons _ _ rest) k = case closeEntryAtType (Succ c) rest k of Refl -> Refl

closeEntryAtTerm :: foreach (c :: Nat) (sl :: SubList) (a :: Ty) -> closeEntryAt c sl (ETerm a) :~: ETerm (closeTAt c sl a)
closeEntryAtTerm _ SLNil _ = Refl
closeEntryAtTerm c (SLCons _ _ rest) a = case closeEntryAtTerm (Succ c) rest a of Refl -> Refl

closeEntryAtRet :: foreach (c :: Nat) (sl :: SubList) (a :: Ty) -> closeEntryAt c sl (ERet a) :~: ERet (closeTAt c sl a)
closeEntryAtRet _ SLNil _ = Refl
closeEntryAtRet c (SLCons _ _ rest) a = case closeEntryAtRet (Succ c) rest a of Refl -> Refl

closeEntryAtTypeR :: foreach (c :: Nat) (sl :: SubList) (a :: Ty) -> closeEntryAt c sl (ETypeR a) :~: ETypeR (closeTAt c sl a)
closeEntryAtTypeR _ SLNil _ = Refl
closeEntryAtTypeR c (SLCons _ _ rest) a = case closeEntryAtTypeR (Succ c) rest a of Refl -> Refl

closeEntryAtCoer :: foreach (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) -> closeEntryAt c sl (ECoer t1 t2) :~: ECoer (closeTAt c sl t1) (closeTAt c sl t2)
closeEntryAtCoer _ SLNil _ _ = Refl
closeEntryAtCoer c (SLCons _ _ rest) t1 t2 = case closeEntryAtCoer (Succ c) rest t1 t2 of Refl -> Refl

closeEntryAtCoerR :: foreach (c :: Nat) (sl :: SubList) (t1 :: Ty) (t2 :: Ty) -> closeEntryAt c sl (ECoerR t1 t2) :~: ECoerR (closeTAt c sl t1) (closeTAt c sl t2)
closeEntryAtCoerR _ SLNil _ _ = Refl
closeEntryAtCoerR c (SLCons _ _ rest) t1 t2 = case closeEntryAtCoerR (Succ c) rest t1 t2 of Refl -> Refl

closeEntryAtSizeOrd :: foreach (c :: Nat) (sl :: SubList) (p :: Ty) -> closeEntryAt c sl (ESizeOrd p) :~: ESizeOrd (closeTAt c sl p)
closeEntryAtSizeOrd _ SLNil _ = Refl
closeEntryAtSizeOrd c (SLCons _ _ rest) p = case closeEntryAtSizeOrd (Succ c) rest p of Refl -> Refl

closeEntryAtSizeSub :: foreach (c :: Nat) (sl :: SubList) (a :: Ty) (b :: Ty) -> closeEntryAt c sl (ESizeSub a b) :~: ESizeSub (closeTAt c sl a) (closeTAt c sl b)
closeEntryAtSizeSub _ SLNil _ _ = Refl
closeEntryAtSizeSub c (SLCons _ _ rest) a b = case closeEntryAtSizeSub (Succ c) rest a b of Refl -> Refl

-- | The 'SubList' action at target length 'Zero' is @closeEntryAt@.
closeEntryAtEq :: foreach (c :: Nat) (sl :: SubList) (en :: Entry) -> closeEntryAt c sl en :~: actEntryAt Zero c sl en
closeEntryAtEq c sl (EType k) = case closeEntryAtType c sl k of
    Refl -> case closeKAtEq c sl k of Refl -> Refl
closeEntryAtEq c sl (ETerm a) = case closeEntryAtTerm c sl a of
    Refl -> case closeTAtEq c sl a of Refl -> Refl
closeEntryAtEq c sl (ERet a) = case closeEntryAtRet c sl a of
    Refl -> case closeTAtEq c sl a of Refl -> Refl
closeEntryAtEq c sl (ETypeR a) = case closeEntryAtTypeR c sl a of
    Refl -> case closeTAtEq c sl a of Refl -> Refl
closeEntryAtEq c sl (ECoer t1 t2) = case closeEntryAtCoer c sl t1 t2 of
    Refl -> case closeTAtEq c sl t1 of
        Refl -> case closeTAtEq c sl t2 of Refl -> Refl
closeEntryAtEq c sl (ECoerR t1 t2) = case closeEntryAtCoerR c sl t1 t2 of
    Refl -> case closeTAtEq c sl t1 of
        Refl -> case closeTAtEq c sl t2 of Refl -> Refl
closeEntryAtEq c sl (ESizeOrd p) = case closeEntryAtSizeOrd c sl p of
    Refl -> case closeTAtEq c sl p of Refl -> Refl
closeEntryAtEq c sl (ESizeSub a b) = case closeEntryAtSizeSub c sl a b of
    Refl -> case closeTAtEq c sl a of
        Refl -> case closeTAtEq c sl b of Refl -> Refl

-- | @shiftE i (shiftEN c e) == shiftEN (Succ c) e@ for @i <= c@.
shiftShiftEN :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (e :: Expr) -> shiftE i (shiftEN c e) :~: shiftEN (Succ c) e
shiftShiftEN Zero _ LEZero _ = Refl
shiftShiftEN (Succ i) (Succ c) (LESucc le) e =
    case shiftShiftE (LEZero :: LE Zero i) (shiftEN c e) of
        Refl -> case shiftShiftEN i c le e of Refl -> Refl

-- | @shiftRArg i (shiftRArgN c k) == shiftRArgN (Succ c) k@ for @i <= c@.
shiftShiftRArgN :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (k :: RArg) -> shiftRArg i (shiftRArgN c k) :~: shiftRArgN (Succ c) k
shiftShiftRArgN Zero _ LEZero _ = Refl
shiftShiftRArgN (Succ i) (Succ c) (LESucc le) k =
    case shiftShiftRArg (LEZero :: LE Zero i) (shiftRArgN c k) of
        Refl -> case shiftShiftRArgN i c le k of Refl -> Refl

-- | Shifting a replacement at @i <= c@ moves it from cutoff @c@ to cutoff @Succ c@.
shiftReplAt :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (k0 :: RArg) (e0 :: Expr) -> shiftRepl i ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) :~: (cohEvidence (shiftRArgN (Succ c) k0) (shiftEN (Succ c) e0))
shiftReplAt i c le k0 e0 =
    case shiftCohEvidence i (shiftRArgN c k0) (shiftEN c e0) of
        Refl -> case shiftShiftRArgN i c le k0 of
            Refl -> case shiftShiftEN i c le e0 of Refl -> Refl

-- | The shift of a coherent replacement is coherent.
shiftReplAtNCoh :: foreach (n :: Nat) (c :: Nat) (k :: RArg) (e :: Expr) -> shiftReplAtN n c (cohEvidence k e) :~: cohEvidence (shiftRArgAtN n c k) (shiftEAtN n c e)
shiftReplAtNCoh Zero _ _ _ = Refl
shiftReplAtNCoh (Succ n) c k e = case shiftReplAtNCoh n c k e of
    Refl -> shiftCohEvidence c (shiftRArgAtN n c k) (shiftEAtN n c e)

-- | The list action on a coherent replacement is coherent.
actReplAtCoh :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (k :: RArg) (e :: Expr) -> actReplAt n c sl (cohEvidence k e) :~: cohEvidence (actRArgAt n c sl k) (actEAt n c sl e)
actReplAtCoh n c SLNil k e = shiftReplAtNCoh n c k e
actReplAtCoh n c (SLCons k0 e0 rest) k e =
    case actReplAtCoh n (Succ c) rest k e of
        Refl -> case substReflect c (shiftRArgN c k0) (shiftEN c e0) (actEAt n (Succ c) rest e) of Refl -> Refl

-- | The list action at cutoff @c@ on an expression shifted @c@ times at cutoff @Zero@.
actEShiftN :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (e :: Expr) -> actEAt n c sl (shiftEN c e) :~: shiftEN c (actEAt n Zero sl e)
actEShiftN _ Zero _ _ = Refl
actEShiftN n (Succ c) sl e =
    case actEShift Zero c n LEZero sl (shiftEN c e) of
        Refl -> case actEShiftN n c sl e of Refl -> Refl

-- | 'actEShiftN' for 'RArg'.
actRArgShiftN :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (k :: RArg) -> actRArgAt n c sl (shiftRArgN c k) :~: shiftRArgN c (actRArgAt n Zero sl k)
actRArgShiftN _ Zero _ _ = Refl
actRArgShiftN n (Succ c) sl k =
    case actRArgShift Zero c n LEZero sl (shiftRArgN c k) of
        Refl -> case actRArgShiftN n c sl k of Refl -> Refl

-- | The list action maps the replacement at cutoff @c@ to the acted replacement at cutoff @c@.
actReplAtAs :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (k0 :: RArg) (e0 :: Expr) -> actReplAt n c sl ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) :~: cohEvidence (shiftRArgN c (actRArgAt n Zero sl k0)) (shiftEN c (actEAt n Zero sl e0))
actReplAtAs n c sl k0 e0 =
    case actReplAtCoh n c sl (shiftRArgN c k0) (shiftEN c e0) of
        Refl -> case actEShiftN n c sl e0 of
            Refl -> case actRArgShiftN n c sl k0 of Refl -> Refl

-- | @shiftEAtN n (Succ c) (shift i x) == shift i (shiftEAtN n c x)@ for @i <= c@.
shiftEAtNShift :: foreach (i :: Nat) (c :: Nat) (n :: Nat) -> LE i c -> foreach (x :: Expr) -> shiftEAtN n (Succ c) (shiftE i x) :~: shiftE i (shiftEAtN n c x)
shiftEAtNShift _ _ Zero _ _ = Refl
shiftEAtNShift i c (Succ n) le x = case shiftEAtNShift i c n le x of
    Refl -> shiftShiftE le (shiftEAtN n c x)

-- | The action at cutoff @Succ c@ commutes with a shift at @i <= c@.
actEShift :: foreach (i :: Nat) (c :: Nat) (n :: Nat) -> LE i c -> foreach (sl :: SubList) (x :: Expr) -> actEAt n (Succ c) sl (shiftE i x) :~: shiftE i (actEAt n c sl x)
actEShift i c n le SLNil x = shiftEAtNShift i c n le x
actEShift i c n le (SLCons k0 e0 rest) x =
    case actEShift i (Succ c) n (leSuccR le) rest x of
        Refl -> case shiftReplAt i c le k0 e0 of
            Refl -> shiftSubstE i c le ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actEAt n (Succ c) rest x)

-- | @shiftRArgAtN n (Succ c) (shift i x) == shift i (shiftRArgAtN n c x)@ for @i <= c@.
shiftRArgAtNShift :: foreach (i :: Nat) (c :: Nat) (n :: Nat) -> LE i c -> foreach (x :: RArg) -> shiftRArgAtN n (Succ c) (shiftRArg i x) :~: shiftRArg i (shiftRArgAtN n c x)
shiftRArgAtNShift _ _ Zero _ _ = Refl
shiftRArgAtNShift i c (Succ n) le x = case shiftRArgAtNShift i c n le x of
    Refl -> shiftShiftRArg le (shiftRArgAtN n c x)

-- | The action at cutoff @Succ c@ commutes with a shift at @i <= c@.
actRArgShift :: foreach (i :: Nat) (c :: Nat) (n :: Nat) -> LE i c -> foreach (sl :: SubList) (x :: RArg) -> actRArgAt n (Succ c) sl (shiftRArg i x) :~: shiftRArg i (actRArgAt n c sl x)
actRArgShift i c n le SLNil x = shiftRArgAtNShift i c n le x
actRArgShift i c n le (SLCons k0 e0 rest) x =
    case actRArgShift i (Succ c) n (leSuccR le) rest x of
        Refl -> case shiftReplAt i c le k0 e0 of
            Refl -> shiftSubstRArg i c le ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actRArgAt n (Succ c) rest x)

-- | @shiftKindAtN n (Succ c) (shift i x) == shift i (shiftKindAtN n c x)@ for @i <= c@.
shiftKindAtNShift :: foreach (i :: Nat) (c :: Nat) (n :: Nat) -> LE i c -> foreach (x :: Kind) -> shiftKindAtN n (Succ c) (shiftKind i x) :~: shiftKind i (shiftKindAtN n c x)
shiftKindAtNShift _ _ Zero _ _ = Refl
shiftKindAtNShift i c (Succ n) le x = case shiftKindAtNShift i c n le x of
    Refl -> shiftShiftK le (shiftKindAtN n c x)

-- | The action at cutoff @Succ c@ commutes with a shift at @i <= c@.
actKindShift :: foreach (i :: Nat) (c :: Nat) (n :: Nat) -> LE i c -> foreach (sl :: SubList) (x :: Kind) -> actKindAt n (Succ c) sl (shiftKind i x) :~: shiftKind i (actKindAt n c sl x)
actKindShift i c n le SLNil x = shiftKindAtNShift i c n le x
actKindShift i c n le (SLCons k0 e0 rest) x =
    case actKindShift i (Succ c) n (leSuccR le) rest x of
        Refl -> case shiftReplAt i c le k0 e0 of
            Refl -> shiftSubstK i c le ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actKindAt n (Succ c) rest x)

-- | @shiftKindAtN n d (subst j r y) == subst j (shiftReplAtN n d r) (shiftKindAtN n (Succ d) y)@ for @j <= d@.
shiftKindAtNSubst :: foreach (j :: Nat) (d :: Nat) (n :: Nat) -> LE j d -> foreach (r :: Repl) (y :: Kind) -> shiftKindAtN n d (substKind j r y) :~: substKind j (shiftReplAtN n d r) (shiftKindAtN n (Succ d) y)
shiftKindAtNSubst _ _ Zero _ _ _ = Refl
shiftKindAtNSubst j d (Succ n) le r y = case shiftKindAtNSubst j d n le r y of
    Refl -> shiftInstK j d le (shiftReplAtN n d r) (shiftKindAtN n (Succ d) y)

-- | The action at cutoff @d@ commutes with a substitution at @j <= d@.
actKindSubst :: foreach (j :: Nat) (d :: Nat) (n :: Nat) -> LE j d -> foreach (sl :: SubList) (r :: Repl) (y :: Kind) -> actKindAt n d sl (substKind j r y) :~: substKind j (actReplAt n d sl r) (actKindAt n (Succ d) sl y)
actKindSubst j d n le SLNil r y = shiftKindAtNSubst j d n le r y
actKindSubst j d n le (SLCons k0 e0 rest) r y =
    case actKindSubst j (Succ d) n (leSuccR le) rest r y of
        Refl -> case shiftReplAt j d le k0 e0 of
            Refl -> substSubstK j d le ((cohEvidence (shiftRArgN d k0) (shiftEN d e0))) (actReplAt n (Succ d) rest r) (actKindAt n (Succ (Succ d)) rest y)

-- | Acting with a list on a value that was shifted by the length of the list gives the shift by the target length.
actKindNil :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (x :: Kind) -> actKindAt n c sl (shiftKindAtN (lenSL sl) c x) :~: shiftKindAtN n c x
actKindNil _ _ SLNil _ = Refl
actKindNil n c (SLCons k0 e0 rest) x =
    case actKindShift c c n (leRefl c) rest (shiftKindAtN (lenSL rest) c x) of
        Refl -> case actKindNil n c rest x of
            Refl -> substShiftK c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (shiftKindAtN n c x)

-- | The composition law of the list action. See Note [Composing list actions].
actKindComp :: foreach (c :: Nat) (n3 :: Nat) (sl1 :: SubList) (sl2 :: SubList) (x :: Kind) -> actKindAt n3 c (compSL n3 sl1 sl2) x :~: actKindAt n3 c sl2 (actKindAt (lenSL sl2) c sl1 x)
actKindComp c n3 SLNil sl2 x = case actKindNil n3 c sl2 x of Refl -> Refl
actKindComp c n3 (SLCons k0 e0 rest) sl2 x =
    case actKindComp (Succ c) n3 rest sl2 x of
        Refl -> case actKindSubst c c n3 (leRefl c) sl2 ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actKindAt (lenSL sl2) (Succ c) rest x) of
            Refl -> case actReplAtAs n3 c sl2 k0 e0 of Refl -> Refl

-- | @shiftTyAtN n (Succ c) (shift i x) == shift i (shiftTyAtN n c x)@ for @i <= c@.
shiftTyAtNShift :: foreach (i :: Nat) (c :: Nat) (n :: Nat) -> LE i c -> foreach (x :: Ty) -> shiftTyAtN n (Succ c) (shiftTy i x) :~: shiftTy i (shiftTyAtN n c x)
shiftTyAtNShift _ _ Zero _ _ = Refl
shiftTyAtNShift i c (Succ n) le x = case shiftTyAtNShift i c n le x of
    Refl -> shiftShiftTy le (shiftTyAtN n c x)

-- | The action at cutoff @Succ c@ commutes with a shift at @i <= c@.
actTyShift :: foreach (i :: Nat) (c :: Nat) (n :: Nat) -> LE i c -> foreach (sl :: SubList) (x :: Ty) -> actTyAt n (Succ c) sl (shiftTy i x) :~: shiftTy i (actTyAt n c sl x)
actTyShift i c n le SLNil x = shiftTyAtNShift i c n le x
actTyShift i c n le (SLCons k0 e0 rest) x =
    case actTyShift i (Succ c) n (leSuccR le) rest x of
        Refl -> case shiftReplAt i c le k0 e0 of
            Refl -> shiftSubstTy i c le ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actTyAt n (Succ c) rest x)

-- | @shiftTyAtN n d (subst j r y) == subst j (shiftReplAtN n d r) (shiftTyAtN n (Succ d) y)@ for @j <= d@.
shiftTyAtNSubst :: foreach (j :: Nat) (d :: Nat) (n :: Nat) -> LE j d -> foreach (r :: Repl) (y :: Ty) -> shiftTyAtN n d (substTy j r y) :~: substTy j (shiftReplAtN n d r) (shiftTyAtN n (Succ d) y)
shiftTyAtNSubst _ _ Zero _ _ _ = Refl
shiftTyAtNSubst j d (Succ n) le r y = case shiftTyAtNSubst j d n le r y of
    Refl -> shiftInstTy j d le (shiftReplAtN n d r) (shiftTyAtN n (Succ d) y)

-- | The action at cutoff @d@ commutes with a substitution at @j <= d@.
actTySubst :: foreach (j :: Nat) (d :: Nat) (n :: Nat) -> LE j d -> foreach (sl :: SubList) (r :: Repl) (y :: Ty) -> actTyAt n d sl (substTy j r y) :~: substTy j (actReplAt n d sl r) (actTyAt n (Succ d) sl y)
actTySubst j d n le SLNil r y = shiftTyAtNSubst j d n le r y
actTySubst j d n le (SLCons k0 e0 rest) r y =
    case actTySubst j (Succ d) n (leSuccR le) rest r y of
        Refl -> case shiftReplAt j d le k0 e0 of
            Refl -> substSubstTy j d le ((cohEvidence (shiftRArgN d k0) (shiftEN d e0))) (actReplAt n (Succ d) rest r) (actTyAt n (Succ (Succ d)) rest y)

-- | Acting with a list on a value that was shifted by the length of the list gives the shift by the target length.
actTyNil :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (x :: Ty) -> actTyAt n c sl (shiftTyAtN (lenSL sl) c x) :~: shiftTyAtN n c x
actTyNil _ _ SLNil _ = Refl
actTyNil n c (SLCons k0 e0 rest) x =
    case actTyShift c c n (leRefl c) rest (shiftTyAtN (lenSL rest) c x) of
        Refl -> case actTyNil n c rest x of
            Refl -> substShiftTy c ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (shiftTyAtN n c x)

-- | The composition law of the list action. See Note [Composing list actions].
actTyComp :: foreach (c :: Nat) (n3 :: Nat) (sl1 :: SubList) (sl2 :: SubList) (x :: Ty) -> actTyAt n3 c (compSL n3 sl1 sl2) x :~: actTyAt n3 c sl2 (actTyAt (lenSL sl2) c sl1 x)
actTyComp c n3 SLNil sl2 x = case actTyNil n3 c sl2 x of Refl -> Refl
actTyComp c n3 (SLCons k0 e0 rest) sl2 x =
    case actTyComp (Succ c) n3 rest sl2 x of
        Refl -> case actTySubst c c n3 (leRefl c) sl2 ((cohEvidence (shiftRArgN c k0) (shiftEN c e0))) (actTyAt (lenSL sl2) (Succ c) rest x) of
            Refl -> case actReplAtAs n3 c sl2 k0 e0 of Refl -> Refl

-- | The composition law of the list action on a context entry.
actEntryComp :: foreach (c :: Nat) (n3 :: Nat) (sl1 :: SubList) (sl2 :: SubList) (en :: Entry) -> actEntryAt n3 c (compSL n3 sl1 sl2) en :~: actEntryAt n3 c sl2 (actEntryAt (lenSL sl2) c sl1 en)
actEntryComp c n3 sl1 sl2 (EType k) = case actKindComp c n3 sl1 sl2 k of Refl -> Refl
actEntryComp c n3 sl1 sl2 (ETerm a) = case actTyComp c n3 sl1 sl2 a of Refl -> Refl
actEntryComp c n3 sl1 sl2 (ERet a) = case actTyComp c n3 sl1 sl2 a of Refl -> Refl
actEntryComp c n3 sl1 sl2 (ETypeR a) = case actTyComp c n3 sl1 sl2 a of Refl -> Refl
actEntryComp c n3 sl1 sl2 (ECoer t1 t2) = case actTyComp c n3 sl1 sl2 t1 of
    Refl -> case actTyComp c n3 sl1 sl2 t2 of Refl -> Refl
actEntryComp c n3 sl1 sl2 (ECoerR t1 t2) = case actTyComp c n3 sl1 sl2 t1 of
    Refl -> case actTyComp c n3 sl1 sl2 t2 of Refl -> Refl
actEntryComp c n3 sl1 sl2 (ESizeOrd p) = case actTyComp c n3 sl1 sl2 p of Refl -> Refl
actEntryComp c n3 sl1 sl2 (ESizeSub a b) = case actTyComp c n3 sl1 sl2 a of
    Refl -> case actTyComp c n3 sl1 sl2 b of Refl -> Refl
