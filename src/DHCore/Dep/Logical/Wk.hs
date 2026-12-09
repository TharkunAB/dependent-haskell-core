{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weakenings for the logical fragment (Slice 13b-1): the weakening type
'Wk', its composition 'compWk', its action on the syntax of
"DHCore.Dep.Syntax", the shift and composition laws of the action, and the
typed weakenings 'WkOk' and 'WkChain' with their structure lemmas.

See Note [Weakenings as one type].
-}
module DHCore.Dep.Logical.Wk (
    -- * Weakenings and composition
    Wk (..),
    compWk (..),

    -- * Action on syntax at a cutoff
    wkVarAt (..),
    wkKindAt (..),
    wkTyAt (..),
    wkTysAt (..),
    wkCoAt (..),
    wkRCoAt (..),
    wkRArgsAt (..),
    wkEAt (..),
    wkEsAt (..),
    wkArgsAt (..),
    wkEntryAt (..),

    -- * Laws of the action
    wkShiftVar,
    wkCompVar,
    wkShiftKind,
    wkCompKind,
    wkShiftTy,
    wkCompTy,
    wkShiftTys,
    wkCompTys,
    wkShiftCo,
    wkCompCo,
    wkShiftRCo,
    wkCompRCo,
    wkShiftRArgs,
    wkCompRArgs,
    wkShiftE,
    wkCompE,
    wkShiftEs,
    wkCompEs,
    wkShiftArgs,
    wkCompArgs,
    wkShiftEntry,
    wkCompEntry,

    -- * Typed weakenings
    WkOk (..),
    wkOkWk (..),
    wkOkTarget (..),
    compWkOk,
    WkChain (..),
    wkChainLift (..),
    wkOkChain (..),
    WkExt (..),
    wkExtOk,
    compWkExt,
) where

import DHCore.Arith (LE (..), leRefl, leSuccR, shiftVarShiftVarE)
import DHCore.Dep.Context (Insert (..), shiftShiftEntry)
import DHCore.Dep.Lemmas (
    shiftShiftCo,
    shiftShiftE,
    shiftShiftEs,
    shiftShiftK,
    shiftShiftRArgs,
    shiftShiftRCo,
    shiftShiftTy,
    shiftShiftTys,
 )
import DHCore.Dep.Params (shiftShiftArgs)
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax (
    Arg,
    Co,
    Expr,
    Kind,
    RArg,
    RCo,
    Ty,
    shiftArgs (..),
    shiftCo (..),
    shiftE (..),
    shiftEs (..),
    shiftKind (..),
    shiftRArgs (..),
    shiftRCo (..),
    shiftTy (..),
    shiftTys (..),
 )
import DHCore.Dep.Typing (Entry, shiftEntry (..))
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Weakenings as one type]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The kernel has two forms of weakening: 'Insert' adds one entry at a
position ("DHCore.Dep.Context"), and 'Snoc' adds one entry at the end
("DHCore.Dep.Weaken"). A Kripke logical relation (Slice 13b-3) quantifies
over all weakenings of a context, and it composes them. 'Wk' is one type
for all weakenings: the identity, the single steps, the lifts under a
binder, and their compositions.

The template is logrel-mltt (Abel, Öhman and Vezzosi, "Decidability of
conversion for type theory in type theory", POPL 2018):

  * 'Wk' and 'compWk' are @Wk@ and @_•_@ in Definition/Untyped.agda.
  * 'WkOk' is @_∷_⊆_@, and 'compWkOk' is @_•ₜ_@, in
    Definition/Typed/Weakening.agda.
  * The Kripke clause is the @[F]@/@[G]@ fields of @_⊩¹B⟨_⟩_@ and the
    function clause of @_⊩¹Π_∷_/_@ in Definition/LogicalRelation.agda.

Our 'Wk' has no scope indices, because our syntax uses raw de Bruijn
indices. 'compWk' has the five clauses of @_•_@. @compWk w1 w2@ applies
@w2@ first and then @w1@.

Decision 1: the action is a sequence of shifts at a cutoff
-----------------------------------------------------------
  wkTyAt WkId       c t = t
  wkTyAt (WkStep w) c t = shiftTy c (wkTyAt w c t)
  wkTyAt (WkLift w) c t = wkTyAt w (Succ c) t

The cutoff @c@ counts the entries above the weakened part. 'WkStep' applies
the inner weakening and then shifts at the cutoff. 'WkLift' raises the
cutoff. At cutoff 'Zero' the action is logrel-mltt @wk@: for @x < c@,
@wkVarAt w c x@ is @x@, and for @x >= c@ it is @c + wkVar w (x - c)@. Under
a binder the action is @wkTyAt w (Succ c)@, which is @wk (lift w)@.

There is one function for each sort: 'wkVarAt' ('Nat'), 'wkKindAt',
'wkTyAt', 'wkTysAt', 'wkCoAt', 'wkRCoAt', 'wkRArgsAt', 'wkEAt', 'wkEsAt',
'wkArgsAt' and 'wkEntryAt'. Each function iterates the shift of its own
sort. The list functions iterate 'shiftTys', 'shiftEs', 'shiftRArgs' and
'shiftArgs', and they do not map the element function. Then a fold of the
existing single-insert lemmas gives exactly the weakened index (decision 3).

Reason: the existing single-insert lemmas ('lookupWk', 'kindWk', 'coWk',
'rcoWk', and the logical lemmas in "DHCore.Dep.Logical.NbE") give the
weakening of each judgment along a chain of 'Insert's by a fold
(decisions 2 and 3). The fold has no case for a syntax constructor. logrel-mltt defines @wk@ by recursion on the term
instead, and it proves weakening again for each judgment. For our syntax,
with tens of constructors in each sort, that repeats "DHCore.Dep.Weaken".

Cost: the action does not compute on a constructor. For example,
@wkTyAt w c (TArr tm mf mp a b)@ does not reduce until @w@ is known. A
proof that inspects a syntax form needs a commutation lemma for that form,
by induction on @w@ (three clauses, each one 'Refl' or a congruence). The
Kripke relation needs these lemmas only for the forms that it inspects
(see "What Slice 13b-3 needs" below).

Laws. The identity law is definitional at every cutoff: @wkTyAt WkId c t@
reduces to @t@, and @wkTyAt (WkLift WkId) c t@ reduces to @t@ too.
(logrel-mltt proves @wk-id@ and @wk-lift-id@ for this.) The composition law
follows from the shift exchange law 'shiftShiftTy' through one helper:

  wkShiftTy :: forall (i :: Nat). foreach (c :: Nat) -> LE i c ->
      foreach (w :: Wk) (t :: Ty) ->
      wkTyAt w (Succ c) (shiftTy i t) :~: shiftTy i (wkTyAt w c t)
  wkCompTy :: foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: Ty) ->
      wkTyAt (compWk w1 w2) c t :~: wkTyAt w1 c (wkTyAt w2 c t)

Hand check of 'wkShiftTy', by induction on @w@:

  * 'WkId': both sides are @shiftTy i t@.
  * 'WkStep' @w@: the left side is
    @shiftTy (Succ c) (wkTyAt w (Succ c) (shiftTy i t))@. The induction
    hypothesis changes it to @shiftTy (Succ c) (shiftTy i (wkTyAt w c t))@.
    'shiftShiftTy' at @LE i c@ changes that to
    @shiftTy i (shiftTy c (wkTyAt w c t))@, which is the right side.
  * 'WkLift' @w@: the left side is @wkTyAt w (Succ (Succ c)) (shiftTy i t)@.
    The induction hypothesis at @LE i (Succ c)@ ('leSuccR') gives the right
    side, @shiftTy i (wkTyAt w (Succ c) t)@.

The lemma must hold for each @i <= c@ and not only for @i = c@, because
the 'WkLift' case raises @c@ and keeps @i@. The cutoff @c@ is retained,
because the 'WkStep' case gives @wkTyAt w c t@ to 'shiftShiftTy'.

Hand check of 'wkCompTy', by induction on @w1@, at each cutoff @c@:

  * @compWk WkId w2@ and @compWk (WkLift w1) WkId@: the two sides reduce to
    the same term.
  * @compWk (WkStep w1) w2@, for each @w2@: apply @shiftTy c@ to the
    induction hypothesis at @c@. No shift law is necessary. This case
    includes @compWk (WkStep w1) (WkLift w2)@, where the lift comes first.
  * @compWk (WkLift w1) (WkLift w2)@: the induction hypothesis at @Succ c@.
  * @compWk (WkLift w1) (WkStep w2) = WkStep (compWk w1 w2)@, where the
    step comes first: the left side is
    @shiftTy c (wkTyAt (compWk w1 w2) c t)@, which
    the induction hypothesis at @c@ changes to
    @shiftTy c (wkTyAt w1 c (wkTyAt w2 c t))@. The right side is
    @wkTyAt w1 (Succ c) (shiftTy c (wkTyAt w2 c t))@. 'wkShiftTy' at
    @i = c@ makes the two sides equal. This is the only case that needs a
    shift law. Example: @compWk (WkLift (WkStep WkId)) (WkStep WkId)@ is
    @WkStep (WkStep WkId)@, and the case is
    @shiftTy (Succ Zero) (shiftTy Zero t) :~: shiftTy Zero (shiftTy Zero t)@,
    which is 'shiftShiftTy' at @LE Zero Zero@.

The same two lemmas hold for each sort, with the exchange law of that sort:
'shiftShiftK', 'shiftShiftTys', 'shiftShiftCo', 'shiftShiftRCo',
'shiftShiftRArgs', 'shiftShiftE' and 'shiftShiftEs' ("DHCore.Dep.Lemmas"),
'shiftShiftArgs' ("DHCore.Dep.Params"), 'shiftShiftEntry'
("DHCore.Dep.Context") and 'shiftVarShiftVarE' ("DHCore.Arith"). The
composition law needs no substitution law.

Decision 2: two typed relations, a public one and a chain for the folds
----------------------------------------------------------------------
The public relation is logrel-mltt @_∷_⊆_@ with its three
constructors:

  type WkOk :: Wk -> List Entry -> List Entry -> Type
  data WkOk w g' g where
      WkOkId :: WkOk WkId g g
      WkOkStep :: forall g w g'. foreach (en :: Entry) -> WkOk w g' g ->
          WkOk (WkStep w) (en : g') g
      WkOkLift :: WkOk w g' g ->
          WkOk (WkLift w) (wkEntryAt w Zero en : g') (en : g)

@WkOk w g' g@ is logrel-mltt @w ∷ g' ⊆ g@. 'WkOkStep' keeps the new entry,
so that the target context is a function of the source context. The
compiler requires the explicit @forall@ of 'WkOkStep': the erased
quantifiers of a constructor with a retained field start with the
datatype parameters that the result does not refine (here @g@).

The second relation is a chain of 'Insert's at a cutoff:

  type WkChain :: Nat -> Wk -> List Entry -> List Entry -> Type
  data WkChain c w g' g where
      WkChainId :: WkChain c WkId g g
      WkChainStep :: forall c g' g w en. foreach (g1 :: List Entry) ->
          WkChain c w g1 g -> Insert c en g1 g' -> WkChain c (WkStep w) g' g
      WkChainLift :: WkChain (Succ c) w g' g -> WkChain c (WkLift w) g' g

@WkChain c w g' g@ means: @g'@ is @g@ with @w@ applied below the top @c@
entries. Each constructor follows one clause of the action: 'WkChainStep'
is one 'Insert' at the cutoff after the inner weakening, and 'WkChainLift'
raises the cutoff. 'WkChainStep' keeps @g1@, because each single-insert
lemma takes its context as a @foreach@ argument.

Both relations are on plain contexts, as @_∷_⊆_@ is. 'Insert' needs
nothing about the new entry, so the weakening theorems need no
well-formedness premise. A Kripke clause takes @LogicalWfCtx sig g'@ as a
separate premise, as logrel-mltt takes @⊢ Δ@.

Reason for two relations: composition is direct on 'WkOk' and difficult on
'WkChain'. The folds are direct on 'WkChain' and difficult on 'WkOk'. On
'WkChain', the composition case @compWk (WkLift w1) (WkStep w2)@ must move
@w1@ (at cutoff @Succ c@) below an 'Insert' at @c@. Its induction goes
through 'WkChainLift', which raises the cutoff of @w1@ and keeps the
'Insert' at @c@, so the lemma needs two cutoffs and addition on 'Nat'. On
'WkOk', the fold must weaken a derivation in @en : g@ into
@wkEntryAt w Zero en : g'@. That is a weakening below one kept entry,
which is a 'WkChain' at cutoff one. A conversion ('wkOkChain') joins the
two relations.

Structure lemmas:

  wkChainLift :: foreach (c :: Nat) (w :: Wk) (en :: Entry) ->
      WkChain c w g' g ->
      WkChain (Succ c) w (wkEntryAt w c en : g') (en : g)
  wkOkChain :: foreach (w :: Wk) (g :: List Entry) ->
      WkOk w g' g -> WkChain Zero w g' g
  compWkOk :: foreach (w1 :: Wk) (w2 :: Wk) (g :: List Entry) ->
      WkOk w1 g2 g1 -> WkOk w2 g1 g -> WkOk (compWk w1 w2) g2 g

logrel-mltt @step id@ is @WkOkStep en WkOkId@, and @lift@ is 'WkOkLift'.

Hand checks:

  * 'wkChainLift', case 'WkChainId': @wkEntryAt WkId c en@ is @en@. Case
    'WkChainStep' @g1 wo ins@: the result is
    @WkChainStep (wkEntryAt w c en : g1) (wkChainLift c w en wo) (InsS ins)@,
    because @shiftEntry c (wkEntryAt w c en)@ is
    @wkEntryAt (WkStep w) c en@ by definition. Case 'WkChainLift': the
    induction hypothesis at @Succ c@, because
    @wkEntryAt (WkLift w) c en@ is @wkEntryAt w (Succ c) en@.
  * 'wkOkChain', case 'WkOkStep': @WkChainStep g'' (wkOkChain wo) InsZ@,
    where @g''@ is the target of the inner relation. 'wkOkTarget' computes
    it from @g@.
    Case 'WkOkLift': @WkChainLift (wkChainLift Zero w en (wkOkChain wo))@,
    with @en@ the head of @g@.
  * 'compWkOk' follows the five clauses of 'compWk'. The cases
    @(WkStep w1, w2)@, @(WkLift w1, WkId)@ and @(WkLift w1, WkStep w2)@
    are direct: the last one is @WkOkStep (compWkOk wo1 wo2)@, because the
    new entry @wkEntryAt w1 Zero en@ is the head of @g2@. The case
    @(WkLift w1, WkLift w2)@ gives the head
    @wkEntryAt w1 Zero (wkEntryAt w2 Zero en)@, and 'wkCompEntry' at
    cutoff 'Zero' changes it to @wkEntryAt (compWk w1 w2) Zero en@. This
    is logrel-mltt @_•ₜ_@, which uses @wk-comp@ in the same case.

Decision 3: typed weakening is a fold of the single-insert lemmas
----------------------------------------------------------------
For a judgment @J@ with a single-insert lemma
@jWk :: ... -> Insert c en g g' -> J g x -> J g' (shift c x)@:

  jWkChain c (WkStep w) x (WkChainStep g1 wo ins) d =
      jWk c g1 (wkAt w c x) ins (jWkChain c w x wo d)
  jWkChain c (WkLift w) x (WkChainLift wo) d = jWkChain (Succ c) w x wo d
  jWkChain _ WkId _ WkChainId d = d

The public form is @jWkOk w g x wo d = jWkChain Zero w x (wkOkChain w g wo) d@.

The folds are in "DHCore.Dep.Logical.WkTyping". Each one has
@foreach (sig :: Sig) (c :: Nat) (w :: Wk)@ and the retained syntax of the
judgment, then @WkChain c w g' g ->@. Each one has a public form at cutoff
'Zero' along 'WkOk' (suffix @WkOk@ for @WkChain@).

  * lookupWkChain: @LookupEntry g x e -> LookupEntry g' (wkVarAt w c x)
    (wkEntryAt w c e)@, after 'lookupWk' ("DHCore.Dep.Context"). It has no
    retained argument, because 'lookupWk' retains only its context.
  * wfKindWkChain: @WfKind sig g k -> WfKind sig g' (wkKindAt w c k)@,
    after 'wfKindWk'.
  * kindWkChain: @HasKind sig g t k -> HasKind sig g' (wkTyAt w c t)
    (wkKindAt w c k)@, after 'kindWk'.
  * coWkChain: @CoHas sig g co t1 t2 -> CoHas sig g' (wkCoAt w c co)
    (wkTyAt w c t1) (wkTyAt w c t2)@, after 'coWk'.
  * rcoWkChain: the same for 'RCoHas' and 'wkRCoAt', after 'rcoWk'.
  * logicalWfIdxWkChain: @LogicalWfIdxKind sig g k ->
    LogicalWfIdxKind sig g' (wkKindAt w c k)@, after 'logicalWfIdxWk'.
  * logicalKindWkChain: @LogicalKind sig g lvl t k ->
    LogicalKind sig g' lvl (wkTyAt w c t) (wkKindAt w c k)@, after
    'logicalKindWk'.
  * logicalKArgsWkChain: @LogicalKArgs sig g ts ks env ->
    LogicalKArgs sig g' (wkTysAt w c ts) ks (wkTysAt w c env)@, after
    'logicalKArgsWk'.
  * logicalRuntimeWkChain: @LogicalRuntimeType sig g lvl t ->
    LogicalRuntimeType sig g' lvl (wkTyAt w c t)@, after
    'logicalRuntimeWk'.
  * logicalHasTypeWkChain: @LogicalHasType sig g lvl e a ->
    LogicalHasType sig g' lvl (wkEAt w c e) (wkTyAt w c a)@.
  * logicalLitBranchesWkChain: @LogicalLitBranches sig g lvl ks es t ->
    LogicalLitBranches sig g' lvl ks (wkEsAt w c es) (wkTyAt w c t)@.
  * logicalSlotsOkWkChain: @LogicalSlotsOk sig g slots xs kos es
    (tyArgs env) -> LogicalSlotsOk sig g' slots (wkTysAt w c xs)
    (wkRArgsAt w c kos) (wkEsAt w c es) (tyArgs (wkTysAt w c env))@.
  * logicalAltsOkWkChain: @LogicalAltsOk sig g q alts cs ts r ->
    LogicalAltsOk sig g' (wkTyAt w c q) (wkEsAt w c alts) cs
    (wkTysAt w c ts) (wkTyAt w c r)@.
  * logicalAltsROkWkChain: @LogicalAltsROk sig g q alts cs ts i d j r ->
    LogicalAltsROk sig g' (wkTyAt w c q) (wkEsAt w c alts) cs
    (wkTysAt w c ts) (wkTyAt w c i) d j (wkTyAt w c r)@.

The last five fold the single-insert lemmas of
"DHCore.Dep.Logical.Weaken": 'logicalHasTypeWk', 'logicalLitBranchesWk',
'logicalSlotsOkWk', 'logicalAltsOkWk' and 'logicalAltsROkWk'. The four
kind-level lemmas are in "DHCore.Dep.Logical.NbE".

What Slice 13b-3 needs from this module
---------------------------------------
  * The Kripke clause quantifies over @w@, @g'@ and @WkOk w g' g@, with
    @LogicalWfCtx sig g'@. Escape (reification) uses
    @WkOkStep en WkOkId@ and a fresh variable.
  * Monotonicity of the relation uses 'compWkOk', 'wkCompE' and
    'wkCompTy': @wkEAt w' Zero (wkEAt w Zero f)@ is
    @wkEAt (compWk w' w) Zero f@.
  * Commutation lemmas for the forms that the relation inspects: 'EApp',
    'ETApp', 'ECoApp', 'ECoAppR', 'EVar', the arrow and binder types, and
    'tConApp'.
  * Commutation with instantiation (logrel-mltt @wk-β@), for example
    @wkTyAt w c (instTm b u) :~: instTm (wkTyAt w (Succ c) b) (wkEAt w c u)@,
    by induction on @w@ with the 'shiftInst' laws of "DHCore.Dep.Lemmas".
  * Reduction along a weakening: a fold of 'stepWk' and 'traceWk'
    ("DHCore.Dep.Weaken").
-}

-- | A weakening of a context. See Note [Weakenings as one type].
data Wk
    = -- | The identity weakening.
      WkId
    | -- | Apply the inner weakening, then add one entry at the cutoff.
      WkStep Wk
    | -- | Keep the entry at the cutoff, and apply the inner weakening below it.
      WkLift Wk
    deriving (Eq, Show)

-- | Composition of weakenings: @compWk w1 w2@ applies @w2@ first, then @w1@.
compWk :: Wk -> Wk -> Wk
compWk WkId w2 = w2
compWk (WkStep w1) w2 = WkStep (compWk w1 w2)
compWk (WkLift w1) WkId = WkLift w1
compWk (WkLift w1) (WkStep w2) = WkStep (compWk w1 w2)
compWk (WkLift w1) (WkLift w2) = WkLift (compWk w1 w2)

-- | The action of a weakening on a variable at cutoff @c@.
wkVarAt :: Wk -> Nat -> Nat -> Nat
wkVarAt WkId _ x = x
wkVarAt (WkStep w) c x = shiftVar c (wkVarAt w c x)
wkVarAt (WkLift w) c x = wkVarAt w (Succ c) x

-- | The action of a weakening on a kind at cutoff @c@.
wkKindAt :: Wk -> Nat -> Kind -> Kind
wkKindAt WkId _ k = k
wkKindAt (WkStep w) c k = shiftKind c (wkKindAt w c k)
wkKindAt (WkLift w) c k = wkKindAt w (Succ c) k

-- | The action of a weakening on a type at cutoff @c@.
wkTyAt :: Wk -> Nat -> Ty -> Ty
wkTyAt WkId _ t = t
wkTyAt (WkStep w) c t = shiftTy c (wkTyAt w c t)
wkTyAt (WkLift w) c t = wkTyAt w (Succ c) t

-- | The action of a weakening on a list of types at cutoff @c@.
wkTysAt :: Wk -> Nat -> List Ty -> List Ty
wkTysAt WkId _ ts = ts
wkTysAt (WkStep w) c ts = shiftTys c (wkTysAt w c ts)
wkTysAt (WkLift w) c ts = wkTysAt w (Succ c) ts

-- | The action of a weakening on a nominal coercion at cutoff @c@.
wkCoAt :: Wk -> Nat -> Co -> Co
wkCoAt WkId _ co = co
wkCoAt (WkStep w) c co = shiftCo c (wkCoAt w c co)
wkCoAt (WkLift w) c co = wkCoAt w (Succ c) co

-- | The action of a weakening on a representational coercion at cutoff @c@.
wkRCoAt :: Wk -> Nat -> RCo -> RCo
wkRCoAt WkId _ rco = rco
wkRCoAt (WkStep w) c rco = shiftRCo c (wkRCoAt w c rco)
wkRCoAt (WkLift w) c rco = wkRCoAt w (Succ c) rco

-- | The action of a weakening on a list of coercion arguments at cutoff @c@.
wkRArgsAt :: Wk -> Nat -> List RArg -> List RArg
wkRArgsAt WkId _ kos = kos
wkRArgsAt (WkStep w) c kos = shiftRArgs c (wkRArgsAt w c kos)
wkRArgsAt (WkLift w) c kos = wkRArgsAt w (Succ c) kos

-- | The action of a weakening on an expression at cutoff @c@.
wkEAt :: Wk -> Nat -> Expr -> Expr
wkEAt WkId _ e = e
wkEAt (WkStep w) c e = shiftE c (wkEAt w c e)
wkEAt (WkLift w) c e = wkEAt w (Succ c) e

-- | The action of a weakening on a list of expressions at cutoff @c@.
wkEsAt :: Wk -> Nat -> List Expr -> List Expr
wkEsAt WkId _ es = es
wkEsAt (WkStep w) c es = shiftEs c (wkEsAt w c es)
wkEsAt (WkLift w) c es = wkEsAt w (Succ c) es

-- | The action of a weakening on a list of parameter arguments at cutoff @c@.
wkArgsAt :: Wk -> Nat -> List Arg -> List Arg
wkArgsAt WkId _ as = as
wkArgsAt (WkStep w) c as = shiftArgs c (wkArgsAt w c as)
wkArgsAt (WkLift w) c as = wkArgsAt w (Succ c) as

-- | The action of a weakening on a context entry at cutoff @c@.
wkEntryAt :: Wk -> Nat -> Entry -> Entry
wkEntryAt WkId _ en = en
wkEntryAt (WkStep w) c en = shiftEntry c (wkEntryAt w c en)
wkEntryAt (WkLift w) c en = wkEntryAt w (Succ c) en

{- | A typed weakening: @WkOk w g' g@ is logrel-mltt @w ∷ g' ⊆ g@. See
Note [Weakenings as one type], decision 2.
-}
type WkOk :: Wk -> List Entry -> List Entry -> Type
data WkOk w g' g where
    WkOkId :: WkOk WkId g g
    WkOkStep :: forall g w g'. foreach (en :: Entry) -> WkOk w g' g -> WkOk (WkStep w) (en : g') g
    WkOkLift :: WkOk w g' g -> WkOk (WkLift w) (wkEntryAt w Zero en : g') (en : g)

-- | The weakening of a 'WkOk' derivation.
wkOkWk :: WkOk w g' g -> Is w
wkOkWk WkOkId = Is WkId
wkOkWk (WkOkStep _ wo) = case wkOkWk wo of Is w -> Is (WkStep w)
wkOkWk (WkOkLift wo) = case wkOkWk wo of Is w -> Is (WkLift w)

-- ---------------------------------------------------------------------------
-- Laws of the action
-- ---------------------------------------------------------------------------

-- | 'wkVarAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftVar ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: Nat) ->
    wkVarAt w (Succ c) (shiftVar i t) :~: shiftVar i (wkVarAt w c t)
wkShiftVar _ _ WkId _ = Refl
wkShiftVar c le (WkStep w) t = case wkShiftVar c le w t of
    Refl -> shiftVarShiftVarE le (wkVarAt w c t)
wkShiftVar c le (WkLift w) t = wkShiftVar (Succ c) (leSuccR le) w t

-- | The composition law of 'wkVarAt'. See Note [Weakenings as one type].
wkCompVar ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: Nat) ->
    wkVarAt (compWk w1 w2) c t :~: wkVarAt w1 c (wkVarAt w2 c t)
wkCompVar WkId _ _ _ = Refl
wkCompVar (WkStep w1) w2 c t = case wkCompVar w1 w2 c t of Refl -> Refl
wkCompVar (WkLift _) WkId _ _ = Refl
wkCompVar (WkLift w1) (WkStep w2) c t = case wkCompVar w1 w2 c t of
    Refl -> case wkShiftVar c (leRefl c) w1 (wkVarAt w2 c t) of Refl -> Refl
wkCompVar (WkLift w1) (WkLift w2) c t = wkCompVar w1 w2 (Succ c) t

-- | 'wkKindAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftKind ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: Kind) ->
    wkKindAt w (Succ c) (shiftKind i t) :~: shiftKind i (wkKindAt w c t)
wkShiftKind _ _ WkId _ = Refl
wkShiftKind c le (WkStep w) t = case wkShiftKind c le w t of
    Refl -> shiftShiftK le (wkKindAt w c t)
wkShiftKind c le (WkLift w) t = wkShiftKind (Succ c) (leSuccR le) w t

-- | The composition law of 'wkKindAt'. See Note [Weakenings as one type].
wkCompKind ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: Kind) ->
    wkKindAt (compWk w1 w2) c t :~: wkKindAt w1 c (wkKindAt w2 c t)
wkCompKind WkId _ _ _ = Refl
wkCompKind (WkStep w1) w2 c t = case wkCompKind w1 w2 c t of Refl -> Refl
wkCompKind (WkLift _) WkId _ _ = Refl
wkCompKind (WkLift w1) (WkStep w2) c t = case wkCompKind w1 w2 c t of
    Refl -> case wkShiftKind c (leRefl c) w1 (wkKindAt w2 c t) of Refl -> Refl
wkCompKind (WkLift w1) (WkLift w2) c t = wkCompKind w1 w2 (Succ c) t

-- | 'wkTyAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftTy ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: Ty) ->
    wkTyAt w (Succ c) (shiftTy i t) :~: shiftTy i (wkTyAt w c t)
wkShiftTy _ _ WkId _ = Refl
wkShiftTy c le (WkStep w) t = case wkShiftTy c le w t of
    Refl -> shiftShiftTy le (wkTyAt w c t)
wkShiftTy c le (WkLift w) t = wkShiftTy (Succ c) (leSuccR le) w t

-- | The composition law of 'wkTyAt'. See Note [Weakenings as one type].
wkCompTy ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: Ty) ->
    wkTyAt (compWk w1 w2) c t :~: wkTyAt w1 c (wkTyAt w2 c t)
wkCompTy WkId _ _ _ = Refl
wkCompTy (WkStep w1) w2 c t = case wkCompTy w1 w2 c t of Refl -> Refl
wkCompTy (WkLift _) WkId _ _ = Refl
wkCompTy (WkLift w1) (WkStep w2) c t = case wkCompTy w1 w2 c t of
    Refl -> case wkShiftTy c (leRefl c) w1 (wkTyAt w2 c t) of Refl -> Refl
wkCompTy (WkLift w1) (WkLift w2) c t = wkCompTy w1 w2 (Succ c) t

-- | 'wkTysAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftTys ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: List Ty) ->
    wkTysAt w (Succ c) (shiftTys i t) :~: shiftTys i (wkTysAt w c t)
wkShiftTys _ _ WkId _ = Refl
wkShiftTys c le (WkStep w) t = case wkShiftTys c le w t of
    Refl -> shiftShiftTys le (wkTysAt w c t)
wkShiftTys c le (WkLift w) t = wkShiftTys (Succ c) (leSuccR le) w t

-- | The composition law of 'wkTysAt'. See Note [Weakenings as one type].
wkCompTys ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: List Ty) ->
    wkTysAt (compWk w1 w2) c t :~: wkTysAt w1 c (wkTysAt w2 c t)
wkCompTys WkId _ _ _ = Refl
wkCompTys (WkStep w1) w2 c t = case wkCompTys w1 w2 c t of Refl -> Refl
wkCompTys (WkLift _) WkId _ _ = Refl
wkCompTys (WkLift w1) (WkStep w2) c t = case wkCompTys w1 w2 c t of
    Refl -> case wkShiftTys c (leRefl c) w1 (wkTysAt w2 c t) of Refl -> Refl
wkCompTys (WkLift w1) (WkLift w2) c t = wkCompTys w1 w2 (Succ c) t

-- | 'wkCoAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftCo ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: Co) ->
    wkCoAt w (Succ c) (shiftCo i t) :~: shiftCo i (wkCoAt w c t)
wkShiftCo _ _ WkId _ = Refl
wkShiftCo c le (WkStep w) t = case wkShiftCo c le w t of
    Refl -> shiftShiftCo le (wkCoAt w c t)
wkShiftCo c le (WkLift w) t = wkShiftCo (Succ c) (leSuccR le) w t

-- | The composition law of 'wkCoAt'. See Note [Weakenings as one type].
wkCompCo ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: Co) ->
    wkCoAt (compWk w1 w2) c t :~: wkCoAt w1 c (wkCoAt w2 c t)
wkCompCo WkId _ _ _ = Refl
wkCompCo (WkStep w1) w2 c t = case wkCompCo w1 w2 c t of Refl -> Refl
wkCompCo (WkLift _) WkId _ _ = Refl
wkCompCo (WkLift w1) (WkStep w2) c t = case wkCompCo w1 w2 c t of
    Refl -> case wkShiftCo c (leRefl c) w1 (wkCoAt w2 c t) of Refl -> Refl
wkCompCo (WkLift w1) (WkLift w2) c t = wkCompCo w1 w2 (Succ c) t

-- | 'wkRCoAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftRCo ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: RCo) ->
    wkRCoAt w (Succ c) (shiftRCo i t) :~: shiftRCo i (wkRCoAt w c t)
wkShiftRCo _ _ WkId _ = Refl
wkShiftRCo c le (WkStep w) t = case wkShiftRCo c le w t of
    Refl -> shiftShiftRCo le (wkRCoAt w c t)
wkShiftRCo c le (WkLift w) t = wkShiftRCo (Succ c) (leSuccR le) w t

-- | The composition law of 'wkRCoAt'. See Note [Weakenings as one type].
wkCompRCo ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: RCo) ->
    wkRCoAt (compWk w1 w2) c t :~: wkRCoAt w1 c (wkRCoAt w2 c t)
wkCompRCo WkId _ _ _ = Refl
wkCompRCo (WkStep w1) w2 c t = case wkCompRCo w1 w2 c t of Refl -> Refl
wkCompRCo (WkLift _) WkId _ _ = Refl
wkCompRCo (WkLift w1) (WkStep w2) c t = case wkCompRCo w1 w2 c t of
    Refl -> case wkShiftRCo c (leRefl c) w1 (wkRCoAt w2 c t) of Refl -> Refl
wkCompRCo (WkLift w1) (WkLift w2) c t = wkCompRCo w1 w2 (Succ c) t

-- | 'wkRArgsAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftRArgs ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: List RArg) ->
    wkRArgsAt w (Succ c) (shiftRArgs i t) :~: shiftRArgs i (wkRArgsAt w c t)
wkShiftRArgs _ _ WkId _ = Refl
wkShiftRArgs c le (WkStep w) t = case wkShiftRArgs c le w t of
    Refl -> shiftShiftRArgs le (wkRArgsAt w c t)
wkShiftRArgs c le (WkLift w) t = wkShiftRArgs (Succ c) (leSuccR le) w t

-- | The composition law of 'wkRArgsAt'. See Note [Weakenings as one type].
wkCompRArgs ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: List RArg) ->
    wkRArgsAt (compWk w1 w2) c t :~: wkRArgsAt w1 c (wkRArgsAt w2 c t)
wkCompRArgs WkId _ _ _ = Refl
wkCompRArgs (WkStep w1) w2 c t = case wkCompRArgs w1 w2 c t of Refl -> Refl
wkCompRArgs (WkLift _) WkId _ _ = Refl
wkCompRArgs (WkLift w1) (WkStep w2) c t = case wkCompRArgs w1 w2 c t of
    Refl -> case wkShiftRArgs c (leRefl c) w1 (wkRArgsAt w2 c t) of Refl -> Refl
wkCompRArgs (WkLift w1) (WkLift w2) c t = wkCompRArgs w1 w2 (Succ c) t

-- | 'wkEAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftE ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: Expr) ->
    wkEAt w (Succ c) (shiftE i t) :~: shiftE i (wkEAt w c t)
wkShiftE _ _ WkId _ = Refl
wkShiftE c le (WkStep w) t = case wkShiftE c le w t of
    Refl -> shiftShiftE le (wkEAt w c t)
wkShiftE c le (WkLift w) t = wkShiftE (Succ c) (leSuccR le) w t

-- | The composition law of 'wkEAt'. See Note [Weakenings as one type].
wkCompE ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: Expr) ->
    wkEAt (compWk w1 w2) c t :~: wkEAt w1 c (wkEAt w2 c t)
wkCompE WkId _ _ _ = Refl
wkCompE (WkStep w1) w2 c t = case wkCompE w1 w2 c t of Refl -> Refl
wkCompE (WkLift _) WkId _ _ = Refl
wkCompE (WkLift w1) (WkStep w2) c t = case wkCompE w1 w2 c t of
    Refl -> case wkShiftE c (leRefl c) w1 (wkEAt w2 c t) of Refl -> Refl
wkCompE (WkLift w1) (WkLift w2) c t = wkCompE w1 w2 (Succ c) t

-- | 'wkEsAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftEs ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: List Expr) ->
    wkEsAt w (Succ c) (shiftEs i t) :~: shiftEs i (wkEsAt w c t)
wkShiftEs _ _ WkId _ = Refl
wkShiftEs c le (WkStep w) t = case wkShiftEs c le w t of
    Refl -> shiftShiftEs le (wkEsAt w c t)
wkShiftEs c le (WkLift w) t = wkShiftEs (Succ c) (leSuccR le) w t

-- | The composition law of 'wkEsAt'. See Note [Weakenings as one type].
wkCompEs ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: List Expr) ->
    wkEsAt (compWk w1 w2) c t :~: wkEsAt w1 c (wkEsAt w2 c t)
wkCompEs WkId _ _ _ = Refl
wkCompEs (WkStep w1) w2 c t = case wkCompEs w1 w2 c t of Refl -> Refl
wkCompEs (WkLift _) WkId _ _ = Refl
wkCompEs (WkLift w1) (WkStep w2) c t = case wkCompEs w1 w2 c t of
    Refl -> case wkShiftEs c (leRefl c) w1 (wkEsAt w2 c t) of Refl -> Refl
wkCompEs (WkLift w1) (WkLift w2) c t = wkCompEs w1 w2 (Succ c) t

-- | 'wkArgsAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftArgs ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: List Arg) ->
    wkArgsAt w (Succ c) (shiftArgs i t) :~: shiftArgs i (wkArgsAt w c t)
wkShiftArgs _ _ WkId _ = Refl
wkShiftArgs c le (WkStep w) t = case wkShiftArgs c le w t of
    Refl -> shiftShiftArgs le (wkArgsAt w c t)
wkShiftArgs c le (WkLift w) t = wkShiftArgs (Succ c) (leSuccR le) w t

-- | The composition law of 'wkArgsAt'. See Note [Weakenings as one type].
wkCompArgs ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: List Arg) ->
    wkArgsAt (compWk w1 w2) c t :~: wkArgsAt w1 c (wkArgsAt w2 c t)
wkCompArgs WkId _ _ _ = Refl
wkCompArgs (WkStep w1) w2 c t = case wkCompArgs w1 w2 c t of Refl -> Refl
wkCompArgs (WkLift _) WkId _ _ = Refl
wkCompArgs (WkLift w1) (WkStep w2) c t = case wkCompArgs w1 w2 c t of
    Refl -> case wkShiftArgs c (leRefl c) w1 (wkArgsAt w2 c t) of Refl -> Refl
wkCompArgs (WkLift w1) (WkLift w2) c t = wkCompArgs w1 w2 (Succ c) t

-- | 'wkEntryAt' below a shift at @i <= c@. See Note [Weakenings as one type].
wkShiftEntry ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: Entry) ->
    wkEntryAt w (Succ c) (shiftEntry i t) :~: shiftEntry i (wkEntryAt w c t)
wkShiftEntry _ _ WkId _ = Refl
wkShiftEntry c le (WkStep w) t = case wkShiftEntry c le w t of
    Refl -> shiftShiftEntry le (wkEntryAt w c t)
wkShiftEntry c le (WkLift w) t = wkShiftEntry (Succ c) (leSuccR le) w t

-- | The composition law of 'wkEntryAt'. See Note [Weakenings as one type].
wkCompEntry ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: Entry) ->
    wkEntryAt (compWk w1 w2) c t :~: wkEntryAt w1 c (wkEntryAt w2 c t)
wkCompEntry WkId _ _ _ = Refl
wkCompEntry (WkStep w1) w2 c t = case wkCompEntry w1 w2 c t of Refl -> Refl
wkCompEntry (WkLift _) WkId _ _ = Refl
wkCompEntry (WkLift w1) (WkStep w2) c t = case wkCompEntry w1 w2 c t of
    Refl -> case wkShiftEntry c (leRefl c) w1 (wkEntryAt w2 c t) of Refl -> Refl
wkCompEntry (WkLift w1) (WkLift w2) c t = wkCompEntry w1 w2 (Succ c) t

-- ---------------------------------------------------------------------------
-- Structure of typed weakenings
-- ---------------------------------------------------------------------------

{- | The target context of a 'WkOk' derivation, computed from the source
context.
-}
wkOkTarget :: foreach (g :: List Entry) -> WkOk w g' g -> Is g'
wkOkTarget g WkOkId = Is g
wkOkTarget g (WkOkStep en wo) = case wkOkTarget g wo of Is g' -> Is (en : g')
wkOkTarget (en : g) (WkOkLift wo) = case wkOkWk wo of
    Is w -> case wkOkTarget g wo of Is g' -> Is (wkEntryAt w Zero en : g')

{- | Composition of typed weakenings, logrel-mltt @_•ₜ_@. See Note
[Weakenings as one type], decision 2.
-}
compWkOk ::
    forall {g2} {g1}.
    foreach (w1 :: Wk) (w2 :: Wk) (g :: List Entry) ->
    WkOk w1 g2 g1 ->
    WkOk w2 g1 g ->
    WkOk (compWk w1 w2) g2 g
compWkOk WkId _ _ WkOkId wo2 = wo2
compWkOk (WkStep w1) w2 g (WkOkStep en wo1) wo2 = WkOkStep en (compWkOk w1 w2 g wo1 wo2)
compWkOk (WkLift _) WkId _ wo1 WkOkId = wo1
compWkOk (WkLift w1) (WkStep w2) g (WkOkLift wo1) (WkOkStep en wo2) =
    WkOkStep (wkEntryAt w1 Zero en) (compWkOk w1 w2 g wo1 wo2)
compWkOk (WkLift w1) (WkLift w2) (en : g) (WkOkLift wo1) (WkOkLift wo2) =
    case wkCompEntry w1 w2 Zero en of
        Refl -> WkOkLift (compWkOk w1 w2 g wo1 wo2)

{- | A weakening as a chain of 'Insert's at a cutoff: @WkChain c w g' g@
means that @g'@ is @g@ with @w@ applied below the top @c@ entries. See
Note [Weakenings as one type], decision 2.
-}
type WkChain :: Nat -> Wk -> List Entry -> List Entry -> Type
data WkChain c w g' g where
    WkChainId :: WkChain c WkId g g
    WkChainStep ::
        forall c g' g w en.
        foreach (g1 :: List Entry) ->
        WkChain c w g1 g ->
        Insert c en g1 g' ->
        WkChain c (WkStep w) g' g
    WkChainLift :: WkChain (Succ c) w g' g -> WkChain c (WkLift w) g' g

-- | Keep one more entry above a chain.
wkChainLift ::
    forall {g'} {g}.
    foreach (c :: Nat) (w :: Wk) (en :: Entry) ->
    WkChain c w g' g ->
    WkChain (Succ c) w (wkEntryAt w c en : g') (en : g)
wkChainLift _ WkId _ WkChainId = WkChainId
wkChainLift c (WkStep w) en (WkChainStep g1 wo ins) =
    WkChainStep (wkEntryAt w c en : g1) (wkChainLift c w en wo) (InsS ins)
wkChainLift c (WkLift w) en (WkChainLift wo) = WkChainLift (wkChainLift (Succ c) w en wo)

-- | A typed weakening as a chain at cutoff 'Zero'.
wkOkChain ::
    forall {g'}.
    foreach (w :: Wk) (g :: List Entry) ->
    WkOk w g' g ->
    WkChain Zero w g' g
wkOkChain WkId _ WkOkId = WkChainId
wkOkChain (WkStep w) g (WkOkStep _ wo) = case wkOkTarget g wo of
    Is g1 -> WkChainStep g1 (wkOkChain w g wo) InsZ
wkOkChain (WkLift w) (en : g) (WkOkLift wo) = WkChainLift (wkChainLift Zero w en (wkOkChain w g wo))

{- | An extension of a context: new entries at the head. It is 'WkOk'
without 'WkOkLift' (logrel-mltt's @_∷_⊆_@ with @step@ only). The worlds of
the open relation are extensions. See Note [Slice 13b-3 design] in
"DHCore.Dep.Logical.KripkeProbe".
-}
type WkExt :: Wk -> List Entry -> List Entry -> Type
data WkExt w g' g where
    ExtId :: WkExt WkId g g
    ExtStep :: forall g w g'. foreach (en :: Entry) -> WkExt w g' g -> WkExt (WkStep w) (en : g') g

-- | An extension is a 'WkOk'.
wkExtOk :: WkExt w g' g -> WkOk w g' g
wkExtOk ExtId = WkOkId
wkExtOk (ExtStep en we) = WkOkStep en (wkExtOk we)

-- | The composition of two extensions is an extension.
compWkExt :: WkExt w1 g2 g1 -> WkExt w2 g1 g -> WkExt (compWk w1 w2) g2 g
compWkExt ExtId we2 = we2
compWkExt (ExtStep en we1) we2 = ExtStep en (compWkExt we1 we2)
