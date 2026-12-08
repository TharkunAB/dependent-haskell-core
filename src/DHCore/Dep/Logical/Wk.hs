{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weakenings for the logical fragment (Slice 13b-1): the weakening type
'Wk', its composition 'compWk', and its action on the syntax of
"DHCore.Dep.Syntax".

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

    -- * Typed weakenings
    WkOk (..),
    wkOkWk (..),
) where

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
  * 'WkOk' is @_∷_⊆_@, and the planned 'compWkOk' is @_•ₜ_@, in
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

  wkShiftTy :: forall (i :: Nat) (c :: Nat). LE i c ->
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
the 'WkLift' case raises @c@ and keeps @i@.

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
'WkOk' is defined below. 'WkChain' and the structure lemmas are planned.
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
      WkChainStep :: foreach (g1 :: List Entry) ->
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

Planned structure lemmas:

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
    where @g''@ is the target of the inner relation (computed from @g@).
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

Planned signatures. Each one has @foreach (sig :: Sig) (c :: Nat)
(w :: Wk)@ and the retained syntax of the judgment, then
@WkChain c w g' g ->@. Each one has a public form at cutoff 'Zero' along
'WkOk'.

  * lookupWkChain: @LookupEntry g x e -> LookupEntry g' (wkVarAt w c x)
    (wkEntryAt w c e)@, after 'lookupWk' ("DHCore.Dep.Context").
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
  * logicalTyWkChain: @LogicalHasType sig g lvl e a ->
    LogicalHasType sig g' lvl (wkEAt w c e) (wkTyAt w c a)@.
  * logicalLitBranchesWkChain: @LogicalLitBranches sig g lvl ks es t ->
    LogicalLitBranches sig g' lvl ks (wkEsAt w c es) (wkTyAt w c t)@.
  * logicalSlotsOkWkChain: @LogicalSlotsOk sig g slots xs kos es env ->
    LogicalSlotsOk sig g' slots (wkTysAt w c xs) (wkRArgsAt w c kos)
    (wkEsAt w c es) (wkArgsAt w c env)@.
  * logicalAltsWkChain: @LogicalAltsOk sig g q alts cs ts r ->
    LogicalAltsOk sig g' (wkTyAt w c q) (wkEsAt w c alts) cs
    (wkTysAt w c ts) (wkTyAt w c r)@.
  * logicalAltsRWkChain: @LogicalAltsROk sig g q alts cs ts i d j r ->
    LogicalAltsROk sig g' (wkTyAt w c q) (wkEsAt w c alts) cs
    (wkTysAt w c ts) (wkTyAt w c i) d j (wkTyAt w c r)@.

The last five fold single-insert lemmas that do not exist yet:
@logicalTyWk@, @logicalLitBranchesWk@, @logicalSlotsOkWkEnv@,
@logicalAltsWk@ and @logicalAltsRWk@. They are mutually recursive, and
they follow 'tyWk', 'litBranchesWk', 'slotsOkWkEnv', 'altsWk' and
'altsRWk' in "DHCore.Dep.Weaken", restricted to the logical constructors.
They go in a new module, with the folds. The four kind-level lemmas
('logicalWfIdxWk', 'logicalKArgsWk', 'logicalKindWk', 'logicalRuntimeWk')
are in "DHCore.Dep.Logical.NbE" and are not exported yet.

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
