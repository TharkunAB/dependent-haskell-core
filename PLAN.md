# Plan: a kernel for the Dependent Core of the fork

The first kernel (`DHCore.*`) checks System F with algebraic datatypes,
`case`, `let` and `fix`, and has a proof of progress and preservation. The
target is the Core that the fork produces for `-XDependentTypes` modules.
This document describes that Core, the design of a second kernel for it,
and the slices in which the kernel grows. Each slice comes with its proof.
A slice that cannot be finished with its proof stays a written plan.

## The target: the Core of the fork

`GHC.Core.TyCo.Rep` and `docs/dependent-haskell/CORE.md` in the fork
describe the representation. Real `-O0` Core of small modules shows the
forms that a kernel must check:

```text
tag :: foreach (n :: Nat) -> Tag n                  -- DepFunTy, TermVarTy n
tag = \ (n :: Nat) ->
  case n of {                                       -- a retained match
    Z co   -> (MkTag @Z True) `cast` (Sub (Sym (Tag co)_N) :: Tag Z ~R# Tag n);
    S _ co -> (MkTag @(S _) False) `cast` (...)     -- co :: n ~# S _
  }

replicateV = \ (@a) (n :: Nat) (ds :: a) ->
  case n of {
    Z co    -> ($WVNil @a) `cast` (Sub (Sym (Vec <a>_N co)_N) :: Vec a Z ~R# Vec a n);
    S n1 co -> ($WVCons @a @n1 ds (replicateV @a n1 ds)) `cast` (...)
  }
headV = \ (@a) (n :: Nat) (ds :: Vec a (S n)) ->
  case ds of { VCons @n1 co x _ -> x }              -- a GADT match: n1 :: Nat, co :: S n ~# S n1
```

The forms, and what they mean for a kernel:

* **`DepFunTy flag b t`** (`foreach (b :: a) -> t`, visible or invisible).
  The binder `b` is a runtime value, and `t` can mention it. `forall` binders
  are erased and are `ForAllTy`. A binder that does not occur in `t` becomes
  an ordinary arrow.
* **`TermVarTy x`**: a local runtime variable in a type. Its kind is the type
  of `x`. Only variables with a retained role occur: `foreach` binders and
  the fields of retained matches.
* **Promoted constructors** (`'Z`, `'S (TermVarTy k)`) build index terms.
  An argument of a dependent application is an index term: a variable or a
  constructor tree (`replicateV @Bool (S n) True`). Core binds a computed
  argument to a name first.
* **Retained matches**: a `case` on a retained scrutinee binds, in each
  alternative, a trailing coercion variable `co :: scrut ~# C fields`.
* **GADT matches** bind existential type variables (of index kinds such as
  `Nat`) and the equality coercions of the constructor.
* **Casts and coercions**: nominal `Refl`, `Sym`, `Trans`, variables,
  congruence (`TyConAppCo`, also through promoted constructors), `Sub`
  (nominal to representational), and decomposition (`SelCo`) in GADT code.
  `DepFunCo` and `TermAppCo` are congruences for the new type forms.
* **Source-table families** `T:f` (closed type families with the certified
  equations of a term function `f`) and `U:f` (equationless families for an
  uncertified `f` when a plugin is active). Their axioms occur in casts.
* **`TermAppTy f arg`**: an opaque call of a local function value in a type.
  The fork does not evaluate it: "This rule does not add an evaluator to
  type equality" (Note [Opaque native call indices]).
* **Retained constructor fields** (`MkT :: foreach (n :: Nat) -> Vec a n -> T`)
  bind earlier fields in the types of later fields (Note [Retained
  constructor field telescopes] in `GHC.Core.DataCon`).
* `ExistsTy` (erased existentials) and matchability flags on arrows.

The central fact: **type equality in Core is syntactic.** Every refinement
goes through a coercion in a cast. A kernel for this Core needs coercion
checking, but no conversion checker (no evaluator in type equality), until
it must justify axioms in closed coercions (slice 3).

## Design of the second kernel

**One namespace.** Types mention term variables, so the kernel uses one
de Bruijn namespace for type variables, term variables and coercion
variables, as GHC Core and DC do. A context is a telescope of entries: a
type variable with its kind, an ordinary term variable, a retained term
variable, or a coercion variable with its two endpoints. One shift and one
substitution function on each syntax category serve all kinds of variables.
The substitution takes a replacement for each position (a type, a coercion
and an expression), so that one set of commutation lemmas and one
substitution lemma for typing cover all binders. The lemmas of
`DHCore.Lemmas` carry over, with cases for the new constructors.

**Which variables occur in types.** In the fork's Core, any local term
variable can occur in a type, as a rigid skolem. Real `-O0` Core shows this:

```text
useInType :: Nat -> Bool                  -- an ordinary arrow
useInType = \ (n :: Nat) -> untag @n (tag n)
callComputed = \ (m :: Nat) -> (\ (n :: Nat) -> untag @n (tag n)) (plus1 m m)
tagPlus = \ (n :: Nat) (m :: Nat) -> tag (plus n m)   -- :: Tag (T:plus n m)
fieldTag = \ (ds :: Maybe Nat) -> case ds of { Nothing -> True; Just k -> untag @k (tag k) }
```

`mkDepFunTy` turns a `foreach` binder that does not occur in the result into
an ordinary arrow, so the arrow does not tell whether a binder occurs in a
type. A caller can pass any expression (`plus1 m m`), and an ordinary match
binds lazy fields that occur in types (`k`). Core Lint never substitutes
such an argument into a type: it substitutes only at a dependent
application, whose argument must be an index term (a variable, a
constructor tree, or a call of a certified function, as `T:plus n m`).

A typed small-step semantics substitutes arguments into the body, also into
the types in the body. Substitution of `plus1 m m` for `n` puts a thunk into
a type. Thus progress and preservation by substitution hold only for a
fragment of Core. The second kernel checks this fragment, which we call
**index-disciplined Core**:

* A binder is retained (`ELamR` and `TPi`) when GHC gives its lambda a
  `DepFunTy` type, that is, when the binder occurs in the type of the body.
  The kernel type of a binding is then the GHC type. A binder that occurs
  only in a type inside the body, under an ordinary arrow, is outside the
  fragment: the kernel needs it retained, but a caller can give a computed
  argument. (A canonicalisation `TPi a b = a -> b`, where `b` does not
  mention the binder, would accept such callers, and that is not a kernel
  judgment.)
* An application of a retained function needs an index term as its
  argument: a judgment `Reflect sig g e i d` relates an index term `e` of
  the index datatype `d` (a retained variable or a constructor tree of
  index terms) to its type-level form `i`. A derivation of it contains the
  typing of `e` and the kinding of `i`.
* A match whose fields occur in types needs an index term as its scrutinee
  (a retained match). Its fields are retained, and each alternative gets the
  coercion `i ~ C fields`. The fields of an ordinary match, and the binders
  of `let` and `fix`, cannot occur in types.
* The kinding judgment enforces this: an ordinary variable has no kind as
  an index.

Then the reduction only substitutes index terms into types. The importer
reports Core outside the fragment (`callComputed`, `fieldTag`) as outside
the subset, not as a kernel failure, until slice 1b. Calls of certified functions in
arguments (`tagPlus`) come with the source-table families of slice 3.

**Decision: lazy expressions in types follow Pico.** The full Core lets a
type mention a variable that is bound to a thunk. We follow Pico, the core
calculus of Eisenberg's thesis (*Dependent Types in Haskell: Theory and
Practice*, 2016, chapter 5): the reduction is call by name, any expression
can occur in a type, and type safety holds through a consistency lemma for
the coercions (section 5.10), not through a heap or deep-strict
arguments. Slice 1 keeps index terms only. Slice 1b removes this
restriction. The syntax of slice 1 has no restriction: it is in the
judgments `Reflect` (a premise of the rules for a dependent application and
a retained match) and in the kinding rules, which give a kind to a retained
variable (`KVarR`) but not to an ordinary one. Some rules and steps of
slice 1 also depend on it; slice 1b lists them.

**Coercions without push rules.** In slice 1, coercions are nominal and
have no axioms. Then a coercion in an empty context relates two equal types
(a lemma by induction on the coercion), and a cast reduces by removal
(`ECast e co` steps to `e`). The reduction never meets a coercion variable
in a closed term: a match substitutes `CoRefl` for the coercion of its
alternative. This avoids the push rules of System FC. `Sub` is the identity
while there are no newtypes. Slice 1b adds reduction to equality, so it
replaces cast removal by the push rules and the lemma by consistency. The
plan does not yet fix whether slice 1b comes before or after slice 2.

**Checker.** `synth` returns a derivation, so it is sound by construction.
Completeness (a refutation of all derivations) is deferred: it needs
uniqueness lemmas for kinds and coercion types, and doubles the checker. The
first proof recovers erased types with `synth` and its refutations
(`allBodyOf`, `conArgsOf`); without completeness, the second proof uses a
type reconstruction by recursion on the derivation, with the context and
the expression as retained arguments.

**Modules.** The second kernel is a new module tree, `DHCore.Dep.*`. The
first kernel stays as it is, with its tests, until the second kernel covers
its subset.

## Slice 1: dependent functions, retained matches and casts

**Syntax.**

* Kinds: `KType`, and `KIdx d` (the values of an index datatype `d`: a
  datatype without parameters whose fields are index datatypes, such as
  `Nat` and `Bool`).
* Types: variables, ordinary arrows, `TAll k t` (erased, of kind `KType` or
  `KIdx d`, as in `forall (n :: Nat).`), `TPi a t` (`foreach`, with `a` an
  index datatype),
  `TCoArr t1 t2 t` (a coercion argument, for the alternatives of retained
  matches), `TCon d args` (datatypes with parameters of both kinds, such as
  `Tag (n :: Nat)`), and `TPro d i args` (a promoted constructor).
* Coercions: `CoVar`, `CoRefl`, `CoSym`, `CoTrans`, `CoCon` and `CoPro`
  (congruence through a datatype and through a promoted constructor).
* Expressions: the forms of the first kernel, and `ELamR` (a `foreach`
  lambda), `ECaseR` (a retained match), `ECast`, `ECoLam` and `ECoApp`.

**Judgments.** `HasKind sig g t k`, `CoHas sig g co t1 t2`, `Reflect sig g e i d`,
`HasType sig g e t`, and `WfSig sig`. The rule for a dependent application
gives `substTy 0 i b`, and the rule for a retained match types each
alternative as a function of its fields and of the coercion
`i ~ C fields`.

**Reduction.** Call by name, as in the first kernel, with the new steps:
a `foreach` beta step, a coercion beta step, cast removal, and a retained
match on a constructor tree, which applies the alternative to the fields and
to `CoRefl`.

**Proof.** Progress and preservation, as in the first kernel. The new
lemmas: the commutation lemmas for the new type and coercion constructors,
stability of `HasKind`, `CoHas` and `Reflect` under weakening and
substitution, the generic typing lemmas, and "a coercion in an empty context
relates equal types". A rule for an ordinary binder removes the binder from
the body type with a substitution of a junk type (`TyLam`, `TyLet`,
`TyCoApp`), so no strengthening lemma is necessary: an ordinary variable has
no kind, and the substitution only lowers the indices.

**Importer.** Read `-O0` Core of `-XDependentTypes` modules: `DepFunTy`
(both visibilities, as one `TPi`; the cast `DepFunCo` between them is in
slice 4), `TermVarTy`, promoted constructors of index datatypes,
retained matches with their coercion binders, casts with `Refl`, `Sym`,
`Trans`, `Sub`, coercion variables and `TyConAppCo`. A lambda binder with a
`DepFunTy` type becomes `ELamR`. Modules such as the `Tag` example above
are in the subset. GADTs are not (slice 2), and Core outside
index-disciplined Core is reported as outside the subset.

**Order.** First the syntax with its shift and substitution functions,
with a check that each one gets a source table. Then two probes: "a
coercion in an empty context relates equal types", and the retained match
step through the type of an alternative. Then the rest.

**Size.** About as large as the first kernel and its proof together
(an estimate of 2500 to 3500 lines). Stop rule: if preservation does not
close, keep the checker and the importer, write down where the proof stuck,
and do not commit a partial proof.

**Status: done.** `src/DHCore/Dep/` (about 3,900 lines) has the syntax, the
judgments, weakening, the substitution lemma, progress, preservation, a
typed evaluator and a checker. Changes from the plan above:

* `Reflect sig g e i d` records the datatype of the index term and, for a
  constructor tree, the constructor and its field types. Then a derivation
  gives the typing of the term and the kinding of its index form, which the
  substitution lemma needs at a retained variable. The rules for a
  dependent application and a retained match have no separate typing
  premise for the index term.
* The checker is sound by construction (it returns a derivation or
  nothing), not complete. Completeness needs uniqueness lemmas for each
  judgment and adds no trust. The lemmas recover types from derivations
  (`typeOfD`), not from the checker.
* The importer (`importer/DHCore/DepImport.hs`) checks
  `importer/examples/DepTag.hs` at -O0 (10 bindings, with evaluation of the
  closed values) and at -O1 (9 bindings; the worker of a recursive
  function has a levity-polymorphic kind). A mutation mode changes the
  first cast or lambda of each binding, and the kernel rejects each change.
  `importer/examples/DepOutside.hs` shows the reports for a computed
  argument (`TermAppTy`), a GADT, a retained value of a type that is not an
  index datatype, and the `DepFunCo` cast of an invisible `foreach`.

## Slice 1b: arbitrary expressions in types

This slice follows Pico (Eisenberg's thesis, chapter 5), with the section
and lemma numbers of the thesis.

**Syntax and judgments.**

* A type form `TTm e`: the type-level form of an arbitrary expression `e`
  of an index datatype. The index terms keep their structural forms (`TVar`
  and `TPro`). `Reflect` gets one more rule: any expression `e` with
  `HasType sig g e (TCon d [])` has the form `TTm e`. Kinding and typing
  then depend on each other, as in Pico, where types and terms are one
  syntax (section 5.2).
* An ordinary variable can then occur in a type, inside `TTm`, so the rules
  `TyLam`, `TyLet` and `TyCoApp` lose the lowering by a junk substitution,
  and the result type of a beta step substitutes the argument into the
  types (section 5.7.2).
* Equality includes beta reduction (section 5.8.7): a coercion form for a
  reduction step of an expression in a type, with congruence.

**Reduction.** A closed coercion no longer relates equal types, so cast
removal is not type-correct. The steps become those of Pico: a cast of a
value moves into the value with the push rules (section 5.7.4), and a
retained match evaluates its scrutinee, then gives the alternative the
coercion from the scrutinee to the constructor tree that it reduced to.

**Proof.** Preservation follows appendix C.9; the substitution lemma
extends to expressions inside types (appendix C.6). The thesis names one
hard case of preservation: `S_KPush` (section 5.9), the push rule for a
`case` whose scrutinee is a constructor value under a cast. It moves the
cast into the fields with the coercions of `build_kpush_co`, without the
lifting lemma of earlier System FC proofs. Slice 1b needs it for `ECase`
and `ECaseR`. Progress (appendix C.11) needs consistency (section 5.10,
appendix C.10):

* Lemma C.74 (Consistency): a coercion in a context of only irrelevant
  type variables relates compatible types (Figure 5.16, section 5.10.1).
  It replaces "a coercion in an empty context relates equal types".
* A parallel rewrite relation on types (section 5.10.2), with the
  substitution lemma C.51.
* Confluence of the rewrite relation, from the local diamond lemma C.54
  (section 5.10.2.2).
* Completeness (section 5.10.3, Lemma C.62): the two types of a coercion
  are joinable under the rewrite relation. The case for transitivity uses
  confluence.
* From completeness to consistency (section 5.10.4): joinable types are
  compatible (Lemma C.72), also after erasure of coercions (Lemma C.73).

Pico has no roles (section 5.1.4), and the coercions of this slice are
nominal, so the proof does not need roles.

**What changes in slice 1.** The syntax and the judgments `HasKind`,
`CoHas` and `Reflect` stay; `Reflect` and the kinding get new rules. These
parts of slice 1 assume the restriction and change:

* the junk type replacement of the beta, `let` and `fix` steps (`SBeta`,
  `SLet`, `SFix`): the replacement becomes the type form of the argument;
* the lowering of the body type in `TyLam`, `TyLet` and `TyCoApp`, and the
  non-binding arrow `TArr`: the result type of an ordinary function can
  mention its binder, so every binder needs a binding function type, as in
  Pico, where each binder of a function type has a relevance annotation
  (section 5.3);
* the step `SCast` and the lemma `coClosed`: push rules and consistency
  (above);
* the weakening and substitution lemmas and `preserve`, for these rules.

**Importer.** After this slice the importer accepts lazy Core: a computed
argument of a retained function (`callComputed`), a binder that occurs in a
type of the body under an ordinary arrow, and a field that occurs in a type
(`fieldTag`). `tagDouble` of `importer/examples/DepOutside.hs` also needs
slice 3: its case binder has the type `Tag (T:double n)`, a source-table
family. Calls of retained function variables in types (`TermAppTy`) stay
opaque, as in slice 4.

**Size and stop rule.** The consistency proof (about 15 pages in appendix
C.10) and `S_KPush` are the largest parts. The stop rule of slice 1 applies: if
consistency does not close, the slice stops with a written plan, and the
kernel of slice 1 stays as it is.

## Slice 2: GADTs

* Constructors with existential type variables and equality fields (the
  `eq_spec` of a GADT constructor). A construction passes coercions, and a
  match binds the existentials and the coercions.
* Coercion decomposition (`SelCo`): from `T as ~ T bs`, derive `a_j ~ b_j`.
  In an empty context, the lemma "closed coercions relate equal types" still
  holds, so decomposition needs no push rule. If slice 1b comes first, the
  consistency proof covers `SelCo` too (Pico: section 5.8.6, "Equality can
  be decomposed").
* Target: the `Vec` programs (`replicateV`, `headV`) above.

## Slice 3: source-table families

* The signature gets the certified equations of `T:f` families, and
  coercions get axioms.
* A closed coercion with an axiom relates two types with the same normal
  form under the equations. The kernel needs a normaliser for the families
  in types, with fuel; the fork certifies that the equations terminate
  (size-change termination), but the kernel cannot use that fact, so the
  theorem holds for the normal forms that the normaliser finds.
* Cast removal then needs "equal normal forms" instead of "equal types",
  and progress needs consistency: no closed coercion relates distinct
  constructors. The consistency proof of slice 1b extends to the axioms,
  as the proof of Pico does (section 5.10).
* `U:f` families have no equations: they stay opaque, and only reflexive
  coercions relate them.

## Slice 4: the other dependent forms

* `TermAppTy`: an opaque call of a retained function variable in a type,
  with `TermAppCo`. No evaluation and no injectivity.
* Retained constructor fields (dependent records such as `Sigma`).
* `DepFunTy` visibility casts, `DepFunCo`, `ExistsTy`, and matchability.

## Slice 5: newtypes and representational coercions

* Newtype axioms, roles, and the push rules of System FC (casts of
  functions and of constructors, with coercion decomposition, the lifting
  lemma, and consistency with fuel for recursive newtypes).

## Compiler limitations that shape the design

* Plain de Bruijn syntax (`repros/PolyRecAccumNotCertified.hs`,
  `repros/NonRecIndexedNotCertified/`).
* A caller for each function with three or more arguments that does not
  match on the first argument (`repros/UncalledNotCertified/`).
* Helpers with an erased variable in variable cases
  (`repros/RetainedGivenCongruence.hs`).
* Parameters of new GADTs with retained fields in the order of their first
  use (`repros/RetainedFieldOrderLint.hs`).
* One retained copy for each kind (`repros/KindPolyRetained.hs`).

## Switching to scope-indexed syntax

The kernel uses plain de Bruijn indices because GHC does not certify the
operations on a scope-indexed syntax (Note [Plain de Bruijn syntax] in
`DHCore.Type`). When the compiler certifies them, the switch below makes
scope a property of the syntax, and removes the scope judgments. The text
below describes the first kernel, with two namespaces. For the second
kernel, the same steps apply with one index: the length of the telescope.

**Prerequisites.** Run `repros/check-repros.sh`. The switch needs both of
these to print `CHANGED`:

* `NonRecIndexedNotCertified`: non-recursive helpers such as `thickSucc`,
  `substVar` and `instTy` on an indexed type must get source tables.
* `PolyRecAccumNotCertified`: `shiftTy` and `substTy` change the scope index
  (`n` to `Succ n`) and the cutoff (`c` to `FS c`) under `TAll`.

`UncalledNotCertified` and `RetainedGivenCongruence` do not block the
switch: the workarounds of the current kernel (a caller in the module, and
helpers with an erased variable) also work for the indexed syntax.

**Syntax.** On a branch `scoped-syntax`:

* `data Ty (n :: Nat)` with `TVar :: Fin n -> Ty n`, `TArr`,
  `TAll :: Ty (Succ n) -> Ty n` and `TCon :: Nat -> List (Ty n) -> Ty n`.
* `data Expr (n :: Nat) (m :: Nat)` with `EVar :: Fin m -> Expr n m`,
  `ELam :: Ty n -> Expr n (Succ m) -> Expr n m`,
  `ETLam :: Expr (Succ n) m -> Expr n m`, and the other forms with the same
  indices.
* The operations take `Fin` cutoffs: `thin`, `thick`,
  `shiftTy :: Fin (Succ n) -> Ty n -> Ty (Succ n)`,
  `substTy :: Fin (Succ n) -> Ty n -> Ty (Succ n) -> Ty n`, and the same
  on expressions. The first version of `DHCore.Type` (commit `09eb0cf`) has
  `thin`, `thick` and `shiftTy` in this form.
* The term context becomes `Vec (Ty n) m`, and `Lookup` becomes
  `lookupVec` in the index of `TyVar`.
* Keep the field types of a declaration plain: `MkDecl :: foreach (k :: Nat)
  -> List (List (Ty k)) -> Decl` cannot be promoted
  (`repros/PromotedRetainedField.hs`). Keep `List (List RawTy)` with a scope
  check in `WfSig`, or index the signature by a list of arities.

**What gets simpler.** `WfTy` keeps only the arity check of `TCon`, and
`Lt`, `wfShift`, `wfSubst` and their list versions go away. `Le` premises
of the type lemmas become `Fin` cutoffs, and `tri` compares two `Fin`
values. `typeUnique` and `synth` do not change in shape.

**What gets harder.** All type lemmas use polymorphic recursion on the
scope index, so each recursive call needs a type application. The
variable cases still need helpers with an erased variable. The importer
must build `Fin` indices, and an index out of range becomes an importer
error instead of a kernel rejection.

**Order.** Port `DHCore.Type` and its lemmas first, and check that the
source tables exist (`ghc --show-iface`). Then port `DHCore.Expr`,
`DHCore.Subst` and the typing judgment, then the checker, `DHCore.Eval`
and the preservation proof. Keep the plain kernel on `main` until the
branch passes `scripts/check.sh`.
