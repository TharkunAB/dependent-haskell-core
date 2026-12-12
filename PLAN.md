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

At each verified checkpoint, record standalone compiler totality verdicts,
kernel test counts at both optimization levels, self-hosted binding coverage
and mutation results, and coverage of the native compiler fixtures.
Report skipped bindings and keep the two corpora separate.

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

Then the reduction only substitutes index terms into types. Slice 1
checked this fragment, and its importer reported Core outside the fragment
(`callComputed`, `fieldTag`) as outside the subset. Slice 1b replaces the
fragment with the design of Pico (below): any expression of an index
datatype can occur in a type, and `callComputed`, `fieldTag` and
`tagDouble` are in the subset (`importer/examples/DepLazy.hs`). The
equations of source-table families (`tagPlus` reduced to a value) come
with slice 3.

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
replaces cast removal by the push rules and the lemma by consistency.
Slice 1b comes before slice 2.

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
and lemma numbers of the thesis. It comes next, before slice 2. If its proof
stalls, PLAN.md records where, and slice 2 follows under the cast removal of
slice 1.

**Acceptance case.** `tagDouble` (in `importer/examples/DepOutside.hs`
for slice 1, now in `importer/examples/DepLazy.hs`): a
retained call with a computed argument, `tag (double n)`, which the -O0
Core of the fork inlines to a lambda applied to `double n`. Its case binder
has the type `Tag (T:double n)`: the importer translates an application of
the source-table family of a function `f` of the module to the call of `f`,
so this case needs no normaliser for the family (slice 3 replaces the
reference with the definition of `f`). `callComputed` and `fieldTag` (above) are also targets.

**Syntax.**

* A type form `TTm e`: an expression `e` of an index datatype in a type,
  when `e` is not an index term. Index terms keep their forms (`TVar` for a
  variable, `TPro` for a constructor tree), and `reflect` gives the
  canonical form of every expression (`TTm e` for the others). A
  substitution keeps canonical forms when its type replacement is the
  `reflect` of its expression replacement.
* `substTy` gets the coercion and expression replacements too, because a
  type can contain an expression. The commutation lemmas of types then need
  the same lemmas for expressions and coercions; the three sorts are
  mutually recursive.
* The junk replacements are closed, so that shift and substitution keep
  them: `TCon 0 []`, `CoRefl (TCon 0 [])` and `ETy (TCon 0 [])`, the
  expression form of a type (slice 1 uses `EVar 0` for the expression).
* Coercions: `CoStep e e'` relates `TTm e` and `reflect e'` when `e` takes a
  step, as in Pico, where equality includes beta reduction (section
  5.8.7). The step relation moves before the judgments, and its derivations
  are stable under shift and substitution (a lemma, from the commutation
  lemmas), because the alternative of a match gets a coercion that can
  contain `CoStep` and moves under binders. `CoNth k co` decomposes a
  coercion between two applications of the same datatype or promoted
  constructor (section 5.8.6, "Equality can be decomposed"); slice 2 uses it
  for GADTs. `CoField j k co` relates the field types `k` of constructor `j`
  at the two type arguments of `co`; it is the analogue of Pico's
  `build_kpush_co` (section 5.9), and its rule reads the field type from the
  signature. GHC does not produce these three forms: only the reduction
  makes them.
* A retained match `ECaseR i e co r alts` carries the index `i` against
  which its alternatives are typed, and a coercion `co : i ~ reflect e`. The
  importer and the checker give `i = reflect e` and `co = CoRefl i`. A step
  of the scrutinee extends the coercion with `CoStep`, and the match on a
  constructor tree gives `co` to the alternative.

  This differs from Pico. Pico types an alternative against the scrutinee
  `τ0` (rule `Alt_Match`, section 5.6.5 and appendix B.2), and the step
  `S_Case_Cong` (section 5.7.3) changes the scrutinee but not the
  alternatives, whose types mention `τ0`. The preservation proof treats
  `S_Case_Cong` "by induction" (appendix C.9), which does not account for
  the alternatives. We have not found where the thesis handles this; the
  explicit coercion avoids the question.

**Judgments.** Any variable of an index datatype type can occur in a type,
and `TTm e` has kind `KIdx d` when `e` has the type `TCon d []`, so kinding
and typing depend on each other, as in Pico (section 5.2). The judgment
`Reflect` of slice 1 goes: the argument of a dependent application is any
expression of an index datatype type, and its type form is `reflect e`. The
rules `TyLam` and
`TyLet` get a premise that the body type does not mention the binder (GHC
gives the lambda a `DepFunTy` otherwise, and the importer uses `ELamR`);
`TyCoApp` substitutes the coercion argument into the body type, because an
expression in a type can mention a coercion variable. The kinds of field
types stay first order: a parameter occurs only as a field or as an
argument of a datatype or a promoted constructor (this keeps the lifting of
a coercion through a field type to `CoCon` and `CoPro`; newtypes and slice
5 lift it).

**Reduction.** The steps of slice 1 stay, with these changes. A beta step,
a `let` and a `fix` put `reflect` of the argument into the types, also for
an ordinary binder, because any variable of an index datatype type can now
occur in a type. A cast of a lambda, a type lambda or a coercion lambda steps
to its body, as in slice 1. A cast of a constructor value moves into the
fields (`S_KPush`, section 5.9): `ECast (ECon d j ts es) co` steps to
`ECon d j ts' es'`, where `ts'` are the arguments of the right type of `co`
(a function on closed coercions, which agrees with the coercion judgment)
and field `k` is cast with `CoField j k co`. The three cast steps are
disjoint, so the step relation stays deterministic. A retained match steps
its scrutinee (`S_Case_Cong`) and extends its coercion. The pushed fields
need the kinding of the field types at `ts'`: an instantiation lemma for
`substParams`.

**Consistency.** Progress needs consistency (section 5.10): a closed
coercion relates compatible types (Lemma C.74 and Figure 5.16; the context
of C.74 has only irrelevant type variables, and ours is empty). The proof
follows the structure of section 5.10, simplified for the coercions of this
kernel, which have no axioms, no kind coercions and no congruence under
binders:

* The rewrite relation (section 5.10.2): a step of the expression of a
  `TTm` at a position that the congruences `CoCon` and `CoPro` reach. The
  step relation is deterministic, and two positions are equal or disjoint,
  so the relation has the diamond property and is confluent. This replaces
  the parallel rewrite relation of the thesis and its local diamond lemma
  (Lemma C.54).
* Completeness (section 5.10.3, Lemma C.62): the two types of a closed
  coercion are joinable under the rewrite relation. The cases for
  transitivity and for `CoNth` use confluence.
* From completeness to consistency (section 5.10.4, Lemma C.72): the
  rewrite relation keeps the head of every type except `TTm`, so joinable
  types with heads have the same head; a type without a position (a
  function type) is joinable only with itself. Thus a closed coercion from
  a function type relates equal types, and a closed coercion between
  datatype types relates the same datatype, with joinable arguments.

**Proof.** Preservation follows appendix C.9, with the substitution lemma
for expressions inside types (appendix C.6) and the `S_KPush` case (the one
hard case of the thesis, section 5.10). Progress follows appendix C.11 with
the consistency lemma. Pico has no roles (section 5.1.4), and the
coercions of this slice are nominal.

**What changes in slice 1.** The judgments and the steps change as
described above; the lemmas of slice 1 get the new cases. In particular:
the representation of retained matches; the junk values; the type
replacements of `SBeta`, `SLet`, `SFix` and of the substitution base cases;
the lowering in `TyLam`, `TyLet` and `TyCoApp`; the step `SCast` and the
lemma `coClosed` (replaced by consistency); the variable rules of kinding;
and the place of the step relation in the module order.

**Findings of checkpoint 1.** The syntax with expressions in types gets
source tables for every function, and the five commutation families close
for the three sorts. The replacements of a substitution are one record
(`Repl`), so that each lemma has the statement of slice 1. Two facts shape
the next steps:

* A retained copy of a list of types (`IsTys us`) is rejected now that `Ty`
  contains `List Expr` (repros/RetainedNestedList.hs); the copies use an
  equality field (`ts :~: us`).
* A substitution keeps canonical forms (`substTy c s (reflect e) =
  reflect (substE c s e)`) only when its type replacement is the `reflect`
  of its expression replacement. For a type or a coercion variable it is
  not, and an expression `EVar c` breaks the equation. The kernel therefore
  makes every substitution coherent: a type or a coercion variable gets the
  expression replacement `ETy t`, a form without a typing rule, with
  `reflect (ETy t) = t` (Note [Coherent replacements]). Then `Step` and
  `CoStep` are stable under shift and substitution without types.
* The side condition of `TyLam` and `TyLet`, and the first-order field
  types, use one judgment: no variable below a bound occurs free (for the
  three sorts).
* A substitution can put any expression of an index datatype into a type,
  so the type form of a constructor tree must be well kinded at every
  depth. Index datatypes are therefore closed under fields: the signature
  gets flags that a check confirms once (`IdxFlags`), and `IdxDecl` is that
  check and the flag of one datatype (Note [Index datatypes]). The variable
  rules of kinding and the rule for `TTm` require `IdxDecl`.
* With `IdxFlags`, the type form of any expression of an index datatype is
  well kinded (`reflectKind` in `DHCore.Dep.Meta`), so `Reflect` adds
  nothing to the typing of the argument and goes.

**Status: done.** Slice 2 is next. The modules of the slice:

* `DHCore.Dep.Syntax` and `DHCore.Dep.Lemmas` (generated): expressions in
  types, coherent replacements (`cohRepl`, with `ETy` for type and coercion
  variables), and the five commutation families for the three sorts.
* `DHCore.Dep.Ends`, `DHCore.Dep.Step`: the types of a coercion as
  functions that can fail (`coLeft`, `coRight`), and the deterministic step
  relation with the push rule.
* `DHCore.Dep.StepLemmas`: steps are stable under shift and coherent
  substitution.
* `DHCore.Dep.Consistency`: the rewrite relation (with `ReflectForm`
  evidence, so that a step never gives a function type or a datatype type),
  the diamond lemma, confluence, transitivity of joinability, and the
  compatibility lemmas (`joinRigid`, `joinCon`, `joinPro`, `joinNth`).
  Slice 3 replaces this module with the parallel rewrite relation (see
  "Slice 3", checkpoint 3).

* `DHCore.Dep.Fresh` (generated): the freshness judgment and its lemmas.
* `DHCore.Dep.Typing`: the judgments of slice 1b.
* `DHCore.Dep.Complete`: completeness of closed coercions (Lemma C.62), and
  consistency for function types and datatype types (`closedFun`,
  `closedCon`). Checkpoint 2 is closed.

Step 4 is done:

* `DHCore.Dep.Context`, `DHCore.Dep.Weaken`: type reconstruction and
  weakening; kinding, coercions and typing are mutually recursive.
* `DHCore.Dep.Meta`: the type form of an index expression is well kinded
  (`reflectKind`, with the flags), and the types of the alternatives of a
  retained match.
* `DHCore.Dep.Subst`: the substitution lemma, stated for coherent
  replacements `cohRepl k0 e0`; the side condition of `TyLam` and `TyLet`
  follows from `freshSubstTy`.
* `DHCore.Dep.Preserve`: preservation. The push uses `closedCon` and the
  agreement of `coRight` with the coercion judgment on closed coercions
  (`coEndsOk`); each pushed field is a cast with `CField`, and its kind
  follows from the kinds of the new arguments (`paramsKind`). The cast of a
  lambda uses `closedFun`. A step of the scrutinee of a retained match
  extends its coercion with `CStep`, because a stepping expression has the
  form `TTm` (`stepReflect`).
* `DHCore.Dep.Eval`, `DHCore.Dep.Run`: progress, and the fuel-bounded
  evaluator whose type states preservation.

Step 5:

* `DHCore.Dep.Check`: a sound checker. The flags of the index datatypes are
  a greatest fixed point, checked once; the freshness side condition and
  syntactic equality are generated decisions (`DHCore.Dep.Fresh`,
  `DHCore.Dep.Eq`); a step coercion is checked by computing the step
  (`stepOf`).
* `test/DepTests.hs`: `tag (double n)`, `tag` of a computed expression, and
  a retained match on an ordinary variable are typed and evaluated.
* The importer translates the source-table family `T:f` of a function of
  the module (and `TermAppTy`) to `TTm` of the call, drops the index-term
  limits, and gives a retained match the index `reflect` of its scrutinee
  and the reflexive coercion. `importer/examples/DepLazy.hs` holds
  `tagDouble`, `useInType`, `callComputed` and `fieldTag`.

**Order and stop rule.** Risk first. With the simplified coercions,
consistency is a small proof; the cost and the compiler risk are in the
source tables of three mutually recursive sorts and in the commutation
lemmas across them.

1. The syntax with `TTm`, `CoStep`, `CoNth` and `CoField`, the closed junk
   values, the substitution functions with three replacements in all sorts,
   and a check that each function gets a source table. Then one
   commutation family (`substSubst`) end to end for the three sorts. This is
   the first checkpoint: if it does not close, the slice stops here with a
   written plan, and slice 2 follows under cast removal.
2. The other commutation families, and the stability of `Step` under shift
   and substitution.
3. Consistency: the rewrite relation, its confluence, completeness and the
   compatibility of joinable types (second checkpoint).
4. The judgments, weakening, substitution, progress with the push rules,
   and preservation.
5. The checker, the tests, and the importer with `tagDouble`.

The size is probably larger than slice 1 (an estimate of 3000 to 5000
lines, most of it the lemmas over three mutually recursive sorts).

## Slice 2: GADTs

The target is the `-O0` Core of GADT code (checkpoint 2 adds it as `importer/examples/DepVec.hs`):

```text
headV = \ (@a) (@(n :: Nat)) (ds :: Vec a (S n)) -> case ds of { VCons @n1 co x _ -> x }
tailV = ... case ds of { VCons @n1 co _ xs -> xs `cast` (Sub (Vec <a>_N (Sym (SelCo:Tc(0,N) co)))_N) }
replicateV = ... S m co -> ($WVCons @a @m ds (replicateV @a m ds)) `cast` (...)
```

**Syntax.**

* A constructor is a telescope, `MkCon xks eqs fs`. It has the kinds of its
  existential type variables, its equations `l ~ r`, and its fields. The
  equations and the fields are first-order types over the parameters and
  then the existentials. Thus parameter `p` is `TVar p`, and existential `i`
  is `TVar (n + i)` for `n` parameters. A vanilla constructor has no
  existentials and no equations.
* Construction gives all of the telescope: `ECon d j ts xs cs es`, with the
  parameter types, the existential types, a coercion for each equation, and
  the fields. Core builds GADT values with the wrapper (`$WVCons @a @m x xs`).
  The importer gives the worker the parameters from the equation spec of the
  constructor, and reflexive coercions.
* Index datatypes (the promotable ones) stay vanilla. `reflect` gives `TPro`
  only for a vanilla constructor without type arguments.

**Judgments.** A construction needs the kinds of the existential types, a
coercion for each equation at the parameter types and the existential
types, and the fields at the same types. An alternative of an ordinary
match is a function of the existentials (`TAll`), then of the equations
(`TCoArr`), then of the fields, as Core binds them (`VCons @n1 co x _`). The
index of the scrutinee is on the left of each equation. For a vanilla
constructor this is the type of slice 1, `arrows` of the fields.

**Reduction.** A match on a constructor applies the alternative to the
existential types, the coercions and the fields. The push of a cast into a
constructor (`S_KPush`, section 5.9) stays syntactic. `CoField j k xs co`
gets the existential types, and its index `k` selects a slot of the
constructor: the sides of each equation, then the fields. The step casts
each field with `CoField`. It rebuilds each equation coercion `c` as
`Sym (CoField l) ; c ; CoField r`. The existential types do not change,
because their kinds are closed (in Pico, `build_kpush_co` also casts the
existentials, because their kinds can mention the parameters).

**Omitted alternatives.** GHC omits the alternatives that the equations make
impossible (`headV` has no `VNil` alternative). The importer fills each one
with `EAbsurd r co`, a new expression form. It has the type `r` when `co`
relates two types whose heads differ, for example `'S n` and `'Z`. It does
not step. Progress needs consistency: a closed coercion does not relate two
types with different heads (`joinPro` keeps the constructor index).

**Decomposition** (`SelCo`, section 5.8.6) is `CoNth` of slice 1b, with its
consistency case. The importer translates `SelCo:Tc(k, _)` to `CoNth k`.

**Checkpoints.**

1. The telescope syntax, its typing, and progress and preservation with the
   push into a GADT constructor, then the checker and the kernel tests.
   The type of an alternative and the lemma that applies it
   (`galtTy`, `applyGAlt`) were probed first against slice 1b: they check.
2. The importer: `SelCo`, the wrapper constructors and `EAbsurd`, on
   `DepVec.hs` from real `-O0` Core.

**Status.** Checkpoint 1 is done. The kernel types, checks and evaluates
`VNil`, `VCons`, `headV` and `tailV` (`test/DepTests.hs`), with the omitted
alternatives as `EAbsurd`, the decomposition of `tailV` as `CoNth`, and a
cast of a vector pushed into its constructor. Preservation covers the
push into a GADT constructor, and progress the closed `EAbsurd`. Checkpoint
2 is done as well: the importer checks `importer/examples/DepVec.hs` from
real Core, 6 bindings at -O0 and 7 at -O1 (`headV`, `tailV`, `replicateV`,
`lengthV`, `noOne` and two closed values, which the evaluator runs through
the push into `VCons`). It translates the `$W` wrappers to the workers with
reflexive equation coercions, `SelCo:Tc(k, _)` to `CoNth k`, and the
alternatives that GHC omits to `EAbsurd`. The coercion of `EAbsurd` comes
from the coercion variable of the alternative, by decomposition when the
contradiction is below the head (`noOne`: `S Z ~ S (S n)`). If no equation
has a contradiction, the binding is outside the subset. GHC Core omits an
alternative only when one equation alone has a contradiction, so the test
of this rejection (`importer/examples/DepReject.hs`) is hand-made Core: the
`omit` mode of the driver drops the alternatives that fail with
`patError`, and the importer must reject `noW`, whose equations
`S Z ~ S x` and `S (S Z) ~ S x` have no common solution. A retained match is
told from a GADT match by its one extra binder.

**Equations at kind `Type` (`KType`).** **Status: done.** `KCoArr`,
`TyCoLam`, `WfSlotsEq`, `CFieldR`, `CCoArrL`, and `CCoArrR` accept any
well-formed kind `k` (both `KType` and `KIdx d`). `Co`/`CoHas` gain nominal
`CoArr`, `CoAll`, `CoPi`, `CoDom`, `CoCod`, and `CoInst`, and `Apart` gains
`ApartCon` and `ApartHead` alongside `ApartPro`. `DHCore.Dep.Erase` drops
its `RoleTable` parameter and wraps `TCoArr` endpoints in `UNom`;
`DHCore.Dep.Par` splits into `ParNom` and `ParRep` with fuel-free Takahashi
confluence; `DHCore.Dep.Complete` proves `JoinNom`/`JoinRep` directly,
eliminating `DHCore.Dep.Agree` and `NomJoin`. `DepEq.hs` covers `TB`,
`(:~:)` and `(~)` at kind `Type`, nominal arrow congruence/decomposition,
and `ApartCon`/`ApartHead` omitted alternatives.

## Slice 3: source-table families

The fork certifies a top-level function `f` and gives it a source-table
family `T:f`, with an axiom `D:T:f` that has one equation for each clause.
Core uses `T:f` for the calls of `f` in types, and casts by instances of the
axiom (`D:T:plus[1] <n1> <m>`). The term call `plus n m` has the type form
`T:plus n m` without a cast: a retained application `(\n1 -> ...) (plus n
m)` has the type `Tag (T:plus n m)`.

**Design: functions, not axioms.** Eisenberg's thesis, section 8.1.2:
"Both Gundry's and my treatments favor λ-abstractions and case expressions
over type families. In my case, I would support type families via
compilation into those more primitive forms." Section 8.1.3: "Pico, in
contrast, has no built-in support for axioms. One could try adding axioms
as global coercion variables available in every context, but that would
interfere with the current consistency proof (Section 5.10)". So the kernel
gets no family, no equation and no axiom:

* Each reference to a function with a source table, in an expression or as
  `T:f` in a type, becomes the definition of the function, an `EFix` of its
  right-hand side, translated in the scope of the reference. The term and
  the type references translate the same way, so the type form of a call
  is the translation of the family application.
* Each axiom instance becomes a chain of `CoStep` coercions under the
  congruences: the importer steps both sides with the step of the kernel,
  at most 1000 steps from each side, until they meet. The kernel checks
  each step. `D:T:half[2] <Z>` takes 6 steps, `D:T:plus[1] <n1> <m>` 5.
* An axiom with a non-reflexive argument, and a group of mutually recursive
  functions, are outside the subset.

**Why.** The fork certifies the equations, and the kernel does not trust the
fork. A kernel that takes the equations as input does not check them
against the body of the function, and Core identifies the call with the
family application: with a wrong equation `T:plus Z m = Z`, a retained match
on `plus Z m` relates `m` and `Z`. With this design the kernel derives each
equation that the program uses from the body. So the kernel also checks the
certification of the fork, and no normaliser with fuel is in the trusted
base. This replaces an earlier plan with equations in the signature and a
normaliser in the kernel.

**Checkpoints.**

1. The importer only, without a kernel change: inlined definitions and
   axiom chains (`importer/examples/DepPlus.hs`). Calls over retained,
   ordinary or closed arguments.
2. Index-kinded type variables in expressions. `T:plus n m` over `forall`
   variables needs `EVar` of a type variable. In Pico, `Ty_Var` needs a
   relevant binder, and the judgments of types and coercions reset the
   context with `Rel(Γ)`, which marks all variables relevant (section 5.3:
   "all premises involving coercions use Rel(Γ)"). The kernel types the
   expression of `KTm` and the reduct of `CStep` in `relCtx g`, where an
   entry `EType (KIdx d)` becomes the relevant entry `ETypeR d`, with the
   variable rules `KVarTR` and `TyVarTR`. A type variable is replaced by the
   canonical expression of its type (`unreflect`), so that after `f @t` the
   kernel type is the translation of the instantiated GHC type, and the
   rule of `TTm` needs the canonical form. NOTES.md records why the kernel
   has a new entry form and not a well-formedness invariant of the context.
3. Congruence into calls. In `append`, `(T:plus co <m>) ; D:T:plus[0] <m>`
   rewrites an argument of a call with a coercion variable of a GADT match.
   Pico has congruences for applications and matches (`Co_AppRel`,
   `Co_AppIrrel`, `Co_Case`, section 5.8). The confluence of slice 1b uses
   a deterministic step at the positions of the congruences of datatypes and
   promoted constructors. A congruence into an expression needs the
   parallel reduction of the thesis (Lemmas C.51 and C.54), which replaces
   that argument.

Checkpoint 3 has three steps: (a) the consistency proof moves to the
parallel rewrite relation on erased terms, with no new coercion form; (b)
the coercion form `CoCall f cos` (a list of argument coercions over an
applied function, the congruences `Co_AppRel` and `Co_AppIrrel` of the
thesis with a reflexive function); (c) the importer translates
`TyConAppCo` on `T:f` to it.

**Status.** Slice 3 is done. Checkpoint 3c: the importer translates
`TyConAppCo` on `T:f` with a non-reflexive argument to `CoCall`, and
`DepPlus.hs` has 15 bindings in the subset at -O0 (`append`, and `both` and
`nest` with two arguments and a nested call) and 13 at -O1 (four bindings
have a phantom `UnivCo`). Checkpoint 3b is done: `CoCall` with the rule `CCall`, in
every lemma, the checker, completeness and `Agree`, and four kernel tests.
Checkpoint 3a is done: `DHCore.Dep.Untyped` (generated by
`scripts/gen-dep-untyped.py`), `DHCore.Dep.Erase`, `DHCore.Dep.Par`,
`DHCore.Dep.Complete` and `DHCore.Dep.Agree` replace
`DHCore.Dep.Consistency`. Checkpoints 1 and 2 are done: `DepPlus.hs` has 12 bindings in
the subset at -O0 and at -O1, among them `tagSuccE` (an axiom over erased
variables) and its instantiations at constructor trees (`useCon`) and at a
call (`useCall`). At -O1, GHC gives the cast of `tagSucc` as a phantom
`UnivCo` (`Tag` has a phantom parameter), which is outside the subset until
slice 5 (roles).

**Type erasure theorem (thesis, section 5.11).** **Status: done.**
With relevance in the typing judgment (checkpoint 2), `DHCore.Dep.EraseThm`
defines the untyped runtime calculus (`RTerm`), erases all types, coercions,
nominal casts (`ECast`), and representational/newtype casts (`ECastR`), and
proves variable irrelevance (`irrelSubst`), single-step and multi-step
simulation (`eraseStep`, Theorem C.83; `eraseSteps`), expression redexes
(`rStepNotValue`, Lemma C.84), and that types do not prevent evaluation
(`typesDoNotBlock`, Theorem C.86). `DHCore.Dep.Force` forces second-kernel
derivations (`derivSize`, `wfSigSize`, `rcoSize`) and provides `accepts`
for compile-time checks (`test/DepStatic.hs`, `test/CompileTime.hs`,
`test/negative-ct/NegDepAcceptsWrong.hs`).

The kernel also implements nominal case congruence for ordinary and retained
matches (slice 8e). General congruence under expression binders remains
part of slice 9b (NOTES.md, "Congruence into calls").

## Interleaved constructor telescopes (before slice 4)

Slice 2 puts the equations of a constructor before its fields
(`MkCon xks eqs fs`). The compiler will give equations after the fields of
a constructor, in the order of Pico (thesis, chapter 5): first trailing
equations after the fields, then full interleaved telescopes, where an
equation can mention a retained field before it. Before slice 4, `MkCon`
becomes an interleaved telescope of existential binders, equations and
fields in any order, so that the kernel can check that Core when the
compiler produces it.

**Syntax.** `MkCon slots`, with `data Slot = SEx Kind | SEq Eqn | SField
Ty`. A slot type gives each parameter and each existential (`SEx`) slot a
position, in order, as in slice 2: parameter `p` is `TVar p`, and the
existential slots follow. Equation and field slots have no position in
checkpoint 1, so a slot type mentions only parameters and existentials.
`ECon d i ts ord xs kos es` gains the tags of the telescope (`ord`, a list
of `SlotTag` in telescope order; the typing rule ties it to the telescope
with `slotOrder`): `xs`, `kos` and `es` give the `SEx`, `SEq` and `SField`
slots in telescope order, so the step relation and erasure apply the
arguments in telescope order without the signature. Erasure for
consistency is untyped and has no signature, so the order must be in the
term: with three grouped lists and no tags, a match would apply its
alternative in telescope order but its erasure in grouped order. The
slots of `conSlots` (for `CoField`) follow the telescope: an `SEq` slot
gives its two sides, an `SField` slot gives its type, an `SEx` slot gives
nothing. Index datatypes keep only `SField` slots.

**Judgments.** One recursion over the slots replaces the three lists.
`TyCon` checks the slots in order at an environment that starts as the
parameter types and grows by each existential type (`snocTy`). `galtTy`
is the same fold for an alternative: `TAll` for an `SEx` slot, `TCoArr`
for an `SEq` slot, `TArr` for an `SField` slot. `WfCon` checks each slot
in the parameter context extended by the `SEx` slots before it. For
`SEx`, `SEq`, `SField` in slice-2 order, each rule is the rule of slice 2.

**Reduction.** A match applies its alternative in telescope order, and
the push casts each field and rebuilds each equation coercion in
telescope order. Both follow the tags of the construction.

**Checkpoints.**

1. Interleaved order: the syntax and the judgments above, the step and
   the push, preservation and progress, the checker, the importer (it
   gives slice-2 order), and the tests. A new test has an equation after
   a field. Status: done. The tests add a box whose equation sits after
   its first field and a constructor whose existential binder sits after
   its first field (`MkIx`). The importer builds `ord` from the counts
   of `dataConFullSig`; it reads `dcTeleBndrs` when it translates
   interleaved `DataCon`s (next step, with slice 4 importer work).
2. Mentions of a retained field: an `SRField` slot with an index type
   `TCon d []` gets a position, the environment entry is the `reflect` of
   the field, `galtTy` binds the field with `TPi`, and `CoField` and the
   push carry the full construction, as `build_kpush_co` of Pico (thesis,
   section 5.9) transports later slots over the casts of earlier ones.
   Status: done. The tests have the form of `Stepped` (thesis, section
   3.1): a retained field, then an equation over its promoted successor,
   checked, matched, and pushed through a cast. Slice 4 (retained
   constructor fields, `Sigma`) uses the same positions, and its first
   importer step (reading `dcTeleBndrs`, marking retained binders as
   `SRField`) uses them on real `DataCon`s. A call over a retained field
   in an equation (`plus m (S z)`) is outside the first-order slot types
   ("First-order field types" in NOTES.md) and stays a strict extension.

## Slice 4: the other dependent forms

**Status: done.** `ExistsTy` and matchability flags are strict extensions
(below).

* `TermAppTy` and `TermAppCo`: an opaque call of a retained function
  variable in a type, and argument congruence through it. `TPi` and
  `ELamR` bind a term of any type of kind `Type` (`KPi` and `TyLamR`
  kind the domain at `KType`; there is no `IdxDecl` premise). A use of
  that term as an index still needs an index datatype (`KTm`, `KVarR`).
  A call with a variable head is `TTm` of the call; `TermAppCo` and
  curried `AppCo` over `TermAppCo` or reflexive `TermAppTy` translate to
  `CoCall`, and the `Agree` case for two index forms covers it. There is
  no new judgment and no evaluation. `useF`, `congF`, `congF2` and
  `congF2b` in `importer/examples/DepLazy.hs` are the acceptance cases.
  The negative controls reject a retained function variable (`TVar`)
  used directly as an index and a function-typed `TTm` application.
* Retained constructor fields (dependent records such as `Sigma`) and
  existentials in a retained telescope (flip 7 C1.2: `TyVar` entries in
  `dcTeleBndrs`). Status: done (telescope checkpoint 2 in the kernel;
  `DepTele.hs` through the importer, including `IxR` and constructors
  with an ordinary field before a retained field in `DEFAULT` and
  omitted alternatives).
* `DepFunTy` visibility casts and `DepFunCo`. A visibility-only
  `DepFunCo` is `CoRefl` in the importer. A `DepFunCo` that changes the
  type under its binder is a representational coercion. It waits for
  slice 5.
* `ExistsTy` and matchability flags on arrows. Pico has neither. The
  acceptance modules do not use them. The importer rejects the forms.
  Each is a strict extension.

## Slice 5: newtypes and representational coercions

**Status: done.**

* Newtype axioms, roles, and the push rules of System FC (casts of
  functions and of constructors, with coercion decomposition, the lifting
  lemma, and consistency with fuel for recursive newtypes).
* Phantom coercions: at -O1, GHC gives a cast through a phantom parameter
  as a phantom `UnivCo` (`tagSucc` in `importer/examples/DepPlus.hs`).

Pico omits roles on purpose (thesis, section 5.1.4) and makes the
simplifying assumption that every coercion used in a type has nominal
role (section 4.4.3). Its candidate for more is two kinds of cast,
nominal and representational, tracked separately. The kernel today
has only nominal coercions: `Agree` (a function type agrees only with
itself) and `Apart` (different promoted constructors) are nominal
facts, and a representational coercion must never feed them. So
slice 5 starts with a design decision, in this order of authority
(thesis ch. 5, then System FC as in ICFP 2017 for the part Pico omits):

1. Whether the role lives on the coercion judgment (one `CoHas` with
   a role) or in a second judgment for representational coercions
   only. A representational coercion is usable in a cast, and under
   congruence at representational positions, but not where a nominal
   equality is consumed (`CoNth` at an index argument, `Apart`, the
   refinement of a retained match).
2. How consistency goes through: the erasure unfolds a newtype
   application to its representation, with fuel for a recursive
   newtype, so a representational cast is joinable for the same
   reason a step is; a nominal cast never unfolds.

**Checkpoints** (after the decision):

1. Newtype declarations in the signature and their well-formedness;
   no coercion form uses them yet. **Status: done.** `Decl` gains
   `MkNewDecl (List Kind) Ty` with `NoTmTy` (no `TTm` in the
   representation type), `KNew` for kinding, and `WfNew` / `WfDeclsNew`
   for signature well-formedness (checking parameter kinds, `KType`
   representation kinding, and `NoTmTy`; recursive newtypes are well
   formed). Algebraic-datatype rules (`TyCon`, `TyCase`, `TyCaseR`,
   `CField`, `KPro`, `IdxFlags`) keep `MkDecl` and reject newtypes.
   Tests cover zero-arg, type-parameterized, index-parameterized, and
   recursive newtypes, a datatype constructor with a newtype field, and
   rejection of `ECon`, `ECase`, `KIdx`, and ill-formed newtype
   declarations.
2. The axiom coercion and its erasure: completeness without fuel,
   agreement unchanged (nominal only). **Status: done.** Added `RCo`,
   `RArg`, `Role`, `RoleTable`, `composeRole`, `RoleTy`/`RolesSig`, and
   `RCoHas`/`RCoArgs` (13 representational coercion forms, including
   `RCoNew`, `RCoSub`, `RCoArr`, `RCoAll`, `RCoPi`, `RCoCon` with
   `RANom`/`RARep`/`RAPhant`, `RCoDom`, `RCoCod`, `RCoInst`, `RCoPiDom`)
   with shift/substitution lemmas and weakening/relevance/substitution
   preservation. `DHCore.Dep.Roles` constructively infers the unique
   least sound role table for any `WfSig sig` with soundness and
   minimality proofs (`inferLeastRoles`). `DHCore.Dep.Par` adds parallel
   one-layer newtype unfolding (`PNew`) over `NewDefs` and proves
   fuel-free confluence even for recursive newtypes (`Rec`, `Loop`).
   `DHCore.Dep.Erase` erases phantom parameters to tag 6 and proves
   `eraseSubstParams`; `DHCore.Dep.Complete` proves `completeN`
   (`NomJoin`) and `completeR` (`Join`) plus head-consistency
   corollaries. `DHCore.Dep.Check` adds `rcoSynth` / `checkRCoClosed`,
   and `test/DepTests.hs` covers role inference and 28 positive/negative
   `RCo` tests (141/141 passing).
3. The push rules for a cast of a constructor (and of a function, if
   Core gives one) through a newtype, with decomposition only at
   nominal positions. **Status: done.** Added `ECastR` to `Expr`,
   `CoFieldR`, `CoCoArrL`, and `CoCoArrR` to `Co`, and `RCoInstR`,
   `RCoCoInst`, and `RCoField` to `RCo` (`Syntax.hs`, `Lemmas.hs`,
   `Fresh.hs`, `Eq.hs`, `Ends.hs`). `Value sig e` gains `VCastR` with
   `CastRValue` (`CRVLam` on lambdas, `CRVNew` on constructors cast to a
   different type constructor), and `Step` gains `SCastNomR`,
   `SCastRCong`, `SCastRTrans`, `SPushRCon`, `SPushRApp`, `SPushRAppR`,
   `SPushRTApp`, and `SPushRCoApp` (`Step.hs`, `StepLemmas.hs`).
   `Typing.hs` adds `EqSlotAt`, `CFieldR`, `CCoArrL`, `CCoArrR`,
   `RCInstR`, `RCCoInst`, `RCField`, and `TyCastR`, with nominal
   decomposition restricted to index-kinded equation slots (`EqSlotAt`)
   and coercion-arrow endpoints (`CCoArrL`/`CCoArrR`). `Complete.hs`
   makes `completeN` and `completeR` mutually recursive; `Preserve.hs`
   proves preservation for all new steps; `Eval.hs` and `Run.hs` prove
   progress and update the typed evaluator; `Check.hs` adds `CheckRoles`
   and checks all new forms; `DepTests.hs` adds 41 positive, evaluation,
   and negative tests (182/182 passing at `-O0` and `-O2`).
4. Phantom coercions (`UnivCo` at phantom role), and the importer:
   newtype declarations, `AxiomCo`/`InstCo` instances of a newtype
   axiom, and a phantom `UnivCo`. `DepPlus.hs` at -O1 then checks
   fully (13 of 17 today, with `Univ(phantom ...)` the only reason).
   **Status: done.** `DepImport.hs` translates newtype declarations
   (`MkNewDecl` via `newTyConInstRhs`, rejecting `TTm` in the
   representation), newtype constructors (`newtypeConApp` for saturated
   and partial applications), `Core.Cast` by `coercionRole` (`ECast` for
   nominal, `ECastR` for representational), representational coercions
   (`trRCo`: `RCoSub`, `RCoNew`, eta-reduced newtype axioms under
   `AppCo`/`TransCo`/`SymCo`, `RCoArr`, `RCoAll`, `RCoPi` for `DepFunCo`
   with reflexive domain, `RCoCon` at `tyConRoles` including phantom
   `UnivCo` as `RAPhant`, `RCoInst`, `RCoDom`, `RCoCod`), and
   `DEFAULT`-only `case` on newtypes. `DepPlus.hs -O1` now checks 17/17
   (0 skipped, 14 mutated bindings rejected). Added
   `importer/examples/DepNewtype.hs` (51/51 at `-O0`, 50/50 at `-O1` and
   `-O2`, 39 mutated bindings rejected) and wired it into `scripts/check.sh`.

## Slice 6: General kinds and dependent telescopes (Pico)

Replace the `KIdx d` / `IdxFlags` index-datatype restriction with Pico's
general kinds `Kind = KType | KTy Ty` (Eisenberg's thesis, section 5.3) in
two incremental slices:

* **Slice 6a (done): General kinds `KTy Ty` with closed declaration kinds.**
  * Replace `KIdx Nat` with `KTy Ty`, delete `IdxFlags`/`IdxDecl`/`flagsOf`,
    parameterize `TPro d i ts fs` and `CoPro d i ts kos` over datatype type
    arguments `ts`, and generalize `ECaseR`/`AltsROk`/`altTy` to any vanilla
    algebraic datatype.
  * Require `ClosedKind Zero` on declaration parameters and `SEx` slots, and
    `ClosedTy Zero` on `SRField` slots; allow arbitrary open `KTy a` kinds in
    `TAll`, `TPi`, `ETLam`, `ELamR`, `ECaseR`, `TPro`, and `CoPro`.
  * Add Pico's `S_PushIrrel` at kind `KTy` via `CoAllDom RCo`, `RCoInstK RCo
    Ty`, and `SPushRTAppK` (sound in `Complete` via `UNom` inside `eraseKind`,
    zero-step erasure in `EraseThm`).
  * Update `DHCore.DepImport` and `DepMain` for `KTy`, parameterized
    promoted constructors, `SelCo` dropping universal type arguments on
    promoted constructors, retained matches on parameterized datatypes
    (including coercionless `DataAlt` branches and shifted `DEFAULT`
    expansion), and `importer/examples/DepParamIdx.hs`.
  * Refactor `DHCore.Dep.StepLemmas` endpoint helpers from higher-order
    wrappers to first-order `IsJust`/`IsJust2` extractors so all coercion
    endpoint lemmas verify as `total`.
* **Slice 6b (done): Dependent parameter and slot telescopes.**
  * Switch declaration parameter kinds (`WfKinds`), constructor slots
    (`WfSlots`), `KArgs`, `SlotsOk`, and `galtTy` to standard de Bruijn `(:)`
    telescope order (`revTys`), deleting `ClosedKind`/`ClosedTy`/`ClosedTys`,
    `snocEntry`, `snocTy`, `snocRole`, `appendTys`, `slotsTys`, `conSlots`,
    `EqSlotAt`, `IdPrefix`, `SameLen`, and `SlotDrop`.
  * Align role inference (`DHCore.Dep.Roles`) with GHC's `GHC.Tc.TyCl.Utils`:
    `RoleKinds` enforces `RNom` for parameters used in later parameter kinds,
    `RSEx` enforces `RNom` for `SEx (KTy f)`, and `RSFieldR` checks open
    `SRField f` at `RRep` while entering the bound retained field at `RNom`.
  * Implement Pico's `S_KPush` for dependent existential kinds (`SEx (KTy f)`)
    via `TagTyK`, unified `SlotAt`/`instSlotAt`, and `pushXsOrd`/`pushXsOrdR`
    reusing `CoField`/`CoFieldR` with zero new coercion constructors and
    zero-step erasure (`SimZero`).
  * Update `DHCore.DepImport` to selective `Type`-only monomorphisation
    (`maskOf`), polymorphic `CoCall` (`trCallCo`), heterogeneous `eqSpec`
    checks, omitted retained-match `EAbsurd`, and diagnostics for unsupported
    `Core.Pack` and `Core.Unpack`; add `importer/examples/DepTeleKind.hs` and expand
    `scripts/import-selfhost.sh`.
* **Slice 7 (done): Higher-kinded type constructors (`KFun Kind Kind`) and curried type application (`TCon Nat` + `TApp Ty Ty`).**
  * Extend `Kind` with dependent kind arrows `KFun Kind Kind` (restricted via `TypeRetKind` on `WfKFun` and `KApp` to `KType` or `KFun`, never `KTy`).
  * Replace saturated `TCon Nat (List Ty)` with curried 0-ary `TCon Nat` plus `TApp Ty Ty` (`tConApp`/`tConSpine`), keeping `substTy` and `eraseSubstTy` structural.
  * Add homogeneous `CoApp`/`CoAppL`/`CoAppR`/`RCoApp`, prefix-arity `RCoCon` with `sameLenKinds` on `CFieldR`/`RCField`, and GHC-exact roles (`RTCon`, `RTApp`, prefix `RTDApp`).
  * Add `TCast Ty RCo`, `RCoInstArr RCo Ty`, `SPushRTAppArr`, `TagTyArr`, and cast-headed datatype spines (`IsCastSpine`, `CRVCast`, `SCastCon`) with zero-step erasure (`SimZero`/`OptZero`), avoiding a separate kind-coercion sort.
  * Update `DHCore.Dep.Untyped` and `DHCore.Dep.Par` to curried `UNode Zero d []` + `UTyApp` with unconditional 1-step Takahashi confluence (`PRApp`, prefix `PRCon`, exact-arity `PRNew`).
  * Update `DHCore.DepImport` and `DepMain` for `KFun`, partial `TyConApp`/`TyConAppCo`, `AppTy` (both higher-kinded `TApp` and erased term-level `callTy`), `AppCo`, `LRCo`, and `DepHigherKind.hs`; expand `scripts/import-selfhost.sh` across `Data.Relation.Rewriting.Dependent`, `Data.List.Dependent.All`, `Data.Function.Dependent`, `Data.List.Env.Dependent`, `Data.Relation.WellFounded.Dependent`, `Data.Tree.Dependent`, and `Data.Category.*`.
## Slice 8: Remaining Pico Core, Core primitives, and scope-indexed syntax

* **Slice 8a (done): Type-class dictionaries (importer-only).**
  * Translate `UnaryClassTyCon` and multi-method `DataTyCon` class dictionaries, `FTF_C_T`/`FTF_C_C`/`FTF_T_C` constraint arrows, `ClassOpId` selectors (including equality superclasses and `eq_sel`), constructor `theta` constraints, and `DFun` unfoldings in `DHCore.DepImport` with zero kernel changes.
  * Add `importer/examples/DepClass.hs` (`46/46` at `-O0`, `44/44` at `-O1`/`-O2`) and expand `scripts/import-selfhost.sh`.
* **Slice 8b (done): Non-reflexive `DepFunCo`, `CoGRefl`, and `CastTy`.**
  * Add varying-domain `CoPiD Co Co`, `RCoPiD RCo RCo`, `CoPiDom Co`, and heterogeneous nominal coherence `CoGRefl Ty Co` (Pico `Co_Coherence`) across the kernel, consistency proof (`substSelfShiftU`, `eraseUnreflect`), preservation, progress, erasure, and checker.
  * Support `R.DepFunCo` with non-reflexive `MCo delta`, `R.GRefl` with nominal kind coercions, `R.CastTy`, and `bridgeCastTy` in `DHCore.DepImport`; add `importer/examples/DepDepFunCo.hs` (`-O0` to `-O2`).
* **Slice 8c (done): Expressions (`TTm`) in constructor slots, equations, and newtype representations.**
  * Delete `NoTmKind`/`NoTmTy`/`NoTmTys` from `DHCore.Dep.Sig` and replace them with syntactic scope proofs `ScopedK`/`ScopedTy` (`DHCore.Dep.Scoped`, generated by `scripts/gen-dep-fresh.py scoped`), enforcing no free coercion variables (`d = Zero`) and all type/term variables within the parameter/slot telescope (`n = lenCtx ps`).
  * Add depth-tracked `substParams*D`, `shiftReplN`/`shift*N`, right-to-left `iterSubst*`, and the 7 parameter-substitution commutation families in `DHCore.Dep.Params` (generated by `scripts/gen-dep-params.py`).
  * Replace `ParamMap` in `DHCore.Dep.Preserve` with `EnvOk` + `liftSub` + `envSubstKind` bridged via `substParamsEqIterTy`/`substParamsEqIterKind`.
  * Prove unconditional `eraseSubstParams*` in `DHCore.Dep.Erase` and rewrite `joinRoleSubstParams` in `DHCore.Dep.Complete` without `NoTm` assumptions.
  * Add `RoleExpr`/`RoleExprs` and `RTCast`/`RTTm` in `DHCore.Dep.Typing`, `DHCore.Dep.Roles`, `DHCore.Dep.Par`, `DHCore.Dep.Complete`, and `DHCore.Dep.Force` so parameters inside `TTm` at nominal/representational positions receive `RNom` while phantom type-constructor arguments still shield `TTm`.
  * Remove `hasTm*`/`closedTy` guards in `DHCore.DepImport`, add local top-level function inlining (`stLocalDefs`/`stLocalSourceTcs`) for declarations referencing module-local functions, and add `unSubNomCo` for nominal `SelTyCon` projections through `SubCo`.
  * Add compile-time (`wfTmSlotSig`), runtime (`sigSlice8c`), and real-Core (`importer/examples/DepSlotTm.hs`) tests, and expand `scripts/import-selfhost.sh` across `Data.Sequence.Dependent` (`67/71`), `Data.Tree.AVL.Dependent` (`20/21`), `Data.Tree.RedBlack.Dependent` (`19/23`), `Data.Algebra.Dependent` (`54/68`), `Data.Iso.Dependent` (`42/51`), `Data.Heap.Dependent` (`16/20`), `Data.Queue.Dependent`, `Data.Deque.Dependent`, `Data.Tree.BST.Dependent`, `Data.Map.Dependent`, and `Data.Set.Dependent`.
* **Slice 8d-exists (metatheory complete; importer boundary explicit): First-class existential types and packages.**
  * Preserve the explicit or implicit Core binder flag in `TExists flag k b`.
    The witness is in scope in the payload type. `CoExists` and `RCoExists`
    lift equality between well-kinded universal endpoints at the same role.
    The two existential endpoints share a flag. Their evidence supports
    forward congruence only.
  * Add `EPack` with its declared existential type, witness, and payload.
    Check the witness kind and the payload at the instantiated type. A
    package steps with its payload and reaches a value when the payload
    does. A representational cast around that package remains a value.
    A nominal cast over it takes one typed step to a representational cast.
    Both casts erase to the payload.
  * Use `EUnpackPack schema w payload body` for the visible redex.
    Check the body under its abstract binders. Substitute the witness under the payload binder
    and then substitute the unevaluated payload. For an arbitrary
    scrutinee, support discarding both binders when the body checks in
    the outer context. Both rules match one lazy runtime let step. The importer also recognizes a single-use let-bound visible package when its declared type and binder scope agree.
  * Opening must preserve the laziness of the payload. For example, a body
    can return a constructor whose field mentions the payload even if the
    package diverges. A rule that evaluates the scrutinee first fails the
    existing `eraseStepW` and `reflectStep` theorems for this case.
  * The closed transport theorem for the scoped forall premise returns a target witness, a typed payload at the instantiated target schema, and equality of runtime erasures. For a newtype `N s = exists a. F s a` with representational parameters, `transportNewRep` now recovers this view across wrapping, coercing the parameter, and unwrapping. The concrete-value transport theorem now handles arbitrary closed paths. General lexical opening also has to preserve lazy demand.
  * An opaque package can supply the head of a case through a lazy let.
    The case checks its alternatives with the private witness in scope.
    A case under a lambda or a lazy constructor field evaluates its own
    occurrence of the package. Forward and converse runtime simulations
    cover the bare and cast package rules.
  * Cover the two binder flags and both coercion roles with real Core.
    `Data.Exists.Dependent` reexports the package operations. The
    definitions of `withExists`, `mapExists`, and `uncurryExists` live in
    `GHC.Exists`; each also quantifies over kinds and matchability.
  * For a witness of kind `Type` or a function kind, represent each demanded field separately.
    The private witness retains the original package. A cast package supplies
    its adjusted target witness and payload. The checker accepts all 19
    closed `GHC.Exists` clients. Openings at an abstract reifiable kind still
    need a rule that preserves the actual witness and lazy field uses.
  * A direct nested case can bind two observable witnesses. Its alternatives
    keep both witness variables and have no free occurrences of either
    payload. Opening a cast package uses the actual adjusted witness.
    The importer recognizes a nested package reconstructed with the same
    two witness Ids and the original payload, including its ordinary case
    binder. A one-layer head case can also pass the original payload to a
    continuation after the scrutinee has exposed its real witness. The
    checked trace authenticates the target witness for every later use.
    A subsequent ordinary selector can observe a transformed package
    before the original field is demanded. Check the actual producer and
    observer in their respective scopes. Each typed step in the finite
    certificate has a runtime counterpart or exits the private scope
    with exact erasure equality. Check the final expression in the outer
    context. Standalone transformed repacking remains open. The
    compile-time tests in `DepLexicalNominal.hs` rule out two shortcuts.
    Moving a package through a neutral case changes its nominal reduct.
    Distributing an opening over the fields of a package can also yield
    disjoint reducts. A translation must preserve the private witness
    when a recursive call suspends the payload.
  * `Nesting` and `Closing` prove typed nesting and closure under values
    and local steps for a finite stack. `Demand` classifies every erased
    step and identifies the first field needed by an otherwise blocked
    body. `Occurrence` and `Origin` recover that field's typed occurrence
    and original package. `Observation` recovers the authentic witness
    for a closed, runtime-ready package. `Cursor` handles application
    heads, matchability scrutinees and package payloads. `Focus` bridges
    `Occurrence.Active` across all 17 source evaluation contexts (including
    `ECast`/`ECastR` cast-headed consumers, `ECaseR` via `CoStep`, and
    strict constructor fields preceded by silent casts via `stripLitCasts`
    and `FieldDropsCast`), keeping inactive nonlinear siblings untouched
    and releasing via typed step lifting with `ParNom` preservation.
    `Release` substitutes any authenticated package at arbitrary depth
    `FieldFrame` beneath inner frames while preserving exact `closeFrames`
    erasure. `Principal` covers exposed beta, constructor and
    returned-package observations. `Descent` bounds silent local steps,
    exits, and arbitrary-depth releases (`Pop` and `PopAt`) by
    lexicographic `(stackLen, headCastWeight)` accessibility. `Transition`
    connects these pieces into `stepSingleFrame`, `stepFocusCursor`
    (full forward and converse simulation for any active 17-context
    focus), `stepNestedOutermost`, and accessibility-guided
    `drainOutermost`.
  * **Complete multi-frame metatheory (`OpenReflect` and `MultiFocus`).**
    Consistency (`Complete.rOpen*`, `Par.{conAppNotVarAppNom,nodeJoinRepDataNotVarApp}`),
    package push typing (`Preserve.Package.pushedPackageTypingOpen`), and
    preservation (`Preserve.preserveOpen`) generalize to arbitrary
    coercion-free contexts (`NoCoer g`, including every `Frames` local
    context via `framesNoCoer`). `OpenReflect` proves runtime-guided open
    progress (`progressRValueOpen`, `progressRStepOpen`), unconditional
    open progress (`progressOpen` with `OpenBlocked`), open head
    observation (`observeHeadOpen`, `witnessKindOpen`), general open
    `BodyStep` reflection (`reflectOpenStep` beyond `Principal`), and open
    strict-field cast stripping (`stripLitCastsOpen`). `Release` adds
    `FrameSplit`, `liftStackOpened`, and `releaseFocusStack` (trace
    shifting across enclosing frames). `Focus.liftStepsOpen` lifts focus
    traces under `NoCoer g`. `MultiFocus` proves universal non-outermost
    `Head` release (`releaseAnyHeadStack`, `releaseAnyHead`), depth-`c`
    context opening (`openContextAt`, `openFocusAt`, `openCtxReadyAt`,
    `sameSiblingsFromOpen`), nested active focus chains (`ActiveFocus` =
    `DirectFocus` | `ChainFocus`), unconditional multi-frame progress
    (`progressNested`, `progressMachine`), and complete single- and
    multi-step converse erasure simulation (`reflectMachineStep`,
    `reflectMachineSteps`, re-exported via `Transition.reflectNestedStep`
    and `reflectNestedSteps`) with zero stuck residuals (exercised by 9
    proof-carrying tests in `test/DepLexicalFocus.hs`).
  * **Importer boundary.** The ordinary importer (`DHCore.DepImport`)
    already checks visible, discarded, single-layer and nested case,
    callback-exposed, and `TypeRetKind` (`EUnpack`) openings across all 19
    closed `GHC.Exists` clients. Unspecialized polymorphic `GHC.Exists`
    definitions (`withExists`, `mapExists`, `uncurryExists`) additionally
    quantify over kind variables `{k}` (Slice 9d), opaque `KTy a`
    callbacks execute lazily through the `ScopedSelector` lexical frame
    machine rather than eager `THidden` substitution (because `KTy a`
    witnesses cannot be unreflected from an unevaluated package), and
    `NativeExistsInferredResult.fromList` stays outside until its
    recursive private witness is preserved on neutral and diverging tails.
  * A let-bound callback can expose the same payload case. Check that
    its free variables still refer to the bindings at its definition.
    A one-witness `withExists` callback can then pass the original field
    to its continuation. After a nested opening, an `uncurryExists`
    callback can construct a fresh field at both observed indices.
    `DepExistsBoolCallback.hs` checks both at `-O0` and `-O2`. An
    arbitrary callback can ignore a diverging package, so its opening
    must preserve that behavior.
  * Specialize the actual `GHC.Exists` unfoldings at a type-returning
    function kind while preserving open predicate and matchability
    parameters. At an abstract witness kind a known continuation can ignore
    the field or repack it unchanged. The fully polymorphic definitions with
    an arbitrary continuation still require a lexical scope for the witness.
* **Slice 8d-match (done): Matchability flags (Proposal #378).**
  * Require rigid datatype heads for nominal application projection and application-head apartness. Admit variable-head projections when both heads have checked matchable kinds. Forward congruence needs no inverse evidence.
  * The kernel preserves matchability on ordinary arrows, kind arrows, and foralls, including variable and computed flags. Strict matchability cases retain the exact constructor observed at runtime.
  * A nominal equation between different literal flags, directly or on two ordinary arrows, proves a contradiction. Both directions check on genuine GADT alternatives in `DepMatchFlagApart.hs`.
  * Preserve the visibility of the `DepFunTy` binder separately. A visible vacuous dependent arrow normalizes to an ordinary arrow in GHC.
* **Slice 8d-prim (done): Unboxed integer and character literals.**
  * The kernel checks `PInt`/`PChar`, `LInt`/`LChar`, strict `ECaseLit` branches and defaults, and same-primitive literal apartness. `DepPrimitive.hs` exercises both sorts with actual GHC Core. Arithmetic primops and open runtime representations belong to slice 9e.
* **Slice 8e (done): Pico `Co_Case` (thesis Figure 5.8, page 108).**
  * Ordinary and retained case congruence require nominal result, scrutinee and alternative evidence and typing derivations for both endpoints. The retained form checks both saved refinements. Consistency, preservation, progress and zero-step cast erasure cover both. These are kernel rules. GHC emits ordinary case terms and has no corresponding case-congruence coercion constructor.
* **Slice 8f: Scope-indexed syntax migration (`Fin n`).**
  * Migrate `Ty`, `Co`, `RCo`, `Expr`, and their operations to `Fin n` scope-indexed de Bruijn syntax (see "Switching to scope-indexed syntax" below), making scoping structural and removing the separate `Scoped*` proofs.

Finite reductions now cover every constructor of the step relation. The
weakening fixed-point theorem reconstructs the scoped target of any raw
step from a finite local source. The checker returns a typing certificate
whose expression and result type belong to one finite telescope. The
finite evaluator uses preservation at that type. Its runtime trace can
be erased and reflected. Insertion and substitution act on the bounded
telescope and preserve all four judgments. Keep raw wire syntax
and the projected judgments for compatibility and for the shared
consistency and erasure proofs.

The finite checker validates context entries against the preceding
telescope. Kinding a coercion endpoint uses the original coercion
operands, the checked context, or a previously validated declaration.
The default signature validator tracks rigid argument positions for each
declaration. It also checks optional specialization requests supplied to
`wfSigPlan`. Keep computed family arguments, projections through local
coercion variables and cyclic malformed declarations in the acceptance
tests.

The closed package transport theorem handles arbitrary representational
paths at a concrete package value. The witness and its unevaluated field
keep their checked target types. Both erasure simulations cover lazy lexical openings at type-returning
kinds and direct constructor demands at one or two observable witnesses.
Arbitrary openings at observable indices remain open.

The checker shares a validated prefix between each binding and its
mutation. At `008ece5`, using the actual finite coercion operands
restored 29 rejected bindings across nine library modules. Keep the
named arithmetic proofs and `Data.Sequence.Dependent.splitFin` as
self-import controls. The first run passed 104 of 107 rows before
`DHCore.Dep.Roles` exhausted its heap. After the changes through
`1203f81`, all 107 runs across 81 modules passed on 2026-12-04.

On 2026-12-06, `29229fb` updated the suite after the library merged
modules. At `fdfc175`, all 90 runs across 65 modules passed, including
`Roles` and both `Context` profiles. The self-import requirement for
8f is complete. A passing run can still leave individual bindings
outside the supported subset. See the [coverage counts](README.md).

## Slice 9: Full GHC dependent Core extensions

* **Slice 9a: Representational equality constraints (`~R#` / `Coercible`) and coercion binders (done).**
  * Scope: homogeneous evidence between two lifted (`KType`) types.
  * Kernel: the syntax has `TCoArrR`, `ECoLamR`, `ECoAppR` and `RCoVar`. The
    context entry `ECoerR` binds representational evidence, and only
    `RCoHas` can look it up. `SEqR` is a constructor slot in `Sig`, not a
    syntax constructor.
  * Importer: `DHCore.DepImport` translates a `~R#` binder in a type
    (`ForAllTy` over a coercion variable, or a constraint `FunTy`), in a
    lambda, in an application, in a case alternative and in a constructor
    context. A case on a boxed `Coercible` dictionary stays strict.
  * Roles: each projection has the role of its premise. NOTES.md
    ("Slice 9a: representational evidence binders") gives the table.
  * Moved to 9b: an existential coercion variable in a constructor
    telescope. The observed form is the `HEq#` worker of the fork,
    `forall k l (a :: k) (b :: l). forall (ck :: k ~# l). (a |> ck) ~# b => a ~~ b`.
    The importer reports "constructor with a coercion field" for it.
* **Slice 9b: Heterogeneous equality, kind coercions, and full Pico expression congruence.**
  * Add heterogeneous coercions / `KindCo` (supporting GHC's `~~` / `~#` across differing kinds and `ForAllCo` with non-reflexive kind coercions) and general expression congruence (`Co_Lam`, `Co_Fix`, `Co_Let` alongside `8e`'s `Co_Case`).
  * Include the existential kind coercion of the `HEq#` worker (from 9a).
  * Note: the kernel's homogeneous `CoHas` + `CoGRefl` already covers homogeneous dependent Core; `9b` extends it where GHC Core emits genuinely heterogeneous equality or non-reflexive `ForAllCo` kind coercions.
  * Scope: the Core of Pico (thesis, chapter 5) and every form that the fork emits. Slice 11 relies on 9b for these items: coercion binders in constructor telescopes; the typed push (Pico's typing premises and `build_kpush_co`, so that preservation holds in every context); `γ@ω`; coercion arguments in types (`τ γ`, Ty_CApp, Co_CApp, Co_PiCo); `Co_Lam`, `Co_CLam`, `Co_Fix` and `Co_Let` congruence; heterogeneous equality, `KindCo` and non-reflexive `ForAllCo` kind coercions. 11c (kinding premises on the coercion rules, and regularity) and 11d (the statements of Appendix C) follow the push step and change the same proofs. The push step must leave them open: its premises use the coercion judgment as it is, so that 11c can add kinding premises to that judgment without a change to the step. The steps, in order:
    1. 9b-1: a coercion binder of a constructor telescope. The steps, in the approved order (QUESTION 04:14, (a) and (b)). Each step keeps the gate green and totality at 0/0/0.
       * Step 1 (done): a parameter environment entry is Pico's argument ψ (`Arg`: `ArgTy t` or `ArgCo co`). A type variable reads the type of its entry, and a coercion variable at or above the local depth reads the coercion of its entry. `TCo co` is Pico's coercion argument `τ γ`, not an entry. No instantiation result changes. NOTES.md, "Slice 9b: parameter environments and coercion arguments".
       * Step 2 (done): an `SEq` slot binds its nominal coercion and pushes an `ArgCo` entry, and the slot types after it are re-indexed. `SEqR` pushes no entry onto the environment. `TPro` and `KPro` stay vanilla-only (all-field constructors); promoted constructors with `SEq` or `SRField` (such as `Con :: foreach (o :: Op) -> (s ~ sortOf o) => Args (arity o) -> Tm s`) use `TTm (ECon ...)` through `KTm (TyCon ...)`.
       * Step 3 (done): the coercion instantiation `γ@ω` with a coercion argument (`CoInst :: Co -> Co -> Co` for `Co_InstIrrel`, `CoInstR :: Co -> Co -> Co` for `Co_InstRel`, and `CoCoInst :: Co -> Co -> Co -> Co` for `Co_CInst`; GHC nominal `InstCo co arg_co` on `TyVar` and nominal `CoVar` binders). Representational `RCoInst RCo Ty` stays reflexive-only as an extension point.
       * Step 4 (done): contextual `Step sig g` with coercion and `SameKindTag` premises in `Typing.hs` (mutually recursive with `HasType`/`CoHas`/`RCoHas`, `CStep` in `relCtx g`), unconditional `coUnique`/`rcoUnique`/`valueNoStep`/`stepUnique`, and unconditional `preserveOpen` (Theorem C.46 in every context `g`, dropping `NoCoer g`, `Complete`, and `Roles`). Deleted `coLeft`/`coRight`/`rcoLeft`/`rcoRight`/`conEndOf`/`coEndsOk`/`rcoEndsOk` and dead `Indexed/{Ends,Reduce/Cast,Reduce/Push}.hs`. Updated `NOTES.md` ("The push into a GADT constructor", Step 4 design note, and Appendix C `C.46`).
       * Step 5 (done): `S_KPush` through `build_kpush_co` (thesis, Figure 5.14). Deleted nominal `CoField` and `CField` across the kernel, generated modules, and importer; `SPush` builds slot coercions via `conPushTy`, `kpushParams`, `kpushXs`/`kpushKos`/`kpushEs`, and standard coercion constructors (`CInst`, `CInstR`, `CCoInst`, `CAllDom`, `CCoArrL`, `CCoArrR`, `CDom`, `CCod`, `CPiDom`, `CGRefl`, `CGReflFun`), proved in `kpushParamsOk` and `pushSlotsOk` (`NOTES.md`, Appendix C `C.45`). Representational `CoFieldR` and `RCoField` in `SPushRCon` remain. (The temporary v4 `NCoFieldReserved` tag was removed in `.ohs` v5.)
       * Merge `SField` and `SRField` (done): every `SField f` binds its field onto the telescope scope (`ERet f : ps`, `ArgTy (reflect e) : env`, `TagTm`); deleted `SRField`, `TagRet`, `LazyRet`, `WfSlotsFieldR`, `SlotsFieldR`, `SAFieldR*`, `RSFieldR`, and `SIFieldR`. `galtTy` uses `mkRetFun Required` (keeping non-dependent `ECase` arms on `ELam`), `slotsPushTy` uses `TPi Specified`, `KFields` and `altTy` thread `env :: List Arg` (extending `TPro`/`KPro`/`ECaseR` to dependent all-field constructors). (The temporary v4 `FSFieldReserved` and `FTagRetReserved` tags were removed in `.ohs` v5; see `NOTES.md`.)
       * Importer worker view for constructors with coercion existentials (done): `DepImport` translates `dataConExTyCoVars`, `dataConGadtProof_maybe`, and `dataConRetainedResultProofs` into binding `SEq` slots (`trExSlots`), bridges cast-proof endpoints via `bridgeCoEnds`/`synthPromotedEqs`, and floats `-O0` single-constructor coercion-extraction cases in `trCase`, with zero kernel changes. Verified on `importer/examples/DepHEq.hs` at `-O0`/`-O1`/`-O2` (`HRefl`, `HEq#`, user heterogeneous GADTs, payload fields, promoted `'HRefl`, and 10 rejecting mutation controls); clears `"heterogeneous equation in a constructor: HRefl"` in `Data.Vec.Dependent.Properties`. (`NOTES.md`, "Coercion existentials in constructor worker telescopes".)
    2. Coercion arguments in types (done): added `KCoFun Ty Ty Kind` (`WfKCoFun`, `TRKCoFun`, `RKCoFun`, `SKCoFun`, `HigherKind`/`SameHigherKind` across `KCast`/`RCInstArr`/`SPushRTAppArr`/`SlotAt`), replaced un-kinded `TCo` with Option B `TCApp Ty Co` (`KCApp`, Pico `Ty_CApp`) plus regularity `cappKindWf`/`cappKindWfLocal` (Pico Lemma C.43), added homogeneous `CoCApp` (`CCApp`, Pico `Co_CApp`) and `CoCoArr` (`CCoArr`, Pico `Co_PiCo`) with `AlmostDevoid` (`DevoidCo (True : []) b`, including `CoGRefl`/`CoGReflFun` coercion args per §5.10.5.2), generalized `Complete` to `AllAlmostDevoid`/`AllAlmostDevoidR` with `EraseCoerFree.coerUnusedKind`, and bumped `.ohs` to `ohsVersion = 6`. Verified by static (`test/DepStatic.hs`), runtime/eval/rejecting (`test/DepTests.hs`), and v6 `.ohs` roundtrip (`importer/TestOhsLink.hs`) tests. (`NOTES.md`, "Coercion arguments in types and coercion arrow congruence".)
    3. Heterogeneous equality (done): relaxed nominal equality binders (`WfKCoFun`, `KCoArr`, `TyCoLam`, `WfSlotsEq`, `CCoArr`, `CApp`, `CCApp`, `NomEntry`, `SubctxCoerVar`, and `DHCore.DepImport`) to heterogeneous endpoint kinds `k1`/`k2` (Pico `Prop_Equality`); added compact 7-constructor `KCo` (`KCoRefl`, `KCoSym`, `KCoTrans`, `KCoTy`, `KCoFunK`, `KCoCoFun`, `KCoAllDom`), `KCoHas`, `CoKindDom` (`CKindDom`), `DevoidKCo`/`AllAlmostDevoidK`, and `completeKCoDevoid`/`completeKCo`; unified non-reflexive `ForAllCo` in `CoAllD`/`RCoAllD` (`CAllD`/`RCAllD`, with `KCoRefl`-short-circuiting `adjustAllBody`/`adjustFunBody`), switched `TCast`/`CoGReflFun` to forward `KCo`, and retired `CoAllFunFlag`, `CoAllIndexDom`, `CoAllFunBody`, `CoAllDom`, and `AdjustedBody`; deferred irreducible `KCoKind` (Pico `Co_Kind`) cleanly to Slice 11c (Option A) while translating reducible `R.KindCo` forms; bumped `.ohs` to `ohsVersion = 7` with lossless `.ohs v7 <-> .dhs` surface support (`SKCo`, `|>K`, `krefl..kallDom`, `kindDom`, `allD`). Verified by `test/DepStatic.hs`, `test/DepTests.hs`, `test/DepSurface.hs`, `importer/TestOhsLink.hs` (rejecting v1/3/4/5/6), `importer/RawFunCoherence.hs`, lossless `.ohs v7 <-> .dhs`, and real GHC Core `importer/examples/DepForAllCo.hs` at `-O0`/`-O1`/`-O2` (`27/27` at `-O0`, `36/36` at `-O1`/`-O2`, all mutations rejected). (`NOTES.md`, "Heterogeneous nominal binders, kind coercions, and non-reflexive ForAllCo".)
    4. Expression congruence coercions (done): added `CoLam` (`CLam`), `CoLamR` (`CLamR`), `CoTLam` (`CTLam`), `CoCoLam` (`CCoLam`, heterogeneous endpoints + `DevoidCo (True : [])`), `CoFix` (`CFix`), `CoLet` (`CLet`), and `CoAbsurd` (`CAbsurd`) across `Syntax`, generic `Syntax.Desc`/`DescLaws`, `Indexed.{Syntax,View}`, `AlmostDevoid`, `Fresh`, `Typing`, `Context`, `Step` (`coUnique`), `StepLemmas`, `Weaken`, `Subst` (including `adjust*BodyTy` endpoint-typing lemmas), `Rel`, `Erase`, `EraseCoerFree` (`coerUnusedTy`), `Complete`, `Force`, `Check.EndpointKinds`, `Check`, and `AppendixC.{Scoping,Telescopes.IdSubst,Strengthen,Congruence}` (`LTTLam`, `LTAbsurd`); bumped `.ohs` to `ohsVersion = 8` with lossless Surface `.dhs` forms (`lamCo`, `lamRCo`, `tlamCo`, `coLamCo`, `fixCo`, `letCo`, `absurdCo`). Dependent GHC emits no `LamCo`/`CLamCo`/`FixCo`/`LetCo`/`AbsurdCo` constructors, so static derivations (`test/DepStatic.hs`), accepting and rejecting kernel checks (`test/DepTests.hs`), Surface `.dhs` checks (`test/DepSurface.hs`), and `.ohs` v8 roundtrip checks (`importer/TestOhsLink.hs`, rejecting v1/3/4/5/6/7) stand in. (`NOTES.md`, "Expression congruence coercions".)
  * Each general form gets an example module in `importer/examples/` that makes the fork emit it, with an accepting check and a rejecting control. Where the fork does not emit a form, a kernel test in `test/` stands in, and FINDINGS.md says why.
  * Census of the "outside the subset" reasons (kernel and importer of step 1a). The census only orders the steps. A binding counts once, under its first reason, so a form behind an earlier reason does not show. Self-host: the 107 runs of `scripts/import-selfhost.sh` (1,293 skips). Broad and fixed: the two corpora of the 9a bisect (240 and 57 skips).

    | Reason | Self-host | Broad | Fixed | Slice |
    | --- | ---: | ---: | ---: | --- |
    | free or imported variable (primitive operations, levity-polymorphic bottoms, library helpers) | 288 | 76 | 17 | 9e, and other |
    | not an algebraic datatype: `TYPE` (a term of kind `Type`) | 309 | 27 | 5 | unassigned; fixed: 9c (4), 9d (1) |
    | free variable in a type (204 instance methods, and functions such as `catchE`) | 311 | 0 | 0 | unassigned |
    | value type requires a lifted representation | 0 | 111 | 10 | 9e |
    | family result requires a lifted representation | 101 | 6 | 5 | 9c |
    | member of a recursive group with a skipped member | 55 | 0 | 0 | follows another reason |
    | unsaturated promoted constructor | 50 | 0 | 0 | 9d |
    | unsaturated or oversaturated family | 43 | 3 | 0 | 9c |
    | not an algebraic datatype: `Addr#` | 22 | 5 | 6 | 9e |
    | outside ordinary open and closed type families | 22 | 3 | 1 | 9c |
    | retained match on non-vanilla constructor | 18 | 0 | 0 | 9d |
    | unsupported term in a type | 14 | 0 | 1 | unassigned |
    | heterogeneous equation in a constructor (the worker binds a kind proof `ck`) | 8 | 6 | 0 | 9b-1 |
    | free coercion variable (a case on a computed index, for example `cmpOrdW`) | 12 | 0 | 0 | unassigned |
    | unpacked lifted constructor field requires a worker representation | 4 | 2 | 5 | 9e |
    | polymorphic imported recursive group | 11 | 0 | 0 | importer |
    | not an algebraic datatype: `LTNat` | 8 | 0 | 0 | unassigned |
    | omitted alternative without a contradictory equation | 7 | 0 | 0 | unassigned |
    | imported proof group outside the subset | 5 | 0 | 0 | follows another reason |
    | not an algebraic datatype: data family | 0 | 0 | 2 | 9c |
    | family declaration absent from the compiler environment | 0 | 0 | 3 | 9d |
    | family pattern requires a generative type constructor or a variable | 0 | 0 | 2 | 9c |
    | unsupported type: type-level string | 2 | 0 | 0 | unassigned |
    | no reduction for the axiom | 2 | 0 | 0 | 9c |
    | unsupported nominal coercion: `Sym` (`congApp`) | 1 | 0 | 0 | 9b candidate |
    | existential unpack | 0 | 1 | 0 | 8d boundary |

    No skip names a form of steps 2 to 4 (typed `TCo`, heterogeneous binders and `KindCo`, `Co_Lam`/`Co_Fix`/`Co_Let`). They stay in 9b for generality (INSTRUCTIONS 02:48), in the order above.
* **Slice 9c: Open and closed type/constraint families (`AxiomCo`).**
  * The kernel checks the family equations in the signature. An open
    family needs pairwise apartness. A closed family needs ordered
    selection. The importer can also translate one special case to a
    single covering equation. The closed family must have two ordinary
    lifted equations. The last must capture every argument. Its result,
    instantiated with the first pattern, must equal the first result in
    that pattern's scope. Both original branches and both instantiated
    endpoints are checked. The importer checks any linked table against
    the current declaration before reuse. General overlap remains open.
  * The importer checks family captures in pattern order and puts the
    rightmost capture at index zero. A parameter or capture kind can
    refer to the leading declaration slots. Each slot kind can use
    the preceding slots.
  * GHC can publish the equation table for a slot after it prepares
    the Core bindings. For dependent source modules the importer can
    recover that table from the partial interface that GHC returns
    with those bindings. The importer keeps the original right-hand
    side and checks it before exposing a definition.
* **Slice 9d: General kind polymorphism and unsaturated/non-vanilla promoted constructors.**
  * The importer can specialize an ordinary open family at a closed
    datatype such as `Nat`. It substitutes the classifier into the
    kinds of later binders in declaration order. It retains the identity
    of each surviving binder. This checks `CatObj` for the concrete
    preorder example. A linked table must agree with the live equations
    at that specialization, even when the family occurs only in a type.
    An abstract classifier and a `Constraint` classifier remain outside
    this rule.
  * For a saturated open family returning an indexed datatype, a
    direct reduction can select a nullary constructor at the exact
    result indices. The selected equation must fix the datatype
    constructor at the head of the result. Check the loaded equations
    for pairwise apartness and require a unique match.
    `CompMor UnitCat a b c g f` reduces to `UnitMor` at `UnitCat a c`.
    Swapping those two result indices fails.
    If one ignored operand changes, both applications must select the
    same equation and constructor at the same indices. The importer
    uses `CoCall` with a constant function to check the nominal operand
    proof. Two beta steps fix its endpoints. Reversing the operand proof
    alone invalidates the composition.
  * A single-constructor record can fix two nominal parameters at a
    closed tag and carrier. Its third parameter remains a relation
    over that carrier. A field must use a supported open family with
    those two parameters. The importer translates every field and
    compares the entire declaration on reuse. A change to a different
    field makes the earlier declaration unusable.
    This checks all twelve fields of `boolHeytingAlgebra`. Swapping
    the two meet projections fails. The generic mutation leaves this
    record unchanged, so count the swap separately. The abstract laws
    and `propHeytingAlgebra` remain outside this check.
  * Add kind variables (`KVar`, lifting selective `Type`-only monomorphisation in `DHCore.DepImport`), curried/unsaturated promoted constructors (`TPro`), promoted non-vanilla constructors, `ClassAppTy`, and scoped evidence in `DepDictTy` (including signed numeric evidence and partial applications).
  * For a retained sum, check the installed `GHC.Sigma.Pair` and the
    single nominal equation of its scoped family. Both lazy fields
    stay in the constructor. The first field has multiplicity `Many`.
    The second has multiplicity `One` and depends on the first.
    The importer checks both declarations again when linking. Two
    different family owners cannot share a specialization.
  * The witness domain can be a closed datatype such as `Bool` or
    `Nat`. In `SomeVec a = some (n :: Nat) | Vec a n`, the equation
    `F a n = Vec a n` has one captured type. The kernel declaration
    binds that parameter at `KType`. Each use supplies its own type.
    `SomeVec Bool` and `SomeVec Nat` use the same declaration.
    A changed payload, element type or length must fail.
    The optimized `packListVec` needs the checked `size` definition
    from `Data.List.Dependent`. A result indexed by the external
    `first` projection still needs its body.
  * A sum can instead capture one term of a closed datatype. For
    `data OpBool = Wrap Bool`, matching `original` with `Wrap w`
    gives evidence of `original ~ Wrap w`. The branch constructs the
    pair at `Wrap w` with payload `Refl`. To return it at `original`,
    the importer lifts the inverse branch equality through the pair
    declaration with `CoCon`. The outer cast uses `RCoSub`. Reversing
    that equality alone must fail.
  * For `unOpCatSpec`, the family binds `obj`, `hom`, `a` and `b`
    before the retained `x :: OpCat hom a b`. The pair returns a
    witness `y :: hom b a` and a proof of `x :~: MkOpCat y`.
    Check each kind under the preceding binders. Substitute the actual
    prefix before checking the witness domain. In the transport,
    the first four arguments must be reflexive. The last uses the
    branch equality. Interchanging `a` and `b` in the proof must fail.
  * A newtype can wrap two retained sums with opposite witness domains.
    For `to :: hom a b` and `from :: hom b a`, check that the inner
    family names the outer family as its owner. The outer equation must
    apply that exact child to `obj`, `b`, `a`, `hom` and `to` in order.
    Keep the two pair declarations distinct. A reconstruction can reuse
    the two witnesses. It cannot change the inner constructor without
    evidence. The reduced example stores a Boolean in the final field.
    The actual two inverse laws of `GenCatIso` still require the
    abstract `MorEq` family.
  * For an object constraint, try the full family table first.
    A linked table must still agree with the live declaration. If a
    fresh table is outside the subset, the importer can select a unique
    nominal equation with a fixed classifier and morphism constructor.
    Check the argument kinds and exclude the other equations by rigid
    mismatches. The result must be a closed dictionary type with
    family-free arguments. For example, `CatObj HaskCat Bool` gives the
    unit constraint. The last argument can also be one type variable
    in the current scope. Check its binder at `Type`. The selected
    equation must give the same closed result for every such object.
    `CatObj HaskCat a` meets these conditions. `CatObj hom a` and
    `CatObj HaskCat (Maybe a)` remain outside this rule.
    Record the native rule and check the normalized
    endpoints in the kernel. Do not infer the original family table
    from the resulting dictionary type.
* **Slice 9e: Levity polymorphism and broader unboxed Core.**
  * Add `RuntimeRep` (`TYPE r` / `CONSTRAINT r`), unboxed tuples/sums, and remaining pure literal/primitive types (`Word#`, `Double#`, `Float#`, `Addr#`, sized primitive type literals `Int8#..Word64#`, pure `PrimOp` rules).
  * Keep arbitrary non-phantom `UnivCo` and unchecked FFI operations outside the kernel. Model individual external operations only with explicit types and behavior.
* **Slice 9f: Linear Core and graded multiplicities (`-XLinearTypes`, GraD).**
  * Model GHC's linear and multiplicity-polymorphic types as a first-class feature that composes with dependent, sized, and logical types. Design authority: GraD (Choudhury, Eades, Eisenberg, and Weirich, POPL 2021), Linear Haskell (Bernardy et al., POPL 2018), and Dependent GHC's `CORE.md` (graded multiplicities and `GHC.Core.Lint` usage checking).
  * **Architecture (layered usage side-judgment, approved 2026-12-06):**
    1. **Phase 1 — Multiplicity-preserving syntax, types, and coercions (done 2026-12-07):** Added intrinsic `TMultiplicity`, `TMultOne`, `TMultMany`, `TMultMul` (`EMultOne`, `EMultMany`, `EMultMul`) and carried multiplicities on `TArr`, `TPi`, `ELam`, `ELamR`, `ELet`, `ECase`, `ECaseR`, `EUnpack`, `EUnpackPack`, and constructor fields (`SField`). Added strictly equational multiplicity coercions (`CoArr`, `RCoArr`, `CoPi`, `RCoPi`, `CoSelMult`, `CoSelMultR`, `CoMultMul`, `RCoMultMul`) and strictly directed, non-symmetric sub-multiplicity coercions (`SubMultCo` / `ESubMult` / `SubMultHas`) outside symmetric `Co`/`RCo`. Enforced `CORE.md` §3.1/§3.2 (`LetIndexOk`) on `TyLet`, bridged kernel multiplicities in `DHCore.Dep.Linear.Bridge`, extended `.ohs` to v9 and lossless Surface `.dhs`, and wired real Core multiplicity translation in `DHCore.DepImport`.
    2. **Phase 2a — Graded usage checking and preservation (`DHCore.Dep.Linear.*`, done 2026-12-06):** Kept the graded usage context `Δ` and usage-preservation proofs in a dedicated side-judgment (`UsageOk`) layered over `DHCore.Dep.Syntax`, proving graded substitution, call-by-name usage preservation (`DHCore.Dep.Linear.Preserve`), call-by-need `RLet` single-use preservation (`DHCore.Dep.Linear.CallByNeed`), and scoped selector usage preservation (`DHCore.Dep.Linear.ScopedSelector`).
    3. **Phase 2b — Full polymorphic `HasType`-layered graded usage checking and real-Core linear gate (done 2026-12-07):** Added `DHCore.Dep.Linear.TypedUsage` (`TypedUsageOk` and single-pass `checkTypedUsage` over `HasType` derivations, handling polymorphic datatypes, multiplicity polymorphism, `ESubMult`, `LetIndexOk`, and absurd GADT branches via `IsAbsurdBranch`), path-free `-package-db` / `-package` and `--check-linear` CLI support, type-preserving `mutateLinear` controls (which preserve `HasType` while failing `TypedUsageOk`), self-contained `importer/examples/DepLinear.hs` gated at `-O0`/`-O1`/`-O2` and via GHC-free `.ohs` v9 in `scripts/check.sh`, and verification against real Core from `dependent-linear` (`Data.Linear.Dependent`, `Data.Vec.Linear.Dependent`, `Control.Linear.Region.Dependent`, `Control.Linear.Protocol.Dependent`) and `dependent-array`'s linear modules at `-O0` and `-O2`.
    4. **Phase 2c — Operational preservation for `TypedUsageOk` (strict extension):** Lift `DHCore.Dep.Linear.Preserve` and `DHCore.Dep.Linear.CallByNeed` from the monomorphic `LTy` skeleton onto full `Ty`/`HasType` derivations.
       For ordinary applications, `preserveNeedBeta` allocates a lazy
       let with the original type and usage vector. It requires
       `LetIndexOk` separately. `NeedAppSpine` relates ordinary application
       frames to their erased demand context. Dereference requires
       a ready context, an evaluated right-hand side and
       `LambdaUsage True` for that expression and the entire body.
       Both proofs replace the head and keep each operand in place.
       The One proof preserves the exact budget. The binder has zero
       uses left. With that lambda usage evidence, `SpentOneLet`
       excludes a second demand through an ordinary application spine.
       A Many binder remains live. The source budget bounds the new one.

       A live parent may contain a spent child. The proof of a step
       under the parent requires the new body's let-index premise.
       It charges the parent's right-hand side once at its original
       grade. A four-step example forces a binding, moves a nested let,
       dereferences the function and allocates its argument. Both
       grade profiles reach a lambda under three lets.

       The example uses each typed result as the source for the next
       step. `stepNeedDeref` checks the actual let and its ready demand
       spine. The One proof leaves a spent cell. The Many proof keeps a
       live cell and the bound on its usage. `stepNeedLetBody` can lift
       a supplied step through a spent parent. In that case the child
       must preserve the zero usage of the spent binder. The saved
       right-hand side incurs no new charge. This example still needs
       a typed child step at each selected position.

       A typed path can select a variable through the function of an
       application, a case scrutinee, a let body or a demanded
       right-hand side. A case keeps the tracked slot. Entering
       the body increases the slot by one. Entering the right-hand side
       keeps the slot and requires a separate path from the body to
       its binder. This rules out a second demand for a spent One cell
       even after beta introduces a nested let. The proof requires the
       typed path. Erasure alone does not provide it.

       An ordinary or retained application can take a checked step on
       the function side. The argument and its usage stay fixed.
       The retained result remains `instTm b arg` at that argument.
       A live let can also move outside either form of application.
       Only the argument moves under the binder. The proof preserves
       the lexical levels of the reflected application grade. It
       requires ordinary lambda usage for the function body and the
       argument. Its proof derives the new
       let-index constraint from the original one and the freshness
       of the shifted argument. In the retained case,
       `shiftTyInstTm` relates the shifted inner result to the original
       result. Lowering the result restores the original indices.

       The forcing proof requires a typed step on the right-hand side
       within its usage budget. For `let_p f = (let_q x = e in v) in b`,
       the lifting proof uses the reflected grades and ordinary lambda
       usage for `v` and `b`. It moves `x` out with the ordered grade
       product `p · q`, simplifies literal One and Many, and preserves
       the lexical levels of the shifted grade. It shifts `b` below `f`
       and bounds the new usage by the old one.

       Live typed congruence steps the scrutinee of ordinary and
       retained constructor cases, matchability cases, literal cases,
       and Solo cases. The arms keep their typing and usage. A retained
       case composes its existing index evidence with a checked
       equality between the old and new scrutinee. A runtime step alone
       supplies no such equality. A matchability value selects its
       arm within the joined branch budget. A nullary constructor
       selects its corresponding ordinary or retained arm within that
       join. The retained target applies the original coercion.
       Ordinary selection of a constructor with one lifted field applies
       the selected arm to that field. The arm product is bounded by
       the case grade times the declared field grade. The proof
       keeps the original join and constructor charge.
       A retained constructor with lifted fields applies its selected
       arm in field order before applying the original coercion. Each
       application stays inside the same scaled field budget and arm
       join. Ordinary telescope selection and full typed preservation
       remain open in this layer.

       The typed machine-integer addition rule charges each operand
       at Many, matching GHC's wired primitive type. A left step
       preserves the right charge. A right step requires a left
       literal. Two literals have zero usage, and their sum wraps at
       the encoded target width.
       A typed demand path keeps its slot through either operand.
       The right path requires the actual left literal. Neither path
       permits a second demand for a spent One cell.
    5. **Phase 3 — Composition with `LogicalTypes`, `SizedTypes`, and `SystemDE` (done 2026-12-07):** Composed graded call-by-need linearity orthogonally with `LogicalHasType`, `DHCore.Dep.Sized`, and `DHCore.Dep.SystemDE` (`test/DepStatic.hs`).

* **Sequential IO workers and observations (9e).** Check the native Core of
  `returnWorker`, `echoWorker` and `echo` in
  `importer/examples/SequentialIO.hs`. Give the state token and the unboxed
  result tuple their GHC representations. Validate each external operation
  against an explicit signature. Report the external assumptions of a
  checked binding, including those inherited from its callees. A skipped
  body supplies no implementation proof. Keep arbitrary non-phantom
  coercions and unchecked foreign or unsafe implementations outside the
  trusted operations.
* Relate the checked worker to a sequential read/write semantics with
  observable events. For every successful run of `getChar >>= putChar`,
  the output character must equal the input character and the read must
  precede the write. Accept every possible input character. Keep blocking
  and failed requests distinct from successful runs. Check how the
  optimized state-token worker implements these transitions. The
  specification and the native fixture have separate verification
  results. See Simon Peyton Jones, sections 2.5–2.7 and Figure 3 of
  [*Tackling the Awkward Squad*](https://simon.peytonjones.org/assets/pdfs/tackling-awkward-squad.pdf).

The model in `src/DHCore/Dep/Prim/SequentialIO.hs` stores the most
recently read character. `echoRun` gives a trace for every input.
`echoTrace` shows that every completed echo writes its input.
The native decoder checks the read, the strict match on the unboxed
pair and the use of both fields in the write. It rejects a write that
uses the original state or a different character.

For the accepted worker, `completedEchoTrace` proves that a completed
execution has an input event followed by an output of the same
character. The callback relations are explicit premises. A stopped
read has no completed events. A stopped write has one completed input.
The model makes no claim about physical effects of failed writes.
At `-O0` and `-O2`, the GHC API check verifies the actual `IO ()`
wrapper and checks the worker against the pinned `System.IO.getChar`
and `System.IO.putChar` callback expansions. The trace theorem still
requires the callback relations.

The standalone `-O0` check reads typed Core from the interface written
with `-fwrite-if-simplified-core`. It selects the actual `(>>=)` field of
the loaded `Monad IO` dictionary. It checks the field's wrapper and the
method's directed `IO` coercions. It applies the same worker check to
the native strict match and the use of its character and next token.
The client's package usages must match the loaded declarations. An
interface without saved Core supplies no standalone body evidence.

For importer coverage, retain the origin of each external
or skipped dependency. `importer/examples/OpaqueDependency.hs` gives
a caller whose callee has a translated signature and an opaque unsafe
body. Record GHC's effective Safe Haskell mode and package trust as
provenance. Checking a caller still requires the callee's contract.

The current implementation checks representational evidence binders and
constructor slots, scoped class selectors, selected nonreflexive forall
coercions, and saturated promoted GADT constructors. The family checker
admits saturated nominal equations whose earlier branches have a rigid
mismatch. It treats families as non-injective. The remaining cases include
compatible overlaps, eligible family equations at an unsupported runtime
representation, heterogeneous constructor equations and signed numeric
evidence. The importer can specialize an open registry at a closed object
kind. It preserves the identity of each selected compiler axiom.
The primitive fragment includes machine words, IEEE literals and strict
primitive constructor fields. Open runtime representations, general
multiplicities, unpacked lifted fields, and the remaining pure primops
still need rules. General Pico congruence remains open.

The primitive representation of `ByteArray#` is `BoxedUnliftedRep`.
`LitNumBigNat` and its type literal carry the same algebraic, nonnegative
magnitude. The importer checks actual large signed `Integer` constants
through `IS`, `IP` and `IN`. Arbitrary byte-array alternatives and primops
remain open. `NegativeLiteral` at an abstract target still requires native
evidence. Integer, code-point and IEEE conversions live in `DHCoreHost.Prim`.

### Resume Slice 9

Use the promoted compiler and preserve both the native binder type and
the first reason for each skip. Run each new positive at `-O0` and
`-O2` and reject a changed operand using the same producer. A binding
that the optimizer removes has no result at that level.

The baseline is `293c838` on compiler `3d21de8fc5`, at `-O0`. The broad
corpus has 57 eligible modules. In 56 modules the importer checks 208 of
448 bindings, including 52 that use skipped local signatures, and rejects
all 157 changed bindings. `NativeExistsPatSynArg` stops on a compiler
interface error (`repros/ExistsPatSynBuilderIface/`). The fixed corpus
checks 73 of 130 bindings and the two local controls check 19 of 19.
The first skip reasons fall into these work items:

| Work item | Broad skips | Fixed skips |
| --- | --- | --- |
| 9a | 0 | 0 |
| 9b | 6 | 0 |
| 9c | 12 | 14 |
| 9d | 0 | 4 |
| 9e | 181 | 34 |
| None of 9a to 9e | 41 | 5 |

Of the 41 broad skips outside 9a to 9e, 27 are terms of type `Type`
(large elimination), 13 call library helpers such as `++`, and one is
the `fromList` package boundary. The corpus records the first reason
only, at `-O0` only. A binding can need a second work item after the
first one.

Follow-up outside 9a to 9e, closed: a retained argument under a `Sub`
cast. From compiler `d70a2b528a`, GHC at `-O0` with exposed unfoldings
keeps calls such as `observe @m (xs |> Sub delta)`, where `delta` is
nominal and the argument is retained. The type of the call contains the
index `xs |> delta`. The importer gave the argument as a
representational cast, so the result type of the kernel application did
not agree with that index. The kernel rejected `branchVector` and
`observePair` in the testsuite module `NativeRetainedCastDomainWorker`,
and the four bindings of `NativeRetainedCast` that inline them
(`literalCut` at `-O0`; `main10`, `main12` and `main14` at `-O2`). No
importer commit caused the change: the importers at `621ac41`,
`5d7c6c0`, `7083c24` and `64143ea` all fail with the current compiler.
The importers at `621ac41` and `5d7c6c0` pass with compiler
`e396308254`. The importer now gives such an argument as a nominal cast
(Note [Retained arguments under a Sub cast] in `DHCore.DepImport`). The
gate runs `DepRetainedSubCast.hs` at `-O0` and `-O2`.

| Work item | First input or check | Acceptance condition |
| --- | --- | --- |
| 9a, representational evidence | Done. The gate runs `DepRepBinders.hs` and `DepRepSlots.hs` at `-O0`, `-O1` and `-O2`. | Met. Each projection has the role of its premise. NOTES.md ("Slice 9a: representational evidence binders") names the accepting and the rejecting control of each projection. The `HEq#` existential coercion is the one newly observed binder form. It moved to 9b. |
| 9b, heterogeneous equality | Start with the six broad skips on heterogeneous `VLam` constructor types and the `HEq#` worker. | Check both endpoint kinds and the native coercion. Reject a changed kind witness. Keep same-kind case congruence as the 8e control. |
| 9c, families | Use the six unlifted-result skips, three arity skips and three unsupported family forms. | Check the selected compiler axiom, its arity, branch order and result kind. Reject an incompatible overlap and a forged axiom. |
| 9d, kinds and constructors | Use the existing kind-polymorphic package clients and scoped dictionary selectors. | Preserve kind, matchability, visibility and dictionary identity through application. A result at a specialized kind covers only that specialization. |
| 9e, representations and operations | The broad inventory has 111 runtime-representation skips, including 103 `State# RealWorld` bindings. Start pure operations with the actual GHC primitive signatures. | Keep an inventory of external contracts. Reject an operand of the wrong representation. For IO, relate `echoWorker` to the sequential trace above before crediting its body. |

Some external-name skips are ordinary library helpers. Classify them by
their actual definitions before adding primitive contracts. Record the
local assumption closure and the producer's Safe Haskell mode separately.
Use the known unsafe provider, its transitive caller and the independent
binding in `OpaqueDependency.hs` as controls. System DE follows Slice 9.

**Binder order for dependent slot kinds (9c).** Family captures now
follow pattern order. For `F (n :: Nat) (v :: Vec n Bool)` and the
equation `F n v = rhs`, the kind of `v` can refer to the earlier `n`.
In the complete scope, `v` is `TVar 0` and `n` is `TVar 1`.

`patternArgs` counts the captures before assigning indices.
`trFamilyRule` puts the declaration slots before the captures and
checks the capture kinds in order. `CoFamily` receives the slots and
arguments in that order. Reversing the environment for de Bruijn
lookup does not reverse the telescope. The current artifact format
keeps this order for promoted patterns too.

The importer checks each slot kind in the scope of its predecessors.
For example, the first slot can supply `step :: Bool -> Bool`.
A second slot can then supply a function that returns `Tag (step b)`
for a retained argument `b`. Neither slot can refer to itself or to
a later slot. The kernel checks the kinds again in `wfKinds`.

For a concrete use, reducing `step True` can change the index of
`'MkTag`. For one value parameter and fixed, closed field types,
the importer builds a retained function that reconstructs the same
constructor with its original fields at a supplied index. `CoCall`
applies that function to the two sides of the actual index equality.
A checked beta step at each end gives the corresponding promoted constructor.
The kernel still requires identical parameters in `CoPro`.

A parameter or capture kind can use the whole slot prefix.
In `DepFormAFamBad`, both the family and the equation quantify
over `plus`, `n` and a witness of
`Tag (plus n Z)`, in that order. The equation result ignores the
witness. The kernel still checks the witness kind when it reconstructs
the left-hand side and when it checks the actual arguments.
Both the open and concrete uses check without a local assumption.
Replacing only the branch witness kind with `Tag (plus (S n) Z)`
makes the signature ill formed.

**A separate classifier limit.** The `PropInImage` constructor brings
the `GenCat` superclass into the declaration closure of `PropElem`.
The open `CatObj` table then needs `Type` as a family pattern.
The importer can specialize a closed `Tag Type Bool`, but it cannot
pass `Type` itself as an existential argument. See Slice 11e for this
case. It requires no variable runtime representation. The old census
of 309 skips uses two descriptions. Recount that sample before
attributing all 309 to this cause.

## After slices 8 and 9

Run a second proof cleanup after both slices pass their gates. Consolidate
repeated binder traversal and inversion lemmas against the completed rules.
Keep GHC-specific binder decoding in the importer. Check the generated
proofs, both erasure simulations and the producer coverage again.

Integrate the `system-de` branch after these slices. Its logical and
programmatic modes constrain arguments of ordinary, retained and erased
binders. Termination mode, matchability, visibility and multiplicity are
separate properties. Extend the judgments that check logical arguments
and the binder-specific proofs there. Keep the current slices on their
pinned compiler.

## Slice 10: Normalization by Evaluation and logical soundness

Type safety and erasure allow `EFix` to inhabit `Void`. Bridging to logical
soundness (consistency: `Void` is uninhabited in the logical fragment) needs
four ingredients, also tracked in `GOALS.md`:

1. **Termination modality (`system-de`):** Ban unrestricted `EFix`, partial matches, and
   effects from the logical fragment, keeping only structural or well-founded
   recursion, and prove mode separation.
2. **Strict positivity:** Require strictly positive logical datatypes and
   guarded recursive newtypes in `WfSig`.
3. **Universe stratification:** The kernel has no `Type :: Type` today
   (`KType` is a kind, not a type; see Slice 11e). Add stratified
   universes (`Type 0 : Type 1 : ...`) in the logical fragment when
   `Type : Type` arrives, to rule out Hurkens' paradox.
4. **Normalization by Evaluation (NbE):**
   - **Slice 10a-1 (implemented, standalone over `DHCore.Dep.Syntax`, zero core
     syntax or importer edits):** Implemented under `src/DHCore/Dep/Logical/`
     (`Positivity`, `Typing`, `Skeleton`, `NbE`, `Consistency`, and facade
     `DHCore.Dep.Logical`), with 100% totality and strict positivity checked by
     GHC. Formalizes strict positivity and acyclic newtype checking
     (`LogicalSig`, `checkLogicalSig`), the two-level predicative
     logical sub-judgment (`LogicalHasType`, `Level` `L0`/`L1`, and embedding
     `logicalToHasType`), AVW17-aligned type shapes and coercion invariance
     (`SkelTy`, `coPreservesSkel`, `rcoPreservesSkel`), weak-head normalization
     with erased call-by-name and call-by-need transfer (`logicalNormalize`,
     `logicalNormalizeRuntime`, `logicalNormalizeNeed`), canonical forms
     (`logicalCanonicalData`, `logicalCanonicalMatch`, `logicalCanonicalPrim`),
     reification (`reifyClosed`), logical consistency (`logicalConsistent`,
     `logicalConsistentApp`), and all three necessity counterexamples in
     unconstrained `HasType` (`efixInhabitsVoid`, `negNewtypeInhabitsVoid`,
     `negDataInhabitsVoid`). Later work added the structural fixed-point
     rules `LTyFixNat`, `LTyFixNatR` and `LTyFixData` to `LogicalHasType`.
   - **Slice 10a-2 (implemented, standalone sized types, `DHCore.Dep.Sized.*`):**
     Formalizes Agda/AVW17 sized inductive and guarded coinductive types as an
     orthogonal top-level hierarchy alongside `DHCore.Dep.Logical.*` and
     `DHCore.Dep.Linear.*` (`DHCore.Dep.Sized.{Algebra,Variance,Typing,NbE,Consistency}`
     and `DHCore.Dep.Sized`), following Abel (LMCS 2008, MiniAgda 2010, FICS
     2012), Abel–Pientka (ICFP 2013, JFP 2016), Abel–Vezzosi–Winterhalter
     (ICFP 2017, AVW17), and Agda issues `#1201`/`#1946`/`#2820`/`#3026`.
     Proves two-kind `Size`/`ExtSize` separation (making `Infty <# Infty`
     unrepresentable), polarized size variance and directional `SizeSub`,
     `Nat`-stratified ordinal NbE with Abel LMCS 2008 `EInfty` co-continuity,
     exact `RTerm` erasure simulation and call-by-need termination via
     `needCompleteDirect`, inductive and coinductive consistency
     (`sizedConsistent`, `sizedConsistentCoind`), coinductive stream prefix
     productivity (`sizedObserveStreamN`, `sizedObserveCoInfStreamN`), and
     formal necessity counterexamples for Walls 1, 3, and 6. Keeps existing core
     kernel modules and `importer/DHCore/DepImport.hs` untouched until Slice 10b.
   - **Slice 10b (implemented, orthogonal top-level `src/DHCore/Dep/SystemDE/`,
     zero edits to core kernel, importer, `Logical.*`, or `Sized.*`):**
     Formalizes System DE (Liu & Weirich, ICFP 2023) with `%L`/`%P` mode
     separation, Variant A `L0`/`L1` universe stratification (`DType0`,
     `DType1`, `DAllL0`, `DTLamL0`, `DTAppL0`), scoped equality reflection
     (`E_Reflect`, `T_Reify`, `DConv`), built-in `DNat`, `DTree` (branching
     structural induction `DTreeInd`), and `DVoid`. Proves Takahashi-confluent
     parallel reduction (`Par`), preservation for `DCoStep`/`DABeta`/`DRed`
     (`Typing`), a strictly positive first-order stratified logical relation via
     closed `MkEnv` (`LogicalRel`), weak normalization, canonical forms,
     consistency (`noFalseEqL`, `noFalseTreeEqL`, `noFalseFunNatEqL`), progress
     at both `ModeL` and `ModeP` (`progressClosed`), erasure simulation
     (Lemmas 3.8 and 3.9), runtime `RTerm` simulation and call-by-need adequacy
     (`systemDENeedNorm`), and a fail-closed executable Variant A
     `-XLogicalTypes` checker (`checkLogicalSig`, `checkLogicalTy`) with 9
     cross-module certified `Refl` evaluations rejecting contravariant wrappers,
     non-positive or impredicative GADT constraints, open type families,
     `TRUSTED`/`TERMINATING` declarations, and direct negative recursion.
     Includes flagship proofs (`natAdd`, `addZeroRProof`, `addSuccRProof`,
     `addCommProof`, `treeSize`, `treeMirror`, `mirrorSizeProof`,
     `reflectEqMirrorSize`, `progReflLogic`, `idL0`, `constL0`,
     `copyTreeNeedNorm`) and five necessity counterexamples.
     Slice 10c records the separate work on the Core importer.
   - **Slice 10c Phase 1 (implemented, Merge #25 — elevated `-XLogicalTypes` &
     `-XSizedTypes` in Dependent Core):** Elevates static `TermMode` (`%L`/`%P`)
     with strict coercion invariance (`ApartArrMode`/`ApartAllMode`/`ApartPiMode`)
     and `DHCore.Dep.Logical.ModeCheck` (`ModeOk` -> `SystemTCompileSN`), plus
     GHC's `Size`/`ExtSize` types, `MkCoDecl`, `SSizeOrd`, `SizeOrdEv` (27 rules),
     `SizeSubEv` (`SubRefl`/`SubTrans`/`SubFun`/`SubDelay`), `TDelayed`/`EDelay`/
     `EForce`/`ECoerceSize`, `DHCore.Dep.Sized.CoreBridge` (`NatInf` soundness +
     `declSizeVariances`), `.ohs` v10 (reserving wire tags for Phase 2), and
     `DepImport` translation (failing closed on Phase-2 `sizeSubCov#`/
     `sizeSubContra#`/`closeCo#`).
   - **Slice 10c Phase 2 (strict extension, Merge #25b):** Add polarized
     `Slot`-telescope variance casting (`SizeSubCov`/`SizeSubContra`/`ECloseCo`)
     filling the reserved `.ohs` v10 wire tags, plus `.dhs` surface syntax for
     `%L` and `Size`.

## Slice 11: Alignment with Pico and the fork

An audit on 2026-12-05 compared the second kernel and `DHCore.DepImport`
with all of Pico (thesis, chapter 5, Appendices B and C, and the
extensions of section 5.13) and with the Core of the fork (compiler
`3d21de8fc5`, `docs/dependent-haskell/CORE.md`, `GHC.Core.Lint`). The
audit found no case in which the kernel accepts a false equality or an
ill-typed closed program. It found many rules that differ from Pico and
many forms that the kernel cannot express.

Scope rules for this slice:

* The scope is the union of Pico and the fork. A Pico form that the fork
  does not emit is in scope. The forms that the corpora show do not
  decide the scope.
* Cost does not decide a design. Soundness and fidelity decide. Where
  Pico and the fork differ, the more general form wins. A fast path
  first is acceptable.
* Slice 9b already holds these items:
  - coercion binders in constructor telescopes;
  - heterogeneous equality, `KindCo` and non-reflexive `ForAllCo` kind
    coercions;
  - coercion arguments in types (`τ γ`, `Ty_CApp`, `Co_CApp`, `Co_PiCo`);
  - instantiation with a coercion (`γ@ω`);
  - `Co_Lam`, `Co_CLam`, `Co_Fix` and `Co_Let` congruence;
  - push rules with Pico's typing premises and `build_kpush_co`, so that
    preservation holds in every context.
  Slice 11 holds the rest.

Order:
1. 11a and 11b come first; they are small.
2. 11c and 11d follow the push step of 9b, because they change the same
   proofs.
3. 11h can run in parallel; it changes only the importer.
4. 11i comes after the contextual `Step` of 9b. It needs a QUESTION
   first.
5. 11e, 11f and 11g come after 9b, in step with 9c to 9e.
6. 11j can run at any time.

* **11a: importer crashes.**
  - The fault: `selFunNomCo` has no `SelMatch` case. A nominal
    `SelCo (SelFun SelMatch)` over a `FunCo` stops the import run with an
    exception.
  - The work:
    1. Write a red example first; nobody has run the crash yet.
    2. Build the importer with `-Wincomplete-patterns` and fix every
       hit. The audit found one case by reading; the warning finds the
       whole class.
    3. Fail closed: reject each form with a reason. Translate
       `SelFun SelMatch`, `SelFAMatch` and the representational
       `SelTyCon` where the kernel has the form. `SelFun SelMult` waits
       for the multiplicity decision of 11i.
  - Acceptance:
    - an example module makes the fork emit each form;
    - no run crashes at `-O0` or `-O2`;
    - each form checks, or is skipped with its reason.
* **11b: documentation.** Correct NOTES.md where it disagrees with the
  code:
  - `WfSig` and `Sig_ADT`: the kernel checks each declaration against the
    whole signature. This is a wider form that mutual recursion needs.
    Record it as a deviation.
  - "matching Pico" for kinds: the kernel has no `Type : Type` (see
    11e).
  - The constructor list of `Kind`.
  - `KPro` and `IdxDecl`.
  - The same-kind `CApp` and `Co_AppIrrel`: Pico allows two kinds.
  - Until 11c, record the design of `CoHas`: the rules have unkinded
    endpoints, and the consumers check the kinds.
  - The annotations that the consistency erasure drops (Note [Erased
    terms] in `DHCore.Dep.Erase`).
  - A possible gap in the thesis, marked unconfirmed: the statement of
    Lemma C.83 has no typing premise, but its proof (case `S_BetaIrrel`)
    uses Lemma C.81, which needs one.
  - Correct item 3 of Slice 10: the kernel has no `Type :: Type` today.
  - Acceptance: each statement matches the code.
* **11c: kinded coercions and regularity.**
  - Add Pico's kinding premises:
    - `Co_Refl` (`CRefl`, `RCRefl`; done: each carries `HasKind t k`, and
      the checker, the LF reflection and the DAG export carry it);
    - `KCRefl` (done: it carries `WfKind k`);
    - `Co_Coherence` (the right endpoint of `CGRefl`; done in step 1);
    - `Co_Con` (`CCon`, `CPro`, `RCCon`; done: both endpoints are kinded,
      and the importer wraps calculations in `Proxy` so that the `CoAll`
      body has kind `Type`);
    - `RAPhant` (covered by the `RCCon` endpoint premises: each phantom
      argument is kinded through the `tConApp` spine);
    - `Co_AppRel` (`CCall`; done: it types the call at each side, at its own
      type, and the checker does the same);
    - `Co_Step` (`CStep`; done: it types its redex at the type of its reduct,
      and the checker compares the two types with `eqTy`);
  - Remainder of 11c (alignment with the thesis lemma C.44, regularity of
    propositions). The kernel sortedness fold in 13b-4b uses the premises
    listed above. The items below concern regularity of the endpoints.
    The funext paper model (v2.4) also does not use C.44:
    - `CFieldR` (`RolesSig`): the field-type kinding through `Project` and
      the prefix; est. 8 or more builds. The sortedness fold uses
      `SlotsOk` for the raw constructor arguments.
    - `KCAllDom`: the kinding of both domain kinds. Kind coercions carry
      `WfKind` at `KCRefl`, which covers the raw leaves.
    - The `CAll` body-kind premise (Pico `Co_Forall`): the body is a
      coercion, so its sortedness follows from the body derivation.
    - `Co_NthRel`, `Co_NthIrrel`, `Co_Left`, `Co_RightRel` and
      `Co_RightIrrel` (`CNthCon`, `CNthPro`, `CAppL`, `CAppR`): they have
      no raw subterm without evidence. They matter only for C.44.
    - Not audited: the `CoAllD` and `RCoAll` importer paths for the
      `Proxy` wrap.
  - Prove proposition regularity (C.44), kind regularity for every form
    (C.43), and both parts of completeness (C.62), then add irreducible
    `KCoKind` (Pico `Co_Kind`, deferred from Slice 9b item 3 under Option A)
    to extract a kind coercion from an arbitrary heterogeneous `Co`.
  - Acceptance:
    - the three lemmas with the statements of Appendix C;
    - the full gate passes;
    - totality is 0/0/0;
    - no checked count goes down.
* **11d: theorem statements.** Each theorem of Appendix C gets a kernel
  theorem with the same statement or a stronger one.
  - Step 1 (done 2026-12-06): read all 90 statements (C.1 to C.90) directly
    from the thesis PDF (pages 221 to 267) and mapped each one in `NOTES.md`
    ("Appendix C theorem mapping (Slice 11d)"). Also confirmed the thesis
    gap in Theorem C.83 from PDF pages 100, 131, and 261 to 262
    (`S_BetaIrrel` has no typing premise, while C.83 calls C.81; the
    ill-typed term `(λa:_Irrel Type. λb:_Rel Type. a) {Type}` refutes the
    untyped statement, so `eraseStep`'s `HasType` premise is necessary).
  - Verified status of every item flagged by the audit:
    - C.5 (`Rel(Rel(Γ)) = Rel(Γ)`): already implied by `Context.relaxRel
      (Context.relaxAll g)` (`stronger`); only a standalone named alias is
      missing.
    - C.6, C.10, C.35, and C.36: parts 1 to 5 and part 7 (`Step`:
      context-free for C.6, `StepLemmas.stepShift` for C.10,
      `StepLemmas.stepSubst` for C.35 and C.36) are proved; **part 6
      (`WfCtx`)** is the remaining gap (`ContextRelevance.relWfCtx` covers
      only full `relCtx`, `LocalContext.weakenWfEntry` weakens one entry at
      `InsZ`, and `Subst` has no `wfCtxSubst`).
    - C.7 and C.8: `LocalContext.lookupEntryWf` returns weakened `WfEntry`
      directly in full `g` rather than a subcontext `g' ⊆ Rel(g)`, with no
      derivation-size bound. C.9 (context regularity from typing leaves) is
      omitted by design because leaves omit `WfCtx` and `WfSig`.
    - C.33 (`StepLemmas.valueSubst`): confirmed — requires coherent
      `cohEvidence k0 e0` and `unreflect (reflect e0) :~: e0` for `VCastR`
      target spines.
    - C.34 (`Erase.eraseSubst*`): confirmed — requires coherent
      `cohEvidence k0 e0` (arbitrary incoherent `Repl` cannot satisfy it
      because `TVar` and `EVar` share `UVar`).
    - C.52 (`Par.starNomSubst`, `starRepSubst`, `parsNomStarSubstParams`):
      confirmed — each steps only one side; no combined two-sided
      `a ~>* b` and `s ~>* s'` lemma is packaged.
    - C.59 (`Erase.eraseSubstTy`/`eraseSubstE`): confirmed — in the single
      de Bruijn namespace, coercion substitution substitutes `unitBody` and
      shifts higher indices rather than leaving `eraseTy` unchanged.
    - C.75 (canonical forms): confirmed — inlined per eliminator in
      `DHCore.Dep.Eval`, with no standalone lemma (constructors are
      saturated and `HasType` is separated from `HasKind`).
    - C.78 (`Eval.progress`) and C.86 (`EraseThm.typesDoNotBlock`):
      confirmed — both require empty context `[]` rather than any
      irrelevant-only `Γ`, and `Progress` folds `CastRValue` into `Value`.
    - Vector lemmas (C.21 to C.32, C.37, C.39 to C.42, C.45): confirmed —
      `Cev_*` (C.21 to C.23, C.27) is tracked in 11e, `η@γ̄` (C.32) and
      `build_kpush_co` (C.45) are tracked in 9b, and the remaining `Vec`
      lemmas cover `KArgs`/`SlotsOk`/`EnvOk` separately.
    - C.58: confirmed — holds for `UTyApp` (`Par.fromTyAppNom`). `TyApp`
      accepts `EApp` at `TArr mf` for each `mf`, and `EApp` erases to
      `UApp`, where `PNBeta` fires. Pico allows no β-reduction at a
      matchable application. Safety holds, because `CAppL` and `CAppR`
      decompose only `TApp` and `TyLam` builds only `Unmatchable` arrows.
      The fix is a matchability premise on `TyApp`, or an erasure that
      keeps the matchability (11i).
    - Additional missing or partial Appendix C items identified in Step 1:
      general strengthening (C.11), post-hoc scoping extraction from raw
      derivations (C.12), type/kind/coercion determinacy (C.20 parts 1 and
      2), value types (C.76), and (Almost) Congruence (C.90).
  - Acceptance: a table in NOTES.md maps each statement of Appendix C to
    its kernel theorem (done in Step 1), and remaining 11d lemmas are
    proved in Step 2.
* **11e: Pico coverage.**
  - `Type : Type` (`Tc_Type`): `Type` becomes a type of kind `Type`, and
    terms of kind `Type` check. The 2026-12-05 census has 309 self-host
    and 27 broad skips with the reason "not an algebraic datatype:
    `TYPE`". "Resume Slice 9" calls part of this group large
    elimination. Diagnostic sample (2026-12-06, 10 skipped bindings across
    `FamilyWitnesses.hs`, `Data.Category.Functor.Dependent`, and
    `Data.Category.Limits.Dependent`, plus `.hi` family instances in
    `Yoneda`/`Topos` and a scan of all 81 self-host modules): 0 bindings
    need levity polymorphism (`TYPE r` or `RuntimeRep`); all use concrete
    `Type = TYPE LiftedRep` in `PolyKinds` arguments (`Proxy @(k -> k ->
    Type)`, `GenFunctor @Type @Type`) and open type-family LHS patterns
    (`CatObj @Type ...`, `CompMor @Type ...`, `FMap @Type ...`). Thus
    `Tc_Type` covers the `TYPE` occurrence, provided `FamilyPat` also
    accepts `Type` as a generative pattern head (while large eliminations
    such as `FObj` returning `Type` still need `Type`-returning family
    results).
  - Case in types (`Ty_Case`), and the full `Alt_Default`.
  - The nominal forms of `Co_InstRel` and `Co_CInst`.
  - The decompositions under coercion lambdas: `Co_ArgKLam`,
    `Co_CArgKLam1`, `Co_CArgKLam2`, `Co_ResLam`, `Co_InstLamRel`,
    `Co_InstLamIrrel` and `Co_CInstLam`.
  - Non-linear family patterns (`Ty_Equals`, `Co_AxEquals`).
  - The `Cev_*` judgments.
  - Relevance on datatype parameters (`Tc_ADT`).
  - Pico's `fix` with its rules, next to the binder form: `S_Unroll`,
    `S_FPush`, `S_Fix` congruence, `E_Unroll`, `R_Fix` and `R_Unroll`.
  - Acceptance:
    - each rule has a kernel counterpart with Pico's premises;
    - each rule has an accepting kernel test and a rejecting control;
    - where the fork emits the form, an example module checks at `-O0`
      and `-O2`.
* **11f: the extensions of section 5.13.**
  - `let` and `letrec` (5.13.1): compare `ELet` and `EFix` with the
    thesis, and add a recursive group of several bindings.
  - The primitive equality check (5.13.2): `Ty_Equals`, `Co_AxEquals`,
    `Co_AxApart`, `S_EqTrue` and `S_EqFalse`.
  - Split type applications (5.13.3).
  - Levity polymorphism (5.13.4), together with 9e.
  - The `(→)` type constant (5.13.5): `Tc_Arrow`, `Co_Arrow`, `C_Arrow1`
    and `C_Arrow2`.
  - Acceptance: as for 11e.
* **11g: fork coverage.**
  - The proof alternatives of the fork: the strict retained record, the
    indexed-constructor proof, and the `DEFAULT [cv]` alias.
    * `DEFAULT [cv]` alias (done, 2026-12-06): `trCaseAlias` (`Note [Native
      index alias alternatives]`) encodes `case e of b { DEFAULT [cv] -> rhs }`
      as `ECoApp (EApp (ELamR Required bTy (ECoLam (TVar Zero) (shiftTy Zero
      idx') body')) scrut') coProof`, validating all Core Lint invariants and
      failing closed on swapped endpoints, wrong right-hand sides,
      multi-binder `DEFAULT`, or escaping binders. Dead trailing proof
      `CoVar`s on non-vanilla constructors (`Note [Dead proof binders on
      non-vanilla alternatives]`) drop cleanly to `trCase`, while live proofs
      fail closed in `trCaseR`. Verified at `-O0` and `-O2` (`DepIndexAlias`),
      in `Raw11g`, and across all 8 container self-host modules (eliminating
      19/19 `free coercion variable` skips). Live indexed-constructor proofs
      and strict retained records remain open (need GADT `ECaseR` in Slice 9d).
  - The type literals `Nat`, `Symbol` and `Char`, and the `typeNat`
    rules.
  - `CoercionTy` (with `τ γ` of 9b), and `InstCo` with a non-reflexive
    argument (with `γ@ω` of 9b).
  - These built-in rules with non-reflexive arguments: the scoped
    closure rules, `FromNaturalNum` and `BoxedPairReconstruction`.
  - Runtime `Type` pattern matching, and the closure tables.
  - A global `TermVarTy` (done, 2026-12-06). `trTy'` resolves bound top-level
    and `--dep` slots via `TVar`, and pinned or unbound global `Id`s via
    `reflect <$> tyIdRef env v` (`Note [Global TermVarTy in types]`),
    enforcing fail-closed refusal on withheld, uninterpreted, or
    non-source-table globals (`Note [Withheld bodies]`). `splitRecBinds` also
    tracks `Core.Type` variable references (`exprTypeVarNames`). Verified at
    `-O0` and `-O2` (`DepGlobalTermVar`) and in `Raw11g`.
  - Data families (with 9c).
  - Type lets and coercion lets.
  - Free type variables in types: diagnosed (2026-12-06) in the fresh 90-run
    census (309/309 skips carry `_i` uniques from `CoAxBranch` loading in
    `trFamilyRule`, where `DHCore.Dep.Family.Equation.patternArgs` numbers
    captures left-to-right while `paramCtx` indexes binder kinds right-to-left).
    Blocked on the kernel `patternArgs` alignment in Slice 9c.
  - Free coercion variables from a case on a computed index: done (2026-12-06)
    via `DEFAULT [cv]` alias translation above (`19 -> 0` skips across the
    90-run self-host corpus).
  - Inlined transparent helpers in source-table axioms (done, 2026-12-06):
    `joinWithHelpers` (`Note [Joining axioms across inlined transparent
    helpers]`) unfolds in-scope `BTransparent` / `BSharedUnfold` heads on
    either side via the checked three-step beta wrapper, reduces WHNF steps,
    and decomposes matching `TPro`, `CoCall`, and `ECase` (`CoCase`) frames
    when `joinWithGroupMembers` fails. Verified at `-O0` and `-O2`
    (`DepInlineHelperAxiom`), in `Raw11g`, and across `Data.List.Thinning.Dependent`,
    `Data.NatMap.Dependent`, `Data.NatSet.Dependent`, `Data.Tree.BST.Dependent`,
    and `Data.List.Sorted.Dependent` (reducing `no reduction for the axiom`
    from 36 to 2).
  - Omitted-alternative call-argument apartness (done, 2026-12-06):
    `findApartCallCo` propagates variable equalities through `CoCall` and
    transparent/step reduction when `findApartCo` alone finds no direct head
    mismatch. Verified at `-O0` and `-O2` (`DepGlobalTermVar.absurdCallApart`),
    in `Data.List.Thinning.Dependent` (`-O0 omit`, `shiftFinThick`), and in
    `DHCore.Dep.Context` (`-O0 omit`).
  - Export withholding (done, 2026-12-06). For a source-table function,
    the interface keeps `D:T:f`, Lint-clean `-O2` client Core casts by
    `D:T:f` after GHC inlines exposed unfoldings, and the transparent
    row is the kernel form of `D:T:f`. For a function without an axiom
    (`WithheldBodyId`, `UninterpTableId _ _ True`, or an unbound
    non-source-table `Id`), `DepImport` enforces fail-closed refusal in
    type context (`Note [Withheld bodies]`), blocking direct and
    indirect interface unfoldings before consulting value-level caches,
    while keeping value-level calls unchanged. Verified at `-O0` and
    `-O2` (`DepWithheldUp`, `DepWithheldClient`, `DepWithheldUn`,
    `DepWithheldUnClient`) and with accepting/rejecting raw controls in
    `RawWithheld` (both with and without `--dep`).
  - `-O2` CSE alias unfolding (done, 2026-12-06). `unfoldSharedAxiom`
    follows named `BTransparent` alias chains (`resolveTransparent`,
    `Note [Transparent alias unfolding]`) to the underlying `EFix`,
    transparent group projection, or body, folding recursive calls back
    to the alias slot; `replaceGroupMembersCo` also normalizes named
    transparent aliases for mixed-side equations. Aliases to opaque or
    non-transparent bindings and cyclic aliases fail closed. Verified
    at `-O2` (`DepWithheldUp`, `DepWithheldClient.reduced`) and in
    `RawWithheld`.
  - A `U:f` family without equations is an opaque symbol today (sound).
    Confirmed (2026-12-06) against the fork compiler (`FamInstEnv`,
    `Tc.Solver.Rewrite`, `Tc.Gen.HsType` Note `[Uninterpreted term
    applications for TcPlugins]`): an equation-less `U:f`
    (`ClosedTypeFamilyTyCon (CTF Nothing)`) never emits a reduction axiom
    in standard compiled Core without plugins. Only an in-scope Given
    equality (`CoVarCo`) or an active plugin (`UnivCo (PluginProv ...)`)
    can rewrite it; when `publishUninterpCompiledTable` or
    `uninterpEquationTables` publishes checked equations onto `U:f`, it
    replaces `CTF Nothing` with a normal `CTF (Just ax)` family. Treating
    equation-less `U:f` as an opaque symbol is therefore exact for
    plugin-free Core.
  - `trTransCo` / `bridgeCastTy` cast middles (importer-side kernel forms
    done, 2026-12-06). `bridgeCastTy` (`Note [Cast-proof bridging]`) now
    strips nested higher-kinded `TCast` chains via `CoGReflFun`, bridges
    casted `TFam` arguments via `CoFamilyCong`, bridges varying-domain `TPi`
    types via `CoPiD` + `CoPi`, and bridges `ECase`/`ECaseR` via
    `CoCase`/`CoCaseR`; `hasCastTy` also checks arrow/forall matchability
    arguments. Any remaining cast difference outside kernel congruence forms
    fails closed in the kernel. Verified at `-O0` and `-O2`
    (`DepGlobalTermVar.castFamStep`) and in `Raw11g` (`transTCastBridge`,
    `transFamCastBridge`, rejecting `transBadMiddle`).
  - `WfKind` has no `KUnboxed`, so an existential at an unlifted kind
    fails closed. Cover it.
  - Acceptance:
    - an example module for each form, at `-O0` and `-O2`;
    - an accepting check and a rejecting control for each;
    - the census counts go down.
* **11h: the importer checks the program that GHC compiles (importer
  part).**
  - `Tick`: check breakpoint ids as Lint does, then drop the tick.
  - Dead join points: translate and check the right side.
  - Translate the sub-coercions of the reflexive shortcuts for
    `ForAllCo`, `FunCo` and `AppCo`. Check the shape and the dependencies
    of the representational `SubMultProv` arm.
  - Unlifted datatypes: check the result kind. Skip an unlifted datatype
    with a reason until 11i keeps the levity.
  - `Float#` and `Double#` literal alternatives: reject them, as Lint
    does.
  - Each `OK` line names its assumed bindings by default.
  - Acceptance:
    - for each item, an example in which the old and the new paths
      differ;
    - a checked count goes down only by listed rows, each with a reason.
      For example, a binding that checked only because a dead join was
      dropped moves to "skipped".
* **11i: the importer checks the program that GHC compiles (kernel
  part).** These need kernel forms. Write a QUESTION first.
  - Multiplicities: elevated to **Slice 9f** (carry multiplicities in syntax/coercions and verify graded usage in `DHCore.Dep.Linear.*`, matching `CORE.md` and `GHC.Core.Lint`).
  - An injective type translation: keep `ForAllTyFlag`, `FunTyFlag`, and
    `Type` against `Constraint`. Then the reflexive shortcuts compare the
    real endpoints.
  - Levity of unlifted datatypes (with 9e and 11f).
  - The evaluation of the known-tag case, of the scrutinee of an empty
    case, and of a newtype `DEFAULT` case: keep it, or prove each rewrite
    in the kernel.
  - A single-use `let` in a case scrutinee: the importer inlines it today
    to stop a self-host blowup (AGENTS.md, section 8, rule 4). Keep the
    `let` and remove the blowup in the kernel, or prove the inlining in
    the kernel. A blowup is a bug to fix, not a reason to rewrite the
    input.
  - Acceptance: as for 11h.
* **11j: the open rows of the audit (done 2026-12-05).** Of the 46
  rows marked "covered", 35 are confirmed and 11 are not covered. The 11
  rows are in 11c (the coercion judgment has no kinds), 11g (free
  variables in types) and 11d (C.58). The rows with a fork form that
  were not confirmed are now confirmed, except for the gaps that 11g
  lists. The retained argument (X6) is sound in the kernel: Pico's
  `Ty_AppRel` has no restriction on the argument, and the fork's
  restriction is a limit of its index representation. Closed. The
  withheld bodies (X7) are confirmed; see 11g. The text below is the
  original scope.
  - Rows that the audit could not confirm:
    - `trTransCo`;
    - the premises of `K-Exists` and `EPack` against CORE.md;
    - `trFunForAll`, `trFunWitnessCast` and `trRetDomain`;
    - the binder order of a worker against `dataConFullSig`;
    - the lookup of a `U:f` family without equations.
  - A retained argument: the kernel admits more arguments than
    `lintRetainedArgument`. Check that each one is sound, or add the
    premise.
  - An interface unfolding of a body that the fork withholds can reach
    the kernel. Confirm or refute this.
  - Check again the 46 rows that the audit marks "covered". Only 2 were
    checked a second time.
  - Acceptance: each row is confirmed, or it moves to 11a to 11i.

## Cross-module `.ohs` imports

The goal is in `GOALS.md`: a downstream module binds the rows of each `--dep`
`.ohs` artifact in `CheckedEnv`, and does not translate the `.hi` unfoldings
of the upstream modules again. The increments, in the order of the work:

- **Increment 1: pinned imports, format v2.** Done.
- **Increment 2: no `.hi` unfoldings of `--dep` modules.** Done.
- **Increment 3: transparent source-table functions.**
  - **3a.** Done. A source-table function outside a mutually recursive group
    is a transparent row with two context entries (the value and its
    equation). The exporter writes `OhsTransparent`.
  - **3b.** The defining module and a downstream module refer to the value
    slot of a transparent row, and prove reductions with its equation. They
    do not translate the Core definition again at each use. A function whose
    reference component has a member of a mutually recursive group, or a
    function that a declaration of the signature mentions, stays a verified
    row and is copied (the pin rule). Acceptance: no row of
    `DepLinkDown.ohs` has a copy of the body of `plus` in its type or as a
    value; the body occurs only in the coercions of reduction steps, in a
    `CoTrans` chain that starts at the equation slot of `plus`; the checked
    counts of `DepLinkDown`, `DepLinkTop` and the self-host do not go down;
    the mutation count goes down only by rows whose only mutation site was
    a copy of a transparent body (the checkpoint lists them); the `+RTS -s`
    allocation and time of the self-import of `DHCore.Dep.Roles`,
    `DHCore.Dep.Context`, `DHCore.Dep.Ends`, `DHCore.Dep.Syntax` and
    `Data.NatMap.Dependent.Internal` do not regress.
  - **3c.** A group whose member types mention value slots gets a declaration
    with a parameter for each slot. The members of a failed group get their
    types at their own rows. Acceptance: the `--dep` export of
    `importer/examples/DepLinkGroup.hs` checks `halfPlus`, the groups
    `pingV`+`pongV` (types over `plus` of `DepLinkUp`) and `pingH`+`pongH`
    (types over `plus` through the copy of `halfPlus`), and their four
    members, as before 3b (7 bodies). After the failed group
    `pingE`+`pongE`, `afterE` checks.
  - 3a, 3b and 3c go to `main` together.
- **Cascade fault.** Done. If the type of an assumed row does not
  kind-check, the row fails, and its entry gets an inhabited placeholder
  type. A later row that mentions the entry fails, and the other rows are
  checked. Before, every later row failed with "preceding declaration
  failed validation".
- **Increment 4: stale-upstream check.** Done. `dhcore-export` compares the
  exported Ids of each `--dep` module with the rows of its `.ohs` and stops
  if an Id has no row. This also finds a use that GHC inlines before the
  translation. Names only: a body that changed with the same type is not
  found.
- **Increment 6: transparent mutually recursive source-table groups
  (layout L1, done on Named `.ohs` v4).** It removes the group pins of 3b.
  The group row `f1+...+fn` (`GKGroup`, declaration `DKGroup`) and each member
  row (`GKBinding`) become transparent rows: the entries are `g`,
  `g ~ EFix (T_d args) (ECon d 0 rhss)`, then for each member `f_j` and
  `f_j ~ proj_j g`. The rows keep the shape of the source, as `importGroup`
  does: one recursive binding, and members that are projections of it; each
  member keeps its name and its own equation, as each member has its own source
  table in the fork. A reduction of `f_j args` uses the equation of `f_j`,
  unrolls `g` once, steps `proj_j` to field `j` in fixed `1 + n` kernel steps,
  and folds each `proj_k g` back to the slot `f_k` with `CoSym` of the
  equations, so each copy of a body stays in a chain that starts at an equation
  slot. `buildPlainGroup` preserves external `SKGroupTuple` sharing once per
  referenced group per method (AGENTS.md §8 rule 1). The layout needs no kernel,
  `CheckedEnv`, or `Link.hs` change: under Named `.ohs` v4, `SlotEq` consumers
  depend on `GKGroup`'s `eqAbiHash` while `SlotVal`-only consumers prune
  `GKGroup` and remain ABI-compatible across group body edits.
  Not chosen: member rows only, each with the body `proj_j (EFix ...)` (L2),
  because the reason for L1 over L2 is the fold-back, not cost — L2 still needs
  the member equations to fold recursive calls back to `f_k`, so it is not
  simpler, and it binds no shared group value; and a group row without member
  entries (L3), because the member names leave the types and an exported member
  needs a row without an entry. When Slice 11f adds a native recursive group of
  several bindings (thesis 5.13.1, `letrec`), that native form replaces L1's
  encoding. Real Core needs it: the census at -O0 (compiler `3d21de8fc5`) finds
  24 such groups with 89 source-table functions in 9 of the 81 self-host
  modules. `DHCore.Dep.Syntax` has 5 groups (35 functions), `DHCore.Dep.Ends`
  1 group (10), and `DHCore.Dep.Roles` 1 group (8). Under the pin rule, 149 of
  the 390 transparent rows of 3a stay verified rows. The group pins alone keep
  144.
  Acceptance: upstream group `evenN`/`oddN` (`DepLinkEven.hs`) and downstream
  `DepLinkEvenDown.hs` (calling both upstream and local transparent groups)
  check at `-O0` and `-O2` with no copy outside a coercion; rejecting controls
  for false reductions in `RawLocalGroup.hs`, `transparent-group.ohs`,
  `RawOhs --even-control` (over the real `DepLinkEven.ohs` artifact), and
  `TestOhsLink`; Named `.ohs` v4 ABI-stability checks (`SlotEq` vs
  `SlotVal`-only) in `TestOhsLink` and `scripts/check.sh`; `DepLinkGroup` and
  self-host lose no checked case; `+RTS -s` on `DHCore.Dep.Roles`, `Context`,
  `Syntax`, and `Ends` show no blowup.
- **Declarations over slots (Form A).** Done (`Note [Form A declarations over slots]` and `Note [Form A family slot ordering]` in `importer/DHCore/DepImport.hs`, zero `src/DHCore/Dep/` edits, zero `.ohs` v4 wire-format changes).
  - Each datatype, newtype, or type family that mentions top-level value slots (local transparent source-table functions or upstream `--dep` bindings, including lazy-EPS unexported `BUpSlot` rows) abstracts those slots as leading `KTy` parameters in canonical topological order with `(ModuleName, OccName)` tie-breaking, and every use site (`TCon`, `TPro`, `TFam`, `ECon`, `CoCon`, `CoPro`, `CoFamily`, `CoFamilyCong`, `RCoCon`, `RCoNew`, `trCase`, `trCaseR`, class selectors, `trTyBridge`, and nominal `SelTyCon` `+ p` shifts) threads the in-scope slot arguments. `inferSigRoles` computes exact least kernel roles for leading slot arguments in `RCoCon` and `trNewAx`. `orderBindsForSlots` in `prepareImport` topologically orders top-level binding groups so slot functions precede bindings that mention Form A declarations while preserving source order when unconstrained.
  - **Type families over slots.** An unpinned slot kind can depend on
    earlier slots. Parameter and capture kinds can use the whole
    prefix. See "Resume Slice 9" for the order of the checks and the
    open and concrete tests in `DepFormAFamBad.hs`.
  - **Open Point 2 (knots and declarations needing reduction):** Compiler probes confirmed that GHC rejects all 9 function-declaration knot variants (`[GHC-70566]`), so no knot fallback is needed. General `declRoots` are removed from `pinnedSourceDefs` (unpinning all 10 source-table functions of `DHCore.Dep.Typing` with zero lost self-host cases). Only `declCoRoots` (local functions reduced via `D:T:f` casts inside a declaration, `0` across all 81 self-host modules; control `DepFormAPin.hs`) stay pinned as the fast path.
  - **Acceptance:** `DepFormAUp`, `DepFormAValOnly`, `DepFormADown`, `DepFormAPin`, and `DepFormAFamBad` pass at `-O0` and `-O2` in `scripts/check.sh`, together with Named `.ohs` v4 `SlotVal` vs `SlotEq` ABI-stability checks across body edits and `foo`/`bar` reordering, plus zero self-host regressions and `+RTS -s` measurements on `DHCore.Dep.{Roles,Context,Syntax,Ends,Typing}`.
- **Coercion-parameterized declarations (`ECoer` in `MkDecl`, open follow-up to Form A Open Point 2a).** Extend kernel declaration parameter telescopes (`MkDecl`, `MkNewDecl`, `MkFamilyDecl`) with nominal coercion parameters (`ECoer`) so a declaration whose constructors or equations embed a `D:T:f` axiom reduction (such as `NeedsRedOpen` in `DepFormAPin.hs`) can take the transparent row's equation slot as a parameter instead of relying on the `declCoRoots` fast-path pin (which currently has `0` hits across self-host).
- **Increment 5: `--dep` for `dhcore-import-dep`.** Done. It links and
  verifies the upstream artifacts, translates the module against their
  rows, and checks it in one run (`compileWithDeps` and `toUpstreamEnv` in
  `DHCoreHost.GhcExport`, `verifyUpstreamModules` in `DHCoreHost.Link`).
- **Increment 5b: Named `.ohs` v4 and per-item ABI hashing.** Done.
  Format v4 replaces positional signature merging, positional upstream
  de Bruijn layouts, and whole-module MD5 pins with canonical names and
  per-item ABI hashes (`Note [Named .ohs and per-item ABI hashes]` in
  `importer/DHCoreHost/OHS.hs`, `Note [Named .ohs linking and pruning]` and
  `Note [Per-slot virtual base re-indexing]` in `importer/DHCoreHost/Link.hs`):
  - Each declaration carries a canonical `DeclKey` (`DKTyCon`, `DKGroup`,
    `DKSynth`, `DKProxy`) without local signature indices. Each `.ohs`
    stores `ohsDecls :: [OhsDeclEntry]` (`DeclImport` for declarations
    owned by linked `--dep` modules, `DeclDef` for home declarations and
    bundled non-`.ohs` library declarations).
  - Each binding carries a canonical `GlobalKey` (`GKBinding`, `GKGroup`),
    a `valAbiHash` (hashes key, assumed flag, and canonicalized type;
    excludes body), and an optional `eqAbiHash` for `OhsTransparent` rows
    (hashes key and canonicalized type plus body).
  - Each module stores `ohsGlobalImports :: [OhsGlobalImport]` (`GlobalKey`,
    `SlotVal | SlotEq`, expected ABI hash) as a compact virtual base
    `0 .. W - 1`. The exporter (`packOhsModule`) prunes unused upstream
    slots and declarations, so a consumer that uses a transparent binding
    only as a value records `SlotVal` alone and stays ABI-compatible when
    the transparent body changes.
  - On link, `linkOhsModules` resolves declarations and global slots by
    name, deduplicates identical bundled non-`.ohs` declarations across
    diamond branches (rejecting conflicting definitions), recomputes every
    declaration and binding ABI hash from decoded syntax (never trusting
    disk hashes or `ohsKernelChecked`), and re-indexes variables from the
    virtual base into the combined telescope.
  - `DepImport` seeds `stIndex` directly from `ueDeclKeys`, replacing the
    heuristic structural matcher `seedTyFromUpstream`.
  - Acceptance: reordering two same-type upstream bindings, adding an
    unrelated upstream binding or datatype, editing an opaque (`OhsVerified`)
    body of the same type, or editing a transparent body for a `SlotVal`-only
    consumer all link and verify without re-exporting downstream; editing a
    transparent body rejects `SlotEq` consumers with `ABI hash mismatch`;
    bundled non-`.ohs` declarations deduplicate across diamonds and reject
    conflicts; tampered opaque/downstream bodies with `ohsKernelChecked = True`
    still fail kernel verification; `dhcore-check`, `test-ohs-link`,
    `dhcore-comb`, and `test-comb` stay GHC-free.
- **Increment 5c: `-I`/`-i` search-path auto-discovery and standalone closed
  `.ohs` v4 bundling (`--bundle` / `--entry`).** Done.
  - Search-path discovery (`discoverOhsDeps`, `discoverOhsUpstreamRoots`,
    `discoverOhsWith`, `ohsCandidatePaths` in `importer/DHCoreHost/Link.hs`;
    Note `[Search-path .ohs discovery]`): `dhcore-check`, `dhcore-comb`,
    `dhcore-export`, and `dhcore-import-dep` accept repeatable `-I DIR` and
    `-i DIR` flags alongside explicit `--dep FILE.ohs`. Discovery inspects
    `ohsImportModules` with `inspectOhsBytes`, matches both
    `<Mod.Name>.ohs` and `<Mod/Name>.ohs` across all search directories,
    deduplicates against explicit `--dep` files, rejects missing, ambiguous,
    mismatched, or cyclic dependencies, and returns upstreams in topological
    order. In `dhcore-export` and `dhcore-import-dep`, combining `--dep` with
    `-I`/`-i` resolves transitive upstream `.ohs` artifacts automatically.
  - Standalone closed bundling and tree-shaking (`bundleLinkedOhs` in
    `importer/DHCoreHost/Link.hs`; `--bundle OUT.ohs` and repeatable
    `--entry NAME` in `importer/DepCheck.hs`; Note `[Standalone closed .ohs
    bundling and tree-shaking]`): requires zero changes to `.ohs` v4.
    `dhcore-check` verifies every upstream and target binding with the kernel
    first (rejecting `mutate` mode and failing before writing on any check
    error) and emits a closed `.ohs` v4 module (`ohsImportModules = []`,
    `ohsGlobalImports = []`, `DeclDef` only, `ohsKernelChecked = True`). When
    `--entry` is omitted, the bundle contains the full non-skipped linked
    closure. When one or more `--entry` names are given (matching plain
    `ohbName` or qualified `Mod.Name` in the target module and failing on
    unknown or `OhsSkipped` entries), backward de Bruijn reachability keeps
    only reachable bindings (preserving both `SlotVal` and `SlotEq` slots of
    reachable `OhsTransparent` bindings and keeping reachable `OhsAssumed`
    bindings as `OhsAssumed` so `[assumes: ...]` reporting stays intact) and
    closes declarations transitively under `declRefs`.
  - Acceptance: unit tests in `importer/TestOhsLink.hs` and end-to-end
    real-Core checks in `scripts/check.sh` cover `-I`/`-i` chain and
    hierarchical (`<Mod/Name>.ohs` and `<Mod.Name>.ohs`) discovery,
    transitive `--dep` resolution in `dhcore-export` and `dhcore-import-dep`,
    ambiguity and cycle rejection, `--entry` tree-shaking on `DepLinkTop`
    (shrinking 23 -> 6 bindings and 7 -> 4 decls), standalone `dhcore-check`
    and `dhcore-comb --format eval` on the closed bundle with zero flags,
    `[assumes: ...]` preservation on bundled `OpaqueDownstream`, tamper
    rejection on standalone bundles, and GHC-free `ldd` checks.
- **`.ohs` format version cleanup (`ohsVersion = 5`).** Done.
  Renamed `ohsFormatVersion` to `ohsVersion` (and the `OhsModule` record
  field to `ohsFileVersion`), bumped `4 -> 5`, documented the GHC
  `hiVersion`-style policy in `Note [OHS format version]` (`.ohs` artifacts
  are internal and re-exportable, so syntax changes bump `ohsVersion` and
  compact wire tags instead of keeping `*Reserved` tombstones), deleted
  `NCoFieldReserved`, `FSFieldReserved`, and `FTagRetReserved`, compacted
  `FlatNode`, `FSlot`, and `FSlotTag`, and extended `TestOhsLink` to verify
  rejection of formats `1`, `3`, and `4` with the re-export message.

## Generic syntax-with-binding retirement (`Desc`)

Eleven modules in `src/DHCore/Dep/` were originally generated by
`scripts/gen-dep.hs` from constructor tables in `scripts/GenDep/`. On compiler
revision `d55a163b67` (which emits all 14 `T:` tables for explicit-equality
retained constructors and supports direct `foreach` case refinement on them),
the generated modules retire in three stages:

- **Stage 1 (`DHCore.Dep.Desc1`, `Untyped`, `EraseThm.RuntimeLemmas`):** Done.
  `DHCore.Dep.Desc1` defines a first-order single-sorted term spine (`Tm1 tag`,
  `Arg1 tag`) with zero arrow-kinded type variables (`0 TyVarTrap`) and proves
  all seven shift, substitution, and parameter-substitution commutation law
  families once generically. `DHCore.Dep.Untyped` and
  `DHCore.Dep.EraseThm.RuntimeLemmas` preserve their exact public datatypes,
  constructors, and exported signatures via view transport, deleting
  `scripts/GenDep/Untyped.hs` and removing the `untyped` and `runtime` targets
  from `scripts/gen-dep.hs`.
- **Stage 2 (`DHCore.Dep.Desc`, `Syntax.Desc`, `Syntax.DescLaws`, `Lemmas`, `Eq`,
  `Fresh`, `Params`, `Force`):** Done.
  `DHCore.Dep.Desc` defines a first-order four-variable-sort term spine
  (`VarSort`, `Tm4 tag`, `Arg4 tag`, `Repl4 tag`) with zero arrow-kinded type
  variables (`0 TyVarTrap`), proving all five shift/substitution commutation
  laws, generic syntactic equality, generic freshness judgments/lemmas/decisions,
  and generic freshness forcing once. `DHCore.Dep.Syntax.Desc` and
  `DHCore.Dep.Syntax.DescLaws` embed the six syntax sorts (`Kind`, `Ty`, `Co`,
  `RCo`, `RArg`, `Expr`) and their lists into `Tm4 SynTag` and prove the
  structural homomorphisms. `Lemmas`, `Eq`, `Fresh`, `Params`, and `Force`
  transport their exported APIs from `Tm4 SynTag` (keeping direct
  `freshFlagK`..`freshFlagEs` source tables bridged via `freshFlagToDesc*` so
  downstream source tables such as `DHCore.Dep.Sig.galtTy` do not mention
  internal descriptor datatypes), deleting `scripts/GenDep/Lemmas.hs`,
  `scripts/GenDep/Fresh.hs`, and `scripts/GenDep/Params.hs`, moving
  `renderScoped` to `scripts/GenDep/Indexed.hs`, and removing the `lemmas`,
  `fresh`, `eq`, and `params` targets from `scripts/gen-dep.hs`.
- **Stage 3 (`DHCore.Dep.Indexed.Syntax`, `Indexed.Desc`, `Indexed.View`,
  `Indexed`, `Indexed.Fixed`, `Indexed.Operations`, `Indexed.Params`,
  `Scoped`, `Params`):** Done.
  `DHCore.Dep.Indexed.Syntax` owns the concrete scope-indexed AST (`Kind`,
  `Ty`, `Co`, `RCo`, `RArg`, `Expr`), `forgetK`..`forgetEs`, and `Image*` so
  `T:forget*` tables stay free of internal descriptor datatypes.
  `DHCore.Dep.Indexed.Desc` defines the scope-indexed four-variable-sort spine
  (`STm4 tag s`, `SArg4 tag s`, `SRepl4 tag s`) and proves elaboration,
  boundary fixed-point/recovery, bounded weakening, bounded substitution, and
  deep forcing once generically (`0 TyVarTrap`). `DHCore.Dep.Indexed.View`
  bridges `Indexed.Syntax` and `STm4 SynTag` using explicit cons lists in
  `toSDesc*` (avoiding `-O1`/`-O2` list-literal `build` fusion across GADT
  casts) and a two-pass structural fold (`fromSDescNode`/`fromDescNode`) for
  100% linear totality. `Indexed`, `Indexed.Fixed`, `Indexed.Operations`,
  `Indexed.Params`, `Scoped`, and `Params.indexedBounded*` transport their
  public APIs through `STm4` (with `Operations` withholding `shift*` source
  tables so `Indexed.Context` stays free of descriptor types), deleting
  `scripts/GenDep/Indexed.hs`, `scripts/GenDep/Syntax.hs`, and
  `scripts/gen-dep.hs` (zero generated modules left in the repository).

## Slice 12: Substructural Hilbert certificates, BLC, and flat DAG LF reflection

**Status: Track 1 done; Slice 12b (flat DAG LF + machine-checked Core reflection) done; Slice 12a (kernel System T compiler + adequacy) done.**

Track 1 (`DHCore.Dep.Hilbert.{Syntax,Bracket,Detachment,BetaSyntax,LinearBasis,SystemT,CertSyntax,Cert,LFSyntax,LF,SubstructuralSyntax,Substructural}`, `DHCore.Dep.Comb.{BLCSyntax,BLC}`, `importer/DHCoreHost/BLC.hs`, `importer/DepComb.hs`) mechanizes the 4-corner substructural square (`ζ` = `BCI`, `κ` = `BCK`, Rosser `ρ` = `BCIW` / `{I, J}`, default Barker `ι` = `BCIWK` / `{S, K}`), WHNF-preserving eta-free bracket abstraction (`B f I`), Robinson unification and Hindley–Meredith Condensed Detachment, Gödel System T hereditary normalization and embeddings, verified Tromp BLC (`25`-bit `Y_Tromp` + proved-sound `optLamIter`/`hoistDup`), flat-step propositional Hilbert/CD certificates, compact LF/$\lambda\Pi$-modulo checkers, and the GHC-free `dhcore-comb --cert=...` selector (keeping Barker `ι` as the default, with orthogonal `--cert=auto-tier` / `--cert=auto-size`).

### Slice 12b: Flat DAG Edinburgh LF + machine-checked reflection into `DHCore.Dep.Typing` (DONE)

Implemented in two clean layers (`DHCore.Dep.Hilbert.{LFDagSyntax,LFDag,LFReflectSyntax,LFReflectSig,LFReflectInj,LFReflectBase,LFReflectMeta,LFReflect}`, `importer/DHCoreHost/LFDagExport.hs`, `importer/DepComb.hs`):

* **Layer 1 (logic-agnostic flat DAG LF):** `LFDagSyntax` defines the ~80-line total checker `checkLFDag` with O(1) `DRef` fast path and single-pass worklist equality (`eqDagTasks`), plus an O(log n) bijective-base-2 prefix bit codec (`encodeLFDagBits`/`decodeLFDagBits`). `LFDag` proves `checkLFDagToLF` (soundness into declarative `HasLFType` for any `LFSig`) and `lfDagBitsRoundTrip`.
* **Layer 2 (Dependent Core reflection):** `LFReflect` encodes `DHCore.Dep.Syntax`, `DHCore.Dep.Typing`, and all pure relational meta-operations as a first-order LF signature `coreSig sig`, proves linear single-pass reflection `reflectLFDag :: checkLFDag (coreSig sig) dag (encodeJudgment j) :~: True -> ValidCoreJudgment sig j` (with corollaries `reflectLFDagHasType`, `reflectLFDagHasKind`, `reflectLFDagCoHas`, `reflectLFDagRCoHas`), and exports real `.ohs` derivations via GHC-free `DHCoreHost.LFDagExport` wired into `dhcore-comb --cert=lf` (10/10 `DepTag.ohs` bindings + 7/7 non-`CoStep` `DepLinkUp.ohs` bindings verified live with bit round-trip, `checkLFDag`, `reflectLFDagHasType`, and negative tamper rejection).
* **Design note (Core-to-Hilbert export dropped):** Propositional `Cert.hs` stays intact for Hilbert/Condensed Detachment proofs; full Dependent Core proofs use flat DAG LF (`--cert=lf`) rather than MM0/Hilbert export (see `Note [Flat DAG LF vs MM0]` in `DHCore.Dep.Hilbert.LFDagSyntax`).
* **Strict follow-up extension:** Extending `coreSig` and `LFDagExport` with `CoStep` and full expression-level `shiftE`/`freshFlagE` (for `EFix` inside type-level terms, such as `DepLinkUp.appendV` and `plusZeroR`).

### Slice 12c: the substructural tiers and `DHCore.Dep.Linear`

**Complete for opaque chains with one immediate predecessor per caller.**

The classified binder has an allowed saturated
grade exactly when its occurrence count satisfies `BinderOk`. The table
covers zero, one and repeated uses. It excludes bottom and symbolic
multiplicities. `DHCore.Dep.Linear.LambdaStep` proves preservation of
typing and a usage bound through open beta steps and Many lets in
the ordinary One and Many lambda fragment.

The checker closes a chain of workers, verifies the typed let steps,
and checks the erased entry against the verified program. Each caller
can refer to one earlier worker. Its saturated calls must use distinct
original One arguments for the worker's One parameters. The checker
recomputes the canonical group bytes and links. For each caller it
checks that the abstracted slot is the original slot for the immediate
predecessor. `MixedLet` relates source substitution to lazy application
of the decoded groups. The checker verifies that the substituted source
agrees with the entry from typed let replay. The weak-head simulation
covers these checked applications before optimization. The four-tier
example exercises `ζ`, `κ`, `ρ` and `ι`, including repeated calls.

The proof starts with a finite source reduction. It preserves arrival
at a lambda or selection of the same variable. Reverse simulation,
multiple predecessors per caller and dynamic links remain open.

### Slice 12a: Certified `LogicalHasType -> SystemT` compiler

**Status: Kernel compiler, recognizers, adequacy, and tests done (`DHCore.Dep.Hilbert.SystemTCompile{Syntax,Core,}`, `test/DepSystemTCompile.hs`, `test/DepStatic.hs`); wired into `dhcore-comb --cert=system-t`.**

* **Explicit two-layer fragment characterization (`DHCore.Dep.Hilbert.SystemTCompile`):**
  * **Layer 1 (`SystemTFragment` / `compileSystemT`):** Strictly `EFix`-free fragment over `LogicalHasType sig ctx L0 e ty` and `LogicalWfSig sig`, supporting `Void`, `Unit`, `Bool`, `Ordering`, Peano `Nat`, `TMatchability`, erased-slot GADTs (`EqNat`), acyclic single-field wrappers (`Tag`, `AgeBox`), acyclic monomorphic newtypes (`Age`, `TagW`), `ELet`, `ELam`/`ELamR`, `ECase`/`ECaseR`, `ECaseMatch`, `ETLam`/`ETApp` over index kinds, and nominal/representational casts.
  * **Layer 2 (`SystemTExtFragment` / `compileSystemTExt`):** Additive extension over `HasType` that still requires `LogicalWfSig sig` and adds structurally primitive-recursive `Nat` eliminators (`STF_PrimRecNat`, `STF_PrimRecNatLamR`, `STF_PrimRecRNat`, covering `double`, `DepPlus.plus`, nested `mul`, and retained `DepTag.deep`), with `embedLayer1ToExt` embedding every Layer 1 derivation into Layer 2.
* **Two mandatory soundness guards:**
  * **Guard #1 (`SDWrap` acyclicity):** `SysTSigOk` proves that every `SDWrap` field satisfies `DeclBoundTy d f` and `DeclBoundSkel d (skel0 sig rt f)` (`d' < d` strictly) alongside `LogicalWfSig sig`, rejecting self-recursive (`data Loop = MkLoop Loop`) and mutually cyclic wrappers.
  * **Guard #2 (`STF_PrimRec*Nat` strictness):** Layer 2 enforces `LogicalWfSig sig` (rejecting negative datatypes and `Omega` without `Y_Tromp`) and assigns the fixpoint binder mode `VMForbidden` in the zero branch and `VMRecResult` in the step branch (accessible solely as `EApp (EVar (Succ (Succ mIdx))) (EVar mIdx)` via `STF_RecCall`).
* **Fuel-free Tait normalization, runtime adequacy, and verified lowering (`DHCore.Dep.Hilbert.SystemTCompileCore`, `SystemTCompile`):**
  * Wrapper-free binary Tait reducibility (`TRel`) proves fuel-free operational strong normalization `sysTNormalizes :: HasSysT e TNat -> HaltsNat e` and verified `K`/`eta`-optimized open bracket abstraction (`absTO`, `tRelAbsTO`, `drop2ZTO`, `recStepOptTO`).
  * Strictly positive `RAdeq` relates compiled System T terms to erased `RTerm` evaluation (`RStepsTo`), yielding `compiledHaltsNat` and verified end-to-end lowering through Scott lambda (`compileSystemTToLam`), MicroHs (`compileSystemTToMhs`), `{S, K}` (`compileSystemTToSK`), and Barker Iota (`compileSystemTToIota`, `compileSystemTExtToIota`).
  * Total fail-closed recognizers (`recognizeLogicalSystemT`, `recognizeClosedSystemT`, `recognizeClosedSystemTExt`) reject `Omega` (negative newtype and negative datatype), `efixInhabitsVoid`, Guard #1 cyclic wrappers, non-`Nat` `EFix`, all 5 Guard #2 violations, `L1` polymorphism, multi-field ADTs, and literals (`test/DepSystemTCompile.hs`, 24 tests; `test/DepStatic.hs`).

## Slice 13: Substitution structure, open-term normalization and realizability

**Status: in progress on branch `team/cwf-realizability`.**

This slice adds three things that a category with families (CwF) and a
realizability model need, and that the kernel does not have: weakenings
and substitutions between any two contexts, with identity and
composition; normalization of open terms; and a realizability model over
our own combinators. The templates are Agda and Lean developments:

* logrel-mltt (Abel, Öhman and Vezzosi, POPL 2018): the weakening type
  `Wk` (`id`, `step`, `lift`) with composition, the Kripke clause for Π
  over one weakening, and the substitution judgment `Δ ⊢ˢ σ ∷ Γ`;
* graded-type-theory (Abel, Danielsson and Eriksson): erasure soundness
  and the conditions under which it holds;
* Miquel, "Implicative algebras" (MSCS 2020), and the PCA and tripos
  developments of paperlib, EffectiveTopos and lean-rz: the realizability
  route from a combinatory algebra.

Rules for the whole slice:

* Add new modules. Do not edit `Syntax.hs`, `Typing.hs`, `Weaken.hs`,
  `Subst.hs`, `Desc.hs` or the importer: Slice 9c owns `Syntax.hs`, and
  Merge #25b adds cases to the weakening and substitution proofs. An
  export added to an existing module is allowed when a new module needs
  it.
* Each new module has `-Werror=incomplete-patterns`, is formatted, is
  imported by a test module, and keeps the totality reporter at 0
  unknown, 0 partial and 0 assumed. No `TRUSTED` or `TERMINATING`
  declarations.
* A design note (a `Note [...]` block with the planned signatures) comes
  before the code of each sub-slice from 13b-1 on. The signatures below
  are the acceptance targets; the design note can refine their indices.

### Slice 13a: small theorems (no design change)

1. **Models that separate the tiers** (new
   `DHCore.Dep.Hilbert.FiniteModels`). A model shows that a formula has no
   closed derivation: every axiom holds, modus ponens keeps truth, and the
   formula fails. The axiom constructors bind their formulas erased, so
   truth tables do not work: a table proof must inspect the value of an
   erased formula. The models are resource semantics instead. A formula
   denotes a type indexed by a stage (a retained `Nat`), through a closed
   type family; an implication combines stages with `plus` or `max`. The
   axiom proofs then inspect only stages. Acceptance, each `... -> Void`
   for the closed calculus (`g = []`):
   * `noBCIDerivK`, `noBCIDerivW` (`plus`, exact atoms);
   * `noBCKDerivW` (`plus`, monotone closure);
   * `noBCIWDerivK` (`max`, exact atoms);
   * `noPeirceSK` (`max`, monotone closure: the Kripke chain).

   The four tiers are `HilbertBCI`, `HilbertBCK`, `HilbertBCIW` and
   `HilbertSK` in `DHCore.Dep.Hilbert.Bracket`. References: Urquhart
   (semilattice semantics), Došen (monoid models), Kripke (1965).
2. **`K ≢ S`** (new `DHCore.Dep.Comb.Nontrivial`):
   `combNoStep :: CombStep (CComb op) y -> Void` and
   `combKNotConvS :: CombConv (CComb CK) (CComb CS) -> Void`, from
   `combChurchRosser`.
3. **Confluence of open System T** (new
   `DHCore.Dep.Hilbert.SystemTConfluence`):
   `fullTOpenLocalConfl :: LocalConfluent FullTOpenStep`, then confluence
   on strongly normalizing terms through `newmanAcc` (dependent-math) and
   `SNTOpen`, and for well-typed open terms
   (`fullTOpenTypedConfluent`, through `openSysTStronglyNormalizes`).
4. **Girard's paradox** (new `DHCore.Dep.Logical.Girard`). It documents
   why the logical fragment is stratified. Status: `girardCore` proves the
   core of Hurkens' argument (as in mathlib's `Counterexample.girard`):
   no `tau :: Set (Set u) -> u` and `sigma :: u -> Set (Set u)` satisfy
   the Girard law (stated with `Iff`, which is weaker than equality). The
   instance with `pi`, `lam`, `app` and `beta` is missing: `app` has a
   `foreach` type, and a `foreach` inside the argument kind of a family is
   not supported yet (GHC-43582, `repros/RetainedQuantInFamilyArg.hs`).
   Add the instance when the fork supports that position.
5. **Binder order for Slice 9c.** See "Resume Slice 9" for the
   scope of each leading slot and each capture.
6. **Stale instructions**: remove the references to the retired
   generator from `HANDOFF.md`, record that `--cert=system-t` is wired
   (Slice 12a), and add Priority #4 to this plan.

### Slice 13b: weakenings, open-term normalization and substitutions in the logical fragment

1. **13b-1 Weakenings** (new `DHCore.Dep.Logical.Wk`).
   `data Wk = WkId | WkStep Wk | WkLift Wk` and `compWk :: Wk -> Wk -> Wk`.
   The action on syntax is defined with the existing shift operations at
   a cutoff (`WkLift` raises the cutoff, `WkStep` shifts at it), so the
   existing shift laws give the laws `wkId` and `wkComp`. A typed relation
   `WkOk` relates a weakening to two logical contexts. Acceptance: the
   laws, and weakening of `LogicalHasType` (and the logical judgments it
   uses) along `WkOk`. Status: `Wk`, `compWk`, the action and `WkOk` are
   in `DHCore.Dep.Logical.Wk`. `WkOk` (logrel-mltt `_∷_⊆_`) is the public
   relation; an internal `WkChain` (a chain of `Insert`s) carries the
   typed theorems, each a fold of a single-insert lemma. The single-insert
   layer for the five logical judgments is done
   (`DHCore.Dep.Logical.Weaken`). The laws (`wkShift*`, `wkComp*` for
   each sort), `compWkOk`, `WkChain` with `wkOkChain`, and the folds of
   13 judgments along a chain (`DHCore.Dep.Logical.WkTyping`) are done.
2. **13b-2 Totality probe** (before the proofs of 13b-1; it needs only
   the `WkOk` declaration and the syntax action). A
   standalone module with a context-indexed reducibility predicate whose
   arrow clause quantifies over `WkOk`, in the form that 13b-3 needs.
   Next to it, a negative control: a non-positive variant that the
   checker must reject. Acceptance: the checker accepts the probe with 0
   unknown, 0 partial and 0 assumed, and rejects the control. A wrong
   verdict or a hang is a COMPILER finding with a repro in `repros/`.
   Status: done (`DHCore.Dep.Logical.KripkeProbe`, control
   `repros/KripkeNonPositive/`). The checker accepts the shape. It does
   not track higher-order descent through a wrapper field or a callback
   (`repros/KripkeHoDescentNotTracked.hs`), so the probe has no deep map
   over the predicate environment; the closed NbE has none either.
3. **13b-3 Open-term normalization** (new modules under
   `DHCore.Dep.Logical`). A Kripke logical relation over `Wk`, with
   neutral terms, reflection and reification, and a fundamental theorem
   for open logical contexts. Acceptance: every term with a
   `LogicalHasType` derivation in a well-formed logical context reduces
   to a value or to a neutral term. First restrictions: contexts without
   type variables of kind `KType` (`skel0` gives them no skeleton of their
   own), and contexts without coercion variables (`NoCoer`). The second is
   the thesis's own restriction (Lemma C.74, consistency, and Theorem
   C.78, progress: "We restrict Γ not to have any coercion variables
   bound. Otherwise, a coercion assumption might relate, say, Int and
   Bool"). A cast by such a variable can be stuck and not neutral, and
   the open proof uses `progressOpen` (C.78) where the closed proof uses
   `progress`. The extensions (a neutral skeleton or candidates for type
   variables; neutral forms for casts that a coercion variable blocks)
   are follow-ups. Status: list A (the commutation of the
   weakening action with each constructor that the logical rules use) is
   done in `DHCore.Dep.Logical.WkCommute`, and list B in
   `DHCore.Dep.Logical.WkInst`. The design is `Note [Slice 13b-3 design]`
   in `DHCore.Dep.Logical.KripkeProbe`: a "reduces to a neutral term"
   constructor in each predicate, reification to weak head normal form,
   and Kripke fields over extensions (`WkExt`: a weakening with steps
   only, no lifts) into contexts with `LogicalWfCtx` and no type
   variables of kind `KType`. Extensions are enough because reification
   stops at weak head normal form, so no proof weakens the target below
   one of its binders. The first proofs of step (b), monotonicity along
   `WkExt` and the Kripke field of the lambda case, confirm this. It goes in five steps: (a) the
   operational layer (neutral terms, the lemma that a neutral term does
   not step, the folds along a weakening chain); (b) the relation,
   monotonicity and the eliminators; (c) reflection and reification;
   (d) the commutation of weakening with the list action of 13b-4 (list
   D: a fold along `WkExt` of the head-insert laws of
   `DHCore.Dep.Logical.SubActionWk`, for the sorts `Expr`, `Ty`, `Kind`
   and `Entry`, about 120 lines) and semantic substitutions; (e) the fundamental theorem and
   `logicalWhnf`. The estimate is about 6,500 lines. Matti approved the
   whole of 13b-3 on 2026-12-09, in parallel with Slice 14. Until 13b-4b
   lands, `logicalWhnf` takes the identity equations for the term and its
   type as hypotheses, and `IdFixes g` (as `idSub` takes `IdFixes`).
   Steps (d) and (e) need the constructor commutations of the list
   action at a general target length (`DHCore.Dep.Logical.SubActionCon`
   and `SubActionAlt`). Steps (a), (b) and (c) are done
   (`DHCore.Dep.Logical.Neutral` and the modules `Open.Steps`,
   `Open.Relation`, `Open.Mono` and `Open.Elim`). Step (d) is done
   (`Open.SemSub`): list D is stated on the plain weakening `Wk`, where
   the action of a world on a substitution is postcomposition, because a
   function that matches on the `WkExt` witness does not reduce in a
   type (`repros/PromotedGadtFunction.hs`). A semantic substitution
   keeps the level-0 kinding of each `ERet` and `ETypeR` hit, because
   the weakening of the hit needs it; the lambda rule of `LTyLamR`
   supplies it. Step (e) goes in commits by judgment group: shared
   lemmas, leaves, term binders, type binders, coercions, data, then
   `fundamentalO`, `logicalWhnf` and its instance at the empty context,
   which needs no hypotheses. The case lemmas take the induction
   hypothesis as a function; a probe showed that the totality checker
   accepts this shape through the alternatives and slots judgments.
   Proofs at the empty context that only pass `[]` to general helpers
   are generalized in place, not copied. Follow-up after (e): derive
   the closed fundamental theorem of `NbE` from `fundamentalO` at the
   empty context, so that one fundamental theorem remains. `logicalWhnf`, the
   forcing functions and reification take `NoCoer g` as a premise, next
   to `IdWf`: a context that binds coercion variables is outside the
   theorem, as in the thesis.
4. **13b-4 Substitutions between contexts**. A judgment
   `SubOk sig d s g` (logrel-mltt `Δ ⊢ˢ σ ∷ Γ`: the head is typed under
   the whole tail), identity and composition, and the substitution
   theorem for `LogicalHasType`. The untyped action is the iterated
   single substitution of `CloseSub` (one action per sort), with the
   target length as a parameter; its laws come by induction on the list
   from the single-variable laws. A generic parallel action over
   `DHCore.Dep.Desc` was considered: on current estimates it adds as many
   lines as it removes (600 to 900 added; about 455 removed in `NbE.hs`
   and about 270 constructor commutations in 13b-3), and `Entry` and
   `Arg` are not in `Desc`. Revisit it if the commutation of weakening
   with closing in 13b-3 grows well past 150 lines. Status: the
   single-variable layer is done (`DHCore.Dep.Logical.SubstTyping`). The
   list level is done: the list action (`DHCore.Dep.Logical.SubAction`),
   `SubOk` with the list substitution theorem (`DHCore.Dep.Logical.Subst`),
   and composition (`DHCore.Dep.Logical.SubstCompose`).
   `CloseSub` (`DHCore.Dep.Logical.NbE`) is the instance with an empty
   target context for the kernel and kind-level judgments. It is not the
   instance for `LogicalHasType`: its term replacements carry a kernel
   `HasType`, and `logicalToHasType` has no inverse. So the substitution
   theorem for `LogicalHasType` takes the logical typing of each term
   replacement as a separate premise. At an open target the list action
   takes the target length, and its nil case shifts by it; at length 0
   it has the equations of `closeEAt`. Then a trial: rebuild the `close*` helpers on
   `SubOk`. Adopt the trial only if it removes more lines than it adds.
   Record the count either way. The identity law is not untyped: the
   kernel shares indices between sorts, and the identity replacement for
   a type or term entry is a variable only in its own sort (a coercion
   variable at a term index becomes `CoRefl unitBody`). Thus `idSub`
   takes a retained hypothesis `IdFixes g` (the identity law on the
   entries of `g`), checked by `Refl` for concrete contexts. Status:
   done (`DHCore.Dep.Logical.SubstId`, `DHCore.Dep.Logical.SubstIdList`),
   with the weakening commutation of the list action
   (`DHCore.Dep.Logical.SubActionWk`). The context premise of `idSub` is
   `IdWf`, not `LogicalWfCtx`: `IdWf` asks for term entries kinded at
   level 0 and has no size entries. `LogicalWfCtx` does not imply it,
   because a kinding at level 1 cannot be lowered to level 0.
   **13b-4b** derives identity substitution for typed syntax from a sort
   check on variable occurrences. The generic law works at a cutoff
   over a context prefix. `LocalScope g` uses one index space and cannot
   supply the required sorts. Use the existing replacement slots and
   the syntax descriptions in `DHCore.Dep.Desc`. The logical judgments
   embed into the kernel judgments.

   `DHCore.Dep.Logical.SortedKernel` proves sortedness of the
   subjects of `HasKind`, `WfKind`, `HasType`, `KCoHas`, `RCoHas`,
   `CoHas` and the coercion argument lists. It also proves sortedness of
   the type returned by `HasType`. These folds take `SortedCtx g`. They
   extend the sorted context with the checked types or kinds of new
   binders. A binder type is sorted from cutoff 1 when substitution
   replaces variable 0 with a sorted replacement.

   `RCoHas` obtains sorted phantom arguments from the kinded constructor
   applications at both endpoints. `CoHas` uses both typing premises of
   `CStep`, the application typing premise of `CCall`, the checked
   cases of `CCase` and `CCaseR`, and the slots of `CFieldR`. The
   existing 11c premises suffice for this result.

   `kernelSorted` supplies the logical folds without a coercion
   hypothesis. `sortedLogicalWfCtx` derives a sorted context from
   `LogicalWfCtx`. `logicalWhnfSorted` uses that context to discharge
   `IdFixes` and both identity equations in `logicalWhnf`. The
   sortedness result does not establish proposition regularity (C.44).
   `IdFixes` still uses the context shape given by `LogicalWfCtx`, which
   excludes size entries, and `idSubSorted` still uses `IdWf`.

   The composition law for 14e still needs the `Expr` and `RArg` cases.
   The `Kind` and `Ty` cases are done.
5. **13b-5 Erasure soundness** (after 13b-3). The theorem after
   graded-type-theory's `soundness-ℕ`: erasing the irrelevant parts of a
   closed term of a first-order type does not change its value. Its
   conditions follow graded-type-theory's list. Then call Pass C1
   (`eraseProofCase`) with open termination witnesses. First-order types
   are read on type skeletons. A datatype that is positive only through
   another datatype (nested positivity, for example a rose tree through a
   list) is not first-order here; it is a strict extension.

### Slice 13c: realizability over our combinators

1. **13c-1 The term model** (new `DHCore.Dep.Comb.Algebra`). A record of
   a combinatory algebra with its own equivalence relation (the K and S
   laws hold up to `CombConv`, not up to `:~:`), and the instance for
   combinator terms. Non-triviality comes from Slice 13a item 2. The
   record is local, because the category classes of dependent-math let
   composition ignore the equivalence on arrows.
2. **13c-2 Realizability and adequacy** (new
   `DHCore.Dep.Comb.Realizability`). Predicates on combinator terms that
   are closed under `CombConv`, the implicative arrow (`r` realizes
   `A → B` when `r · a` realizes `B` for each `a` that realizes `A`), and a
   fundamental theorem from `HasSysT`. The realizers of System T's
   constants are parameters (a record with the K, S and recursor laws up
   to `CombConv`), with one instance in the MicroHs basis and one in the
   `{S, K}` basis. Acceptance: the `{S, K}` image of the compiled System T
   program of a `CompiledSysT` realizes its type, at every type. Also:
   each `FullTStep` maps to a `CombConv` of the images. `RedSN` itself is
   not an instance, because it is not closed under backward conversion.
   **13c-2b**: the literal output of `compileSystemTToSK` is the
   isZero probe over the lambda translation `eraseTTermToLam` (Scott
   numerals, type `TNat` only), so it is not convertible to that image.
   Instead: an `IsSysTAlgebra` instance whose constants are the compiled
   lambda constants (`lowerToSK (compileOpt (eraseTTermToLam TK))`, and
   so on), and a bridge from `lowerToSK (compileOpt (eraseTTermToLam t))`
   to the image of `t` over that instance, up to `CombConv`. Status:
   done. The compiled constants are the MicroHs realizers by equality,
   so the instance is `skSysT`; `compileOpt` commutes with application up
   to `CombConv` after lowering (`improveTSoundSK`); `compiledBridge` and
   `compiledLamRealizes` hold at every type, with no reduction under a
   binder.
3. **13c-3 Soundness of the logical fragment**. Acceptance: each closed
   `LogicalHasType` derivation that the System T compiler accepts has a
   realizer. Status: done (`logicalRealizes`, the composition of
   `compileSystemT` and `compiledRealizes`).

The topos as a category (assemblies, then the tripos-to-topos
construction) is not part of this slice. Slice 14 takes it.

### Slice 13d: substitutions in the main kernel (after Merge #25b)

A measurement trial first: `Wk` and `SubOk` for kinds only, and a count
of the lines that `Weaken.hs`, `Subst.hs` and `AppendixC/VecSubst.hs`
could drop. The decision follows as a QUESTION.

## Slice 14: from our combinators to a topos, and the local library

**Status: in progress on branch `team/cwf-realizability`. 14a and 14b
are done. 14i slices 0 to 8 are done. 14c is at the probe stage: its
datatypes must be strictly positive under the fork's totality checker,
and that constrains the design (see 14c).**

Matti started this slice on 2026-12-09, after Slice 13c. It connects
three parts that exist: the substitution structure of Slice 13b, the
combinator term model and the realizability of Slice 13c, and the
category theory of dependent-math (categories, limits, adjunctions,
Cartesian closed categories, subobject classifiers, elementary topoi).
The goal is a realizability topos over our own combinators, with the
logical fragment of the kernel interpreted in it as a morphism of
models. dependent-math has no slice categories, no locally Cartesian
closed categories (LCCC), no PCAs and no assemblies. This slice adds
them.

Primary sources:

* Petrowitsch, "Homotopy Type Theory as the Internal Language of
  Elementary ∞-Toposes", arXiv:2612.10708. A model of a type theory is a
  representable map (Nguyen and Uemura), "an ∞-categorical version of a
  natural model or of a category with families". A model is democratic
  when each context is an iterated extension of the empty context, and
  the syntax is the initial model. The main theorem is about HoTT
  (intensional identity, univalence), so it does not apply to the kernel
  directly. We use its notion of a model.
* Apol and Petrowitsch, "Elementary ∞-toposes from type theory",
  arXiv:2512.18891: a model of HoTT with enough univalent universes
  presents an elementary ∞-topos, through Joyal's tribes (a category
  with a class of fibrations that contains every isomorphism; for a
  model, the maps isomorphic to composites of context projections). There is one subobject classifier for each universe; a
  single one needs propositional resizing. Maruyama, "Homotopy Type
  Theory and Elementary ∞-Toposes: Proof of the Internal Language
  Conjecture", arXiv:2612.00624, proves the equivalence with universes
  as a property of a model, where Petrowitsch takes a universe hierarchy
  as structure; by Petrowitsch's comparison, neither theorem follows
  from the other. None of the three is mechanized. The kernel is
  set-level and has no function extensionality, so these results are
  context. After 13b, the structure to compare with is the 1-categorical
  form of a tribe (Joyal's clan; the π-clans of HoTTLean).
* Clairambault and Dybjer, "The biequivalence of locally cartesian closed
  categories and Martin-Löf type theories" (TLCA 2011, MSCS 2014,
  arXiv:1112.3456). Democratic CwFs with Σ, Π and extensional identity
  are biequivalent to LCCCs. Without Π, they are biequivalent to
  categories with finite limits. This corrects Seely (1984), whose proof
  interprets substitution as pullback without a coherence step.
* Longley, PhD thesis (Edinburgh, 1995): applicative morphisms between
  PCAs, and the functors between categories of assemblies that they
  induce. Johnstone, "Geometric morphisms of realizability toposes"
  (TAC 28, 2013), and Faber and van Oosten, "More on geometric morphisms
  between realizability toposes" (TAC 29, 2014, arXiv:1408.3984), refine
  the relation to geometric morphisms.
* van Oosten, "Realizability: an introduction to its categorical side"
  (2008): assemblies, modest sets, triposes and realizability toposes.
* Lean templates: paperlib (`PartialCombinatoryAlgebra`,
  `PartialCombinatoryAlgebra.ofCombinatoryAlgebra`,
  `Realizability.Assembly`, `Tripos.effectiveTopos`), the EffectiveTopos
  repository (the exact completion of assemblies), and HoTTLean
  (`NaturalModel.Universe`).

Rules for the whole slice:

* General definitions go into the local library `dhcore-lib` (14a).
  Instances for the syntax of the kernel (the combinator term model, the
  logical fragment) stay in `src/DHCore`. A library module never imports
  a `DHCore` module.
* The module rules of Slice 13 apply: new modules,
  `-Werror=incomplete-patterns`, formatted, imported by a test module,
  totality 0 unknown, 0 partial and 0 assumed, no `TRUSTED` or
  `TERMINATING` declarations.
* A design note comes before the code of each sub-slice. 14c and 14d
  start with a spike of one build. The spike decides whether the
  structure fits the `Category` class of dependent-math (type-level
  `IdMor` and `CompMor`, morphism equivalence `MorEq`; composition is
  not required to respect `MorEq`). If it does not fit, the design note
  records a local law record instead, as `IsCombinatoryAlgebra` did in
  13c-1, and `NOTES.md` records the deviation.
* No function extensionality and no quotient types. Neither Haskell nor
  the fork has them, and the totality rule forbids postulates. Each
  category in `dhcore-lib` is setoid-enriched: equality of morphisms is
  an explicit relation (`MorEq`), and composition respects it (the law
  `∘-resp-≈` of agda-categories; the local law record adds it, because
  the `Category` class of dependent-math does not have it). A quotient
  is an equivalence relation carried as data. Such a relation is
  proof-relevant (a pseudo-equivalence relation), so the completion that
  this rule builds is the ex/lex completion (see 14f). The syntax of the kernel
  needs neither, because substitutions are data. Lean templates that use
  `funext` or `Quot` (EffectiveTopos, paperlib) guide the structure
  only. Prior art: Hofmann, "Extensional concepts in intensional type
  theory" (PhD thesis, Edinburgh, 1995); Altenkirch, "Extensional
  equality in intensional type theory" (LICS 1999). Matti approved this
  rule on 2026-12-09. Slice 15 can relax it for the logical fragment,
  but only after the kernel proves its funext rule consistent.

### Slice 14a: the local library `dhcore-lib`

A local counterpart of dependent-math in this repository. It is there
for speed: a change to it goes into the same commit as the kernel change
that needs it, with no release of dependent-libraries. Later it can be
released to the dependent Hackage overlay, or its modules can move into
dependent-math.

**Finite equality-constrained tree automata.**
`Data.Automata.ECTA.Dependent` builds empty languages, transitions,
unions and intersections. Each transition checks its label and the
ordered child languages. A path starts at the transition root and
uses zero-based child indices. An equality requires both paths to
reach the same tree. Two absent paths do not satisfy the equality.
Use `equalClass` to compare each path in a class with the first path.
A class with fewer than two distinct paths adds no obligation.
An explicit `EqualPaths p p` still requires that `p` exist.

`Accepts` describes runs independently of enumeration. For a union
a run chooses a side. For an intersection it carries both runs on
the same input tree. `enumerate` constructs a finite list together
with a run for each entry, a position for each accepted tree and
evidence that the list contains no duplicates. `terms` returns the
list. This proof covers finite acyclic expressions with natural
number labels. It does not specify output order or cost.

* Layout: `dhcore-lib/dhcore-lib.cabal`, `dhcore-lib/src/`, and a
  `cabal.project` at the root that lists `dhcore-lib` and the sibling
  packages `dependent-base` and `dependent-math`. Module names follow
  dependent-math (`Data.<Topic>.Dependent`), so that a module can move
  upstream with no rename.
* The scripts put `dhcore-lib/src` on the search path (variable
  `DHCORE_LIB`), as they do for `DEPENDENT_MATH`. The totality reporter
  also reads `dhcore-lib/src`. The fast gate checks that no library
  module imports a `DHCore` module, and that `exposed-modules` lists
  exactly the modules under `dhcore-lib/src`.
* First module: `Data.Algebra.Combinatory.Dependent`, with the law
  record `IsCombinatoryAlgebra` from `DHCore.Dep.Comb.Algebra`. The
  kernel module re-exports it and keeps the term model instance.
* `Note [Upstreaming to dependent-math]` (in the first module) lists
  what we expect to move upstream.
* Acceptance: the fast gate passes, the totality reporter counts the
  library with 0 unknown, 0 partial and 0 assumed, and
  `cabal build dhcore-lib` with the fork compiler passes. Status: done
  (`3de7524`).

### Slice 14b: PCAs and applicative morphisms

1. A total combinatory algebra is a PCA. All our instances are total,
   so the library uses `IsCombinatoryAlgebra`. A partial version comes
   only when an instance needs it.
2. Applicative morphisms (Longley) in the library: a total relation
   from the carrier of `A` to the carrier of `B`, closed under the two
   equivalences, with a tracker `r` in `B` such that `r · b · b'` is
   related to `a · a'` when `b` is related to `a` and `b'` to `a'`. The
   identity, composition, and the preorder on morphisms (`γ ≤ δ` when a
   realizer sends each `γ`-image to a `δ`-image).
3. Instances for the verified compilers: the MicroHs basis to
   `{S, K}` (lowering), `{S, K}` to Iota, and the inclusion of `{S, K}`
   in the MicroHs basis. The `{S, K}` algebra keeps the combinator terms,
   with "convertible after lowering" as its equivalence. Acceptance: each
   is an applicative morphism; the `{S, K}` round trip (inclusion, then
   lowering) is isomorphic to the identity, so `{S, K}` is a retract of
   the MicroHs basis; and a no-go lemma: the MicroHs round trip is not
   below the identity. Proof of the no-go lemma: `I` and `S K K` both
   lower to `S K K`, so a realizer `s` would give `s · S K K` convertible
   to both `I` and `S K K`, but these are distinct normal forms, and
   confluence (`combChurchRosser`) forbids it. The plan first asked for
   an equivalence of the two algebras; the no-go lemma shows that this
   pair does not give one. Whether another pair does is open. The pair
   is not an adjunction in either order: the identity is not below the
   MicroHs round trip either (a realizer `s` with `s · a` convertible to
   the lowering of `a` for every `a` gives, at a variable and at `I`,
   after substituting `I` for the variable, `I` convertible to `S K K`).
   But lowering has another right adjoint `δ'`: it relates `x` to every
   MicroHs term with the same lowering (the preimage), and the unit and
   the counit both have the realizer `I`. A general fact gives it: a
   quotient by a coarser congruence has the preimage relation as its
   right adjoint. Acceptance adds `δ'`, the adjunction, and the lemma
   that lowering fixes `{S, K}` terms. The library module holds the
   adjunction record (two preorder proofs). Where the instances live
   follows the move of the combinator theory into the library (14i).

Status: done. The applicative morphisms, the three compiler instances,
the retraction, both no-go lemmas, `δ'` and the adjunction are in
`dhcore-lib`.

### Slice 14c: slice categories and LCCC (library)

Over the `Category` class of dependent-math: the slice category `C/X`,
the pullback functor `f*` from pullbacks, `Σ_f ⊣ f*` (by composition) for
any category with pullbacks, `f* ⊣ Π_f`, and an `LCCC` record that uses
the adjunctions of dependent-math. Acceptance: the slice category with
its laws, `Σ_f ⊣ f*`, and an LCCC instance for setoids (`SetoidHom`), or
the record and a recorded reason why the instance waits.

Status: done (2026-12-09) at `NatLECat`, with the workaround below.
The library has the slice category with its laws, `f*` from pullbacks,
`Σ_f ⊣ f*`, `f* ⊣ Π_f`, and the record `SliceLCCC` with the instance
`natLCCC` (after the 1lab's `Cat.CartesianClosed.Locally`). Coverage
limit: the types and the totality checker check the object maps, the
morphism maps, the units and the counits, but no test executes them,
because a test cannot pass a literal slice object to a retained
argument. The setoid instance waits for a construction: dependent-math
has finite limits and exponentials for setoids, but no dependent
product along a setoid map. Note [Setoids wait for the record] gives
the reasons and marks each as verified or unconfirmed. The final
handoff lists the follow-ups.

Design (Matti, 2026-12-09): option (3), a
positivity-aware category interface in `dhcore-lib`, after 14b's
pattern. This is a workaround, and we hope to replace it. The aim stays
"over the `Category` class of dependent-math". The fork has no
"positivity modulo instances" for open type families (its design item
C1), so dependent-math's category datatypes are not strictly positive
under the fork's totality checker. When the fork gets that mechanism,
or dependent-math gets a positive interface, 14c moves onto it. Each
new module says so in a Note. A slice object is a retained (domain,
arrow) pair behind an `Inspect` of a variable, and the commuting
triangle is a relation parameter. Laws use the bare `MorEq` family. At
`NatLECat`, a local closed family stands in for the composition
`compNatLE`, which does not reduce in types: two matched arguments whose
types share an index lose the reduction table
(`repros/RetainedIndexCtorNoTable.hs`). With the stand-in, the composite
and `Σ_f ⊣ f*` are total. The switch to `compNatLE` waits for the fix.

Probe results that led to the decision. Each function must be
total under the fork's totality checker, so each datatype that a
function matches or builds must be strictly positive. Probes show: a
constructor field that holds an `Inspect` of an open type family makes a
datatype non-positive (the same field through a closed family does not);
a constructor with a class context cannot be promoted; laws stated with
the bare family `MorEq` give total law proofs, but building the newtype
`EqMor` is a cast through a non-positive datatype. So the slice
morphisms need a design that 14b's pattern suggests (relations as type
parameters, retained values behind an `Inspect` of a variable). In a
probe, the natural-number pullbacks written in the
family-and-specification pattern of dependent-math are total.

### Slice 14d: assemblies (library)

`Asm(A)` for a total combinatory algebra `A`: an object is a carrier
with a realizability relation (each element has a realizer, and the
relation is closed under the equivalence of `A`); a morphism is a
function for which a tracker exists, and equality of morphisms compares
the functions only, not the trackers (nLab, "assembly"). Acceptance: the category with its laws, the
terminal object, binary products, equalizers and exponentials. The LCCC
structure follows 14c. Modest sets (each realizer realizes at most one
element) are a full subcategory. Over sets they model System F, the
type system of the plain kernel: a quantified type is the intersection
over all partial equivalence relations (nLab, "partial equivalence
relation"). Here that quantifies over a type of relations, which needs
the impredicativity that the fork gets only from `Type : Type` (see
`DHCore.Dep.Logical.Girard`) and a data wrapper that the positivity
check accepts. The design note of 14d checks both and restates this
acceptance if necessary.

### Slice 14e: the logical fragment in assemblies (kernel)

Needs 13b-4 and 13b-4b. It does not need the open-term normalization
of 13b-3, unless its design note finds a use for it. Logical contexts become assemblies over
the `{S, K}` term model, substitutions become tracked morphisms, types
become families of assemblies, and terms become sections. Soundness is
a morphism of CwFs from the syntax to the CwF of assemblies. Acceptance:
the interpretation of open terms with its substitution lemma; at the
closed case it gives `logicalRealizes` (13c-3).

### Slice 14f: the realizability topos (library)

The design note chooses the route (nLab, "realizability topos",
Constructions):
* the tripos of a PCA (paperlib);
* the ex/reg completion of assemblies, the nLab's definition and the
  route of EffectiveTopos. It needs a proof that assemblies form a
  regular category, and proof-irrelevant relations;
* the ex/lex completion of partitioned assemblies, whose objects are
  pseudo-equivalence relations, as the setoid rule gives. Over sets it
  needs the axiom of choice, because partitioned assemblies must be
  projective. If "each element has a realizer" is data (a realizer for
  each element), the choice is part of the data; the design note checks
  this;
* tracked partial setoids, the nLab's direct description of the
  effective topos with all proofs ("effective topos", "effective topos
  proofs"). It needs no quotients.

Acceptance: the
subobject classifier and an `ElementaryTopos` instance of dependent-math
(or a local record with the recorded reason), and the embedding of
assemblies.

### Slice 14g: Longley's correspondence

An applicative morphism induces a functor between the categories of
assemblies that preserves finite limits; an adjoint pair of applicative
morphisms induces an adjunction. Kernel instance: the compilers of 14b
give functors between `Asm(MicroHs)`, `Asm({S, K})` and `Asm(Iota)`.
With lowering left adjoint to `δ'` (14b), Johnstone's density criterion
(as Faber and van Oosten state it, arXiv:1408.3984, section 1.3) makes
lowering computationally dense, so it induces a geometric morphism from
the realizability topos of `{S, K}` to that of the MicroHs basis, with
the lowering functor as its inverse image. The design note of 14g checks
this against the primary sources before any code.

### Slice 14h: linear algebra (library, later)

Law records for linear, affine and relevant combinatory algebras (the
BCI, BCK and BCIW tiers of `DHCore.Dep.Hilbert.FiniteModels`), after
Abramsky, Haghverdi and Scott, "Geometry of Interaction and linear
combinatory algebras" (MSCS 2002). Semirings with matrices indexed by
their dimensions; the multiplicity semiring of `DHCore.Dep.Linear.Mult`
is the first instance. The side project below also uses the matrices.

### Slice 14i: the combinator theory in the library

Matti (2026-12-09): the combinator and Hilbert-calculus proofs are
useful outside this project, so they go into `dhcore-lib` and are not
tied to the kernel pipeline. Today every module under
`DHCore.Dep.Comb` and `DHCore.Dep.Hilbert` reaches the kernel through
its imports (for example `Comb.Syntax` imports `Comb.Lambda`, which
imports the kernel syntax), so the move starts with a map: for each
module, the kernel names that it uses, whether it is general theory,
a bridge to the kernel, or mixed, and the replacement for each kernel
name. Then the move goes in small slices, leaf modules first, with the
fast gate and totality after each. Bridges to the kernel stay in
`src/DHCore`. Acceptance per slice: the moved modules are in
`exposed-modules`, no library module imports a `DHCore` module, and the
gate and totality pass.

### Side project: transformers and combinators

**Status: in progress (Matti started it on 2026-12-09). T0 to T2c are in `dhcore-lib`; see the status paragraph after the steps.**

Huang, Bakalova, Bhattamishra, Merrill and Hahn, "Discovering
Interpretable Algorithms by Decompiling Transformers to RASP" (ICML
2026, arXiv:2602.08857), translate a transformer exactly into a RASP
program (their Theorem 3.2, under a linear layer-norm assumption), and
then prune the program with checks on test data. A fragment of their
dialect equals C-RASP (their Theorem 2.1). Matti wants the idea in our
setting, in both directions: decompile transformers to combinators in a
basis that we choose, and compile our combinators to transformers, even
with loss.

Design:

* One basis serves both directions. It is a typed basis of sequence
  combinators: element-wise maps, a selector (keys, queries and a
  predicate), unique hard attention (the selected position with the
  largest score, leftmost on a tie, a default value if none), counting
  attention (the number of selected positions, as in C-RASP), `+` for
  the residual stream, and `B`, `C`, `K`, `S` for the wiring. A residual
  layer `x ↦ x + f x` is `S (+) f`. Each combinator has a denotation as
  a function on sequences of length `N`.
* A transformer has its own meaning, independent of the basis: weights
  (embedding, per layer the query, key, value and output matrices and a
  two-matrix ReLU block, a readout), and a forward pass with unique hard
  attention. The decompile theorem and the compile theorem are stated
  against this forward pass. Together they give the round trip.
* Numbers: rational weights are scaled to integers (hard attention, the
  ReLU block and the comparisons of counts do not change under a
  positive scale). An integer is a pair of natural numbers (a
  difference), and comparisons use `a + d ≤ b + c`, so no subtraction is
  necessary. So the spike needs only the Peano `Nat` of dependent-base.
  The definitions take an ordered-semiring record, so that a faster
  carrier can replace `Nat` later. Matrices over a semiring come from
  14h.
* Which model the theorems are about: a model with rational weights and
  hard attention (the rounded setting of the paper's Theorem 2.1). The
  link from a trained softmax model to its rounded version is tested,
  not proved. Softmax uses `exp`, which is not exact over the rationals.
* Code goes into `dhcore-lib` under its own subtree
  (`Data.Transformer.*`, `Data.Matrix.Dependent`), with the library
  rules of Slice 14.

Steps (each one is a decision point):

1. T0, a probe (1 build): the Nat-pair integers, an ordered-semiring
   record instance, and a unique-argmax on a list, through the totality
   reporter with 0 unknown, 0 partial and 0 assumed.
2. T1, the forward pass and the basis with their denotations, and a
   hand-built one-layer model (Tracr-style weights, no training).
3. T2, decompile: weights to a basis term, with the proof that the
   term's denotation equals the forward pass for every input.
4. T3, compile of the typed basis, layer by layer (as Tracr does for
   RASP), with the proof that the forward pass of the compiled weights
   equals the term's denotation.
5. T4, checked simplification: the expansion of the residual stream
   into paths (`L` layers give `2^L` paths, the variables of the
   paper's Theorem 3.2), the removal of paths that contribute exactly
   zero, and the replacement of a learned selector with a named
   primitive (for example "the previous position") when a proof shows
   that it selects the same positions on every input. T4 needs the
   setoid laws of the rationals (`eqQ` is an equivalence; `addQ`, `mulQ`
   and `leQ` respect it), about 25 lemmas on `Nat`, the integers and
   `Q`, because `dependent-base` has no cancellation and no order
   monotonicity. T2b does not need them: it states exact match as the
   checked equality of the computed attention mask with the table, and
   the reading "the mask is the set of maximal scores" moves to T4.
6. T5, a proof for every input length for one task (most frequent
   token, or bounded Dyck).
7. T6, compile untyped S/K terms. A forward pass does bounded work and
   reduction is unbounded, so the design chooses where the bound goes:
   a program-specific network that runs at most `k` steps, or one fixed
   network that does one machine step per emitted token, with the
   program and the machine state in the sequence (chain of thought). In
   the second, each step needs only an exact-match lookup by address and
   the top of a stack; the machine is a Geometry of Interaction token
   machine (a fixed net in the prompt, a moving token) or an abstract
   machine whose heap is the context. Matti chose (2026-12-09) the
   abstract machine whose heap is the context for T6; its design note
   chooses the machine after the prior-art check.
8. T7, a Geometry of Interaction token machine (Matti, 2026-12-09): the
   net is fixed in the prompt, and each decoded token is one step of the
   token. First the BCI (linear) fragment, which needs no exponentials:
   there, the machine computes application in the linear combinatory
   algebra of partial injections (Abramsky, Haghverdi and Scott). Then
   the exponentials. The correctness statement: `n` decoding steps
   compute the `n`-th partial sum of the execution formula.
9. Candidate T8 (Matti, 2026-12-09), a hierarchical model after PHOTON
   (Ichikawa et al., "PHOTON: Hierarchical Autoregressive Modeling for
   Lightspeed and Memory-Efficient Language Generation", ACL 2026,
   arXiv:2512.20687). An encoder compresses each chunk of `C` positions
   into one latent, a causal model runs over the latents, and local
   decoders with bounded attention expand each latent back. With exact
   weights and a chunker that concatenates, the decoder reconstructs the
   encoder state exactly, so the paper's Theorem B.6 (recursive
   generation gives the same output as hierarchical generation) becomes
   a theorem for every input. Uses: a two-level index for the heap of
   T6 (one exact-match lookup for the chunk, one inside the chunk), and
   chunks that follow the binary application tree of a combinator term.
   Not started; it waits for T6.
10. Candidate T9 (Matti, 2026-12-09), the gated linear form of a
   quantized model. Between two nonlinear points a block is linear: the
   attention scores are bilinear (`q^T A k`), and the value and output
   maps are linear. The nonlinear points are gates: the choice of the
   selected positions, the sign of each ReLU, the rounding of the
   activations, and the norms. When every gate outcome is fixed, a
   hard-attention ReLU network is one fixed linear map of its input. So
   the decompile is a decision tree over the gate outcomes, with an
   exact linear combinator term at each leaf. In ternary models only
   the linear projections are quantized. BitNet b1.58 (weights in
   {-1, 0, +1} with one scale, 8-bit activations) keeps softmax
   attention. Ternary Bonsai 2.5 27B (PrismML, 2026-11-24; the
   ternary format of the Bonsai models is one FP16 scale for each
   group of 128 weights) is built on Qwen3.8-27B, which has the hybrid
   layout of Qwen3.6-27B: in each group of four layers, three use Gated
   DeltaNet (Yang, Kautz and Hatamizadeh, ICLR 2025) and one uses
   softmax attention (48 and 16 of 64 layers). Gated DeltaNet has no
   softmax: a decay gate and the delta rule update a matrix state, and
   the query reads it, so its aggregation is linear in the values with
   sigmoid gates between the linear steps. With ternary weights a
   linear segment needs no multiplication: it adds and subtracts the
   activations and then multiplies by the scale. An FP16 scale is a
   dyadic rational, so each segment is exact in `Q`. With integer
   activations (BitNet) a segment also matches the hardware when no
   accumulator overflows; no source says that Bonsai quantizes its
   activations, so for Bonsai the match with the hardware is up to
   floating-point rounding. The link from the trained model to the rounded one then
   reduces to three named points: softmax replaced by hard attention,
   the norms, and the rounding of the activations. Selection is linear;
   aggregation is linear until it normalizes (an average over `r`
   positions divides by `r`, and softmax needs `exp`). First target: a
   toy ternary model built by hand, no downloads. Not started; it comes
   after T4.

## Slice 15: function extensionality through proof-carrying coercions

The existing kernel proves closed ground results independently of the
proposed equality rule. With an exact Bool declaration and `LogicalWfSig`,
`FunExt.ClosedEnum.logicalBoolSettlement` specializes closed canonicity to
an erased trace ending in False or True. `logicalConsistent` already
excludes a closed logical inhabitant of the exact Empty declaration.
`logicalBoolApplicationObservations` uses the original argument and needs
`GroundRelatedApplications` for the two actual applications. It needs a
common settlement of their results. `logicalPointwiseCase` constructs the
retained application and gives the reduction through its one-arm case. An
equality transport still needs typing for the arm using the selected
pointwise evidence. These proofs use the current consistency argument, so
an extended kernel must retain the NoFunExt boundary for these results.

`FunExt.PointwiseNominal` covers the imported single nominal slot of `(:~:)`.
It preserves the checked continuation through selection and coercion
substitution. The selected closed coercion establishes observations at the
pointwise endpoints. The Pair arm uses the first match for the first index
and the second match for the second index. The artifact replay confirms the
same order after inlining. The artifact replay derives logical typing for
the closed provider from its reachable declaration signature and its checked
bodies. The closed ordinary call to the two-index client selects the original
two nominal slots and preserves typing through both substitutions. Changing
their order fails the kernel check. The replay uses v11 artifact terms and
types. It needs the defining equation of the imported `flipB`. After inlining,
it needs the producer interface to retain its coercions and proof terms.
The ordinary optimized provider interface can include a zapped coercion
that the importer places outside its checked subset.

The signed Nat replay uses the same pointwise and retained-case proof with the
checked Nat declaration, including the imported successor field's multiplicity.
The linked proof closure discards unavailable rows only when the target and its
transitive bindings do not reference their slots. The checker still verifies the
compact closed term. The O0 proof uses a local Nat fix. O2 moves that fix to its
own binding and the client calls it directly. The closure traversal checks those
fixes with the existing Nat rules and tests both the original Zero and a
noncanonical successor. Replacing the structural proof by a self-call at the
same input fails logical recognition after ordinary typing succeeds.

`FunExt.PointwiseOpen` applies the open fundamental theorem to an already
checked pointwise witness under a semantic substitution. At an open target
the witness can leave a well-typed neutral case. A constructor exposes one
nominal equation and preservation gives the arm with that equation bound.
The arm's substitution runs under the coercion binder. The singleton closing
substitution derives the same result for a checked closed logical operand
and rules out the neutral result at the empty target. The two endpoints
then use the existing closed nominal observation lemma. The fixture checks
one retained Bool, including a noncanonical closing operand and an arm that
uses the selected coercion slot.

**Status: design (Matti chose the small design on 2026-12-09). An
independent review refuted the first restrictions; a second review found
the repaired proof unsound as written (its relation must be typed); a
third review found that the typed relation, as written, needs the
consistency theorem that it proves. The proof now uses a separate
semantic model; a fourth review found no attack on it for a fragment
without recursion, conditional on three unchecked lemmas. Reviews five and six
found no attack on the current model (without recursion); it has owed
lemmas, and the case on `Refl` is not yet covered. Matti approved D1
(below). The proof is open. No operational attack on the repaired rule
is confirmed. The fork implements the surface form
(`funext`, under `LogicalTypes`) and must not release it before the
kernel proof is complete. No kernel code yet.**

An equality proof in the fork is `Refl` with a coercion inside. So a
primitive `funext` can return `Refl` with a new coercion, and a `case`
on it still reduces: there is no stuck axiom. The kernel never looks at
the form of a coercion when it steps a cast; it uses the two types that
the coercion relates. This is the property that observational type
theory needs (Altenkirch, McBride and Swierstra, "Observational
Equality, Now!", PLPV 2007; Pujet and Tabareau, "Observational
Equality: Now For Good", POPL 2022). Three levels:

1. Congruence under a binder (`CoLam`, `CoLamR`, `CoTLam`): present.
2. Eta, `f ~ \x. f x` at unmatchable arrows. With level 1 it gives
   funext for every pointwise equality that a coercion proves for a
   variable. Pico has no eta. The Coq development of System D/DC has
   eta in its definitional equality and eta-contraction in its parallel
   reduction, inside its consistency proof. These rules come from
   Kravchuk-Kirilyuk, Voizard and Weirich, "Eta-Equivalence in Core
   Dependent Haskell" (TYPES 2019), which extends the ICFP 2017 system;
   its consistency result covers only `Star`, `Pi` and `CPi`, with no
   constants, families or roles. The paper check (2026-12-09) found:
   eta for `ELam`, `ELamR` and `ETLam` at unmatchable arrows needs an
   eta step in `ParNom` and a reworked development triangle, and looks
   consistent on paper (not checked in code); eta for coercion and size
   binders is blocked, because `ECoLam` erases to `ULam` and a coercion
   argument erases to a constant node, so beta and eta do not join;
   the importer must first translate the fork's closure families; and
   the library gains nothing until the fork reduces under binders.
   Level 2 is a deviation from Pico and is not scheduled.
3. The small design: a coercion that carries a logical-mode proof
   `p : foreach x -> f x :~: g x` and relates `f` and `g`. The proof and
   every point where the equation is used must be logical-mode: in
   program mode `p = \_ -> undefined` would give `Int ~ Bool`.
   Pointwise equal functions are not joinable, so the consistency proof
   (`completeN` and `completeR`, thesis C.62 and C.72) needs a semantic
   argument for this case: a logical relation for the terminating
   fragment, after Pujet and Tabareau. The thesis (5.10.5.4) reports
   that a step-indexed attempt for full FC failed; the logical fragment
   needs no step indexing.

The paper proof (2026-12-09) found that the rule without restrictions
is inconsistent, even in the empty context with a closed logical proof:
the kernel can apply `f` and `g` to a program term (for example a
looping term through `CoCall`), and a pointwise equation over logical
arguments says nothing about it. This gives `True ~ False`.

An independent review then refuted the first set of restrictions with
a second closed counterexample, and the fork confirms it in its own
Core. Under a logical binder `x` of an empty type, the equation at `x`
gives `True ~ False`. A congruence over the binder closes this into an
equation between two arrows from the empty type, and codomain
projection gives `True ~ False` in the empty context. Extensional
equality and injectivity of function types do not go together: over
an empty domain, equal function types can have different codomains.

The repaired design (not yet proved consistent) has these restrictions:

- R1: the proof is in `LogicalHasType`, and its free term and index
  variables are logical; free coercion variables are allowed.
- R2: `f` and `g` have logical, unmatchable arrow types, with a closed
  index type as domain (version 1).
- R3: every place that applies, instantiates or kinds at such a type
  takes a logical argument: term, type and family application, all
  instantiation forms, the call and step coercions, the endpoint
  kinding of the congruences, and the proof itself.
- R4: in every lemma about open contexts, a coercion that contains the
  new form is opaque, as a coercion variable is. In the context
  `h : Empty`, a total proof gives any pointwise equation.
- R5: index terms in family right-hand sides and slot types contain no
  coercions.
- R6: the equation uses a declaration with the shape of `:~:`.
- R7: logical binders have index-universe types only.
- R8: codomain projection at a logical arrow needs an inhabited domain:
  a decided inhabitant, or a logical term of the domain type in scope.
- R9: parameter modes of families and datatypes, inferred from the
  signature (no syntax change).

The proof plan is a semantic model, as in the consistency proofs of
observational type theory (Pujet and Tabareau, POPL 2023: a
logical relation gives normalization, and a separate model gives
consistency). First a semantic equality of index terms, on closed
erased terms by parallel reduction, by recursion on the index kind and
with no typing: at a datatype it is a greatest fixed point (related
terms reach the same constructor with related fields, and two diverging
terms are related); at an arrow kind it is pointwise on closed
constructor values. Then a relation on terms, by recursion on the
skeleton, that reads the semantic equality only at `:~:`. Then one
fundamental lemma, by induction on the typing derivations of terms and
coercions. Consistency is a direct corollary at the empty context: a
closed coercion between apart types would give a semantic equality
between different constructors. Earlier syntactic relations failed: an
untyped relation related `True` and `False` (second review), and a typed
one needed consistency to prove that related index terms are equal
(third review). A fourth review found no attack on the model for a
fragment without recursion (Bool, Nat and an empty type, both modes of
application, case with an equation, absurdity over an index equation,
`CoCall` and `CoFunExt`). Open: three lemmas the model assumes (that
kernel steps and parallel reduction on erasures agree on reaching a
constructor; that substitution commutes with steps; that casts by closed
coercions keep the relation), three small gaps (a clause for coercion
arrows, visibility at dependent function types, equations between
different kinds), and recursion (the relation must split by mode: total
pairs at logical domains, a greatest fixed point at program datatypes,
and an unwinding lemma for fixed points). In this model, a coercion
variable bound by a coercion-arrow congruence must not occur in a term
inside the body (an overlay condition); no other restriction on coercion
binders is needed. `CoCall` needs the typing premise of Pico's
`Co_AppRel` (Slice 11c, Stage B).
The kernel changes are an overlay judgment above `CoHas` and
`HasKind` (as `ModeOk` sits above `HasType`) and a `NoFunExt` premise
beside `NoCoer` on the open lemmas. The decided version covers
reflected term functions at logical arrow types. Type-level functions
with a `Type` codomain need unsaturated families and a mode on `KFun`
(a syntax change, only on demand). Limits on use: recursive proofs need
a logical typing rule for structural recursion (a design question);
domains of kind `Type`, which the category-theory uses need, need a
new semantic model and are not planned.

Rule: no proof in this repository uses a new equality rule before the
kernel proves it consistent.

Work in the fork (a request list for its owner). Now, with no soundness
risk: partial application of a function in a type (rejected today with
GHC-68947); beta through a lambda argument in a type; an audit that
the generated lambda families and partial applications are never apart
and never decomposed. A probe shows that the fork does not refute
`(\y -> plus y Z) :~: (\y -> y)` with `-Werror=incomplete-patterns`.
The fork implements a dedicated Core coercion constructor that carries
the proof (not `UnivCo` with a plugin provenance, which is unchecked),
opaque in the optimizer, and a saturated surface form `funext` under
`LogicalTypes` (Matti decided: no extra flag). The proof must be total
by the fork's totality checker, R2 and R3 are checked in the fork, and
local proofs are allowed. The counterexample above also needs a fork
change: codomain projection at a logical arrow (and the solver's
decomposition of such equations) needs an inhabited domain. Quotients
can use the same mechanism later (not scheduled).

Work in the kernel (the long pole): the coercion rule, the overlay,
the semantic consistency proof for the logical fragment, and recursion
in the logical fragment. The closed proof does not need `logicalWhnf`
(13b-3); 13b-3 needs only the `NoFunExt` premise. The new coercion form
is a syntax change; it waits for a batch boundary, because it touches
every branch.

**D1: structural recursion on `Nat` in the logical fragment.** Matti
approved D1 on 2026-12-09. Prior art: rule TIND of Zombie (Casinghino,
Sjöberg and Weirich, POPL 2014, Figure 3) types `ind f x.b` in the
logical fragment with `f : (y : Nat) -> (S y = x) -> B`; their proofs
are checked in Coq. GHC Core passes no such proof at the call, so D1
uses the recursor view instead. The premise of funext is "`p` is logical"
(R1, `LogicalHasType`). So D1 extends `LogicalHasType` itself, not a
copy for funext. Every user of the logical fragment gets the rule:
funext, `reflectEq`, logical arguments and the 13b proofs. `ModeOk`
keeps `noFixInLogicalMode` until a later step aligns the two judgments.
The System T bridges (Layer 1 and Layer 2) do not change.

- **The rule (candidate; review 7a found no attack and gave the form
  below).** Use the recursor view. The term is `EFix funTy (λ a1 .. λ ak.
  ECase q x r [z, ELam .. t])`, where `x` is one of the lambda binders, of
  type `Nat`, and the lambdas can have either mode, as in `LTyLam`. The
  rule types it as logical from these premises:
  - `z` is logical in a context without `rec`;
  - `s` is logical in a context without `rec` that has one more
    ordinary term variable `ih : B[pred]`. Here `B` is the type of
    `rec pred`, any logical type, arrows included (recursion at a
    higher type, as in System T);
  - the conclusion's step branch is the computed index
    `t = s[rec pred / ih]`, by the kernel's own substitution;
  - a `LogicalKind` premise for the result type, because the unrolled
    reduct needs one and no lemma maps `HasKind` to `LogicalKind`.

  The premise contexts do not contain `rec`, so the rule needs no
  occurrence check and no trusted splitter. `rec` occurs only as
  `rec pred`. Other arguments of a call are ordinary applications of
  `ih` (for `plus`, `rec n m` is `ih m` with `ih : Nat -> Nat`). `LTyApp`
  already requires a logical argument at every call. A cast around
  `rec pred` is accepted. The retained forms (`ELamR`, and `ECaseR`, whose
  equation is `i ~ S pred` with `i` the index of the `ECaseR`) use the
  same view.
- **Negative controls:** `rec x`, `rec (S pred)`, `rec` in the zero
  branch, `let r = rec in r pred`, `map rec xs`, `half`, a `Stream`
  producer, `mkSingleFixCombinator`, `rec` in a coercion, in a type and in
  the `ECaseR` index, `(ECastR rec γ) pred`, `rec (ECastR pred γ)`, and
  an index-shift case under an `ECoLam` binder.
- **Acceptance test:** the fork's Core of `plus` and `plusZ` at -O0 and
  -O2. `plus` is `\ds m -> case ds of { Z -> m; S n -> S (plus n m) }`
  with programmatic arrows. Funext needs it to be logical, because the
  types of `plusZ` call it through `CoCall`. `plusZ`
  has a retained case on `Nat` with an equation in each alternative, a
  `let` of the recursive call at -O0, a case on `Refl`, and casts by the
  equations of `plus`. `LogicalHasType` already types each of these forms
  except the fixed point.

Steps. Each step ends with the full gate green and totality at 0/0/0.

1. The semantic lemma alone, in two versions. Each goes in a new module
   and changes no judgment.
   - 1a, closed (`Red0`, for `NbE.fundamental`): a closed fixed point of
     this shape is reducible when its branches are reducible, by
     induction on the semantic numeral. 1b adds more lambdas after the
     recursion argument, which `plus` needs.
   - 1c, open (`MuDataO` at any world, for `Open.fundamentalO`): the
     same induction, with a base case for a neutral numeral (`MuNe`;
     `case ne of ..` is neutral). The branch hypotheses have the
     `FundRes` form, at every world and semantic substitution, with
     `ih := fix pred`.
2. The importer side: a total function that finds `s` for a given step
   branch, so that `s[rec pred / ih]` gives back the branch. The kernel
   rule does not trust it. The negative controls are its tests. Before
   step 1, look up whether the tree has the lemma that substitution under
   the fixed point's binders commutes with `[rec pred / ih]` (the unrolled
   reduct needs it), and `LogicalRuntimeType` at `funTy`.
   - Done: `natFixParts` in `DHCore.Dep.Logical.FixShape` finds all the
     arguments of `natFixN` and checks them: `natFixN` of the arguments
     must give back the term (`eqE`). The importer does not call it yet.
   - The controls follow funext review 7a: `rec x` in a coercion, in a
     type or in the `ECaseR` index fails. `rec pred` under any binder,
     and in a type position (as `TVar ih`), passes. The tests are
     `fixShapeTests` in `DepSmallTheorems`.
3. The rule (decided 2026-12-09). `LTyFixNat` types
   `natFixN d a tm mp bs q r z tm2 mp2 a2 s` at
   `TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)`, with `bs = telLift 1 cbs`.
   It is narrower than the lemmas of step 1, which allow a dependent
   telescope: the types `cbs` of the extra binders and the result type
   `rB` live in `g`, and `x` is the first binder. Each entry of `cbs`
   carries its own mode and multiplicity; only the matchability of the
   arrows is fixed. The real Core of `plus` at -O0 and -O2 is literally
   an instance. Premises: the `Lookup` of the `Nat`-shaped declaration;
   a kernel `HasType` derivation of the whole fixed point (an addition
   to the list above; it makes `logicalToHasType` trivial and types
   `q`, `r`, `mp`, `mp2` and `a2`); `LogicalKind` of the whole arrow
   type (so that `logicalRegularity0` gets the kinding of the flags
   without an inversion over `HasType`);
   `z` and `s` as in the premise form above, lifted through the
   telescope. The rule is at L0 only; `LTy0To1` covers L1. A clause
   cannot match on `natFixN`, so `LTyFixNat` keeps the components of the
   term as `Is` fields (a `foreach` field would hit the fork's error for
   retained constructor fields). Dependent result types come with the
   retained forms in step 4. `rec` in `mp`, `q`, `r`, `mp2` or `a2` is
   accepted: the `HasType` premise types these parts, and no logical
   premise and no step of the semantic proof reads them. The recognizer
   of `SystemTCompile` does not produce the rule yet (fail-closed; a
   gap in coverage). Preparatory commits come first
   and do not mention the rule: a leaf module `FixNatSyntax` with the
   syntax, a move of the closed fundamental theorem out of `NbE` into
   `DHCore.Dep.Logical.Fundamental` (above `FixNat`, so that it can call
   the recursion lemmas), the commutation lemmas of `natFixN`, and the
   closed case as a lemma. Then, in one commit, add the new constructor
   and its cases to every module that matches on `LogicalHasType`: `Typing`
   (`logicalToHasType`), `Weaken`, `SubstTyping` (also
   `logicalHasTypeTo1`), `WkCommute`, `NbE` (`isLevelHT`, `logicalRegularity0`),
   `Fundamental` (the closed `fundamental`), `SystemTCompile`, `Open.FundTerm`,
   `Open.Fundamental`, `Open.EraseRel` (`peErase`, `peIs`) and
   `Open.FundErase` (`fundE`).
   - `ProofErased` gets a leaf for the fixed point,
     `PEFix :: ProofErased sig (EFix a e) (RFix (eraseTerm e))`. It keeps
     the proof cases inside a fixed point unerased; a sub-proof would need
     lemmas that carry `ProofErased` through the shifts and substitutions
     in `natFixN`.
   - `fundE` gives `NoResult` for the fixed point (fail-closed). A
     binary fixed-point case is a follow-up.
   - `SFix` unfolds without a condition, so a term with this fixed point
     has no full normal form: the body has `fix pred` under the
     alternative binder. Step 3 checks that no part of the kernel
     normalizes logical terms under binders or unfolds a fixed point on
     a neutral argument. Such a part must treat `fix f ne` as stuck, as
     a recursor on a neutral is stuck.
   - Done (2026-12-09): `LTyFixNat` in `Typing`; the closed case
     `fixNatFund` in `FixNatFund`, called from `Fundamental`; the open
     case in `Open.FixNatFund`; the `PEFix` leaf; `WkCommute` and
     `SystemTCompile` need no case. Totality 0/0/0. The audit found no
     part of the kernel that normalizes logical terms under binders. No
     test builds a real `LTyFixNat` derivation yet: that is step 4a.
4. The retained forms and the import of `plusZ`. Step 4a (next): wire
   `natFixParts` into the code that builds `LogicalHasType` derivations,
   so that the imported `plus` (real Core at -O0 and -O2) gets an
   `LTyFixNat` derivation, with one negative control through the same
   path. Step 4b: the retained forms (`ELamR` for `x`, `ECaseR`, an
   `ECoLam` at the head of each alternative, `ELamR` for `pred`, the
   dependent result type). The plan for 4b (2026-12-09, not yet
   approved): a new constructor `LTyFixNatR`, not a generalization of
   `LTyFixNat`, because the premise contexts differ (retained binders, a
   coercion binder per alternative, a substituted type for `ih`); a
   syntax `natFixR` with its commutation lemmas; a new closed lemma (a
   direct step chain for the `S` alternative, as in `fixNatRedN`) and
   a new open lemma; about 8 to 12 builds for the closed half, and the
   open half needs its own estimate. The fixture is `plusZero` in
   `importer/examples/DepDepFunCo.hs`. The -O0 Core that the importer
   reads has no `let` of the recursive call; that `let` is in the
   desugared Core only. The module-entry rule and the shared-definition
   route move to a step 4c.
   - The kernel computes binder modes itself. The fork marks the field
     at the recursive call as programmatic.
   - Add a rule for module entries.
   - Check the shared-definition route of the importer.
5. Other datatypes and other recursion schemes (Matti, 2026-12-09):
   - 5a, next after step 4: structural recursion on any first-order
     datatype (lists, trees), with one induction hypothesis for each
     recursive field. The data relation of the closed model is already
     generic in the declaration, so the lemma generalizes the induction
     on `Nat`. Funext proofs over lists (for example map fusion) need
     it. `LTyFixData` checks an ordinary match on the first argument of
     a fixed point with ordinary fields and independent trailing
     argument types. Each hypothesis is a call on a direct recursive
     field of the instantiated scrutinee type, with the full residual
     arrow type. The branch body has the result type after all trailing
     arguments. Both fundamental theorems use the original branch
     typing derivations with the actual arguments and preserve the
     order of the lambdas before the demanding match. The open proof
     uses the induction hypotheses of the original fields in each
     future world and reflects a neutral scrutinee at the final world.
     `DepStructuralFix.hs` checks list length, list append and a tree
     with two recursive fields. Its controls reject nonstructural calls
     and verify demand after saturation.
   - 5b, later: course-of-values recursion (`f (S (S n))` calls `f n`,
     as Lean's `brecOn` allows), when the fork's Core needs it.
   - 5c, later: size-change termination and mutual recursion over
     first-order data. Prior art is Wahlstedt's thesis (Chalmers,
     2007): normalization for dependent type theory with first-order
     data and size-change-terminating recursion. It needs its own
     semantic argument. Until then the kernel rejects such proofs
     (fail-closed): a gap in coverage, not a risk to soundness.
   - 5d, later: recursion through a higher-order call over a nested
     datatype (`roseSize (Rose _ ts) = S (sumN (map roseSize ts))`),
     and recursion over function-typed fields (`Acc`).
   The fork's totality walker proves all of 5a to 5d `Total` (dhc,
   2026-12-09: structural and deeper subterms by size patterns;
   lexicographic orders and the size-change closure of Lee, Jones and
   Ben-Amram; mutual recursion by strongly connected components; nested
   recursion by size summaries of callbacks). A funext proof must be
   `Total`, so each of these forms can occur in a funext proof that the
   fork accepts. The kernel rejects each form that it does not yet
   cover.

**What funext depends on, in order (2026-12-09).** Matti: no new
slices; close out everything that funext needs, then apply funext in
the kernel's own proofs.

1. D1, steps 1 to 4 (recursion in the logical fragment).
2. 11c, the thesis premises of the coercion rules: the semantic proof
   reads the typing premises of each coercion.
3. 13b-5, erasure soundness (done 2026-12-09). The paper model (v2.4)
   finds that 13b-5 uses consistency rather than feeds it, so it is not
   a dependency of the consistency proof.
4. The paper model: the lemmas MA (mode agreement), (K) and L0
   (reduction keeps logical typing). Status (v2.4, 2026-12-09, local
   note): MA is a candidate in two halves. Its kernel premise for a case
   field is "finite" (a field of a finite value at a closed structural
   type), as in the fork's Lint, not "logical binder". Open QUESTION:
   the induction hypothesis `ih` is finite only when the fixed point
   passes R1 and `x` is `ModeL`. The earlier answer "`ih` is `ModeL`"
   is unsound when `x` is `ModeP` (the shape of `plus`), by a
   counterexample on paper (`s = idL ih`, applied to a non-finite
   argument). This concerns the funext overlay, not the landed D1 rule,
   whose model quantifies over reducible (finite) arguments only. The
   consistency proof does not use coercion regularity (C.44), so the
   remainder of 11c is not a funext dependency. Size of item 5 on paper
   (guessed): syntax 3 to 5 builds; the coercion and `NoFunExt` 5 to 8;
   the overlay 10 to 15; the model definitions 6 to 10; the semantic
   typing 15 to 25; L0 and MA 10 to 15; consistency 4 to 6. Open
   QUESTION Q2: how to encode the logical equality at a datatype as a
   greatest fixed point; the note recommends depth-indexed
   approximants.
5. The kernel: the funext coercion form (a syntax change, at a batch
   boundary), the overlay above `CoHas` and `HasKind`, the `NoFunExt`
   premise on the open lemmas, and the semantic consistency proof.
6. The importer: the fork's funext coercion in Core.
7. The fork: the coercion constructor (built, not promoted), the
   codomain projection at a logical arrow, and two fixes on its funext
   branch (signature lambdas lose the logical arrow; the source tables
   leak the coercion into interfaces). Its answer on `p` (2026-12-09):
   the eta-expanded proof must be `Total` by the totality walker (not
   assumed total) and must obey the free-variable rule. A field of a
   finite value at a closed structural type counts as finite, so the
   kernel needs that premise, not a logical binder.
8. Use funext in the kernel's own proofs where they now work around it,
   and check them by self-hosting.

**D2: mobile types (evaluated strict data is logical).** Matti approved
D2 on 2026-12-09. Status: parked (Matti, 2026-12-09), not started. D2
stays separate from D1: D1 adds a typing rule for recursion, but D2
moves the boundary between the modes and changes evaluation (strict
fields). They share only the lemma that a first-order value is a
semantic value. The programs of funext do not need D2; it widens where
funext applies to run-time data. Zombie's metatheory, Lemma 6 included,
is checked in Coq with a step-indexed logical relation, and that proof
uses a functional extensionality axiom of Coq. A small first version,
if D2 resumes: enumeration types and `:~:` only, with only case binders
as evaluated values. It needs no strictness marks. It follows the mobile types of Zombie (Casinghino,
Sjöberg and Weirich, "Combining Proofs and Programs in a Dependently
Typed Language", POPL 2014, section 3.3), which follow `A mobile` in ML5.
In Zombie, rule TMVAL moves a programmatic value of a mobile type into
the logical fragment. The mobile types are `Nat`, equalities, `A@θ`, and
sums and pairs of mobile types; function types are never mobile. Lemma
6 of the paper shows that a mobile type has the same values in both
fragments. Zombie is call-by-value, so a variable always holds a value.
Haskell is lazy, so D2 replaces "value" with "evaluated", and a mobile
type must be hereditarily strict:

- **Mobile:** an index type whose fields are all strict, recursively, or
  an equality type (`:~:`, whose WHNF is its normal form). For such a
  type, WHNF is a finite normal form.
- **Evaluated:** a case binder, a variable that a bang pattern binds (a
  case in Core), or a field of a strict constructor in a matched value
  (GHC's strict-field invariant).
- **Rule:** an evaluated variable of a mobile type can occur at a
  logical position, as in TMVAL.
- **Model:** at index types, the relation is "both sides reach the same
  finite tree". An evaluated value of a mobile type is such a tree. This
  is the counterpart of Zombie's Lemma 6.
- **Kernel work:** strictness marks on constructor fields; the
  strict-field invariant in the typing or step relation; the mode rule.
  The kernel has no strictness marks today.
- **Fork work:** the same rule in `isFiniteLogicalArgument`. Today it
  accepts constructor trees, logical variables, and the case binder and
  fields of a finite scrutinee.
- **Order:** after D1 step 3 (now parked; see the status above).
- **Limits:** unsafe code (`unsafeCoerce`, the FFI) can break the
  strict-field invariant, which is the same trust boundary as elsewhere.
  `StrictData` is set per module, so the check for hereditary strictness
  reads every declaration that the type reaches.

Coverage gap (found 2026-12-09, older than 11c): real Core can contain
`forall a. Int#`, a forall over an unboxed body. `KAll` requires a body
of kind `Type`, so the kernel rejects such Core.

Possible follow-up, very far off: the large design, full observational
equality, where equality is defined by recursion on types and a cast
computes on the type structure (Pujet and Tabareau's system). It would
replace the equality of the fork, not extend it. Not planned.

Status of T0 to T2 (code in `dhcore-lib`, `Data.Transformer.*`). T0 and
T1 are done: the numbers, the forward pass with average-hard attention
over the rationals, the basis `SOp` with its denotation, and a hand-built
previous-token model. T2a decompiles a one-layer model to a vector term
and proves that its meaning equals the forward pass for every input. T2b
and T2c handle the selectors. A model is accepted together with one
selector table for each head. A finite check over the token classes
proves that each head is exact for its table on every token list that
fits in the position rows (`exactCheckSound`, generic in the check data).
The agreement check (`agreeLens`, `linkSound`) then proves, for the
previous-token model, that the decompiled term agrees with the basis term
`lagTokens 1` on all lists that start with the BOS token, have at most 4
tokens, and have the later tokens in 0 to 2. The agreement is decided by
computation, so it needs no theory of the order of the rationals. The
basis additions (a table selector, a scaling function and a table
predicate) and the `eqQ` setoid lemmas moved to T4, with the order-theory
reading of exact match: the mask is the set of positions of maximal
score. A library module that carries these proofs switches off rewrite
rules, because the type checker reduces its functions differently at -O1
(see `FINDINGS.md`).

## Compiler limitations that shape the design

All earlier certification, GADT, and sorted-descriptor repros
(`PolyRecAccumNotCertified.hs`, `NonRecIndexedNotCertified/`,
`UncalledNotCertified/`, `RetainedGivenCongruence.hs`,
`RetainedFieldOrderLint.hs`, `KindPolyRetained.hs`, and
`RetainedSortedDesc/`) are fixed on revision `99e6843ebf` (`47` of `48`
repros in `repros/README.md` are fixed or changed; only stock GHC
`#15450` still reproduces). Polymorphic `#guard:` companion families
also quantify outer type variables cleanly on `99e6843ebf`. The active
compiler boundaries that still shape the kernel are:

* **`repros/DepMatchApp.hs` (stock GHC `#15450`).** Under a GADT match
  that fixes the head of a retained application, a dependent `case` on
  that head reports impossible branches as inaccessible and an empty
  `case` as non-exhaustive (`GHC-62161`).
* **Source-table publicity closure.** GHC withholds a downstream source
  table when any datatype promoted in its transitive callee closure is
  not imported by the downstream module. Keep public type-level helper
  tables (such as `DHCore.Dep.Fresh.freshFlagK..freshFlagEs`) free of
  internal descriptor datatypes.
* **Concrete syntax datatypes over pattern synonyms.** Pattern synonyms
  cannot use `T (..)` export/import (`GHC-76037`), appear in types
  (`GHC-10969`), or match on a `foreach` left-hand side (`GHC-83605`).
  Keep public syntax types as concrete datatypes and transport structural
  proofs through descriptor views (`DHCore.Dep.Desc1`, `DHCore.Dep.Desc`).

## Switching to scope-indexed syntax

The plain kernel (`DHCore.*`) keeps plain de Bruijn indices (Note [Plain
de Bruijn syntax] in `DHCore.Type`). The second kernel already has an
intrinsically scoped layer (`DHCore.Dep.Indexed.*`) alongside its raw
de Bruijn syntax. The text below records the migration path if the first
kernel switches to scope-indexed syntax directly.

**Prerequisites.** All eight certification and closed-evaluation
prerequisites (`PolyRecAccumNotCertified`, `NonRecIndexedNotCertified`,
`MutRecIndexedNotCertified`, `NonRecPolyAppIndexNotCertified`,
`RetainedArgNotCertified`, `SameModuleIndexedHelperNotCertified`,
`PromotedRetainedGadtTypeable`, and `ClosedEvalRetainedCtor`) now print
`CHANGED` in `repros/check-repros.sh` on revision `99e6843ebf`. Switching
is no longer blocked on compiler certification.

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
* `MkDecl :: foreach (k :: Nat) -> List (List (Ty k)) -> Decl` now promotes,
  builds `Typeable` bindings, and reduces in closed compile-time evaluation.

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
