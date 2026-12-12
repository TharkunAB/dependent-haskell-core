# Notes

What Dependent Haskell made easy, what was awkward, and the compiler
limitations and bugs that this spike found. Compiler: the Dependent Haskell
fork (TharkunAB/dependent-ghc, branch `dependent-haskell`, GHC 10.1; current verified rev `85da58eb0a`).

## Checking a selector on a transformed package

A constructor can retain the original package as a lazy field after
changing its index. An ordinary selector can return a different field
before it demands the original package. The certificate checks the
producer under both private binders and checks the observer under its
package argument. It follows the constructor selection and binder beta
steps. Scope exit requires the complete result to check outside both
binders. The importer keeps a lazy binding for the original package.
The native vector fixture returns the given head on a divergent tail.
A selector that returns a closure over the private field needs a separate
proof.

## Private package witnesses

A delayed field occurrence can outlive its lexical unpack. It keeps both the
original package and its current reduction state. The original identifies the
private witness in the types of all occurrences. The current state determines
the next step of that occurrence. At a package value, consistency recovers
the field at the target witness, including transport through a cast. The
private witness has no rigid head. An observable index also needs a typed
runtime interpretation, so this rule admits witnesses at `Type` and at function kinds that return
a type. `KApp` checks this condition at each application. A cast can
change the function kind. The field uses the adjusted witness computed
by the existing package transport proof.

A two-layer ordinary case keeps both observable witnesses in scope in the
alternatives. At each layer it observes the package that is currently
demanded. Substitution for the outer witness takes place under the remaining
inner binder. The arms cannot retain either old payload. Their result type
checks in the original context.

The one-layer observed case can retain the original payload in its arms.
The first demand produces the actual witness and a terminal package. Each
later field occurrence starts at the original package and carries a trace
to that terminal. Determinism identifies its eventual witness. At a cast,
package transport supplies the adjusted witness and correctly typed field.
The source checker initializes the two package expressions to the same
term. Only the reduction rules can introduce a suspended observed field.
Runtime erasure projects its current occurrence. Consistency retains the
separate witness and field projections required by the type proof.

## Finite targets and package transport

Weakening a local finite source at its upper bound does not change it.
The step relation commutes with weakening. Determinism equates the target
of the shifted step with the original target. The structural converse for
weakening reconstructs a finite expression from that equality. This
proof needs neither typing nor signature formation. The same argument
for coercion endpoints recovers every target argument in a constructor
cast. A declaration has separate bounds for type and evidence variables.

Package transport uses the consistency join of the existential types.
At a concrete package value, the join supplies a target witness kind
and a representational equality for the instantiated field. The
resulting field has the same runtime erasure as the suspended source
field. The two internal uses of this evidence require the original
coercion and the concrete witness. The importer cannot assert them on
its own.

## Primitive fields and family equations

A constructor with a primitive field evaluates the field before it becomes
a value. The typed and erased step relations select the first pending
primitive field in the same order. A cast around a ready literal can take
a typed step with no erased step. Removing that cast reduces the measure
used by the reverse simulation. The importer checks the worker layout
against the source slots. An unpacked lifted field needs a separate rule.

Each family axiom identifies its declaration and branch. The kernel checks
the specialized arguments against the branch left-hand side and obtains
the right-hand side from the declaration. An earlier closed branch must
have a rigid mismatch before the checker can select a later branch.
Families do not support the inverse projections of generative type heads.
The current checker skips compatible overlap.

## Finite local scopes and recursive interface definitions

A declaration can mention its parameters as type variables. Its coercion
variables must come from local binders. The finite syntax records both
bounds on one telescope. Elaboration produces a syntax tree and an equality
between its raw projection and the input. Declaration substitution now uses
this tree directly. Constructor tags and telescope selectors are natural
numbers.

The importer translates a closed group of recursive interface unfoldings
to a tuple of results and a record of open methods. Each method takes
the result tuple as an argument. An imported method that uses another
recursive group binds the shared table once. The importer checks that
this binding preserves its declared type. The kernel checks the
selection and instantiation evidence for the resulting source equation. This rule currently requires
monomorphic member types. Polymorphic source-table functions need a further
correspondence check across instantiations.

## Native existential packages

The fork records a binder flag and a declared package schema. The kernel
retains both so the importer can check the witness kind and payload type
against the declaration. Congruence lifts equality of the universal
endpoints at the same role. The kernel has no inverse existential projection.
Runtime erasure drops the witness and schema. An unused opening becomes
a lazy let, even when the scrutinee diverges. A general opening also needs a
scoped witness for occurrences in types.

For a visible package, `openVisible` applies the existing substitution
theorem twice. The first substitution replaces the witness under the
payload binder. The second replaces the payload at index zero.
`eraseOpenPack` proves that this is one lazy runtime let step. The
consistency proof retains the witness and field in `UPack`.
Its eliminator `UOpen` takes one parallel beta step. Both proofs apply when the payload is a closure
that captures a variable from the outer context.

A direct case on the private payload first takes the ordinary lazy-let
step. The case retains the witness binder around its arms. On a concrete
package it substitutes the witness in those arms. On a cast package it
first transports the witness and field to the declared schema. Each
suspended occurrence has its own runtime demand.

For the universal premise of existential congruence, the witness at
the source kind is available. At equal kinds, instantiate the forward
coercion with that witness. At different index or function kinds, first
reverse the universal coercion, then instantiate it and reverse the
payload coercion. Its source is now the original payload type. The
resulting payload has the same runtime erasure by reflexivity.
`DHCore.Dep.Preserve.Package` states this boundary.

For `N s = exists a. F s a`, `transportNewRep` weakens the
representational parameter coercion under the witness binder. Congruence
for `F` uses that coercion for its first argument and reflexivity for the
witness. The scoped transport theorem then supplies the target payload
and its runtime erasure. This construction needs the declared roles of
both constructors. Its test casts through the newtype around the
existential and observes a field of the transported payload.

At `-O2`, inlining a flag-tag helper can suppress the source equation of
its caller. In `repros/OptimizedFlagEquations`, the provider still exports
the helper equation but loses the list-producing caller equation. The
open client proof passes at `-O0` and with `NOINLINE` at `-O2`. The
same pragma on `existsFlagTag` keeps the kernel's erasure equations
available to downstream proofs.

## Matchability and inverse application evidence

A matchability operand is an ordinary type-level expression of kind
`KTy TMatchability`. Shift and substitution visit the flag before
entering the binder. Consistency erasure retains each flag at nominal
role. The importer recognizes `Matchability`, `M` and `U` by their
wired-in identities.

The checker can project either component of a nominal application
equality when both heads are rigid or have a checked matchable kind.
A datatype spine ending in `TCon` is rigid. A variable at an unknown
flag cannot establish injectivity. A checked matchable variable alone
cannot prove distinct outer type constructors for an omitted branch.
Forward application congruence keeps its existing typing and kinding
premises.

The two flag constructors form erased value-constructor group zero.
Declared datatype `d` occupies group `Succ d`. A strict matchability
case can use ordinary constructor reduction with two nullary branches.
The importer replaces the case binder with the known flag inside each
branch, including a branch supplied by a default.

## Easy

* **Intrinsic decision procedures.** `synth` returns either a type with a
  typing derivation, or a refutation of all derivations. The code is the
  same as an Agda checker: `foreach` arguments are the runtime values, and
  the derivation is an ordinary GADT value. It compiled on the first attempt.
* **Typing rules with term functions in indices.** The rule
  `TyTApp :: WfTy sig n t -> HasType sig n g e (TAll b) -> HasType sig n g (ETApp e t) (instTy b t)`
  uses the term function `instTy` directly. GHC certifies it as a source
  equation, so `test/Static.hs` can state and check a derivation for a
  concrete program at compile time.
* **Uniqueness of types** (`typeUnique`) is one line for each typing rule.
  GHC solves the equalities under `instTy` and `shiftTys` by congruence.
* **Interoperability.** `test/Main.hs` is an ordinary `GHC2024` module (no
  `-XDependentTypes`). It calls `synthClosed` and matches the retained field
  of `Typed` without problems.
* **Numerals.** `dependent-base` gives `Nat` a `Num` and a `FromNatural`
  instance, so `TVar 0` works in terms and in types.
* **Datatypes in the kernel.** Adding a signature, constructors, `case`,
  `let` and `fix` to the judgment, the checker (still sound and complete) and
  `progress` took one pass without compiler problems. Mutually recursive
  term functions (`shiftTy` with `shiftTys` over `List Ty`) are certified.
  The kind-polymorphic `LookupDec` with `foreach (x :: a)` works.
* **Type safety for the kernel.** Progress and preservation for System F
  with datatypes, `case`, `let` and `fix` are proved, and `eval` uses the
  proof, so its type states that a result has the type of the input. The
  certified source equations reduce on open terms in all lemmas, and the
  proofs are as in Agda or Coq, with `case lemma of Refl ->` for rewriting.
* **Proofs about de Bruijn operations.** `substShiftTy`
  (`substTy c s (shiftTy c t) = t`) and `shiftShiftTy` (two shifts commute)
  went through on the first attempt, with GHC reducing the certified
  equations on open terms. A false lemma fails with GHC-05617
  (`test/negative/NegBogusLemma.hs`).
* **Progress with canonical forms.** `progress` refutes impossible cases by
  `case d of {}` on a derivation whose indices conflict (a lambda at a
  datatype type). The pattern-match checker accepts these, and
  `-Werror=incomplete-patterns` stays on.
* **The kernel as a compile-time checker.** `accepts sig e :~: True` in a
  type makes GHC run the whole kernel (`synth` with its GADT derivations) in
  the closed evaluator of the type checker. It needs `-dynamic-too` (the
  evaluator loads `.dyn_o` files; without them: "cannot find object file"),
  and the arguments must use explicit `Zero`/`Succ`: a numeral at kind `Nat`
  is rejected (`repros/ClosedEvalNumeral/`). A false claim fails with
  GHC-83865 (`test/negative-ct/`).
* **Real Core as input.** The importer is ordinary Haskell against the GHC
  API. It builds kernel values and calls `synth` and `eval` directly, with no
  `-XDependentTypes`. On `importer/examples/Demo.hs` the kernel agrees with
  GHC on all 18 binding types at -O1, and evaluates the data values.

## Awkward

* **Scope-indexed syntax does not certify.** The first design used
  `Ty (n :: Nat)` with `TVar :: Fin n -> Ty n` and `TAll :: Ty (Succ n) -> Ty n`.
  The operations `shiftTy :: Fin (Succ n) -> Ty n -> Ty (Succ n)` and
  `substTy` did not get source tables, so the typing rules could not reduce in
  types. Two causes:
  1. Under `TAll`, the recursive call changes the type index (`n` to
     `Succ n`) and also changes the cutoff (`c` to `FS c`). A recursive call
     that passes the extra argument unchanged is certified; a changed one is
     not. On a plain type, a changed accumulator is certified. See
     `repros/PolyRecAccumNotCertified.hs`. Hypothesis (from a reading of
     `GHC.Tc.Gen.SourceTable`, not tested): the general path requires that a
     self call uses the same type arguments as the definition, and only the
     structural "mapper" path allows a changed index, but without changed
     extra arguments.
  2. A non-recursive function that matches on a `Nat`-indexed datatype gets
     no source table in the interface file. This holds for a nested type, a
     regular indexed type and a GADT, but not for a plain parameterised type.
     Other modules then cannot reduce the function in types at -O0. Our
     helpers `thickSucc`, `substVar` and `instTy` have this form. See
     `repros/NonRecIndexedNotCertified/`.

  We changed to plain de Bruijn syntax (`TVar Nat`), with scope as a typing
  premise (`WfTy`). This is also the design of the Lean 4 kernel. The cost is
  that well-scopedness is a proof obligation of the rules, not a property of
  the syntax.
* **Promotion of a dependent pair.** A datatype declaration is naturally an
  arity `k` with field types over `k` parameters:
  `MkDecl :: foreach (k :: Nat) -> List (List (Ty k)) -> Decl`. GHC cannot
  promote this constructor (GHC-83605), because the field type does not end
  in `k`. See `repros/PromotedRetainedField.hs`. The plain design avoids the
  problem.
* **Totality is not checked.** Haskell is lazy and partial, so
  `Typed a undefined` has the same type as a real result. "Sound by
  construction" holds only if `synth` is total. `-ddump-totality` on the
  current kernel gives:
  * `checked-structural`: `thick`, `thickSucc`, `shiftVar`, `substVar`,
    `nthTy`, `arrows`, `applyArgs`, `lookupUnique`, `typeUnique`,
    `pickAlt`, and the lemmas `thickShiftVar` and `shiftVarShiftVar`;
  * `unknown (mutual recursion)`: every function that is mutually recursive
    with its list version (`shiftTy`/`shiftTys`, `substE`/`substEs`, ...),
    `synth`/`check`/`checkArgs`/`checkAlts`, and the lemmas on lists. The
    source-table certifier accepts the same mutual recursion (it uses
    size-change termination), so the two checks disagree. In the System F
    version, before the list functions, `shiftTy` and `substTy` were
    `checked-structural`;
  * `unknown (higher-order type)`: `decEqNat`, `lookupDec` (their results
    contain refutation functions); `unknown (higher-order call)`: `decLt`;
  * `unknown (imports external function)`: `appStep`, `tappStep`,
    `lookupSize` and others that call a function of another module, although that function is
    `checked-structural` there. The totality result does not cross module
    boundaries.

  The tests force every derivation with `derivSize`. See
  Note [Forcing derivations] in `DHCore.Check` and
  `repros/TotalityVsCertification/`.
* **Source tables depend on the rest of the module.** `substE` and
  `substTE` (three arguments, matching on the third) got no source table
  until another function of the module called them. The same holds for a
  match on any argument but the first of a function with three or more
  arguments. The wrapper
  `betaE b e = substE 0 e b` that we added as a caller then got no table
  itself. The rules therefore use `substE` directly, and `betaE` stays as a
  caller. See `repros/UncalledNotCertified/` and
  `repros/WrapperNotCertified/` (not minimised: a smaller copy did not show
  the problem). To find the cause, we compared the `SourceTable` lines of
  `ghc --show-iface` across many variants; there is no flag that prints why
  a function is not certified.
* **Imported constants as indices.** `synthClosed sigBase e`, with the
  signature `sigBase` from another module, fails with GHC-83605 ("cannot use
  this expression as a retained index"), also at -O1. A lambda-bound
  signature works, so the test driver takes the signature as a parameter.
  See `repros/TopLevelConstantIndex/`.
* **The GHC API and dependent Core.** `compileToCoreSimplified` with
  `noBackend` stops with a "sorry" on a module with a retained argument and
  an indexed result type; the bytecode backend ignores -O. The importer uses
  the native backend with an output directory. See
  `repros/NoBackendDependentCore/`.
* **Equations published after Tidy.** GHC can add a source table to
  the interface after it produces the Core binding. For a dependent
  source module with an acyclic source graph, the importer can take
  both from a single compiler invocation. It checks the module, owner
  name, nominal table and type before it copies the table details. An old
  target interface cannot supply this evidence. See Note [Source
  tables published after Tidy] in `DHCoreHost.GhcExport`.
* **Optimised Core is less regular.** At -O2, specialisation makes a
  mutually recursive group (`times` and `six_$stimes`). The importer encodes
  a group as the fixed point of a tuple, so all bindings of the demo are in
  the subset at -O0, -O1 and -O2.
* **The signature is part of the trusted base.** The first version with
  datatypes did not check the signature. A field type with a free type
  variable (`MkDecl 0 [[TVar 0]]`) let a constructor hide a `Bool` and a
  case give it back as a `Nat`: `synth` accepted the program, and the
  checked preservation step of `eval` found the type change at the first
  step. Now `WfSig` is a judgment, `checkClosed` decides it before it
  checks the expression, and the importer checks the signature that it
  builds. See Note [Well-formed signatures] in `DHCore.Typing`, and the
  test "reject ill-formed signature".
* **Retained Givens between two variables.** A variable case of a de Bruijn
  lemma compares the variable `x` with the cutoff `c`, both retained. In the
  case `x == c`, GHC does not use the Given `x ~ c` under a term function
  (`thick c x`), and the proof fails with GHC-05617. With one erased side,
  GHC uses the Given, so each variable case is a helper with `forall x.`
  (Note [Erased variables in variable lemmas] in `DHCore.Lemmas`). See
  `repros/RetainedGivenCongruence.hs`.
* **Retained types in proofs.** The type lemmas recurse on types, so they
  take `foreach` arguments, but the types in a typing derivation are erased
  indices. The typing lemmas take the context and the expression as retained
  arguments, and recover the other types with `synth` and `typeUnique`
  (`allBodyOf`, `conArgsOf`). A kind-polymorphic `Is :: foreach (y :: a) ->
  Is y` is rejected (GHC-83605: a retained field needs a closed index type),
  so there is one copy for `Ty` and one for `List Ty`. See
  `repros/KindPolyRetained.hs`.
* **A retained constructor field and the order of parameters.** The first
  `EvalResult sig a e` (fields `StepsTo e v` and `HasType sig 0 [] v a`)
  failed Core Lint after desugaring, also without `-dcore-lint`. With the
  parameters in the order of their first use in the fields
  (`EvalResult e sig a`), it compiles. See
  `repros/RetainedFieldOrderLint.hs`.
* **Spurious warnings.** `preserve` matches nested constructors on the
  retained expression. GHC expands the equations to case trees, and warns
  (`-Winaccessible-code`) about generated alternatives, with generated names
  such as `__ak7u` and the location of the first equation.
  `DHCore.Preservation` turns the warning off. See
  `repros/GeneratedInaccessible.hs`.
* **Unbound names in types.** A term function that is not imported (for
  example `substParamsList`) is an implicitly quantified type variable in a
  signature, as in ordinary Haskell. The error then is a mismatch between
  `substParamsList ts fs` and `DHCore.Type.substParamsList ts fs`, far from
  the cause.
* **Size of the proof.** The preservation proof is about 1100 lines: 18 type
  lemmas with list versions in `DHCore.Lemmas`, order facts in
  `DHCore.Arith`, and 4 typing lemmas and `preserve` in
  `DHCore.Preservation`. It took less than an hour. Most lemmas went through
  on the first or second attempt; the compiler problems above took most of
  the time. Each lemma checks in a few seconds.
* **The spec changed for the proof.** The rule `TyCase` got the premise
  `WfArgs sig n ts k` (the type arguments of the scrutinee type are well
  formed). The other premises imply it in a well-formed context, but the
  proof needs the number of type arguments, and a regularity lemma would be
  longer.
* **List syntax.** `-XDependentTypes` implies `-XNoListTuplePuns`. Under it,
  `'[x]` is an error (GHC-52943); a promoted list is `[x]`, and the list type
  is `List a` from `GHC.List`. A module that wants `[a]` and `()` in types is
  easiest as an ordinary module.
* **Ambiguity check.** A signature such as
  `forall t. instTy (TAll ...) t :~: TAll (... (shiftTy 0 t))` fails the
  ordinary ambiguity check, because `shiftTy` is not injective. This is
  standard GHC behaviour.

## The second kernel

These notes are about `DHCore.Dep.*`, the kernel for dependent Core (slice 1
of PLAN.md).

* **Retained fields of GADT constructors.** A retained field must occur
  directly, or under one promoted constructor, in a result argument, and the
  other result arguments must be unchanged parameters (GHC-83605). A
  derivation such as `SubstAt` therefore holds retained copies (`IsTy u`,
  `IsNat m`) as ordinary fields, not `foreach` fields.
* **A list of nested lists.** A retained field of type `List Entry` cannot
  be the result index of its constructor (`IsCtx h`), although `List Ty`,
  `List Kind` and `Entry` can (`repros/RetainedNestedList.hs`). The same
  field with an equality to the index (`g :~: h`) is accepted, but we found
  that only later. The substitution lemma needs the context of each level,
  so each level of `SubstAt` holds the derivation of its replacement,
  weakened by the caller (Note [Substitution derivations] in
  `DHCore.Dep.Subst`).
* **Givens on retained variables.** Three forms occur in the proofs:
  1. Between two retained variables, a Given rewrites a derivation, but not
     a term function application (`repros/RetainedGivenCongruence.hs`).
  2. Between a retained variable and a constructor term (`t ~ TArr a b`,
     `k ~ KIdx d`, from a `Refl` of an equality test or of a view), GHC does
     not use the Given at all, also outside a term function
     (`repros/RetainedReflGiven.hs`).
  3. A match on a retained value in an equation or a dependent case refines
     the types of the other arguments correctly.
  The original application checker used separate views to refine the
  function's type. On compiler `72a72fbbf7`, matching the retained type
  field of `Synth` directly refines its typing derivation in the term,
  type, and coercion application rules. The variable cases of the
  substitution lemma still use helpers with an erased variable.
* **Dependent case on a retained value.** A `case` on a retained value
  must have one alternative for each constructor, with variables as
  fields. In equations, a wildcard pattern for a retained argument expands
  to all constructors, and `case x of {}` in such an equation is copied
  into each expansion; it then gives `-Wincomplete-patterns` errors for the
  expansions where `x` is inhabited (`repros/EmptyCaseExpansion.hs`).
  Naming the constructor in the equation avoids this.
* **Junk values.** The substitution of the kernel has three replacements
  (Note [Substitution with three replacements] in `DHCore.Dep.Syntax`), and
  the unused ones are junk. A right-hand side cannot use a top-level
  constant for the junk (`repros/ConstantInRhsNotCertified/`), so the
  functions and the step rules write `TCon Zero []` out.
* **Names in types.** Under `-XDependentTypes`, a lowercase type variable
  with the name of a term in scope is that term: `cos` in a GADT signature
  is the `cos` of the Prelude (GHC-68947). The coercion lists are `kos`.
* **A retained binder has any type of kind `Type`.** Pico's relevant
  Pi binds a term of any type of kind `Type`. `KPi` and `TyLamR` kind
  the domain at `KType`. Slice 6a removed `IdxDecl` and `KIdx`, so
  `KTm` and `KVarR` do not require an index datatype. Any expression or
  retained variable of a type `a` of kind `KType` has kind `KTy a`,
  including a retained variable of function type. A call with a variable
  head is `TTm` of the call, so `CoCall` covers it. `useF` in
  `importer/examples/DepLazy.hs` is the acceptance case.
* **The Core of the fork at -O0.** Small retained functions are inlined:
  `tagSucc n = tag (S n)` becomes a retained match on the constructor tree
  `S n`, and `tagDouble n = ... tag (double n)` becomes a lambda applied to
  a computed argument, with the call `double n` in a type (`TermAppTy`).
  A function such as `isZero :: foreach (n :: Nat) -> Bool`, whose binder
  is not in the result type, gets an ordinary arrow and an ordinary case.
* **Size.** The second kernel is about 3,900 lines: syntax and judgments
  760, type lemmas 460, contexts and type reconstruction 320, weakening 360,
  substitution 740, progress, preservation and the evaluator 530, and the
  checker 760. The dependent importer and its driver are 680 lines. Most
  compile errors came from the Given forms above, not from the proofs.

### The push into a GADT constructor

Pico's `S_KPush` (section 5.9, Figures 5.7 and 5.14) builds the coercion for
each argument of the constructor. It instantiates the type of the
constructor with the coercion of the cast: `build_kpush_co(κ@(nths η); ψ)`.
The argument kind of the result (`argk`) casts each argument. A coercion
argument `γ` becomes `sym (argk1 η) # γ # argk2 η`
(`cast_kpush_arg`).

Since Slice 9b-1 step 5, nominal `SPush` follows Pico's `build_kpush_co`
directly, with no symbolic `CoField` or `CField` primitive:

* `conPushTy ks slots` and `slotsPushTy slots` in `DHCore.Dep.Ends` encode
  the constructor telescope type using the existing type formers (`TAll`,
  `TCoArr`, `TArr`, `TPi`). `SEqR (MkEqn l r)` encodes its two sides as two
  curried `TArr` domains so `CoDom` and `CoCod` project both sides without
  pushing a scope entry; `SPrimField` is skipped because `TPrim p` carries no
  parameters.
* `kpushParams` instantiates the closed seed
  `CoRefl (substParams [] (conPushTy ks slots))` with `CoInst` and
  `CoNth i co` across all datatype parameters. Using the closed seed keeps
  `stepWk`, `stepSubst`, `rxStep`, and `stepStrengthenShift` free of
  `WfSig sig`.
* `kpushXs`, `kpushKos`, and `kpushEs` step the resulting coercion across the
  slots with existing coercion constructors (`CoInst`, `CoInstR`, `CoCoInst`,
  `CoAllDom (RCoSub _)`, `CoCoArrL (RCoSub _)`, `CoCoArrR (RCoSub _)`,
  `CoDom`, `CoCod`, `CoPiDom`, `CoGRefl`, `CoGReflFun`, `CoSym`, `CoTrans`,
  `RCoSym (RCoSub _)`).
* `SPush` carries `Lookup sig d (MkDecl ks cs)` and `Lookup cs j (MkCon
  slots)` alongside `FieldsReady ELit (slotOrder slots) es`, `CoHas sig g co
  u1 u2`, and `tConSpine u2 :~: IsConSpine d ts'`.

Representational `SPushRCon` keeps the symbolic slot coercions `CoFieldR`
and `RCoField` (`CFieldR` and `RCField`), because representational and
phantom datatype parameters cannot be decomposed into nominal `CoNth`
coercions. `DHCore.Dep.Complete` handles `CFieldR` and `RCField` through
role-aware parameter joinability (`joinRoleSubstParams`).

Since Slice 9b-1 step 4, `Step` is contextual (`Step sig g e e'`) and
carries coercion typing premises on the push and cast rules (`SPush`,
`SCastCon`, `SPushRCon`, `CRVNew`, `CRVCast`, `SPushRTApp`, `SPushRTAppK`,
`SPushRTAppArr`, `SLitCaseCast`, and `FieldDropsCast`), together with
`SameKindTag` on cast-package observations (`CastWitness` and the five
package-cast step rules). Unconditional endpoint uniqueness (`coUnique` and
`rcoUnique`) identifies the target spine and binder kinds directly from
those premises in every context `g`. Therefore `preserveOpen` in
`DHCore.Dep.Preserve` drops `NoCoer g` and proves Pico's Theorem C.46 in
every context.

### Constructor arguments carry their telescope order (tags)

A constructor of the second kernel is a telescope (`List Slot` in
`DHCore.Dep.Sig`): existential types, equations and fields in source
order, as in Pico. A construction `ECon d i ts ord xs kos es` gives the
three argument lists in that order and carries the tags of the telescope
(`ord`, a `List SlotTag`). The map to Pico's argument vector `psi` of
`K tau psi` is the interleave by `ord`: take the next element of `xs` at
`TagTy`, of `kos` at `TagCo`, and of `es` at `TagTm`. The typing rule
ties `ord` to the telescope (`slotOrder`), so typed constructions cannot
disagree with it.

The tags are in the term because coercion erasure for consistency
(section 5.10) is untyped and has no signature: the match step and the
push apply the arguments in telescope order, so the erasure must see
that order without the signature. With three grouped lists and no tags,
a match would apply its alternative in telescope order but erase it in
grouped order, and the parallel step for a match would not hold.
Mismatched tags truncate in the step and in erasure alike, so
`stepPar`, completeness and `proIndex` need no premise that ties `ord`
to the lengths of the lists. With one `List CArg` instead of three
lists and tags there would be no such terms; the tags keep the argument
sorts separate, as in the fork's Core. The importer builds the slots of
an ordinary constructor from `dataConFullSig`, in its grouped order.
For a retained constructor it reads the retained field binders
(`dataConRepArgBinders`) and the telescope coercions (`dcTeleBndrs`,
flip 6) instead, so the slots follow the source order; in both cases
`ord` is `slotOrder` of the result, and the worker and alternative
arguments are consumed in that order. A partial application of a
retained constructor is outside the subset for now (its missing field
types mention the retained fields before them).

A retained field slot (`SRField (TCon d [])`) also gets a position. A
later slot type mentions the field through that position, as in Pico,
where the telescope binds each retained argument for the types after it.
The environment of a slot type holds the parameters, the existential
types and the forms of the retained fields before the slot (`envTys` in
`DHCore.Dep.Sig`, with `envTysFrom` for the same entries grown one at a
time). An alternative binds a retained field with `TPi`. `CoField`
carries the full coercions and fields of its construction and their
`SlotsOk` derivation, so its right type can use the forms of the pushed
fields, and the consistency proof gets the form of each retained field
from its typing (`reflectIdx`). The push is Pico's `build_kpush_co`
(section 5.9) in this form: each later slot is transported over the
casts of the earlier fields by its own `CoField` coercion.

### Omitted alternatives (EAbsurd)

GHC Core allows a `case` without the alternatives that the equations of a
GADT make impossible. For example, `headV :: Vec a (S n) -> a` has no `VNil`
alternative, because its equation would be `S n ~ Z`, and `TB Nat` has no
`MkTB` alternative, because its equation would be `Nat ~ Bool`. Pico requires
exhaustive alternatives (`Ty_Case`, section 5.6.5). The kernel gets the
form `EAbsurd r co`, of type `r`, when `co` relates two types with distinct
outer heads (`Apart` in `DHCore.Dep.Typing`): distinct promoted constructors
(`ApartPro`), distinct type constructors (`ApartCon`, including newtypes vs
their representations nominally), or distinct type-former heads (`ApartHead`,
such as `TArr` vs `TCon`). The importer fills an omitted alternative with
`EAbsurd` only when it can build such a coercion from the nominal equalities
in scope, via symmetric/transitive closure and `CoNth`/`CoDom`/`CoCod`
decomposition. If it cannot, the binding is outside the subset.

`EAbsurd` has no step, and it adds no axiom. Progress for a closed
`EAbsurd` uses nominal consistency: by nominal completeness (`completeN`),
the erasures of the two types of a closed nominal coercion are `ParNom`-joinable.
`ParNom` keeps every outer head (including newtype heads), so joinable types
cannot have distinct promoted constructors, distinct type constructors, or
distinct type-former heads (`absurdClosed` in `DHCore.Dep.Complete`, matching
section 5.10.4, Lemma C.72). So no closed `EAbsurd` is well typed.

### Source-table families as functions, without axioms

The fork gives a certified top-level function `f` a closed family `T:f`
and an axiom `D:T:f`, and Core casts by the axiom instances. The thesis does
not use families or axioms in Pico. Section 8.1.2: "In my case, I would
support type families via compilation into those more primitive forms"
(λ-abstractions and case expressions). Section 8.1.3: "Pico, in contrast,
has no built-in support for axioms. One could try adding axioms as global
coercion variables available in every context, but that would interfere
with the current consistency proof (Section 5.10)".

So the importer translates `T:f` and each term reference of `f` to the
definition of `f` (an `EFix`), and each axiom instance to a chain of
`CoStep` coercions that it finds with fuel. The kernel checks each step.
The kernel thus derives each equation that the program uses from the body of
the function. This also checks the certification of the fork: an equation
that does not follow from the body gives no chain, and the binding is
outside the subset. An equation as a trusted input would not be safe,
because Core identifies a call with its family application (the type of
`(\n1 -> ...) (plus n m)` is `Tag (T:plus n m)`), so a wrong equation
`T:plus Z m = Z` with a retained match on `plus Z m` relates `m` and `Z`.

### Consistency: the thesis proof, with two changes

Slice 3 adds a congruence into function calls, so the confluence argument
of slice 1b (a deterministic step at the positions of the congruences) no
longer applies. The kernel now follows section 5.10 of the thesis:
coercion erasure (`DHCore.Dep.Erase`), the parallel rewrite relation and
its confluence (`DHCore.Dep.Par`, Lemmas C.51 and C.54, by the complete
development), and completeness (`DHCore.Dep.Complete`, Lemma C.62). Two
parts differ from the thesis.

* Erasure also drops the type arguments of a constructor. Definition C.47
  keeps them, and the case S_KPush of Lemma C.62 relates the old and the
  new type arguments by the induction hypothesis on the coercion of the
  push, which is a premise of Pico's step. The kernel's step is untyped
  (`coRight`), so it has no such premise; without the type arguments, a
  push step does not change the erasure.
  Erasure keeps every binder (one namespace), drops casts, and makes each
  coercion the constant `bullet`. So `erase (reflect e) = erase e`
  (`eraseReflect`: a vanilla constructor and its promoted constructor erase
  to the same `UCon`, and `ETy t` erases to `erase t`) and
  `erase (unreflect t) = erase t` (`eraseUnreflect`), by the definitions.
  The step of a type application substitutes `unreflect t`, so the second
  identity gives the parallel beta step.
* Casting a lambda value downgrades the nominal cast to a representational
  cast (`SCastLam :: LamValue v -> Step sig (ECast v co) (ECastR v (RCoSub co))`),
  which is a value (`CRVLam`) and reuses the four representational
  lambda-push rules on elimination (`SPushRApp`, `SPushRAppR`,
  `SPushRTApp`, `SPushRCoApp`). This differs from Pico (Eisenberg's
  thesis, section 5.7, `S_PushRel`), which defines separate nominal and
  representational push rules for lambdas. Downgrading via `RCoSub` keeps
  only one set of lambda-push rules and avoids a separate nominal
  coercion decomposition for function types, while preserving zero-step
  type erasure (`SimZero`) and unlocking higher-order (`NoTmTy`) fields
  in algebraic datatype constructors (`CField`, `CFieldR`, `RCField`,
  `WfSlotsField`, `WfSlotsEq`).
* Pushing a nominal cast into a constructor (`SPush`) and refuting closed
  `EAbsurd` need nominal head consistency (`closedCon` and `absurdClosed`
  in `DHCore.Dep.Complete`). With two-polarity parallel reduction
  (`ParNom` and `ParRep` below), `completeN` proves `JoinNom` directly
  without a separate `Agree` judgment or `NomJoin` wrapper: `ParNom` keeps
  every rigid outer head (`UNode`, `UCon`, `UNom`) unchanged, so `JoinNom`
  gives `closedCon`, `proIndex`, and `absurdClosed` directly for all kinds.

### Congruence into calls: application congruence only

GHC Core rewrites an argument of a call in a type with `TyConAppCo` on the
family `T:f` (for example `T:plus co <m>` in `append`, also with two
non-reflexive arguments and with nested calls). The kernel's coercion
`CoCall f cos` relates the call of `f` at the canonical expressions of the
left types of `cos` to the call at their right types (`CCall`). It is
Pico's application congruence (`Co_AppRel`, `Co_AppIrrel`, section 5.8)
iterated over the arguments, with a reflexive function. Its completeness
case needs only the congruence of application in the parallel rewrite
relation (`joinApply`), and its `Agree` case is two index forms.

The importer refuses a reflexive `Type`-kinded argument of a
`TyConAppCo` on `T:f` (the binding is reported as SKIP with that
reason): a shape with no argument form in `CoCall`, whose arguments are
coercions at index kinds.

Pico's case congruence appears in Figure 5.8, page 108. A proof relates
the result annotations, the two scrutinees, and each pair of alternatives.
Both reconstructed cases must typecheck. Section 5.5.1 represents pattern
binders with lambdas in the alternatives. The kernel follows this form
in `CCase`. Its retained variant `CCaseR` also checks the saved index and
refinement coercion at each endpoint. Completeness lifts the scrutinee
and alternative joins through `UCase` or `UCaseR`. A cast by either proof
takes zero runtime steps. The pinned compiler has no `Coercion`
constructor for case congruence. The native importer checks case terms.
General lifting through expression binders remains separate.

### Relevance in types: an entry form, not a context invariant

Slice 6a changed the details below. `KIdx d` and `IdxDecl` no longer
exist. `relCtx` turns a type variable of kind `KTy a` into `ETypeR a`.
The argument against the retained entry stays valid in this form.

Pico checks the expressions of types and the premises of coercions in
`Rel(Γ)` (thesis, section 5.3), so a type variable can occur in an
expression only there. The kernel types the expression of `KTm` and the
reduct of `CStep` in `relCtx g`. `relCtx` turns a type variable of the kind
`KIdx d` into a new entry form `ETypeR d`, with its own variable rules
(`KVarTR`, `TyVarTR`).

The alternative was to turn it into a retained entry `ERet (TCon d [])`.
Then relevance weakening (`relWk`: a derivation in `g` holds in
`relCtx g`) must turn `KVarT` into `KVarR`, which needs `IdxDecl sig d`, and
a lookup does not carry it. That needs a well-formedness invariant of the
context (each index kind in it is an index datatype), and the substitution
lemma would thread it through every case. The entry form needs no evidence:
a substitution for an `ETypeR` variable carries the kinding of its type and
the typing of its canonical expression (`HitTypeR`), so the lemma needs no
`reflectKind` there. The cost is one more case in each function on entries.

Relevance weakening goes under binders, and a binder of the derivation
stays irrelevant, so the lemma is stated for a relation `Relax g g'` (some
type variables of index kinds in their relevant form), not only for
`g' = relCtx g`. Two related contexts have the same `relCtx`, which gives
the cases of `KTm` and `CStep`.

### A possible gap in the preservation proof of Pico

This is a possible gap, not a confirmed error. We found neither a
counterexample nor the argument that closes it. The quotes come from a text
extraction of the thesis (Eisenberg, *Dependent Types in Haskell: Theory and
Practice*), so the symbols are approximate.

* `Ty_Case` (section 5.6.5, Figure 5.6) types the alternatives against the
  scrutinee: the premises are "Σ; Γ ⊢ty τ : σ" and "∀i, Σ; Γ; σ ⊢^τ_alt
  alt_i : κ", and the conclusion is "Σ; Γ ⊢ty case_κ τ of alt : κ". The
  superscript τ is the scrutinee.
* `Alt_Match` (section 5.6.5, appendix B.2) types the body of an
  alternative at "Π∆3, c:τ0 ∼ H{σ} dom(∆3). κ", where τ0 is the scrutinee.
  So the type of the coercion argument of an alternative mentions the
  scrutinee.
* `S_Case_Cong` (section 5.7.3) steps the scrutinee and keeps the
  alternatives: "Σ; Γ ⊢s σ −→ σ′" gives "Σ; Γ ⊢s case_τ σ of alt −→ case_τ σ′
  of alt".
* The proof of preservation (Theorem C.46, appendix C.9) says only "Case
  S_Case_Cong: By induction."

The induction hypothesis gives the type of σ′. The alternatives were
checked against σ, but after the step they must check against σ′. That needs
a lemma that the alternative judgment stays valid when the scrutinee steps:
a coercion σ′ ∼ σ must be composed into each `c`. We have not found where
the thesis states or proves such a lemma.

The kernel avoids the question. A retained match `ECaseR i e co r alts`
types its alternatives against an index `i`, and carries a coercion
`co : i ~ reflect e` (`TyCaseR` in `DHCore.Dep.Typing`). The step of the
scrutinee (`SCaseRScrut` in `DHCore.Dep.Step`) extends the coercion to
`CoTrans co (CoStep e e')`, so the alternatives and `i` do not change. The
preservation case is `caseRScrut` in `DHCore.Dep.Preserve`. The importer and
the checker give `i = reflect e` and `co = CoRefl i`.

### `WfSig` is wider than Pico's `Sig_ADT`

Pico checks each declaration of the signature in the prefix of earlier
declarations (`Sig_ADT`, thesis section 5.4.1). The kernel has
`WfSig sig = WfDecls sig sig`. It checks each declaration against the whole
signature. This is a wider form. Mutually recursive datatypes and families
need it, because a declaration can mention a later one. It is a deviation
from Pico.

### The design of `CoHas` and `RCoHas`: unkinded endpoints

The rules of `CoHas` and `RCoHas` (`DHCore.Dep.Typing`) give the two
endpoints of a coercion. They do not check the kinds of all endpoints. For
example, `RCoArgsPhant` accepts any two types. (`CRefl`, `RCRefl`, `CCon`,
`CPro` and `RCCon` carry kinding premises since Slice 11c.) Pico's rules carry kinding premises. The kernel instead
checks endpoint kinds only in selected rules. Today these rules check
endpoint kinds or types:

* `TyCast` and `TyCastR` check the right endpoint at `KType`. The left
  endpoint is the type of the cast expression. `TyCastPrim` and
  `TyCastRPrim` fix the right endpoint to a primitive type `TPrim p`.
* `TyCaseR` checks the left endpoint `i` at `KTy (tConApp d ts)`. The
  right endpoint is `reflect e` from the typed scrutinee `e`.
* `CFamilyCong` checks `KArgs` on both argument lists `as` and `bs`.
* `CApp` and `RCApp` check `HasKind` on both application endpoints.
* `CCase` and `CCaseR` check `HasType` in `relCtx g` on both complete case
  terms.
* `CAllFunBody`, `CAllIndexDom`, and `CAllFunFlag` check `HasKind` at
  `KType` on both `TAll` endpoints.
* `CExists` and `RCExists` check `HasKind` at `KType` on both `TAll`
  endpoints of their coercion premise.
* `CPi`, `CPiD`, `RCPi`, and `RCPiD` check `HasKind` at `KType` on the
  domain endpoint(s) and both codomain endpoints.
* `RCPackKind` and `RCPackField` check both `TExists` endpoints of their
  `RCoHas` premise (left via `HasType` of `EPack`, right via `HasKind`).
* `CGRefl` checks the left endpoint `t` at `KTy a1`, which gives the left
  endpoint `a1` of `co`, but omits a kind check on the right endpoint `a2`.

These rules use a `CoHas`, `RCoHas`, `CoArgs`, or `RCoArgs` premise and do
not check the kinds of its endpoints:

* `KCast` checks only `HasKind` on `t`. It does not check the `TAll`
  endpoints of `rco` or the output kind `KFun m1 k1a k1b`.
* `TyCoApp` and `TyCoAppR` take the endpoints from the `TCoArr` or
  `TCoArrR` type of the function.
* `TyAbsurd` checks only the result type `r`.
* `SlotsEq` and `SlotsEqR` take the endpoints from the instantiated `SEq`
  or `SEqR` slot of the constructor.
* Structural and conversion rules: `CSym`, `CTrans`, `RCSym`, `RCTrans`,
  `RCSub`, `CoArgsCons`, `RCoArgsNom`, and `RCoArgsRep`.
* Congruence rules without full endpoint kinding: `CArr` (checks `mf`
  only), `CAll` (checks `mf` and `k` only), `RCArr` (checks `mf` only), and `RCAll` (checks `mf` and `k` only).
* Projection, instantiation, and push rules: `CAppL` and `CAppR`
  (`MatchHead` checks a head kind only in `MHTyped`), `CNthCon`,
  `CNthPro`, `CField`, `CFieldR`, `CPiDom`, `CDom`, `CCod`, `CInst`
  (checks `t` only), `CCoArrL`, `CCoArrR`, `CAllDom`, `RCCoArrLR`,
  `RCCoArrRR`, `RCFunDom`, `RCFunInst` (checks `e` only), `RCDom`,
  `RCCod`, `RCInst`, `RCInstK`, `RCInstArr` (check `t` only), `RCPiDom`,
  `RCInstR` (checks `e` only), `RCCoInst`, `RCCoInstR`, and `RCField`.

Invariant: each rule that consumes a coercion and introduces a new type or
kind must check the kinds of the endpoints that it uses. A new rule
without that check can accept an ill-kinded endpoint. Slice 11c adds
Pico's kinding premises.

### What the erasure for the consistency proof drops

The erasure `eraseTy` and `eraseE` (Note [Erased terms] in
`DHCore.Dep.Erase`) is coarser than the erasure of the thesis
(Definition C.47). It drops:

* every cast and every coercion (a cast is its body, and a coercion is
  `uBullet`);
* every type annotation: the domain of a lambda, the kind of a type
  abstraction, the result type of a case, and the type arguments of a
  constructor;
* the visibility of a lambda, and the index, the coercion and the result
  type of a retained match (`ECaseR`), which leaves its scrutinee and its
  alternatives.

The erasure of a type keeps the visibility class, the matchability and the
existential flag of a binder. Two different terms can have the same
erasure. The proof needs only that a step of
the kernel maps to at most one step of the erased calculus (`eraseStep`).

### Confirmed gap in the type-erasure theorem of Pico

Direct inspection of Eisenberg's thesis PDF (pages 100, 131, 261, and 262)
confirms a gap in the untyped statement of Theorem C.83.

* Rule `S_BetaIrrel` (section 5.7.2, page 100) steps
  `(λa:_Irrel κ. v1) {σ2} -> v1[σ2/a]`. The rule has no typing premise.
* Theorem C.83 (Type erasure, page 262) states: if `Σ; Γ |-s τ -> τ'`, then
  `[[τ]] -> [[τ']]` or `[[τ]] = [[τ']]`. The statement has no typing premise on
  `τ`.
* The proof of case `S_BetaIrrel` (page 262) invokes Lemma C.81 (Irrelevant
  expression substitution, page 261). Lemma C.81 states: if `Σ; Γ |-ty τ : κ`
  and `a:_Irrel κ' ∈ Γ`, then `[[τ[σ/a]]] = [[τ]]`. Its proof proceeds by
  induction on the typing derivation, because `Ty_Var` excludes `a`.
* The untyped statement of Theorem C.83 has a counterexample. Take the ill-typed
  term `τ = (λa:_Irrel Type. λb:_Rel Type. a) {Type}`. The body
  `λb:_Rel Type. a` is a value, so `S_BetaIrrel` derives
  `Σ; ∅ |-s τ -> (λb:_Rel Type. Type)`. By Figure 5.19 (page 131),
  `[[τ]] = λb. a`, which is an expression value and does not step (Lemma C.85).
  Meanwhile `[[τ']] = λb. Type`, which is not equal to `λb. a`.

Adding the typing premise `Σ; Γ |-ty τ : κ` repairs Theorem C.83. Theorem C.86
(page 264) already carries `Σ; Γ |-ty τ : κ`, so its proof remains valid. The
kernel states forward simulation with the typing premise:
`DHCore.Dep.EraseThm.Step.eraseStep` takes a `HasType` derivation.
`DHCore.Dep.AppendixC.C83Counterexample` mechanizes the exact kernel
counterexample (`c83UntypedStep`, `c83IllTyped`, `c83EraseNotEq`,
`c83EraseNotStep`, `c83EraseNotStepsTo`, and `c83UntypedC83False`), proving
inside the kernel that the untyped statement of Theorem C.83 is false and that
the `HasType` premise on `eraseStep` is strictly necessary.

### Confirmed gap in application inversion (Lemma C.30)

Direct inspection of Eisenberg's thesis PDF (pages 92 and 226) confirms a gap
in the unrestricted wording of Lemma C.30 (Application inversion).

* Lemma C.30 (page 226) states: if `Σ; Γ |-ty τ (ψ0, ψ1) : κ`, then
  `Σ; Γ |-ty τ ψ0 : Π?Δ. κ0`, `Σ; Γ |-vec ψ1 : Δ`, and
  `κ = κ0[ψ1 / dom(Δ)]`.
* Section 5.6.1 (page 92) explicitly allows Haskell's polymorphic bottom type
  `Πa:_Irrel Type. a`. Let `Γ = [f :_Rel (Πa:_Irrel Type. a)]`, `ψ0 = ∅`,
  and `ψ1 = [{Type -> Type}, Type]`. Then `Σ; Γ |-ty (f {Type -> Type}) Type : Type`
  derives from `Ty_AppIrrel` and `Ty_AppRel`.
* By Lemma C.28 (Vector lengths), any telescope `Δ` checking `ψ1` has length
  `2`, so `Π?Δ. κ0` has two outer quantifiers. By Lemma C.20 (Determinacy),
  `f` has the unique type `Πa:_Irrel Type. a`, whose body is the type variable
  `a` and has only one outer quantifier. No such `Δ` and `κ0` exist.

Every use of Lemma C.30 in the thesis (Lemma C.41, Lemma C.60, preservation
case `S_KPush`, and consistency) relies on one of two sound statements, both
proved in `DHCore.Dep.AppendixC.AppSpine`:

* **Unconditional step-by-step inversion (`appSpineInvertSteps`,
  `appSpinePrefixType`).** Every typed spine `f (args0, args1) : r` splits
  into a well-typed prefix `f args0 : t0` followed by a typed single-step
  chain `AppStepChain` through `args1`.
* **Known-telescope inversion (`appSpineInvertKnown`).** When `f args0`
  already has a manifest telescope type `exprTeleTy ds r0` of length matching
  `args1` (as for every type-constant head `H {τ}` in C.41, C.60, and
  `S_KPush`), `args1` checks against `ds` (`ExprTeleVecOk`) and
  `r :~: applyExprTeleVals ds args1 r0`.

`DHCore.Dep.AppendixC.AppSpine` also mechanizes the exact counterexample
(`c30CtxWf`, `c30HeadTyped`, `c30AppTyped`, and `c30UnrestrictedFalse`),
proving inside the kernel that the unrestricted statement of Lemma C.30 is
false.

### Representational coercions are a second judgment

Pico omits roles (thesis, section 5.1.4) and assumes that every coercion
used in a type is nominal (section 4.4.3). Its candidate is two kinds of
cast, tracked separately. `CoHas` stays the nominal judgment, unchanged,
so `Agree`, `Apart` and the existing proofs keep their statements. A
representational judgment (`RCoHas`) gets the newtype axiom (`RCNew`),
reflexivity, symmetry, transitivity, nominal lifting (`RCSub`),
congruence under function formers (`RCArr`, `RCAll`, `RCPi`) and at type
constructor roles (`RCCon` with `RANom`, `RARep`, `RAPhant`), arrow and
dependent-function decomposition (`RCDom`, `RCCod`, `RCInst`, `RCPiDom`),
and a cast form that no nominal consumer accepts: not `CoNth` at an index
argument, not `Apart`, and not the refinement of a retained match. This
ranks above a role-indexed judgment of the System FC kind for this
kernel.

Two metatheory choices improve on the initial sketch (and generalize nominal
equations from index kinds to all `WfKind`, including `KType`):

* **Role-independent erasure with `UNom` barrier and two-polarity fuel-free
  parallel reduction (`DHCore.Dep.Erase`, `DHCore.Dep.Par`).**
  `eraseTy` takes no `RoleTable`: `TCon d ts` erases to `UNode 0 d (eraseTys ts)`,
  and `TCoArr t1 t2 b` wraps its nominal equation endpoints in a dedicated
  barrier `UNom` (`UNode 4 0 [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)]`).
  `DHCore.Dep.Par` defines two parallel rewrite relations:
  - `ParNom` (nominal polarity): beta/case/fix steps on expressions, no newtype
    unfolding, and no phantom erasure. Every outer type head (including newtypes)
    is rigid.
  - `ParRep sig rt` (representational polarity): adds one-layer parallel newtype
    unfolding (`PRNew`) and role-indexed argument stepping (`PRNodeData` via
    `ParRole`), steps `UNom u` strictly by `ParNom` (`PRNom`), and keeps all
    expression heads (`ExprHead`) inside `ParNom` (`PRHead`) so beta reduction
    never leaks `PRNew` into `UNom`.
  Both `ParNom` and `ParRep sig rt` have unconditional complete developments
  (`devNom`, `devRep`) satisfying the Takahashi triangle property (`triangleNom`,
  `triangleRep`), giving fuel-free confluence even for recursive newtypes
  (`Rec = Rec -> Bool`, `Loop a = Loop a`) via `dependent-math`'s
  `triangleToConfluentR` and `joinTransR`.
* **Unified `completeN`/`completeR`, least sound role table, and `KType`
  equations (`DHCore.Dep.Complete`, `DHCore.Dep.Roles`).**
  `completeN` proves `JoinNom` directly (eliminating `DHCore.Dep.Agree` and
  `NomJoin`), while `completeR` proves `JoinRep sig rt`. Projecting `UNom` out
  of `JoinRep` (`nomJoinFromRep`) proves `CCoArrL`/`CCoArrR` at every kind
  (including `KType`), and `joinRoleSubstParams` at `RNom` proves `CFieldR`
  for every `SEq` slot (because `RolesSig` enforces `RoleTy ... RNom` on both
  sides of every constructor equation, guaranteeing no `RRep`/`RPhant`
  parameter occurs inside `UNom`). `DHCore.Dep.Roles.inferLeastRoles`
  constructively infers the unique least sound role table of any `WfSig sig`
  via `dependent-math`'s `InvFiniteHeightSystem`.
* **Nominal arrow/quantifier congruence and decomposition.**
  `Co` / `CoHas` include `CoArr` (`CArr`), `CoAll` (`CAll`), `CoPi` (`CPi`),
  `CoDom` (`CDom`), `CoCod` (`CCod`), and `CoInst` (`CInst`), covering nominal
  `FunCo`, `ForAllCo`, `DepFunCo` (reflexive domain), `SelCo:Fun`, and `InstCo`
  in GHC Core.
* **Representational casts, values, and push rules (`ECastR`).**
  A representational cast `ECastR v rco` is a value (`VCastR`) when `v`
  is a lambda (`CRVLam`) or when `v` is a constructor of datatype `d`
  cast to a different type constructor `d'` (a newtype, `CRVNew`). Any two
  stacked casts compose before congruence or constructor push via four
  general rules: `SCastTrans` (`ECast (ECast e c1) c2`), `SCastNomR`
  (`ECast (ECastR e r1) c2`), `SCastRNom` (`ECastR (ECast e c1) r2`), and
  `SCastRTrans` (`ECastR (ECastR e r1) r2`). `SCastCong` and `SCastRCong`
  require `isCast e :~: False` so step evaluation stays deterministic
  (`stepUnique`), and `ECast`/`ECastR` weights (`2`/`1`) keep all four
  fusion rules zero-step under erasure (`SimZeroW`).
  When an `ECastR` of a constructor targets the same algebraic datatype
  `d`, `SPushRCon` pushes `RCoField` into fields and `CoFieldR` into
  equation slots (`EqSlotAt` accepts equation slots at any well-formed kind,
  including `KType`). Eliminations of a cast lambda push the cast
  through the application (`SPushRApp`, `SPushRAppR`, `SPushRTApp`,
  `SPushRCoApp`), using `CoCoArrL` and `CoCoArrR` to project the
  endpoints of a `TCoArr` coercion at any kind. `completeN` and
  `completeR` are mutually recursive because `CFieldR`, `CCoArrL`, and
  `CCoArrR` extract `JoinNom` from `JoinRep`, while `RCSub` lifts `JoinNom`
  into `JoinRep`. `Check.hs` threads `CheckRoles sig` (`NoRoles` during `wfSig`,
  `WithRoles` via `inferLeastRoles` for closed expression and coercion
  checking) so signatures need no role table before well-formedness.

### Type erasure with value type lambdas (thesis 5.11)

In Pico (Eisenberg's thesis, section 5.11), irrelevant lambdas step under
their binder, so Figure 5.19 erases irrelevant abstractions completely and
retains coercion abstractions as 0-bit markers (`λ•. e` and `e •`). The
second kernel keeps `ETLam` as a value (`VTLam`), matching lazy GHC Core
type abstractions. `DHCore.Dep.EraseThm` therefore erases `ETLam`/`ETApp`
to 0-bit markers `RBox`/`RUnbox` with no type payload (the same treatment
as `ECoLam`/`ECoApp` -> `RCoLam`/`RCoApp`), while erasing all types, type
arguments, coercions, nominal casts (`ECast`), and representational casts
(`ECastR`) completely. Every cast and push rule erases to zero runtime
steps (`SimZero`), `irrelSubst` proves that well-typed expressions do not
depend on erased `EType` or `ECoer` binders at run time, `eraseStep` /
`eraseSteps` prove forward simulation (Theorem C.83), `rStepNotValue` proves
expression redexes (Lemma C.84), `typesDoNotBlock` proves that types do
not prevent evaluation (Theorem C.86), and `reflectStep` / `reflectSteps`
prove converse erasure simulation (System DC, Lemma 5.13): every erased step
or multi-step reduction from `eraseTerm e` is matched by a finite typed
reduction sequence `StepsTo sig e e'` ending at the same erased term,
justified by the strictly decreasing `headCastWeight` measure on zero-step
administrative cast and push reductions (`eraseStepW`, `reflectStepBound`).

### Tightened datatype parameter kinds and promoted constructor kinding

`WfDeclsCons` checks `WfKinds sig ks` for every algebraic datatype
declaration, as `WfNew` does and as Pico's `Sig_ADT` rule does (Eisenberg's
thesis, section 5.4.1). Slice 6a removed `IdxDecl` and the index-datatype
invariant. `KPro` no longer requires an index datatype. It checks the
promoted constructor and its fields (`KFields`).

### Higher-order constructor fields (`NoTmTy`) and `SCastLam`

Constructor slots now require `NoTmTy` instead of the first-order
restriction `FoField`, matching newtype representations and Pico / System DC.
To support nominal coercions between higher-order field types produced by
`CField`, `SCastLam` steps `ECast v co` to `ECastR v (RCoSub co)` instead of
dropping the cast. This differs from Pico (Eisenberg's thesis, section 5.7,
`S_PushRel`), which defines separate nominal and representational push rules
for lambdas; downgrading via `RCoSub` reuses `CRVLam` and the four
representational lambda-push rules (`SPushRApp`, `SPushRAppR`, `SPushRTApp`,
`SPushRCoApp`) while keeping zero-step type erasure (`SimZero`).

### Importer kind-monomorphisation and `-fno-zap-coercions`

The second kernel has no kind variables (`Kind` has `KType`, `KTy Ty`,
`KFun Ty Kind Kind`, and `KUnboxed UnliftedRep`; see Slice 6a and Slice 7
below). To check standard propositional equality
(`Data.Type.Equality.:~:`) and wired-in boxed equality (`(~)`) at both
index kinds and kind `Type` without adding kind polymorphism to the kernel,
`importer/DHCore/DepImport.hs` monomorphises any datatype or newtype whose
leading `Type`-kinded type variables appear in the kinds of later parameters
at each concrete supported kind `k` (`stIndex` keys declarations by
`(Name, [Maybe Int])`). Wired-in `(~)` at kind `k` translates to a
single-constructor GADT with one equation slot (`MkDecl [k, k] [MkCon [SEq
(MkEqn (TVar 0) (TVar 1))]]`), `Eq#` builds that constructor, and
`case eq_sel dict of { DEFAULT -> rhs }` eliminates it as `ECase`. Both
`(:~:)` and `(~)` now work at kind `Type` as well as at index kinds
(`DepEq.hs`).

### Slice 6a: General kinds (`Kind = KType | KTy Ty`), parameterized promoted constructors, and `S_PushIrrel`

Slice 6a gave `Kind` two constructors, `KType` and `KTy Ty`. Pico has the same two forms of kind (Eisenberg's thesis, section 5.3), but Pico also has `Type : Type` (`Tc_Type`). The kernel has no `Type : Type`: `KType` is a kind, not a type. Slice 11e plans the difference. Slice 7 added `KFun Ty Kind Kind` and a later slice added `KUnboxed UnliftedRep`, so `Kind` has four constructors today (see `DHCore.Dep.Syntax`). This removes `KIdx`, `IdxFlags`, `IdxDecl`, `flagsOf`, and all index-datatype predicates. Any type of kind `KType` can serve as a kind (`WfKTy`), and any expression of any type `a` of kind `KType` can occur in a type at kind `KTy a`.

Three deviations and staging choices apply in slice 6a:

* **Closed declaration kinds and retained fields (staging for slice 6b).** Parameter kinds (`WfKinds`), existential slot kinds (`WfSlotsEx`), and retained constructor field types (`WfSlotsFieldR`) were closed in slice 6a (`ClosedKind Zero` / `ClosedTy Zero`), and relaxed to dependent telescopes in slice 6b below.
* **Parameterized promoted constructors (`TPro d i ts fs`, `CoPro d i ts kos`).** Any vanilla algebraic datatype (with zero or more type parameters, such as `List a` and `Maybe a`) can be promoted and matched with `ECaseR`. `CoPro` keeps the type arguments `ts` fixed and checks coercions on the field list `fs`. `CoNth` decomposes `fs`.
  The importer can also change one value index of a saturated vanilla
  constructor with no declaration slots and with closed ordinary field
  types. It keeps all fields fixed and uses the nominal index coercion
  under a retained function. The kernel checks the application and both
  beta steps.
* **Pico `S_PushIrrel` at kind `KTy` (`CoAllDom`, `RCoInstK`, `SPushRTAppK`).** Pushing a representational cast across a type application `ETApp (ECastR (ETLam (KTy a1) b) rco) t` (where `rco :: TAll (KTy a1) b1 ~R TAll (KTy a2) b2`) extracts the nominal domain coercion `CoAllDom rco :: a1 ~ a2` (sound in `completeN` because `eraseKind (KTy a)` wraps `eraseTy a` in `UNom`), casts `unreflect t` from `a2` to `a1` via `CoSym (CoAllDom rco)`, and builds the result coercion with `RCoInstK rco t`. `RCoInst` remains homogeneous for GHC Core's `InstCo`, while `SPushRTApp` handles `KType` and `SPushRTAppK` handles `KTy` with zero-step erasure (`SimZero`).

### Slice 6b: Dependent parameter and slot telescopes, `irTcTyVars`/`irExTyVars`/`ir_fields` roles, and Pico `S_KPush`

Declaration parameter kinds (`WfKinds`), existential slot kinds (`WfSlotsEx`), and retained constructor field types (`WfSlotsFieldR`) now form dependent telescopes in standard de Bruijn `(:)` order, matching Pico (`Sig_ADT`, `Sig_DataCon`, `S_KPush` in Eisenberg's thesis, chapter 5) and GHC's `GHC.Tc.TyCl.Utils`:

* **Standard de Bruijn `(:)` telescope order.** `paramCtx`, `WfKinds`, `WfSlots`, `KArgs`, `SlotsOk`, and `galtTy` cons each parameter, existential, and retained field onto the front of the scope (most recent binder at index `0`), instantiating parameter lists via `revTys`. This deletes `ClosedKind`, `ClosedTy`, `ClosedTys`, `snocEntry`, `snocTy`, `snocRole`, `appendTys`, `slotsTys`, `conSlots`, `EqSlotAt`, `IdPrefix`, `SameLen`, and `SlotDrop`.
* **Role checking for dependent telescopes.** `RoleKinds` enforces `RNom` on earlier parameters occurring in later parameter kinds (`irTcTyVars`); `RSEx` enforces `RNom` on parameters occurring in `SEx (KTy f)` (`irExTyVars`) and enters the existential at `RNom`; `RSFieldR` checks open retained field types `SRField f` at `RRep` (`ir_fields`) and enters the bound retained field at `RNom` (preserving exact `UNom` erasure under `ECastR`).
* **Pico `S_KPush` for dependent existential kinds (`TagTyK`).** `SlotTag` adds `TagTyK` for `SEx (KTy f)` (keeping `TagTy` for `SEx KType`), and `SlotAt`/`instSlotAt` emit `f` at `SEx (KTy f)`. `pushXsOrd` and `pushXsOrdR` cast each `TagTyK` existential via existing `CoField`/`CoFieldR` (already nominal by `RSEx`), adding zero new coercion constructors and preserving zero-step erasure (`SimZero`).
* **Importer selective `Type`-only monomorphisation and polymorphic `CoCall`.** `DHCore.DepImport` keeps kind-polymorphic datatypes (`(:~:)`, `(~)`, `Is`, `Lookup`, `Thin`, `Inspect`) as single native polymorphic declarations, specializing only parameters instantiated to `Type` (`maskOf`). `trCallCo` peels leading reflexive `forall` arguments of source-table function coercions (`T:f`) via `ETApp` before `CoCall`, `trEqSpecMasked` rejects heterogeneous constructor equations (such as `(:~~:)`), `trCaseR` synthesizes `EAbsurd` for impossible omitted retained-match branches, and `trExpr`/`exprTyCons`/`exprAllVarNames` cleanly skip surviving `Core.Pack`/`Core.Unpack` nodes.

GHC 10.1 enables `-fzap-coercions` (`Opt_ZapCoercions`) by default,
which erases coercion proofs in inductive `(:~:)` lemmas into opaque
`UnivCo ZappedProv`. `importer/DepMain.hs` unsets `Opt_ZapCoercions`
before compiling modules to Core so GHC emits explicit checkable
coercions (`importer/examples/DepEq.hs`). On Wave 12 (`0f45ea860f`),
`GHC.compileToCoreSimplified` applies each module's `ms_hspp_opts` and
active unit before `hscSimplify`/`hscTidy`, so the temporary Wave 9c
`Opt_WriteSourceEquations`/`Opt_ExplicitWriteSourceEquations` workaround
has been removed from `importer/DepMain.hs`.

### Explicit importer projection boundaries

`importer/DHCore/DepImport.hs` translates a checked subset of GHC Core into
the second kernel. Four deliberate projection boundaries apply and are
documented here rather than hidden:

* **Source-table owner lookup (`sourceFun`).** Source-table families `T:f`
  resolve by exact `sourceTableId_maybe` in local scope first, then by exact
  GHC `Name` (module and `OccName`) in `extSourceTcs`, and only fall back to
  matching the stripped `OccName` in local scope within the same module.
* **Strictness of `DEFAULT`-only newtype `case` (`ELet`).** A GHC Core
  `case scrut of wild { DEFAULT -> body }` on a newtype translates to
  `ELet ty scrut body`. Because kernel `ELet` is call-by-name (substituting
  without forcing `scrut`), this matches GHC Core's zero-cost newtype
  semantics on terminating scrutinees, while erasing the strict evaluation
  demand that GHC `case` places on a bottoming scrutinee.
* **Multiplicity and matchability.** Type translation projects GHC
  linearity multiplicities. It retains matchability on ordinary arrows,
  kind arrows and universal types. Inverse application checks the
  matchability of both heads.
* **Skipped bindings and multi-mode self-hosting counts.** When a top-level
  binding's RHS is outside the subset but its GHC type translates cleanly,
  `DepMain.hs` assumes that translated type (`assumed :: ...`) as a context
  entry (`ETerm`/`ERet`) so downstream bindings in the same module can still
  be checked. In `scripts/import-selfhost.sh`, the total run count covers
  multiple modes (`-O0`, `-O1`, and `omit`) for some modules, so the summary
  reports both total runs and distinct modules.

### Slice 7: Higher-kinded type constructors (`KFun`), curried `TCon`/`TApp`, `TCast`, and GHC-exact roles

`Kind` gains dependent kind arrows `KFun Ty Kind Kind` (the `Ty` is the matchability flag), and datatype applications become curried 0-ary `TCon Nat` plus `TApp Ty Ty` (with `tConApp`/`tConSpine` spine helpers), matching GHC Core and Pico (Eisenberg's thesis, chapter 5) while keeping `substTy` and `eraseSubstTy` structural. Five design choices and deviations apply:

* **Type-returning kind arrows (`TypeRetKind`).** `WfKFun` and `KApp` require `TypeRetKind k2` (`TRKType | TRKFun`), so a kind arrow always ends in `KType` and never in `KTy b`. This deviates from Pico's open arrow codomain, matches GHC Core (value-level functions live at kind `KType` via `TArr`/`TPi`/`TAll`), and keeps `unreflectTyping` total without a type-level function case.
* **Homogeneous `CoApp`/`CoAppL`/`CoAppR`/`RCoApp` and `sameLenKinds`.** `CApp` and `RCApp` carry homogeneous result kinding premises (`HasKind sig g (TApp f1 a1) k` and `HasKind sig g (TApp f2 a2) k`). This is narrower than Pico `Co_AppIrrel`, which allows two kinds (the kinds of the two applications differ, and a kind coercion relates them). `RCoCon d rargs` accepts any prefix `length rargs <= length (rolesOf rt d)` for partial `TyConAppCo Representational`; `CFieldR` and `RCField` require `sameLenKinds ks ts1 :~: True` so reversing arguments (`revTys`) never misaligns partial applications with `revRoles`.
* **Higher-kinded type casts without a `KindCo` sort (`TCast`, `RCoInstArr`, `SPushRTAppArr`, `TagTyArr`).** A higher-kinded `TAll (KFun k1 k2) b` binder can contain `KTy` types that step. Instead of adding a separate kind-coercion sort, `KCast` restricts `TCast t rco` strictly to `KFun` kinds (using an `RCoHas` between two `TAll (KFun _ _)` types), `RCInstArr` and `SPushRTAppArr` push representational casts across higher-kinded type applications, and `TagTyArr` reuses `TCast` with `CoField`/`CoFieldR` for higher-kinded existentials `SEx (KFun k1 k2)`. `eraseTy (TCast t _) = eraseTy t` keeps erasure structural and zero-step (`SimZero`).
* **Cast-headed datatype spines (`IsCastSpine`, `CRVCast`, `SCastCon`).** Applying a `TCast` of kind `KFun` reaches kind `KType` (for example `TApp (TCast (TCon d) rco0) a :: KType`), so closed nominal or representational coercions can cast a constructor value to a `TCast`-headed spine. `conEndOf` distinguishes `IsConSpine d ts` from `IsCastSpine`; `CRVCast` keeps `ECastR (ECon ...) rco` a value at `IsCastSpine`, and `SCastCon` downgrades `ECast (ECon ...) co` to `ECastR` via `RCoSub` with zero-step erasure (`OptZero`). Neither form blocks `ECase`/`ECaseR`, which require `IsConSpine d ts`, and `SCastRTrans` composes a cast back to `IsConSpine d ts` where `SPushRCon` fires.
* **GHC-exact roles and curried Takahashi confluence.** `RoleTy` follows `GHC.Tc.TyCl.Utils` directly (`RTCon`, `RTApp` checking the argument at `composeRole req RNom`, and prefix `RTDApp`). In `DHCore.Dep.Untyped` and `DHCore.Dep.Par`, curried `UNode Zero d []` + `UTyApp` keeps `ParNom` injective (`PNTyApp`) and `ParRep` confluent in one step without fuel (`PRApp` with `ParNom` on the argument, prefix `PRCon`, and exact-arity `PRNew` with no overlap on over-applied `PRApp`).

### Slice 8a: Type-class dictionaries (importer-only)

Type-class dictionaries require zero changes to the second kernel because GHC 9.14+ represents every class — both multi-method classes (`DataTyCon`) and unary classes (`UnaryClassTyCon`, Note [Unary class magic] in GHC) — as a single-constructor algebraic datatype in Core (`MkDecl`), with `Constraint` unified with `Type` at kind `KType` and `FTF_C_T`/`FTF_C_C`/`FTF_T_C` constraint arrows translated to ordinary `TArr` (except primitive nominal equality `~#`, which stays `TCoArr`):

* **Class selectors (`ClassOpId`).** For a unary class, GHC emits a self-looping top-level Core RHS (`op = \ @a d -> op @a d`) that CoreToStg erases. `DepImport.hs` translates every unary top-level selector and every imported or kind-masked `ClassOpId` into the real single-alternative `ECase` projecting slot `valIdx` of the dictionary constructor, so closed kernel evaluation reduces dictionary calls directly. Equality superclass selectors (including `eq_sel` and user-defined nominal equality superclasses) generalize via `selBindAlt` in `trCase`.
* **Constructor `theta` constraints and `DFun` unfoldings.** `trSlotsMasked` and `trTeleSlotsMasked` translate each `theta` predicate to `SEq` (for nominal `~#`), `SEqR` (for representational `~R#` between lifted types, added in Slice 9a) or `SField` (for class constraints, including a boxed `Coercible` dictionary). `Core.maybeUnfoldingTemplate` already expands `DFunUnfolding` for imported instances.
* **Unsaturated promoted constructors (boundary note).** The two remaining skipped bindings in `Data.Relation.Rewriting.Dependent` (`starAll2With` and `joinAll2With`) pass unsaturated `'(:)` at kind `a -> [a] -> [a]`. GHC equates `('(:) @a) u ws` with `u : ws` definitionally without a coercion, whereas kernel `TPro` is saturated and eta-expanding to `ELam` would require beta steps (`CoStep`); supporting unsaturated promoted constructors cleanly requires curried `TPro` in the kernel rather than an importer-only trick.

### Slice 8b: Non-reflexive `DepFunCo`, `CoGRefl`, and `CastTy`

* **Separate reflexive and varying-domain dependent function coercions (`CoPiD`, `RCoPiD`, `CoPiDom`).** Keeping `CoPi Ty Co` / `RCoPi Ty RCo` for reflexive domains avoids inserting spurious casts in the common reflexive case, while `CoPiD Co Co` and `RCoPiD RCo RCo` implement Pico's `Co_PiTy` and GHC's `DepFunCo _ _ b (MCo delta) co`: the right codomain instantiates the shifted codomain at `ECast (EVar Zero) (CoSym (shiftCo Zero c1))` (or `ECastR` with `RCoSym` for `RCoPiD`). `CoPiDom Co` decomposes the domain of a nominal `TPi` coercion (mirroring `RCoPiDom`). In `DHCore.Dep.Erase`, `substSelfShiftU` proves that substituting the cast-wrapped variable `EVar Zero` leaves the erased codomain unchanged (`eraseTy b2' == eraseTy b2`).
* **Heterogeneous nominal coherence (`CoGRefl Ty Co`, Pico `Co_Coherence`).** In real GHC Core, every non-reflexive `DepFunCo (MCo delta)` with a dependent codomain uses `GRefl Nominal x (MCo co)` to relate the retained binder `x :: a1` to `x |> co :: a2`. `CGRefl` relates any value-kinded type `t :: KTy a1` to `TTm (ECast (unreflect t) co)` for `co :: a1 ~ a2`. Because `eraseTy (TTm (ECast (unreflect t) co)) == eraseTy t` by `eraseUnreflect`, nominal consistency closes immediately with `joinNomRefl`. Because `TyCast` requires kind `KType`, `CGRefl` at `KTy` cannot cast expressions directly.
* **Bridging GHC `mkCastTy` simplifications in the importer.** GHC's `coercionKind (DepFunCo ...)` uses `mkCastTy`, which simplifies `(y |> sym co) |> co` to `y` and merges chained casts. `DepImport.bridgeCastTy` bridges the syntactic right endpoint of `CoPiD` (and `CoGRefl`) to GHC's simplified endpoint using `CoGRefl`, `CoSym`, `CoTrans`, and structural congruences.

### Slice 8c: Expressions (`TTm`) in constructor slots, equations, and newtype representations

* **Replacing `NoTm*` with `Scoped*` (`DHCore.Dep.Scoped`, `DHCore.Dep.Params`).** `NoTmKind`/`NoTmTy`/`NoTmTys` previously forbade `TTm` inside declaration parameter kinds, constructor slots/equations, and newtype representations so that `ParamMap` could avoid substituting into expressions. Slice 8c replaces them with syntactic scope proofs `ScopedK Zero (lenCtx ps)` / `ScopedTy Zero (lenCtx ps)` (no free coercion variables, all type and term variables within the telescope), generated by `scripts/gen-dep-fresh.py scoped`. `substParams*D` tracks binder depth `d :: Nat`, shifts substituted arguments with `shift*N`, and bridges to right-to-left iterated single-variable substitution (`iterSubst*`) through seven generated commutation families in `DHCore.Dep.Params` (`scripts/gen-dep-params.py`). Right-to-left `iterSubst*` matches `Subst.kindSubst` + `Subst.under` without requiring substituted types to be syntactically closed (cancelling shifts via `substShiftTy` even inside unscoped `CRefl`/`RAPhant` subterms), shrinking `Preserve.hs` by ~310 lines.
* **Unconditional erasure of parameter substitution.** `eraseSubstParams*` in `DHCore.Dep.Erase` holds for all `Kind`, `Ty`, and `Expr` with zero `NoTm` or `Scoped` hypotheses (`substParamsU bs uBullet == uBullet` definitionally, using `eraseUnreflect` on `EVar` and `eraseSubstParamsConArgs` on `ECon`), allowing `joinRoleSubstParams` in `DHCore.Dep.Complete` to run directly on erased terms.
* **Roles of expressions (`RoleExpr`/`RoleExprs`, `RTTm`, `RTCast`).** In `DHCore.Dep.Typing` and `DHCore.Dep.Roles`, `RTTm` checks the expression inside `TTm e` via `RoleExpr` (requiring `RNom` for every free variable in `e`, matching GHC's `ir_type` / nominal coercion rules on terms). Because `RTPhant` still applies at phantom positions, a phantom datatype argument (such as `Tag (id n)`) keeps its parameter phantom (`[RPhant]`), whereas a nominal position (such as `Vec a (id n)`, an equation `SEq`, or an existential kind `SEx (KTy ...)`) forces `RNom`.
* **Importer local definitions and `SubCo`-wrapped `SelTyCon`.** When translating datatype declarations in `trDeclMasked`, `paramEnv` omits top-level bindings so parameter indices stay below `lenCtx ps`. Storing local top-level definitions and source tables in `stLocalDefs`/`stLocalSourceTcs` lets `sourceFun` and `varRef` inline module-local functions (such as `plus` in `Pair :: Cell a -> Cell b -> Two (plus a b)`) as closed `EFix` terms identical to `BDef` inlining in normal bindings. Unwrapping `R.SubCo` layers in `R.SelCo (R.SelTyCon k R.Nominal)` (`unSubNomCo`) recovers nominal projections that GHC wraps in `SubCo` on `(:~:)`/`(~)`, unlocking 57+ additional bindings in `Data.Sequence.Dependent` (`67/71`), `Data.Algebra.Dependent` (`54/68`), `Data.Tree.AVL.Dependent` (`20/21`), and `Data.Nat.Dependent.Properties` (`plusComm`, `mulComm`).

### Slice 9a: representational evidence binders

Pico omits roles (thesis, section 5.1.4), so its coercion binders
(section 5.8.2) bind nominal evidence only. GHC Core also binds
representational evidence `co :: a ~R# b`. The kernel adds a
representational binder with the role-indexed equality constraint of
System DR (Weirich, Choudhury, Voizard and Eisenberg, "A Role for
Dependent Types in Haskell", ICFP 2019). It keeps the two judgments
separate (see "Representational coercions are a second judgment" above).

* **Binders.** `TCoArrR t1 t2 b`, `ECoLamR t1 t2 e` and `ECoAppR e rco`
  are the representational forms of `TCoArr`, `ECoLam` and `ECoApp`. The
  binder enters the context as `ECoerR t1 t2`. Only `RCVar` can look it
  up, so `CoHas` never gets nominal evidence from it. Both endpoints have
  kind `KType`. The importer rejects other endpoints.
* **Constructor evidence.** `SEqR` is a representational equation slot.
  It keeps its position in the constructor telescope, also between a
  field and a nominal `SEq` slot. A case on a boxed `Coercible`
  dictionary stays strict.
* **Erasure and evaluation.** `ECoLamR` erases to a lambda and
  `ECoAppR` to an application, as the nominal forms do. `SCoBetaR`
  substitutes the evidence with `RARep`. `SPushRCoAppR` pushes a
  representational cast through an evidence application. Closed
  consistency excludes `ECoerR` entries (`noRCoerLookup`).
* **Roles of projections.** `eraseTy` wraps the endpoints of `TCoArr` in
  `UNom`, but not the endpoints of `TCoArrR`. Thus a representational
  coercion between two `TCoArr` types joins their endpoints nominally,
  and one between two `TCoArrR` types joins them representationally.
  This matches the roles of GHC's `~#` (all nominal) and `~R#` (nominal
  kinds, representational types). Each projection has the role that its
  premise allows:

  | Projection | Rule | Premise | Result | Accepting control | Rejecting control |
  | --- | --- | --- | --- | --- | --- |
  | `CoCoArrL`, `CoCoArrR` | `CCoArrL`, `CCoArrR` | representational, between `TCoArr` | nominal | `DepEndpointKinds` | `DepRepBinderTests`: at `TCoArrR` |
  | `RCoRCoArrL`, `RCoRCoArrR` | `RCCoArrLR`, `RCCoArrRR` | representational, between `TCoArrR` | representational | `DepEndpointKinds`, `DepRepBinderTests` | `DepRepBinderTests`: at `TCoArr` |
  | `RCoCoInst` | `RCCoInst` | representational, between `TCoArr`, with nominal evidence | representational | `DepTests`, `DepEndpointKinds`, `DepRepBinderTests` | `DepRepBinderTests`: at `TCoArrR`; `DepTests`: not a coercion arrow |
  | `RCoRCoInst` | `RCCoInstR` | representational, between `TCoArrR`, with representational evidence | representational | `DepEndpointKinds`, `DepRepBinderTests` | `DepRepBinderTests`: at `TCoArr` |
  | `CoFieldR` | `CFieldR` | representational, at an `SEq` slot | nominal | `DepTests`, `DepFieldEndpointKinds` | `DepRepBinderTests`: at an `SEqR` slot; `DepTests`: at a field |
  | `RCoField` | `RCField` | representational, at a field or `SEqR` slot | representational | `DepRepBinderTests` | none needed (no stronger role) |

  The importer does not emit the coercion-arrow projections or
  instantiations. Only the push rules in `DHCore.Dep.Step` create them.
* **Outside this slice.** A coercion variable that a constructor binds
  as an existential belongs to Slice 9b. The fork's `HEq#` worker binds
  `ck :: k ~# l` and then the equation `(a |> ck) ~# b`, so the slot
  after `ck` casts by a kind coercion.

### Slice 9b: parameter environments and coercion arguments

Pico instantiates a telescope with a list of arguments
`ψ ::= τ | {τ} | γ` (thesis, section 5.2). A type applies to a coercion
with rule Ty_CApp (section 5.6.2): `τ γ : κ[γ/c]` when `τ : Πc:φ.κ`.

* **Environment.** A parameter environment is a list of `Arg`, Pico's ψ.
  `ArgTy t` is a type argument and `ArgCo co` is a nominal coercion
  argument. The kernel has no constructor for `{τ}`, because the slot tag
  of the binder gives the relevance. A type or expression variable reads
  the type of its entry (`argTy`), and a coercion variable reads the
  coercion of its entry (`argCo`). Shift and substitution keep the
  constructor of each entry, so a substitution does not change what a
  variable reads. See Note [Parameter environment entries] in
  `DHCore.Dep.Syntax`.
* **Two environments.** The parameters of a datatype are types, so
  `substParams`, `substParamsKind` and `substParamsList` take a list of
  types and apply `tyArgs`. The functions on a constructor telescope
  (`instSlotAt`, `galtTy`, `envTysFrom` and `SlotsOk`) take a list of
  `Arg`, because a telescope can bind a coercion. In this step every
  entry that the kernel and the importer push is a type entry, so no
  instantiation result changes.
* **The instantiation lemma.** `substParamsInstD` (generated in
  `DHCore.Dep.Params`) has the premise that entry `d` is a type entry
  (`argCo (argAt ts d) = unitCo`). Before the substitution, a coercion
  variable at `d` is local and takes the coercion of the replacement.
  After it, the variable reads the coercion of entry `d`. The two agree
  only for a type entry. Each use instantiates the entry of a type binder.
* **`TCo`.** `TCo co` is Pico's coercion argument of a type application,
  `τ γ`. It is not an environment entry. It has no kinding rule yet, so a
  well-kinded type does not contain it. The kinding rule (Ty_CApp) is a
  later step of Slice 9b (PLAN.md). `eraseTy` gives the erased coercion
  marker for it (thesis, section 5.8.3, and Definition C.47).
* **Erasure.** `eraseArgs` erases the type of each entry. A coercion entry
  erases to the erasure of its junk type, so the erasure of a slot type
  does not depend on the coercions of the entries.
* **`.ohs`.** Format version 3 adds the node `NTCo`.

### Nominal equality binders in constructor telescopes (Slice 9b-1, step 2)

* **`SEq` binds its nominal coercion.** Each `SEq (MkEqn l r)` slot extends the
  telescope context in `WfSlots` with `ECoer l r`, extends `RoleSlots` with
  `RNom`, pushes `ArgCo ko` in `SlotsOk`, `envTysFrom`, and `instSlotAt`, and
  pushes `ArgCo (CoVar Zero)` in `galtTy`. Later slots in the same constructor
  can refer to that coercion variable (for example in `ECast` inside a `TTm`
  type index).
* **`SEqR` does not bind.** A representational equality slot `SEqR` pushes no
  entry onto the telescope context or parameter environment. `envTysFrom` and
  `instSlotAt` still consume one element of the coercion argument list `kos` so
  that `kos` stays aligned when `SEqR` precedes `SEq`.
* **Scope bounds in `WfSlots`.** Every slot type and kind in `WfSlots` uses
  `I.Bounds (lenCtx ps) (lenCtx ps)` instead of `I.Bounds Zero (lenCtx ps)` so
  that coercion variables bound by earlier `SEq` slots are in scope. The
  preservation proof generalizes `EnvOk` (with `EnvCo`), `SlotPrefix`,
  `iterSubst*`, and `AllCanonArgs` to `List Arg`.
* **Promoted constructors stay vanilla-only.** `TPro` and `KPro` continue to
  cover all-field constructors (`FieldsOf`). Promoted constructors whose
  telescopes contain `SEq` or `SRField` use `TTm (ECon ...)` via `KTm (TyCon
  ...)`.
* **Endpoint kinding for field projections.** `DHCore.Dep.Check.FieldKinds`
  closes `SEq` slots with `TCoArr` (`coerBinder`) and instantiates them through
  `CoInput`, `castCoer`, and `openCoer` (`HitCoer`).

### Coercion instantiation with coercion arguments (Slice 9b-1, step 3)

* **Three nominal instantiation forms (thesis, Figure 5.11, page 113).**
  * `CoInst :: Co -> Co -> Co` (`CInst`, Pico `Co_InstIrrel` `γ@{η}`):
    generalizes single-type `CoInst co t` to a nominal argument coercion
    `arg :: t1 ~ t2` across possibly different binder kinds `k1` and `k2`,
    with premises `HasKind sig g t1 k1` and `HasKind sig g t2 k2`. Single-type
    instantiation is `CoInst co (CoRefl t)`.
  * `CoInstR :: Co -> Co -> Co` (`CInstR`, Pico `Co_InstRel` `γ@η`):
    instantiates a nominal coercion between two `TPi` types with a nominal
    argument coercion `arg :: t1 ~ t2`, with premises `HasKind sig g t1 (KTy
    a1)` and `HasKind sig g t2 (KTy a2)`.
  * `CoCoInst :: Co -> Co -> Co -> Co` (`CCoInst`, Pico `Co_CInst` `η@(γ1,
    γ2)`): instantiates a nominal coercion between two `TCoArr` types with two
    nominal evidence coercions `c1 :: l1 ~ r1` and `c2 :: l2 ~ r2`.
* **Relevance on `CInstR` premises.** `CInstR` checks `HasKind sig g t1 (KTy
  a1)` and `HasKind sig g t2 (KTy a2)` rather than `HasType sig g`. This
  matches `CInst`, works under `EType (KTy _)` binders (matching Pico's
  `Rel(Γ)` regularity in Lemma C.43, thesis page 234), and lets the checker
  handle every `arg :: Co` through `nominalAt`. Because `KPi` binds `ERet a`
  in `g`, `DHCore.Dep.Check.nominalKind` recovers `HasType sig g` on concrete
  `CoRefl`/`CoGRefl` arguments via `endTermIn` and falls back to
  `termFromKind`, independent bodies, or canonical kinding.
* **Consistency (`Complete.hs` and `Par.hs`).** `joinNomSubst2` lifts
  two-sided `parNomSubst` to `JoinNom`, discharging `CInst` and `CInstR`.
  `CCoInst` uses `joinNomSubst Zero (nthU [] Zero)` because both `c1` and `c2`
  erase to `uBullet`.
* **Importer coverage (`DepImport.hs`) and extension.** Nominal `R.InstCo c
  argCo` translates to `CoInst` on `TyVar` binders (both reflexive and
  non-reflexive) and to `CoCoInst` on nominal `CoVar` binders (`CoercionTy`
  endpoints). Nominal `R.SelCo (R.SelForAll R.SelKind) c` over index-kinded
  universal coercions translates to `CoAllDom`. Representational `R.InstCo`
  unwraps `R.SubCo` via `unSubNomCo` to `RCoSub (CoInst ...)` (matching GHC
  `-O2` Core in `importer/examples/DepInstCo.hs`), while genuinely
  representational `R.InstCo` remains reflexive-only via `RCoInst RCo Ty`
  (`SPushRTApp`); supporting non-reflexive representational `R.InstCo` (via a
  dedicated `RCoInstCo RCo Co`) is a strict extension.
  GHC Core does not emit `InstCo` on `DepFunTy` (`CoInstR`) or unboxed `~#`
  foralls (`CoCoInst`) from surface Haskell; kernel tests in `test/DepTests.hs`
  and `test/DepEndpointKinds.hs` cover both forms.

### Contextual step and unconditional preservation (Slice 9b-1, step 4)

* **Contextual step relation in `DHCore.Dep.Typing`.** `Step`, `Value`,
  `CastRValue`, `PrimFieldReduction`, `PackedWitness`, and `StepsTo` are
  indexed by the local context `g :: List Entry` and defined mutually
  recursively with `HasType`, `CoHas`, and `RCoHas` in `DHCore.Dep.Typing`
  (re-exported by `DHCore.Dep.Step`). `CStep` uses `Step sig (relCtx g) e
  e'` alongside `HasType sig (relCtx g) e' a`.
* **Coercion and kind-tag premises.** All nine push and cast sites that
  previously relied on `NoCoer g` carry their premises directly in `Step`,
  `CastRValue`, `PrimFieldReduction`, and `PackedWitness`:
  * `SPush` and `SCastCon` carry `CoHas sig g co u1 u2` and `tConSpine u2`.
  * `SPushRCon`, `CRVNew`, and `CRVCast` carry `RCoHas sig g rco u1 u2` and
    `tConSpine u2`.
  * `SPushRTApp`, `SPushRTAppK`, and `SPushRTAppArr` carry `RCoHas sig g rco`
    between matching `TAll` binder kinds.
  * `SLitCaseCast` and `FieldDropsCast` carry `RCoHas sig g rco (TPrim
    (litType l)) (TPrim (litType l))`.
  * `CastWitness` and the five package-cast step rules (`SSuspendCast`,
    `SObservedCast`, `SObservedFieldCast`, `SNestedCast`, `SOpenCaseCast`)
    carry `SameKindTag k1 k2` (moved to `DHCore.Dep.Typing`).
  * The premises use the coercion judgments directly without extra kinding
    assumptions, so Slice 11c can add kinding premises to `CoHas`/`RCoHas`
    without changing `Step`.
* **Unconditional Theorem C.46.** `coUnique` and `rcoUnique` prove syntactic
  endpoint uniqueness for `CoHas` and `RCoHas` in every context `g`.
  `preserveOpen` in `DHCore.Dep.Preserve` drops `NoCoer g`, `Complete`, and
  `Roles`, proving preservation in arbitrary (including inconsistent)
  contexts. `valueNoStep` and `stepUnique` also hold unconditionally in
  every context `g`.
* **Syntactic endpoint functions removed.** `coLeft`, `coRight`, `rcoLeft`,
  `rcoRight`, `conEndOf`, `coEndsOk`, `rcoEndsOk`, and the dead indexed
  modules `DHCore.Dep.Indexed.Ends`, `DHCore.Dep.Indexed.Reduce.Cast`, and
  `DHCore.Dep.Indexed.Reduce.Push` are deleted.
* **Weakening, substitution, relevance, and scoping.** `stepWk`, `stepSubst`,
  and `rxStep` (with their `Value`/`CastRValue`/`PackedWitness`/`StepsTo`
  companions) live mutually recursively in `DHCore.Dep.Weaken`,
  `DHCore.Dep.Subst`, and `DHCore.Dep.Rel`. `DHCore.Dep.Indexed.Reduce.Lift.liftStep`
  takes `ScopedCtx g` (each entry is fixed by shifting at the depth below
  it) because an unscoped `ECoer` entry in `g` can put out-of-scope
  variables into the pushed target of `SPush`.
* **Checker and importer split.** `DHCore.Dep.Indexed.Reduce` and
  `DHCore.Dep.Check.stepPure` handle premise-free polymorphic reduction (used
  by `DHCore.DepStep.stepExpr` for the importer), while `DHCore.Dep.Check.stepOf`
  and `stepOfIn` check the full contextual step relation via `stepFiniteIn`
  mutually recursively with `coSynthFinite` and `rcoSynthFinite`.

### Nominal constructor push through `build_kpush_co` (Slice 9b-1, step 5)

* **Nominal `CoField` and `CField` removed.** `CoField` is deleted from `Co`
  in `scripts/GenDep/Syntax.hs`, `DHCore.Dep.Syntax`, all generated modules,
  and `DHCore.Dep.Typing` (`CField`), together with `pushXs`/`pushKos`/`pushEs`
  and their `*Ord` variants in `DHCore.Dep.Ends`, `completeSlotNom` in
  `DHCore.Dep.Complete`, and `nomProjection` / `fieldSynth` in the checker.
* **Pico `build_kpush_co` with zero new coercion constructors.**
  `DHCore.Dep.Ends` defines `slotsPushTy`, `conPushTy`, `kpushParams`,
  `kpushCoNom`, `kpushCoRep`, `kpushNextEq`, `kpushXs`, `kpushKos`, and
  `kpushEs`. `SPush` in `DHCore.Dep.Typing` carries `Lookup sig d (MkDecl ks
  cs)` and `Lookup cs j (MkCon slots)` and seeds `kpushParams` with the
  closed coercion `CoRefl (substParams [] (conPushTy ks slots))`.
  `DHCore.Dep.Preserve` proves `kpushParamsOk` and `pushSlotsOk` directly
  from the standard nominal coercion rules (`CInst`, `CInstR`, `CCoInst`,
  `CAllDom`, `CCoArrL`, `CCoArrR`, `CDom`, `CCod`, `CPiDom`, `CGRefl`,
  `CGReflFun`).
* **Representational `CoFieldR` and `RCoField` kept.** `SPushRCon` retains
  `CoFieldR` and `RCoField` because representational and phantom datatype
  parameters cannot be projected with `CoNth` to instantiate `conPushTy`.
* **`.ohs` wire tags.** `importer/DHCoreHost/OHS.hs` temporarily reserved
  `NCoFieldReserved` in format v4 and then removed it in format v5
  (`ohsVersion = 5`). See `Note [OHS format version]` in
  `importer/DHCoreHost/OHS.hs`.

### Unified binding `SField` (Slice 9b-1, post-step-5)

* **`SRField` and `TagRet` merged into `SField` and `TagTm`.** `Slot` no longer
  splits ordinary and retained lifted fields: `SRField`, `TagRet`, `LazyRet`,
  `WfSlotsFieldR`, `SlotsFieldR`, `SAFieldRHere`, `SAFieldRThere`, `RSFieldR`,
  and `SIFieldR` are deleted across the kernel, generated modules, checker, and
  importer. Every `SField f` binds its field onto the constructor telescope
  scope (`ERet f : ps` in `WfSlots`, `ArgTy (reflect e) : env` in `SlotsOk`,
  `Succ d` in `bumpSlots`, and `TagTm` in `slotOrder`).
* **Collapsed non-dependent alternatives in `galtTy`.** `galtTy (SField f :
  slots) env r` uses `mkRetFun Required`, which emits `TPi Required` when a
  later slot mentions the field and collapses to `TArr (TTm (EMatch
  Unmatchable))` otherwise. Ordinary non-dependent `ECase` arms stay on `ELam`
  (preserving `PrimitiveResult` case bodies), while dependent fields use `ELamR
  Required`.
* **Uniform `slotsPushTy` for `build_kpush_co`.** `slotsPushTy (SField f :
  slots)` emits `TPi Specified f (slotsPushTy slots)`, which never collapses in
  `mkRetFun`, so `kpushXs`/`kpushKos`/`kpushEs` uniformly project with
  `CoPiDom` and instantiate with `CoInstR`.
* **Telescope-threaded `KFields` and `altTy`.** `KFields sig g fs fts env` and
  `altTy fs env i d j ts r acc` start from `tyArgs (revTys ts)` and push
  `ArgTy f : env` (respectively `ArgTy (TVar Zero) : shiftArgs Zero env`) at
  each field. This accommodates shifted parameter indices across multi-field
  vanilla constructors and extends `TPro`/`KPro`/`ECaseR` directly to dependent
  all-field constructors.
* **`.ohs` wire tags.** `importer/DHCoreHost/OHS.hs` temporarily reserved
  `FSFieldReserved` and `FTagRetReserved` in format v4 and then removed them
  in format v5 (`ohsVersion = 5`), compacting `FSlot` and `FSlotTag` to match
  `Slot` and `SlotTag` directly. See `Note [OHS format version]` in
  `importer/DHCoreHost/OHS.hs`.

### Coercion existentials in constructor worker telescopes (Slice 9b-1)

* **Zero kernel changes.** The kernel's binding `SEq` slot (Slice 9b-1,
  step 2), cast reflection (`R.CastTy` to `TTm (ECast ...)`), and `CoGRefl`
  already type constructors whose worker telescope binds a nominal kind-proof
  coercion variable followed by a transported index equality.
* **Importer worker view (`Note [Coercion existentials in worker telescopes]`
  in `importer/DHCore/DepImport.hs`):**
  - `trExSlots` translates `dataConExTyCoVars` in worker order, emitting
    binding `SEq` slots for existential coercion variables and `SEx` slots
    for existential type variables.
  - `trSlotsMasked` and `trTeleSlotsMasked` use `dataConGadtProof_maybe` and
    `dataConRetainedResultProofs` when present, giving the worker's
    homogeneous kind proofs and transported index equations for `HEq#`
    (`(~~)`), `HRefl` (`(:~~:)`), and user heterogeneous GADTs.
  - `takeSlotArgs` (`bridgeCoEnds`) and `synthPromotedEqs` bridge simplified
    cast-proof endpoints such as `(x |> <k>_N) ~# x` against `<x>_N` via
    `bridgeCastTy` (`CoGRefl`).
  - `trCase` floats `-O0` single-constructor nested coercion-extraction cases
    (`case (case dict of { C bs -> CO: rhsCo }) of b { DEFAULT -> rhs }`)
    before translation via `CoreSubst.extendCvSubst`.
  - `collectHelperIds` and `collectExtProofGroups` skip `DataCon`
    worker/wrapper identifiers (`isDataConId_maybe`).
* **Scope boundary:** Kind-level heterogeneous equality (such as
  `Int :~~: Int`, where the kind proof relates `Type ~# Type`) stays cleanly
  outside the subset until Slice 9b item 3 adds `KindCo`.
* **Verification:** `importer/examples/DepHEq.hs` runs at `-O0`, `-O1`, and
  `-O2` in `scripts/check.sh` (all 17 bindings at `-O0` and 16 at `-O1`/`-O2`
  checked with 0 failed, 0 outside the subset, and 10 changed bindings
  rejected). In `Data.Vec.Dependent.Properties`, `(:~~:)` enters the
  well-formed signature and `appendVecNilR` and `appendVecAssoc` clear the
  `"heterogeneous equation in a constructor: HRefl"` skip (advancing to
  Slice 9d's `"retained match on non-vanilla constructor: VNil"`).

### Coercion arguments in types and coercion arrow congruence (Slice 9b item 2)

* **`KCoFun Ty Ty Kind` (`Πc:t1~t2.κ`):** binds `ECoer t1 t2` at de Bruijn
  index `0` in `k`. `WfKCoFun` requires homogeneous endpoints (`t1` and `t2`
  of the same kind `k0`), `WfKind` on `k` under `ECoer t1 t2 : g`, and
  `TypeRetKind k` (`TRKCoFun`). `RKCoFun` demands `RNom` on `t1` and `t2` and
  pushes `RNom` onto `rs` for `k`. `eraseKind` assigns tag `6`, datum `3`
  (`[UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseKind k)]`), and
  `SameKindTag` (`SKCoFun`) separates it from `SKType`, `SKUnboxed`, `SKTy`,
  and `SKFun`. Higher-kind casts (`KCast`, `RCInstArr`, `SPushRTAppArr`, and
  `SAExArrHere`/`SAExArrThere`) are parameterized by `HigherKind`
  (`HKFun`/`HKCoFun`) and `SameHigherKind` (`SHKFun`/`SHKCoFun`).
* **Coercion application in types (`TCApp Ty Co`, Option B):** replaces the
  un-kinded placeholder `TCo Co` with literal Pico `τ γ` (Eisenberg's thesis,
  Section 5.6.2, page 92). `KCApp` checks `f : KCoFun t1 t2 k` in `g`,
  `co : t1 ~ t2` in `relCtx g`, and `TypeRetKind k`, producing
  `substKind Zero (coerRepl co) k`. `eraseTy (TCApp f _)` is
  `UTyApp (eraseTy f) uBullet`. `cappKindWf` and `cappKindWfLocal` in
  `DHCore.Dep.Regularity` prove regularity for `KCApp` (Pico Lemma C.43).
* **Coercion application congruence (`CoCApp Co Co Co` / `CCApp`, thesis
  Figure 5.8, page 108):** relates `TCApp f1 c1` and `TCApp f2 c2` from
  `CoHas sig g c0 f1 f2` and homogeneous kindings `HasKind sig g (TCApp f1 c1) k`
  and `HasKind sig g (TCApp f2 c2) k`. **Scoping deviation:** `CCApp` requires
  both endpoints to share one kind `k` (matching `CApp`) until Slice 9b item 3
  adds `KindCo` and heterogeneous equality.
* **Coercion arrow congruence (`CoCoArr Co Co Co` / `CCoArr`, thesis Figure
  5.9, page 109, `Co_PiCo`) and `AlmostDevoid` (`c #̃ γ`):** relates
  `TCoArr t1 s1 b1` to `TCoArr t2 s2 (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))`,
  requiring homogeneous endpoint kinds, `b1` and `b2` of kind `KType` under
  `ECoer t1 s1 : g`, and `DevoidCo (True : []) b` in `DHCore.Dep.AlmostDevoid`.
  `DevoidCo` forbids masked coercion variables in all coercion positions,
  including the coercion arguments of `CoGRefl` and `CoGReflFun` (thesis
  Section 5.10.5.2, page 128), while permitting occurrences inside embedded
  types and expressions.
* **Completeness under `AllAlmostDevoid` and `EraseCoerFree`:**
  `DHCore.Dep.Complete` generalizes `completeNDevoid` and `completeRDevoid` to
  `AllAlmostDevoid g co` (`DevoidCo (coerMask g) co`) and
  `AllAlmostDevoidR g rco`, keeping `completeN` and `completeR` as `NoCoer g`
  wrappers via `noCoerDevoid` and `noCoerDevoidR`. `CCoArr` merges
  `DevoidCo (True : []) b` with `DevoidCo (False : coerMask g) b` via
  `devoidUnion` to descend into `ECoer t1 s1 : g`, and
  `DHCore.Dep.EraseCoerFree.coerUnusedKind` proves
  `substU c u (shiftU (Succ c) (eraseTy t)) :~: eraseTy t` for any well-kinded
  type `t` and coercion index `c`.
* **`.ohs` format v6 (`ohsVersion = 6`):** replaces `NTCo` with `NTCApp` and
  adds `NKCoFun`, `NCoCApp`, and `NCoCoArr` using compact wire tags with no
  reserved tags. `TestOhsLink.hs` rejects format v5 and roundtrips and checks
  all four v6 forms.

### Heterogeneous nominal binders, kind coercions, and non-reflexive ForAllCo (Slice 9b item 3)

* **Heterogeneous nominal equality binders (Pico `Prop_Equality`):** `WfKCoFun`,
  `KCoArr`, `TyCoLam`, `WfSlotsEq` (`SEq`), `CCoArr`, `CApp`, `CCApp`,
  `LocalContext.NomEntry`, and `AppendixC.SubcontextLookup.SubctxCoerVar` allow
  distinct endpoint kinds `k1` and `k2`. `TyCast` stays at `KType`, `TyCastPrim`
  stays at `TPrim`, representational binders (`KCoArrR`, `TyCoLamR`,
  `WfSlotsEqR`) stay at `KType`, and `RCApp` stays homogeneous.
  `DHCore.DepImport` lifts its homogeneous nominal-equality guards accordingly.
* **Kind coercions (`KCo`, `KCoHas`) and `CoKindDom`:** `KCo` has seven
  constructors: `KCoRefl`, `KCoSym`, `KCoTrans`, `KCoTy`, `KCoFunK`, `KCoCoFun`,
  and `KCoAllDom`. `KCoFunK` (tag `SKCoFunK`) avoids colliding with `Kind`'s
  `KCoFun`. `CoKindDom KCo` (`CKindDom`) projects `t1 ~ t2` from
  `KCoHas sig g kco (KTy t1) (KTy t2)` and replaces `CoAllDom`.
* **Almost-devoid kind coercions and completeness (`DevoidKCo`, `completeKCo`):**
  `DHCore.Dep.AlmostDevoid` defines `DevoidKCo` mutually with `DevoidCo` and
  `DevoidRCo`, forbidding masked coercion variables in all coercion positions
  inside `KCo`, `TCast`, and `CoGReflFun`, and extends `devoidDec` with
  `devoidKDec` and `AllAlmostDevoidK`. `DHCore.Dep.Complete` proves
  `completeKCoDevoid` and `completeKCo` mutually with `completeNDevoid` and
  `completeRDevoid`, using `kindJoinNomFromRep` to bridge `KCoAllDom`.
* **Unified `CoAllD` and `RCoAllD`, and forward `TCast`/`CoGReflFun`:**
  `CoAllD Co KCo Co` (`CAllD`) and `RCoAllD Co KCo RCo` (`RCAllD`) take a
  matchability coercion `cm :: CoHas sig g cm mf1 mf2`, a kind coercion
  `kco :: KCoHas sig g kco k1 k2`, and a body coercion, re-indexing the right
  body via `adjustAllBody` (which short-circuits on `KCoRefl`, as does
  `adjustFunBody` in `KCFun`). `CoAllFunFlag`, `CoAllIndexDom`, `CoAllFunBody`,
  `CoAllDom`, and `AdjustedBody` are retired. `TCast :: Ty -> KCo -> Ty`
  (`KCast`) and `CoGReflFun :: Ty -> KCo -> Co` (`CGReflFun`) cast forward
  from `k1` to `k2` along a `KCo`.
* **Scoping boundary (Option A, deferred to Slice 11c):** the kernel omits an
  irreducible `KCoKind` constructor (Pico `Co_Kind`, extracting a kind coercion
  from an arbitrary heterogeneous `Co`), because its soundness in `Complete`
  requires proposition regularity (Lemma C.44) and kind-joinability completeness
  (Lemma C.62 part 2). `DHCore.DepImport` translates reducible `R.KindCo` forms
  (`Refl`, `GRefl`, `SymCo`, `TransCo`, `SubCo`, and homogeneous coercions) and
  rejects irreducible heterogeneous `R.KindCo` cleanly.
* **`.ohs` format v7 (`ohsVersion = 7`) and lossless `.dhs`:** adds `NKCoRefl`
  through `NKCoAllDom`, `NCoKindDom`, `NCoAllD`, and `NRCoAllD`, updates
  `NTCast` and `NCoGReflFun` to `KCo`, and retires `NCoAllDom`, `NCoAllFunFlag`,
  `NCoAllIndexDom`, and `NCoAllFunBody` with compact wire tags and no reserved
  tags. Surface `.dhs` (`DHCore.Dep.Surface.{AST,Parse,Resolve}`,
  `DHCoreHost.{Surface,SurfaceDhs}`) adds `SKCo`, `|>K`, and contextual forms
  `krefl`, `ksym`, `ktrans`, `kty`, `kfun`, `kcoFun`, `kallDom`, `kindDom`, and
  `allD`. `TestOhsLink` rejects formats `1`, `3`, `4`, `5`, and `6` and
  roundtrips and checks v7 nodes; `DepForAllCo.hs` checks real GHC Core
  non-reflexive `ForAllCo` (`RCoAllD` + `KCoTy` + `KCoFunK`), `CoKindDom`,
  heterogeneous `CoApp`, and heterogeneous `(~~)` binders at `-O0`, `-O1`, and
  `-O2`, and roundtrips losslessly through `.ohs v7 <-> .dhs`.

### Expression congruence coercions (Slice 9b item 4)

* **Seven nominal expression congruence constructors (Pico Figures 5.8 and 5.9):**
  `Co` adds `CoLam Co Co` (`CLam`), `CoLamR RetVis RetVis Co Co` (`CLamR`),
  `CoTLam KCo Co` (`CTLam`), `CoCoLam Co Co Co` (`CCoLam`), `CoFix Co Co`
  (`CFix`), `CoLet Co Co Co` (`CLet`), and `CoAbsurd Co Co Co` (`CAbsurd`).
  Each rule proves nominal equality between reflected `TTm` expressions, so
  `Co` now covers every expression binder and elimination form in the kernel
  (alongside Slice 8e's `CoCase` and `CoCaseR`, and Slice 9b item 3's
  `CoAllD`).
* **Right-endpoint re-indexing helpers (`adjustLamBody`, `adjustTLamBody`,
  `adjustCoLamBody`, `adjustFixBody`):**
  * `adjustLamBody ca e` re-indexes `e` by substituting
    `ECast (EVar Zero) (CoSym (shiftCo Zero ca))` for variable `Zero` (matching
    `CPiD` and Pico `Co_Lam`). `CoLam`, `CoLamR`, and `CoLet` use
    `adjustLamBody`.
  * `adjustFixBody ca e` applies `adjustLamBody ca e` and wraps the body in an
    outer `ECast _ (shiftCo Zero ca)` so the right-hand `EFix a2 _` body has
    type `shiftTy Zero a2` (matching Pico `Co_Fix`).
  * `adjustCoLamBody e1 e2 e` substitutes
    `CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))`
    for coercion variable `Zero` (matching `CCoArr` and Pico `Co_CLam`).
  * `adjustLamBody`, `adjustFixBody`, and `adjustCoLamBody` do not short-circuit
    on `CoRefl`. Because `Co` has `CoVar`, substituting a `CoRefl` for a
    coercion variable would otherwise break substitution stability
    (`substLamBody`, `substFixBody`, `substCoLamBody`). By contrast, `KCo` has
    no coercion variables, so `adjustTLamBody k1 kco e` short-circuits on
    `KCoRefl` (matching `adjustAllBody` and `adjustFunBody`), which lets
    `AppendixC.Congruence.LTTLam` emit `CoTLam (KCoRefl k') eb` with exact
    right endpoint `TTm (ETLam k' (unreflect u2))`.
* **Binder context invariants (`CTLam`, `CCoLam`, `CAbsurd`):**
  * `CTLam` checks the two reflected body endpoints in `EType k1 : relCtx g`
    (not `relCtx (EType k1 : g)`). Preserving the irrelevant `EType k1` binder
    prevents an erased `KTy a` binder from typing as a runtime `EVar Zero`.
  * `CCoLam` allows heterogeneous nominal equality endpoints `t1 ~ s1` and
    `t2 ~ s2` (consistent with item 3) and requires `DevoidCo (True : []) cb`
    so completeness (`Complete.completeNDevoid`) erases the body coercion
    without referencing the bound coercion variable via
    `EraseCoerFree.coerUnusedTy`.
  * `CAbsurd` checks `c1` and `c2` in `relCtx g` against `Apart` endpoints and
    matches `TyAbsurd` directly. Because `EAbsurd` erases to `UErased`,
    `completeNDevoid` closes `CAbsurd` with `JoinRefl`.
* **Appendix C congruence lifting (`LTTLam`, `LTAbsurd`):**
  `DHCore.Dep.AppendixC.Congruence` adds `LTTLam` (using `CoTLam (KCoRefl k')`)
  and `LTAbsurd` (using `CoAbsurd`) to `LiftTy` and `liftCo`.
* **`.ohs` format v8 (`ohsVersion = 8`) and lossless `.dhs`:** adds `NCoLam`,
  `NCoLamR`, `NCoTLam`, `NCoCoLam`, `NCoFix`, `NCoLet`, and `NCoAbsurd` to
  `DHCoreHost.OHS`, and adds contextual coercion forms `lamCo`, `lamRCo`,
  `tlamCo`, `coLamCo`, `fixCo`, `letCo`, and `absurdCo` to
  `DHCore.Dep.Surface.{AST,Parse,Resolve}` and `DHCoreHost.SurfaceDhs`.
* **GHC Core boundary:** the `dependent-ghc` fork has no `LamCo`, `CLamCo`,
  `FixCo`, `LetCo`, or `AbsurdCo` constructors in `GHC.Core.TyCo.Rep.Coercion`.
  Per `PLAN.md`, kernel static derivations (`test/DepStatic.hs`), runtime
  accepting and rejecting checks (`test/DepTests.hs`), Surface `.dhs` tests
  (`test/DepSurface.hs`), and `.ohs` v8 roundtrip and version-rejection tests
  (`importer/TestOhsLink.hs`, rejecting formats `1`, `3`, `4`, `5`, `6`, and
  `7`) stand in for real Core examples.

### Appendix C theorem mapping (Slice 11d)

The table below maps every numbered definition, notation, property, lemma, and
theorem of Eisenberg's thesis Appendix C (pages 221 to 267) to the second
kernel. Every statement was verified directly against the thesis PDF and the
kernel source.

Status values:

* `exact`: the kernel proves the same statement (modulo de Bruijn indexing and
  separated `Ty`/`Expr` syntax).
* `stronger`: the kernel proves a strictly stronger statement from which the
  thesis statement follows directly.
* `differs`: the kernel proves a related or partial statement whose hypotheses,
  scope, or representation differ from the thesis.
* `missing`: no kernel counterpart exists yet; the tracking slice is named in
  parentheses.

| Thesis | Name | Kernel module and identifier | Status |
| --- | --- | --- | --- |
| C.1 | Def: Free variables (`fv`) | `DHCore.Dep.Fresh` (`FreshK`, `FreshTy`, `FreshCo`, `FreshRCo`, `FreshE`); `DHCore.Dep.Indexed` (`Fin n`) | `differs` (de Bruijn indices replace names; `Fresh*` tracks absence and `Indexed` enforces scope bounds) |
| C.2 | Def: Context extension (`Γ ⊆ Γ'`) | `DHCore.Dep.Context` (`Insert`, `Relax`) | `differs` (`Insert` models single-binder insertion; `Relax` models increasing relevance) |
| C.3 | `dom/Rel` | `DHCore.Dep.Check.relCtxLength`, `DHCore.Dep.Roles.ctxLenRel` | `exact` (domain equality is `lenCtx (relCtx g) :~: lenCtx g`) |
| C.4 | `Subsequence/Rel` | `DHCore.Dep.Context.insertRel` | `differs` (proved for single insertion `Insert`; no multi-entry subsequence relation) |
| C.5 | `Rel` is idempotent | `DHCore.Dep.AppendixC.ContextLemmas.relIdem`; `DHCore.Dep.Context` (`relaxRel`, `relaxAll`) | `exact` (`relIdem` proves `relCtx (relCtx g) :~: relCtx g`) |
| C.6 | Increasing relevance (parts 1 to 7) | `DHCore.Dep.Rel` (`rxTy`, `rxKind`, `rxKArgs`, `rxKFields`, `rxMatchHead`, `rxCo`, `rxCoArgs`, `rxRCo`, `rxRCoArgs`, `rxAlts`, `rxAltsR`, `rxSlotsOk`, `rxRuntime`, `rxLitBranches`, `rxStep`, `rxValue`, `rxCastRVal`, `rxWitness`, `rxTrace`); `DHCore.Dep.AppendixC.ContextLemmas` (`rxWfKind`, `rxRuntime`, `rxWfEntry`, `rxWfCtx`) | `exact` (parts 1 to 7 hold for arbitrary partial `Relax`, including contextual `Step` via `rxStep`) |
| C.7 | Type variable kinds | `DHCore.Dep.AppendixC.SubcontextLookup` (`lookupSubctxEntry`, `lookupTypeVarSubctx`, `lookupTermVarSubctx`, `lookupRetVarSubctx`, `lookupRelVarSubctx`, `weakenFromSuffix`); `DHCore.Dep.LocalContext.lookupEntryWf` | `exact` (extracts unweakened `WfEntry`/`WfKind`/`RuntimeType` in the strict prefix suffix `g0` and `relCtx g0` with strict length bound `LTNat (lenCtx g0) (lenCtx g)` and exact `shiftEntryN` relation) |
| C.8 | Coercion variable kinds | `DHCore.Dep.AppendixC.SubcontextLookup` (`lookupCoerVarSubctx`, `lookupRepVarSubctx`); `DHCore.Dep.LocalContext.lookupEntryWf` | `exact` (extracts unweakened nominal and representational endpoint kindings in `g0` and `relCtx g0` with strict length bound `LTNat (lenCtx g0) (lenCtx g)`) |
| C.9 | Context regularity | `DHCore.Dep.LocalContext.WfCtx` (`ExtendCtx`) | `missing (tracked in 11d)` (typing, kinding, and coercion leaves omit `WfCtx` and `WfSig`; only `WfCtx` yields suffixes) |
| C.10 | Weakening (parts 1 to 7) | `DHCore.Dep.Weaken` (`wfKindWk`, `kindWk`, `kargsWk`, `kfieldsWk`, `matchHeadWk`, `coWk`, `coArgsWk`, `rcoWk`, `rcoArgsWk`, `tyWk`, `altsWk`, `altsRWk`, `slotsOkWkEnv`, `runtimeWk`, `litBranchesWk`, `stepWk`, `valueWk`, `castRValWk`, `fieldWk`, `witnessWk`, `traceWk`); `DHCore.Dep.AppendixC.ContextLemmas` (`wfEntryWk`, `wfCtxWk`) | `exact` (parts 1 to 7 hold for arbitrary single `Insert`, including part 6 `WfCtx` telescope weakening and part 7 contextual `Step`) |
| C.11 | Strengthening (parts 1 to 7) | `DHCore.Dep.AppendixC.Strengthen` (`wfKindStrengthen`, `kindStrengthen`, `coStrengthen`, `rcoStrengthen`, `tyStrengthen`, `wfCtxStrengthen`, `stepStrengthen` and shifted forms) | `stronger` (unconditional structural strengthening across all 7 parts via `Insert` and `Fresh*`, without requiring `WfSig`, `WfCtx`, or inhabitation of the dropped entry) |
| C.12 | Scoping (parts 1 to 7) | `DHCore.Dep.Indexed` (`LocalScope`); `DHCore.Dep.AppendixC.Scoping` (`eraseTermScoped`, `wfKindScopedU`, `kindTyScopedU`, `tyExprScopedU`, `tyTypeScopedU`, `tyScopedU`, `wfCtxScopedU`, `sigDeclScoped`; `unscopedCoNotImage`, `unscopedExprNotImage`) | `differs` (parts 1 to 6 hold unconditionally on runtime and coercion erasures; part 7 extracts exact raw `I.Image*` scoping from `WfSig`; pre-11c coercion leaves refute raw `I.ImageCo`/`I.ImageE` scoping as mechanized by `unscopedExprTyped` and `unscopedExprNotImage`; full raw scoping tracked in 11c) |
| C.13 | Prop: Domain of `match` | `DHCore.Dep.Family.Match` (`MatchU`, `MatchesU`), `DHCore.Dep.Family.Decide` (`matchingU`, `reflectsMatch`) | `differs` (constructors bind positional telescopes without unification; type-family matching is proved explicitly) |
| C.14 | Prop: `match` is sound | `DHCore.Dep.Family.Decide` (`matchingU`, `matchingUs`), `DHCore.Dep.Family.Select` (`selectBranch`, `reflectBranch`) | `differs` (explicit sound family matchers replace the axiomatized unifier) |
| C.15 | Prop: `match`/substitution | `DHCore.Dep.Par` (`stepFamilyMatch`, `stepFamilyMiss`, `stepOrdered`, `parNomSubst`) | `differs` (family-match stability is proved under `ParNom` on erased spines) |
| C.16 | Uniqueness of signatures | `DHCore.Dep.Meta.lookupUnique`, `DHCore.Dep.Sig.lookupUnique` | `exact` (positional `Nat` indexing in `Sig` gives unconditional lookup uniqueness) |
| C.17 | Uniqueness of contexts | `DHCore.Dep.Context.lookupEntryUnique` | `exact` (positional de Bruijn lookup in `List Entry` is unconditionally unique) |
| C.18 | Determinacy of type constants | `DHCore.Dep.Meta.lookupUnique`, `DHCore.Dep.Sig.fieldsOfUnique` | `exact` (follows directly from `Lookup` and `FieldsOf` uniqueness) |
| C.19 | Values do not step | `DHCore.Dep.Step.valueNoStep` (`lamNoStep`, `literalNoReduction`) | `exact` |
| C.20 | Determinacy (parts 1 to 3) | `DHCore.Dep.AppendixC.Determinacy` (`kindUnique`, `tyUnique`, `coUnique`, `coArgsUnique`, `rcoUnique`, `rcoArgsUnique`); `DHCore.Dep.Step` (`coUnique`, `coArgsUnique`, `rcoUnique`, `rcoArgsUnique`, `stepUnique`, `fieldReductionUnique`) | `stronger` (parts 1, 2, and 3 all hold unconditionally with no `WfSig` or `WfCtx` premises) |
| C.21 | `Cev` prepend relevant type | `DHCore.Dep.AppendixC.Telescopes.Cev` (`TeleCevOk`, `teleCevConsPi`) | `exact` (prepends a relevant `TelePi` binder to snoc-ordered `TeleCevOk` via `substTeleEqSnoc`) |
| C.22 | `Cev` prepend irrelevant type | `DHCore.Dep.AppendixC.Telescopes.Cev` (`TeleCevOk`, `teleCevConsAll`) | `exact` (prepends an irrelevant `TeleAll` binder to snoc-ordered `TeleCevOk` via `substTeleEqSnoc`) |
| C.23 | `Cev` prepend coercion | `DHCore.Dep.AppendixC.Telescopes.Cev` (`TeleCevOk`, `teleCevConsCo`) | `exact` (prepends a nominal coercion `TeleCo` binder to snoc-ordered `TeleCevOk` via `substTeleEqSnoc`) |
| C.24 | `Vec` append relevant type | `DHCore.Dep.AppendixC.Telescopes` (`teleVecSnocPi`, `teleVecAppend`); `DHCore.Dep.Meta.kArgsRevToKArgs` | `exact` (right-extension and concatenation for retained `TelePi` binders in heterogeneous `TeleVecOk`) |
| C.25 | `Vec` append irrelevant type | `DHCore.Dep.AppendixC.Telescopes` (`teleVecSnocAll`, `teleVecAppend`); `DHCore.Dep.Meta.kArgsRevToKArgs` | `exact` (right-extension and concatenation for irrelevant `TeleAll` binders in heterogeneous `TeleVecOk`) |
| C.26 | `Vec` append coercion | `DHCore.Dep.AppendixC.Telescopes` (`teleVecSnocCo`, `teleVecAppend`) | `exact` (right-extension and concatenation for nominal coercion `TeleCo` binders in heterogeneous `TeleVecOk`) |
| C.27 | `Vec`/`Cev` equivalence | `DHCore.Dep.AppendixC.Telescopes.Cev` (`teleVecToCev`, `teleCevToVec`) | `exact` (bidirectional equivalence combining C.21–C.23 and C.24–C.26) |
| C.28 | Vector lengths | `DHCore.Dep.AppendixC.Telescopes.Cev` (`teleVecLen`, `teleCevLen`, `teleCoVecLenL`, `teleCoVecLenR`); `DHCore.Dep.AppendixC.AppSpine.exprTeleVecLen`; `DHCore.Dep.AppendixC.VecSubst.vecSubstLen`; `DHCore.Dep.Preserve` (`kargsSameLenKinds`, `envLenEq`) | `exact` (vector lengths match telescope lengths across `TeleVecOk`, `TeleCevOk`, `TeleCoVecOk`, `ExprTeleVecOk`, `VecSubstOk`, `KArgs`, and `EnvOk`) |
| C.29 | Vector kinds | `DHCore.Dep.Typing` (`KArgs`, `SlotsOk`, `CoArgs`, `RCoArgs`), `DHCore.Dep.Preserve.EnvOk` | `differs` (pattern matching on each vector judgment extracts component derivations directly) |
| C.30 | Application inversion | `DHCore.Dep.AppendixC.AppSpine` (`appSpineInvertSteps`, `appSpinePrefixType`, `appSpineInvertKnown`; counterexample `c30AppTyped`, `c30UnrestrictedFalse`); `DHCore.Dep.Preserve.Inversion.splitAppKind` | `exact` (unconditional step-by-step inversion and exact known-telescope inversion cover every thesis use; unrestricted wording refuted inside the kernel by `c30UnrestrictedFalse` — see "Confirmed gap in application inversion (Lemma C.30)") |
| C.31 | Telescope application | `DHCore.Dep.AppendixC.AppSpine` (`exprTeleApp`, `exprTeleAppSplit`, `ExprTeleVecOk`); `DHCore.Dep.Meta` (`kArgsToKind`, `applyGAlt`, `applyAlt`) | `exact` (unified mixed-spine telescope application across `TAll`, `TPi`, `TArr`, `TCoArr`, and `TCoArrR`) |
| C.32 | Telescope instantiation (`η@γ̄`) | `DHCore.Dep.AppendixC.Telescopes` (`teleInstCo`, `kargsInstCo`, `TeleCoVecOk`, `instTeleCo`) | `exact` (iterates `CInst`, `CInstR`, and `CCoInst` over heterogeneous `TAll`/`TPi`/`TCoArr` telescopes and bridges from `KArgs`/`CoArgs`) |
| C.33 | Value substitution | `DHCore.Dep.Subst.valueSubst` | `differs` (requires coherent `cohEvidence k0 e0` and `SubstAt` for contextual `VCastR` coercion premises; tracked in 11d) |
| C.34 | Substitution/erasure (`⌊τ⌋[⌊σ⌋/a] = ⌊τ[σ/a]⌋`) | `DHCore.Dep.Erase` (`eraseSubstKind`, `eraseSubstTy`, `eraseSubstTys`, `eraseSubstE`, `eraseSubstEs`) | `differs` (requires coherent `cohEvidence k0 e0` so `eraseTy (reflect e0) = eraseE e0`; arbitrary incoherent `Repl` cannot satisfy it; tracked in 11d) |
| C.35 | Type substitution (parts 1 to 7) | `DHCore.Dep.Subst` (`wfKindSubst`, `kindSubst`, `kargsSubst`, `kfieldsSubst`, `matchHeadSubst`, `coSubst`, `coArgsSubst`, `rcoSubst`, `rcoArgsSubst`, `tySubst`, `altsSubst`, `altsRSubst`, `slotsOkSubstEnv`, `runtimeSubst`, `litBranchesSubst`, `stepSubst`, `valueSubst`, `castRValSubst`, `fieldSubst`, `witnessSubst`, `traceSubst`); `DHCore.Dep.AppendixC.ContextLemmas` (`wfEntrySubst`, `wfCtxSubst`) | `differs` (parts 1 to 7 all hold under `SubstAt` / coherent canonical `Repl`, including part 6 `WfCtx` substitution and part 7 contextual `Step`) |
| C.36 | Coercion substitution (parts 1 to 7) | `DHCore.Dep.Subst` (`HitCoer`, `HitRep` in `SubstAt`; `stepSubst`); `DHCore.Dep.AppendixC.ContextLemmas.wfCtxSubst` | `differs` (handled uniformly with C.35 for all 7 parts, including part 6 `WfCtx` substitution and part 7 contextual `Step`) |
| C.37 | Vector substitution | `DHCore.Dep.AppendixC.VecSubst` (`VecSubstOk`, `vecSubstWfKind`, `vecSubstKindThm`, `vecSubstType`, `vecSubstCoThm`, `vecSubstRCoThm`, `vecSubstWfCtx`, `vecSubstStep`, `teleVecToSubst`, `exprTeleVecToSubst`); `DHCore.Dep.Preserve.envSubstKind` | `exact` (iterated vector substitution across all 7 judgments with arbitrary suffix context `loc` and bridges from `TeleVecOk` and `ExprTeleVecOk`) |
| C.38 | Type-in-type (`Type : Type`) | — | `missing (tracked in 11e)` (`KType` is a `Kind`, not a `Ty`) |
| C.39 | Telescopes (`dom(Δ) : Δ`) | `DHCore.Dep.AppendixC.Telescopes` (`idTelescopeKArgs`, `idTelescopeKArgsIn`, `idDeclAppKind`, `idNewDeclAppKind`, `idFamilyAppKind`) | `exact` (`domVars (lenKinds ks)` satisfies `KArgs` in `paramCtxAcc base ks` for any ambient context `base` and well-formed `WfKinds`) |
| C.40 | Type constant telescopes | `DHCore.Dep.Preserve.wfKindsAt`, `DHCore.Dep.Context.wfDeclAt`, `wfConAt` | `differs` (extracts `WfKinds` and `WfCon`/`WfSlots` from `WfSig` rather than a combined `WfCtx`) |
| C.41 | Type constant kinds | `DHCore.Dep.Typing.KCon`, `declKindTRK` | `differs` (`KCon` assigns `declKind ks` to `TCon d` directly; data constructors are expressions typed by `TyCon`) |
| C.42 | Type constant inversion | `DHCore.Dep.Meta.kindToKArgs`, `DHCore.Dep.Preserve.Inversion.splitAppKind` | `differs` (inverts saturated datatype spines `tConSpine` to `KArgs` and partial spines to `SplitAppKind`) |
| C.43 | Kind regularity | `DHCore.Dep.Regularity` (`cappKindWf`, `cappKindWfLocal`), `DHCore.Dep.SourceRegularity.sourceRuntime`, `DHCore.Dep.Check.RetainedKinds` | `missing (tracked in 11c)` (`cappKindWf`/`cappKindWfLocal` prove `KCApp` regularity and partial runtime-sort helpers exist; full regularity for every form requires 11c) |
| C.44 | Proposition regularity | `DHCore.Dep.Check.EndpointKinds` (`nominalEnd`, `repEnd`) | `missing (tracked in 11c)` (checker recovers endpoint kinds on demand; unconditional lemma requires 11c) |
| C.45 | Correctness of `build_kpush_co` | `DHCore.Dep.Preserve.kpushParamsOk`, `pushSlotsOk`, `pushSlotsOkR` | `differs` (nominal `SPush` proves Pico's `build_kpush_co` directly via `kpushParamsOk` and `pushSlotsOk` with no `CoField` primitive; representational `SPushRCon` keeps symbolic `CoFieldR` and `RCoField` in `pushSlotsOkR`) |
| C.46 | Preservation | `DHCore.Dep.Preserve.preserveOpen`, `preserve` | `exact` (proved in every context `g` without `NoCoer g` via contextual `Step` and unconditional `coUnique`/`rcoUnique`) |
| C.47 | Def: Coercion erasure | `DHCore.Dep.Erase` (`eraseKind`, `eraseTy`, `eraseE`) | `differs` (role-independent with `UNom` barrier; also drops constructor type args, lambda/case annotations, and `ECaseR` index/coercion/result) |
| C.48 | Notation: Erased types in consistency proof | `DHCore.Dep.Untyped.U`, `DHCore.Dep.Par` (`ParNom`, `ParRep`) | `exact` (dedicated erased syntax `U` with nominal and representational parallel reduction) |
| C.49 | Notation: Reduction | `DHCore.Dep.Par` (`ParNom`, `ParsNom`, `ParNomStar`, `JoinNom`, `ParRep`, `ParRepStar`, `JoinRep`) | `exact` |
| C.50 | Parallel reduction substitution | `DHCore.Dep.Par.parNomSubst`, `parNomSubstParamsU`, `parRepSubst` | `stronger` (follows immediately from two-sided `parNomSubst` with `parNomRefl`, and vector `parNomSubstParamsU`) |
| C.51 | Parallel reduction substitution in parallel | `DHCore.Dep.Par.parNomSubst`, `parRepSubst`, `parRoleSubst` | `differs` (proved for single-variable substitution in both polarities; vector `parNomSubstParamsU` steps only the parameter list) |
| C.52 | Parallel repeated reduction substitution | `DHCore.Dep.AppendixC.ParExt` (`starNomSubst2`, `joinNomSubst2`, `starRepSubst2`, `joinRepSubst2`); `DHCore.Dep.Par` (`joinNomSubst2`, `starNomSubst`, `starNomSubstArg`, `starRepSubst`, `parsNomStarSubstParams`) | `exact` (two-sided multi-step substitution proved for both `ParNomStar` and `ParRepStar`) |
| C.53 | Application reduction | `DHCore.Dep.Par.fromConNom`, `fromApplyTyNom`, `nominalSpine`, `fromNodeRepData` | `differs` (constructor type args are erased, so head preservation is stated separately for `UCon`, `applyTyU`/`uConApp`, and `UNode Zero`) |
| C.54 | Local diamond | `DHCore.Dep.Par.triangleNom` (`devNom`), `triangleRep` (`devRep`) | `stronger` (proves Takahashi's complete-development triangle property for both `ParNom` and `ParRep`) |
| C.55 | Confluence | `DHCore.Dep.Par.confluenceNom`, `confluenceRep` | `exact` |
| C.56 | `Π`-reduction | `DHCore.Dep.Par.fromNodeNom`, `fromNodeRepSucc` | `exact` (all `Π` and binder formers erase to `UNode (Succ _)`; proved directly for multi-step `ParNomStar`/`ParRepStar`) |
| C.57 | `λ`-reduction | `DHCore.Dep.Par.ParNom` (`PNLam`) | `differs` (no standalone `fromLamNom` wrapper because `ULam` is never a type head; immediate by `PNLam` inversion) |
| C.58 | Matchable application reduction | `DHCore.Dep.Par.fromTyAppNom`, `tyAppJoinNom` | `differs` (holds for type-level `TApp`, which erases to `UTyApp`; `TyApp` allows `EApp` at any `TArr mf` and erases to `UApp` where `PNBeta` fires; safety holds because `CAppL`/`CAppR` decompose only `TApp` and `TyLam` builds only `Unmatchable` arrows; tracked in 11d/11i) |
| C.59 | Coercion substitution/erasure (`⌊τ[γ/c]⌋ = ⌊τ⌋`) | `DHCore.Dep.Erase.eraseSubstTy`, `eraseSubstE` | `differs` (single-namespace coercion binders substitute a coherent `unitBody` dummy and shift higher indices rather than leaving `eraseTy` unchanged; tracked in 11d) |
| C.60 | Type constant kinds shape | — | `missing (tracked in 11c)` (needed only for part 2 of C.62) |
| C.61 | Def: Joinability | `DHCore.Dep.Par.JoinNom`, `JoinRep` | `exact` |
| C.62 | Completeness of type reduction (parts 1 and 2) | `DHCore.Dep.Complete` (`completeNDevoid`, `completeRDevoid`, `completeKCoDevoid`, `completeN`, `completeR`, `completeKCo`) | `differs (tracked in 11c)` (part 1 holds for `CoHas`, `RCoHas`, and explicit `KCoHas` under per-coercion `AllAlmostDevoid`/`AllAlmostDevoidR`/`AllAlmostDevoidK` (`c #̃ γ`), with `completeN`/`completeR`/`completeKCo` as `NoCoer g` wrappers; part 2 kind joinability for arbitrary heterogeneous `CoHas` and irreducible `KCoKind` is tracked in 11c) |
| C.63 | Def: Erased values | `DHCore.Dep.Par` (`fromNodeNom`, `fromConNom`, `fromTyAppNom`, `fromVarNom`) | `differs` (no separate `ErasedValue` predicate; head preservation is stated per constructor of `U`) |
| C.64 | Def: Consistency over erased types | `DHCore.Dep.Complete` | `differs` (omits an intermediate `∝` relation and proves head agreement/disjointness directly from `JoinNom`/`JoinRep`) |
| C.65 | Consistency is reflexive | `DHCore.Dep.Par.joinNomRefl`, `joinRepRefl` | `differs` (subsumed by joinability reflexivity; no `∝` relation) |
| C.66 | Consistency is symmetric | `DHCore.Dep.Par.joinNomSym`, `joinRepSym` | `differs` (subsumed by joinability symmetry; no `∝` relation) |
| C.67 | Reduction preserves values | `DHCore.Dep.Par` (`fromNodeNom`, `fromConNom`, `fromTyAppNom`, `fromVarNom`, `visibilityNomStar`, `fromNodeRepSucc`, `fromNodeRepData`) | `differs` (proved per rigid head rather than for a single `ErasedValue` predicate) |
| C.68 | Consistency of reduction | `DHCore.Dep.Par` (`fromNodeNom`, `fromConNom`, `fromTyAppNom`, `fromNodeRep*`) | `differs` (subsumed directly by head preservation; no `∝` relation) |
| C.69 | Consistency of reductions | `DHCore.Dep.Par` (`fromNodeNom`, `fromConNom`, `fromTyAppNom`, `fromNodeRep*`) | `differs` (subsumed directly by multi-step head preservation) |
| C.70 | `Π`-expansion (one step) | `DHCore.Dep.Par.nodeJoinNom`, `DHCore.Dep.Complete.funJoinsNom`, `funJoinsRep` | `differs` (both sides of `MkJoin` reduce forward directly via `fromNodeNom`/`fromNodeRepSucc`) |
| C.71 | `Π`-expansions (multi-step) | `DHCore.Dep.Par.nodeJoinNom`, `DHCore.Dep.Complete.funJoinsNom`, `funJoinsRep`, `rOpenAllSameKind` | `differs` (same as C.70) |
| C.72 | Joinable types are consistent | `DHCore.Dep.Complete.apartHeadAbsurd`, `sameKindTagFromJoin`; `DHCore.Dep.Par.nodeJoinNom`, `conJoinNom`, `conAppJoinNom`, `nodeNotConNom` | `differs` (direct joinability-to-head-conflict lemmas replace `∝`) |
| C.73 | Erasure/consistency | `DHCore.Dep.Complete.headForm`, `apartHeadAbsurd` | `differs` (connects `TyHead` directly to erased `HeadForm` without `∝`) |
| C.74 | Consistency | `DHCore.Dep.Complete` (`absurdOpen`, `absurdClosed`, `openCon`, `closedCon`, `proIndex`, `rOpenDataEq`, `rOpenPrimEq`, `rOpenAllSameKind`, `rOpen*Not*`) | `differs` (proves each required nominal and representational consistency consequence directly under `NoCoer g` and `[]`, without a single `∝` predicate) |
| C.75 | Canonical forms | `DHCore.Dep.AppendixC.OpenEval` (`canonicalForms`, `canonArr`, `canonPi`, `canonAll`, `canonCoArr`, `canonCoArrR`, `canonExists`, `canonCon`, `canonMatch`, `canonPrim`); `DHCore.Dep.Eval` | `stronger` (standalone unified canonical forms theorem across all 9 runtime value type heads in any coercion-free context `NoCoer g`, not just empty `[]`) |
| C.76 | Value types | `DHCore.Dep.AppendixC.ValueTypes` (`ValueTy`, `BareValue`, `bareValueType`, `valueType`, `valueTypeJoinRep`, `newtypeFnNotValueTy`, `valueTyRepConsistent`, `closedFunTypeHead`, `openFunTypeHead`); `DHCore.Dep.Complete.closedFunSpine` | `exact` (unconditional `ValueTy` across all 9 canonical value heads for uncast `BareValue`, matching Pico's `v`; general `Value` including `VCastR` is classified as a `ValueTy` or representationally coerced from one, with `newtypeFnNotValueTy` witnessing why `VCastR` exceeds bare `ValueTy`) |
| C.77 | Type constant parents | `DHCore.Dep.Typing.declKindTRK`, `TyCon` | `differs` (every `MkDecl`/`MkNewDecl` kind returns `KType` by construction and every data constructor targets `tConApp d ts`) |
| C.78 | Progress | `DHCore.Dep.AppendixC.OpenEval.openProgress` (`IrrelOnly`); `DHCore.Dep.ScopedSelector.OpenReflect.progressOpen`; `DHCore.Dep.Eval.progress` | `exact` (`openProgress` holds in arbitrary irrelevant-only context `IrrelOnly g`; `Value` includes `CastRValue`) |
| C.79 | Def: Expression values | `DHCore.Dep.EraseThm.Step.RValue` | `differs` (runtime values over `RTerm`; `ETLam` erases to `RLam` rather than disappearing) |
| C.80 | Expression substitution | `DHCore.Dep.EraseThm.Step.eraseSubst`, `eraseSubstEs` | `exact` (proved for arbitrary `Repl`) |
| C.81 | Irrelevant expression substitution | `DHCore.Dep.EraseThm.Step.irrelSubst` (`irrelSubstAlts`, `irrelSubstAltsR`, `irrelSubstSlots`, `irrelLitArms`) | `differs` (in de Bruijn syntax, proves `substRTerm c s (eraseTerm e) :~: substRTerm c RAbsurd (eraseTerm e)` for any `AtIrrel g c`, covering `EType`, `ECoer`, and `ECoerR`) |
| C.82 | Expression substitution of coercions | `DHCore.Dep.EraseThm.Step.eraseSubst`, `irrelSubst` | `differs` (subsumed by `eraseSubst` and `irrelSubst` because coercion binders share the single de Bruijn namespace) |
| C.83 | Type erasure (forward simulation) | `DHCore.Dep.EraseThm.Step.eraseStep`, `eraseStepW`; `DHCore.Dep.EraseThm.eraseSteps`; `DHCore.Dep.AppendixC.C83Counterexample` (`c83UntypedStep`, `c83EraseNotStepsTo`, `c83UntypedC83False`) | `differs` (adds `HasType sig g e a`; confirmed thesis gap on PDF pages 100, 131, and 261–262 makes the untyped thesis statement false, as mechanized by `C83Counterexample`) |
| C.84 | Expression redexes | `DHCore.Dep.EraseThm.rStepNotValue` (from `eraseValue` and `rValueNoStep`) | `differs` (states `RStep (eraseTerm e) r' -> Value sig e -> Absurd`; `Value` includes coerced values `VCastR`) |
| C.85 | Expression values do not step | `DHCore.Dep.EraseThm.Step.rValueNoStep` | `exact` |
| C.86 | Types do not prevent evaluation | `DHCore.Dep.AppendixC.OpenEval` (`openTypesDoNotBlock`, `openReflectStep`, `openReflectSteps`, `noCoerReflectSteps`, `openEraseSteps`); `DHCore.Dep.EraseThm` (`typesDoNotBlock`, `reflectStep`, `reflectSteps`) | `stronger` (`openTypesDoNotBlock` holds in arbitrary irrelevant-only context `IrrelOnly g`, and `openReflectSteps`/`noCoerReflectSteps` prove multi-step converse simulation in any `NoCoer g`) |
| C.87 | Def: Unrestricted coercion variables (`⊢*_co`) | `DHCore.Dep.AlmostDevoid` (`DevoidCo`, `DevoidRCo`); `DHCore.Dep.Typing.CoHas` (`CCoArr`) | `differs` (`CCoArr` enforces `DevoidCo (True : []) b` matching Pico's `c #̃ γ`, including `CoGRefl`/`CoGReflFun` coercion arguments per §5.10.5.2; no separate `⊢*_co` judgment is needed because `completeNDevoid`/`completeRDevoid` take `AllAlmostDevoid` directly) |
| C.88 | Subsumption of coercion typing | `DHCore.Dep.Typing.CoHas` | `differs` (vacuous because there is only one nominal coercion judgment) |
| C.89 | Unrestricted proposition regularity | `DHCore.Dep.Check.EndpointKinds` | `missing (tracked in 11c)` (same status as C.44) |
| C.90 | (Almost) Congruence | `DHCore.Dep.AppendixC.Congruence` (`liftCo`, `liftCos`, `liftCoZero`, `liftCoZeroRet`, `LiftEnv`, `LiftTy`) | `differs` (lifts `γ : σ1 ~ σ2` across the full nominal `CoHas` fragment — closed/fresh, variable hit, `TCon`, `TFam`, `TApp`, `TArr`, `TAll` incl. matchability/index-domain variants, `TExists`, `TPi`, `TPro`, `CCall`, `CCase`, `CCaseR`; omits coercion binders matching C.90, domain-varying binders needing Pico `Co_Coh`, and `ELam`/`ELet`/`EFix` tracked in 9b/11e) |

## Compiler limitations and bugs

`repros/check-repros.sh` runs every repro and reports whether it still
shows the documented behaviour. See `repros/README.md` for the complete
table of all 40 repros and their current status on rev `17a91696fa`
(Wave 17: 0 open fork issues, 1 stock GHC `#15450`, and 39 changed).

All 39 fork compiler repros recorded during this project — including
`CseListLitCert`, `O0DepDropUnfoldings`, `CorePrepCallIndexDefaultLint`,
`CorePrepRetainedCoerceArg`, `RetainedArgNotCertified`,
`PartialPromotedCtorIface`, `TotalityExistentialNonPositive`,
`TotalityForeachSubtermNotTracked`, `TopLevelConstantIndex`,
`TopLevelConstantTypeMismatch`, `KindPolyRetained`,
`MutRecIndexedNotCertified`, `NonRecPolyAppIndexNotCertified`,
`SameModuleIndexedHelperNotCertified`, `PromotedRetainedGadtTypeable`,
`ClosedEvalRetainedCtor`, and all earlier issues — report `CHANGED` on
`17a91696fa`, and their workarounds in the kernel and examples (including
`sampleTag` in `DepDepFunCo.hs` and `substSelfShiftVarM` in
`DHCore.Dep.Erase`) have been removed.

(`DepMatchApp` is stock GHC `#15450`: `GHC.HsToCore.Pmc.getLdiNablas`
deliberately resets uninhabited ambient `Nablas` to `initNablas` so nested
matches in unreachable branches still warn; omitting unreachable alternatives
compiles with zero warnings in both stock GHC and the fork.)

On `3f4bda2ef3` (Wave 13+14+15) and `dd81c9d3e2` (Wave 16), Stage-0 SCT
acyclic pruning clears the `DHCore.Dep.Weaken` SCC and all five downstream
proof modules (`Weaken`, `Subst`, `Preserve`, `Run`, `EraseThm`): all 10/10
plain kernel modules (`DHCore.*`, including `DHCore.Check`) and 100% of every
proof and metatheory module in both kernels verify as `total` (`33/35`
existing modules, `2,276/2,314` = 98.4% `total`, 0 `partial`). Only the
genuinely non-SCT 6-function checking SCC in `DHCore.Dep.Check` (which feeds
synthesized types back into `checkKind`, cascading to `DHCore.Dep.Force.accepts`)
remains `unknown`. All tests pass at -O0 and -O2 with `-dcore-lint -dstg-lint`.

## 2026-12-04 update: 100% totality, `CheckedEnv`, `.ohs`, and `c2d60c0dc5`

* **100% kernel totality:** The `DHCore.Dep.Check` and `DHCore.Dep.Force.accepts`
  `unknown` verdicts recorded above are resolved. `python3 scripts/check-totality.py`
  now certifies all **4,559 / 4,559** standalone values across **110** kernel
  modules (including `DHCore.Dep.Check`, `DHCore.Dep.Force`, and
  `DHCore.Dep.Env`) as `total`, with `0` unknown, `0` partial, and `0` assumed
  verdicts.
* **Kernel `CheckedEnv` and `.ohs` boundary:** `DHCore.Dep.Env` stores verified
  types and verified bodies (`DefAssumed`, opaque `DefChecked`, transparent
  `DefTransparent`) and proves `closeCheckedDefs` into closed `HasType sig []`.
  Binary `.ohs` artifacts (`importer/DHCoreHost/OHS.hs`) carry an advisory
  `ohsKernelChecked` header flag for `--inspect`, which `dhcore-check` ignores
  so every standalone verification checks `WfSig` and every binding from
  scratch without linking `-package ghc`.
* **Compiler fix `c2d60c0dc5`:** Fixed a `-O2` Simplifier Core Lint failure hit
  in `test/DepEnv.hs` where `preInlineLetUnconditionally` inlined a non-exported
  `UninterpTableId` (`U:mkTagE`) into a protected retained argument.
  `preInlineLetUnconditionally` and `postInlineUnconditionally` now keep live
  table-owning bindings out of unconditional inlining in `RetainedCore` mode.

## 2026-12-06 update: Named `.ohs` v4 and per-item ABI hashing

* **Named `.ohs` v4 (`importer/DHCoreHost/OHS.hs`, `importer/DHCoreHost/Link.hs`):**
  Format version 4 replaces positional signature merging (`mergeSig`,
  `computePrefixMap`), heuristic structural seeding (`seedTyFromUpstream`),
  and whole-module MD5 fingerprints (`OhsImport`) with canonical names
  (`DeclKey`, `GlobalKey`, `OhsSlotRef`) and per-item ABI hashes.
* **Per-slot virtual base and ABI separation:** Each module declares only
  the upstream declaration entries (`DeclImport`) and global slots
  (`OhsGlobalImport`) that it references. `valAbiHash` covers a binding's
  key, assumed flag, and canonicalized type while excluding its body,
  because `KVarR` (`ERet a`) and `KVarO` (`ETerm a`) expose the same type
  to value consumers. `eqAbiHash` covers the canonicalized type and body
  of an `OhsTransparent` binding. Reordering upstream bindings, adding
  unrelated upstream declarations or bindings, or editing an opaque proof
  body preserves downstream ABI compatibility without re-exporting. Editing
  a transparent body invalidates `SlotEq` consumers with `ABI hash mismatch`
  while keeping `SlotVal`-only consumers valid.
* **Bundled non-`.ohs` declarations:** Declarations whose owning module is
  not among the linked `--dep` modules (for example `GHC.Internal.Types.Bool`
  or `DKProxy`) are emitted as `DeclDef` in every `.ohs` that uses them.
  `resolveDecls` deduplicates identical definitions across diamond branches
  (verifying both ABI hash and verbatim remapped `Decl` equality) and
  rejects conflicting definitions.
* **Zero kernel changes:** All naming, packing, linking, and ABI hashing
  live strictly in `importer/DHCoreHost/` and `importer/DHCore/DepImport.hs`.
  `src/DHCore/Dep/*` is unchanged, keeping 100% kernel totality intact.
  `dhcore-check`, `test-ohs-link`, `dhcore-comb`, and `test-comb` remain
  GHC-free.
* **Transparent mutually recursive source-table groups (layout L1 on Named `.ohs` v4):**
  When every member of a closed-type mutually recursive group has a source
  table and is not pinned by a declaration, `DepImport` emits transparent
  layout L1: one transparent group row (`GKGroup`, `DKGroup`) binding
  `g ~ EFix T (MkT rhs_1 ... rhs_n)`, followed by one transparent member row
  (`GKBinding`) per member `f_j ~ proj_j g`. Reductions unroll `g` once via
  the group equation, step `proj_j` to field `j` in fixed `1 + n` kernel
  steps (`unfoldGroupMember`), and fold `proj_k g` back to `f_k` via member
  equations (`replaceGroupMembersCo`). `buildPlainGroup` preserves external
  `SKGroupTuple` sharing once per referenced group per method.
  The reason for L1 over member-only rows with `proj_j (EFix ...)` (L2) is
  the fold-back, not cost: L2 still needs the member equations to fold
  recursive calls back to `f_k`, so L2 is not simpler, and L1 also binds a
  shared group value. Under Named `.ohs` v4, `SlotEq` consumers depend on
  `GKGroup`'s `eqAbiHash`, while `SlotVal`-only consumers prune `GKGroup`
  and remain ABI-compatible when the group body changes. When Slice 11f
  adds a native `letrec` (thesis section 5.13.1), that native form replaces
  L1's encoding.
* **Search-path auto-discovery (`-I` / `-i`) and standalone closed `.ohs` v4
  bundling (`--bundle` / `--entry`):** `DHCoreHost.Link` adds GHC-free
  search-path discovery (`discoverOhsDeps`, `discoverOhsUpstreamRoots`,
  `discoverOhsWith`, `ohsCandidatePaths`) and closed bundling
  (`bundleLinkedOhs`) with zero changes to `.ohs` v4 or `src/DHCore/`.
  - Discovery walks `ohsImportModules` with `inspectOhsBytes`, matches both
    `<Mod.Name>.ohs` and `<Mod/Name>.ohs` across every `-I`/`-i` directory
    (rejecting duplicates across search directories as ambiguous instead of
    shadowing), gives explicit `--dep` files precedence to deduplicate
    overlapping paths, checks module names and cycles before decoding, and
    returns topologically sorted upstreams.
  - A standalone bundle is a closed `.ohs` v4 module (`ohsImportModules = []`,
    `ohsGlobalImports = []`, `DeclDef` only). `dhcore-check --bundle`
    verifies every upstream and target binding with the kernel before writing
    the bundle and rejects `mutate` mode. When `--entry` flags are given,
    `bundleLinkedOhs` computes the backward de Bruijn closure over the
    combined telescope (`traverseVarsTy` / `traverseVarsExpr`), keeping both
    slots of any reachable `OhsTransparent` binding, keeping reachable
    `OhsAssumed` bindings as `OhsAssumed` so `[assumes: ...]` reporting
    remains sound, compacting reachable declarations in original `loSig`
    order, qualifying upstream display names (`Mod.name`) while keeping
    target names plain and canonical `ohbKey`s unchanged, and stamping
    canonical ABI hashes.
* **`.ohs` format versioning (`ohsVersion = 5`, `Note [OHS format version]` in `importer/DHCoreHost/OHS.hs`):**
  An `.ohs` file is an internal, re-exportable artifact, analogous to GHC's
  `.hi` file (`hiVersion`). Format changes do not keep historical `*Reserved`
  tombstone tags. Instead, each syntax or layout change bumps `ohsVersion`
  and compacts the wire constructors directly, and `getRawOhs` rejects older
  versions with a re-export message. Format v5 renames `ohsFormatVersion` to
  `ohsVersion` (and renames the `OhsModule` field to `ohsFileVersion`), bumps
  the version from `4` to `5`, deletes `NCoFieldReserved`, `FSFieldReserved`,
  and `FTagRetReserved`, and compacts `FlatNode`, `FSlot`, and `FSlotTag`.
  `TestOhsLink` verifies that formats `1`, `3`, and `4` are rejected with the
  re-export message.
* **Export withholding (`11g`, `Note [Withheld bodies]` in `DHCore.DepImport`):**
  Source-level body withholding (`f` without `(..)` in an export list) has
  no Core form for source-table functions: the fork empties the equation
  list of `T:f` in `.hi` but retains `D:T:f`, and `-O2` client Core casts
  by `D:T:f` when an exposed unfolding inlines. Keeping a transparent row
  for each source-table function is therefore faithful to Core. By contrast,
  a function without a source-table axiom (`WithheldBodyId`,
  `UninterpTableId _ _ True`, or an unbound non-source-table `Id`) never
  gets a type-level reduction by any path: `--dep` binds it as an opaque
  `BVar` with stripped unfoldings, and standalone imports track type
  context (`stInType`) so `varRef`, `tyIdRef`, and `inlineExt` reject
  direct and transitive interface unfoldings of withheld or uninterpreted
  identifiers before consulting value-level caches, while leaving
  value-level calls unchanged.
* **`-O2` CSE alias unfolding (`Note [Transparent alias unfolding]` in `DHCore.DepImport`):**
  At `-O2`, GHC top-level CSE can turn a transparent source-table row into
  an alias of another (`plusV = plusW`). `unfoldSharedAxiom` (`resolveTransparent`)
  follows chains of named `BTransparent` rows with cycle tracking,
  composing their `CoVar` equalities to unroll `EFix` (folding recursive
  calls back to the alias slot) or a transparent group projection.
  `replaceGroupMembersCo` also normalizes named transparent aliases for
  mixed-side equations. Aliases to non-transparent bindings and cycles fail
  closed.
* **Declarations over slots (Form A, `Note [Form A declarations over slots]` and `Note [Form A family slot ordering]` in `DHCore.DepImport`):**
  A kernel signature declaration (`MkDecl`, `MkNewDecl`, `MkFamilyDecl`) must
  be closed. Previously, `trDeclMasked` copied every local source-table
  function mentioned in a declaration and `pinnedSourceDefs` kept those
  `declRoots` pinned as `BDef` rows. Form A removes general declaration pins
  with zero changes to `src/DHCore/Dep/` and zero `.ohs` v4 wire-format
  changes:
  - `computeDeclSlots` discovers all transitively reachable top-level value
    slots in `stTopEnv` (both matched `BVar` rows and lazy-EPS unmatched
    `BUpSlot` rows) and orders them topologically with `(ModuleName, OccName)`
    tie-breaking.
  - `trDeclMasked` prepends one `KTy` parameter per slot before the unmasked
    GHC parameters, and every declaration use site threads the in-scope slot
    arguments (shifting nominal `SelTyCon` indices by the slot count and
    computing exact least kernel roles via `inferSigRoles` for `RCoCon` and
    `trNewAx`).
  - `orderBindsForSlots` topologically orders top-level binding groups so
    every unpinned local slot function precedes bindings that mention Form A
    declarations abstracting it, preserving original order when unconstrained.
  - **Type families:** `trFamilyRule` puts the Form A slots before the
    rule's captures in both the binder telescope and the patterns.
    Each slot kind can use only preceding slots. The parameter and
    capture kinds can use all the slots. The kernel checks the reconstructed
    left-hand side against the declaration and checks the actual
    arguments at their instantiated kinds.
  - **Open Point 2 (knots and declarations needing reduction):** GHC rejects
    function-declaration knots (`[GHC-70566]`), so no fallback is needed.
    Only local functions reduced via `D:T:f` inside a declaration
    (`declCoRoots` via `typeCoRuleTyCons`, `0` in self-host) stay pinned as
    the fast path until `MkDecl` supports coercion parameters (`ECoer`).
  - **ABI stability:** Because Form A declarations record only the `KTy` type
    of each slot and order slots canonically, editing a transparent function's
    body or reordering independent upstream slot functions preserves
    declaration ABI hashes and keeps `SlotVal`-only downstream `.ohs` modules
    valid without re-exporting, while invalidating `SlotEq` consumers with
    `ABI hash mismatch`.
* **Generic single-sorted syntax transport (Desc Stage 1, `DHCore.Dep.Desc1`):**
  `DHCore.Dep.Desc1` replaces `scripts/GenDep/Untyped.hs` (746 lines) and the
  generated proof boilerplate in `DHCore.Dep.Untyped` and
  `DHCore.Dep.EraseThm.RuntimeLemmas`.
  - `Tm1 tag` and `Arg1 tag` encode a single-sorted de Bruijn term with static
    payloads in `tag`, direct children (`AOne`), list children (`AMany`), and
    binders (`AUnder`). The datatype uses no arrow-kinded type variables, so it
    satisfies the exact `TyVarTrap` interface audit.
  - `DHCore.Dep.Desc1` proves all five shift/substitution commutation laws plus
    `shiftParams1` and `substSubstParams1` once generically.
  - `DHCore.Dep.Untyped` and `DHCore.Dep.EraseThm.RuntimeLemmas` keep their
    public datatypes (`U`, `RTerm`), constructors, `Eq`/`Show` instances, and
    exported lemma signatures unchanged, and transport every law through small
    structural homomorphisms (`toDesc`/`fromDesc`, `fromTo`, `toShift`,
    `toSubst`, `toSubstParams`, `fromShift2`). Keeping real datatypes instead
    of `type` + `pattern` synonyms avoids `U (..)` export bundling limits
    (`GHC-76037`) and retained `foreach` LHS pattern-synonym restrictions
    (`GHC-83605`), giving zero downstream source churn.
* **Slice `11g` importer coverage (2026-12-06, zero kernel or `.ohs` changes):**
  - **`DEFAULT [cv]` native index aliases (`Note [Native index alias alternatives]`):**
    `trCaseAlias` translates `case e of b { DEFAULT [cv] -> rhs }` into
    `ECoApp (EApp (ELamR Required bTy (ECoLam (TVar Zero) (shiftTy Zero idx')
    body')) scrut') coProof`. Because `TCoArr (TVar Zero) ...` mentions
    `TVar Zero`, `mkRetFun` always builds a dependent `TPi`; applying `scrut'`
    specializes the equality to `reflect scrut' ~ idx'` and `coProof` supplies
    the nominal witness. All Core Lint invariants are checked before
    translation, and malformed `DEFAULT` binder lists fail closed. Dead
    trailing proof `CoVar`s on non-vanilla constructors drop cleanly to
    `trCase` (`Note [Dead proof binders on non-vanilla alternatives]`), while
    live proofs stay in `trCaseR` and fail closed.
  - **Inlined transparent helpers in axioms (`Note [Joining axioms across inlined transparent helpers]`):**
    When GHC inlines a small transparent helper into a source-table function
    while `D:T:f` keeps the helper call on the right-hand side,
    `joinWithHelpers` runs only after `joinWithGroupMembers` fails, unfolding
    in-scope `BTransparent` / `BSharedUnfold` heads on either side through the
    checked three-step beta wrapper, reducing WHNF steps, and decomposing
    matching `TPro`, `CoCall`, and `ECase` (`CoCase`) frames with bounded fuel.
  - **Cast-proof bridging (`Note [Cast-proof bridging]`):** `bridgeCastTy`
    generalizes `TCast` stripping to nested and two-sided `TCast` chains via
    `CoGReflFun`, bridges `TFam` arguments via `CoFamilyCong`, bridges
    varying-domain `TPi` types via `CoPiD` + `CoPi`, and bridges
    `ECase`/`ECaseR` via `CoCase`/`CoCaseR`; `hasCastTy` also checks arrow and
    forall matchability flags. Uncovered cast middles continue to fail closed.
  - **Global `TermVarTy` (`Note [Global TermVarTy in types]`):** `trTy'`
    resolves in-scope slots to `TVar` and delegates pinned or unbound global
    `Id`s to `tyIdRef`, preserving fail-closed rejection on withheld,
    uninterpreted, or non-source-table globals (`Note [Withheld bodies]`).
  - **Call-argument apartness (`findApartCallCo`):** When `findApartCo` alone
    finds no head contradiction in an omitted or empty alternative,
    `findApartCallCo` propagates variable equalities into `CoCall` arguments
    and reduces transparent or step-reducible calls to expose apart heads.
* **Generic four-variable-sort syntax transport (Desc Stage 2, `DHCore.Dep.Desc`):**
  `DHCore.Dep.Desc`, `DHCore.Dep.Syntax.Desc`, and `DHCore.Dep.Syntax.DescLaws`
  replace `scripts/GenDep/Lemmas.hs`, `scripts/GenDep/Fresh.hs`, and
  `scripts/GenDep/Params.hs` (2,536 generator lines deleted; `renderScoped`
  moved to `scripts/GenDep/Indexed.hs` until Stage 3) and cut ~7,440 generated
  lines across `Lemmas`, `Eq`, `Fresh`, `Params`, and `Force` (~6,519 net LOC
  deleted across the repository).
  - `Tm4 tag`, `Arg4 tag`, and `Repl4 tag` encode the four variable namespaces
    (`VTy`, `VCo`, `VRCo`, `VEx`) in one first-order spine with zero
    arrow-kinded type variables (`0 TyVarTrap`). `FreshRepl4` flattens its four
    component freshness proofs into separate indices so GHC's positivity check
    certifies it as strictly positive.
  - `DHCore.Dep.Desc` proves all five shift/substitution commutation laws,
    decidable syntactic equality, generic freshness judgments/lemmas/decisions,
    and generic freshness forcing once.
  - `DHCore.Dep.Lemmas`, `DHCore.Dep.Eq`, `DHCore.Dep.Fresh`, and
    `DHCore.Dep.Params` keep the public datatypes in `DHCore.Dep.Syntax` and
    every exported lemma signature unchanged. `FreshK`..`FreshEs` wrap
    `FreshTm4`/`FreshTms4` with a retained syntax term to preserve the
    erased-term signatures of `adjacentShift*`, `freshShift*`, `freshIndep*`,
    and `freshSubst*`, and expose smart constructors (`fTyVar`, `fTyTMatchability`,
    `fTyTPrim`, etc.) for the manual proof sites. `DHCore.Dep.Force.freshTySize`
    replaces all 147 lines of `freshKSize`..`freshEsSize` with a 2-line call to
    `freshTm4Size`.
  - **Direct boolean freshness flags (`Note [Direct boolean freshness flags]`):**
    `freshFlagK`..`freshFlagEs` stay defined directly over `DHCore.Dep.Syntax`
    and bridge to `freshFlag4` via `freshFlagToDesc*`. GHC's source-table
    publicity check requires every datatype whose promoted constructors appear
    in a table's transitive callee closure to be in scope where a downstream
    source table (such as `DHCore.Dep.Sig.galtTy` via `DHCore.Dep.Retained.mkRetFun`)
    is certified; direct flags keep internal descriptor datatypes (`Tm4`,
    `Arg4`, `VarSort`, `SynTag`) out of `T:freshFlag*` and `T:mkRetFun`.
  - `DHCore.Dep.Params` proves all six parameter-substitution commutation laws
    and the iterated-substitution equivalence (`BoundedTm4`, `iterDist*4`,
    `substParamsEqIterTm4`) once on `Tm4 SynTag`, retiring monomorphic `IsList`
    in favour of `DHCore.Dep.Sig.Is`.
* **Generic scope-indexed syntax transport (Desc Stage 3, `DHCore.Dep.Indexed.Desc`):**
  `DHCore.Dep.Indexed.Syntax`, `DHCore.Dep.Indexed.Desc`, and
  `DHCore.Dep.Indexed.View` retire all remaining code generators
  (`scripts/GenDep/Indexed.hs`, `scripts/GenDep/Syntax.hs`, and
  `scripts/gen-dep.hs`, 1,327 generator lines deleted) and replace the
  generated bodies of `DHCore.Dep.Indexed`, `Indexed.Fixed`,
  `Indexed.Operations`, `Indexed.Params`, `Scoped`, and
  `Params.indexedBounded*` with generic `STm4` transport (zero generated
  modules remain in the repository, zero downstream proof churn, `0 TyVarTrap`).
  - `DHCore.Dep.Indexed.Syntax` keeps the concrete scope-indexed datatypes and
    `forgetK`..`forgetEs` separate from `STm4` so downstream `SourceTable`s
    never pull internal descriptor datatypes into their transitive closure.
  - `DHCore.Dep.Indexed.Desc` defines `STm4 tag s`, `SArg4 tag s`, `SRepl4 tag s`,
    and `SImage4`..`SArgsImage4` (using direct `foreach` fields rather than
    `Is` wrappers for strict positivity across polymorphic `tag`) and proves
    `elaborate*4`, `sfixedBound*4`, `srecover*4`, `sshift*4`/`forgetSShift*4`,
    `ssubst*4`/`forgetSSubst*4`, and `ssize*4` once generically.
  - `DHCore.Dep.Indexed.View` bridges concrete scoped syntax and `STm4 SynTag`
    via `toSDesc*` (using explicit `:` chains so `-O1`/`-O2` rewrite rules do
    not desugar list literals into `build` lambdas across GADT casts) and a
    two-pass structural fold (`fromSDescNode`/`fromDescNode` + non-recursive
    `fromSDescTag`/`fromDescTag` over total positional getters `atArg0`..`atArg5`),
    giving linear proof size and 100% structural totality.
  - `DHCore.Dep.Indexed.Operations` re-exports `shiftK`..`shiftEs` without
    `(..)` so `DHCore.Dep.Indexed.Context` stays free of `STm4` in its public
    source-table closure while all callers continue to transport via
    `forgetShift*` and `forgetSubst*`.
## Slice 10a-1: Standalone logical fragment, AVW17 NbE, and consistency

Slice 10a-1 lives exclusively in `src/DHCore/Dep/Logical/` (`Positivity`,
`Typing`, `Skeleton`, `NbE`, `Consistency`, and facade `DHCore.Dep.Logical`),
with zero edits to `Syntax.hs`, `Typing.hs`, `Step.hs`, `Preserve.hs`,
`Check.hs`, `OHS.hs`, `Surface/*`, or `importer/*`.

### Provenance and Slice 10 stage boundary

Slice 10a-1 is **not** derived from the System DE Coq mechanization. It is an
original mechanization in Dependent Haskell over this Pico and System DR
kernel, using the AVW17 type-shape and logical-relations NbE method.

Slice 10 is divided into three distinct stages:

* **Slice 10a-1 (merged here):** standalone logical soundness for the
  non-recursive core of current `DHCore.Dep.Syntax`, guarded by strict
  positivity, acyclic newtypes, `EFix`-freedom, and invisible two-level
  predicative stratification (`L0`/`L1`).
* **Slice 10a-2 (separate development under `DHCore.Dep.Sized`):**
  standalone Agda/AVW17 sized inductive and coinductive types (`Size`,
  `Size0`, `SizeUp`, `SizeMax`, `<#`, `<=#`, `ExtSize`, `Infty`) with guarded
  recursion and corecursion (orthogonal sibling of `DHCore.Dep.Logical` and
  `DHCore.Dep.Linear`).
* **Slice 10b (future compiler integration):** connecting GHC Core's
  `%L`/`%P` termination modality and `GHC.Size` primitives once GHC's
  `logical-types` / `system-de` and `sized-types` branches land.

### Invisible predicative stratification and GHC `logical-types` alignment

Invisible predicative universe stratification (`L0`/`L1` in Slice 10a-1,
generalizing to inferred finite levels) strictly inside `logical-types` / `%L`
is also the planned design for GHC's `logical-types` branch. It closes
`Type :: Type` (Hurkens, TLCA 1995) inside the logical fragment while leaving
`Type :: Type` and ordinary Haskell syntax unchanged outside the extension (in
programmatic `%P` code). See `Note [Universe stratification and Godel's
incompleteness boundary]` in `DHCore.Dep.Logical.Typing`.

### Reader glossary

* **`LogicalSig`:** proves that every algebraic datatype in a signature is
  strictly positive, every newtype is acyclic, and no type families or
  impredicative existential slots appear.
* **`LogicalWfSig`:** bundles a kernel well-formed signature (`WfSig`), a
  `LogicalSig` witness, and the inferred least sound role table (`LeastRoles`).
* **`Level` (`L0` / `L1`):** stratifies logical types into small types (`L0`)
  and predicative Rank-1 polymorphism over small types (`L1`) to avoid
  `Type :: Type` and respect Gödel's second incompleteness boundary.
* **`LogicalHasType`:** proves that a term is well typed in the `EFix`-free,
  stratified logical fragment over unchanged `DHCore.Dep.Syntax`.
* **`logicalToHasType`:** embeds every `LogicalHasType` derivation directly
  into the full kernel typing judgment `HasType`.
* **`logicalNormalize`, `logicalNormalizeRuntime`, `logicalNormalizeNeed`:**
  prove that every closed logical term terminates under typed small-step
  evaluation, erased call-by-name evaluation, and erased call-by-need
  evaluation.
* **`logicalConsistent`, `logicalConsistentApp`:** prove that no closed
  logical term inhabits an empty algebraic datatype (`MkDecl ks []`).
* **`efixInhabitsVoid`, `negNewtypeInhabitsVoid`, `negDataInhabitsVoid`:**
  construct closed `HasType` terms of type `Void` in the unconstrained kernel
  to prove that `EFix`-freedom, acyclic newtypes, and strict positivity are
  each necessary.

### Technical design summary

* **Strict positivity and acyclic newtypes (`DHCore.Dep.Logical.Positivity`):**
  `LogicalSig` enforces strict positivity on every algebraic datatype
  (`MkDecl`), forbids self-referential and mutually recursive newtypes
  (`MkNewDecl` must refer only to earlier declarations), forbids type families
  (`MkFamilyDecl`), restricts existential slots to index kinds (`KTy a`), and
  restricts `TTm e` inside datatype declarations via `noTopETy` so type-level
  indices cannot hide a negative occurrence of the datatype. `checkLogicalSig`
  decides `LogicalSig` cleanly on real signatures.
* **Standalone `EFix`-free two-level predicative judgment (`DHCore.Dep.Logical.Typing`):**
  `LogicalHasType sig g lvl e a` omits `EFix`, erased existentials
  (`TExists`/`EPack`/`EUnpack*`), and `TFam`, and stratifies types into two
  predicative levels (`L0` small types, `L1` Rank-1 polymorphism quantifying
  over `L0` types) to respect Gödel's second incompleteness boundary without
  relying on `Type :: Type`. `logicalToHasType` embeds every logical derivation
  directly into the full kernel judgment `HasType`.
* **AVW17 type shapes and coercion invariance (`DHCore.Dep.Logical.Skeleton`):**
  Following Abel, Vezzosi, and Winterhalter (ICFP 2017), `skelU` erases index
  arguments and phantom parameters, unfolds acyclic newtypes, and compiles each
  `L0` type to a finite shape `SkelTy`. Nominal coercions (`CoHas`) and
  representational coercions (`RCoHas`) preserve shapes (`coPreservesSkel`,
  `rcoPreservesSkel`) via the untyped parallel-reduction join (`ParU` /
  `parJoin`) and least sound role table (`LeastRoles`).
* **100%-total strictly positive semantic domain (`DHCore.Dep.Logical.NbE`):**
  Level-0 combinators (`RedMatch`, `RedPrim`, `RedArr`, `RedBox`, `RedCoArr`,
  `RedCoArrR`) are non-recursive and store value witnesses for constant-time
  cast closure. Inductive datatypes use strictly positive `MuData`/`InterpPos`
  indexed through a closed type family `At sig env n` (no higher-kinded
  existentials, no negative data wrappers: `AllCastClosed` is a Rank-2 type
  synonym). `Red0` is a closed, saturated type family over `SkelTy`, and `Red1`
  is a strictly positive GADT strictly above `Red0`. The fundamental theorem
  yields weak-head normalization (`logicalNormalize`), erased call-by-name and
  call-by-need normalization (`logicalNormalizeRuntime`,
  `logicalNormalizeNeed`), canonical forms (`logicalCanonicalData`,
  `logicalCanonicalMatch`, `logicalCanonicalPrim`), and reification
  (`reifyClosed`).
* **Logical consistency and three necessity counterexamples (`DHCore.Dep.Logical.Consistency`):**
  `logicalConsistent` and `logicalConsistentApp` prove that no closed logical
  term inhabits any empty datatype `MkDecl ks []`. Three concrete derivations
  in unconstrained `HasType` prove that all three guards are necessary:
  `efixInhabitsVoid` (`EFix` in a strictly positive signature),
  `negNewtypeInhabitsVoid` (Curry's paradox via a negative recursive newtype
  with zero `EFix`), and `negDataInhabitsVoid` (Curry's paradox via a negative
  datatype with zero `EFix` and zero newtypes).

### Primary references for Slice 10a-1

* Richard A. Eisenberg, *Dependent Types in Haskell: Theory and Practice*, PhD
  thesis, University of Pennsylvania, 2016 (Pico).
* Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A.
  Eisenberg, *"A Role for Dependent Types in Haskell"*, ICFP 2019 (System DR).
* Andreas Abel, Andrea Vezzosi, and Théo Winterhalter, *"Normalization by
  Evaluation for Sized Dependent Types"*, ICFP 2017 (AVW17).
* Yiyun Liu and Stephanie Weirich, *"Dependently-Typed Programming with Logical
  Equality Reflection"*, ICFP 2023 (System DE).
* Antonius J. C. Hurkens, *"A Simplification of Girard's Paradox"*, TLCA 1995
  (Hurkens' paradox).

## Slice 10a-2: Standalone AVW17 sized types (`DHCore.Dep.Sized.*`)

* **Standalone AVW17 sized types (Slice 10a-2, `DHCore.Dep.Sized.*`):**
  Six orthogonal top-level modules (`DHCore.Dep.Sized.Algebra`,
  `DHCore.Dep.Sized.Variance`, `DHCore.Dep.Sized.Typing`,
  `DHCore.Dep.Sized.NbE`, `DHCore.Dep.Sized.Consistency`, and facade
  `DHCore.Dep.Sized`) formalize sized inductive recursion and guarded
  coinduction independently of `DHCore.Dep.Logical.*` and
  `DHCore.Dep.Linear.*`, with zero edits to existing core kernel or importer
  modules (kept untouched until Slice 10b connects to GHC's `-XSizedTypes`
  and System DE Core extensions).
  - **Design authority:** Agda's sized-types theory — Andreas Abel (LMCS 2008,
    semi-continuous sized types and `EInfty` co-continuity), Andreas Abel
    (MiniAgda, PAR 2010; FICS 2012, polarized size variance and strict
    positivity), Andreas Abel and Brigitte Pientka (ICFP 2013; JFP 26:e2,
    2016, well-founded sized recursion and guarded coinduction), Andreas Abel,
    Andrea Vezzosi, and Theo Winterhalter (PACMPL 1(ICFP):33, 2017 — AVW17,
    two-kind `Size`/`ExtSize` separation and ordinal-stratified NbE), and Agda
    soundness issues `#1201`, `#1946`, `#2820`, and `#3026`.
  - **Two-kind size algebra (`DHCore.Dep.Sized.Algebra`):** `SizeExpr`
    (finite sizes `Size0`, `SVar`, `SizeUp`, `SizeMax`) and `ExtSizeExpr`
    (`EFin SizeExpr | EInfty`) make `Infty <# Infty` and `SizeUp Infty`
    unrepresentable by construction (closing Agda `#1201`/`#3026`).
    `checkSizeLe` and `checkSizeLt` return explicit `SizeLe`/`SizeLt`
    derivations sound under `Nat`/`ExtOrd` evaluation.
  - **Polarized variance and directional subtyping (`DHCore.Dep.Sized.Variance`):**
    Inductive declarations (`InductiveDecl`) are covariant (`+`) in their
    size parameter and require strictly positive covariant fields (closing
    Agda `#1946` and non-regular type-parameter variance exploits).
    Coinductive declarations (`CoinductiveDecl`) are contravariant (`-`),
    forbid existential constructors, and guard every recursive occurrence
    under `STDelayed` (`NFDelaySelf`, `NFDelayArr`). `SizeSub` is strictly
    directional with no symmetry rule (preventing the `Coercible` hazard).
  - **Strictly positive ordinal NbE (`DHCore.Dep.Sized.NbE`):** Uses
    first-order bottom-up `BinPath` + `BinSub`/`BinAt` and `MuBinKind`/
    `NuBinKind` tags so `InterpMu`, `MuValFin`, `InterpNu`, `NuValFin`, and
    all predicate-tree morphisms stay uniform in their higher-kinded root
    parameters (100% strictly positive and 100% SCT-total with `0 TyVarTrap`).
    Proves Abel (LMCS 2008) `EInfty` co-continuity, exact `RTerm` erasure
    simulation (`sizedNormalizeRuntime`), call-by-need termination
    (`sizedNormalizeNeed` via `needCompleteDirect`), canonical forms
    (`sizedCanonicalMu`, `sizedCanonicalList`, `sizedCanonicalNu`), and
    arbitrary-prefix stream productivity (`sizedObserveStreamN`,
    `sizedObserveCoInfStreamN`).
  - **Consistency and necessity counterexamples (`DHCore.Dep.Sized.Consistency`):**
    Proves `sizedConsistent` (inductive `Void` uninhabited) and
    `sizedConsistentCoind` (coinductive `Void` uninhabited), rejects six
    ill-formed signatures including Agda `#1946`, and formalizes three
    necessity counterexamples inhabiting `Void` when Wall 1 (`Infty <# Infty`),
    Wall 3 (contravariant inductive), or Wall 6 (symmetric `SizeSub`) is
    weakened.

## Slice 10b: System DE (`%L`/`%P` mode separation) and Variant A `-XLogicalTypes`

Slice 10b lives exclusively in `src/DHCore/Dep/SystemDE/` (`Syntax`, `Par`,
`Typing`, `LogicalRel`, `Soundness`, and facade `DHCore.Dep.SystemDE`), with
zero edits to the core kernel, `importer/DHCore/DepImport.hs`,
`DHCore.Dep.Logical.*`, or `DHCore.Dep.Sized.*`.

### Scope and relation to Liu & Weirich (ICFP 2023)

* **Modes and relevance (`DHCore.Dep.SystemDE.Syntax`):** `Mode` (`ModeL` <=
  `ModeP`) and `Rel` (`RRel` / `RIrrel`) track logical vs. programmatic terms
  and runtime erasure. Erasure maps both to the paper's `DErased` calculus
  (`eraseDTm`) and directly to the kernel's call-by-need runtime `RTerm`
  (`eraseToRTerm`), where `DInd` and `DTreeInd` erase to `RFix`/`RCase` loops
  and `DConv`/`DReify`/irrelevant arguments erase away.
* **Variant A `L0`/`L1` stratification (`DHCore.Dep.SystemDE.Typing`):**
  Programmatic mode retains `Type : Type` (`T_TypeP`), whereas logical mode
  stratifies `DType0 : DType1` (`T_Type0`) and forbids `DType : DType`,
  `DType0 : DType0`, `DType1 : DType1`, `DType1 : DType0`, and impredicative
  `DAllL0 b : DType0`. Rank-1 logical polymorphism (`DAllL0`, `DTLamL0`,
  `DTAppL0`) quantifies strictly over `L0` types (`DType0`).
* **Scoped equality reflection (`E_Reflect`):** `DDefEq g g0 m c a b` carries
  a local scope `g0` of binders introduced under `E_AbsCong` or `E_TLamL0Cong`.
  `E_Reflect` requires `g0 ~ []` and a `ModeL` equality proof, so open lambda
  binders cannot reflect inconsistent assumptions and programmatic terms
  (which admit `Type : Type`) cannot inject non-termination into logical
  equality.
* **Branching induction (`DTreeInd`):** Beyond `DNat`/`DInd` and `DVoid`,
  built-in `DTree` (`DLeaf`, `DFork`, `DTreeInd`) supports structural
  induction with two recursive sub-trees, exercising `mirrorSizeProof` and
  zero-cost reflected transport (`reflectEqMirrorSize`).
* **Strictly positive first-order logical relation (`DHCore.Dep.SystemDE.LogicalRel`):**
  To satisfy GHC's strict positivity and totality checks with zero risky
  existentials, semantic environments are computed by a closed type family
  `MkEnv :: List Bool -> DVal -> List (DTm -> Type)` instead of existential
  `List (DTm -> Type)` indices. `SN0` is a closed type family recursive on
  `LTy` depth (`sn_def.v`-style), and `SN1` sits strictly above `SN0` to
  interpret Rank-1 `DAllL0` polymorphism (`semTyping`, `semDefEq`).
* **Progress, erasure, call-by-need adequacy, and fail-closed Variant A
  checker (`DHCore.Dep.SystemDE.Soundness` & `DHCore.Dep.SystemDE`):**
  Proves `progressClosed` for both `ModeL` and `ModeP` via coercion-value
  flattening (`flattenCoVal`), Lemmas 3.8 and 3.9 erasure simulation on
  `DErased`, `RTerm` simulation (`rSimReds`) via length-indexed `DRedsN`,
  and call-by-need adequacy (`systemDENeedNorm`) via `needCompleteDirect`.
  The executable checker `checkLogicalSig`/`checkLogicalTy` is fail-closed on
  unknown TyCons, open type families, `TRUSTED`/`TERMINATING` declarations,
  direct negative recursion, contravariant wrapper TyCons (tracking visited
  TyCons so positive recursive wrappers terminate cleanly), and non-positive
  or impredicative GADT equality specs and theta constraints. Nine cross-module
  `Refl` proofs in `DHCore.Dep.SystemDE` certify the checker at compile time.

### Deviations and future extensions

* **Built-in `DNat`/`DTree`/`DVoid` instead of user-defined inductive
  signatures in the core calculus:** Keeps `SN0` structurally recursive on
  finite `LTy` depth without an inductive universe decoder, while
  `checkLogicalSig`/`checkLogicalTy` validates arbitrary closed signatures
  against Variant A positivity and stratification rules. Connecting the
  executable checker directly to general inductive eliminators and GHC Core's
  `%L`/`%P` importer is deferred until `system-de` merges into GHC.
* **No `EFix` in `ModeP`:** `ModeP` already demonstrates full non-termination
  and mode separation via `T_TypeP` (`Type : Type`, Girard/Hurkens) while
  keeping progress and preservation exact for both modes. Adding explicit
  programmatic `EFix` is a straightforward strict extension in `ModeP`.

## Typed System T fragment compiler (Slice 12a)

The additive modules `DHCore.Dep.Hilbert.SystemTCompileSyntax`,
`DHCore.Dep.Hilbert.SystemTCompileCore`,
`DHCore.Dep.Hilbert.SystemTCompileSN`, and
`DHCore.Dep.Hilbert.SystemTCompile` implement a certified compiler from an
explicitly characterized monomorphic fragment of Dependent Core into Gödel's
System T (`DHCore.Dep.Hilbert.BetaSyntax.TTerm`), with fuel-free weak-head
numeral normalization, full non-deterministic strong normalization, erased
runtime adequacy, and verified lowering to Scott lambda, MicroHs, `{S, K}`,
and Barker Iota.

### Technical design summary

* **Why absence of `Y_Tromp` does not imply normalization:** In untyped lambda
  calculus or unconstrained Dependent Core, non-terminating terms (`Omega` via
  negative newtypes or negative datatypes) exist without any explicit
  fixed-point combinator. Both fragment layers therefore require
  `LogicalWfSig sig` (strict positivity, acyclic newtypes, no type families)
  and reject non-terminating signatures fail-closed.
* **Two-layer fragment and soundness guards:**
  * **Layer 1 (`SystemTFragment` / `compileSystemT`):** Takes a verified
    `LogicalHasType sig ctx L0 e ty` derivation and compiles `EFix`-free terms
    over finite enumerations (`Void`, `Unit`, `Bool`, `Ordering`, erased-slot
    GADTs), Peano `Nat`, `TMatchability`, acyclic single-field wrappers
    (`SDWrap`), acyclic monomorphic newtypes (unfolded transparently by
    `DHCore.Dep.Logical.Skeleton.skel0`), functions, `ELet`, `ECase`/`ECaseR`,
    erased index quantifiers, and nominal/representational casts.
  * **Layer 2 (`SystemTExtFragment` / `compileSystemTExt`):** Extends Layer 1
    with structurally primitive-recursive `Nat` eliminators (`STF_PrimRecNat`,
    `STF_PrimRecNatLamR`, `STF_PrimRecRNat`) while still enforcing
    `LogicalWfSig sig`. Mode tracking assigns `VMForbidden` to the recursive
    binder `f` in the base branch and `VMRecResult` in the step branch, so `f`
    can occur only as `EApp (EVar (Succ (Succ mIdx))) (EVar mIdx)` via
    `STF_RecCall`.
  * **Guard #1 (`SDWrap` acyclicity):** `SysTSigOk` proves `DeclBoundTy d f`
    and `DeclBoundSkel d (skel0 sig rt f)` for every `SDWrap` field, enforcing
    strict declaration order (`d' < d`) and ruling out cyclic wrappers.
* **Wrapper-free binary Tait reducibility (`TRel`) and strictly positive
  `RAdeq`:**
  * `TRel` recurses structurally on `TTy` with no recursive wrapper datatype,
    proving fuel-free weak-head numeral normalization
    `sysTNormalizes :: HasSysT e TNat -> HaltsNat e` and sound open bracket
    abstraction (`tRelAbsTO`).
  * `RAdeq` recurses structurally on the finite descriptor `SysTTyDesc`. To
    stay strictly positive without mutual recursion between a datatype and a
    closed type family, `RAdeq (TDWrap d ord inner) u r` pairs a non-recursive
    `WrapVal` witness with `RAdeq inner u (unwrapR ord r)` using deterministic
    call-by-name `RTerm` unwrapping (`rAdeqUnwrapField`).
* **Full strong normalization (`DHCore.Dep.Hilbert.SystemTCompileSN`):**
  * `FullTStep` defines full non-deterministic one-step reduction for
    combinatory System T (contracting `S`, `K`, `Rec-Zero`, and `Rec-Succ`
    in both function and argument positions, including under `TSucc`, inside
    discarded `TK` arguments, and inside all `TRec` arguments).
    `whnfStepToFullSteps` and `whnfStepsToFullSteps` embed every `TWhnfStep`
    reduction into `Star FullTStep`.
  * `SNT t = Acc (Flip FullTStep) t` reuses `Acc` from
    `Data.Relation.WellFounded.Dependent` and `Flip` from
    `Data.Relation.Rewriting.Dependent`.
  * `RedSN` is a wrapper-free Girard-Tait reducibility family over `TTy`,
    with `NeutralT` classifying saturated combinator applications and
    `crProps` constructing CR1, CR2, CR3, and a canonical inhabitant by one
    structural recursion on `TTy`.
  * Following Sebastián Urciuoli (2023), `redRec` avoids computing normal
    forms of `n :: TNat`. Instead, `StepOrUnSucc` combines `FullTStep` with
    syntactic `TSucc` peeling, and `snToAccSOU` lifts `SNT n` into
    `Acc StepOrUnSucc n` by separating outer `Acc` recursion from inner
    structural recursion on `TTerm` (`accSOUFromSteps`).
  * `sysTStronglyNormalizes :: HasSysT t ty -> SNT t` proves strong
    normalization for every closed System T term of any type.
    `fundRedSNOpen` and `openSysTStronglyNormalizes` prove strong
    normalization (`SNTOpen`) for open combinators (`HasTOpen`) via
    simultaneous substitution (`substTO`).
  * `DHCore.Dep.Hilbert.SystemTCompile` exposes `CompiledSN`,
    `compiledStronglyNormalizes`, `compileSystemTSN` (Layer 1), and
    `compileSystemTExtSN` (Layer 2) so every compiled term carries a full
    `SNT` witness.
* **Compact combinator code generation (`absTO`, `drop2ZTO`, `appZOpt`,
  `recStepOptTO`):**
  * Adding verified `K`-shortcuts and $\eta$-contraction via `dropZeroTO` to
    `absTO` eliminates exponential size growth under nested lambdas (turning
    `twiceOne` from 677 nodes down to ~20 nodes and reducing end-to-end Iota
    proof construction by over 1,000x).
  * Collapsing unused base/step binders (`drop2ZTO`, `recStepOptTO`) and
    `(K body) Z` redexes (`appZOpt`) compiles `double`, `DepPlus.plus`, `mul`,
    and `DepTag.deep` directly to compact textbook System T `TRec` terms
    (10–23 combinators) with verified `HasTOpen` and `TRel` proofs.
  * Flattening multi-column matches in `lookupEnvNormal`, `lookupEnvRecCall`,
    and `lookupRecPairMode` keeps GHC Desugar coercion counts small so all
    three kernel modules compile in seconds at `-O0` and `-O2`.

### Primary references for Slice 12a

* Kurt Gödel, *"Über eine bisher noch nicht benützte Erweiterung des finiten
  Standpunktes"*, Dialectica 12(3-4):280-287, 1958 (System T).
* William W. Tait, *"Intensional Interpretations of Functionals of Finite Type
  I"*, Journal of Symbolic Logic 32(2):198-212, 1967 (reducibility method).
* David A. Turner, *"Another Algorithm for Bracket Abstraction"*, Journal of
  Symbolic Logic 44(2):267-270, 1979 (optimized SK bracket abstraction).
* Jean-Yves Girard, Yves Lafont, and Paul Taylor, *"Proofs and Types"*,
  Chapter 7 (Strong Normalisation for System T), Cambridge University Press,
  1989 (reducibility candidates CR1-CR3).
* Sebastián Urciuoli, *"A Formal Proof of the Strong Normalization Theorem for
  System T in Agda"*, LSFA 2022 / EPTCS 376, 2023, pp. 81-99,
  arXiv:2303.13258 (constructive accessibility-based SN proof for System T).

## Slice 9f: Graded multiplicities, directed `SubMultCo`, and `TypedUsageOk` (2026-12-07)

* **Intrinsic multiplicity sort (`TMultiplicity`, `TMultOne`, `TMultMany`, `TMultMul`):**
  * Multiplicities live inside kernel `Ty` at kind `KTy TMultiplicity` rather
    than in a separate syntactic sort, mirroring `TMatchability` and GHC's
    `Multiplicity` kind. Value-level reflections (`EMultOne`, `EMultMany`,
    `EMultMul`) give `TMultOne`, `TMultMany`, and `TMultMul` uniform `HasType`
    and `CoHas` support without extra substitution namespaces.
  * Every arrow, retained binder, let, case, unpack, and constructor field
    carries its multiplicity (`TArr`, `TPi`, `ELam`, `ELamR`, `ELet`, `ECase`,
    `ECaseR`, `EUnpack`, `EUnpackPack`, `SField`).
* **Directed sub-multiplicity weakening strictly outside symmetric `Co`/`RCo`:**
  * GHC's `SubMultProv` (`One <= w`) is represented by a dedicated non-symmetric
    judgment `SubMultHas sig g sc t1 t2` and expression wrapper `ESubMult e sc`.
  * Keeping `SubMultHas` out of `CoHas` and `RCoHas` prevents `CoSym` from
    forging `Many <= One` (which would break linearity, refuted by
    `DHCore.Dep.Linear.Consistency.symSubMultBreaksLinearity`).
  * `ESubMult` erases in zero steps (`eraseTerm (ESubMult e _) = eraseTerm e`),
    and `Step` reduces `SMCoRefl`/`SMCoTrans` and pushes atomic `SMCoOne`,
    `SMCoArr`, `SMCoAll`, and `SMCoPi` past `EApp`/`ETApp` (including behind
    `ECastR`).
* **`CORE.md` §3.1/§3.2 `LetIndexOk` on `TyLet`:**
  * `TyLet` requires `LetIndexOk mp b`: either `mp = TMultMany` or `Zero` does
    not occur in any type, kind, or coercion inside `b` (`TypeUnusedE Zero b`).
    This prevents call-by-need type reduction (`CoStep`) from duplicating a
    linear thunk referenced through a `TermVarTy`.
* **`DHCore.Dep.Linear.TypedUsage` layered over `HasType`:**
  * `DHCore.Dep.Linear.Usage` proves call-by-name (`Preserve`) and call-by-need
    (`CallByNeed`) usage preservation over the monomorphic `LTy` skeleton.
  * `DHCore.Dep.Linear.TypedUsage` layers `TypedUsageOk` and a single-pass
    checker `checkTypedUsage` directly over `HasType` derivations, inheriting
    full System F and Pico type and multiplicity substitution (`TyTApp`,
    `SlotsOk` with `substParamsD`, `AltsOk`/`SlotMultsOk`, `TySubMult`).
  * Omitted GADT branches (`EAbsurd` under telescope binders) carry first-order
    `IsAbsurdBranch` witnesses and instantiate at the sibling branches' exact
    `BotFreeCtx` usage so linear variables across GADT matches (such as `lZip`)
    are not falsely widened to `MMany`.
  * Lifting `Preserve` and `CallByNeed` from `LTy` onto `Ty`/`HasType` is
    tracked as Slice 9f Phase 2c in `PLAN.md`.
* **Importer fidelity (`DHCore.DepImport`) and `.ohs` v9:**
  * `.ohs` bumps to format version 9 to serialize all multiplicity annotations,
    `SubMultCo`/`ESubMult`, and `CoSelMult`/`CoSelMultR`.
  * `DHCore.Dep.Hilbert.LFReflect` and `LFDagExport` stay on the non-linear
    `TMultMany` fragment and fail closed on non-`TMultMany` multiplicities or
    `ESubMult`.
  * `coerceSubMult` fails closed on unjustified multiplicity changes (for
    example an imported unfolding whose Core lambda dropped `%1` to `%Many`
    when built without `-dlinear-core-lint`).
  * For a linear `Core.Case` whose case binder is reused as a value alias in a
    vanilla `DataAlt` (for example GHC `-O1`/`-O2` CSE rewriting `MkUr x` to
    the case binder `wild` in `dupUr`), `trCase` binds `wild` inside that
    alternative to the reconstructed constructor application, matching
    `GHC.Core.Lint.checkCaseLinearity`.
  * For a dead-binder `Core.Case` on a zero-field datatype inside a linear
    scope (such as `linear-base`'s `lseq` on `()`, where `GHC.IfaceToCore`
    hardcodes `case_mult = ManyTy` on deserialized `IfaceCase`), `trCase`
    emits `ECase TMultOne`, which forces the scrutinee once without extracting
    fields.

### Primary references for Slice 9f

* Pritam Choudhury, Harley Eades III, Richard A. Eisenberg, and Stephanie
  Weirich, *"A Graded Dependent Type System with a Usage-Aware Semantics"*,
  POPL 2021 (GraD).
* Jean-Philippe Bernardy, Mathieu Boespflug, Ryan R. Newton, Simon Peyton
  Jones, and Arnaud Spiwack, *"Linear Haskell: Practical Linearity in a
  Higher-Order Polymorphic Language"*, POPL 2018.
* Dependent GHC `CORE.md` (§3.1, §3.2, §6.4) and `GHC.Core.Lint`
  (`checkCaseLinearity`).

## Elevated `-XLogicalTypes` and `-XSizedTypes` in Dependent Core (Merge #25)

* **Static termination modes (`TermMode = ModeP | ModeL`):**
  * Matches GHC `hiVersion 89` (`GHC.Types.Var.TerminationMode`): a static
    2-constructor flag on `TArr`, `TAll`, `TPi`, `ELam`, `ELamR`, `ETLam`, and
    their congruence coercions. Mode equality is strictly invariant across
    `CoArr`, `CoAll`, `CoAllD`, `CoPi`, `CoPiD`, `RCoArr`, `RCoAll`, `RCoAllD`,
    `RCoPi`, `RCoPiD`, and `SubMultCo`; `Complete.hs` separates `ModeL` and
    `ModeP` via `termModeTag` (`ApartArrMode`, `ApartAllMode`, `ApartPiMode`),
    ruling out any closed coercion equating `%L` and `%P`.
  * `DHCore.Dep.Logical.ModeCheck` defines a 100%-total certified overlay
    (`ModeOk`) over `HasType` that forbids `EFix` (`noFixInLogicalMode`) and
    coinductive constructors (`noCoDeclInLogicalMode`) inside `ModeL` and
    bridges directly into `DHCore.Dep.Hilbert.SystemTCompile`
    (`logicalModeToSystemTSN` / `logicalModeExtToSystemTSN` -> `SNT`).
* **Elevated sized types (`Size`/`ExtSize`, `Delayed`, `MkCoDecl`, `SizeOrdEv`, `SizeSubEv`):**
  * Carries GHC's two-kind AVW17 size algebra (`TSize`, `TExtSize`, injective
    `TSize0`/`TSizeUp`/`TSizeFin`/`TSizeInfty`, non-injective `TSizeMax`,
    strictly bounded LHS `TSizeLt` blocking Agda `#1946` `Infty <# Infty`,
    `TSizeLe`, `TSizeSub`, `TDelayed`, `TSizeArr`), coinductive declarations
    (`MkCoDecl` via `LookupAlg`), zero-bit evidence (`SizeOrdEv` covering all
    27 GHC ordering rules with no symmetry rule; `SizeSubEv` covering
    `SubRefl`, `SubTrans`, `SubFun`, `SubDelay`), and `EDelay`/`EForce`/
    `ECoerceSize`.
  * `DHCore.Dep.Sized.CoreBridge` proves ordinal soundness (`sizeOrdSound`,
    `checkSizeOrdSound`, `size0NotLtSize0`, `inftyNotLeFin`) into `dependent-math`'s
    U7 `NatInf` and provides in-kernel `declSizeVariances` over `Sig`.
  * `.ohs` bumps to format version 10 (rejecting v1/3/4/5/6/7/8/9) and
    reserves three wire tags (`NSubCovReserved`, `NSubContraReserved`,
    `NECloseCoReserved`) for Merge #25b (polarized `Slot`-telescope variance
    casting `SizeSubCov`/`SizeSubContra`/`ECloseCo` plus `.dhs` surface syntax).
  * `DHCore.DepImport` translates real GHC `-XLogicalTypes` and `-XSizedTypes`
    Core (`DepLogicalMode.hs` 10/10, `DepSized.hs` 11/11) and fails closed on
    Phase-2 `sizeSubCov#`, `sizeSubContra#`, and `closeCo#`.

## Duplicated private helpers kept on purpose (R6)

The subsystems `Logical`, `Sized`, `SystemDE`, `AlmostDevoid` and `Surface` each define a private `orBool` with the same two clauses. The copies stay. A shared copy would add imports between standalone subsystems, and the use of the base `||` in types has not been probed in this compiler. The inductive and coinductive twin lemmas in `DHCore.Dep.Sized.NbE` (`muDecl*` and `nuDecl*`, `red0ShiftFwd` and `red0ShiftBwd`, `red0SubstFwd` and `red0SubstBwd`) also stay separate. Merging them needs proofs that are generic in the data constructor.
