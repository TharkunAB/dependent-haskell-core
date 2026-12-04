# dependent-haskell-core

A small trusted kernel for a subset of GHC Core, written in Dependent Haskell.

The idea follows Lean4Lean: write the kernel of a language in a language with
dependent types, so that the kernel has a specification and the
implementation is checked against it. Here the language that is checked is
GHC Core (at first, a small subset), and the language of the kernel is the
Dependent Haskell fork of GHC (`-XDependentTypes`). The kernel is also one
more consumer of the fork: it uses dependent pattern matching, retained
`foreach` arguments, term functions in types, and decision procedures with
evidence.

This is a spike. See [NOTES.md](NOTES.md) for what we learned, and
[repros/](repros/) for the compiler limitations and bugs that we found.

## Status

| Part | State |
| --- | --- |
| System F types and expressions (de Bruijn) | done |
| Algebraic datatypes, `case`, `let` and `fix` | done |
| Typing judgment as a datatype (the specification) | done |
| Sound and complete type synthesis (`synth`) | done |
| Compile-time typing derivations and reduction traces | done |
| Call-by-name reduction with a progress theorem | done |
| Preservation theorem (`preserve`) | done |
| Evaluator whose type states preservation (`eval`) | done |
| Kernel checks at compile time, in the type checker (`accepts`) | done |
| Importer that checks simplified GHC Core | done for a small subset, -O0 to -O2 |
| Second kernel: dependent Core (`DepFunTy`, `TermVarTy`, promoted constructors, coercions, casts, retained matches, GADTs) | done, with Pico general kinds `KTy Ty` (any expression of any type of kind `Type` in types): progress, preservation with consistency, a sound checker and an evaluator |
| Importer for the Core of `-XDependentTypes` modules | done for the same fragment, -O0 to -O2 |
| Importer for GADT Core (`$W` wrappers, `SelCo`, omitted alternatives) | done for `importer/examples/DepVec.hs`, -O0 and -O1; rejection of an omission without a contradiction tested on hand-made Core (`DepReject.hs`) |
| Source-table families (`T:f` and their axioms) as calls of the definitions, axiom instances as checked reduction chains | done (`importer/examples/DepPlus.hs`, -O0 and -O1): calls over retained, ordinary, erased (`Rel(Γ)`) and closed arguments, and congruence into calls (`CoCall`), for example `append` |
| Retained constructor fields and interleaved constructor telescopes | done (`importer/examples/DepTele.hs`, including `Sigma`, `IxR`, and `BeforeR`) |
| Opaque calls of retained function variables (`TermAppTy`, `TermAppCo`) | done (`importer/examples/DepLazy.hs`: `useF`, `congF`, `congF2`, `congF2b`) |
| Newtypes, roles, representational coercions, and phantom `UnivCo` | done (least-role inference via `dependent-math`, two-polarity `ParNom`/`ParRep` + `UNom` fuel-free parallel unfolding, `ECastR` push rules, type safety; `importer/examples/DepNewtype.hs` -O0 to -O2 and `DepPlus.hs -O1` 17/17) |
| Nominal equations at kind `Type`, nominal `CoArr`/`CoAll`/`CoPi`/`CoDom`/`CoCod`/`CoInst`, and full `Apart` (`ApartPro`/`ApartCon`/`ApartHead`) | done (`importer/examples/DepEq.hs` -O0 to -O2, `(:~:)` and `(~)` at both index kinds and `Type`) |
| General kinds `KTy Ty`, parameterized promoted constructors and `ECaseR`, and Pico `S_PushIrrel` (`CoAllDom`/`RCoInstK`/`SPushRTAppK`) | done (`importer/examples/DepParamIdx.hs` -O0 to -O2; `IdxFlags`/`KIdx` removed) |
| Dependent declaration parameter and slot telescopes, `TagTyK` (`S_KPush`), open retained fields, and native kind-polymorphic `(:~:)`, `(~)`, `Is`, `Lookup` | done (`importer/examples/DepTeleKind.hs` -O0 to -O2; `ClosedKind`/`ClosedTy` removed) |
| Higher-kinded dependent kind arrows (`KFun`), curried `TCon`/`TApp`, `TCast`/`RCoInstArr`/`SPushRTAppArr`/`TagTyArr`, `CoApp*`/`RCoApp`, `IsCastSpine`/`CRVCast`/`SCastCon`, and GHC-exact roles | done (`importer/examples/DepHigherKind.hs` -O0 and -O1; unlocks `Data.Relation.Rewriting.Dependent`, `Data.List.Dependent.All`, `Data.Function.Dependent`, `Data.List.Env.Dependent`, `Data.Tree.Dependent`, `Data.Category.*`) |
| Type erasure theorem (thesis 5.11 + System DC Lemma 5.13), derivation forcing, and second-kernel compile-time checks | done (`DHCore.Dep.EraseThm` forward + converse simulation, `DHCore.Dep.Force`, `test/DepStatic.hs`, `test/CompileTime.hs`) |
| Type-class dictionaries (`UnaryClassTyCon` and multi-method `DataTyCon`, superclasses, constrained GADTs/existentials, `DFun` instances) | done (importer-only, zero kernel changes; `importer/examples/DepClass.hs` -O0 to -O2; unlocks `Data.Sigma.Dependent`, `Data.Category.Yoneda.Dependent`, `Data.Category.Topos.Dependent`, `Control.Monad.Lawful.Dependent`, `Control.Monad.Error.Class.Dependent`, and more bindings in `Category`/`Functor`/`Syntax`) |
| Non-reflexive `DepFunCo` (`CoPiD`, `RCoPiD`, `CoPiDom`), `CoGRefl` (Pico `Co_Coherence`), and `R.CastTy` | done (`importer/examples/DepDepFunCo.hs` -O0 to -O2, compile-time checks in `test/DepStatic.hs`) |
| Expressions (`TTm`) in constructor slots, equations, and newtype representations (`Scoped*`, `Params`, `RoleExpr`) | done (`importer/examples/DepSlotTm.hs` -O0 to -O2, `wfTmSlotSig`, `Data.Sequence.Dependent` 67/71, `Data.Tree.AVL.Dependent` 20/21, `Data.Algebra.Dependent` 54/68) |
| Matchability, unboxed integer and character literals, and Pico case congruence | checked for typed matchability operands and projections, strict literal cases and defaults, and nominal congruence of ordinary and retained datatype matches |
| Existential packages, scope-indexed syntax, and broader Core forms | `PLAN.md` records the implemented fragments and remaining proof obligations in slices 8 and 9 |

`DHCore.Dep.Prim` contains the algebraic primitive types and literal
magnitudes. `DHCoreHost.Prim` converts host numbers and characters at the
import boundary. The kernel checks the resulting encodings directly.

## Design

* `DHCore.Type`: types `Ty` with `Nat` de Bruijn indices (type variables,
  arrows, `forall`, and datatype applications `TCon d ts`), and the
  first-order operations `shiftTy`, `substTy`, `instTy` and `substParams`.
* `DHCore.Expr`: explicitly typed expressions `Expr`, as in GHC Core: every
  term binder has a type, and type abstraction and application are explicit.
  Saturated constructor applications, `case` (with one alternative for each
  constructor, as a function of the fields), `let` and `fix`.
* `DHCore.Typing`: the typing judgment `HasType sig n g e a` as a GADT.
  Each constructor is one typing rule. `sig` is the list of datatype
  declarations, and `WfSig sig` is the judgment that it is well formed.
  This module is the specification and the trusted base.
* `DHCore.Check`: `synth :: foreach sig n g e -> SynthDec sig n g e`. A
  result is either a type with a derivation, or a refutation of all
  derivations. Thus the checker is sound and complete by construction,
  provided that it is total and that the signature is well formed (see the
  caveats below). The entry point `checkClosed` decides `WfSig sig` first.
* `DHCore.Subst` and `DHCore.Eval`: substitution on expressions, the
  call-by-name relation `Step`, and `progress` for closed typed expressions.
* `DHCore.Arith` and `DHCore.Lemmas`: order facts, and the de Bruijn lemmas
  for shifts and substitutions on types (commutation, cancellation, field
  instantiation, well-formedness).
* `DHCore.Preservation`: term and type weakening, term and type
  substitution for typing derivations, and
  `preserve :: foreach sig -> WfSig sig -> foreach e -> HasType sig 0 [] e a -> Step e e' -> HasType sig 0 [] e' a`.
* `DHCore.Run`: a fuel-bounded `eval` that records the reduction trace and
  returns a typing derivation for the final expression. It takes each step
  with `progress` and keeps the derivation with `preserve`.
* `importer/`: `dhcore-import` compiles a Haskell module with the GHC API,
  translates the simplified Core of each top-level binding, checks it with
  the kernel, compares the kernel type with the GHC type, and evaluates the
  data values. A mutually recursive group becomes the fixed point of a
  tuple.
* `test/CompileTime.hs`: a type that calls `accepts sig e` makes GHC run the
  kernel in its type checker, so `accepts sig e :~: True` is a compile-time
  check of an embedded program.

The second kernel, `DHCore.Dep.*`, checks the dependent Core of the fork in
one de Bruijn namespace for type, term and coercion variables:

* `DHCore.Dep.Syntax` and `DHCore.Dep.Typing`: general kinds (`KType`,
  `KTy Ty`, and dependent kind arrows `KFun Kind Kind`), curried datatype
  applications (`TCon`/`TApp`), higher-kinded type casts (`TCast`),
  `TPi` (`foreach`), `TCoArr`, parameterized promoted constructors `TPro`,
  coercions (`CoApp*`, `RCoApp`, `RCoInstArr`), expressions with retained
  lambdas (`ELamR`), retained matches (`ECaseR`), casts and coercion
  arguments, expressions in types (`TTm`), and the mutually recursive
  judgments `HasKind`, `CoHas`, `RCoHas` and `HasType`. With `DHCore.Dep.Step`
  (the step relation, with the push of a cast into a constructor or lambda),
  this is the specification.
* `DHCore.Dep.Untyped`, `DHCore.Dep.Erase`, `DHCore.Dep.Par` and
  `DHCore.Dep.Complete`: consistency of closed coercions as in the thesis
  (section 5.10): role-independent coercion erasure with the `UNom`
  barrier, two-polarity parallel rewrite relations (`ParNom` and `ParRep`)
  and their fuel-free confluence via complete development and
  `dependent-math`, and mutually recursive completeness (`completeN`,
  `completeR`) giving `closedCon`, `absurdClosed`, and representational
  head consistency.
* `DHCore.Dep.Weaken`, `DHCore.Dep.Subst` and `DHCore.Dep.Preserve`:
  weakening, one substitution lemma for type, term, retained and coercion
  variables, and `preserve`. `DHCore.Dep.Eval` has `progress`, and
  `DHCore.Dep.Run` the typed evaluator.
* `DHCore.Dep.Check`: a checker that returns a derivation or nothing.
* `importer/DHCore/DepImport.hs` and `importer/DepMain.hs`
  (`scripts/import-dep.sh`): the importer for the Core of
  `-XDependentTypes` modules.

The second kernel follows Pico (Eisenberg's thesis, chapter 5): any
expression of any type of kind `Type` can occur in a type, a cast of a
constructor moves into its fields, and type safety rests on the consistency
of closed coercions. PLAN.md (slices 1b through 7) has the design, with the
sections and lemmas of the thesis that each part follows.

The totality caveat below applies to the second kernel too. Its checker
returns `Just` only after the checks of all premises returned `Just`, and
builds the derivation from their results. The tests force every derivation
with `DHCore.Dep.Force` (`wfSigSize`, `derivSize`, `rcoSize`), verify
multi-step type erasure (`DHCore.Dep.EraseThm.eraseSteps` and `evalRTerm`),
and include compile-time checks (`test/DepStatic.hs`, `test/CompileTime.hs`,
`test/negative-ct/NegDepAcceptsWrong.hs`).

The typing and reduction rules use term functions in their indices: the
rule for type application gives the type `instTy b t`, and the beta rule
gives the expression `substE 0 e b`. GHC certifies these functions as source
equations, so the rules reduce in types, and a derivation or a reduction
trace for a concrete program can be checked at compile time
(`test/Static.hs`).

**Caveat: totality.** Haskell is lazy and partial, so `Typed a undefined`
has the same type as a real result. A derivation is evidence only when it is
a total value. The tests force each derivation (`derivSize`). GHC's totality
checker (`-fwrite-totality -ddump-totality`) verifies `DHCore.Check.synth`,
all 10/10 plain kernel modules, and 100% of every proof and metatheory module
in both kernels as `total`; only the non-SCT checking SCC in `DHCore.Dep.Check`
(and `DHCore.Dep.Force.accepts`) remains `unknown` (NOTES.md records the exact
breakdown). Lean4Lean has the same gap in another form: its checker is a
`partial def`.

**Caveat: signatures.** The typing rules do not check the signature. With a
field type that has a free type variable, a constructor can hide a `Bool`
and a case can give it back as a `Nat`. A derivation is evidence only
together with `WfSig sig`; `checkClosed` and the importer check it (Note
[Well-formed signatures] in `DHCore.Typing`).

**Caveat: importer projection boundaries.** `importer/DHCore/DepImport.hs`
checks a strict subset of GHC Core and projects three GHC features explicitly
(documented in `NOTES.md`, "Explicit importer projection boundaries"):
type translation projects linearity multiplicities and retains arrow
matchability. A `DEFAULT`-only
newtype `case` translates to call-by-name `ELet` (erasing strict evaluation on
bottoming scrutinees), and skipped top-level bindings whose types translate
cleanly contribute their translated types as assumptions (`assumed :: ...`)
for downstream bindings in the same module. Multi-mode self-hosting totals
report both runs and distinct modules.

Pass `--show-assumptions` to `dhcore-import-dep` to list the skipped
local definitions used by each checked binding. The importer follows
references in the translated type and body, including dependencies of
earlier callers. In `OpaqueDependency.hs`, both callers report
`opaque@1`. The number is the one-based telescope position. The
independent binding reports `none`. The report also gives GHC's effective
Safe Haskell mode for the module. External contracts, module trust and
the fidelity of the Core translation have separate proof obligations.

**Type safety.** `progress` and `preserve` are theorems for closed
expressions in a well-formed signature, with the totality caveat above. The
proofs use `synth` to recover the types that a lemma needs at runtime
(Note [Retained types in typing lemmas] in `DHCore.Preservation`). An
earlier version of `eval` re-ran `synth` after each step instead; with an
unchecked, ill-formed signature, that check found the type change of the
example in Note [Well-formed signatures] at the first step.

## Example: checking real GHC Core

```text
$ scripts/import.sh importer/examples/Demo.hs 1
=== Demo.hs at -O1 ===
signature: 4 datatypes, well formed
OK   identity :: (forall a. (a -> a))
OK   compose :: (forall a. (forall b. (forall c. ((a -> b) -> ((c -> a) -> (c -> b))))))
OK   not :: ((T0) -> (T0))
...
OK   six :: (T1)
     six = (S (S (S (S (S (S Z))))))
OK   sixIsEven :: (T0)
     sixIsEven = True
18 checked, 0 failed, 0 outside the subset
=== Demo.hs at -O1, changed bindings ===
...
8 changed bindings rejected, 0 accepted, 10 not changed
```

`Tn` is datatype `n` of the signature. The second run changes the binder
type of the first lambda of each binding, and checks that the kernel rejects
the result.

The second kernel on dependent Core:

```text
$ scripts/import-dep.sh importer/examples/DepTag.hs 0
=== DepTag.hs at -O0 (second kernel) ===
signature: 3 datatypes, well formed
OK   tag :: (foreach (T0). (T1 #0))
OK   tagSucc :: (foreach (T0). (T1 ('C0_1 #0)))
...
OK   deep :: (foreach (T0). (T1 #0))
OK   deepTwo :: (T1 ('C0_1 ('C0_1 ('C0_0))))
     deepTwo = ECon (Succ Zero) Zero [...] [ECon (Succ (Succ Zero)) (Succ Zero) [] []]
10 checked, 0 failed, 0 outside the subset
=== DepTag.hs at -O0 (second kernel), changed bindings ===
...
7 changed bindings rejected, 0 accepted, 3 not changed
```

`#i` is the variable with de Bruijn index `i`, and `'Cd_j` is constructor
`j` of datatype `d`, promoted. The changed bindings have a reversed cast
coercion or a wrong lambda binder type. At -O2, all 21 bindings are in the subset (the specialisation of
`times` makes a mutually recursive group). `importer/examples/Outside.hs`
and `Dependent.hs` show the reports for bindings outside the subset
(literals, newtypes, classes and retained arguments).

## Target calculus and plan

1. **System F** (done). The core of GHC Core without data and coercions.
2. **System F with algebraic datatypes** (done): a signature of datatype
   declarations, saturated constructors, `case`, `let` and `fix`. This is
   GHC Core without casts, coercions and literals. Next: literals and
   primitive types, mutual recursion (`letrec` with several bindings), and a
   check of the signature itself.
3. **Evaluation** (done): call-by-name reduction, progress and
   preservation. Next: an evaluator with sharing (call by need), and a proof
   that it agrees with `Step`.
4. **Importer** (done for a small subset): `importer/`. Next: literals and
   primitive types, and newtypes and casts, which need coercions.
5. **System FC**: kinds, coercion types, `Cast`, coercion abstraction and
   application, and the coercion forms that GADT matches use. The first
   slice is newtypes and casts.
6. **Dependent Core**: the constructs of the fork (`DepFunTy`, `TermVarTy`,
   `TermAppTy`, `ExistsTy`, and `Matchability` on arrows), following the DC
   calculus of Weirich et al. (ICFP 2017) and its successors. Slice 1 (done)
   is the second kernel: retained functions, retained matches, coercions
   and casts, with progress and preservation.

[PLAN.md](PLAN.md) describes steps 5 and 6 in detail: what changes in the
syntax and the judgments, which parts of the proof grow, and which compiler
limitations shape the design.

## Prior art

* **Lean4Lean** (Mario Carneiro, 2024): the Lean 4 kernel written again in
  Lean, with a specification of the typing judgment and work towards a proof
  that the checker is sound with respect to it.
* **MetaCoq** and **"Coq Coq Correct!"** (Sozeau, Boulier, Forster, Tabareau
  and Winterhalter, POPL 2020): a verified type checker and erasure for the
  core calculus of Coq, in Coq.
* **A Specification for Dependent Types in Haskell** (Weirich, Voizard,
  de Amorim and Eisenberg, ICFP 2017): the DC and D calculi, with a Coq
  mechanisation (github.com/sweirich/corespec, tag `icfp2017`). This is the
  calculus that the Dependent Core of the fork follows.
* **PLFA** (Wadler, Kokke and Siek): the chapters on de Bruijn terms and
  bidirectional inference show the style of intrinsic typing and of decision
  procedures with evidence that this kernel uses.

## Build and test

```sh
scripts/check.sh          # -O0 and -O2 builds with -dcore-lint -dstg-lint, runs, negative controls
scripts/ghc.sh O0 --make -fno-code test/Static.hs   # only the compile-time tests
scripts/import.sh importer/examples/Demo.hs 0 1 2   # the Core importer
scripts/import-dep.sh importer/examples/DepTag.hs 0 1   # the dependent Core importer
```

Set `DHCORE_GHC` to the `ghc` of the Dependent Haskell fork
(TharkunAB/dependent-ghc, branch `dependent-haskell`). `scripts/ghc.sh` expects a
checkout of TharkunAB/dependent-libraries next to this repository; set
`DEPENDENT_BASE`, `DEPENDENT_MATH`, and `DEPENDENT_TRANSFORMERS` to its
`dependent-base/src/`, `dependent-math/src/`, and `dependent-transformers/src/`
directories to use another checkout.

To build against installed sibling libraries, set `DHCORE_PACKAGE_DB` to the
Cabal package database that contains `dependent-base`, `dependent-math`,
and `dependent-transformers` for the selected compiler. Use a
`dependent-math` that exports `maybeSucc (..)` from
`Data.List.Thinning.Dependent`. Set `DHCORE_BUILD_DIR` to a separate
directory to keep the existing kernel objects. The self-host checks also
read the sibling Haskell sources as test inputs.

```sh
export DHCORE_PACKAGE_DB=/path/to/cabal/packagedb/compiler-directory
export DHCORE_BUILD_DIR="$PWD/_build/packaged"
scripts/check.sh fast
```
