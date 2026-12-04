# dependent-haskell-core

A small trusted kernel for a subset of GHC Core, written in Dependent Haskell.

The idea follows Lean4Lean: write the kernel of a language in a language with
dependent types, so that the kernel has a specification and the
implementation is checked against it. Here the language that is checked is
GHC Core, and the language of the kernel is the Dependent Haskell fork of GHC
(`-XDependentTypes`). The kernel uses dependent pattern matching, retained
`foreach` arguments, term functions in types, and decision procedures with
evidence.

See [GOALS.md](GOALS.md) for satisfied, active, and long-term goals,
[PLAN.md](PLAN.md) for the slice-by-slice roadmap, [NOTES.md](NOTES.md) for
design notes and deviations from Pico, [HANDOFF.md](HANDOFF.md) for current
status and commands, and [repros/](repros/) for compiler bugs and reproducers.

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
| Matchability, unboxed integer and character literals, and Pico case congruence | done: typed matchability operands and projections, strict literal cases and defaults, and nominal congruence of ordinary and retained datatype matches |
| Open/closed type families, erased existentials, and real-world self-hosting (Slice 8f) | done: `scripts/import-selfhost.sh` passes 107/107 runs across 81 distinct modules (`dependent-base`, `dependent-math`, `dependent-containers`, `dependent-transformers`, `dependent-mtl`, and 10 `DHCore.*` kernel modules), checking 2,058 bindings with 0 failures and 1,736 rejected mutations |
| 100% compiler-checked kernel totality | done: `python3 scripts/check-totality.py` certifies 4,559/4,559 standalone values across all 110 kernel modules as `total` (0 unknown, 0 partial, 0 assumed) |
| Kernel `CheckedEnv`, binary `.ohs` format, and decoupled `dhcore-export` / `dhcore-check` | done: `DHCore.Dep.Env` stores verified types and bodies with `closeCheckedDefs`; `dhcore-export` writes hash-consed `.ohs` files; GHC-free `dhcore-check` verifies `.ohs` files and mutations without linking `-package ghc` |
| General existential opening (Slice 8d), broader Core forms (Slice 9), and logical soundness / NbE (Slice 10) | open: tracked in [GOALS.md](GOALS.md) and [PLAN.md](PLAN.md) |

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
* `DHCore.Dep.Check`: a sound kernel checker that returns a typing derivation
  or `Nothing`.
* `DHCore.Dep.Env`: verified module environments (`CheckedDefs` and
  `CheckedEnv`) that store both verified types and verified bodies
  (`DefAssumed`, opaque `DefChecked`, and transparent `DefTransparent` with a
  body equality), together with `closeCheckedDefs`, a proved theorem that
  closes open derivations back to the empty context `[]` by substitution.
* `DHCore.Dep.Force`: derivation forcing (`wfSigSize`, `derivSize`, `rcoSize`)
  and compile-time entry point `accepts`.
* Decoupled `.ohs` pipeline (analogous to Lean's `.olean` split):
  * `importer/DepExport.hs` (`dhcore-export`) links `-package ghc`, compiles a
    module to simplified Dependent Core, translates it via
    `importer/DHCore/DepImport.hs`, and writes a hash-consed binary `.ohs`
    artifact (`importer/DHCoreHost/OHS.hs`).
  * `importer/DepCheck.hs` (`dhcore-check`) never links `-package ghc`. It
    reads the `.ohs` artifact, ignores the advisory on-disk `ohsKernelChecked`
    flag, validates `WfSig`, checks every binding into a kernel `CheckedEnv`
    (`importer/DHCoreHost/CheckedEnv.hs`), runs negative mutation checks
    (`importer/DHCoreHost/Mutate.hs`), and can emit a checked `.ohs` file with
    `--write-checked` or inspect an artifact with `--inspect`. On the `-O2`
    `DHCore.Dep.Indexed.Context` self-host module, `Context.ohs` is `904 KB`,
    `dhcore-export` takes `5.89s`, and GHC-free `dhcore-check` takes `11.99s`
    at `511 MiB` peak RSS.
  * `importer/DepMain.hs` (`scripts/import-dep.sh`) runs the combined
    export-and-check pipeline in one process for quick iteration.

The second kernel follows Pico (Eisenberg's thesis, chapter 5): any
expression of any type of kind `Type` can occur in a type, a cast of a
constructor moves into its fields, and type safety rests on the consistency
of closed coercions. [PLAN.md](PLAN.md) (slices 1b through 10) gives the full
design and the sections and lemmas of the thesis that each part follows.

The second kernel's checker returns `Just` only after all premise checks
return `Just`, and constructs the derivation from their results. The tests
force every derivation with `DHCore.Dep.Force` (`wfSigSize`, `derivSize`,
`rcoSize`), verify multi-step type erasure (`DHCore.Dep.EraseThm.eraseSteps`
and `evalRTerm`), and include compile-time checks (`test/DepStatic.hs`,
`test/CompileTime.hs`, `test/negative-ct/NegDepAcceptsWrong.hs`).

The typing and reduction rules use term functions in their indices: the
rule for type application gives the type `instTy b t`, and the beta rule
gives the expression `substE 0 e b`. GHC certifies these functions as source
equations, so the rules reduce in types, and a derivation or a reduction
trace for a concrete program can be checked at compile time
(`test/Static.hs`).

**Type safety and erasure.** `progress`, `preserve`, coercion consistency
(`DHCore.Dep.Complete`), and forward/converse erasure simulation
(`DHCore.Dep.EraseThm`) are machine-checked theorems for closed expressions in
a well-formed signature, subject to the limitations below. The plain kernel
proofs use `synth` to recover types needed at runtime (Note [Retained types in
typing lemmas] in `DHCore.Preservation`).

## Current limitations

### 1. Type safety and erasure, not yet logical soundness

The kernel proves **type safety and erasure**: well-typed programs do not get
stuck, closed coercions are consistent, and erasing types and coercions
preserves runtime behavior. It does **not** yet prove **logical consistency**
(that `Void` is uninhabited), because `EFix` inhabits every type and the
calculus collapses universes (`Type :: Type`). Bridging to logical soundness
requires four additions tracked in [GOALS.md](GOALS.md) and
[PLAN.md](PLAN.md) (Slice 10):

1. **Termination modality and mode separation:** separate logical (`%L`) and
   programmatic (`%P`) bindings, exclude `EFix`, partial matches, exceptions,
   `IO`, and unsafe casts from `%L`, and prove that `%P` terms cannot enter
   logical positions (including erased arguments and equality witnesses).
2. **Strict positivity and guarded recursive newtypes:** enforce strict
   positivity on logical datatypes in `WfSig` and reject unguarded recursive
   newtypes in the logical fragment.
3. **Universe stratification:** replace `Type :: Type` in the logical fragment
   with stratified universes (`Type 0 : Type 1 : ...`), because an
   impredicative self-typed universe admits Hurkens' paradox even without
   `EFix` or negative datatypes.
4. **Normalization to consistency (Slice 10):** prove Normalization by
   Evaluation (or a semantic logical-relations model) for the logical fragment
   so progress and canonical forms yield uninhabitedness of `Void`, within
   Gödel's second incompleteness bound on metatheory universe strength.

### 2. Trusted Computing Base (TCB) boundaries

* **Host compiler and totality checker.** Haskell is lazy and partial, so
  `Typed a undefined` has the same type as a real derivation. A derivation is
  evidence only when it is a total value. GHC's totality checker
  (`python3 scripts/check-totality.py`, `-fwrite-totality -ddump-totality`)
  certifies **4,559/4,559 (100%)** standalone values across all 110 kernel
  modules (`DHCore.*` and `DHCore.Dep.*`, including `DHCore.Dep.Check`,
  `DHCore.Dep.Force`, and `DHCore.Dep.Env`) as `total`, and the test suite
  forces every returned derivation (`derivSize`, `wfSigSize`, `rcoSize`).
  Trust still rests on Dependent GHC's type checker, totality checker, and
  runtime evaluation.
* **Untrusted importer and translation fidelity.** `dhcore-export` and
  `importer/DHCore/DepImport.hs` are outside the kernel TCB. Because
  `dhcore-check` validates `.ohs` independently without `-package ghc`, an
  importer bug cannot make `dhcore-check` accept an ill-typed `.ohs` term.
  However, the fidelity of the translation from GHC Core to `.ohs` is not yet
  mechanically verified.
* **Signature well-formedness.** The typing rules assume `WfSig sig`. With an
  ill-formed signature (for example, a field type with a free type variable),
  a constructor can hide a `Bool` and a case can return it as a `Nat`. Every
  checker entry point (`checkClosed`, `dhcore-check`, `dhcore-import-dep`)
  verifies `WfSig sig` before checking bindings (Note [Well-formed signatures]
  in `DHCore.Typing`).

### 3. Explicit importer projection boundaries

`importer/DHCore/DepImport.hs` accepts a strict subset of GHC Core and makes
four explicit boundary choices (detailed in [NOTES.md](NOTES.md)):

* **Linearity vs. matchability:** type translation projects linearity
  multiplicities away while retaining arrow matchability.
* **Newtype `DEFAULT` cases:** a `DEFAULT`-only newtype `case` translates to
  call-by-name `ELet`, which drops strict evaluation on bottoming scrutinees.
* **Assumed bindings:** skipped top-level bindings whose types translate
  cleanly enter the module telescope as explicit assumptions (`DefAssumed` /
  `assumed :: ...`) for downstream bindings. Pass `--show-assumptions` to
  `dhcore-check` or `dhcore-import-dep` to list every assumed dependency (by
  one-based telescope position, e.g. `opaque@1`) and GHC's Safe Haskell mode.
* **No `UnivCo` escape hatch:** the kernel has no `UnivCo` rule, so
  `DepImport` rejects non-phantom `UnivCo` coercions — including
  `unsafeCoerce` and `PluginProv` coercions emitted by type-checker plugins —
  even when GHC accepts them under `-dcore-lint`.

### 4. Single-module `.ohs` artifacts (no cross-module linking yet)

`dhcore-export` and `dhcore-check` currently export and verify one module at a
time, translating imported definitions into that module's environment from GHC
interfaces. Incremental cross-module `.ohs` linking (loading pre-checked
upstream `.checked.ohs` environments directly into `CheckedEnv` across a
module graph) is a planned next step in [GOALS.md](GOALS.md).

### 5. Remaining GHC Core and semantics gaps

* **General lazy existential opening (Slice 8d):** arbitrary consumer
  transitions in `DHCore.Dep.ScopedSelector` (cast-headed consumers, strict
  fields preceded by silent casts, and packages under older lexical frames)
  remain open.
* **Broader GHC Core coverage (Slice 9):** remaining representational evidence
  forms, heterogeneous equality and kind coercions, broader open/closed type
  families, scoped dictionary selectors, and broader unboxed/primitive and
  `IO` contracts are tracked in [PLAN.md](PLAN.md).
* **Call-by-name vs. call-by-need semantics:** `DHCore.Dep.Step` models
  call-by-name reduction rather than GHC's call-by-need heap semantics with
  observable sharing, `seq`, and asynchronous exceptions.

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

1. **System F with algebraic datatypes** (done): `DHCore.*` with `WfSig`,
   `synth`, call-by-name `Step`, `progress`, `preserve`, and Core importer.
2. **Dependent Core / Pico** (done through Slice 8f): `DHCore.Dep.*` covering
   general kinds, curried datatypes, promoted constructors, retained
   functions and matches, nominal and representational coercions, roles,
   newtypes, casts, primitives, matchability, open/closed type families,
   erased existentials, coercion consistency, erasure simulation, 100%
   compiler-checked totality, kernel `CheckedEnv`, binary `.ohs` artifacts,
   and GHC-free `dhcore-check`.
3. **Active extensions** (open): general lazy existential opening (Slice 8d),
   broader GHC Core coverage (Slice 9), and incremental cross-module `.ohs`
   linking.
4. **Logical soundness** (long-term, Slice 10): an `EFix`-free, strictly
   positive, universe-stratified logical sub-judgment with Normalization by
   Evaluation (NbE) connected to System DE's termination modality.

See [GOALS.md](GOALS.md) for the tracked goal checklist and [PLAN.md](PLAN.md)
for the slice-by-slice specification and proof obligations.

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
scripts/check.sh full             # -O0 and -O2 builds with -dcore-lint -dstg-lint, runs, negative controls, self-host, .ohs roundtrip
scripts/check.sh fast             # -O0 fast iteration suite
python3 scripts/check-totality.py # certify 100% totality across all 110 kernel modules
scripts/ghc.sh O0 --make -fno-code test/Static.hs   # only the compile-time tests
scripts/import.sh importer/examples/Demo.hs 0 1 2   # plain Core importer
scripts/import-dep.sh importer/examples/DepTag.hs 0 1   # combined dependent Core importer
scripts/import-selfhost.sh        # 107-run self-hosting suite across dependent-libraries and DHCore.*
```

For the decoupled `.ohs` pipeline (after building `dhcore-export` and `dhcore-check`
via `scripts/check.sh`):

```sh
# 1. Export GHC Core to a binary .ohs artifact (uses GHC API)
_build/O2/dhcore-export "$LIBDIR" "$OUTDIR" 2 importer/examples/DepTag.hs DepTag.ohs

# 2. Verify .ohs and mutations without linking -package ghc, writing a checked .ohs
_build/O2/dhcore-check --show-assumptions --write-checked DepTag.checked.ohs DepTag.ohs both

# 3. Inspect a raw or checked .ohs artifact
_build/O2/dhcore-check --inspect DepTag.checked.ohs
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
