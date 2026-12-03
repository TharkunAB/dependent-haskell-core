# Handoff (2026-12-03)

## Local slice 8 and 9 checkpoint

The finite evaluation-context increment passed 526/526 kernel checks at
`-O0` with Core and STG lint. Its predecessor, `6195b40`, passed
521/521 at both `-O0` and `-O2`. The combined O0 executable also
passed all 12 raw Core probe groups. All 14 fixed native
modules compiled. The importer checked 60/128 bindings and skipped 68.
It retained every previously checked binding. The two local controls
checked 7/9. Across 57 stock compiler inputs the importer checked
203/455, up from 139/455 on the 488-test checkpoint. It skipped 252,
with zero failures or timeouts. The final open-family importer reproduced both corpus results.

For the 521-test kernel, the compiler classified 3,418/3,685 standalone bindings total (92.75%)
in 59 kernel modules. It reported 253 unknown, 14 partial, and zero
assumed. This excludes 74 dictionary entries. All 14 partial verdicts
cite calls to `completeR` in the closed head-discrimination lemmas.
The compiler reports `completeR` itself as unknown. The per-binding
diagnostics and their source modules are in the local totality report.

The finite checker covers expressions, types, kinds and both coercion roles.
Direct binder reductions carry finite bounds under term, type and evidence
applications, packages, both casts and four kinds of case scrutinee. A
retained case extends its evidence when the scrutinee steps. Flag selection
also returns a branch in its original scope. Constructor-field reduction,
cast pushing and the preservation judgment still use raw projections. The checker
supports role-specific evidence binders, strict primitive fields, target
word sizes, IEEE literal bits, guarded family axioms, selected forall
coercions, and saturated promoted constructors with supported telescopes.
The strict-field proof covers evaluation order, preservation and both
directions of erasure. The importer distinguishes a primitive field from
a lifted field that GHC unpacked in a constructor worker.

An open family can specialize its registry to a closed object kind.
The importer checks the claimed axiom in the full native registry.
It then drops branches only at a rigid nominal mismatch and maps the
authentic selected branch to its new position. Closed family order is
preserved. The real six-equation `CatObj` client checks 1/4 bindings.
The other three reach an unsupported `TYPE` in an eligible declaration.

The public checkpoint at the start of this work is `38805e6`. The current
changes are WIP. The 488-test checkpoint passed at both optimization
levels. Its self-host gate and the older 441-test gate spent substantial
time in the importer. On the older checkpoint the endpoint module checked
66/93 and rejected all 66 mutations. The untyped module checked 68/94
and rejected all 36 mutations. The Typing import alone did not finish in
ten minutes. A binder trace reached the right-hand side of `substKindTRK`
after translating the ten-member shift and substitution components.
Scope any performance fix to the importer and keep those named successes.

Use the pinned compiler and library setup below. Run `scripts/check.sh full`
and `python3 scripts/check-totality.py`. The full gate runs the negative
controls and the interface audit before its 107 self-host runs. See the
local FINDINGS and INSTRUCTIONS files for the exact build paths, job
receipts and publication status. The remaining slice obligations are in
PLAN.md. System DE follows both slices.

## Verified package transport through a parameterized newtype

Compiler `85da58eb0a` with dependent-libraries `0849fb0` passed 371/371
kernel checks at both `-O0` and `-O2` with Core and STG lint. The six
closed compile-time propositions and all 11 negative controls passed.
The interface audit found no unexpected quantified function variables.

The compiler proved 2,810/2,853 standalone kernel bindings total
(98.49%) in 44 source modules. It reported 43 unknown, zero partial
and zero assumed total. This count excludes 48 dictionary entries.
The new package transport theorem has a total verdict. The three most recent checker diagnostics concern `matchHead`,
`coAppLSynth` and `coAppRSynth`. All three reached the size-change
graph limit.

Self-hosting checked 1,685/3,261 emitted binding occurrences across 107
runs of 81 modules, skipped 1,576 and failed none. It rejected all 1,429
mutations. The fixed 14-module native fixture audit checked 25/128
bindings and skipped 103 with zero failures. The new binding is
`NativeNestedMatchableProjection.cancel`. The matchability examples
check 9/9 provider and 2/2 client bindings. Their runtime check returns
the original enum constructor through a computed flag.

Ordinary arrows, kind arrows and universal types retain an outer-scoped
matchability operand. Inverse application checks both heads. A declared
datatype head is rigid. A variable head needs a checked matchable
function kind. The strict case on `Matchability` evaluates its
scrutinee, including when both branches come from `DEFAULT`.

The kernel checks explicit and implicit existential binders, forward
nominal and representational existential congruence, and package
introduction. It preserves representational casts around package values.
The importer handles an arbitrary package when the continuation discards
both binders. The raw Core probe covers a divergent discarded scrutinee
and a witness used only in an annotation.

A visible package can also be opened when the body uses the abstract
witness and payload. The checker verifies the original body before
substitution. The raw test opens a captured closure directly and through
a single-use let alias. Both kernel expressions are identical and return
the expected Bool for each input. GHC emits the alias for
`visibleClosure` at all three optimization levels. The importer accepts
the original binding and rejects its mutation at each level.

The universal premise of existential congruence now transports a closed
witness and its suspended payload to the target schema. The tests force
the result's kinding and typing derivations, compare its runtime erasure,
and evaluate the payload. They cover equal lifted kinds and distinct
index and function kinds. The latter cases construct the universal
premise through a parameterized newtype.

For a newtype `N s = exists a. F s a` with representational parameters
in `N` and `F`, the checker can transport a package through the composite
coercion that wraps it in `N`, changes `s`, and unwraps it at the
target. The payload retains the private witness. The typed and erased
executions agree when the test opens the target and observes its first
field.

The single-step erasure proof, preservation inversion, and reflection
lemmas now live in separate modules. `DHCore.Dep.Reflect` has the
reflection and weakening equations shared by erasure and step proofs.
The new split removes a dependency from consistency erasure to the step
lemmas. Its independent build-time benefit on this compiler is unmeasured.

### Reproduce this checkpoint

Select the compiler revision above with `DHCORE_GHC`. This gate used
the freshly rebuilt static and dynamic package database. Run from the
repository root with the five sibling library source paths configured as
in `scripts/ghc.sh`. The previous compatible cache can still serve other
builds.

```sh
export DHCORE_BUILD_DIR="$PWD/_build/wave19-85da58eb0a/package-pub"
export DHCORE_PACKAGE_DB="$PWD/_build/wave19-85da58eb0a/cabal/packagedb/ghc-10.1.20261115.1"
scripts/check.sh full
repros/check-repros.sh
```

### Next proof and importer work

1. Extend transport to an arbitrary closed representational coercion
   between existential types. In particular, derive payload transport
   for arbitrary representational coercion paths. The parameterized newtype above is verified. General
   opening must keep its private witness scoped and preserve the
   forward and converse erasure simulations for each demanded occurrence.
2. Preserve retained function visibility, including normalized ordinary endpoints.
   Continue with 8d-prim, 8e, 8f and slice 9.

## Historical checkpoint before existential types

Slice 8c passed the full `scripts/check.sh` gate with compiler `17a91696fa`
and dependent-libraries `37cef2b`. Both optimization levels passed all
311 kernel tests with Core and STG lint. The gate passed the compile-time
checks, importer examples, 11 negative controls, and the interface audit.
Self-hosting checked 1,661 bindings across 107 runs of 81
distinct modules. It rejected 1,423 mutations and accepted zero.

The self-host harness passes `--no-eval` to skip evaluation of closed
proof records. It still checks and forces the typing derivations. The
example suites continue to evaluate and print their closed values.

Compilers `17a91696fa` and `72a72fbbf7` both use interface version 84.

Recent verified highlights:

- **311/311 kernel tests** with `-dcore-lint -dstg-lint` (forcing all derivations and verifying both forward and converse multi-step type erasure `eraseSteps`/`reflectSteps`), including Slice `8c` `sigSlice8c` (`TmBox`, `TmEq`, `TmEx`, `TmNew`, `TmVec`: `TTm` in constructor fields, GADT equations, existential kinds, newtype reps, `SPush`/`SPushRCon`, zero-step erasure, and `RoleExpr`/`RTTm` role inference);
- **compile-time checks** (`test/Static.hs`, `test/DepStatic.hs` including `depReflectIdApp`, `depDerivRCoPiD`, `depDerivCoPiDom`, `depDerivCoGRefl`, and `wfTmSlotSig`, plus `test/CompileTime.hs` for both kernels);
- **plain Core importer** on `Demo.hs` (`-O0` to `-O2`) and `Outside.hs`;
- **dependent Core importer** on `DepTag.hs`, `DepLazy.hs` (`13/13`), `DepVec.hs`, `DepPlus.hs` (`15/15` `-O0`, `17/17` `-O1`), `DepNewtype.hs` (`52/52` `-O0`, `51/51` `-O1`/`-O2`), `DepTele.hs` (`17/19` plain, `19/19` omit), `DepEq.hs` (`28/28` `-O0`, `29/29` `-O1`/`-O2`), `DepHO.hs` (`19/19` `-O0`, `24/24` `-O1`/`-O2`), `DepParamIdx.hs` (`16/16` `-O0`, `18/18` `-O1`/`-O2`), `DepTeleKind.hs` (`17/17` `-O0`, `18/18` `-O1`/`-O2`), `DepHigherKind.hs` (`30/30` `-O0`, `33/33` `-O1`), `DepClass.hs` (`46/46` `-O0`, `44/44` `-O1`/`-O2`), `DepDepFunCo.hs` (`15/15` `-O0`, `17/17` `-O1`, `16/16` `-O2`, with the `sampleTag` workaround removed), `DepSlotTm.hs` (`19/19` `-O0`, `16/20` `-O1`/`-O2`, covering GADT equations, constructor fields, existential kinds, newtypes, and mutually recursive functions with `TTm`), `DepOutside.hs` (`1/4` checked, `3/4` skipped: `useTypeFam`, `useCoercible`), and `DepReject.hs` (`omit` mode);
- **real-world self-hosting (`scripts/import-selfhost.sh`)**: expanded in Slice `8c` to 81 distinct modules (adding `Data.Tree.AVL.Dependent` `20/21`, `Data.Tree.RedBlack.Dependent` `19/23`, `Data.Queue.Dependent` `12/22`, `Data.Map.Dependent` `4/11`, `Data.Set.Dependent` `3/8`, and raising `Data.Sequence.Dependent` `10 -> 67/71`, `Data.Algebra.Dependent` `22 -> 54/68`, `Data.Iso.Dependent` `28 -> 42/51`, `Data.Heap.Dependent` `1 -> 16/20`, `Data.Deque.Dependent` `1 -> 11/26`, `Data.Tree.BST.Dependent` `2 -> 10/13`, `Data.Nat.Dependent.Properties` `19 -> 21/27`);
- **11/11 negative controls** (runtime and compile-time, first and second kernel);
- **exact `TyVarTrap` `.hi` audit**: 0 quantified type variables with `->` in their kind across all `DHCore*` interface files;
- The 41-case diagnostic sweep on compiler `72a72fbbf7` found 39 changed markers. `DepMatchApp` and `ClosedEvalNestedNumeral` still reproduced.
- The totality audit of the reorganized 39-module kernel on `72a72fbbf7` proved 2,673 of 2,711 standalone functions total. The 38 unknowns are 37 functions in `DHCore.Dep.Check` and `DHCore.Dep.Force.accepts`. Zero functions were partial or assumed total. The counts exclude 44 dictionary entries and predate the existential WIP.

## Completed slices

- **Plain kernel** (`src/DHCore/*.hs`): System F with algebraic datatypes, `case`, `let`, `fix`, sound & complete checker, progress, preservation, typed evaluator, compile-time `accepts`, and Core importer (`importer/Main.hs`).
- **Second kernel** (`src/DHCore/Dep/*.hs`):
  - **Slices 1, 1b, 2, 3, 4, 5:** Pico-style dependent Core (`TTm`, `CoStep`, `CoCall`, `Rel(Γ)`), GADTs (`EAbsurd`, `CoNth`, `CoField`, interleaved telescopes, `SRField`), source-table families as `EFix` calls, newtypes (`MkNewDecl`), roles (`inferLeastRoles`), representational coercions (`RCo`, `ECastR`), nominal equations at `KType`, two-polarity `ParNom`/`ParRep` with `UNom` barrier and fuel-free Takahashi confluence (`DHCore.Dep.Par`, `DHCore.Dep.Complete`), and forward + converse multi-step type erasure (`DHCore.Dep.EraseThm`: Theorem C.83, Lemma C.84, Theorem C.86, System DC Lemma 5.13).
  - **Slice 6a & 6b:** General kinds `KTy Ty` (deleting `KIdx`/`IdxFlags`), parameterized promoted constructors and `ECaseR`, `S_PushIrrel` (`CoAllDom`/`RCoInstK`/`SPushRTAppK`), dependent parameter and slot telescopes in de Bruijn `(:)` order (`TagTyK`, open `SRField`), and selective `Type`-only monomorphisation in `DepImport.hs`.
  - **Slice 7:** Higher-kinded dependent kind arrows `KFun Kind Kind` (`TypeRetKind`), curried `TCon`/`TApp`, higher-kinded type casts `TCast` (`RCoInstArr`/`SPushRTAppArr`/`TagTyArr`), cast-headed datatype spines (`IsCastSpine`/`CRVCast`/`SCastCon`), homogeneous `CoApp*`/`RCoApp`, prefix `RCoCon`, and GHC-exact roles (`RTCon`/`RTApp`/`RTDApp`).
  - **Slice 8a (done):** Importer-only type-class dictionaries (`UnaryClassTyCon`, `DataTyCon`, superclasses, equality superclasses / `eq_sel`, constrained GADTs/existentials, `DFun` unfoldings; `DepClass.hs`).
  - **Slice 8b (done):** Non-reflexive `DepFunCo` (`CoPiD`, `RCoPiD`, `CoPiDom`), heterogeneous nominal coherence `CoGRefl` (Pico `Co_Coherence`), `R.CastTy`, and `bridgeCastTy` (`DepDepFunCo.hs`).
  - **Slice 8c (verified):** Expressions (`TTm`) in constructor slots, equations, existential kinds, and newtype representations. Deleted `NoTmKind`/`NoTmTy`/`NoTmTys`; added generated `DHCore.Dep.Scoped` (`ScopedK`..`ScopedEs`) and `DHCore.Dep.Params` (depth-tracked `substParams*D`, `shift*N`, right-to-left `iterSubst*`, 7 commutation families); replaced `ParamMap` in `Preserve.hs` with `EnvOk` + `liftSub` + `envSubstKind` (~310 lines shorter); proved unconditional `eraseSubstParams*` in `Erase.hs` and simplified `Complete.hs`; added `RoleExpr`/`RoleExprs`/`RTTm`/`RTCast` in `Typing.hs`/`Roles.hs`/`Par.hs`/`Complete.hs`/`Force.hs`; added local definition inlining (`stLocalDefs`/`stLocalSourceTcs`) and `SubCo`-wrapped `SelTyCon` unwrapping (`unSubNomCo`) in `DepImport.hs`; added `wfTmSlotSig`, `sigSlice8c`, and `DepSlotTm.hs`.

## Next, in the order of PLAN.md

1. **Slice `8d-exists` (WIP):** Formation, introduction, lazy discard, and visible opening passed. General opening with a used opaque package remains open.
2. **Slice `8d-match`:** Preserve matchability in kinds, ordinary arrows and foralls. Preserve dependent-function binder visibility separately. Require evidence for inverse projection and apartness.
3. **Slice `8d-prim`:** Unboxed primitives and literals (`PInt`/`PChar`, `LInt`/`LChar`, `TPrim`/`ELit`/`ECaseLit`, `ApartLit`, `SLitCase`) + `Int#`/`Char#` literals and literal `case` in `DepImport.hs`.
4. **Slice `8e`:** Pico `Co_Case` (thesis Figure 5.10).
5. **Slice `8f`:** Scope-indexed syntax migration (`Fin n` de Bruijn indices, see `PLAN.md`).
6. **Slice 9 (`9a`–`9e`, planned in `PLAN.md`):**
   - `9a`: Representational equality constraints (`~R#` / `Coercible`), `CoVar` in constructors, `forall` over coercions.
   - `9b`: Heterogeneous equality / `KindCo`, non-reflexive `ForAllCo` kind coercions, and general Pico expression congruence (`Co_Lam`, `Co_Fix`, `Co_Let`).
   - `9c`: Open and closed type/constraint families (`AxiomCo` with decidable consistency check in `WfSig`; unlocks `CatObj` in `Data.Category.Functor.Dependent` / `Data.Category.Monad.Dependent`).
   - `9d`: General kind polymorphism (`KVar`, lifting `Type`-only monomorphisation), unsaturated/curried and non-vanilla promoted constructors, `ClassAppTy` and scoped `DepDictTy` evidence.
   - `9e`: Levity/multiplicity polymorphism (`RuntimeRep`, arrow multiplicities), unboxed tuples/sums, and remaining pure primitives (`Word#`, `Double#`, `Float#`, `Addr#`, pure `PrimOp`s). Non-phantom `UnivCo` and impure `IO`/FFI primops stay outside the sound kernel by design.

After slices 8 and 9 pass their producer and proof gates, run a second
proof cleanup before integrating the System DE branch. See the roadmap
in PLAN.md.

## How to run

- **Compiler:** use `85da58eb0a` for the next checkpoint. Select a separate build directory after an incompatible interface-format change.
- **Totality:** `DHCORE_GHC=<fork ghc> python3 scripts/check-totality.py`. This builds source dependencies with totality metadata. The output directory contains per-module counts and one row per open verdict.
- **Fast dev gate:** `DHCORE_GHC=<fork ghc> scripts/check.sh fast`. Shares one `-O0 -dynamic-too` build (`-j4`) across kernel tests, `CompileTime.hs`, both importers (`both` mode compiles each module once for plain + mutate), `-O0` examples, and all 11 negative controls.
- **Full milestone gate:** `DHCORE_GHC=<fork ghc> scripts/check.sh` (or `scripts/check.sh full`). Adds `-O2 -dcore-lint -dstg-lint` (`-j4`), multi-opt examples, `scripts/import-selfhost.sh` (parallel `-O0`/`-O1` with `both` mode), and the exact `TyVarTrap` `.hi` audit. Run as a queued memory-capped job, and do not edit the tree while it runs.
- **Importers:** `scripts/import.sh FILE [OPT ...]` (plain kernel) and `scripts/import-dep.sh FILE [OPT ...]` (second kernel).
- **Repros:** `DHCORE_GHC=<ghc> repros/check-repros.sh` checks the recorded markers for 42 compiler examples.
- **Single module check:** `scripts/ghc.sh O0 --make -O0 -dynamic-too -c src/DHCore/Dep/X.hs` (reuses `_build/O0` without triggering unnecessary rebuilds).
- **Generated modules** (update `CTORS` tables and regenerate whenever `Kind`, `Ty`, `Co`, `RCo`, `RArg`, or `Expr` constructors change):
  - `scripts/gen-dep-lemmas.py > src/DHCore/Dep/Lemmas.hs`;
  - `scripts/gen-dep-fresh.py > src/DHCore/Dep/Fresh.hs`;
  - `scripts/gen-dep-fresh.py eq > src/DHCore/Dep/Eq.hs`;
  - `scripts/gen-dep-fresh.py scoped > src/DHCore/Dep/Scoped.hs`;
  - `scripts/gen-dep-params.py > src/DHCore/Dep/Params.hs`;
  - `scripts/gen-dep-untyped.py > src/DHCore/Dep/Untyped.hs`;
  - `scripts/gen-dep-untyped.py runtime > src/DHCore/Dep/EraseThm/RuntimeLemmas.hs`.
  Format each generated module with `fourmolu --mode inplace` (built against the fork; supports `f (..)` exports).

## Compiler notes and conventions

Compiler `85da58eb0a` checks the 36 ordinary numerals in the six
`CompileTime.hs` propositions when the `Nat` constructors are in scope.
The earlier nested-numeral repro now compiles. The optimized flag
helper repro in `repros/OptimizedFlagEquations` explains the
`NOINLINE existsFlagTag` pragma.

- **Export rule:** write `f (..)` for each exported function of a dependent module so importers can reduce it in types.
- **No-change rebuilds with `-fno-code`** recompile all modules ("[Missing bytecode]"); use `--make -O0 -dynamic-too -c` for fast incremental checks, and delete `_build/` after any compiler `hiVersion` bump.
- **`TyVarTrap`:** an out-of-scope function name in a type signature silently becomes a quantified type variable without a diagnostic. Import every function named in signatures; `scripts/check.sh` audits `_build/O2/DHCore/**/*.hi` with `--show-iface` (0 hits).
- **Dependent case on an application does not refine:** pass the result as a retained argument `r` with `r :~: f x` and match `r` by equations (`pushOf`, `pushROf`, `castRValNew` in `DHCore.Dep.Check`).
- **Stock GHC `#15450` (`repros/DepMatchApp.hs`):** under a GADT match fixing the head of a retained application, a dependent case on the head reports an empty case in impossible alternatives as non-exhaustive; match the head with one equation per constructor (`triangleApp`, `triangleCase`, `triangleCaseR` in `DHCore.Dep.Par`).
- **Promoted constructors sharing a type name** need a tick: `'Repl`.
- **Non-dependent callers** (tests, drivers) can call `foreach` functions, but their signatures cannot mention term values; wrap such calls as `synthTy` in `importer/DepMain.hs` does.
- **`NoListTuplePuns`:** `-XDependentTypes` does not imply `NoListTuplePuns`; modules writing list/tuple values in types include `{-# LANGUAGE NoListTuplePuns #-}` (and promoted empty list at a known kind uses `'[] @a`).
