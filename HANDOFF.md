# Handoff (2026-12-03)

## Paused for compiler profiling

Implementation and verification stopped on 2026-12-03 at Matti's request.
All three running project builds were cancelled and their build scopes
terminated. Four queued jobs were removed. Resume after the profiling
handoff. The last fully verified public commit is `f27b28c` (slice 8c).
The following commits on local `main` are WIP.

| Commit | Contents | Verification at pause |
| --- | --- | --- |
| `7903249` | Split the single-step erasure proof and preservation inversion lemmas. Simplify application-head checking and add a separate build directory and package database. | Both dependency modes passed 311/311 tests at `-O0`. The package build also passed `CompileTime.hs`. Both full runs stopped during `-O2`. |
| `88b083e` | Preserve both existential binder flags. Check formation and forward nominal and representational congruence, including both endpoint kinds. Add real Core and 16 kernel tests. | Focused interface checks passed for syntax, endpoints, typing, step lemmas, checker, consistency erasure, parallel reduction, consistency, and both importer entry points. The fresh package-mode preflight stopped at module 15/46. The new tests and full gate remain pending. |
| `b78f058` | Add native package introduction, the retained package cast, and lazy discard in the importer. Add kernel tests, a raw Core probe, and the opening proof obligations in `test/DepOpen.hs`. | Five raw inputs passed GHC Core Lint. The source fixture compiled at `-O0` and `-O2` after specifying the witness kind. The standalone opening proofs passed against the preceding kernel interfaces. The integrated package rules and importer probe still need compilation and execution. |

### Build comparison and caches

With four jobs, the erasure theorem and its prerequisites built in
1,886.72 seconds before the split (42 modules) and 1,376.25 seconds after
it (44 modules). Both runs used compiler `17a91696fa`, the same library
sources, `-O0 -dynamic-too`, and Core/STG lint. The 27.1% elapsed-time
reduction is one comparison on a shared machine. After the split,
`Eval.o` finished 2m47s before `Preserve.o`. The two previously finished
in the reverse order.

Keep the compatible source-mode objects in `_build/O0` and `_build/O2`.
The side build uses compiler `72a72fbbf7` and dependent-libraries
`bf6f7f5`. It built static and dynamic versions of dependent-base, dependent-math,
and dependent-transformers. Its consumer checks passed. The full gate
and reuse of the side objects from this checkout remain pending. Both
compiler revisions use interface version 84.

For the side build on this host, set `DHCORE_GHC` to the pinned compiler
and run the following from the repository root through the build queue
after the pause ends. For source-mode verification, unset both variables
below and retain the sibling source checkout at the stated revision.

```sh
export DHCORE_BUILD_DIR="$PWD/_build/wave18-72a72fbbf7/core"
export DHCORE_PACKAGE_DB="$PWD/_build/wave18-72a72fbbf7/cabal/packagedb/ghc-10.1.20261115.1"
scripts/check.sh fast
scripts/check.sh full
```

For the profiler or a bisect, use the relevant WIP commit above in an
isolated checkout with its own output directory. Changing GHC's
`-outputdir` also changes the stub include path in its flag fingerprint.
Copying object files to another output directory can trigger a full
recompile. The local coordinator notes contain the queue receipts
and scratch paths.

### Next proof and importer work

1. Compile and run the WIP package checker and its raw importer probe.
   The probe tests the translated de Bruijn indices and discarding a
   looping package. Preserve the controls where either binder occurs,
   including a witness used only in an annotation.
2. The approved next form is `EUnpackPack schema w payload body` for a
   syntactically visible package. Check the original body under its
   abstract witness and payload. The result type must be independent of
   both. Substitute the witness under the payload binder at index 1,
   then substitute the unevaluated payload at index 0. The proposed
   constructor and reduction rule are still to implement. The preservation
   and runtime erasure equations are in `test/DepOpen.hs`.
3. Runtime erasure must take exactly one lazy `RSLet` step. In the
   parallel-reduction consistency model, retain the witness, substitute
   it at index 1 inside a `ULam`, and apply that lambda to the payload.
   This permits a single `PNBeta`. Retain `CRVPack` for values cast by
   arbitrary representational evidence, including newtype casts.
4. General opening over an opaque package with a body that captures the
   payload remains open. A scrutinee-first step forces a divergent
   package even when the body returns a lambda or constructor. A
   reifiable witness projection at an index kind conflicts with
   `unreflectTyping`. Keep the witness scoped and preserve
   `eraseStepW` and `reflectStep`.
5. Continue with 8d-match, 8d-prim, 8e, 8f, and slice 9 in plan order.
   Run the full gate before publishing another checkpoint.

## Last fully verified checkpoint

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

1. **Slice `8d-exists` (WIP):** See the local commit table and next proof above. The full milestone and general lazy opening remain pending.
2. **Slice `8d-match`:** Matchability flags (`MatchFlag = Matchable | Unmatchable`) on `TArr`/`TPi`/`KFun` (Proposal #378), updating `Apart` and injective decomposition + preserving `%M`/`%U` in `DepImport.hs`.
3. **Slice `8d-prim`:** Unboxed primitives and literals (`PInt`/`PChar`, `LInt`/`LChar`, `TPrim`/`ELit`/`ECaseLit`, `ApartLit`, `SLitCase`) + `Int#`/`Char#` literals and literal `case` in `DepImport.hs`.
4. **Slice `8e`:** Pico `Co_Case` (thesis Figure 5.10).
5. **Slice `8f`:** Scope-indexed syntax migration (`Fin n` de Bruijn indices, see `PLAN.md`).
6. **Slice 9 (`9a`–`9e`, planned in `PLAN.md`):**
   - `9a`: Representational equality constraints (`~R#` / `Coercible`), `CoVar` in constructors, `forall` over coercions.
   - `9b`: Heterogeneous equality / `KindCo`, non-reflexive `ForAllCo` kind coercions, and general Pico expression congruence (`Co_Lam`, `Co_Fix`, `Co_Let`).
   - `9c`: Open and closed type/constraint families (`AxiomCo` with decidable consistency check in `WfSig`; unlocks `CatObj` in `Data.Category.Functor.Dependent` / `Data.Category.Monad.Dependent`).
   - `9d`: General kind polymorphism (`KVar`, lifting `Type`-only monomorphisation), unsaturated/curried and non-vanilla promoted constructors, promoted `ClassAppTy`.
   - `9e`: Levity/multiplicity polymorphism (`RuntimeRep`, arrow multiplicities), unboxed tuples/sums, and remaining pure primitives (`Word#`, `Double#`, `Float#`, `Addr#`, pure `PrimOp`s). Non-phantom `UnivCo` and impure `IO`/FFI primops stay outside the sound kernel by design.

## How to run

- **Compiler:** use `72a72fbbf7` for the next checkpoint. Select a separate build directory after an incompatible interface-format change.
- **Fast dev gate:** `DHCORE_GHC=<fork ghc> scripts/check.sh fast`. Shares one `-O0 -dynamic-too` build (`-j4`) across kernel tests, `CompileTime.hs`, both importers (`both` mode compiles each module once for plain + mutate), `-O0` examples, and all 11 negative controls.
- **Full milestone gate:** `DHCORE_GHC=<fork ghc> scripts/check.sh` (or `scripts/check.sh full`). Adds `-O2 -dcore-lint -dstg-lint` (`-j4`), multi-opt examples, `scripts/import-selfhost.sh` (parallel `-O0`/`-O1` with `both` mode), and the exact `TyVarTrap` `.hi` audit. Run as a queued memory-capped job, and do not edit the tree while it runs.
- **Importers:** `scripts/import.sh FILE [OPT ...]` (plain kernel) and `scripts/import-dep.sh FILE [OPT ...]` (second kernel).
- **Repros:** `DHCORE_GHC=<ghc> repros/check-repros.sh` checks the recorded markers for 41 compiler examples.
- **Single module check:** `scripts/ghc.sh O0 --make -O0 -dynamic-too -c src/DHCore/Dep/X.hs` (reuses `_build/O0` without triggering unnecessary rebuilds).
- **Generated modules** (update `CTORS` tables and regenerate whenever `Kind`, `Ty`, `Co`, `RCo`, `RArg`, or `Expr` constructors change):
  - `scripts/gen-dep-lemmas.py > src/DHCore/Dep/Lemmas.hs`;
  - `scripts/gen-dep-fresh.py > src/DHCore/Dep/Fresh.hs`;
  - `scripts/gen-dep-fresh.py eq > src/DHCore/Dep/Eq.hs`;
  - `scripts/gen-dep-fresh.py scoped > src/DHCore/Dep/Scoped.hs`;
  - `scripts/gen-dep-params.py > src/DHCore/Dep/Params.hs`;
  - `scripts/gen-dep-untyped.py > src/DHCore/Dep/Untyped.hs`.
  Format each generated module with `fourmolu --mode inplace` (built against the fork; supports `f (..)` exports).

## Compiler notes and conventions

Compiler `72a72fbbf7` accepts term numerals at all eight retained type-head construction sites. The nested closed-evaluation case in `repros/ClosedEvalNestedNumeral` still fails on this revision. Keep the explicit constructors in `test/CompileTime.hs` until the repro and the actual propositions both pass on the replacement compiler.

- **Export rule:** write `f (..)` for each exported function of a dependent module so importers can reduce it in types.
- **No-change rebuilds with `-fno-code`** recompile all modules ("[Missing bytecode]"); use `--make -O0 -dynamic-too -c` for fast incremental checks, and delete `_build/` after any compiler `hiVersion` bump.
- **`TyVarTrap`:** an out-of-scope function name in a type signature silently becomes a quantified type variable without a diagnostic. Import every function named in signatures; `scripts/check.sh` audits `_build/O2/DHCore/**/*.hi` with `--show-iface` (0 hits).
- **Dependent case on an application does not refine:** pass the result as a retained argument `r` with `r :~: f x` and match `r` by equations (`pushOf`, `pushROf`, `castRValNew` in `DHCore.Dep.Check`).
- **Stock GHC `#15450` (`repros/DepMatchApp.hs`):** under a GADT match fixing the head of a retained application, a dependent case on the head reports an empty case in impossible alternatives as non-exhaustive; match the head with one equation per constructor (`triangleApp`, `triangleCase`, `triangleCaseR` in `DHCore.Dep.Par`).
- **Promoted constructors sharing a type name** need a tick: `'Repl`.
- **Non-dependent callers** (tests, drivers) can call `foreach` functions, but their signatures cannot mention term values; wrap such calls as `synthTy` in `importer/DepMain.hs` does.
- **`NoListTuplePuns`:** `-XDependentTypes` does not imply `NoListTuplePuns`; modules writing list/tuple values in types include `{-# LANGUAGE NoListTuplePuns #-}` (and promoted empty list at a known kind uses `'[] @a`).
