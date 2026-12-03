# Handoff (2026-12-03)

## State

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
- **repros on Wave 17 (`17a91696fa`)**: `39/40` `CHANGED` (**0 open fork issues**, only stock GHC `#15450` `DepMatchApp`); all fork workarounds removed (including `sampleTag` in `DepDepFunCo.hs` and `substSelfShiftVarM` in `DHCore.Dep.Erase`);
- **totality audit (`-fwrite-totality` on Wave 13+14+15 `3f4bda2ef3`, prior to Slice `8c`'s 2 new modules `Scoped`/`Params`)**: `33/35` modules 100% `total` (`2,276/2,314` = `98.4%`, 0 `partial`), including `10/10` plain kernel modules and **100% of every proof and metatheory module in both kernels** (`Weaken`, `Subst`, `StepLemmas`, `Roles`, `Erase`, `Par`, `Complete`, `Preserve`, `Eval`, `Run`, `EraseThm`, `Meta`). Only the genuinely non-SCT checking SCC in `DHCore.Dep.Check` (and `DHCore.Dep.Force.accepts`) remains `unknown`. Note: Wave 17 (`17a91696fa`) upgrades totality to a 4-way `TotalityVerdict` and adds `totalityCheckPlugin`; re-running a 37-module totality audit (including `Scoped` and `Params`) on Wave 17 is a clean follow-up.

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

1. **Slice `8d-exists` (next):** First-class existential types (`TExists Kind Ty`, `EPack Ty Expr`, `EUnpack Expr Expr`, `CoExists`, `RCoExists`, `SPushRPack` with zero-step erasure) + `Core.Pack`/`Core.Unpack`/`ExistsTy` in `DepImport.hs` (targeting `Data.Exists.Dependent`).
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
- **Repros:** `DHCORE_GHC=<ghc> repros/check-repros.sh` prints `REPRODUCES` or `CHANGED` for each of the 40 repros (`39/40` `CHANGED` on Wave 17 `17a91696fa`).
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

On compiler `17a91696fa`, the 40-case diagnostic sweep reports 39 changed markers. Only `DepMatchApp` still reports its recorded marker (stock GHC issue #15450). Slice 8c removed the helper `sampleTag` and the proof workaround `substSelfShiftVarM`.

- **Export rule:** write `f (..)` for each exported function of a dependent module so importers can reduce it in types.
- **No-change rebuilds with `-fno-code`** recompile all modules ("[Missing bytecode]"); use `--make -O0 -dynamic-too -c` for fast incremental checks, and delete `_build/` after any compiler `hiVersion` bump.
- **`TyVarTrap`:** an out-of-scope function name in a type signature silently becomes a quantified type variable without a diagnostic. Import every function named in signatures; `scripts/check.sh` audits `_build/O2/DHCore/**/*.hi` with `--show-iface` (0 hits).
- **Dependent case on an application does not refine:** pass the result as a retained argument `r` with `r :~: f x` and match `r` by equations (`pushOf`, `pushROf`, `castRValNew` in `DHCore.Dep.Check`).
- **Stock GHC `#15450` (`repros/DepMatchApp.hs`):** under a GADT match fixing the head of a retained application, a dependent case on the head reports an empty case in impossible alternatives as non-exhaustive; match the head with one equation per constructor (`triangleApp`, `triangleCase`, `triangleCaseR` in `DHCore.Dep.Par`).
- **Promoted constructors sharing a type name** need a tick: `'Repl`.
- **Non-dependent callers** (tests, drivers) can call `foreach` functions, but their signatures cannot mention term values; wrap such calls as `synthTy` in `importer/DepMain.hs` does.
- **`NoListTuplePuns`:** `-XDependentTypes` does not imply `NoListTuplePuns`; modules writing list/tuple values in types include `{-# LANGUAGE NoListTuplePuns #-}` (and promoted empty list at a known kind uses `'[] @a`).
