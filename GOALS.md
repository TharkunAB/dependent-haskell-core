# Goals

This document tracks the goals of `dependent-haskell-core`, which ones are
satisfied, and which ones remain active or long-term.

The project follows the Lean4Lean model: build a small, independently verified
kernel for Dependent GHC's Core language, written in Dependent Haskell itself,
and check real compiled modules against that kernel.

## Satisfied goals

| Goal | Status | Evidence |
| --- | --- | --- |
| **Plain System F kernel** (`DHCore.*`) | Satisfied | Syntax, typing, substitution, evaluation, progress, preservation, decidable checker, and Core importer (`importer/Main.hs`). |
| **Dependent Core kernel** (`DHCore.Dep.*`, Pico / System DC) | Satisfied | Dependent functions (`DepFunTy`), `TermVarTy`, promoted constructors, retained matches, GADTs, nominal and representational coercions, roles, newtypes, casts, primitives, matchability, erased existentials, and open/closed type families. |
| **Type safety and erasure metatheory** | Satisfied | Machine-checked progress, preservation, coercion consistency (`DHCore.Dep.Complete`), and forward/converse type-erasure simulation (`DHCore.Dep.EraseThm`). |
| **100% compiler-checked kernel totality** | Satisfied | Every standalone value in all kernel modules is certified `total` by GHC (`./scripts/check-totality.hs`: 0 unknown, 0 partial, 0 assumed). |
| **Compile-time kernel verification** | Satisfied | `DHCore.Dep.Force.accepts` runs the kernel and forces its derivations inside GHC's type checker (`test/CompileTime.hs`, `test/FamilySelect.hs`), with 14 negative rejection controls. |
| **Proof suite at `-O0` and `-O2` with Core and STG lint** | Satisfied | `scripts/check.sh full` passes all proof tests at both optimization levels with `-dcore-lint -dstg-lint` and `0` `TyVarTrap` interface hits. |
| **Real-world self-hosting (Slice 8f)** | Satisfied | At `fdfc175`, all 90 runs of `scripts/import-selfhost.sh` passed across 65 modules, including `Roles` and both `Context` profiles. Of 4,198 binding occurrences, 2,613 checked, none failed and 1,585 were outside the subset. The kernel rejected all 2,127 injected mutations. |
| **Decoupled `.ohs` artifact, `CheckedEnv`, and multi-module linking** | Satisfied | Kernel module `DHCore.Dep.Env` defines `CheckedDefs` and `CheckedEnv` storing both verified types and verified bodies (opaque and transparent), with a proven closing theorem (`closeCheckedDefs`) into closed `HasType`. `dhcore-export --dep` emits hash-consed binary `.ohs` v3 files whose imports are pinned to the fingerprint of each upstream artifact; GHC-free `dhcore-check --dep` links and independently verifies multi-module `.ohs` closures without linking `-package ghc`. |
| **Call-by-need soundness and progress + MicroHs / Iota execution** | Satisfied (Phase 1) | `DHCore.Dep.EraseThm.CallByNeed` (`105/105` total) proves `RLet`-based call-by-need soundness against `ParR` and unconditional progress on `RTerm`. GHC-free `dhcore-comb` compiles verified single- and multi-module `.ohs` closures to MicroHs `.comb` `v8.4` (verified live on `eval.c`), JSON, and Barker Iota bit-code trees evaluated by a 1-rule reducer (`combinators.md`). |
| **Multi-frame lazy existential metatheory (Slice 8d)** | Satisfied | `DHCore.Dep.ScopedSelector.{OpenReflect,Release,Focus,MultiFocus,Transition}` generalize consistency and preservation to arbitrary `NoCoer` contexts and prove general open `BodyStep` reflection, universal non-outermost `Head` release, nested `ActiveFocus` cursor chains across all 17 evaluation contexts, unconditional multi-frame progress (`progressNested`, `progressMachine`), and complete single- and multi-step converse erasure simulation (`reflectMachineStep`, `reflectMachineSteps`), all 100% `total` (9 tests in `test/DepLexicalFocus.hs`). |
| **Typed System T fragment compiler (Slice 12a)** | Satisfied (kernel) | `DHCore.Dep.Hilbert.SystemTCompile{Syntax,Core,}` define the explicit two-layer System T fragment (`SystemTFragment` over `LogicalHasType` + `SystemTExtFragment` adding primitive-recursive `Nat` eliminators under `LogicalWfSig`), enforce wrapper acyclicity and strict recursive-call guards, prove fuel-free Tait operational normalization (`sysTNormalizes`) and strictly positive erased runtime adequacy (`RAdeq`), and lower verified programs through Scott, MicroHs, `{S, K}`, and Barker Iota (24 tests in `test/DepSystemTCompile.hs`, static checks in `test/DepStatic.hs`). |

## Active and near-term goals

- **Slice 9 — Broader GHC Core coverage:** Extend the kernel and importer to
  cover the remaining GHC Core forms recorded in `PLAN.md` (9b heterogeneous
  equality and kind coercions, 9c broader open/closed families, 9d kind
  polymorphism — including unspecialized kind-polymorphic `GHC.Exists`
  combinators — and scoped dictionary selectors, 9e broader unboxed/primitive
  contracts and sequential `IO` correspondence, and **9f linear Core and
  graded multiplicities** for `-XLinearTypes` composing with dependent,
  sized, and logical types). 9a (representational evidence) is done.
- **Cross-module incremental `.ohs` imports:** Extend `DepImport` so importing
  a previously exported upstream `.ohs` module binds directly into
  `CheckedEnv` (opaque `DefChecked` for proofs and transparent `DefTransparent`
  for type-level functions) instead of re-importing definitions from GHC `.hi`
  files. Done: each import is pinned to the fingerprint of the upstream
  artifact, so a stale or swapped upstream fails to link; and the exporter
  removes the `.hi` unfoldings of `--dep` modules, so the translator does not
  copy the body of an upstream binding without a slot; and the exporter stops
  if a `--dep` module exports an Id that its `.ohs` has no row for;
  `dhcore-import-dep --dep` checks a module against upstream artifacts in
  one run. Open: a source-table function in the reference component of a
  mutually recursive group or of a function that a declaration mentions
  stays an `OhsVerified` row, and a downstream module copies its body at
  each use. A transparent row (`OhsTransparent`) is a slot in its module
  and downstream.
- **Shrink the Core-to-DHCore translation gap:** Move more explicit evidence
  generation closer to GHC Core so less elaboration lives in the untrusted
  importer.

- **Slices 13 and 14 — a category with families and a topos for the logical
  fragment:** Give the logical fragment the structure of a category with
  families (weakenings and substitutions between contexts, with identity and
  composition; Slice 13b), and interpret it in assemblies over our own
  combinator term model, then in the realizability topos (Slice 14). The
  general category theory (slice categories, locally Cartesian closed
  categories, PCAs, applicative morphisms, assemblies) goes into the local
  library `dhcore-lib`, which can later move into dependent-math.

## Long-term goals: from type safety to logical soundness

Today the kernel proves **type safety and erasure**: well-typed programs do not
get stuck, closed coercions are consistent, and erasing types and coercions
preserves runtime behavior. That does **not** yet give **logical soundness**
(consistency of the type system as a logic), because `EFix` inhabits every type,
including `Void`.

Bridging type safety to logical soundness requires four additions, tracked as
**Slice 10** and **System DE integration** in `PLAN.md`:

1. **Termination modality and mode separation (`system-de`):** Separate
   **logical** (`%L`) and **programmatic** (`%P`) bindings. Exclude unrestricted `EFix`,
   incomplete matches, exceptions, `IO`, and unsafe casts from the logical
   fragment. Allow only structural or well-founded recursion in logical
   definitions, and prove that programmatic terms cannot enter logical
   positions (including erased arguments and logical equality witnesses).
2. **Strict positivity and guarded recursive newtypes:** Enforce strict
   positivity on logical datatypes in `WfSig` and forbid unguarded recursive
   newtypes in the logical fragment, preventing non-terminating terms built
   from negative recursion without `EFix`.
3. **Universe stratification in the logical fragment:** In `DHCore.Dep.Syntax`,
   `KType` is a kind. The kernel has no `Type :: Type` rule.
   `DHCore.Dep.Logical` uses two predicative levels for quantification.
   Preserve that restriction when extending the universe rules.
4. **Slice 10 — Normalization by Evaluation (NbE) and logical consistency:**
   - **Slice 10a-1 (satisfied — standalone over `DHCore.Dep.Syntax`):**
     `DHCore.Dep.Logical` (`Positivity`, `Typing`, `Skeleton`, `NbE`,
     `Consistency`) requires strict positivity and acyclic newtypes.
     The logical judgment uses two predicative levels (`L0` and `L1`).
     Its fixed-point rules cover structural recursion on natural numbers
     and data (`LTyFixNat`, `LTyFixNatR`, `LTyFixData`).
     The proofs establish an embedding into `HasType`
     (`logicalToHasType`), AVW17-aligned weak-head
     normalization (`logicalNormalize`, `logicalNormalizeRuntime`,
     `logicalNormalizeNeed`), canonical forms (`logicalCanonicalData`,
     `logicalCanonicalMatch`, `logicalCanonicalPrim`), reification
     (`reifyClosed`), and logical consistency (`logicalConsistent`,
     `logicalConsistentApp`), alongside unconstrained-`HasType` counterexamples
     for `EFix`, negative newtypes, and negative datatypes.
   - **Slice 10a-2 (satisfied — standalone sized types, `DHCore.Dep.Sized.*`):**
     Formalizes Agda/AVW17 sized inductive recursion and guarded coinduction as
     an orthogonal top-level sibling of `DHCore.Dep.Logical.*` and
     `DHCore.Dep.Linear.*`, following Abel (LMCS 2008, MiniAgda 2010, FICS
     2012), Abel–Pientka (ICFP 2013, JFP 2016), Abel–Vezzosi–Winterhalter
     (ICFP 2017, AVW17), and Agda issues `#1201`/`#1946`/`#2820`/`#3026`.
     Proves weak-head normalization, exact `RTerm` erasure and call-by-need
     termination, inductive and coinductive consistency (`sizedConsistent`,
     `sizedConsistentCoind`), coinductive stream prefix productivity, and
     necessity counterexamples for each weakened soundness wall.
   - **Slice 10b (satisfied — standalone `DHCore.Dep.SystemDE`):** Formalizes
     System DE (Liu & Weirich, ICFP 2023) `%L`/`%P` mode separation, Variant A
     `L0`/`L1` universe stratification, scoped equality reflection
     (`E_Reflect`), branching tree induction (`DTreeInd`), progress at both
     modes, erasure simulation, call-by-need adequacy, a fail-closed Variant A
     `-XLogicalTypes` signature checker (certified by cross-module `Refl`),
     flagship proofs (`mirrorSizeProof`, `reflectEqMirrorSize`,
     `addCommProof`), and five necessity counterexamples at 100% totality and
     0 non-positive datatypes.
   - **Slice 10c (first phase implemented):** The kernel tracks `%L` and
     `%P` modes. The importer accepts the first set of size operations.
     It still rejects `sizeSubCov#`, `sizeSubContra#` and `closeCo#`.
     See [Slice 10 in the plan](PLAN.md#slice-10-normalization-by-evaluation-and-logical-soundness).

Note on metatheoretic strength: by Gödel's second incompleteness theorem,
proving normalization and consistency for universe levels below `n` requires a
metatheory strictly stronger than level `n` (for example, `n + 1` universes, or
checking the logical-fragment metatheory in a universe-stratified prover).
