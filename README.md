# dependent-haskell-core

An independently verified type-checking kernel for Dependent GHC Core, written in Dependent Haskell (`-XDependentTypes`).

Following the [Lean4Lean](https://arxiv.org/abs/2403.14064) architecture, this project writes the typing specification, metatheory, and executable checker for GHC's dependent Core language inside Dependent Haskell itself ([TharkunAB/dependent-ghc](https://github.com/TharkunAB/dependent-ghc), branch `dependent-haskell`). Compiled Haskell modules are exported to standalone binary `.ohs` artifacts (`dhcore-export`) and verified independently by a GHC-free kernel executable (`dhcore-check`) that never links `-package ghc`.

Because GHC's built-in `-dcore-lint` trusts `UnivCo` coercions (such as `unsafeCoerce` and `PluginProv` coercions from type-checker plugins) and cached environment metadata, an independent kernel provides a small, auditable checking boundary for real compiled modules.

## Highlights

* **Machine-checked type safety, erasure, lazy existentials, and call-by-need soundness:** `DHCore.Dep.*` proves progress, preservation, closed and coercion-free open coercion consistency (`DHCore.Dep.Complete`), forward and converse type-erasure simulation (`DHCore.Dep.EraseThm`), complete multi-frame lazy existential progress and converse erasure across all 17 evaluation contexts (`DHCore.Dep.ScopedSelector.{OpenReflect,MultiFocus,Transition}`), call-by-need soundness and unconditional progress over shared `RLet` bindings (`DHCore.Dep.EraseThm.CallByNeed`), and closed module-environment soundness (`DHCore.Dep.Env.closeCheckedDefs`).
* **100% compiler-checked kernel totality:** `runhaskell -package-env=- scripts/check-totality.hs` (or `./scripts/check-totality.hs`) certifies all **5,121 / 5,121** standalone values across **116** kernel modules (`DHCore.*` and `DHCore.Dep.*`) as `total` under GHC's totality checker, with zero `unknown`, `partial`, or `assumed` entries.
* **Decoupled single- and multi-module `.ohs` verification without GHC:** `dhcore-export` translates simplified Dependent Core into hash-consed binary `.ohs` v3 files (analogous to Lean's `.olean` artifacts), supporting `--dep UPSTREAM.ohs` to link across modules using `.ohs` directly, with each import pinned to the fingerprint of the upstream artifact. `dhcore-check` verifies single- and multi-module `.ohs` closures, builds kernel `CheckedEnv` values storing verified types and bodies, and runs negative mutation tests without linking `-package ghc`. On `-O2` `DHCore.Dep.Indexed.Context`, `Context.ohs` is `904 KB`, export takes `5.89s`, and GHC-free checking takes `11.99s` at `511 MiB` peak RSS.
* **GHC-free execution via MicroHs combinators and Barker's Iota calculus:** `dhcore-comb` (`importer/DepComb.hs`) compiles independently verified `.ohs` closures (single- or multi-module) to Lennart Augustsson's standard MicroHs combinator set (`.comb` `v8.4` compatible with `eval.c`, plus structured JSON) and down to Chris Barker's single-combinator Iota calculus (`ι = λf. f S K`) with a minimal 1-rule evaluator, removing GHC's backend and RTS from the execution trust layer.
* **Real-world self-hosting:** `scripts/import-selfhost.sh` passes **107 / 107** runs across **81** distinct modules (`dependent-base`, `dependent-math`, `dependent-containers`, `dependent-transformers`, `dependent-mtl`, and 10 `DHCore.*` kernel modules), checking **2,058** bindings with **0** failures and rejecting **1,736** injected mutations.
* **Compile-time kernel execution:** `DHCore.Dep.Force.accepts` runs the checker inside GHC's type checker (`accepts sig e :~: True`) with negative compile-time controls.

## Formats and pipelines

The repository uses five formats connected by four CLI tools:

```text
                    dhcore-export (links -package ghc)
       .hs ───────────────────────────────────────────────────▶ .ohs
        ▲                                                      ▲  │  │
        │                                  dhcore-surface      │  │  │ dhcore-check
        │ dhcore-surface --emit-hs        (GHC-free, verified) │  │  │ (GHC-free)
        │ (GHC-free, differential         ┌────────────────────┘  │  ▼
        │  or native GHC codegen)         │  dhcore-surface       │ checked / bundled
        │                                 │  --from-ohs           │ .ohs
       .dhs ◀─────────────────────────────┴───────────────────────┘  │
                                                                     │ dhcore-comb
                                                                     │ (GHC-free)
                                                                     ▼
                                                          MicroHs .comb (v8.4)
                                                          and Barker Iota (ι)
```

* **`.hs`** — Dependent Haskell source compiled by Dependent GHC (`-XDependentTypes`).
* **`.dhs`** — Explicit-delimiter Surface Dependent Haskell source parsed inside the 100%-total kernel parser (`DHCore.Dep.Surface.Parse`). It uses explicit `{ ... ; ... }` blocks and `;`-separated top-level declarations, with no layout rule and no user-defined fixity.
* **`.ohs`** — Hash-consed binary Dependent Core IR artifact (`DHCoreHost.OHS`, format v7) with named declaration and binding tables and per-item ABI hashes.
* **`.comb`** — Lennart Augustsson's MicroHs combinator format (`v8.4`), executable by `eval.c`.
* **`ι`** — Chris Barker's single-combinator Iota calculus (`ι = λf. f S K`), emitted by `dhcore-comb` and `scripts/emit-iota.sh`.

| Tool | Inputs | Outputs | Links `-package ghc`? | Trust boundary |
| :--- | :--- | :--- | :--- | :--- |
| `dhcore-export` | `.hs` (+ optional `--dep UPSTREAM.ohs`) | `.ohs` | Yes | Untrusted translator from GHC Core |
| `dhcore-surface` | `.dhs` or standalone/bundled `.ohs` | verified `.ohs`, `.dhs` (`--from-ohs`), or `.hs` (`--emit-hs`) | No | In-kernel total parser and sound-by-construction elaborator; `--from-ohs` and `--emit-hs` are outside the kernel TCB |
| `dhcore-check` | `.ohs` (+ optional `--dep` / `-I` dirs) | checked or bundled `.ohs` | No | Independent kernel verifier (`WfSig` + `CheckedEnv`); ignores on-disk `ohsKernelChecked` flags |
| `dhcore-comb` | verified standalone/bundled `.ohs` | `.comb` (`v8.4`), JSON, or Barker Iota `ι` | No | Verified erasure and combinator compilation (`DHCore.Dep.Comb`) |

Two execution paths connect `.dhs` to runnable code:

1. **Verified GHC-free path:** `dhcore-surface` parses raw `.dhs` bytes in the kernel, builds checked derivations (`WfSig`, `CheckedDefs`, `HasType`), and writes a `.ohs` artifact. `dhcore-check` re-verifies it, and `dhcore-comb` compiles it to MicroHs `.comb` (`eval.c`) or Barker Iota `ι`.
2. **Native GHC and differential path:** `dhcore-surface --emit-hs` erases Core coercions and prints standalone `-XDependentTypes` Haskell for compilation with Dependent GHC. Assumed bindings (`assume f :: Ty;`) emit an `-- ASSUMED:` comment and an informative runtime `error` naming the binding, module, and type.
3. **Lossless `.ohs` inspection and round-trip:** `dhcore-surface --from-ohs` renders any standalone or bundled `.ohs` artifact back into valid `.dhs` text that re-elaborates through `dhcore-surface` and `dhcore-check` with zero failures.

```sh
# Render a standalone or bundled .ohs artifact to lossless .dhs text
_build/O2/dhcore-surface --from-ohs DepLinkTop.bundle.ohs -o DepLinkTop.dhs

# Re-parse in-kernel and re-verify as .ohs without GHC
_build/O2/dhcore-surface DepLinkTop.dhs -o DepLinkTop.rt.ohs
_build/O2/dhcore-check DepLinkTop.rt.ohs plain

# Emit standalone -XDependentTypes Haskell for native GHC compilation
_build/O2/dhcore-surface --emit-hs DepLinkTop.dhs --module DepLinkTop -o DepLinkTop.hs
```

## Architecture

```text
  .hs module ──▶ dhcore-export (links -package ghc; untrusted translator)
                       │
                       ▼
                 module.ohs   (hash-consed binary artifact: signature, types, bodies)
                       │
                       ▼
                 dhcore-check (no -package ghc; ignores advisory on-disk flags)
                       │  1. checks WfSig sig
                       │  2. replays every binding into kernel CheckedEnv
                       │  3. optionally runs GHC-free mutation rejection
                       ▼
           module.checked.ohs / forced kernel derivations
```

### The two kernels

1. **Dependent Core kernel (`src/DHCore/Dep/`):** Models the dependent Core language of Dependent GHC following **Pico** ([Eisenberg 2016](https://arxiv.org/abs/1610.07978), Chapter 5) and **System DC** ([Weirich et al. 2017](https://doi.org/10.1145/3110275)) in one de Bruijn namespace for type, term, and coercion variables.
   * **Syntax and judgments (`Syntax`, `Typing`, `Step`):** general kinds (`KType`, `KTy Ty`, `KFun`), curried datatype applications (`TCon`/`TApp`), higher-kinded type casts (`TCast`), retained functions (`TPi` / `ELamR`) and retained matches (`ECaseR`), promoted constructors (`TPro`), expressions in types (`TTm`), nominal and representational coercions (`CoHas`, `RCoHas`), roles and newtypes (`Roles`), matchability, algebraic primitive literals (`Prim`), open and closed type families, and erased existentials.
   * **Metatheory (`Complete`, `Par`, `Erase`, `EraseThm`, `Weaken`, `Subst`, `Preserve`, `Eval`):** two-polarity parallel rewriting (`ParNom`/`ParRep`) with fuel-free confluence, role-independent coercion erasure with the `UNom` barrier, closed coercion consistency (`closedCon`, `absurdClosed`), preservation, progress, and forward/converse type-erasure simulation.
   * **Checker and module environments (`Check`, `Env`, `Force`):** `DHCore.Dep.Check` builds explicit derivations from verified premises. `DHCore.Dep.Env` defines `CheckedDefs` and `CheckedEnv` storing both verified types and verified bodies (`DefAssumed`, opaque `DefChecked`, and transparent `DefTransparent` with body equalities), with a proved closing theorem (`closeCheckedDefs`) back into closed `HasType`. `DHCore.Dep.Force` forces derivations strictly (`wfSigSize`, `derivSize`, `rcoSize`) and provides compile-time `accepts`.
2. **Plain System F + datatypes kernel (`src/DHCore/`):** A compact 10-module kernel covering System F with algebraic datatypes, `case`, `let`, `fix`, `WfSig`, sound-and-complete type synthesis (`synth`), call-by-name evaluation, progress, preservation, and a standalone Core importer (`importer/Main.hs`).

### Importer and `.ohs` tools (`importer/`)

* `dhcore-export` (`importer/DepExport.hs`): compiles a module with the GHC API, translates simplified Dependent Core via `DHCore.DepImport` (including type-class dictionaries, `$W` wrappers, source-table `T:f` equations, mutually recursive groups, and `--dep UPSTREAM.ohs` cross-module references), and writes a binary `.ohs` artifact (`DHCoreHost.OHS`).
* `dhcore-check` (`importer/DepCheck.hs`): links only `DHCore.Dep.*` and GHC-free host modules (`DHCoreHost.OHS`, `DHCoreHost.Link`, `DHCoreHost.CheckedEnv`, `DHCoreHost.Mutate`). It never trusts the advisory `ohsKernelChecked` header bit on disk; it independently checks `WfSig` and every upstream `--dep` and target binding from scratch, reports assumed dependencies (`--show-assumptions`), runs mutation checks (`plain`, `mutate`, or `both`), inspects artifacts (`--inspect`), and writes checked `.ohs` files (`--write-checked`).
* `dhcore-surface` (`importer/DepSurfaceEmit.hs`): GHC-free Surface Dependent Haskell CLI (`DHCoreHost.Surface`, `DHCoreHost.SurfaceDhs`, `DHCoreHost.SurfaceHs`). Parses `.dhs` bytes inside the 100%-total kernel parser (`DHCore.Dep.Surface.Parse`), elaborates verified `.ohs` artifacts, renders standalone or bundled `.ohs` files back to lossless `.dhs` (`--from-ohs`), and prints standalone `-XDependentTypes` Haskell (`--emit-hs`).
* `dhcore-comb` (`importer/DepComb.hs`): GHC-free combinator compiler and evaluator over verified `.ohs` closures (`DHCoreHost.Combinators`, `DHCoreHost.Iota`). Emits MicroHs `.comb` (`v8.4`), structured JSON, Barker Iota prefix bit-code (`0`/`1`), s-expressions, and differential `evalRTerm` / `evalComb` / 1-rule `evalIota` verification.
* `dhcore-import-dep` (`importer/DepMain.hs`, `scripts/import-dep.sh`): combined single-process export and check driver for quick iteration. With `--dep UPSTREAM.ohs`, it checks the module against verified upstream artifacts, as `dhcore-export --dep` followed by `dhcore-check --dep` does.

## Quick start

Set `DHCORE_GHC` to the `ghc` binary from [TharkunAB/dependent-ghc](https://github.com/TharkunAB/dependent-ghc) (`dependent-haskell` branch). By default `scripts/ghc.sh` expects [TharkunAB/dependent-libraries](https://github.com/TharkunAB/dependent-libraries) next to this checkout (override with `DEPENDENT_BASE`, `DEPENDENT_MATH`, and `DEPENDENT_TRANSFORMERS`, or use an installed package database via `DHCORE_PACKAGE_DB`).

```sh
# Full verification gate: -O0 and -O2 builds (-dcore-lint -dstg-lint),
# kernel proof tests, compile-time checks, negative controls, self-hosting, and .ohs roundtrip
scripts/check.sh full

# Fast -O0 iteration suite
scripts/check.sh fast

# Certify 100% totality across all 116 kernel modules
./scripts/check-totality.hs

# Check a single Dependent Haskell module with mutation controls
scripts/import-dep.sh importer/examples/DepTag.hs 0 1

# Run the 107-run self-hosting suite
scripts/import-selfhost.sh
```

Running the decoupled `.ohs` pipeline directly (after building with `scripts/check.sh`):

```sh
LIBDIR="$("$DHCORE_GHC" --print-libdir)"

# 1. Export simplified Dependent Core to a binary .ohs artifact (uses GHC API)
_build/O2/dhcore-export "$LIBDIR" _build/out 2 importer/examples/DepTag.hs DepTag.ohs

# 2. Verify .ohs and injected mutations without linking -package ghc
_build/O2/dhcore-check --show-assumptions --write-checked DepTag.checked.ohs DepTag.ohs both

# 3. Inspect a raw or checked .ohs artifact
_build/O2/dhcore-check --inspect DepTag.checked.ohs
```

Using an installed Cabal package database (with `dependent-base`, `dependent-math` exporting `maybeSucc (..)` from `Data.List.Thinning.Dependent`, and `dependent-transformers`):

```sh
export DHCORE_PACKAGE_DB=/path/to/cabal/packagedb/compiler-directory
export DHCORE_BUILD_DIR="$PWD/_build/packaged"
scripts/check.sh fast
```

Example output on a dependent Core module (`DepTag.hs`):

```text
$ scripts/import-dep.sh importer/examples/DepTag.hs 0
=== DepTag.hs at -O0 (second kernel) ===
signature: 3 datatypes, well formed
OK   tag :: (foreach (T0). (T1 #0))
OK   tagSucc :: (foreach (T0). (T1 ('C0_1 #0)))
...
OK   deep :: (foreach (T0). (T1 #0))
OK   deepTwo :: (T1 ('C0_1 ('C0_1 ('C0_0))))
10 checked, 0 failed, 0 outside the subset
=== DepTag.hs at -O0 (second kernel), changed bindings ===
7 changed bindings rejected, 0 accepted, 3 not changed
```

## Scope and current limitations

1. **Full `HasType` proves type safety; standalone logical soundness lives in `DHCore.Dep.Logical`.**
   The full kernel (`HasType`) proves type safety (progress, preservation, coercion consistency) and erasure simulation, not logical consistency (`Void` is inhabited via `EFix`, negative datatypes, and negative recursive newtypes). The standalone `EFix`-free fragment in `DHCore.Dep.Logical` (Slice 10a-1, described below) proves normalization and logical consistency over unchanged `DHCore.Dep.Syntax`. Completing full logical soundness for GHC Core requires the remaining Slice 10 stages tracked in [GOALS.md](GOALS.md) and [PLAN.md](PLAN.md):
   * *Termination modality and mode separation* (connecting to [System DE](https://doi.org/10.1145/3607852)): exclude `EFix`, partial matches, exceptions, `IO`, and unsafe casts from the logical fragment (`%L`), and prevent programmatic (`%P`) terms from entering logical positions.
   * *Strict positivity and guarded recursive newtypes:* forbid negative datatypes and unguarded recursive newtypes in the logical fragment.
   * *Universe stratification:* replace `Type :: Type` in the logical fragment with stratified universes (`Type 0 : Type 1 : ...`), because an impredicative self-typed universe admits Hurkens' paradox even without `EFix` or negative datatypes.
   * *Normalization to consistency:* prove Normalization by Evaluation (or a semantic logical-relations model) for the logical fragment so progress and canonical forms yield uninhabitedness of `Void`, within Gödel's second incompleteness bound on metatheory universe strength.

2. **Trusted Computing Base (TCB) boundaries.**
   * *Host compiler and totality checker:* Haskell is lazy and partial, so a derivation is evidence only as a total value. GHC's totality checker certifies all 5,121/5,121 standalone kernel values as `total` and tests force returned derivations (`DHCore.Dep.Force`), but trust still rests on Dependent GHC's type checker, totality checker, and runtime evaluation.
   * *Untrusted importer (`dhcore-export` / `DHCore.DepImport`):* translation from GHC Core to `.ohs` is outside the kernel TCB. A translation bug cannot make `dhcore-check` accept an ill-typed `.ohs` term, but equivalence between GHC Core and the emitted `.ohs` IR is not yet mechanically proved.
   * *Signature well-formedness:* `HasType` assumes `WfSig sig`; every checker entry point validates `WfSig sig` first (Note `[Well-formed signatures]` in `DHCore.Typing`).

3. **Explicit importer projection boundaries.**
   `DHCore.DepImport` checks a strict subset of GHC Core with four explicit boundaries (see [NOTES.md](NOTES.md)):
   * *Linearity vs. matchability:* linearity multiplicities are projected away while arrow matchability is preserved.
   * *Newtype `DEFAULT` cases:* a `DEFAULT`-only newtype `case` translates to call-by-name `ELet`, dropping strict evaluation on bottoming scrutinees.
   * *Explicit assumptions:* skipped top-level bindings whose types translate cleanly enter the module telescope as `DefAssumed` (`assumed :: ...`); `--show-assumptions` reports every assumed dependency and GHC's effective Safe Haskell mode.
   * *No `UnivCo` escape hatch:* the kernel has no `UnivCo` rule, so non-phantom `UnivCo` coercions — including `unsafeCoerce` and `PluginProv` coercions from type-checker plugins — are rejected even when GHC accepts them under `-dcore-lint`.

4. **Multi-module `.ohs` linking and self-hosting scale.**
   `dhcore-export --dep` and GHC-free `dhcore-check --dep` now link and independently verify multi-module `.ohs` closures (including signature merging, structural twin separation, fingerprint-pinned imports, and cross-module `OhsTransparent` unfolding in synthetic tests). The exporter writes source-table functions as `OhsTransparent` rows, and a downstream module refers to their slots; a source-table function in the reference component of a mutually recursive group or of a function that a declaration mentions stays an `OhsVerified` row, and a downstream module copies its body where it unfolds it. Whole-package DAG builds over `dependent-base` and larger libraries are not yet automated end-to-end.

5. **Remaining Core coverage and operational semantics.**
   * Remaining GHC Core forms in Slice 9 (broader representational evidence, heterogeneous kind coercions, broader open/closed families, kind polymorphism — including unspecialized kind-polymorphic `GHC.Exists` combinators — scoped dictionary selectors, and broader unboxed/primitive and `IO` contracts) remain open in [PLAN.md](PLAN.md).
   * `DHCore.Dep.EraseThm.CallByNeed` proves call-by-need soundness and unconditional progress over shared `RLet` bindings, while full call-by-need completeness (converse termination via `ParR` confluence and standardization) and verified bracket abstraction remain open in [combinators.md](combinators.md).

## Logical soundness (`DHCore.Dep.Logical`)

`DHCore.Dep.Logical` proves normalization, canonical forms, and logical consistency for a standalone `EFix`-free fragment of `DHCore.Dep.Syntax`, with zero edits to the core kernel or importer. It is **not** derived from the System DE Coq mechanization; it is an original mechanization over this Pico and System DR kernel using the AVW17 type-shape and logical-relations NbE method.

Slice 10 is split into three explicit stages:

* **Slice 10a-1 (`DHCore.Dep.Logical`):** the non-recursive core of current `DHCore.Dep.Syntax`, with strict positivity, acyclic newtypes, `EFix`-freedom, and invisible two-level predicative stratification (`L0`/`L1`).
* **Slice 10a-2 (separate development under `DHCore.Dep.Sized`):** standalone Agda/AVW17 sized inductive and coinductive types with guarded recursion and corecursion (orthogonal sibling of `DHCore.Dep.Logical` and `DHCore.Dep.Linear`).
* **Slice 10b (future integration):** wiring GHC Core's `%L`/`%P` termination modality and `GHC.Size` primitives once GHC's `logical-types` / `system-de` and `sized-types` branches land.

The invisible predicative stratification (`L0`/`L1`, generalizing to inferred finite levels) also matches the planned design for GHC's `logical-types` branch: it closes `Type :: Type` (Hurkens 1995) strictly inside logical code (`%L`) while leaving `Type :: Type` and ordinary Haskell syntax unchanged in programmatic (`%P`) code.

**Key definitions in `DHCore.Dep.Logical`:**

* **`LogicalSig`:** proves that every algebraic datatype in a signature is strictly positive, every newtype is acyclic, and no type families or impredicative existential slots appear.
* **`LogicalWfSig`:** bundles a kernel well-formed signature (`WfSig`), a `LogicalSig` proof, and the inferred least sound role table (`LeastRoles`).
* **`Level` (`L0` / `L1`):** stratifies logical types into small types (`L0`) and predicative Rank-1 polymorphism over small types (`L1`) to avoid `Type :: Type`.
* **`LogicalHasType`:** proves that a term is well typed in the `EFix`-free, stratified logical fragment over unchanged `DHCore.Dep.Syntax`.
* **`logicalToHasType`:** embeds every `LogicalHasType` derivation directly into the full kernel typing judgment `HasType`.
* **`logicalNormalize`, `logicalNormalizeRuntime`, `logicalNormalizeNeed`:** prove that every closed logical term terminates under typed small-step evaluation, erased call-by-name evaluation, and erased call-by-need evaluation.
* **`logicalConsistent`, `logicalConsistentApp`:** prove that no closed logical term inhabits an empty algebraic datatype (`MkDecl ks []`).
* **`efixInhabitsVoid`, `negNewtypeInhabitsVoid`, `negDataInhabitsVoid`:** construct closed `HasType` terms of type `Void` in the unconstrained kernel to show that `EFix`-freedom, acyclic newtypes, and strict positivity are each necessary.

## Academic foundations and prior art

* **Pico / Dependent Haskell Core:** Richard A. Eisenberg, [*Dependent Types in Haskell: Theory and Practice*](https://arxiv.org/abs/1610.07978) (PhD thesis, University of Pennsylvania, 2016). Chapter 5 defines Pico and the coercion-consistency proof structure followed by `DHCore.Dep.*`.
* **System DC and type erasure:** Stephanie Weirich, Antoine Voizard, Pedro Henrique Azevedo de Amorim, and Richard A. Eisenberg, [*A Specification for Dependent Types in Haskell*](https://doi.org/10.1145/3110275) (ICFP 2017; [Coq mechanization](https://github.com/sweirich/corespec)). Defines System DC and its type-erasure theorems (`DHCore.Dep.EraseThm`).
* **System DR and dependent roles:** Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A. Eisenberg, [*A Role for Dependent Types in Haskell*](https://doi.org/10.1145/3341705) (ICFP 2019). Defines nominal/representational role separation for dependent types (`DHCore.Dep.Roles`, `DHCore.Dep.Logical.Skeleton`).
* **AVW17 sized-type NbE:** Andreas Abel, Andrea Vezzosi, and Théo Winterhalter, [*Normalization by Evaluation for Sized Dependent Types*](https://doi.org/10.1145/3110277) (ICFP 2017). Defines the type-shape erasure and logical-relations NbE method used in `DHCore.Dep.Logical.{Skeleton,NbE}`.
* **System DE and logical equality reflection:** Yiyun Liu and Stephanie Weirich, [*Dependently-Typed Programming with Logical Equality Reflection*](https://doi.org/10.1145/3607852) (ICFP 2023; [Coq mechanization](https://github.com/yiyunliu/LogicProgram)). Defines the `%L`/`%P` logical/programmatic termination modality targeted for future Slice 10b integration.
* **Hurkens' paradox:** Antonius J. C. Hurkens, [*A Simplification of Girard's Paradox*](https://doi.org/10.1007/BFb0014058) (TLCA 1995). Shows why `Type :: Type` is logically inconsistent without predicative stratification (`DHCore.Dep.Logical.Typing`).
* **Lean4Lean:** Mario Carneiro, [*Lean4Lean: Verifying a Typechecker for Lean, in Lean*](https://arxiv.org/abs/2403.14064) (2024; [GitHub](https://github.com/digama0/lean4lean)). Inspires writing a self-hosted kernel and decoupled binary artifact checker (`.olean` / `.ohs`) in the language itself.
* **MetaCoq:** Matthieu Sozeau, Simon Boulier, Yannick Forster, Nicolas Tabareau, and Théo Winterhalter, [*Coq Coq Correct! Verification of Type Checking and Erasure for Coq, in Coq*](https://doi.org/10.1145/3371076) (POPL 2020; [project site](https://metacoq.github.io/)). Verified type checking and erasure for a proof-assistant kernel.
* **Call-by-need lambda calculus:** Zena M. Ariola and Matthias Felleisen, [*The Call-by-Need Lambda Calculus*](https://doi.org/10.1017/S0956796897002724) (JFP 1997); John Maraist, Martin Odersky, and Philip Wadler, [*The Call-by-Need Lambda Calculus*](https://doi.org/10.1017/S0956796898003037) (JFP 1998); John Launchbury (POPL 1993); Joachim Breitner ([JFP 2018](https://doi.org/10.1017/S0956796817000144)). Basis for `DHCore.Dep.EraseThm.CallByNeed`.
* **Combinators, MicroHs, and Iota:** D. A. Turner ([SPE 1979](https://doi.org/10.1002/spe.4380090105)), Lennart Augustsson's [MicroHs](https://github.com/augustss/MicroHs), Jeroen Fokker ([FAC 1992](https://doi.org/10.1007/BF03180572)), Chris Barker's *Iota and Jot* (2001), and John Tromp's *Binary Lambda Calculus and Combinatory Logic* ([2008](https://doi.org/10.1142/9789812770837_0014)). See [combinators.md](combinators.md) for the full bibliography.
* **GHC Proposal #378:** Richard A. Eisenberg et al., [*Dependent Type Design Principles*](https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html). Separates dependent types in Haskell from whole-program termination.
* **PLFA:** Philip Wadler, Wen Kokke, and Jeremy G. Siek, [*Programming Language Foundations in Agda*](https://plfa.github.io/). Influences the de Bruijn encoding, intrinsic typing, and decision-procedure style used throughout the kernels.

## Documentation map

* [GOALS.md](GOALS.md) — satisfied, active, and long-term goals (including the path from type safety to logical soundness).
* [PLAN.md](PLAN.md) — slice-by-slice specification, checkpoints, and remaining proof obligations.
* [combinators.md](combinators.md) — call-by-need adequacy, multi-module `.ohs` linking, MicroHs combinators, Barker's Iota calculus, and full references.
* [NOTES.md](NOTES.md) — detailed design notes, projection boundaries, and every deviation from Eisenberg's thesis.
* [HANDOFF.md](HANDOFF.md) — operational status, recent verification runs, and developer notes.
* [repros/](repros/) — standalone compiler reproducers discovered while developing the kernel.
