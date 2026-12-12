# dependent-haskell-core

An independently verified type-checking kernel for Dependent GHC Core, written in Dependent Haskell (`-XDependentTypes`).

Following the [Lean4Lean](https://arxiv.org/abs/2403.14064) architecture, this project writes the typing specification, metatheory, and executable checker for GHC's dependent Core language inside Dependent Haskell itself ([TharkunAB/dependent-ghc](https://github.com/TharkunAB/dependent-ghc), branch `dependent-haskell`). `dhcore-export` translates compiled Haskell modules into standalone binary `.ohs` artifacts. A GHC-free kernel executable (`dhcore-check`) then verifies those artifacts without linking `-package ghc`.

GHC's built-in `-dcore-lint` trusts `UnivCo` coercions (such as `unsafeCoerce` and `PluginProv` coercions from type-checker plugins) and cached environment metadata. An independent kernel provides a small, auditable checking boundary for real compiled modules.

## Highlights

* **Machine-checked type safety, full coercions, erasure, lazy existentials, and call-by-need adequacy:** `DHCore.Dep.*` proves progress, preservation, closed and coercion-free open coercion consistency (`DHCore.Dep.Complete`), heterogeneous kind coercions and binder congruences (`KCo`, `CoAllD`, `RCoAllD`, `CoLam`..`CoAbsurd`), forward and converse type-erasure simulation (`DHCore.Dep.EraseThm`), multi-frame lazy existential progress and converse erasure across all 17 evaluation contexts (`DHCore.Dep.ScopedSelector`), two-way call-by-need soundness and completeness (`DHCore.Dep.EraseThm.CallByNeed.Adequacy`), and closed module-environment soundness (`DHCore.Dep.Env.closeCheckedDefs`).
* **Compiler-checked totality and kernel tests.** At commit `6073297`, the strict audit certified **22,036/22,036** standalone values in **410** kernel and local-library modules, including **13,662** source-named bindings. It found zero unknown, partial or assumed verdicts and counted 405 dictionary entries separately. All **1,251** kernel tests passed at both `-O0` and `-O2` with Core and STG lint. The interface audit found zero TyVarTrap hits.
* **Standalone logical soundness and graded linearity:** `DHCore.Dep.Logical` (Slice 10a-1) proves normalization and logical consistency for an `EFix`-free predicative fragment. `DHCore.Dep.Linear` (Slice 9f) carries intrinsic multiplicities (`TMultiplicity`, `TMultOne`, `TMultMany`, `TMultMul`), directed non-symmetric `SubMultCo`/`ESubMult`, `CORE.md` §3.1/§3.2 `LetIndexOk`, monomorphic CBN and call-by-need single-use preservation (`Usage`, `Preserve`, `CallByNeed`), and full polymorphic `HasType`-layered usage checking (`TypedUsage`, wired to `--check-linear`).
* **Decoupled single- and multi-module `.ohs` verification without GHC:** `dhcore-export` writes hash-consed binary `.ohs` artifacts with named declaration and binding tables and per-item ABI hashes. `dhcore-check` verifies standalone and multi-module closures (`--dep` or `-I` / `-i` discovery, optional `--check-linear`), produces tree-shaken standalone bundles (`--bundle` with `--entry`), builds kernel `CheckedEnv` values, and rejects injected typing and linearity mutations without linking `-package ghc`. `dhcore-surface` adds an in-kernel total `.dhs` parser, lossless `.ohs` to `.dhs` round-trip (`--from-ohs`), and standalone Haskell emission (`--emit-hs`).
* **GHC-free execution via MicroHs, Tromp BLC, the `ζ / κ / ρ / ι` combinator square, and proof-carrying superoptimization:** `dhcore-comb` compiles verified `.ohs` closures to Lennart Augustsson's MicroHs `.comb` (`v8.4`, compatible with `eval.c`), John Tromp's Binary Lambda Calculus (`--cert=blc`, `--cert=blc-opt`), and four substructural one-point bases (`ζ`, `κ`, Rosser `ρ`, and default Barker `ι`), removing GHC's backend and RTS from the execution trust layer. Passing `--superopt` runs contextual, proof-carrying Dependent Core superoptimization (`DHCore.Dep.Superopt`: `Apart`-refuted GADT branch pruning, phantom-index rebox elimination, retained-match coercion stripping, and kernel-verified CSE hoisting). Compiling the unmodified flat DAG LF checker (`DHCore.Dep.Hilbert.LFDagSyntax.checkLFDag`) through `--verified` produces a `1,992`-byte self-evaluating `checkLFDag.blc` (`1,205` bytes with `--verified --superopt`, `769` bytes host-shared with `--superopt`; `2,188` -> `1,346` bytes with bit decoding in `checkLFDagBits.blc`) that runs live in `evalBLC` and external MicroHs `eval.c` on real exported `.lfdag` certificates (`DepTag.isZero`, `86` nodes, `4,049` bits) and rejects tampered certificates.
* **Real-world self-hosting:** `scripts/import-selfhost.sh` passes **90** runs across **65** distinct modules (`dependent-base`, `dependent-math`, `dependent-containers`, `dependent-transformers`, `dependent-mtl`, and 10 `DHCore.*` kernel modules) against the default sibling `dependent-libraries` checkout, checking **2,330** bindings with **0** failures and rejecting **1,899** injected mutations.
* **Compile-time kernel execution:** `DHCore.Dep.Force.accepts` runs the checker inside GHC's type checker (`accepts sig e :~: True`) with negative compile-time controls (`test/CompileTime.hs`).

## Formats and pipelines

The repository connects six formats through four CLI tools:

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
                                                                     │ dhcore-comb --cert=...
                                                                     │ (GHC-free)
                                                                     ▼
                                                          MicroHs .comb (v8.4),
                                                          Tromp BLC / BLC-opt,
                                                          and one-point ζ / κ / ρ / ι
```

* **`.hs`** — Dependent Haskell source compiled by Dependent GHC (`-XDependentTypes`).
* **`.dhs`** — Explicit-delimiter Surface Dependent Haskell source parsed inside the 100%-total kernel parser (`DHCore.Dep.Surface.Parse`). It uses explicit `{ ... ; ... }` blocks and `;`-separated top-level declarations, with no layout rule and no user-defined fixity.
* **`.ohs`** — Hash-consed binary Dependent Core IR artifact (see `ohsVersion` in `DHCoreHost.OHS`) with named declaration and binding tables, per-item ABI hashes, and optional tree-shaken bundles.
* **`.comb`** — Lennart Augustsson's MicroHs combinator format (`v8.4`), executable by `eval.c`.
* **`BLC`** — John Tromp's Binary Lambda Calculus prefix bit stream (`DHCore.Dep.Comb.BLC`, `DHCoreHost.BLC`), using Tromp's 25-bit `Y_Tromp` fixed-point combinator.
* **`ζ / κ / ρ / ι`** — Pure-$\beta$ one-point combinator bit codes for linear `BCI` (`ζ`), affine `BCK` (`κ`), relevant `BCIW` / `{I, J}` (Rosser `ρ`), and unrestricted `BCIWK` / `{S, K}` (default Barker `ι`), emitted by `dhcore-comb` and `scripts/emit-iota.sh`.

| Tool | Inputs | Outputs | Links `-package ghc`? | Trust boundary |
| :--- | :--- | :--- | :--- | :--- |
| `dhcore-export` | `.hs` (+ optional `--dep UPSTREAM.ohs` / `-I` dirs / `-package-db` / `-package`) | `.ohs` | Yes | Untrusted translator from GHC Core |
| `dhcore-surface` | `.dhs` or standalone/bundled `.ohs` | verified `.ohs`, `.dhs` (`--from-ohs`), or `.hs` (`--emit-hs`) | No | In-kernel total parser and sound-by-construction elaborator; `--from-ohs` and `--emit-hs` are outside the kernel TCB |
| `dhcore-check` | `.ohs` (+ optional `--dep` / `-I` / `-i` dirs / `--check-linear`) | checked or bundled `.ohs` | No | Independent kernel verifier (`WfSig` + `CheckedEnv` + optional `TypedUsageOk`); ignores on-disk `ohsKernelChecked` flags |
| `dhcore-comb` | verified standalone/bundled `.ohs` (+ `--dep` / `-I` / `-i`) | `.comb` (`v8.4`), JSON, `BLC` / `BLC-opt`, or one-point `ζ` / `κ` / `ρ` / `ι` | No | Verified erasure, combinator compilation (`DHCore.Dep.Comb.*`), and certificate checks (`DHCore.Dep.Hilbert.*`) |

Three execution paths connect `.dhs` and `.ohs` artifacts to runnable code:

1. **Verified GHC-free path:** `dhcore-surface` parses raw `.dhs` bytes in the kernel, builds checked derivations (`WfSig`, `CheckedDefs`, `HasType`), and writes a `.ohs` artifact. `dhcore-check` re-verifies it, and `dhcore-comb` compiles it to MicroHs `.comb` (`eval.c`), Tromp `BLC`, or one-point `ζ` / `κ` / `ρ` / `ι`.
2. **Native GHC and differential path:** `dhcore-surface --emit-hs` erases Core coercions and prints standalone `-XDependentTypes` Haskell for compilation with Dependent GHC. Assumed bindings (`assume f :: Ty;`) emit an `-- ASSUMED:` comment and a runtime `error` naming the binding, module, and type.
3. **Lossless `.ohs` inspection and round-trip:** `dhcore-surface --from-ohs` renders any standalone or bundled `.ohs` artifact back into valid `.dhs` text that re-elaborates through `dhcore-surface` and `dhcore-check` with zero failures.

```sh
# Render a standalone or bundled .ohs artifact to lossless .dhs text
_build/dhcore-surface --from-ohs DepLinkTop.bundle.ohs -o DepLinkTop.dhs

# Re-parse in-kernel and re-verify as .ohs without GHC
_build/dhcore-surface DepLinkTop.dhs -o DepLinkTop.rt.ohs
_build/dhcore-check DepLinkTop.rt.ohs plain

# Emit standalone -XDependentTypes Haskell for native GHC compilation
_build/dhcore-surface --emit-hs DepLinkTop.dhs --module DepLinkTop -o DepLinkTop.hs
```

### Family captures in `.dhs`

The binders in a family equation name the `_` captures from left to right,
including captures inside constructor patterns. For example, the
[FamilyFirst example](examples/surface/FamilyFirst.dhs) checks that
`First Bool Nat` reduces to `Bool` with this equation.

```text
forall (left :: Type) (right :: Type). First _ _ = left;
```

In earlier releases, the last binder named the first capture. To migrate
an older `.dhs` rule, list its binders in capture order and keep the RHS
names. Also list the capture arguments of each `family F i { captures }
{ lhs }` coercion in that order. Keep the LHS arguments in source order.
Re-export old binary `.ohs` artifacts with the tools for the current reader.

A promoted data constructor in a pattern uses a quote, for example
`('BLit 'True)` or `('BAnd _ _)`. Its datatype must have no parameters.
The constructor must have only ordinary promotable fields.

## Substructural combinator and certificate square

`DHCore.Dep.Hilbert.*` and `DHCore.Dep.Comb.*` organize combinator lowering along the four substructural corners defined by weakening (`K`) and contraction (`W`). Each corner has a single-combinator (one-point) basis whose derived combinators reduce in pure $\beta$-reduction without $\eta$ (`DHCore.Dep.Hilbert.LinearBasis`):

```text
               no weakening (no K)              weakening (+K)
no dup (no W)   ζ  (BCI,        = 1)  ───────▶   κ  (BCK,         ≤ 1)
                      │                                │
                      ▼                                ▼
dup (+W)        ρ  (BCIW / IJ,  ≥ 1)  ───────▶   ι  (BCIWK / SK,  ≥ 0)
```

* **`ζ` (`λf. f C B I` = `BCI`, variable use `= 1`):** linear corner (exchange only). Every `ζ` tree accepted by Hindley's Condensed Detachment type inference carries a linear proof and is strongly normalizing.
* **`κ` (`λf. f K* B C` = `BCK`, variable use `≤ 1`):** affine corner (exchange + weakening). Every typable `κ` tree carries an affine proof and is strongly normalizing.
* **Rosser `ρ` (`λf. f J I I` = `BCIW` / `{I, J}`, variable use `≥ 1`):** relevant corner (exchange + contraction, zero `K` weakening). It matches Church's Turing-complete $\lambda I$-calculus and compiles `Y_Tromp` directly without weakening.
* **Barker `ι` (`λf. f S K` = `BCIWK` / `{S, K}`, variable use `≥ 0`, default):** unrestricted universal corner with a minimal 1-rule evaluator. Unlike `ζ` and `κ`, self-application `ι ι` has no simple type (`iotaIotaUntypable`).

`dhcore-comb` selects the certificate backend with `--cert=...`. Barker `ι` (`--cert=iota`) is the default. The substructural modes `zeta`, `kappa`, and `rho` fail closed on any term outside their resource fragment (for example, `zeta` and `kappa` reject duplication and `Y_Tromp`, and `rho` rejects unused binders that require `K`).

| `--cert` value | Synonyms | Target | Current scope |
| :--- | :--- | :--- | :--- |
| `iota` (default) | `bciwk`, `sk` | Barker `ι` (`BCIWK` / `{S, K}`) + MicroHs `.comb` | Lowers verified `.ohs` closures; universal 1-combinator basis and 1-rule evaluator |
| `blc` | — | Tromp BLC (25-bit `Y_Tromp`) | Lowers verified `.ohs` closures; direct de Bruijn bit stream with proved round-trip and call-by-need `evalBLC` |
| `blc-opt` | — | Optimized Tromp BLC | Lowers verified `.ohs` closures; proved-sound dead/linear contraction (`optLamIter`) and duplicate hoisting (`hoistDup`) |
| `zeta` | `bci` | Linear one-point `ζ = λf. f C B I` (`= 1`) | Lowers verified `.ohs` closures through verified `SubstructuralSyntax`; fails closed outside linear `= 1` |
| `kappa` | `bck` | Affine one-point `κ = λf. f K* B C` (`≤ 1`) | Lowers verified `.ohs` closures through verified `SubstructuralSyntax`; fails closed outside affine `≤ 1` |
| `rho` | `rosser`, `bciw`, `ij` | Rosser one-point `ρ = λf. f J I I` (`≥ 1`) | Lowers verified `.ohs` closures through verified `SubstructuralSyntax`; fails closed on `K` weakening; accepts relevant `Y_Tromp` |
| `lf` | — | Flat DAG Edinburgh LF certificate + `reflectLFDagHasType` | Exports checked `.ohs` derivations, verifies bijective-base-2 round-trip, `checkLFDag`, and live reflection into `HasType` (fails closed outside the non-`CoStep` fragment) |
| `auto-tier` | `resource` | Strongest substructural resource discipline | Selects the strongest valid tier (`ζ` → `κ` → `ρ` → `ι` / `BLC-opt`) |
| `auto-size` | `smallest` | Smallest encoded bitstream | Compares actual encoded bit lengths across `blc-opt`, `blc-raw`, `iota`, `zeta`, `kappa`, `rho` and selects the smallest |
| `auto` | — | Combined resource-tier and bit-size report | Reports both orthogonal axes (`selected-tier` and `selected-size`) plus per-binding tier classification |
| `hilbert` | — | Propositional flat-step Hilbert / CD certificate | Verifies kernel propositional Hilbert/CD certificates (`Cert.hs`); Dependent Core proofs use `--cert=lf` |
| `system-t` | — | Gödel System T (`S, K, Z, Succ, Rec`, no `Y`) | Recognizes and compiles checked `.ohs` derivations via verified `SystemTCompile` (Layer 1 `logical (EFix-free)` and Layer 2 `primrec (Nat TRec)`), reporting `evalSysT`, `sysTNormalizes`, and Barker `ι` bit size; fails closed outside the fragment |

See [combinators.md](combinators.md) for normal-form proofs, exact bit-size comparisons (`BLC-opt` is `11×` to `41×` smaller than Barker `ι` on measured programs), self-bootstrapping `checkLFDag.blc` / `.iota` / `.comb` execution (`importer/examples/DepLFDagBoot.hs`, Section 7.8), contextual proof-carrying superoptimization (`DHCore.Dep.Superopt`, `--superopt`, Section 7.9), packed binary bitstreams (`--format bin` for `.iota`, `.rho`, `.kappa`, `.zeta`, `.blc`), and the full bibliography.

`dhcore-comb --format bin` writes native self-evaluating identity-framed binary bitstreams (`I_basis payload`, MSB-first zero-padded, with no ASCII magic and no length header): `0011` for `.iota`, `00010111` for `.kappa`, `001010011011` for `.rho`, `00100100110111` for `.zeta`, and `010010` for `.blc`. Every packed file is a valid executable term in its own calculus (`I_basis e ->* e`). `scripts/render-htree.hs` renders identity-framed binary or ASCII `.iota`/`.rho`/`.kappa`/`.zeta` files directly to standalone H-tree SVGs using only `base` and `bytestring` (stripping the outer `I_basis` marker by default; pass `--keep-marker` to draw the full framed tree):

```sh
_build/dhcore-comb --cert=iota --format bin --entry tagTwo -o tagTwo.iota DepTag.checked.ohs
runhaskell -package-env=- scripts/render-htree.hs tagTwo.iota -o tagTwo.svg --size 800 --theme light
```

## Architecture

```text
  .hs module ──▶ dhcore-export (links -package ghc; untrusted translator)
                       │
                       ▼
                 module.ohs   (hash-consed v8 binary artifact: signature, types, bodies)
                       │
                       ▼
                 dhcore-check (no -package ghc; ignores advisory on-disk flags)
                       │  1. checks WfSig sig
                       │  2. replays every binding into kernel CheckedEnv
                       │  3. optionally runs GHC-free mutation rejection or --bundle
                       ▼
           module.checked.ohs / module.bundle.ohs / forced kernel derivations
```

### The two kernels

1. **Dependent Core kernel (`src/DHCore/Dep/`, 176 modules):** Models the dependent Core language of Dependent GHC following **Pico** ([Eisenberg 2016](https://arxiv.org/abs/1610.07978), Chapter 5) and **System DC** ([Weirich et al. 2017](https://doi.org/10.1145/3110275)) in one de Bruijn namespace for type, term, and coercion variables.
   * **Syntax, coercions, and judgments (`Syntax`, `Typing`, `Step`, `Roles`, `Prim`):** general kinds (`KType`, `KUnboxed`, `KTy`, `KFun`, `KCoFun`), curried datatype applications (`TCon`/`TApp`), higher-kinded type casts (`TCast`), retained functions (`TPi` / `ELamR`) and retained matches (`ECaseR`), promoted constructors (`TPro`), expressions in types (`TTm`), nominal and representational coercions (`Co`, `RCo`, `KCo`) including Slice 9b heterogeneous universal coercions (`CoAllD`, `RCoAllD`) and expression binder congruences (`CoLam`, `CoLamR`, `CoTLam`, `CoCoLam`, `CoFix`, `CoLet`, `CoAbsurd`), roles and newtypes, matchability, primitive literals, open and closed type families, and erased existentials.
   * **Metatheory and evaluation (`Complete`, `Par`, `Erase`, `EraseThm`, `Weaken`, `Subst`, `Preserve`, `Eval`, `Run`):** two-polarity parallel rewriting (`ParNom`/`ParRep`) with fuel-free confluence, role-independent coercion erasure with the `UNom` barrier, closed coercion consistency (`closedCon`, `absurdClosed`), preservation, progress, forward and converse type-erasure simulation, full two-way call-by-need adequacy, and burst evaluation (`evalFast`).
   * **Checker and module environments (`Check`, `Env`, `Force`):** `DHCore.Dep.Check` builds explicit derivations from verified premises. `DHCore.Dep.Env` defines `CheckedDefs` and `CheckedEnv` storing verified types and bodies (`DefAssumed`, opaque `DefChecked`, and transparent `DefTransparent`), with a proved closing theorem (`closeCheckedDefs`) back into closed `HasType`. `DHCore.Dep.Force` forces derivations strictly (`wfSigSize`, `derivSize`, `rcoSize`) and provides compile-time `accepts`.
2. **Plain System F + datatypes kernel (`src/DHCore/`, 10 modules):** A compact kernel covering System F with algebraic datatypes, `case`, `let`, `fix`, `WfSig`, sound-and-complete type synthesis (`synth`), call-by-name evaluation, progress, preservation, and a standalone Core importer (`importer/Main.hs`).

### Module layout

| Path | Role |
| :--- | :--- |
| `src/DHCore/` | Plain System F + datatypes kernel (10 modules) |
| `dhcore-lib/` | Local library, a separate Cabal package (`dhcore-lib.cabal`, root `cabal.project`): general definitions that do not depend on the kernel (`Data.Algebra.Combinatory.Dependent`), kept here for speed and expected to move into dependent-math (Slice 14a) |
| `src/DHCore/Dep/` | Core Dependent Core syntax, typing, stepping, coercions, roles, `Check`, `Env`, `Force`, `Preserve`, `Complete` |
| `src/DHCore/Dep/EraseThm/` | Runtime erasure and two-way call-by-need adequacy (`CallByNeed/{Dev,Confluence,Mark,Standardize,Admin,Adequacy}`) |
| `src/DHCore/Dep/ScopedSelector/` | Multi-frame lazy existential progress and converse erasure across all 17 evaluation contexts |
| `src/DHCore/Dep/Indexed/` | Indexed operational semantics, cast fusion, and burst evaluator (`evalFast`) |
| `src/DHCore/Dep/AppendixC/` | Open-evaluation, telescope, and strengthening metatheory following Pico Appendix C |
| `src/DHCore/Dep/Family/` | Open and closed type-family matching, selection, and confluence |
| `src/DHCore/Dep/Logical/` | Slice 10a-1 standalone logical soundness: strict positivity, `L0`/`L1` stratification, AVW17 NbE, consistency |
| `src/DHCore/Dep/Linear/` | Slice 9f graded linearity: multiplicity semiring, `UsageOk`, CBN/call-by-need single-use guarantees, kernel `Bridge`, and polymorphic `HasType`-layered `TypedUsageOk` |
| `src/DHCore/Dep/Comb/` | Verified Scott encoding, bracket abstraction, MicroHs combinators, Barker `ι`, and Tromp `BLC` / `BLC-opt` (`BLC`, `BLCSyntax`) |
| `src/DHCore/Dep/Superopt/` | Contextual, proof-carrying superoptimization (`Syntax`, `Lower`, `Core`, `Superopt`): `Apart` dead-branch pruning, phantom-rebox elimination, `Terminates`-guarded erasure with divergence counterexamples, retained-match stripping, and verified `HoistPlan` CSE |
| `src/DHCore/Dep/Hilbert/` | 4-corner substructural Hilbert calculi, Condensed Detachment, pure-$\beta$ `ζ`/`κ`/`ρ`/`ι` bases, WHNF-preserving substructural lowering, Gödel System T, propositional Hilbert/CD certificates, and flat DAG Edinburgh LF checker + Core reflection (`LFDag*`, `LFReflect*`) |
| `src/DHCore/Dep/Surface/` | 100%-total `.dhs` parser (`Parse`), name resolution, and sound-by-construction elaborator |
| `importer/DHCoreHost/` | Host tooling: `OHS` (codec), `Link`, `CheckedEnv`, `Mutate`, `GhcExport`, `Combinators`, `Iota`, `BLC`, `LFDagExport`, `Surface`, `SurfaceDhs`, `SurfaceHs`, `Traverse`, `BindingScope` |
| `importer/` | CLI entry points (`DepExport.hs`, `DepCheck.hs`, `DepComb.hs`, `DepSurfaceEmit.hs`, `DepMain.hs`, `Main.hs`) and importer integration tests |

### Importer and `.ohs` tools (`importer/`)

* `dhcore-export` (`importer/DepExport.hs`): compiles a module with the GHC API, translates simplified Dependent Core via `DHCore.DepImport` (handling type-class dictionaries, `$W` wrappers, source-table `T:f` equations, mutually recursive groups, multiplicities, directed `SubMultProv`, and `--dep` / `-I` / `-package-db` / `-package` references), and writes a binary `.ohs` artifact (`DHCoreHost.OHS`).
* `dhcore-check` (`importer/DepCheck.hs`): links only `DHCore.Dep.*` and GHC-free host modules (`DHCoreHost.OHS`, `DHCoreHost.Link`, `DHCoreHost.CheckedEnv`, `DHCoreHost.DeclaredPremises`, `DHCoreHost.Mutate`). It ignores the advisory `ohsKernelChecked` header bit on disk. It checks `WfSig` and every upstream and target binding from scratch (with optional `--check-linear` graded usage checking), reports assumed dependencies (`--show-assumptions`), runs typing and linearity mutation checks (`plain`, `mutate`, or `both`), inspects artifacts (`--inspect`), writes checked `.ohs` files (`--write-checked`), and writes tree-shaken bundles (`--bundle` with `--entry`).

  Add `--check-declared-premises` to report independently proved finite
  results for verified linked rows. This works with `--no-eval`. The unary
  fragment checks local constructor results, projections of finite inputs,
  complete strict enum cases, and calls or aliases to previously proved
  providers. The binary fragment checks two curried ground arguments and a
  local result built from constructors, projections and complete strict enum
  cases. Its guarantee applies to saturated calls. Each declared premise
  follows its own argument mode. Legacy results require both operands to
  be finite. Finite premises cover inhabited enums. Programmatic premises
  require ordinary typing. The report uses linked terms and leaves unsupported
  bindings at their ordinary verification result. The focused binary replay
  is `scripts/check-binary-premises.sh`.
* `dhcore-surface` (`importer/DepSurfaceEmit.hs`): GHC-free Surface Dependent Haskell CLI (`DHCoreHost.Surface`, `DHCoreHost.SurfaceDhs`, `DHCoreHost.SurfaceHs`). It parses `.dhs` bytes inside `DHCore.Dep.Surface.Parse`, writes verified `.ohs` artifacts, and renders standalone `.ohs` artifacts as `.dhs` (`--from-ohs`). An optional `@target 32;` or `@target 64;` preserves the machine width. Use `@intAdd 32 (left) (right)` or `@intAdd 64 (left) (right)` for strict machine `Int#` addition. The `--emit-hs` path emits native `Int#` addition with a compile-time GHC target-width check.
* `dhcore-comb` (`importer/DepComb.hs`): GHC-free combinator compiler, evaluator, and flat DAG LF proof certificate exporter over verified `.ohs` closures (`DHCoreHost.Combinators`, `DHCoreHost.Iota`, `DHCoreHost.BLC`, `DHCoreHost.LFDagExport`). It emits MicroHs `.comb` (`v8.4`), JSON, Tromp `BLC` / `BLC-opt`, substructural one-point bit codes (`ζ`, `κ`, Rosser `ρ`, default Barker `ι`), live reflected flat DAG LF certificates (`--cert=lf`), s-expressions, and differential `evalRTerm` / `evalComb` / `evalIota` / `evalBLC` checks.
* `dhcore-import-dep` (`importer/DepMain.hs`, `scripts/import-dep.sh`): single-process export and check driver for quick iteration, with `--dep UPSTREAM.ohs` support.

## Quick start

Set `DHCORE_GHC` to the `ghc` binary from [TharkunAB/dependent-ghc](https://github.com/TharkunAB/dependent-ghc) (`dependent-haskell` branch). By default, `scripts/ghc.sh` expects [TharkunAB/dependent-libraries](https://github.com/TharkunAB/dependent-libraries) next to this checkout (override with `DEPENDENT_BASE`, `DEPENDENT_MATH`, and `DEPENDENT_TRANSFORMERS`, or use an installed package database via `DHCORE_PACKAGE_DB`).

```sh
# Full verification gate: -O0 and -O2 builds (-dcore-lint -dstg-lint),
# Run the kernel tests, compile-time checks, negative controls, self-hosting, and .ohs/combinator suites
scripts/check.sh full

# Fast -O0 iteration suite
scripts/check.sh fast

# Audit totality across the kernel and dhcore-lib sources
./scripts/check-totality.hs

# Check a single Dependent Haskell module with mutation controls
scripts/import-dep.sh importer/examples/DepTag.hs 0 1

# Run the 90-run self-hosting suite (65 distinct modules)
scripts/import-selfhost.sh

# Seed warm relocatable _build caches into a new worktree
scripts/seed-build.sh /path/to/warm-checkout .
```

Running the decoupled `.ohs` and combinator pipeline directly (after building with `scripts/check.sh`):

```sh
LIBDIR="$("$DHCORE_GHC" --print-libdir)"

# 1. Export simplified Dependent Core to a binary .ohs artifact (uses GHC API)
_build/dhcore-export "$LIBDIR" _build/out 2 importer/examples/DepTag.hs DepTag.ohs

# 2. Verify .ohs and injected mutations without linking -package ghc
_build/dhcore-check --show-assumptions --write-checked DepTag.checked.ohs DepTag.ohs both

# 3. Inspect a raw or checked .ohs artifact
_build/dhcore-check --inspect DepTag.checked.ohs

# 4. Lower a verified binding to Tromp BLC-opt or inspect the auto-selected tier
_build/dhcore-comb --cert=blc-opt --entry tagTwo DepTag.checked.ohs
_build/dhcore-comb --cert=auto --entry tagTwo DepTag.checked.ohs
```

Using an installed Cabal package database (with `dependent-base`, `dependent-math`, and `dependent-transformers`):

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
   The full kernel (`HasType`) proves type safety (progress, preservation, coercion consistency) and erasure simulation, not logical consistency (`Void` is inhabited via `EFix`, negative datatypes, and negative recursive newtypes). The standalone `EFix`-free fragment in `DHCore.Dep.Logical` (Slice 10a-1, below) proves normalization and logical consistency over unchanged `DHCore.Dep.Syntax`. Full logical soundness for GHC Core requires the remaining Slice 10 stages tracked in [GOALS.md](GOALS.md) and [PLAN.md](PLAN.md):
   * *Termination modality and mode separation* (connecting to [System DE](https://doi.org/10.1145/3607852)): exclude `EFix`, partial matches, exceptions, `IO`, and unsafe casts from the logical fragment (`%L`), and prevent programmatic (`%P`) terms from entering logical positions.
   * *Strict positivity and guarded recursive newtypes:* forbid negative datatypes and unguarded recursive newtypes in the logical fragment.
   * *Universe stratification:* replace `Type :: Type` in the logical fragment with stratified universes (`Type 0 : Type 1 : ...`), because an impredicative self-typed universe admits Hurkens' paradox even without `EFix` or negative datatypes.
   * *Normalization to consistency:* prove Normalization by Evaluation (or a semantic logical-relations model) for the logical fragment so progress and canonical forms yield uninhabitedness of `Void`, within Gödel's second incompleteness bound on metatheory universe strength.

2. **Trusted Computing Base (TCB) boundaries.**
   * *Host compiler and totality checker:* Haskell is lazy and partial, so a derivation is evidence only as a total value. The strict totality audit covers the kernel and `dhcore-lib`. Tests force returned derivations (`DHCore.Dep.Force`). The result depends on Dependent GHC's type checker, totality checker and runtime evaluation.
   * *Untrusted importer (`dhcore-export` / `DHCore.DepImport`):* translation from GHC Core to `.ohs` is outside the kernel TCB. A translation bug cannot make `dhcore-check` accept an ill-typed `.ohs` term, but equivalence between GHC Core and the emitted `.ohs` IR is not mechanically proved.
   * *Signature well-formedness:* `HasType` assumes `WfSig sig`; every checker entry point validates `WfSig sig` first (Note `[Well-formed signatures]` in `DHCore.Typing`).

3. **Explicit importer projection boundaries.**
   `DHCore.DepImport` checks a strict subset of GHC Core with four explicit boundaries (see [NOTES.md](NOTES.md)):
   * *Linearity vs. matchability:* `DHCore.Dep.Syntax`, `DHCore.Dep.Typing`, `.ohs`, lossless Surface `.dhs`, and `DHCore.DepImport` preserve both arrow matchability and graded multiplicities (`TMultiplicity`, `TMultOne`, `TMultMany`, `TMultMul`, directed non-symmetric `SubMultCo`/`ESubMult`, and `LetIndexOk`). `DHCore.Dep.Linear.TypedUsage` checks graded usage directly over polymorphic `HasType` derivations (`--check-linear`), while `DHCore.Dep.Linear.Preserve` and `CallByNeed` currently prove operational usage preservation over the monomorphic `LTy` skeleton (lifting those preservation proofs onto full `Ty`/`HasType` is tracked as Slice 9f Phase 2c).
   * *Newtype `DEFAULT` cases:* a `DEFAULT`-only newtype `case` translates to call-by-name `ELet`, dropping strict evaluation on bottoming scrutinees.
   * *Explicit assumptions:* skipped top-level bindings whose types translate cleanly enter the module telescope as `DefAssumed` (`assumed :: ...`); `--show-assumptions` reports every assumed dependency and GHC's effective Safe Haskell mode.
   * *No `UnivCo` escape hatch:* the kernel has no `UnivCo` rule, so non-phantom `UnivCo` coercions — including `unsafeCoerce` and `PluginProv` coercions from type-checker plugins — are rejected even when GHC accepts them under `-dcore-lint`.

4. **Multi-module `.ohs` linking and self-hosting scale.**
   `dhcore-export` and GHC-free `dhcore-check` link and verify multi-module `.ohs` closures with named declaration/binding tables, per-item ABI hashes, `-I` / `-i` auto-discovery, `--bundle` / `--entry` tree-shaking, structural twin separation, and cross-module `OhsTransparent` unfolding. Source-table functions in the reference component of a mutually recursive group or mentioned by a declaration stay `OhsVerified` rows, and a downstream module copies their body where it unfolds them. Whole-package DAG builds over `dependent-base` and larger libraries are not yet automated end-to-end.

5. **Remaining Core coverage and proof exporters.**
   * Remaining GHC Core forms in [PLAN.md](PLAN.md) Slice 9 include kind polymorphism and unspecialized `GHC.Exists` combinators (Slice 9c), broader open and closed type families (Slice 9d), broader unboxed/primitive and `IO` contracts (Slice 9e), and lifting linear usage preservation onto full `HasType` derivations (Slice 9f Phase 2c).
   * Flat DAG Edinburgh LF proof-certificate export and linear reflection (`--cert=lf`, Slice 12b) are landed for the non-`CoStep` fragment; extending `coreSig` with `CoStep` and building the certified `--cert=system-t` compiler (`LogicalHasType -> SystemT`, Slice 12a) remain open in [PLAN.md](PLAN.md).

## Logical soundness (`DHCore.Dep.Logical`) and graded linearity (`DHCore.Dep.Linear`)

### Logical soundness (`DHCore.Dep.Logical`, Slice 10a-1)

`DHCore.Dep.Logical` proves normalization, canonical forms, and logical consistency for a standalone `EFix`-free fragment of `DHCore.Dep.Syntax`, with zero edits to the core kernel or importer. It is an original mechanization over this Pico and System DR kernel using the AVW17 type-shape and logical-relations NbE method.

Slice 10 is split into three stages:

* **Slice 10a-1 (`DHCore.Dep.Logical`):** the non-recursive core of current `DHCore.Dep.Syntax`, with strict positivity, acyclic newtypes, `EFix`-freedom, and invisible two-level predicative stratification (`L0`/`L1`).
* **Slice 10a-2 (planned `DHCore.Dep.Sized`):** standalone Agda/AVW17 sized inductive and coinductive types with guarded recursion and corecursion.
* **Slice 10b (future integration):** wiring GHC Core's `%L`/`%P` termination modality and `GHC.Size` primitives once GHC's `logical-types` / `system-de` and `sized-types` branches land.

**Key definitions in `DHCore.Dep.Logical`:**

* **`LogicalSig` / `LogicalWfSig`:** proves that every algebraic datatype is strictly positive, every newtype is acyclic, and no type families or impredicative existential slots appear, bundled with `WfSig` and inferred least sound roles (`LeastRoles`).
* **`Level` (`L0` / `L1`):** stratifies logical types into small types (`L0`) and predicative Rank-1 polymorphism over small types (`L1`) to avoid `Type :: Type`.
* **`LogicalHasType` / `logicalToHasType`:** types terms in the `EFix`-free stratified logical fragment and embeds every derivation directly into full `HasType`.
* **`logicalNormalize`, `logicalNormalizeRuntime`, `logicalNormalizeNeed`:** prove termination of closed logical terms under typed small-step, erased call-by-name, and erased call-by-need evaluation.
* **`logicalConsistent`, `logicalConsistentApp`:** prove that no closed logical term inhabits an empty algebraic datatype (`MkDecl ks []`).
* **`efixInhabitsVoid`, `negNewtypeInhabitsVoid`, `negDataInhabitsVoid`:** construct closed `HasType` terms of type `Void` in the unconstrained kernel to show that `EFix`-freedom, acyclic newtypes, and strict positivity are each necessary.

### Graded linearity (`DHCore.Dep.Linear`, Slice 9f)

`DHCore.Dep.Linear` provides graded multiplicity and usage checking following GraD, Linear Haskell, and Dependent GHC's `CORE.md`:

* **`DHCore.Dep.Linear.Mult` / `Usage` / `Bridge`:** defines syntactic multiplicities (`Mult`: `MOne`, `MMany`, `MVar`, `MMul`), usage grades (`Usage`: `UBot`, `UZero`, `UMult`), the monomorphic skeleton judgment `UsageOk`, and the syntactic bridge to kernel `TMultiplicity` types. Type, kind, and coercion positions carry zero runtime usage.
* **`DHCore.Dep.Linear.TypedUsage`:** layers full polymorphic and multiplicity-polymorphic graded usage checking (`TypedUsageOk`, single-pass `checkTypedUsage`) directly over kernel `HasType` derivations, verifying polymorphic datatypes (`LPair`, `(,)`, `Ur`, `LVec`), directed `ESubMult` weakening, `CORE.md` §3.2 `LetIndexOk`, and omitted GADT branches (`IsAbsurdBranch`). Wired to `--check-linear` in `dhcore-import-dep` and GHC-free `dhcore-check`.
* **`DHCore.Dep.Linear.Preserve` / `CallByNeed` / `ScopedSelector`:** proves usage preservation under call-by-name evaluation, call-by-need reduction (with single-use guarantees on linear shared thunks), and scoped existential selectors.
* **`DHCore.Dep.Linear.Consistency`:** proves refutation theorems showing that linear variables cannot be dropped (`UZero <= UMult MOne` is uninhabited) or duplicated, and that adding symmetry to `SubMult` breaks linearity.

## Academic foundations and prior art

* **Pico / Dependent Haskell Core:** Richard A. Eisenberg, [*Dependent Types in Haskell: Theory and Practice*](https://arxiv.org/abs/1610.07978) (PhD thesis, University of Pennsylvania, 2016). Chapter 5 defines Pico and the coercion-consistency proof structure followed by `DHCore.Dep.*`.
* **System DC and type erasure:** Stephanie Weirich, Antoine Voizard, Pedro Henrique Azevedo de Amorim, and Richard A. Eisenberg, [*A Specification for Dependent Types in Haskell*](https://doi.org/10.1145/3110275) (ICFP 2017; [Coq mechanization](https://github.com/sweirich/corespec)). Defines System DC and its type-erasure theorems (`DHCore.Dep.EraseThm`).
* **System DR and dependent roles:** Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A. Eisenberg, [*A Role for Dependent Types in Haskell*](https://doi.org/10.1145/3341705) (ICFP 2019). Defines nominal/representational role separation for dependent types (`DHCore.Dep.Roles`, `DHCore.Dep.Logical.Skeleton`).
* **Linear Haskell and GraD:** Jean-Philippe Bernardy, Mathieu Boespflug, Ryan R. Newton, Simon Peyton Jones, and Arnaud Spiwack, [*Linear Haskell: Practical Linearity in a Higher-Order Polymorphic Language*](https://doi.org/10.1145/3158093) (POPL 2018); Pritam Choudhury, Harley Eades III, Richard A. Eisenberg, and Stephanie Weirich, [*A Graded Dependent Type System with a Usage-Aware Semantics*](https://doi.org/10.1145/3434331) (POPL 2021). Basis for `DHCore.Dep.Linear.*`.
* **AVW17 sized-type NbE:** Andreas Abel, Andrea Vezzosi, and Théo Winterhalter, [*Normalization by Evaluation for Sized Dependent Types*](https://doi.org/10.1145/3110277) (ICFP 2017). Defines the type-shape erasure and logical-relations NbE method used in `DHCore.Dep.Logical.{Skeleton,NbE}`.
* **System DE and logical equality reflection:** Yiyun Liu and Stephanie Weirich, [*Dependently-Typed Programming with Logical Equality Reflection*](https://doi.org/10.1145/3607852) (ICFP 2023; [Coq mechanization](https://github.com/yiyunliu/LogicProgram)). Defines the `%L`/`%P` logical/programmatic termination modality targeted for future Slice 10b integration.
* **Zombie and mobile types:** Chris Casinghino, Vilhelm Sjöberg, and Stephanie Weirich, [*Combining Proofs and Programs in a Dependently Typed Language*](https://www.seas.upenn.edu/~sweirich/papers/popl14-trellys.pdf) (POPL 2014). Separates a logical and a programmatic fragment, and moves values of mobile types between them (rule TMVAL). The basis for design D2 of Slice 15: evaluated, hereditarily strict data is logical.
* **Hurkens' paradox:** Antonius J. C. Hurkens, [*A Simplification of Girard's Paradox*](https://doi.org/10.1007/BFb0014058) (TLCA 1995). Shows why `Type :: Type` is logically inconsistent without predicative stratification (`DHCore.Dep.Logical.Typing`).
* **Lean4Lean and Metamath Zero:** Mario Carneiro, [*Lean4Lean: Verifying a Typechecker for Lean, in Lean*](https://arxiv.org/abs/2403.14064) (2024; [GitHub](https://github.com/digama0/lean4lean)) and [*Metamath Zero*](https://arxiv.org/abs/1910.10703) (CICM 2020). Inspire the self-hosted kernel, decoupled binary artifact checker (`.olean` / `.ohs`), and flat-step Hilbert certificate verifier (`DHCore.Dep.Hilbert.Cert`).
* **MetaCoq:** Matthieu Sozeau, Simon Boulier, Yannick Forster, Nicolas Tabareau, and Théo Winterhalter, [*Coq Coq Correct! Verification of Type Checking and Erasure for Coq, in Coq*](https://doi.org/10.1145/3371076) (POPL 2020; [project site](https://metacoq.github.io/)). Verified type checking and erasure for a proof-assistant kernel.
* **Call-by-need lambda calculus:** Zena M. Ariola and Matthias Felleisen ([JFP 1997](https://doi.org/10.1017/S0956796897002724)); John Maraist, Martin Odersky, and Philip Wadler ([JFP 1998](https://doi.org/10.1017/S0956796898003037)); John Launchbury ([POPL 1993](https://doi.org/10.1145/158511.158618)); Joachim Breitner ([JFP 2018](https://doi.org/10.1017/S0956796817000144)). Basis for `DHCore.Dep.EraseThm.CallByNeed.*`.
* **Combinators, substructural Hilbert calculi, System T, BLC, and LF:** J. Barkley Rosser ([Ann. Math. 1935](https://doi.org/10.2307/1968669)), Kurt Gödel ([Dialectica 1958](https://doi.org/10.1111/j.1746-8361.1958.tb01464.x)), J. Alan Robinson ([JACM 1965](https://doi.org/10.1145/321250.321253)), D. A. Turner ([SPE 1979](https://doi.org/10.1002/spe.4380090105)), J. Roger Hindley ([TCS 1989](https://doi.org/10.1016/0304-3975(89)90100-X)), J. Roger Hindley and David Meredith ([JSL 1990](https://doi.org/10.2307/2274956)), Jeroen Fokker ([FAC 1992](https://doi.org/10.1007/BF03180572)), Robert Harper, Furio Honsell, and Gordon Plotkin ([JACM 1993](https://doi.org/10.1145/138027.138060)), Chris Barker (*Iota and Jot*, 2001), John Tromp ([2008](https://doi.org/10.1142/9789812770837_0014)), and Lennart Augustsson's [MicroHs](https://github.com/augustss/MicroHs). See [combinators.md](combinators.md) for the full bibliography.
* **GHC Proposal #378:** Richard A. Eisenberg et al., [*Dependent Type Design Principles*](https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html). Separates dependent types in Haskell from whole-program termination.
* **PLFA:** Philip Wadler, Wen Kokke, and Jeremy G. Siek, [*Programming Language Foundations in Agda*](https://plfa.github.io/). Influences the de Bruijn encoding, intrinsic typing, and decision-procedure style used throughout the kernels.

## Documentation map

* [GOALS.md](GOALS.md) — satisfied, active, and long-term goals (including the path from type safety to logical soundness).
* [PLAN.md](PLAN.md) — slice-by-slice specification, checkpoints, and remaining proof obligations (including Slices 9, 10, and 12).
* [combinators.md](combinators.md) — call-by-need adequacy, multi-module `.ohs` linking, MicroHs combinators, Tromp BLC, the 4-corner `ζ / κ / ρ / ι` square, Gödel System T, Hilbert/LF certificates, and full references.
* [NOTES.md](NOTES.md) — detailed design notes, projection boundaries, and every deviation from Eisenberg's thesis.
* [HANDOFF.md](HANDOFF.md) — operational status, recent verification runs, and developer notes.
* [repros/](repros/) — standalone compiler reproducers discovered while developing the kernel.
