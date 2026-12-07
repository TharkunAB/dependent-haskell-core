# Executing `.ohs` via MicroHs Combinators and Iota

This document records the architecture, design decisions, verification plan, and
references for executing kernel-verified `.ohs` artifacts through
call-by-need graph reduction, standard MicroHs combinators, and Chris Barker's
Iota calculus, together with multi-module `.ohs` linking.

## 1. Motivation and End-to-End Vision

Today `dhcore-check` verifies binary `.ohs` artifacts without linking
`-package ghc`, using the independently checked `DHCore.Dep.*` kernel
(`100%` total across `113` modules). However, actually *executing* a checked
Haskell program still goes through GHC's STG, Cmm, native code generator, and
large C runtime system (RTS).

Compiling erased runtime terms (`DHCore.Dep.EraseThm.Runtime.RTerm`) directly
to combinators removes the GHC backend and RTS from the execution trust layer:

1. **MicroHs combinators (practical execution target):** Lowering `RTerm` to
   Lennart Augustsson's standard MicroHs combinator set lets us reuse MicroHs's
   compact `eval.c` graph-reduction runtime (and WebAssembly port) directly.
2. **Iota calculus (minimal trust boundary and visual proof trees):** Lowering
   the pure combinator graph one step further into Chris Barker's single
   universal combinator `ι = λf. f S K` yields a binary tree whose only leaf is
   `ι` and whose evaluation follows one unfolding rule (`ι x -> x S K`, with
   transient `S`, `K`, `I`).

This enables an end-to-end bridge from the highest level (Dependent Haskell
proofs and type-checked programs) to the lowest level (a single Iota binary
tree):

> *"Dependent Haskell Core accepts this derivation (or this type-safety test
> holds) if and only if this literal Iota tree reduces to `True`."*

The resulting Iota bit-code (`0`/`1`) and MicroHs JSON closure can be checked
by a ~30-line single-rule evaluator and rendered directly as an interactive
binary tree.

## 2. Pipeline Architecture

```text
  Dependent Haskell (.hs)
         │  dhcore-export (untrusted GHC API translator)
         ▼
  .ohs module artifact(s)  ◄── multi-module .ohs linking (pinned imports)
         │  dhcore-check (GHC-free verified kernel; CheckedEnv + closeCheckedDefs)
         ▼
  Closed Expr + HasType sig [] e a  (progress, preservation, consistency)
         │  DHCore.Dep.EraseThm (proved forward + converse simulation)
         ▼
  Erased RTerm  (call-by-name RStep)
         │  Track 1: Call-by-need adequacy (DHCore.Dep.EraseThm.CallByNeed)
         ▼
  Call-by-need heap reduction  (shared acyclic heap + in-place updates)
         │  Track 3: Scott encoding + MicroHs bracket abstraction
         ▼
  MicroHs combinators (S K I B C S' B' C' C'B A U Z P R O K2 K3 K4 J Y)
     ├──▶ MicroHs .comb (v8.4)      ──▶ MicroHs eval.c / WASM runtime
     └──▶ Pruned JSON / pure SKI    ──▶ Barker Iota bit-code (0/1 tree)
                                         ├──▶ Trivial 1-rule evaluator
                                         └──▶ Literal proof tree rendering
```

### Trust boundary comparison

| Execution layer | Trusted components | Approximate size |
| --- | --- | --- |
| GHC native execution | GHC Core-to-STG, STG-to-Cmm, NCG/LLVM, GHC RTS | ~300k+ LOC |
| `dhcore-check` + MicroHs `eval.c` | `DHCore.Dep.*` kernel + `RTerm -> comb` + `eval.c` | ~2k LOC C runtime |
| `dhcore-check` + pure Iota | `DHCore.Dep.*` kernel + `RTerm -> ι` + 1-rule reducer | ~30 LOC evaluator |

Once Track 1 (call-by-need adequacy) and verified bracket abstraction (Phase 4)
are mechanized inside `DHCore.Dep.*`, every semantic step from `HasType` down
to Iota reduction is backed by machine-checked, 100%-total proofs.

---

## 3. Track 1: Call-by-Need Adequacy (`DHCore.Dep.EraseThm.CallByNeed`)

### Why this lemma is needed

`DHCore.Dep.EraseThm` proves forward and converse simulation between typed
reduction (`DHCore.Dep.Step.Step`) and deterministic **call-by-name** small-step
reduction (`RStep`) on `RTerm`. Combinator graph reducers — both MicroHs's
`eval.c` and call-by-need Iota graph reducers — execute **call-by-need** (lazy
sharing with in-place thunk updates).

Without an adequacy theorem linking `RStep` to call-by-need reduction, sharing
could in principle diverge from or disagree with the proved call-by-name
erasure semantics.

### Formalization design

Following Ariola & Felleisen (1997) and Maraist, Odersky & Wadler (1998)
(alongside Launchbury 1993, Sestoft 1997, and Breitner 2018), we model
call-by-need directly on `RTerm` using explicit shared `RLet` bindings instead
of an external pointer heap:

* **Shared bindings and flattening (`flatten`):**
  Every `RLet rhs body` node represents a shared, potentially unevaluated
  thunk in an acyclic de Bruijn telescope; `RFix body` allocates a shared
  self-reference via `RLet (RFix body) body`. The structural erasure map
  ```haskell
  flatten :: RTerm -> RTerm
  flatten (RLet rhs body) = substRTerm Zero (flatten rhs) (flatten body)
  ...
  ```
  maps every call-by-need `RTerm` configuration back to its corresponding
  call-by-name `RTerm`. Answers (`Answer e`, nested `RLet` frames around an
  `RValue`) satisfy `flattenAnswer` and preserve observable heads
  (`SameHead`: matching constructor `(d, i)`, literal `RLit l`, lambda, box,
  or coercion abstraction).
* **Small-step call-by-need relation (`NeedStep`):**
  * **Shared allocation (no argument duplication):**
    * `NBeta`: `RApp (RLam body) arg -> RLet arg body`
    * `NFix`: `RFix body -> RLet (RFix body) body`
  * **Zero-bit and eliminator steps:** `NUnbox`, `NCoBeta`, `NCase`, `NCaseR`,
    `NCaseLit`, and strict constructor field stepping (`NConField`), plus
    standard evaluation-context congruences (`NAppL`, `NUnboxCong`,
    `NCoAppCong`, `NCaseScrut`, `NCaseRScrut`, `NCaseLitScrut`, `NLetBody`).
  * **Shared dereference (`NDeref`):** When the demanded focus inside a
    call-by-need evaluation context `NeedCtx` is `RVar Zero` bound by an
    enclosing `RLet v body` with `RValue v`, dereferencing replaces that
    demanded occurrence with `shiftN` of `v` while keeping `flatten`
    definitionally unchanged (`Refl`).
  * **In-place thunk forcing (`NForce`):** When the demanded focus is
    `RVar Zero` bound by `RLet rhs body`, stepping `rhs -> rhs'` updates the
    shared binding in place to `RLet rhs' body`, advancing every occurrence of
    `RVar Zero` simultaneously.
  * **Administrative `RLet` lifting (`NLift*`):** `NLiftLet`, `NLiftApp`,
    `NLiftUnbox`, `NLiftCoApp`, `NLiftCase`, `NLiftCaseR`, `NLiftCaseLit`, and
    `NLiftConField` float an `RLet` out of an active evaluation position while
    keeping `flatten` definitionally unchanged (`Refl`).
* **Parallel runtime reduction (`ParR`):**
  Updating a shared `RLet` binding in place advances all occurrences of its
  bound variable in one step. We prove soundness against **parallel reduction**
  `ParR` on `RTerm`:
  * Reflexive (`parRRefl`), compatible with all `RTerm` constructors, closed
    under shifting (`parRShift`) and parallel substitution (`parRSubst`),
    contains `RStep` (`rStepParR`), and preserves observable heads.

### Proof milestones (100% total)

1. **Phase 1 (done — `DHCore.Dep.EraseThm.CallByNeed`, 100% `total`):**
   * `flatten` shifting, substitution, `rApplyOrd`, `branchAt`, and `Answer` /
     `SameHead` lemmas (`flattenShift`, `flattenSubst`, `flattenApplyOrd`,
     `flattenBranchAt`, `flattenAnswer`, `answerSameHead`).
   * `ParR` + reflexivity, shifting, substitution, `rStepParR`, and `toFlatten`.
   * **Soundness (`needSoundPar`, `needSoundStar`, `needSound`):** Every
     call-by-need trace `NeedStepsTo a b` induces `Star ParR (flatten a) (flatten b)`.
     When call-by-need reaches an `Answer b`, `flatten b` is an `RValue` with
     matching observable head (`SameHead b (flatten b)`).
   * **Unconditional progress (`needProgress`, `needProgressValue`):** If
     `flatten e` takes an `RStep`, then `e` takes a `NeedStep` across arbitrary
     nested `RLet` stacks; if `flatten e` is already an `RValue`, then `e` is
     either an `Answer` or takes a `NeedStep`.
2. **Phase 2 (done — `DHCore.Dep.EraseThm.CallByNeed.{Dev,Confluence,Mark,Standardize,Admin,Adequacy}`, 100% `total`):**
   * **Diamond and confluence for `ParR` (`Dev.hs`, `Confluence.hs`):**
     Takahashi complete development `devR` / `devRs`, triangle property
     `parRTriangle`, confluence `parRConfluent` via `dependent-math`'s
     `triangleToConfluentR`, and join transitivity `parRJoinTrans`.
   * **Standardization and soundness to `RStep` (`Mark.hs`, `Standardize.hs`):**
     Internal non-head parallel reduction `ParRInt` / `ParRIntFields`, de Vrijer
     development weights on plain `RMark` trees, factorization `factorParR`,
     postponement `postponeInt`, standardization `standardize` /
     `standardizeValue`, and full call-by-need soundness directly to `RStep`
     (`needSoundRStepFlatten`, `needSoundRStep`).
   * **Converse termination transfer and full adequacy (`Admin.hs`, `Adequacy.hs`):**
     0-or-1-step semi-commutation `rStepParRSemiComm`, length preservation
     `parRPreservesRStepsN`, administrative termination weight `adminWeight`,
     step classification `classifyNeedStep`, converse termination transfer
     `needComplete` / `needCompleteDirect`, and two-way adequacy
     (`needAdequateFlatten`, `needAdequate`).
   * Executable proof-carrying runtime and compile-time tests in
     `test/DepCallByNeed.hs` and `test/DepStatic.hs`.

---

## 4. Track 2: Multi-Module `.ohs` Linking (Reusing `.ohs` Directly)

### Design constraint

Do **not** invent a separate interface or summary file format. Upstream modules
are shared directly as `.ohs` files (`DHCoreHost.OHS`). While slightly less
compact than a bespoke interface format, reusing `.ohs` keeps one artifact
format across export, verification, linking, and combinator compilation.

### Architecture

1. **Signature merging and index remapping (`DHCoreHost.Link`):**
   * Each `.ohs` file carries its own `ohsSig :: Sig` (0-indexed list of
     `Decl`s) and ordered `ohsBindings :: [OhsBinding]`.
   * Linking a topological list of upstream `.ohs` files `[M_1.ohs, ..., M_k.ohs]`
     plus a target module `T.ohs`:
     * Deduplicates / merges identical declarations into one combined `Sig` and
       builds a deterministic declaration-index map `oldDeclIdx -> mergedDeclIdx`
       per module, remapping `TCon`, `TFam`, `TPro`, `ECon`, `CoCon`, `CoPro`,
       `CoFam`, `RCoCon`, `RCoNew`, `RCoFam`, and `Decl` bodies accordingly.
     * Re-indexes de Bruijn variables in each downstream module's bindings so
       imported upstream bindings sit at the base of one shared `CheckedEnv`
       telescope (matching `DHCore.Dep.Env.CheckedDefs`).
2. **Exporter integration (`dhcore-export --dep UPSTREAM.ohs`):**
   * Accepts one or more `--dep FILE.ohs` flags (in dependency order).
   * Records each upstream module name and the fingerprint of the linked
     upstream artifact in `ohsImports` (since `.ohs` v2). The linker rejects an
     import whose fingerprint differs from the linked upstream (Note
     [Pinned .ohs imports] in `DHCoreHost.OHS`).
   * When translating a downstream module, checks whether an imported `Id` is
     already provided by a `--dep` `.ohs` file; if so, references it as an
     imported binding in the shared telescope rather than re-inlining its
     unfolding from GHC `.hi`. The exporter removes the `.hi` unfoldings of
     `--dep` modules, so the translator does not copy the body of an
     upstream `Id` without a slot (Note [Upstream unfoldings in --dep
     exports] in `DHCoreHost.GhcExport`).
   * Exports a source-table function as an `OhsTransparent`
     (`DefTransparent`) row, and each other checked binding as `OhsVerified`
     (`DefChecked`). A downstream module refers to the slot of a transparent
     row and proves reductions with its equation. A source-table function in
     the reference component of a mutually recursive group, or of a function
     that a declaration mentions, stays an `OhsVerified` row: a downstream
     module copies its body where it needs the unfolding.
3. **Verifier integration (`dhcore-check --dep UPSTREAM.ohs`):**
   * Remains **100% GHC-free** (zero `-package ghc` dependency).
   * Loads and independently verifies every `--dep` `.ohs` file in order
     (never trusting `ohsKernelChecked`), extending one `CheckedEnv` across
     module boundaries, then verifies the target `.ohs` module against that
     populated `CheckedEnv`.
   * Produces a closed combined `CheckedEnv` (or linked `.ohs` closure) whose
     verified bindings can be closed via `closeCheckedDefs` into a single
     `HasType sig [] e a` for combinator compilation.

---

## 5. Track 3: `RTerm` -> MicroHs Combinators -> Iota

### 5.1 Target 1: Standard MicroHs Combinators

We target the exact combinator basis of Lennart Augustsson's MicroHs
(`MicroHs.Abstract` and `src/runtime/eval.c`, `.comb` file version `v8.4`):

| Combinator | Arity | Reduction rule | Canonical SKI expansion |
| --- | --- | --- | --- |
| `I` | 1 | `I x = x` | `I` (or `S K K`) |
| `K` | 2 | `K x y = x` | `K` |
| `S` | 3 | `S x y z = x z (y z)` | `S` |
| `B` | 3 | `B x y z = x (y z)` | `S (K S) K` |
| `C` | 3 | `C x y z = x z y` | `S (B B S) (K K)` |
| `S'` | 4 | `S' k f g x = k (f x) (g x)` | `B (B S) B` |
| `B'` | 4 | `B' k f g x = k f (g x)` | `B B` |
| `C'` | 4 | `C' k f g x = k (f x) g` | `B (B C) B` |
| `C'B` | 4 | `C'B k f g x = k g (f x)` | `C' B` |
| `A` | 2 | `A x y = y` | `K I` |
| `U` | 2 | `U x y = y x` | `C I` |
| `Z` | 3 | `Z x y z = x y` | `B K` |
| `P` | 3 | `P x y z = z x y` | `B C (C I)` |
| `R` | 3 | `R x y z = y z x` | `C C` |
| `O` | 4 | `O x y z w = w x y` | `B (B K) (B C (C I))` |
| `J` | 3 | `J x y z = z x` | `B K (C I)` |
| `K2` | 3 | `K2 x y z = x` | `B K K` |
| `K3` | 4 | `K3 x y z w = x` | `B K K2` |
| `K4` | 5 | `K4 x y z w v = x` | `B K K3` |
| `Y` | 1 | `n@(Y x) = x n` | `B (S I I) (C B (S I I))` |

* **MicroHs `.comb` (`v8.4`) wire format (`MicroHs.ExpPrint.toStringCMdl`):**
  Header `"v8.4\n<N>\n"`, followed by post-order application notation (`@` for
  application, `A <def> :<id> @\n` for top-level definitions, terminated by
  `" }"`). Reusing this exact format lets Lennart's `eval.c` execute compiled
  `.ohs` programs with zero runtime changes.
* **Structured JSON closure format:**
  `{"status":"ok","root":"<entry>","defs":[{"name":"<id>","body":<expr>},...]}`
  matching MicroHs's `--entry` JSON output, which feeds directly into
  Combinate's `combinatorsToTree` post-processor and renderer.

### 5.2 Translating `RTerm` to Pure Lambda Calculus (Scott Encoding)

Given the validated signature `sig :: Sig` (which supplies the constructor
count `n` for every datatype `d`; note `RCon Zero` is `MatchFlag` with `n = 2`,
and `RCon (Succ d)` is declaration `d` in `sig`):

| `RTerm` form | Lambda / Scott translation | Notes |
| --- | --- | --- |
| `RVar k` | variable `v_k` | de Bruijn lookup |
| `RLam b` | `λx. [[b]]` | ordinary / retained lambda |
| `RApp f a` | `[[f]] [[a]]` | application |
| `RBox b` / `RUnbox e` | `λ_. [[b]]` / `[[e]] I` | 0-bit erased type marker (`RSUnbox`) |
| `RCoLam b` / `RCoApp e` | `λ_. [[b]]` / `[[e]] I` | 0-bit erased coercion marker (`RSCoBeta`) |
| `RLet e b` | `(λx. [[b]]) [[e]]` (or named combinator def) | shares `e` under call-by-need |
| `RFix b` | `Y (λx. [[b]])` | shares self-reference via `Y` |
| `RCon d i ord es` | `λf_0 ... f_{n-1}. applyOrd ord f_i [[es]]` | Scott constructor (matches MicroHs `EncodeData`) |
| `RCase e [a_0..a_{n-1}]` | `[[e]] [[a_0]] ... [[a_{n-1}]]` | Scott elimination (`RSCase`) |
| `RCaseR e [a_0..a_{n-1}]` | `([[e]] [[a_0]] ... [[a_{n-1}]]) I` | Scott elimination + `RCoApp` (`RSCaseR`) |
| `RAbsurd` | `I` (unreachable in closed well-typed terms) | erased witness / dead branch |
| `RLit l`, `TagPrim`, `RCaseLit` | MicroHs target: `LInt`/`LChar` + `seq` + `==` decision chain. Pure Iota target: Scott numerals for non-negative `Word`/`Int`/`Char` + explicit rejection/sentinel for `Float`/`Double`/`BigNat`. | matches `Combinate` encodable fragment |

Constructor application helper `applyOrd` mirrors `DHCore.Dep.EraseThm.Step.rApplyOrd`:
* `TagTy`, `TagTyK`, `TagTyArr`, `TagCo` -> apply dummy `I` (`RUnbox` / `RCoApp`).
* `TagTm`, `TagRet` -> apply field `[[e]]` lazily.
* `TagPrim` -> force field `[[e]]` first (via `seq` in MicroHs, or strict
  reduction in Iota) and pass `λ_. [[e]]` matching `rApplyOrd`.

Notice that standard Scott `Bool` (`data Bool = False | True`) encodes as:
* `False` (tag 0 of 2): `λf0 f1. f0` = `K`
* `True` (tag 1 of 2): `λf0 f1. f1` = `A = K I`
matching MicroHs's `EncodeData.hs` verbatim.

### 5.3 Bracket Abstraction and Lowering to Iota

1. **Bracket abstraction (`DHCoreHost.Combinators`):**
   Implements Turner / MicroHs bracket abstraction (`compileOpt`: `abstract`
   with `aK`, `aS`, `aB`, `aC`, `aS'`, `aB'`, `aC'`, `aC'B`, `A`, `U`, `P`,
   `R`, `O`, `J`, `Z`, `K2`, `K3`, `K4`, `Y`) directly over closed `RTerm`
   expressions and linked `CheckedEnv` bindings.
2. **Lowering to Barker's Iota (`DHCoreHost.Iota`):**
   * Expand every MicroHs combinator to pure `S`/`K`/`I` using the canonical
     algebra table above (note `Y = B (S I I) (C B (S I I))`, or cyclic graph
     node in the call-by-need reducer).
   * Replace `I`, `K`, `S` with their canonical Iota derivations:
     * `I = ι ι` (`011`)
     * `K = ι (ι (ι ι))` (`0101011`)
     * `S = ι (ι (ι (ι ι)))` (`010101011`)
   * Emit prefix bit-code (`1` = `ι`, `0 L R` = application) and s-expression
     format `(L R)` / `1`.
3. **Minimal 1-rule Iota evaluator (`DHCoreHost.Iota`):**
   * Normal-order (and call-by-need shared-DAG) evaluator built strictly from:
     ```text
     ι x     -> x S K
     S x y z -> x z (y z)
     K x y   -> x
     I x     -> x
     ```
     (where `S`, `K`, `I` only appear transiently from unfolding `ι`).
   * Reads back Scott `Bool` (`K` = `False`, `A`/`K I` = `True`) and Scott
     `Nat` (`Z` = `K`, `S n` = `λz s. s n`) by probing normal forms on fresh
     inert markers, and cross-checks every result against `DHCore.Dep.EraseThm.evalRTerm`.
4. **Verified CakeML-style multi-pass lowering inside `DHCore.Dep.Comb.*` (100% total):**
   * **Stage 1 (`DHCore.Dep.Comb.Lambda`, `DHCore.Dep.Comb.Scott`):**
     Translates the pure, literal-free `RTerm` fragment (`PureRTerm`) into
     untyped de Bruijn lambda calculus (`LTerm`) with Scott-encoded datatypes
     and fixpoints (`LY`), and proves forward simulation from typed Core
     (`typedStepsToLam`).
   * **Combinator confluence, standardization, and 18 one-by-one elimination
     passes (`DHCore.Dep.Comb.Syntax`, `DHCore.Dep.Comb.Confluence`,
     `DHCore.Dep.Comb.Elim`):** Defines one uniform 20-combinator syntax
     (`CombTerm`), proves Takahashi confluence (`combConfluentR`) and
     erased-endpoint standardization (`combStandardize`), and lowers the full
     MicroHs basis one combinator at a time (`K4 -> K3 -> K2 -> O -> J -> R
     -> P -> Z -> U -> A -> C'B -> C' -> B' -> S' -> C -> B -> Y -> I`) via
     three generic pass theorems (`OpElimSpec` with unconditional backward
     reflection `elimOpReflect`, `OpForwardSpec` for `C`, and `OpJoinSpec` for
     Curry `Y`).
   * **Stage 2 (`DHCore.Dep.Comb.Bracket`):** Proves every smart-constructor
     optimization (`aB`, `aC`, `aS`, `abstract0`) and all 14 `improveT`
     peephole rules in `{S, K, I, B, C, Y}` without extensionality axioms,
     relates open closures via strictly-positive `Sim`, reflects backward
     across all 14 passes to deterministic `CombHeadStepsTo` in the full
     20-combinator MicroHs basis (`lamProbeToMhs`), and lowers forward to
     `{S, K, I, Y}`, `{S, K, I}`, and `{S, K}`.
   * **Stage 3 (`DHCore.Dep.Comb.IotaSyntax`, `DHCore.Dep.Comb.Iota`):**
     Lowers `{S, K, I}` and `{S, K}` into pure Barker Iota trees (`PureIota`,
     zero transient `S`/`K`/`I` leaves), proves the 5-, 9-, and 11-step head
     derivations for `I`, `K`, and `S`, simulates both `CombHeadStepsTo` and
     `CombStepsTo`, and proves Takahashi confluence (`iotaConfluentR`) and
     unique probe normal forms (`iotaNFUnique`).
   * **End-to-end composition, single-`ι` wrappers, and `.ohs` bridge (`DHCore.Dep.Comb`, `DHCore.Dep.Comb.Iota`):**
     Wires `EraseThm`, `CallByNeed.Adequacy`, and Stages 1–3 into
     `typedToMhsCon`, `needToMhsCon`, `mhsConIff`, `mhsBoolIff`,
     `typedToIotaCon`, `typedToIotaViaSKCon`, `needToIotaCon`, `iotaConIff`,
     `iotaBoolIff`, and recursive Scott Peano `Nat` readback
     (`iotaNatReadback`, `iotaNatUnique`). Also proves:
     * **Single-`ι` halt wrapper (`wrapIotaHalt b = (b Ω) ι`):** where
       `Ω = (S I I)(S I I)` (18 `ι` leaves). Proves `iotaOmegaDiverges`
       constructively via full-beta confluence (`iotaToLam`, `betaConfluentR`,
       and `IotaNF` classification), `iotaHaltTrueHead` (`True` reduces
       deterministically to the single leaf `ι`), `iotaHaltIff`
       (`(b Ω) ι ->* ι` iff `b` is Scott `True`), and `iotaHaltFalseDiverges`
       (`False` never reaches any normal form).
     * **Total two-normal-form wrapper (`wrapIotaTotal b = (b K) ι`):**
       proves `iotaTotalIff` (`ι` iff `True`, `K` iff `False`).
     * **Verified `CheckedDefs Complete` (`.ohs`) bridge:** combines
       `DHCore.Dep.Env.closeCheckedDefs`, the total `decidePureRTerm`
       procedure, and `compileCheckedMhs` / `compileCheckedIota` /
       `compileCheckedIotaHalt` / `compileCheckedIotaTotal` with
       `verifiedMhsCon`, `verifiedMhsBoolIff`, `verifiedIotaCon`,
       `verifiedIotaHaltIff`, `verifiedIotaHaltFalseDiverges`, and
       `verifiedIotaTotalIff`.

### 5.4 CLI Driver (`dhcore-comb`)

`importer/DepComb.hs` provides a GHC-free executable operating directly on
`.ohs` files:

```sh
# Compile a verified .ohs binding to MicroHs .comb, eval.c comb-print, JSON, or Iota bit-code
dhcore-comb [--verified] [--wrap raw|halt|total] [--dep UPSTREAM.ohs ...] --entry NAME \
  --format comb|comb-print|json|iota|sexp|eval FILE.ohs [-o OUT]
```

It validates every `.ohs` input through `CheckedEnv` first (re-checking from
scratch without `-package ghc`). With `--verified`, it replays an
assumption-free `CheckedDefs Complete` telescope, checks `decidePureRTerm`, and
invokes the kernel-proved `compileCheckedMhs`, `compileCheckedIota`,
`compileCheckedIotaHalt`, or `compileCheckedIotaTotal` pipeline directly without
recompiling in host code. `--format comb-print` wraps the root in
`IO.print (fp2p IO.stdout) <root>` for direct execution in MicroHs `eval.c`
(`mhseval +RTS -rFILE.comb -RTS`). `--wrap halt` and `--wrap total` emit or evaluate the
single-`ι` halt and total two-normal-form Barker Iota wrappers. Setting
`MICROHS_EVAL_C` to a MicroHs `eval.c` path enables external `eval.c`
validation in `scripts/check.sh`.

---

## 6. Proof-Tree-to-Iota Milestones

1. **Milestone 1 — Call-by-need adequacy core (done):**
   `src/DHCore/Dep/EraseThm/CallByNeed.hs` (`105/105` `total`) + `test/DepCallByNeed.hs`
   (wired into `test/DepTests.hs` and `test/CompileTime.hs`): `RLet`-based
   `NeedStep`, `flatten`, `Answer`, `SameHead`, `ParR`, `needSoundPar`,
   `needSoundStar`, `needSound`, and unconditional `needProgress` across
   arbitrary nested `RLet` stacks.
2. **Milestone 2 — Multi-module `.ohs` linking (done):**
   Uses `.ohs` files directly via `importer/DHCoreHost/Link.hs`,
   `dhcore-export --dep UPSTREAM.ohs`, GHC-free `dhcore-check --dep`, and
   GHC-free `dhcore-comb --dep`. Verified in `scripts/check.sh` with
   `DepLinkUp -> DepLinkDown` (including structural twin separation,
   cross-module `OhsTransparent` unfolding, mutation rejection, missing-dep
   rejection, and upstream tamper rejection), and with stale-upstream
   rejection through the chain `DepLinkUp -> DepLinkDown -> DepLinkTop`.
3. **Milestone 3 — `RTerm -> MicroHs -> Iota` compiler and evaluator (done):**
   `importer/DHCoreHost/Combinators.hs`, `importer/DHCoreHost/Iota.hs`,
   `importer/DepComb.hs`, and `importer/TestComb.hs` (100% GHC-free, verified
   via `ldd`). Verified by differential testing (`evalRTerm == evalComb == evalIota`),
   live execution in MicroHs `eval.c`, and multi-module `.ohs` compilation
   (`DepLinkDown.evalCrossModule`: 4 defs, `1,853 ι`, depth 25, `3,869` Iota
   steps; `DepTag.deepTwo`: 2 defs, `848 ι`, depth 21, `2,099` Iota steps).
4. **Milestone 4 — First "Dependent Haskell -> Iota" proof tree (smoke test done):**
   `TestComb.hs` compiles closed type-checking decisions certified by
   `DHCore.Dep.Force.accepts` to literal Iota bit-code trees:
   `accepts ((\x:Bool. x) True)` compiles to a `7,318`-`ι` binary tree (depth
   30) that reduces to Scott `True` in `15,222` steps under the 1-rule Iota
   evaluator (`accepts (True True)`: `7,078 ι`, depth 29, `5,704` steps -> Scott
   `False`). Next: export full Dependent Core metatheory decision witnesses
   through `.ohs` directly into `dhcore-comb` for standalone proof-tree
   rendering.
5. **Milestone 5 — Full adequacy and verified combinator compilation (done):**
   * **Milestone 5a (done):** Complete `ParR` confluence (`Dev.hs`,
     `Confluence.hs`), call-by-name standardization and soundness to `RStep`
     (`Mark.hs`, `Standardize.hs`), and converse termination transfer / full
     two-way call-by-need adequacy (`Admin.hs`, `Adequacy.hs`), 100% total,
     with proof-carrying tests in `test/DepCallByNeed.hs` and
     `test/DepStatic.hs`.
   * **Milestone 5b (done):** Mechanized CakeML-style verified combinator
     compilation inside `DHCore.Dep.Comb.*` + `DHCore.Dep.Comb` (9 new
     modules, 100% total): Stage 1 Scott-encoding simulation (`Lambda.hs`,
     `Scott.hs`), uniform 20-combinator Takahashi confluence, standardization,
     and 18 one-by-one elimination passes (`Syntax.hs`, `Confluence.hs`,
     `Elim.hs`), Stage 2 MicroHs bracket abstraction and `improveT`
     soundness with strictly-positive closure simulation and 14-pass backward
     reflection (`Bracket.hs`), Stage 3 Barker Iota 1-rule simulation and
     confluence (`IotaSyntax.hs`, `Iota.hs`), and end-to-end composition with
     `EraseThm` and `CallByNeed.Adequacy` (`Comb.hs`), with proof-carrying
     tests in `test/DepComb.hs` and `test/DepStatic.hs`.
   * **Milestone 5c (done):** Single-`ι` halt wrapper (`wrapIotaHalt`,
     constructive `Ω = (S I I)(S I I)` divergence via `iotaToLam` and
     `betaConfluentR`, `iotaHaltIff`, `iotaHaltFalseDiverges`), total
     two-normal-form wrapper (`wrapIotaTotal`, `iotaTotalIff`), total
     `decidePureRTerm`, verified `CheckedDefs Complete` (`.ohs`) bridge
     (`compileCheckedMhs`, `compileCheckedIota`, `compileCheckedIotaHalt`,
     `compileCheckedIotaTotal`, `verified*`), GHC-free `dhcore-comb --verified`
     / `--wrap raw|halt|total` / `--format comb-print`, proof-carrying tests
     in `test/DepComb.hs` and `test/DepStatic.hs`, and external validation of
     verified `.comb v8.4` outputs on MicroHs `eval.c`.

---

## 7. Substructural Hilbert Calculi, One-Point Bases, System T, and Selectable Proof Certificates

Barker Iota (`--cert=iota`) remains the **default** certificate target everywhere.
Alongside Iota and MicroHs `.comb`, the `DHCore.Dep.Hilbert.*` and
`DHCore.Dep.Comb.BLC*` modules mechanize the full 4-corner substructural
Hilbert square, verified single-combinator bases, strongly-normalizing Gödel
System T combinators, John Tromp's Binary Lambda Calculus (BLC), compact
flat-step Hilbert/MM0 certificates, and compact Edinburgh LF / $\lambda\Pi$-modulo
certificates (all 100% compiler-verified `total` with `0 TyVarTrap`).

### 7.1 The 4-corner substructural square (`DHCore.Dep.Hilbert.Bracket`)

Implicational natural deduction and Hilbert combinators form an exact 4-corner
inclusion diamond indexed by variable multiplicity:

```text
                BCI  (= 1, linear: {B, C, I})
               /                             \
              ▼                               ▼
  BCK  (<= 1, affine: {B, C, K})     BCIW  (>= 1, relevant R_->: {B, C, I, W})
               \                             /
                ▼                           ▼
                SK  (>= 0, intuitionistic: {S, K})
```

| Corner | Variable use | Combinator basis | Structural rules | Deduction Theorem & Erasure |
| --- | --- | --- | --- | --- |
| `BCI` | Exactly once (`= 1`) | `{B, C, I}` | Exchange only | `deductionBCI`, `ndToHilbertBCI`, `eraseHilbertBCI` |
| `BCK` | At most once (`<= 1`) | `{B, C, K}` (`I = C K K`) | Exchange + Weakening | `deductionBCK`, `ndToHilbertBCK`, `eraseHilbertBCK` |
| `BCIW` | At least once (`>= 1`, Church $\lambda I$) | `{B, C, I, W}` (zero `K`) | Exchange + Contraction | `deductionBCIW`, `ndToHilbertBCIW`, `eraseHilbertBCIW` |
| `SK` | Unrestricted (`>= 0`) | `{S, K}` | Exchange + Weakening + Contraction | `deductionSK`, `ndToHilbertSK`, `eraseHilbertSK` |

Every constructive Deduction Theorem compiles resource-indexed natural deduction
to a typed Hilbert combinator derivation. Diamond embeddings (`bciToBCK`,
`bciToBCIW`, `bckToSK`, `bciwToSK`) and sound erasure into
`DHCore.Dep.Comb.Elim.InBasis` are proved inside the kernel.
`DHCore.Dep.Hilbert.Detachment` further proves Robinson (1965) disagreement-set
unification soundness, idempotent MGU principality, occurs-check refutation,
variable-elimination completeness, and Hindley–Meredith Condensed Detachment
(Rule D: `condensedDetachSound`, `condensedDetachPrincipal`).

### 7.2 Pure-$\beta$ single-combinator (one-point) bases and the Hindley typability contrast (`DHCore.Dep.Hilbert.LinearBasis`)

Every corner of the substructural square admits a verified single-combinator
basis whose generated combinators reduce in exact pure-$\beta$ normal form
(all 13 normal-form reductions are machine-checked in `LinearBasis.hs`):

| Basis | Single generator | Generated combinators (leaf counts) | Simple typability |
| --- | --- | --- | --- |
| `β_BCI` (`--cert=beta-bci`) | `λf. f C B I` | `B` (2), `C` (4), `I` (7) | Linearly typable (`betaBCITyped`, `inferBetaTreeBCISound` types `B, C, I`) |
| `β_BCK` (`--cert=beta-bck`) | `λf. f K* B C` | `I` (4), `K` (5), `C` (5), `B` (6) | Affinely typable (`betaBCKTyped`, `inferBetaTreeBCKSound` types `I, K, C, B`) |
| `β_BCIW` (`--cert=beta-bciw`) | `λf. f W I B C` | `W` (6), `C` (6), `B` (7), `I` (16) | Relevant $\lambda I$, zero `K` weakening |
| Rosser `ρ` (1935) | `λf. f J I I` | `I` (6), `J` (7) | Classical $\lambda I$ basis (`J = λabcd. ab(adc)`) |
| Barker `ι` (**DEFAULT**, `--cert=iota`) | `λf. f S K` | `I` (2), `K` (4), `S` (5) | **Untypable self-application**: `iotaIotaUntypable` refutes `HasNDSK [] (ι ι) a` via an occurs-check contradiction on `sizeForm` |

Unlike `ι ι`, which cannot receive any simple type in intuitionistic logic
(`iotaIotaUntypable`), every tree over `β_BCI` or `β_BCK` whose Hindley (1989)
iterated Condensed Detachment type inference succeeds carries a machine-checked
linear or affine natural-deduction proof (`inferBetaTreeBCISound`,
`inferBetaTreeBCKSound`).

### 7.3 Two-tier strongly-normalizing target for `DHCore.Dep.Logical`: Gödel System T (`DHCore.Dep.Hilbert.SystemT`)

Untyped combinator calculi (`SK + Y`, `BLC`, and `ι`) admit divergent terms
such as `Ω = (S I I)(S I I)`. For the strongly-normalizing logical fragment
(`DHCore.Dep.Logical` and strictly linear bindings), `SystemT.hs` provides a
two-tier target:

1. **Tier 1 — Strongly-normalizing Gödel System T combinators (`{S, K, Z, Succ, Rec}`, zero `Y`):**
   - `evalSysT` interprets every well-typed System T term in Gödel's (1958)
     hereditary functional model (`Sem TNat = Nat`, `Sem (TArr a b) = Sem a -> Sem b`),
     verifying primitive-recursive combinators such as `tAddTerm` and `tMulTerm`
     directly inside the kernel (`evalSysTAdd`, `evalSysTMul`).
   - `evalWhnfCert` and `evalNumeralCert` execute System T terms operationally
     and emit exact `TWhnfStepsTo` and `HaltsNat` derivations.
2. **Tier 2 — Verified embeddings into execution targets:**
   - `embedSystemTtoLam`, `embedSystemTtoMhs`, `embedSystemTtoSK`, and
     `embedSystemTtoIota` lower every numeral-certified System T computation
     into Scott lambda terms, MicroHs `.comb`, pure `{S, K}`, and Barker `ι`
     while preserving exact observable probe adequacy.

### 7.4 Verified Tromp BLC backend and semantics-preserving optimization (`DHCore.Dep.Comb.BLC`, `DHCoreHost.BLC`)

John Tromp's Binary Lambda Calculus encodes de Bruijn lambda terms directly
without combinator-abstraction blowup: `00` for `λ`, `01` for application, and
`1^(n+1) 0` for variable `n`.

* **25-bit `Y_Tromp`:** `elimYLam` lowers `LY` to
  `Y_Tromp = λf. (λx. x x) (λx. f (x x))` (`0001000110100001110011010`,
  25 bits, `yTrompBitLen`). `yTrompJoin` proves exact full-$\beta$ joinability
  (`Y_Tromp f ->^3 f (w w) <-^2 f (Y_Tromp f)`), and `elimYLamStepsJoin` lifts
  every `LamStepsTo` trace via `betaConfluentR`.
* **Exact prefix round-trip:** `blcBitLenExact` and `blcRoundTrip` prove
  `decodeBLC (encodeBLC t) == Just t` for every pure lambda term.
* **Proved-sound optimization (`compileBLCOpt`):**
  - `optLam` / `optLamIter` contracts dead (`0` uses) and linear (`1` use)
    $\beta$-redexes bottom-up without duplicating work (`optLamSound`,
    `optLamIterSound`).
  - `hoistDup` hoists identical adjacent compound arguments `(e x) x` into
    `(λh. (shift 0 e) h h) x`, preserving exact backward $\beta$-reduction
    (`hoistDupSound`, `blcOptJoin`).
  - `typedStepsToBLC` and `typedStepsToBLCOpt` compose with `typedStepsToLam`
    for end-to-end Dependent Core adequacy.

### 7.5 Compact Hilbert/MM0 and LF/$\lambda\Pi$-modulo proof certificates (`Cert.hs`, `LF.hs`)

* **`DHCore.Dep.Hilbert.Cert` (`--cert=hilbert`):** Flat reverse-indexed DAG
  proof tapes (`HSB`, `HSC`, `HSI`, `HSK`, `HSW`, `HSS`, `HSSubst`, `HSMP`,
  `HSCD` Condensed Detachment) gated across all 4 substructural tiers, verified
  by the ~60-line linear-time total checker `checkHilbertCert` with machine-checked
  soundness (`checkHilbertCertSound`) and prefix bit round-trip
  (`certBitsRoundTrip`).
* **`DHCore.Dep.Hilbert.LF` (`--cert=lf`):** Compact Edinburgh LF /
  $\lambda\Pi$-modulo proof certificates (`LFKind`, `LFFam`, `LFObj`, explicit
  $\beta$ and signature-rewrite witnesses `LOEq`/`LFEq`), verified by the
  AST-size-bounded bidirectional checker `checkLFObj` with machine-checked
  soundness (`checkLFObjSound`).

### 7.6 Unified CLI selector and stratified mix-and-match lowering (`dhcore-comb --cert=...`)

`dhcore-comb` keeps **`--cert=iota` as the default** and remains 100% GHC-free
(verified via `ldd`):

| Flag | Target | Properties |
| --- | --- | --- |
| `--cert=iota` (**DEFAULT**) | Barker `ι` (raw / `--wrap halt` / `--wrap total`) + `.comb` | 1-combinator universal basis, 1-rule evaluator |
| `--cert=blc` | Tromp BLC (25-bit `Y_Tromp`) | Direct de Bruijn bit stream, verified round-trip + `evalBLC` |
| `--cert=blc-opt` | Optimized Tromp BLC (`optLamIter 4` + `hoistDup`) | Proved-sound dead/linear contraction + duplicate hoisting |
| `--cert=beta-bci` | Linear one-point `β_BCI = λf. f C B I` | Linear (`= 1`) prefix bit-code, simply typable |
| `--cert=beta-bck` | Affine one-point `β_BCK = λf. f K* B C` | Affine (`<= 1`) prefix bit-code, simply typable |
| `--cert=beta-bciw` | Relevant one-point `β_BCIW = λf. f W I B C` | Relevant (`>= 1`, zero `K`) prefix bit-code |
| `--cert=system-t` | Gödel System T (`S, K, Z, Succ, Rec`) | Strongly normalizing, no general fixpoint `Y` |
| `--cert=hilbert` | Flat-step Hilbert / MM0 DAG certificate | Linear-time `checkHilbertCert` + prefix bit-code |
| `--cert=lf` | Compact $\lambda\Pi$ / LF certificate | Bidirectional `checkLFObj` with explicit $\beta$/rewrite witnesses |
| `--cert=auto` | Stratified mix-and-match per-binding selector | Classifies each binding to strongest tier (`β_BCI` → `β_BCK` → `β_BCIW` → `SystemT` → `BLC-opt` / `ι`) |

### 7.7 Exact measured bit-size comparison (`BLC` vs `BLC-opt` vs Barker `ι` vs MicroHs `.comb`)

Measured directly from the verified kernel (`test/DepHilbert.hs`) and the
GHC-free `TestComb` proof-to-combinator suite (`accepts` mini Core type-checker):

| Program | `BLC` (raw) | `BLC-opt` | Barker `ι` (leaves / prefix bits) | MicroHs `.comb` | `BLC-opt` vs `ι` |
| --- | --- | --- | --- | --- | --- |
| `id` (`\x -> x`) | `4` bits | `4` bits | `2 ι` (`3` bits) | `1` node | `0.75×` |
| `not` | `21` bits | `21` bits | `138 ι` (`275` bits) | `5` nodes | **`13.1×` smaller** |
| `not True` | `29` bits | **`7` bits** | `144 ι` (`287` bits) | `7` nodes | **`41.0×` smaller** |
| `plus` (recursive `EFix`) | `72` bits | **`64` bits** | `407 ι` (`813` bits) | `23` nodes | **`12.7×` smaller** |
| `plus 1 2` | `114` bits | **`106` bits** | `595 ι` (`1,189` bits) | `39` nodes | **`11.2×` smaller** |
| `proof-to-blc`: `accepts ((\x:Bool. x) True)` | `648` bits (`84` steps) | **`581` bits** (`75` steps) | `7,318 ι` (`14,635` bits, `15,222` steps) | `120` steps | **`25.2×` smaller (`203×` fewer steps)** |
| `proof-to-blc`: `accepts (True True)` | `618` bits (`34` steps) | **`547` bits** (`29` steps) | `7,078 ι` (`14,155` bits, `5,704` steps) | `48` steps | **`25.9×` smaller (`197×` fewer steps)** |

### 7.8 Track 2 — Cantor pairing, verified Busy Beaver bounds (`BB_BLC` / `BB_ι`), and self-bootstrapping Hilbert checker

Three additional kernel modules (`DHCore.Dep.Hilbert.CantorSyntax`,
`DHCore.Dep.Hilbert.Cantor`, `DHCore.Dep.Hilbert.EnumeratorSyntax`,
`DHCore.Dep.Hilbert.Enumerator`) and the GHC-free host driver
`importer/DHCoreHost/Track2.hs` connect the verified combinator backends
directly to Gödel incompleteness, Busy Beaver consistency thresholds, and
self-bootstrapping proof verification:

1. **Division-free Cantor pairing and recursive syntax bijections (`Cantor.hs`):**
   - `pair m n = triNum (m + n) + m` pairs natural numbers along antidiagonals.
   - `unpair` advances one diagonal step per `Succ` without division or square
     roots, proving both `unpairPair` and `pairUnpair` constructively.
   - Strict bounding inequalities (`lePairL`, `lePairR`, `leUnpairL`,
     `leUnpairR`) justify fuel-bounded two-sided bijections into `Nat` for
     `BetaTree`, `Form`, and `List Nat` (`decodeEncode*` and `encodeDecode*`).
2. **Verified Hilbert First-Order Logic contradiction enumerator for `PA` and `ZF` (`Enumerator.hs`):**
   - Mechanizes classical Hilbert First-Order Logic (`FBot`, `FEq`, `FMem`,
     `FImp`, `FAll`; logical schemes `K`, `S`, `DNE`, `UI`, `AllImp`, `AllVac`,
     and equality axioms; rules `PMP` and `PGen`) for three theories:
     * `ThInconsistent`: `{0 = 0, (0 = 0) -> Bot}` (compile-time witness
       `inconsistentHaltsAt5 :: haltsAt ThInconsistent 5 :~: True = Refl`).
     * `ThPA`: Peano Arithmetic (6 algebraic axioms plus the full first-order
       induction scheme `paInductionSchema`).
     * `ThZF`: Zermelo–Fraenkel Set Theory (Extensionality, Empty Set, Pairing,
       Union, Power Set, Infinity, and Foundation plus the full Separation and
       Replacement schemes).
   - Proves two-way equivalence (`haltsAtSound` and `haltsAtComplete`):
     `DerivesFOL th FBot` holds if and only if there exists `n :: Nat` with
     `haltsAt th n == True`.
   - `DHCoreHost.Track2.folSearchExpr` encodes the exact Cantor-dovetailing
     search as a closed Dependent Core `Expr` certified by
     `DHCore.Dep.Force.accepts` and `decidePureRTerm`, then lowers it through
     `compileBLC`, `compileBLCOpt`, `compileMhs`, `compileIota`, and
     `compileIotaHalt`. Assuming `Con(PA)` (resp. `Con(ZF)`), the compiled
     search term does not halt, yet `PA` (resp. `ZF`) cannot prove its
     non-halting by Gödel's Second Incompleteness Theorem.
3. **Self-bootstrapping flat-step Hilbert checker (`DHCoreHost.Track2.hilbertSelfBootstrapExpr`):**
   - Encodes the flat-step Hilbert checker (`checkHilbertCert`) as a closed,
     kernel-certified Dependent Core program applied to a 6-step `{S, K}` +
     `HSSubst` + `HSMP` DAG proof of `a0 -> a0` (plus a mismatched-MP negative
     control).
   - Lowers the certified checker directly into MicroHs `.comb`, Tromp `BLC` /
     `BLC-opt`, Barker `ι`, and `wrapIotaHalt`, and executes it live across all
     evaluators.

#### Exact Track 2 measurements (`TestComb`)

Every program below passes `DHCore.Dep.Force.accepts` and `decidePureRTerm`
before lowering:

| Closed Dependent Core Program | `BLC` (raw) | `BLC-opt` | Barker `ι` (raw leaves / bits) | Barker `ι` (`wrapIotaHalt` leaves / bits) | MicroHs `.comb` | Live execution (`RTerm` / `Comb` / `BLC-opt` / `ι` / `ι-halt`) |
| --- | --- | --- | --- | --- | --- | --- |
| `FOL-Inconsistent` (`{0=0, 0=0 -> Bot}`) | `9,834` bits | `9,838` bits | `108,617 ι` (`217,233`b) | `108,636 ι` (`217,271`b) | `5,625` nodes | Halts at Cantor index `5` -> `True` / `ι` (`1,182` / `752` / `70,142` steps) |
| **`FOL-PA` (`BB(PA)` upper bound)** | `11,167` bits | **`11,128` bits** | `121,067 ι` (`242,133`b) | **`121,086 ι` (`242,171`b)** | `6,283` nodes | Halts iff `PA` is inconsistent (`21.8×` smaller in `BLC-opt` than `ι`) |
| **`FOL-ZF` (`BB(ZF)` upper bound)** | `19,147` bits | **`19,119` bits** | `187,148 ι` (`374,295`b) | **`187,167 ι` (`374,333`b)** | `9,613` nodes | Halts iff `ZF` is inconsistent (`19.6×` smaller in `BLC-opt` than `ι`) |
| `Hilbert-SelfBootstrap` (valid 6-step `a0 -> a0`) | `2,210` bits | **`2,100` bits** | `22,515 ι` (`45,029`b) | `22,534 ι` (`45,067`b) | `867` nodes | Live `True` / `ι` (`930` / `828` / `47,885` steps; `21.4×` smaller in `BLC-opt`) |
| `Hilbert-SelfBootstrap` (invalid MP control) | `1,787` bits | **`1,700` bits** | `19,113 ι` (`38,225`b) | `19,132 ι` (`38,263`b) | `699` nodes | Live `False` (`150` / `94` / `18,755` steps) |

---

## 8. References

* **Substructural Hilbert calculi, Condensed Detachment, unification, and one-point bases:**
  * J. Barkley Rosser, *"A Mathematical Logic Without Variables"*, Annals of
    Mathematics 36(1), 127–150 (1935).
    [DOI: 10.2307/1968669](https://doi.org/10.2307/1968669)
  * Carew A. Meredith, *"Single Axioms for the Systems (C, N), (C, 0) and (A, N)
    of the Two-Valued Propositional Calculus"*, Journal of Computing Systems
    1, 155–164 (1953).
  * Kurt Gödel, *"Über eine bisher noch nicht benützte Erweiterung des finiten
    Standpunktes"*, Dialectica 12, 280–287 (1958) (System T).
    [DOI: 10.1111/j.1746-8361.1958.tb01464.x](https://doi.org/10.1111/j.1746-8361.1958.tb01464.x)
  * J. Alan Robinson, *"A Machine-Oriented Logic Based on the Resolution
    Principle"*, Journal of the ACM 12(1), 23–41 (1965).
    [DOI: 10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
  * William W. Tait, *"Intensional Interpretations of Functionals of Finite
    Type I"*, Journal of Symbolic Logic 32(2), 198–212 (1967).
    [DOI: 10.2307/2271658](https://doi.org/10.2307/2271658)
  * J. Roger Hindley, *"BCK-Combinators and Linear λ-Terms Have Types"*,
    Theoretical Computer Science 64(1), 97–105 (1989).
    [DOI: 10.1016/0304-3975(89)90100-X](https://doi.org/10.1016/0304-3975(89)90100-X)
  * J. Roger Hindley and David Meredith, *"Principal Type-Schemes and Condensed
    Detachment"*, Journal of Symbolic Logic 55(1), 90–105 (1990).
    [DOI: 10.2307/2274956](https://doi.org/10.2307/2274956)
  * Robert Harper, Furio Honsell, and Gordon Plotkin, *"A Framework for
    Defining Logics"*, Journal of the ACM 40(1), 143–184 (1993) (Edinburgh LF).
    [DOI: 10.1145/138027.138060](https://doi.org/10.1145/138027.138060)
  * Denis Cousineau and Gilles Dowek, *"Embedding Pure Type Systems in the
    Lambda-Pi-Calculus Modulo"*, TLCA 2007, LNCS 4583, 102–117 (2007).
    [DOI: 10.1007/978-3-540-73228-0_9](https://doi.org/10.1007/978-3-540-73228-0_9)
  * Mario Carneiro, *"Metamath Zero: Designing a Theorem Prover Prover"*,
    CICM 2020, LNCS 12236, 71–88 (2020).
    [arXiv:1910.10703](https://arxiv.org/abs/1910.10703)
* **Combinatory logic, bracket abstraction, and MicroHs:**
  * Moses Schönfinkel, *"Über die Bausteine der mathematischen Logik"*,
    Mathematische Annalen 92, 305–316 (1924).
    [DOI: 10.1007/BF01448013](https://doi.org/10.1007/BF01448013)
  * Haskell B. Curry and Robert Feys, *Combinatory Logic*, Volume I,
    North-Holland (1958).
  * D. A. Turner, *"A New Implementation Technique for Applicative Languages"*,
    Software—Practice and Experience 9(1), 31–49 (1979).
    [DOI: 10.1002/spe.4380090105](https://doi.org/10.1002/spe.4380090105)
  * Simon L. Peyton Jones, *The Implementation of Functional Programming
    Languages*, Prentice Hall (1987), Chapter 16 (SK combinators and bracket
    abstraction).
  * Oleg Kiselyov, *"λ to SKI, Semantically"*, FLOPS 2018, LNCS 10818, 33–50
    (2018).
    [DOI: 10.1007/978-3-319-90686-7_3](https://doi.org/10.1007/978-3-319-90686-7_3)
  * Lennart Augustsson, *MicroHs: Haskell compiler using combinators*,
    [github.com/augustss/MicroHs](https://github.com/augustss/MicroHs)
    (`src/MicroHs/Abstract.hs`, `src/MicroHs/EncodeData.hs`,
    `src/MicroHs/ExpPrint.hs`, `src/runtime/eval.c`).
* **Scott encoding of algebraic datatypes:**
  * Dana Scott, *"A System of Functional Abstraction"* (unpublished lecture
    notes, UC Berkeley, 1962).
  * Torben Æ. Mogensen, *"Efficient Self-Interpretation in Lambda Calculus"*,
    Journal of Functional Programming 2(3), 345–364 (1992).
    [DOI: 10.1017/S0956796800000423](https://doi.org/10.1017/S0956796800000423)
* **One-point combinator bases, Iota, and binary combinators:**
  * Raymond Smullyan, *To Mock a Mockingbird*, Knopf (1985).
  * Jeroen Fokker, *"The Systematic Construction of a One-Combinator Basis for
    Lambda-Terms"*, Formal Aspects of Computing 4(6), 776–780 (1992).
    [DOI: 10.1007/BF03180572](https://doi.org/10.1007/BF03180572)
  * Chris Barker, *"Iota and Jot: the simplest languages?"* (2001),
    [Internet Archive](https://web.archive.org/web/20181024173237/http://www.nyu.edu/projects/barker/Iota/).
  * John Tromp, *"Binary Lambda Calculus and Combinatory Logic"*, in
    *Randomness and Complexity, From Leibniz to Chaitin*, World Scientific,
    237–260 (2008).
    [DOI: 10.1142/9789812770837_0014](https://doi.org/10.1142/9789812770837_0014)
* **Cantor pairing, Gödel incompleteness, and Busy Beaver unprovability thresholds:**
  * Georg Cantor, *"Ein Beitrag zur Mannigfaltigkeitslehre"*, Journal für die
    reine und angewandte Mathematik 84, 242–258 (1878).
  * Kurt Gödel, *"Über formal unentscheidbare Sätze der Principia Mathematica
    und verwandter Systeme I"*, Monatshefte für Mathematik und Physik 38,
    173–198 (1931).
  * Tibor Radó, *"On Non-Computable Functions"*, Bell System Technical Journal
    41(3), 877–884 (1962).
    [DOI: 10.1002/j.1538-7305.1962.tb00480.x](https://doi.org/10.1002/j.1538-7305.1962.tb00480.x)
  * Adam Yedidia and Scott Aaronson, *"A Relatively Small Turing Machine Whose
    Behavior Is Independent of Set Theory"*, Complex Systems 25(4), 297–328
    (2016). [arXiv:1605.04343](https://arxiv.org/abs/1605.04343)
  * Stefan O'Rear, *"metamath-turing-machines: A 748-state Turing machine
    independent of ZFC"* (2017).
  * Johannes Riebel, *"The Undecidability of BB(745)"* (2023).
* **Call-by-need semantics and adequacy:**
  * John Launchbury, *"A Natural Semantics for Lazy Evaluation"*,
    POPL 1993, 144–154.
    [DOI: 10.1145/158511.158618](https://doi.org/10.1145/158511.158618)
  * Zena M. Ariola and Matthias Felleisen, *"The Call-by-Need Lambda Calculus"*,
    Journal of Functional Programming 7(3), 265–301 (1997).
    [DOI: 10.1017/S0956796897002724](https://doi.org/10.1017/S0956796897002724)
  * Peter Sestoft, *"Deriving a Lazy Abstract Machine"*,
    Journal of Functional Programming 7(3), 231–264 (1997).
    [DOI: 10.1017/S0956796897002712](https://doi.org/10.1017/S0956796897002712)
  * John Maraist, Martin Odersky, and Philip Wadler, *"The Call-by-Need Lambda
    Calculus"*, Journal of Functional Programming 8(3), 275–317 (1998).
    [DOI: 10.1017/S0956796898003037](https://doi.org/10.1017/S0956796898003037)
  * Joachim Breitner, *"The Adequacy of Launchbury's Natural Semantics for Lazy
    Evaluation"*, Journal of Functional Programming 28, e2 (2018); Isabelle/HOL
    formalization in [arXiv:1405.3099](https://arxiv.org/abs/1405.3099).
    [DOI: 10.1017/S0956796817000144](https://doi.org/10.1017/S0956796817000144)
* **Dependent Core, type erasure, and verified extraction:**
  * Richard A. Eisenberg, *Dependent Types in Haskell: Theory and Practice*,
    PhD thesis, University of Pennsylvania (2016), Chapter 5 (Pico).
    [arXiv:1610.07978](https://arxiv.org/abs/1610.07978)
  * Stephanie Weirich, Antoine Voizard, Pedro Henrique Azevedo de Amorim, and
    Richard A. Eisenberg, *"A Specification for Dependent Types in Haskell"*,
    ICFP 2017 (System DC and type erasure).
    [DOI: 10.1145/3110275](https://doi.org/10.1145/3110275)
  * Yiyun Liu and Stephanie Weirich, *"Dependently-Typed Programming with
    Logical Equality Reflection"*, ICFP 2023 (System DE).
    [DOI: 10.1145/3607852](https://doi.org/10.1145/3607852)
  * Mario Carneiro, *"Lean4Lean: Verifying a Typechecker for Lean, in Lean"*
    (2024). [arXiv:2403.14064](https://arxiv.org/abs/2403.14064)
  * Matthieu Sozeau, Simon Boulier, Yannick Forster, Nicolas Tabareau, and
    Théo Winterhalter, *"Coq Coq Correct! Verification of Type Checking and
    Erasure for Coq, in Coq"*, POPL 2020 (MetaCoq).
    [DOI: 10.1145/3371076](https://doi.org/10.1145/3371076)
  * Abhishek Anand, Andrew Appel, Greg Morrisett, Zoe Paraskevopoulou, Randy
    Pollack, Olivier Savary Belanger, Matthieu Sozeau, and Matthew Weaver,
    *"CertiCoq: A Verified Compiler for Coq"*, CoqPL 2017.
  * Ramana Kumar, Magnus O. Myreen, Michael Norrish, and Scott Owens,
    *"CakeML: A Verified Implementation of ML"*, POPL 2014, 179–191.
    [DOI: 10.1145/2535838.2535841](https://doi.org/10.1145/2535838.2535841)
