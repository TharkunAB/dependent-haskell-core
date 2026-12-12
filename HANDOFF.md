# Handoff (2026-12-12)

## Current priorities

Continue the Core extensions in Slice 9. Slice 12c covers the four
tiers for opaque chains with one immediate predecessor per caller.
The simulation starts from a finite source reduction.

Check each leading family slot kind under the preceding slots.
For example, a second function can return `Tag (step b)` when the
first slot supplies `step`. Use the source table and the Core body
from the same compiler invocation. An older interface can have the
same name and type with a different body.

For a concrete reduction under `'MkTag`, the importer uses `CoCall`
and two beta steps to change one index while keeping the fields fixed.
The field types must be closed. Leave the fixed-parameter `CoPro`
rule in place.

A retained sum can bind one ordinary type parameter in addition to
the runtime witness. For example, `packListVec :: [a] -> SomeVec a`
returns a length and a vector indexed by that length. Reading the
length can leave the vector unevaluated. At `-O2`,
supply the checked `Data.List.Dependent` artifact for `size`.
The same family can serve both `Bool` and `Nat` element types.
A dependent result that uses `GHC.Sigma.first` still needs the
projection body.

A sum can also capture one value of a closed datatype. When a
retained branch returns a pair indexed by its scrutinee, the
importer uses the actual branch equality in the direction required
by the cast. In `unOpCatSpec`, the pair returns a morphism of type
`hom b a`. Keep the four earlier arguments fixed while changing
the index from the reconstructed constructor to the original input.
The importer also handles a newtype over two nested pairs in a
reduced isomorphism example. Each pair has its own declaration.
The inner family must belong to the outer family. When replaying
`GenCatIso`, check the two inverse laws separately. The current
import of `MorEq` under abstract binders stops at the `Type`
pattern of its `Hask` equation.

For open families, keep the exact live declaration check when using
linked artifacts. The closed datatype specialization checks the
concrete preorder example. The terminal category's composition proof
checks the operand equality even though the result ignores the operand.
The Boolean Heyting algebra checks with both nominal parameters fixed
and the relation parameter still open. Compare every field on reuse.
For `CatObj HaskCat Bool` and `CatObj HaskCat (Maybe Bool)`,
compare the native equation and both endpoints before checking the
normalized proof. A change to the selected dictionary must invalidate
a linked use. Compare a changed complete table separately.
For `CatObj HaskCat a`, look up the exact binder of `a` before
applying the same equation. The actual Functor module uses this
constraint in dictionary methods and their generated helpers.
The abstract classifier case still needs a representation for kind
arguments and repeated classifier variables.

One and Many dereference require a ready application spine, an
evaluated right-hand side and ordinary lambda usage evidence for
both the right-hand side and the complete body. Forcing preserves
typing and a usage bound when the caller supplies the corresponding
step for the right-hand side. The open example supplies each step
and reaches a lambda under three lets. A live parent may contain a
spent child. A spent parent can lift a checked child step when
the spent binder keeps zero usage. The same four-step example now
uses each previous typed result at One and at Many. For nested lets
with ordinary lambda bodies,
`preserveNeedLift` moves the inner binding out with grade `p · q`.
It preserves the level of each variable when shifting the outer
grade under the new binder. The open test uses two distinct
multiplicity variables and checks the exact charge before and
after the step.

A function step preserves the argument of an ordinary or retained
application. The retained result instantiates the codomain with that
same argument. Moving a let outside the application shifts the
argument one slot deeper. The proof preserves the lexical level of
each variable in the argument grade.

For a case, a step on the scrutinee leaves the arms unchanged. A
retained case also requires a checked equality between the old and
new scrutinees. Compose that equality with the original index proof.
A runtime step alone gives no such equality. For matchability,
the selected arm stays within the join of the two usage vectors.

An ordinary match can select a nullary constructor or a constructor
with one lifted field. A retained match can select a constructor with
any number of lifted fields. The constructor and the arm must have
the same tag. The proof applies each field in order and updates the
types of the remaining fields. The retained target then applies the
original coercion. Each field charge stays within the product of the
case grade and the instantiated field grade. Captured variables stay
within the join of the arm usages.

A typed demand path can traverse applications, let bodies, demanded
right-hand sides, both integer operands and five kinds of case
scrutinee. Each case keeps the tracked slot. Entering a let body increments the slot. The proof
excludes a second demand for a spent One cell along these paths.
It requires a typed path. Arbitrary erased syntax does not supply one.

For machine integer addition, check both operands at `Many`.
The right operand can step once the left operand is a literal.
Two literals add at the recorded target width. The importer can
check this operation under two `I#` matches. A function with an
unboxed `Int#` argument still needs a rule for its domain.

The library module `Data.Automata.ECTA.Dependent` checks finite
tree languages with path equalities. Use `decideAccepts` to decide
membership and `enumerate` for the list with its proofs. The model
does not include recursion, weights or solver guards.

Report self-import coverage and totality separately. Compare the same
modules and optimization levels.

## Earlier state on 2026-12-09

- **Status (2026-12-09, evening) — paused:** Matti paused the project to save usage. Batch 6 is merged into `main` and pushed. Every team agent is parked with a final handoff note (local). Funext stays the priority when work resumes; PLAN.md, Slice 15, "What funext depends on", gives the order. Slice 13 gives the logical fragment the structure of a category with families and a realizability model over our combinators. Slice 14 goes from our combinators to a realizability topos and holds the local library `dhcore-lib`.
- **Integration head:** `main` = batch 6 plus this update. CHECKPOINT batch 6 (gated as `0e9dc3e`; the later commits change only PLAN.md and HANDOFF.md), compiler `40e2eb9827`: totality 357 kernel modules, 21,313/21,313 total, 0 unknown, 0 partial, 0 assumed (405 dictionary entries not counted); full gate 1,251/1,251 kernel tests at -O0 and -O2, all phases PASS, 0 FAIL; self-host 2,565 checked, 0 failed, 2,081 mutated rejected. Batch 6 holds: D1 steps 1 to 3 (the recursion rule `LTyFixNat` for recursor-shaped fixed points over `Nat`, with its closed, open and erasure cases; the shape check `natFixParts`); 13b-5 complete (erasure soundness at Level 1, `eraseProofCasesL`); 11c premises for `Co_Coherence`, `Co_Con`, `KCRefl` and `Co_Refl`, and an importer fix that wraps shared-group calculations in `Proxy`; 14c done (slice categories, both adjunctions and the LCCC record at `NatLECat`); the importer for type lambdas with dependent binders; libmove's slice 9 follow-ups; three compiler repros.
- **Directive (Matti, 2026-12-09): conserve usage, then pause.** No new slices. When work resumes, funext has priority; expect several iterations. Deferred: 14d to 14h, transformer T4a, D2 (parked), D1 steps 5b to 5d, the `SortedHyp` discharge (13b-4b, four slices, see PLAN), and the remainder of 11c (PLAN, 11c).
- **Traps (2026-12-09):**
  - Fixed in the compiler `c8aa43fb34` (promoted 2026-12-09): a cold totality run with 8 jobs ran out of memory (over 30G). The compiler evaluated a call in a type with a 10 s wall-clock timeout and then fell back to a symbolic reduction that did not end (`checkLens` in `Data.Transformer.Compile.Example.Dependent`). Now closed evaluation in types has no time limit. After 10 s the compiler prints a notice (not a warning) and goes on; an interrupt or heap exhaustion stops the compile. Expect one notice for `checkLens` under load. `DHCORE_JOBS=1` is no longer needed.
  - The reporter compiles every file under `src/`, tracked or not, so keep drafts outside `src/`.
  - A nullary function such as `unitBody` does not reduce in types; write `DummyK` out in full.
  - A wrapper whose result is a stuck call does not reduce in types in its own module; a call from another module reduces.
- **Limit of the totality count (Matti, 2026-12-09: record it, do not fix it now):** "0 unknown, 0 partial, 0 assumed" covers ordinary bindings only. The methods of class instances are counted apart as "dictionary entries" and are not in the 0/0/0. Most of them are derived `Show` and `Eq`, but some are proofs (for example the instance that holds the slice-category laws at `NatLECat`). So a proof inside an instance can be partial and still pass the gate. Until the reporter checks instance methods, check proof instances by hand (`-ddump-totality` on the module).
- **License (Matti, 2026-12-09):** this repository and `dhcore-lib` are MIT (root `LICENSE`, `dhcore-lib/LICENSE`). The sibling `dependent-libraries` packages are BSD-3-Clause; Matti wants `dependent-math` on MIT. That change belongs to the owner of `dependent-libraries`, not to this repository.
- **Work when the project resumes (each agent kept a local handoff note in `handoff/<agent>.md` with its state, traps and next steps):**
  - Funext, in order (PLAN.md, Slice 15): D1 step 4a is done on branch `team/cwf-d1` at `bde4092`, not yet in `main` (fast gate and totality green; the full gate is still owed). `recognizeLogicalBinding` gives `LTyFixNat` to a fixed point at the head of a binding: the imported `plus` of `DepPlus` gets it at -O0 and -O2, and `half` gets none (gate phase for `DepPlus --check-logical`); nested fixed points fail closed. Next: integrate 4a, then D1 step 4b (the retained forms for `plusZ`; plan first), D1 step 5a (any first-order datatype); the paper model (section 11 of the local model note: alignment with the landed rule, lemma MA, the plan for the kernel funext coercion, and whether its proof needs coercion regularity, C.44); then the kernel funext coercion, the importer, and the fork's promotion of its funext branch.
  - The compiler `c8aa43fb34` is promoted (2026-12-09). The fork's regate on `main` at `99ef92a` is green: full gate, self-host 2,565 checked, 0 failed; totality with 8 jobs, 357 modules, 21,313/21,313, 0 unknown, 0 partial, 0 assumed. The repro checker on `c8aa43fb34` gives 15 REPRODUCES and 48 CHANGED. A CHANGED repro is either fixed (for example `ListLitCert` now compiles) or fails with another error (for example `PromotedRetainedField` now gives GHC-83865 in place of GHC-83605). Next: sort each CHANGED repro into fixed or changed, update its header and its marker, and remove the workarounds in the kernel that a fix makes unnecessary.
  - 13b-4b: discharge `SortedHyp` (four slices, PLAN 13b-4b).
  - The coordinator integrates: cherry-pick in batches, full gate (at least 20G; the self-host phase needs 24G), totality, cabal, fast-forward.
- **`main`:** pushed to `origin` on 2026-12-09 (batches 2 to 6).
- **Verified totals on `e59f8a4`:** **`219` kernel modules, `18,890/18,890` total (`100.00%`, `0` unknown, `0` partial, `0` assumed; `11,384/11,384` source-named)**; **`1,128/1,128`** kernel tests at `-O0` and `-O2` (`-dcore-lint -dstg-lint`); **`2,542/0`** live self-host (`2,058` mutated rejected across `65` distinct modules / `90` runs); `DepLogicalMode.hs` `10/10` (`0` outside) & `DepSized.hs` `11/11` (+ fail-closed `widenSListPhase2` `sizeSubCov#`) at `-O0`/`-O1`/`-O2` + GHC-free `.ohs` v10; `0 TyVarTrap`; `0 libHSghc` on all 5 standalone host binaries.
- **Next up after Slices 13 and 14 (or between them, as Matti decides):** **Merge #25b** (Slice `10c` Phase 2: `SizeSubCov`/`SizeSubContra`/`ECloseCo` + `.dhs` surface syntax), **Priority #4** (`Linear` <-> `Substructural` + tiered `ζ`/`κ`/`ρ`/`ι` batches), and **Slice `9c`** (Form A `patternArgs`).

## In flight (update this section at each integration)

The normalized family controls now check the result kind and the
registered endpoint separately.

Slice 9e checks the wrapped echo worker from the GHC API at `-O0` and
`-O2`. The standalone `-O0` driver retains a call to `(>>=)`. Compile
with `-fwrite-if-simplified-core` to inspect the actual selector,
dictionary and worker. The check compares package usages with the
loaded interfaces. A plain interface supplies no stored body.
Both paths check that the write uses the character and the state
token from the read. The trace proof assumes separate relations for
the two `System.IO` callbacks.

Slice 12c verifies the typed Many-let prefix, canonical group bytes and
One links. `MixedLet` relates the recomputed source to the decoded
application at each verified predecessor slot. The checker compares the
source endpoint with typed let replay. The weak-head simulation covers
these decoded applications before optimization. See `PLAN.md` for the
scope of both checks.

### Earlier work before Slices 13 to 15

- **Core & Slices landed on `main`:**
  - **Slice `9b` complete (`2ef0779`, `924bcfa`):** `KCo`, unified `CoAllD`/`RCoAllD`, `CoLam`/`CoCLam`/`CoFix`/`CoLet`/`CoAbsurd`, and `.ohs` v8 (`Surface/*` lossless `.ohs v8 <-> .dhs`).
  - **Slice `9f` Phases 1, 2a, and 2b (`47d4fd9`, `48ad72d`, `2b85207`):** standalone `DHCore.Dep.Linear.*` (`Mult`, `Usage`, `Preserve`, `CallByNeed`, `ScopedSelector`, `Consistency`), graded multiplicities across Dependent Core (`TMultiplicity`/`TMult*`/`EMult*`, non-symmetric `SubMultCo`/`ESubMult`, `LetIndexOk`, `DHCore.Dep.Linear.Bridge`, `.ohs` v9, lossless `.dhs` multiplicities, `DepImport` multiplicity + directed `SubMultProv` translation), `DHCore.Dep.Linear.TypedUsage` (`TypedUsageOk` layered over `HasType`), `--check-linear`, `mutateLinear`, `importer/examples/DepLinear.hs` (45/45 at `-O0`/`-O1`/`-O2`), real `dependent-linear` verification (`114/0` at `-O0`, `87/0` at `-O2`, fail-closed `coerceSubMult`), lazy binder-shift proof transport in `Desc.hs`/`Indexed/Desc.hs`/`Syntax/DescLaws.hs`, and `hiVersion 88` `DepImport.hs` `trRetVis` compatibility.
  - **Slices `10a-1`, `10a-2`, and `10b` (`e0bd73f`, `99ff9d7`):** `DHCore.Dep.Logical.*`, `DHCore.Dep.Sized.*`, and `DHCore.Dep.SystemDE.*`, plus cross-subsystem call-by-need composition proofs with `DHCore.Dep.Linear`.
  - **Slice `10c` Phase 1 — Elevated `-XLogicalTypes` & `-XSizedTypes` in Dependent Core (`6226ab6..e59f8a4`, Merge #25, 6 atomic commits, 177 files `+25,369/-6,508`):**
    - Static `TermMode = ModeP | ModeL` across `TArr`/`TAll`/`TPi`/`ELam`/`ELamR`/`ETLam` and congruence coercions with strict coercion mode invariance (`ApartArrMode`, `ApartAllMode`, `ApartPiMode` in `Complete.hs`).
    - Elevated AVW17 two-kind size algebra (`TSize`, `TExtSize`, `TSize0`, `TSizeUp`, non-injective `TSizeMax`, `TSizeFin`, `TSizeInfty`, bounded-LHS `TSizeLt`, `TSizeLe`, `TSizeSub`, `TDelayed`, `TSizeArr`, `ZeroBitRep`), coinductive declarations (`MkCoDecl` via `LookupAlg`), `SSizeOrd` constructor slots, `SizeOrdEv` (all 27 GHC rules, no symmetry), `SizeSubEv` (`SubRefl`, `SubTrans`, `SubFun`, `SubDelay`), and `EDelay`/`EForce`/`ECoerceSize` with full `Step`/`Preserve`/`Progress`/`EraseThm`/`Check`/`AppendixC.Strengthen` support (using `kindStrengthenShiftEq` in `Check.synthScoped` to preserve `threadPreserverTerminates`).
    - `DHCore.Dep.Logical.ModeCheck`: 100%-total `ModeOk` overlay (`noFixInLogicalMode`, `noCoDeclInLogicalMode`) bridging directly into `DHCore.Dep.Hilbert.SystemTCompile` (`logicalModeToSystemTSN`/`logicalModeExtToSystemTSN` -> `SNT`).
    - `DHCore.Dep.Sized.CoreBridge`: ordinal soundness into `dependent-math` U7 `NatInf` (`sizeOrdSound`, `checkSizeOrdSound`, `size0NotLtSize0`, `inftyNotLeFin`) and in-kernel `declSizeVariances` over Core `Sig`.
    - `.ohs` v10 (rejecting v1/3/4/5/6/7/8/9, reserving `NSubCovReserved`, `NSubContraReserved`, `NECloseCoReserved` for Merge #25b), fail-closed `.dhs` renderer on `%L`/`Size`, and `DepImport` translation of real GHC `-XLogicalTypes` (`DepLogicalMode.hs` `10/10`) and `-XSizedTypes` (`DepSized.hs` `11/11`, failing closed on Phase-2 `sizeSubCov#`/`sizeSubContra#`/`closeCo#`), plus `test/DepElevated.hs`.
  - **Upstream `U1`–`U7` adoption & simplification (`011d57d..ed955c7`, Merge #24, `-571` net LOC):** Adopted `dependent-base-0.1.4.0` (`U1` `natEq*`, `U2a` `Found`/`NatTable` including zero-alloc `Check.hs` `lookupDecl`) and `dependent-math-0.4.0.1` (`U3` `Neq`/thinning bridges, `U4` `Data.Syntax.DeBruijn.Dependent` retiring `DHCore.Dep.Desc1` `-551` LOC, `U5` `Data.Codec.PrefixBit.Dependent` across BLC/Cert/LFDag, `U6` `StarR`/`JoinR`/`detStarToNF`, `U7` `NatInf` retiring `ExtOrd` in `Sized/*` plus verified `IsBoundedJoinSemilattice`/`IsOrderedMonoid`/`IsPreorderedSemiring` instances in `Linear/Mult.hs`).
  - **Performance & tooling (`3b37c3d`, `a42c51e`, `c1f2e94`, `3ed760d`, `ecc70d5`, `9441f01`, `9296a9f`, `7ccf64c`):** `-O2` gate parallelization and warm `_build` seeding, 4-rule general cast fusion, importer and kernel fast paths (`FreshTyFlag`, direct `Eq`, `NatTable`, `evalFast`), live `../dependent-libraries` default with zero `DEPENDENT_*` overrides, `Opt_EraseTotalProofs` disabled during zero-trust Core extraction, and `RawWithheld` updated for `hiVersion 89`'s CSE withholding barrier.
  - **Combinators, PCC, and proof-carrying certificates (`3e649ee`, `e027c2d`, `d319072`, `0403426`, `503ee30`, `c5f1527`, `39689e7`, `a90d56f`, `d3c2aa3`, `18a4ccc..7544a46`):**
    - Substructural Hilbert bases `ζ / κ / ρ / ι`, BLC, self-evaluating identity-framed binary bitstreams (`I_basis payload`), and standalone `scripts/render-htree.hs` SVG renderer.
    - Verified WHNF-preserving substructural abstraction (`DHCore.Dep.Hilbert.Substructural{Syntax,}`) wired live into `BLC.hs` (`containsYTromp` deleted).
    - Typed System T fragment compiler (`DHCore.Dep.Hilbert.SystemTCompile{Syntax,Core,SN,}`) wired live into `dhcore-comb --cert=system-t` (`10/10` `DepTag.ohs` verified, negative controls fail closed) with full **Strong Normalization** (`SNT = Acc (Flip FullTStep)`, `SNTOpen`, `sysTStronglyNormalizes`, `compileSystemTSN`/`compileSystemTExtSN`) following Sebastián Urciuoli (2023, EPTCS 376 / arXiv:2303.13258).
    - Flat DAG LF checker (`DHCore.Dep.Hilbert.LFDag{Syntax,}`) and linear single-pass reflection theorem (`DHCore.Dep.Hilbert.LFReflect*`) wired into `--cert=lf`.
    - Self-bootstrapping unmodified `checkLFDag` compiled to `.blc` (`1,992 B` verified / `858 B` host), `.iota` (rendered to valid H-tree SVG), and `.comb`, executed live in `evalBLC` and external MicroHs `eval.c` on Hilbert, Core `id`, and real `DepTag.isZero` (`90 ms` valid, `70 ms` tamper).
    - **Priority #5 Proof-Carrying Superoptimization (`DHCore.Dep.Superopt.{Syntax,Core,Lower}`, `Superopt`, orthogonal `dhcore-comb --superopt`, `18a4ccc..7544a46`):** GADT dead-branch pruning, contextual/phantom-rebox/case-of-case specialization, termination-guarded proof erasure (`keepBottomDiverges`/`efixReflDiverges` counterexamples), typed `ECaseR -> RCase` stripping, monotonic `hoistCommonL`, and `--superopt --cert=lf` reflection — shrinking verified `checkLFDag.blc` **`1,992 B -> 1,205 B` (`-39.5%`)** (`checkLFDagBits.blc` `2,188 B -> 1,346 B`, `DepTag.keep` `ι` `721 -> 125 b` `-82.7%`, live `evalBLC` + MicroHs `eval.c` PASS).
- **Branch-only research snapshot:** `origin/team/hilbert-cert` (`68c5e0b`, Track 2 Busy Beaver) stays branch-only.
- **Slice 13 (integration branch `team/cwf-realizability`, not pushed, not merged into `main`):** see PLAN.md, Slice 13.
  - Done and merged on the branch: 13a (`DHCore.Dep.Comb.Nontrivial`, `DHCore.Dep.Hilbert.FiniteModels`, `DHCore.Dep.Hilbert.SystemTConfluence`, `DHCore.Dep.Logical.Girard` with `girardCore` only); 13c (`DHCore.Dep.Comb.Algebra`, `DHCore.Dep.Comb.Realizability`: `realizeSysT`, `compiledRealizes`, `compiledLamRealizes`, `logicalRealizes`); 13b single-insert weakening and single-variable substitution of the logical judgments (`DHCore.Dep.Logical.Weaken`, `DHCore.Dep.Logical.SubstTyping`).
  - Done since then on the branch: 13b-1 (laws for each sort, `compWkOk`, `WkChain`, folds of 13 judgments in `DHCore.Dep.Logical.WkTyping`); 13b-3 list A (`DHCore.Dep.Logical.WkCommute`, 54 constructor commutations of the weakening action); 13b-4 list level (`DHCore.Dep.Logical.SubAction`, `Subst`, `SubstCompose`: the list action, `SubOk`, the list substitution theorem, `compSubOk`; `CloseSub` is the instance at target length 0).
  - Done since then: 13b-3 list B (`DHCore.Dep.Logical.WkInst`) and `Note [Slice 13b-3 design]` (in `DHCore.Dep.Logical.KripkeProbe`); 13b-4 identity (`DHCore.Dep.Logical.SubstId`, `SubstIdList`, with the hypothesis `IdFixes` and the context premise `IdWf`) and the weakening commutation of the list action (`DHCore.Dep.Logical.SubActionWk`).
  - Done since then: 13b-3 step e (the open fundamental theorem for every logical rule, `DHCore.Dep.Logical.Open.*`, and `logicalWhnf` at a context without coercion variables); the identity law over `LogicalWfCtx` and the sortedness of result types (13b-4b). The corollary from `KernelSorted`, closed canonicity of datatypes and the inhabitation check for closed index types (for Slice 15) are integrated (batch 4).
  - In progress: 13b-5 (erasure soundness, statement A first); 13b-4b (the general identity law through sortedness: the folds and the result types are integrated; the coercion folds wait for 11c; 14e takes the equations as hypotheses until then). See PLAN.md, 13b-3 and 13b-4b.
  - Compiler candidate, not minimised: a type-level function in `SubstIdList.hs` whose right sides name `unitBody` did not reduce, even for a ground clause; five stand-alone variants compiled. Workaround: write the closed type out. See `FINDINGS.md` (local).
  - Compiler findings from this slice: `repros/RetainedQuantInFamilyArg.hs`, `repros/TypeAppFunctionVarInType.hs` (stock GHC), `repros/WrapperOfImportUnderMatch/`, `repros/ConstantInWrapperUnderMatch/`, `repros/KripkeHoDescentNotTracked.hs`; negative control `repros/KripkeNonPositive/`.
  - Decided for Slice 9c: number family captures right to left (PLAN.md, "Resume Slice 9").
- **Slice 15 (function extensionality, design only):** see PLAN.md, Slice 15. Three independent reviews broke the first paper proofs (the first restrictions, an untyped relation, then a cycle in the typed relation). The proof now uses a semantic model (a semantic index equality first, then a relation by type shape, as in Pujet and Tabareau, POPL 2023). A fourth review found no attack on the fragment without recursion, conditional on lemmas that are being checked; recursion is not yet covered. The fork's repair refuses the three attack programs in its own Core, and it is not in a promoted compiler. The importer translates type-level lambdas (batch 5; binders that later binders depend on come in batch 6). D1 step 1a is the first kernel code; the funext coercion itself has no kernel code yet.
  - D1 (approved): structural recursion on `Nat` in `LogicalHasType`, in the recursor view (PLAN.md, Slice 15, "D1"). Step 1a (the closed lemma with one lambda) is done; 1b and the open lemma 1c are in progress. Then step 2 (the importer helper), step 3 (the rule in all modules) and step 4 (the retained forms and the import of `plusZ`). Step 5 (Matti, 2026-12-09): 5a (any first-order datatype) comes directly after step 4; 5b (course-of-values recursion) and 5c (size-change and mutual recursion) come later.
  - D2 (approved, then parked by Matti on 2026-12-09): mobile types, after Zombie (POPL 2014): evaluated, hereditarily strict data is logical. PLAN.md, "D2", has the design, why it stays separate from D1, and a small first version for when it resumes.
  - 14c is done at `NatLECat`. It uses option (3), a positivity-aware category interface, as a workaround that we hope to replace.
- **Slice 14 (same integration branch):** see PLAN.md, Slice 14. From our combinators to a topos: PCAs and applicative morphisms (14b), slice categories and LCCC (14c), assemblies (14d), the logical fragment in assemblies (14e), the realizability topos (14f), Longley's correspondence (14g), linear algebra (14h).
  - 14b: done (batch 4). Lowering and inclusion give a retraction (`{S, K}` is a retract of the MicroHs basis), not an equivalence; no-go lemmas show that the pair is not an adjunction in either order; lowering is left adjoint to the preimage relation `δ'`.
  - 14i: Matti wants the combinator and Hilbert-calculus proofs in `dhcore-lib`, so that other projects can use them. Slices 0 to 8 are integrated (the combinator term model, elimination and bracket abstraction, Iota, the binary lambda calculus, the Hilbert group, the certificates and LF checkers, the linear basis and the substructural calculi); slice 9 (System T) is on the libmove branch. Earlier: slices 0, 1 and 2a (`Data.Retained.Dependent`; the lambda calculus as `Data.Lambda.*`; the combinator syntax, confluence and non-triviality as `Data.Combinator.*`, with the old kernel modules as re-export shims).
  - Done: 14a, the local library `dhcore-lib` (a separate Cabal package with a root `cabal.project`; first module `Data.Algebra.Combinatory.Dependent`, which holds `IsCombinatoryAlgebra`). The scripts put `dhcore-lib/src` on the search path (`DHCORE_LIB`), the totality reporter reads it, and the gate checks that no library module imports a `DHCore` module and that `exposed-modules` lists the library modules. `Note [Upstreaming to dependent-math]` lists what we expect to move upstream.
  - Side project (started 2026-12-09): transformers and combinators in both directions, after "Discovering Interpretable Algorithms by Decompiling Transformers to RASP" (arXiv:2602.08857). T0 and T1 are integrated (rationals, average-hard attention, the forward pass, the RASP denotation, a previous-token model); T2a (decompile with a soundness theorem for every input) is integrated; T2b part 1 (the exact decompile for a table selector, with its soundness theorem) is integrated. Its module type-checks only with rewrite rules off (a compiler difference at -O1, see `FINDINGS.md`); batch 4 narrows that to `-fno-enable-rewrite-rules` in that module. Matti, 2026-12-09: T6 is the heap-log machine, then T7 is a Geometry of Interaction token machine.
    - Paused on 2026-12-09 at T4a step 1 (Matti, to focus the work). T0 to T3a are integrated. Branch `team/cwf-tf` (pushed) holds the T4a draft in `dhcore-lib/wip/t4a/`, outside the build. Three compiler limits block T4a; the fork has the repros.

Next work, in planned priority order (none currently active):

1. **Merge #25b (Slice `10c` Phase 2):** Add polarized `Slot`-telescope variance casting (`SizeSubCov`/`SizeSubContra`/`ECloseCo`, filling the three reserved `.ohs` v10 wire tags `NSubCovReserved`, `NSubContraReserved`, `NECloseCoReserved` and enabling `widenSListPhase2` in `DepSized.hs`), plus lossless `.dhs` surface syntax for `%L` and `Size`.
2. **Priority #4:** Certify `Substructural` classification against `DHCore.Dep.Linear` plus tiered `ζ / κ / ρ / ι` supercombinator batch decomposition with `Linear` boundary-ownership (`Mult = One`) certificates.
3. **Slice `9c`:** Form A `patternArgs` type families (next exclusive `Syntax.hs` baton).
4. **Simplification, perf, and tooling cleanups:** Split `importer/DHCore/DepImport.hs` + `wave1` scheduling (`R1`), resolve 10 public facade export collisions (`R4`), deduplicate `Sized/NbE` & `SystemDE/Typing` (`R6`), and fix `scripts/check-totality.hs --strict` so it exits non-zero whenever any `unknown`/`partial`/`assumed` verdict is present.
5. **External Lean formalization corpus to survey first:** [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) (Lean formalizations of papers — including Urciuoli 2023 System T SN — check there first before mechanizing new metatheory and see what our dependent Haskell proofs can do better or more cleanly).
6. **Exploiting `%L` / System T Strong Normalization in GHC's Simplifier:** Investigate widening SN beyond `Nat`-only System T (multi-arg `Nat`, general inductive recursors, or direct `Acc` SN on `%L` + `Size` Core) so GHC's own Simplifier can exploit guaranteed strong normalization for eager evaluation, speculative inlining, and unrestricted `%L` proof/case erasure without risking divergence.

## Current checkpoint

- **Compiler:** Live promoted compiler is `f70e121ca1` (`.hi`-free atop `c3eae3df34`, GHC `10.1.20261206`, `hiVersion 89` — unified `SizeSummary`, `%L` totality synergy, `Walk.hs`/`SizeSummary.hs` partial-app fix, and `CoreTidy` `LogicalCheckCache` memoization; `./repros/check-repros.sh`: `47/48 CHANGED`, `1/48 REPRODUCES` `DepMatchApp` / stock GHC `#15450`, `0` regressions).
- **Sibling libraries:** `../dependent-libraries` at `5b2231f` (`dependent-base-0.1.4.0`, `dependent-math-0.4.0.1`, `dependent-containers-0.5.0.1`, `dependent-transformers-0.3.0.1`, `dependent-mtl-0.3.0.1`).
- **Kernel & gate counts on `e59f8a4`:** `219` kernel modules, `18,890/18,890` total (`100.00%`, `0` unknown, `0` partial, `0` assumed; `11,384/11,384` source-named); `1,128/1,128` kernel tests at `-O0` and `-O2` (`-dcore-lint -dstg-lint`); full gate PASS (`DepLinear.hs` 45/45 + `--check-linear`, `DepLogicalMode.hs` 10/10, `DepSized.hs` 11/11 + fail-closed `sizeSubCov#`, `DepIndexAlias` fast, `TestOhsLink` v10, `DHCore.Check` pure `accepts` `0 assumed`, live MicroHs `eval.c` + superoptimized self-bootstrapping `checkLFDag` `1,992 B -> 1,205 B`); `2,542/0` live self-host (`2,058` mutated rejected across `65` distinct modules / `90` runs); `0 TyVarTrap`; `0 libHSghc` on all 5 standalone host binaries. All tooling in `scripts/` runs in pure Haskell via `runhaskell -package-env=-` using GHC boot packages only (`0` code generators).

The full gate (`scripts/check.sh full`) passes cleanly:
779/779 kernel proofs at both `-O0` and `-O2` with Core and STG lint,
`CompileTime.hs` and `FamilySelect.hs`, all `-O0`/`-O1`/`-O2` examples,
decoupled `.ohs` export (`dhcore-export`) and GHC-free single- and multi-module
verification (`dhcore-check --dep`, `test-ohs-link`), GHC-free MicroHs
combinator and Barker Iota compilation and 1-rule evaluation (`dhcore-comb`,
`test-comb`, including multi-module `.ohs` closure and `accepts` proof-to-Iota
trees), all 14 negative controls, exact `TyVarTrap` `.hi` audit (0 hits), and
all 107/107 self-import runs.

### Decoupled `.ohs` artifacts, `CheckedEnv`, and docs

- **Kernel `CheckedEnv` (`src/DHCore/Dep/Env.hs`, `39a8d68`):** defines
  `CheckedDefs` (`DefsEmpty`, `DefAssumed`, `DefChecked` opaque,
  `DefTransparent` with body equality), `checkedDefsWf`, `checkedDefsSize`,
  `extendAssumedIn`, `extendCheckedIn`, `extendTransparentIn`, and the proved
  closing theorem `closeCheckedDefs` into closed `HasType sig []`. Tested in
  `test/DepEnv.hs` (`757/757` kernel tests at `-O0` and `-O2`).
- **Binary `.ohs` pipeline (`18e6e5e`):** `importer/DHCoreHost/OHS.hs`
  implements the hash-consed binary `.ohs` format (topological DAG table
  with `child < parent` validation and an advisory `ohsKernelChecked` bit
  that `dhcore-check` never trusts). `dhcore-export` (`importer/DepExport.hs`)
  links `-package ghc` and writes `.ohs`; `dhcore-check`
  (`importer/DepCheck.hs`) never links `-package ghc` (verified via `ldd` in
  `scripts/check.sh`), verifies `WfSig` and every binding into `CheckedEnv`,
  runs GHC-free mutations, and supports `--write-checked` and `--inspect`.
  Staged `-O2` benchmark on `DHCore.Dep.Context`: `Context.ohs` is `904 KB`
  (`49,880` DAG nodes), `dhcore-export` takes `5.89s` (`556 MiB` RSS), and
  GHC-free `dhcore-check` (`both` + `--write-checked`) takes `11.99s` at
  `511 MiB` peak RSS (`42/42` checked, `42/42` mutations rejected).
- **Pinned `.ohs` imports (since format v2):** each entry of `ohsImports` is an
  `OhsImport`: the upstream module name and the `ohsFingerprint` (MD5 from
  `GHC.Fingerprint`) of the upstream artifact that `dhcore-export` linked. The
  fingerprint ignores the advisory fields (`ohsKernelChecked`, reasons, `-O`
  level, Safe Haskell mode), so a `--write-checked` copy of a module without
  imports keeps it. `DHCoreHost.Link.linkOneModule` rejects an import whose
  pin differs from the linked upstream ("fingerprint mismatch"), in
  `dhcore-export`, `dhcore-check` and `dhcore-comb`. The pin identifies an
  artifact; `dhcore-check` still verifies every upstream binding again. See
  Note [Pinned .ohs imports] in `importer/DHCoreHost/OHS.hs`. `scripts/check.sh`
  tests a stale `-O1` `DepLinkUp`, a checked upstream and the chain
  `DepLinkUp -> DepLinkDown -> DepLinkTop`; `TestOhsLink` tests swapped
  upstream bindings, also through a chain.
- **No `.hi` unfoldings of `--dep` modules:** `dhcore-export` removes the
  unfolding of each Id of a `--dep` module before the translation
  (`stripUpstreamUnfoldings` in `importer/DHCoreHost/GhcExport.hs`). An
  upstream Id without an `.ohs` slot then has no body, so each binding that
  uses it in the Core is assumed or skipped. Before, the translator copied
  the `.hi` body into the downstream module. `scripts/check.sh` tests this
  with `importer/examples/DepLinkStale.hs` and an artifact whose row for
  `double` has another type. Limit: the unfolding templates of modules
  without an `.ohs` artifact are not rewritten. See Note [Upstream
  unfoldings in --dep exports].
- **`dhcore-import-dep --dep` (increment 5):** links and verifies the
  upstream artifacts, translates the module against their rows, and checks
  it in one run. It shares the `--dep` front end with `dhcore-export`
  (`compileWithDeps`: no upstream unfoldings, the stale check).
  `scripts/check.sh` checks `DepLinkDown` with it, and checks the `.ohs`
  that it writes with `dhcore-check --dep`.
- **Stale `--dep` artifacts (increment 4):** `dhcore-export` compares the
  exported Ids of each `--dep` module with the rows of its `.ohs` and stops
  if an Id has no row ("stale --dep artifact for U: no row for the exported
  Ids ..."). This also finds an upstream function that GHC inlines before
  the translation. The check uses names only, and only for home modules.
  `scripts/check.sh` tests it with `DepLinkStale` against `DepLinkUp.ohs`,
  which has no row for `double`. See Note [Stale --dep artifacts] in
  `importer/DHCoreHost/GhcExport.hs`.
- **Transparent source-table rows (increments 3a and 3b):** the importer
  makes a top-level source-table function a transparent row when its type
  and its body are in the subset and the function is not pinned
  (`isTransparentRow`, `bindingTransparent`). Such a row has two context
  entries: the value, and the equation between the value and its body
  (`DefTransparent`).
  `dhcore-export` writes it as `OhsTransparent`, and `dhcore-import-dep`
  checks it with `extendTransparentIn`. If the body does not reflect or
  kind-check, the row fails; before, it was a verified row. A rejected or
  assumed transparent row still has two entries (Note [Rejected transparent
  rows] in `importer/DHCoreHost/CheckedEnv.hs`). Later bindings of the
  module, and of a downstream module, refer to the value slot in terms and
  types, and `unfoldSharedAxiom` proves each reduction with the equation.
  The coercion of a reduction step contains the body. A function whose
  reference component has a member of a mutually recursive group, or a
  function that a declaration of the signature mentions, is pinned: it
  stays a verified row and is copied at each use (`pinnedSourceDefs`). A
  declaration is closed, so it copies the functions that it mentions.
  Increment 6 removes the group pins. At -O0, 241 of the 390 candidate rows
  of the self-host are transparent. See Note [Transparent source-table rows]
  in `importer/DHCore/DepImport.hs`.
- **Assumed rows whose types do not kind-check:** such a row fails, and
  `CheckedEnv` gives its entry the type `forall (a :: Type). a -> a`
  (`ceIllKinded`). A later row that mentions the entry fails, and the other
  rows are checked. `extendAssumedInEnv` returns a `CheckOutcome`.
  `scripts/check.sh` tests this with `ill-kinded.ohs` from `raw-ohs`. See
  Note [Assumed rows whose types do not kind-check] in
  `importer/DHCoreHost/CheckedEnv.hs`.
- **Groups over slots (increment 3c):** if the member types of a mutually
  recursive group mention value slots, for example a transparent row of a
  `--dep` module, the declaration of the group takes a parameter for each
  slot (`buildOpenGroup`). `openSlots` reads the slots from the translated
  member types, so it also finds a slot that a type mentions through the
  copy of a pinned function. A member of such a group does not unfold. If a
  group fails, each member is an assumed row with its type at its own row.
  `scripts/check.sh` tests this with `importer/examples/DepLinkGroup.hs`.
  See Note [Groups over slots] in `importer/DHCore/DepImport.hs`.
- **Goals and landing page (`8d73b13`, `909f763`):** `GOALS.md` tracks
  satisfied, active, and long-term goals (including Slice 10 Normalization by
  Evaluation and logical soundness in `PLAN.md`). `README.md` presents the
  architecture, quick start, current limitations, and academic citations.

### Slice 8d: lazy existential opening (metatheory complete)

The kernel handles visible, discarded, case-demanded, and `TypeRetKind`
package openings in `DHCore.DepImport`, and proves the complete multi-frame
lazy existential metatheory in `DHCore.Dep.ScopedSelector`:

| Module | What is proved |
| --- | --- |
| `Nesting`, `Closing` | Opening a returned package preserves typing and exact runtime erasure. Closing any finite stack preserves values and existing runtime steps. |
| `Demand`, `Occurrence`, `Origin` | Each step of a closed body either comes from an open step or identifies the first demanded field. That field has a typed source occurrence and an original package in a strictly shorter stack. |
| `Observation`, `Cursor` | A closed package whose erasure is a value reaches a genuine bare or cast package. An authenticated cursor advances just one field through an application head, a matchability scrutinee, or a package payload. |
| `OpenReflect` | Generalizes consistency (`Complete.rOpen*`), package push typing (`Preserve.Package.pushedPackageTypingOpen`), and preservation (`Preserve.preserveOpen`) to any coercion-free context (`NoCoer g`, including every `Frames` local context via `framesNoCoer`). Proves runtime-guided open progress (`progressRValueOpen`, `progressRStepOpen`), unconditional open progress (`progressOpen`), open head observation (`observeHeadOpen`, `witnessKindOpen`), general open `BodyStep` reflection (`reflectOpenStep` beyond `Principal`), and open literal cast stripping (`stripLitCastsOpen`). |
| `Focus` | First-order `Context` and `FocusCursor` bridge `Occurrence.Active` across **all 17 evaluation contexts** (including `ECast`/`ECastR` cast-headed consumers, `ECaseR` via `CoStep`, and strict constructor fields preceded by silent casts via `stripLitCasts` and `FieldDropsCast`), keeping inactive nonlinear siblings at `orig` and releasing via typed step lifting (`liftSteps` and `NoCoer`-generalized `liftStepsOpen`) with `ParNom` preservation. |
| `Release` | `composeAt`, `OpenAt`, `Removed`, `FrameSplit`, `liftStackOpened`, `releaseFocusStack`, `releaseAt`, and `releaseClosed` release any authenticated package at arbitrary depth `FieldFrame` beneath inner frames, shift observed-field traces upward, and preserve typing and exact `closeFrames` runtime erasure. |
| `MultiFocus` | Universal non-outermost `Head` release (`releaseAnyHeadStack`, `releaseAnyHead`), depth-`c` context opening (`openContextAt`, `openFocusAt`, `openCtxReadyAt`, `sameSiblingsFromOpen`), nested active focus chains (`ActiveFocus` = `DirectFocus` \| `ChainFocus`), unconditional multi-frame progress (`progressNested`, `progressMachine`), and complete single- and multi-step converse erasure simulation (`reflectMachineStep`, `reflectMachineSteps`) with zero stuck residuals. |
| `Principal`, `Descent` | Specified beta steps, constructor matches and visible package openings preserve the frame stack and determine the runtime target. Checked exits, arbitrary-depth releases (`PopAt` / `releaseFrame`), and silent local steps have a lexicographic well-founded measure `(stackLen, headCastWeight)`. |
| `Transition` | Connects single-frame (`stepSingleFrame`, `stepFocusCursor`), outermost drainage (`stepNestedOutermost`, `drainOutermost`), and complete multi-frame progress and converse erasure simulation (`reflectNestedStep`, `reflectNestedSteps`, `progressNested`, `progressMachine`; 9 proof-carrying tests in `test/DepLexicalFocus.hs`). |

Importer boundary: `DHCore.DepImport` checks all 19 closed `GHC.Exists`
clients at `-O0` and `-O2`. Fully kind-polymorphic `GHC.Exists` definitions
(`withExists`, `mapExists`, `uncurryExists`) also require kind variables `{k}`
(Slice 9d), opaque `KTy a` callbacks execute lazily via the `ScopedSelector`
frame machine rather than eager `THidden` substitution, and
`NativeExistsInferredResult.fromList` stays outside until its recursive
private witness is preserved on neutral and diverging tails (its
retained-length replacement has an incompatible nominal image).

### Slice 8f: finite scopes and self-import

The checker returns a typing certificate at the input telescope. Reduction,
preservation, weakening and substitution use those scopes. At `008ece5`
the checker recovered all 29 formerly rejected unoptimized library bindings
in focused runs. It now obtains endpoint kinds from the original scoped
coercion through instantiation, domain/codomain selection and constructor
projection. The full gate explicitly checks `plusComm`, `mulComm`,
`ltAddR`, `addLeLt` and `splitFin` and rejects their mutations.

**8f is closed: all 107/107 self-import runs pass (`scripts/check.sh full`).**
Kernel changes (`4c1a04c`) replace O(k^2) `entryAt` calls in
`LocalContext.lookupEntryWf`, `Context.lookupWk`, `Context.lookupRel`, and
`Subst.lookupSubst` with single-pass O(k) lookups, keep `EVar` runtime-sort
lookups lazy in `Check.synthScoped`, drop fresh `ELet`/`ELam` binders via
`Regularity.lowerFreshTerm` without shifting the bound expression, and add
`EndpointKinds.projectSpine` as the `CNthCon` fallback in `Check.scopedNth`.
Importer changes (`c5fd5d2`, `1203f81`) share Peano `Nat` spines and
single-pass shifts, pre-prove universally quantified applied unfoldings
(`BSharedApplied` via `Proxy`), omit dead `ELet` wrappers around `ECase`,
depend on canonical `SKGroupTuple` entries once instead of N projections,
flatten Stage 1a wrapper layers across all ordered groups, and handle
closed `SKGroupTuple` combinators in `abstractFixAxiom`.

On promoted compiler `d70a2b528a` (`-O2 -dcore-lint -dstg-lint` importer,
`+RTS -F1.25 -A4m -M4000m -s` for isolated runs):

- Full `scripts/import-selfhost.sh`: **107 runs (81 distinct modules),
  2,058 bindings checked (0 failed), 1,736 mutated rejected, 1,293 of 3,351
  bindings outside the subset** (`5m 18s` for the entire `scripts/check.sh
  full` gate).
- `DHCore.Dep.Roles` (`-O0 both`, previously exhausted `10,500 MiB` RTS heap
  and then took `31.1s` / `766.9 MB` live / `1,709 MiB` RSS): `75` checked,
  `0` failed, `36` outside, `75/75` mutations rejected in **`14.91s`**,
  `187.0 MB` live heap, `400 MiB` RTS heap, `518 MiB` RSS.
- `DHCore.Dep.Context` (`-O0 both`, previously timed out after `>120s` at
  `2,640 MiB` live / `2,801 MiB` RSS): **`42` checked, `0` failed, `21`
  outside, `42/42` mutations rejected in `17.94s`**, `283.2 MB` live heap,
  `591 MiB` RTS heap, `709 MiB` RSS.
- `DHCore.Dep.Context` (`-O0 omit`, previously timed out after `>120s`):
  **`48` checked, `0` failed, `15` outside in `17.71s`**, `477.7 MB` live
  heap, `1,000 MiB` RTS heap, `1,118 MiB` RSS.
- `DHCore.Dep.Syntax` (`154/0/52`, `122/122` mutations rejected),
  `DHCore.Dep.Sig` (`38/0/18`, `28/28`), `DHCore.Dep.Untyped` (`86/0/15`,
  `50/50`), `DHCore.Dep.Ends` (`109/0/0`, `109/109`), `DHCore.Dep.Step`
  (`10/0/6`, `10/10`), `DHCore.Dep.Typing` (`20/0/4`, `18/18`), and all
  library rows at `-O0` and `-O1` pass with `0` failures and `0` accepted
  mutations.
- `scripts/check.sh` accepts both `e396308254` and `d70a2b528a` binding
  counts for `DepTeleKind.hs` (`17|18`), `DepDepFunCo.hs` (`15|16` at `-O0`,
  `17|19` and `16|19` at `-O1`/`-O2`), `DepHO.hs` (`24|27` at `-O1`/`-O2`),
  `DepHigherKind.hs` (`33|34` at `-O1`), and `DepSlotTm.hs` (`16/4` or
  `19/3` at `-O1`/`-O2`).

The repaired importer checked 208/455 bindings across all 57 broad native
modules, with zero failures or timeouts. Of the 208, 157 have no skipped
local dependencies and 51 rely on at least one skipped local definition.
All 157 applicable mutations were rejected. The fixed corpus checked
72/128 native bindings and 19/19 local controls. All 77 applicable
mutations were rejected. Re-run the totality audit and full gate with
the same fork compiler:

```sh
./scripts/check-totality.hs
scripts/check.sh full
scripts/import-dep.sh importer/examples/DepExistsBoolCallback.hs 0 2
```

Set `DHCORE_GHC` to the promoted compiler and use a build directory
compatible with its interfaces. For Slice 9, use **Resume Slice 9** in
`PLAN.md`. It maps each remaining feature to native fixtures and rejection
controls. The sequential IO checks cover the state-token worker and
the concrete echo action. See Slice 10 for System DE.

## Earlier finite checker and native coverage

Compiler `ce6e542e11` checked commit `468bd9a` with Core and STG lint at
`-O0` and `-O2`. Both runs passed 744/744 kernel tests. Its 57-module
native corpus checked 207 of 455 bindings with zero failures. The
fixed corpus checked 72/128 bindings in 14 native modules and all 19
bindings in two local modules. The 248 broad skips comprise 159 binder
types and 89 bodies. Of these, 107 are `main` or numbered IO workers
whose types contain `State# RealWorld`.

The direct totality audit of the exact checker source certified all
161 named functions, including `wfSig`, `coSynthFinite`,
`rcoSynthFinite` and `checkClosed`. All 61 retained values in the
interface have total verdicts. The signature validator discharges
generic equations and newtypes in declaration order when possible.
It distinguishes rigid argument positions and validates each
optional specialization request. The checker obtains local coercion
endpoint kinds from the validated context. The slot traversal stores
a check of each original operand and consumes it at the type required
by the declaration.

The complete interface audit certified 4,294/4,294 standalone values in
100 kernel modules. It includes all 2,766 source-named values and 1,528
compiler-generated values. It lists 74 dictionary entries separately.
There are zero unknown, partial or assumed verdicts. Reproduce the report
with `./scripts/check-totality.hs`. The promoted full self-import
is still required for Slice 8f. Slice 8d has open cases for transformed
repacking and arbitrary continuations over observable witnesses. Two
observed `GHC.Exists` cases now pass in `DepExistsBoolCallback.hs` at
both optimization levels.

Of the 207 checked bindings in the broad native corpus, 156 have no
skipped local dependencies and 51 use an assumed local signature.
Run the importer with `--show-assumptions` to see the names and
telescope positions. The report also shows the producer module's
effective Safe Haskell mode.

Slice 9e has two acceptance fixtures. `importer/examples/SequentialIO.hs`
contains real state-token workers and a source-level echo.
`DHCore.Dep.Prim.SequentialIO` proves that a completed echo writes its
input after reading it. The native check for `echoWorker` verifies the
argument slots and the strict pair match. The proof assumes relations for
both callbacks. For `getChar >>= putChar`, the native check verifies
the loaded providers and the selected bind method when present.
`importer/examples/OpaqueDependency.hs` demonstrates
a checked caller whose local callee has only an assumed signature.
The IO and trust boundaries, including the reference semantics, are
recorded in `PLAN.md`.

## Earlier checker totality and native coverage

Compiler `9f2fa4406d` checked commit `6cb2120` at both `-O0` and
`-O2`. Each kernel suite passed 643/643 with Core and STG lint. The
complete interface audit covered 91 kernel modules. It classified
4,009/4,084 declarations as total (98.16%) and 75 as unknown. It found
zero partial declarations and zero assumptions. The count excludes
74 dictionary entries. Run `./scripts/check-totality.hs` for the
per-binding results.

The hidden-type spine case discharged 17 earlier obligations, including
the finite reducer and evaluator. Checked declaration schemes supply
family and newtype endpoint kinds at open use sites. Application,
quantified and case coercions reuse typing or kinding evidence from
their operands. The checker still has a mutually recursive group that
exceeds the compiler's size-change graph limit. Signature validation
can revisit an ill-formed family or newtype. The next step is to carry
validated local contexts and previously checked generic declarations
through these calls. A valid family can depend on a more specific
instance of itself. Rejecting every repeated family reference loses
that case.

At this checkpoint the importer processed all 57 broad native inputs.
It checked 207/455 bindings and skipped 248. The fixed corpus checked
72/128 bindings in 14 native modules and 19/19 in two local modules.
Both runs reported zero failures and zero timeouts. The full self-import
with the promoted compiler is still pending. Slice 8f remains open at
that gate. The open existential cases below remain part of Slice 8.

## Slice 8 checkpoint in progress

The earlier combined tree at `f3788bb` passed all 613 kernel checks at `-O0` and `-O2` with
Core and STG lint. The importer checks all 19 specialized `GHC.Exists`
clients at `-O0`, `-O1` and `-O2`. All 19, 18 and 18 applicable mutations
reject. `DepFunctionWitness` checks 6/6 at `-O0` and 9/11 at `-O2`.
The two optimized skips are compiler-generated `Addr#` and `absentError`
bindings. All three library operations check at a fixed function kind with their
predicates and matchability still universally quantified. The seven
bindings in `DepExistsKindClients` check and reject their mutations at
both optimization levels. They include discard and exact identity at an
abstract kind. Applying an arbitrary continuation at an abstract witness
kind still needs a general lexical opening.

The finite checker, evaluator, substitutions and erasure simulations share
one finite telescope. The raw semantic judgments interpret its projections.
The wire API retains the evaluator for unchecked raw derivations. The
private witness of a package can escape at kind `Type` or a function kind.
At a cast value it uses the adjusted target witness. An ordinary nested
case on two observable witnesses retains both binders until the payload
is demanded. `ImplicitVector.firstPassing` checks at both optimization
levels. `rowLists` checks at `-O0`. Its optimized `toList` provider
withholds its body. After an ordinary
case observes the real witness, its alternatives can reuse the original
payload in a callback. Each later use evaluates its own occurrence. The
observed-case fixture checks 6/6 bindings at `-O0` and 7/7 at `-O2` and
rejects all three applicable mutations at each level. The importer also checks a fused selector on a transformed package. Its
certificate retains both private binders, selects the exposed constructor
and checks the resulting expression in the outer context. On the cyclic
vector fixture both native optimization levels return the supplied head
without demanding the tail. Each rejects all three mutations. Standalone
transformed repacking remains open. Exact repacking at the original two
witnesses checks at both optimization levels. The native executable
returns `True` for the recovered field and `False` when the source
replaces it. Both source bindings reject their mutations.

The final self-import result is pending. Sharing closed local recursive
method tables checks `DHCore.Dep.Untyped` in 226 seconds, with all 77
previously accepted bindings and all 41 rejected mutations. The separate `DHCore.Dep.Ends`
run checks all 109 genuine bindings and rejects all 109 mutations. The
case split in `ruleAtLookup` covers an empty context by contradiction.
The importer only specializes an unboxed-unit join when it can identify
the actual discriminated constructor at the jump. It checks every RHS
that remains reachable. The fixed suite checks 72/128 native bindings and 9/9 local controls.
The 57-input compiler survey checks 207/455 with zero failures or timeouts.
Compiler `85da58eb0a` classified 3,658/3,979 standalone declarations as
total (91.93%) in 81 kernel modules. It reported 307 unknown, 14 partial
and zero assumed. On the same source, compiler `e4cb6e5870` with interface
version 85 certified 3,903/3,979 (98.09%). It left 76 unknown and
reported zero partial and zero assumed. Both counts exclude the same
74 dictionary entries. Of the 76 unknowns, 59 occur in the dependent checker.

The later checker checks context-variable cast endpoints in their declaring
context and weakens the resulting proof to the use site. A term index
checks its expression at the expected index type. For casts, a mismatch
between the synthesized target and the expected type rejects before target
kinding. This terminates the direct self-referential family example and
the example under a fixed datatype parameter. A datatype parameter whose
kind refers back to the entire family result still reproduces a loop.
The combined code at `cfe3612` passed 631/631 kernel tests at both
optimization levels and all 18 raw importer groups. Compiler `e4cb6e5870`
classified 3,940 of its 4,020 standalone declarations as total (98.01%)
across 88 modules. It left 80 unknown, including 61 in the dependent
checker. It reported zero partial and zero assumed. The count excludes
74 dictionary entries. The importer at `a17147d` completes all 16 fixed inputs and all 57
broad native inputs. It checks 72/128 fixed native bindings, 9/9 local
controls and 207/455 broad native bindings. It reports zero failures and
zero timeouts. The matcher tests that an argument is a term before asking
GHC for its package type. This keeps erased applications out of its
named-selector path.

Run `scripts/check.sh full` with the compiler and rebuilt database below.
The last public checkpoint at this handoff is `38805e6`. Hold full
self-hosting until compiler promotion. The run on `85da58eb0a` stopped
during the native examples. With the new Stage 2 compiler, start in a
fresh build directory. Use a package database built with that compiler
or set the dependent library source paths as described below.

The named checks for `shiftKindTRK` and `substKindTRK` run on their defining
module, `DHCore.Dep.Sig`, since `d1b8fc4`. Its import checks 37/56
bindings and rejects all 27 mutations. `Typing` checks 20/24 and rejects
all 18 mutations. The final slow rows import `DHCore.Dep.Context` with
its ordinary and omit modes. The bounded diagnostic for `D:T:substE[10]`
reached a single neutral case on one side and two nested neutral cases on
the other.

The named selector proof in `1a5f3eb` checks the closed call
`outerTag (prepend b p)`. Its two additional runtime steps match
observer application and scrutinee evaluation. At both native
optimization levels it returns the supplied Boolean with a divergent
package and rejects all four mutations. Commit `75ab440` resolves a local function alias only in the selector
or producer function position. It keeps runtime index variables in their
original scopes. The retained-field producer again checks 11/18 bindings
at `-O0` and 25/53 at `-O2`. It rejects all eight and twelve mutations
respectively. Both named-selector readbacks still pass. The three
declarations in the additional call proof have total verdicts on
interface version 85. The 88-module totality percentage above predates
this proof module.
Run `./scripts/check-totality.hs` for the per-binding verdicts.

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

1. The `Desc` retirement is done (see "Retired" below).
2. Continue Slice 9. Slice 9a (homogeneous representational evidence) is
   closed; NOTES.md has its role table. Next are heterogeneous equality
   9b (including the `HEq#` existential kind coercion), families 9c,
   kinds/constructors 9d, and representations/IO 9e. `PLAN.md` ("Resume
   Slice 9") has the corpus baseline on `3d21de8fc5`, the skips per work
   item, and the accepted fragments and open cases.
3. Slice 11 (alignment with Pico and the fork) runs next to Slice 9, in
   the order that PLAN.md gives.

After slices 8 and 9 pass their producer and proof gates, run a second
proof cleanup before integrating the System DE branch. See the roadmap
in PLAN.md.

## Retired: generic syntax-with-binding universe (`Desc`)

The `Desc` spike is done. PLAN.md, "Generic syntax-with-binding retirement
(`Desc`)", records the result. The modules that were generated now get
their lemmas from `DHCore.Dep.Desc` and `DHCore.Dep.Indexed.Desc` by
transport. No generated module and no generator remain (`Lemmas.hs` has
824 lines).

## How to run

- **Compiler:** use the promoted compiler (`f70e121ca1` for this checkpoint). Select a separate build directory after an incompatible interface-format change.
- **Totality:** `DHCORE_GHC=<fork ghc> ./scripts/check-totality.hs` (or `runhaskell -package-env=- scripts/check-totality.hs`). This builds source dependencies with totality metadata. The output directory contains per-module counts and one row per open verdict.
- **Fast dev gate:** `DHCORE_GHC=<fork ghc> scripts/check.sh fast`. Shares one `-O0 -dynamic-too` build (`-j4`) across kernel tests, `CompileTime.hs`, both importers (`both` mode compiles each module once for plain + mutate), `-O0` examples, and all 11 negative controls.
- **Full milestone gate:** `DHCORE_GHC=<fork ghc> scripts/check.sh` (or `scripts/check.sh full`). Adds `-O2 -dcore-lint -dstg-lint` (`-j4`), multi-opt examples, `scripts/import-selfhost.sh` (parallel `-O0`/`-O1` with `both` mode), and the exact `TyVarTrap` `.hi` audit. Run as a queued memory-capped job, and do not edit the tree while it runs.
- **Importers:** `scripts/import.sh FILE [OPT ...]` (plain kernel) and `scripts/import-dep.sh FILE [OPT ...]` (second kernel).
- **Repros:** `DHCORE_GHC=<ghc> repros/check-repros.sh` checks the recorded markers for 47 compiler examples.
- **Single module check:** `scripts/ghc.sh O0 --make -O0 -dynamic-too -c src/DHCore/Dep/X.hs` (reuses `_build/O0` without triggering unnecessary rebuilds).
- **Generated modules:** none. After a change to the constructors of the syntax, extend the descriptions in `DHCore.Dep.Desc` and `DHCore.Dep.Indexed.Desc`; the lemmas follow by transport.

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
- **Semantics by recursion on syntax:** write a type-valued semantics as a closed type family with a `foreach` right-hand side (`RedSN` in `Hilbert.SystemTCompileSN`, the models in `Hilbert.FiniteModels`). Wrapper data types that are mutually recursive with a term-level function get "non-positive-type" verdicts from the totality reporter.
- **Values of a family type:** a value whose type is a family application (for example `SemBCI a Zero`) cannot be applied to more arguments than its signature declares. Pass it through a helper with an explicit signature.
- **Lambdas under `foreach`:** a lambda under a declared `foreach` arrow fails with GHC-83605 ("result requires a wrapper"). Use clauses for the declared arrows.
- **Erased constructor variables:** bind them with `@` patterns, in the order of first occurrence in the constructor signature (`HAppBCI @g @g1 @g2 @f @a @b @e`). Helpers whose variables occur only under families need `AllowAmbiguousTypes` and explicit type applications. An erased variable cannot be passed to a `foreach` argument (GHC-83605).
- **Impossible nested steps:** `-Werror=incomplete-patterns` does not see that a nested congruence step out of an atom is impossible (`FTOStepAppL (FTOStepAppL _)` on `TOK`). Add explicit `case s of {}` clauses.
- **Retained quantification in argument positions:** `foreach` inside the argument kind of a family or of a higher-order parameter is not supported (GHC-43582, `repros/RetainedQuantInFamilyArg.hs`). This blocks the `pi`/`lam`/`app` instance of Girard's paradox (`Logical.Girard`). Separately, stock GHC (also 9.14.1) rejects a visible type application of a family pattern variable with a higher-rank kind (GHC-20967, `repros/TypeAppFunctionVarInType.hs`), also with a kind annotation.
