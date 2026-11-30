# Handoff (2026-11-30)

## State

The branch `main` builds, and `scripts/check.sh` is green on flip 6 of the
fork (`802864c67f`, `_build/current`). The last green results are:

- 89/89 tests at -O0 and at -O2, with `-dcore-lint -dstg-lint`;
- the compile-time checks;
- the Core importer on `Demo.hs` (at -O0, -O1 and -O2) and on `Outside.hs`;
- the dependent importer on `DepTag.hs`, `DepLazy.hs`, `DepVec.hs`, `DepPlus.hs` and `DepOutside.hs`, and in the `omit` mode on `DepReject.hs`;
- the negative controls.

- **Plain kernel** (`src/DHCore/*.hs`): System F with algebraic datatypes, `case`, `let` and `fix`. It has:
  - a sound and complete checker;
  - progress and preservation;
  - an evaluator whose type states preservation;
  - checks that run inside the type checker at compile time;
  - an importer for -O0 to -O2 Core (`importer/Main.hs`).
- **Second kernel** (`src/DHCore/Dep/*.hs`): dependent Core of the fork. Slices 1, 1b, 2 (GADTs) and 3 (source-table families) of PLAN.md are done.
  - Slice 1b follows Pico (Eisenberg's thesis, chapter 5): any expression of an index datatype can occur in a type (`TTm`).
  - A cast of a constructor moves into its fields (`SPush`, S_KPush).
  - Type safety rests on the consistency of closed coercions, as in the thesis (section 5.10): coercion erasure (`DHCore.Dep.Erase`), the parallel rewrite relation and its confluence (`DHCore.Dep.Par`), completeness (`DHCore.Dep.Complete`, Lemma C.62), and an invariant for function and datatype types (`DHCore.Dep.Agree`). NOTES.md records the two changes from the thesis.
  - It has weakening, substitution, preservation, progress, a typed evaluator, a sound checker, and the importer (`importer/DepMain.hs`).
  - The acceptance case `tagDouble`, and `useInType`, `callComputed` and `fieldTag`, are in the subset (`importer/examples/DepLazy.hs`).
- **Interleaved constructor telescopes, checkpoint 1** (`1de813a`): a constructor is a telescope (`List Slot`: `SEx`/`SEq`/`SField`) in source order, and `ECon` carries its tags (`ord`, tied to the telescope by `slotOrder` in `TyCon`) so the step and erasure apply arguments in telescope order without the signature. One `SlotsOk` judgment checks a construction in telescope order; preservation keeps the syntactic push (`substParamsAppend` moves a slot type from the arguments before the slot to the full arguments of `CField`). Tests: a box whose equation sits after its first field, and a constructor whose existential binder sits after its first field. NOTES.md, "Constructor arguments carry their telescope order (tags)", gives the map to Pico's argument vector.
- **Interleaved constructor telescopes, checkpoint 2:** a retained field slot (`SRField (TCon d [])`) has a position, so later slot types mention the field value by its form (`envTys`/`envTysFrom` in `DHCore.Dep.Sig`); the alternative binds it with `TPi`. `CoField` carries the full coercions and fields of its construction, and `CField` carries their `SlotsOk` derivation, so the form of a retained field in the consistency proof comes from its typing (`reflectIdx` in `DHCore.Dep.Agree`; the untyped `formOfReflect` is gone). Preservation restates `pushSlotsOk` over an abstract telescope context with `KArgs` at `entryKinds`. Tests: an equation over the promoted successor of a retained field (`MkLt`), matched and pushed through a cast; a match on `MkIx` and its push; negative tag controls.
- **Slice 3, checkpoint 3:** congruence into calls. The consistency proof follows the thesis (section 5.10): coercion erasure, the parallel rewrite relation and its confluence by the complete development, and completeness; `Agree` gives equal function types for the cast of a lambda. The coercion `CoCall f cos` (application congruence with a reflexive function) is the translation of `TyConAppCo` on `T:f`. `append`, and `both` and `nest` (two arguments, a nested call), are in the subset; `DepPlus.hs` has 15 bindings at -O0 and 13 at -O1.
- **Slice 3, checkpoint 2:** relevance in types, as Pico's `Rel(Γ)` (thesis 5.3). The expression of `KTm` and the reduct of `CStep` are typed in `relCtx g`, where a type variable of the kind `KIdx d` becomes the relevant entry `ETypeR d` (`KVarTR`, `TyVarTR`); `DHCore.Dep.Rel` proves relevance weakening over every rule. A type variable is replaced by the canonical expression of its type (`unreflect`), and the rule of `TTm` needs the canonical form. `DepPlus.hs` has 12 bindings in the subset (`tagSuccE`, `useCon`, `useCall` are new); `append` waits for checkpoint 3.
- **Slice 3, checkpoint 1:** a function with a source table is a function, not a family (thesis 8.1.2 and 8.1.3). Each reference to it, in a term or as `T:f`, becomes its definition (`EFix`), and each axiom instance becomes a chain of `CoStep` coercions that the importer finds with the kernel's step (fuel 1000) and the kernel checks. So the kernel derives each equation from the body. `importer/examples/DepPlus.hs` has 9 bindings in the subset at -O0 and -O1; `append` waits for checkpoint 2 (erased variables in expressions, `Rel(Γ)`) and checkpoint 3 (congruence into calls, parallel reduction). The translation of `tagDouble`, `useInType`, `callComputed` and `fieldTag` in `DepLazy.hs` changed (inlined definitions).
- **Slice 2, checkpoint 2:** the importer checks `importer/examples/DepVec.hs` from real Core (6 bindings at -O0, 7 at -O1): the `$W` wrappers become workers with reflexive equation coercions, `SelCo` becomes `CoNth`, and each omitted alternative becomes `EAbsurd` with a coercion built from its own equation variable (by `CoNth` when the contradiction is below the head); a retained match is told from a GADT match by its one extra binder. GHC Core keeps an impossible alternative with a `patError` body when no single equation has a contradiction, so the test of the rejection is hand-made: the `omit` mode of `dhcore-import-dep` drops the `patError` alternatives of `DepReject.hs`, and the importer must reject `noW`. An equation at kind `Type` (`DepOutside.hs`, `useTB`) is outside the subset.
- **Slice 2, checkpoint 1:** constructors are telescopes (existential kinds, equations, fields), a match applies the alternative to all of them (`galtTy`, `applyGAlt`), the push into a GADT constructor rebuilds the equation coercions, and `EAbsurd` types the alternatives that GHC omits. Preservation and progress cover them, and the checker and the tests (`VNil`, `VCons`, `headV`, `tailV`) accept them. NOTES.md records the syntactic push (a documented deviation from Pico) and the consistency argument for `EAbsurd`.
- **Slice 1b checkpoints:** all of them are closed.
  1. The commutation families over three mutually recursive sorts.
  2. Consistency.
  3. Weakening, substitution, preservation and progress.
  4. The checker, the tests and the importer.

  PLAN.md ("Slice 1b", "Status: done") lists the modules and the design changes. `Reflect` is gone, index datatypes are closed under their fields (`IdxFlags`), and every substitution is coherent (`cohRepl`).
- **Possible gap in the thesis:** NOTES.md, "A possible gap in the preservation proof of Pico". `S_Case_Cong` keeps alternatives that `Alt_Match` typed against the old scrutinee, and the proof of C.46 says only "By induction". This is not confirmed. The kernel avoids the question with an index and a coercion on each retained match.

## Next, in the order of PLAN.md

Telescope checkpoint 2 is done (89/89 tests, full `check.sh` green on
flip 6, pushed at `8663c63`).

**Slice 4, step 5: applications of a retained constructor go through the telescope (`trConAppTele`), and an equality constraint arrow in a type becomes `TCoArr`; full check.sh green. A partial retained application as a binding still needs the dictionary form of its equation arguments (outside the subset).

**Slice 4, step 4: slot-driven expansions for missing and DEFAULT alternatives of an interleaved constructor; full check.sh green (DepTele 11/12 (plain/omit), the omitted interleaved alternative included in the omit mode). GHC keeps a patError alternative there, so the plain mode reports that binding outside the subset.

**Slice 4, step 3: a visibility-only
`DepFunCo` in the importer becomes `CoRefl` when its two ends
translate to the same kernel `TPi`; full check.sh green (`tagHidden` moved to DepTele.hs, 9 bindings).**

**Slice 4, step 2: a dependent record
(`Sigma`) through the importer (in DepTele.hs, 7 bindings checked), full check.sh green.**

**Slice 4, step 1: done (full `check.sh` green, including the new
`DepTele.hs`).** The importer reads a retained constructor's telescope
from `dataConRepArgBinders` and `dataConTeleBndrs` (`trSlots` in
`importer/DHCore/DepImport.hs`):
a retained field is an `SRField`, a telescope coercion is an `SEq` at
its recorded field position, and the result equations come last.
Worker and wrapper arguments are consumed in telescope order
(`takeSlotArgs`), alternatives bind in telescope order (`ELamR` at a
retained field), and `importer/examples/DepTele.hs` (the `MkLt`
shape) checks at -O0 and is wired into `scripts/check.sh`. Ordinary
constructors keep the grouped translation. Limits of this step: no
existentials in a retained telescope, no partial application of a
retained constructor, and no missing or `DEFAULT` alternative of an
interleaved constructor. One compiler finding came out of it
(FINDINGS.md, 2026-11-30 20:36): `dataConInstOrigArgTys` panics on a
retained telescope. Next in slice 4: the rest of the dependent forms
(PLAN.md); retained constructor fields (`Sigma`) build on the same
positions.

Then slice 4 (the other dependent forms), and slice 5 (newtypes and representational coercions). The optional switch to scope-indexed syntax is described at the end of PLAN.md. Record new ideas as future work in PLAN.md.

## How to run

- Full check: `DHCORE_GHC=<fork ghc> scripts/check.sh`. It takes about 4 minutes. Run it as a queued job, and do not edit the tree while it runs.
- Importers: `scripts/import.sh FILE [OPT ...]` (plain kernel) and `scripts/import-dep.sh FILE [OPT ...]` (second kernel). Each one also runs a mutation pass, in which the kernel must reject every changed binding.
- Repros: `DHCORE_GHC=<ghc> repros/check-repros.sh` prints REPRODUCES or CHANGED for each repro.
- Compile one module and its dependencies: `scripts/ghc.sh p1bo --make -O0 -c src/DHCore/Dep/X.hs`. A rebuild without changes does nothing. With `-fno-code` every rebuild recompiles all modules, because of the recompilation bug below.
- Generated modules:
  - `scripts/gen-dep-lemmas.py > src/DHCore/Dep/Lemmas.hs`;
  - `scripts/gen-dep-fresh.py > src/DHCore/Dep/Fresh.hs`;
  - `scripts/gen-dep-fresh.py eq > src/DHCore/Dep/Eq.hs`.

  Format each generated module after you write it.
- Formatting: `fourmolu --mode inplace`, built against the fork. It formats `f (..)` exports.

## Compiler findings that shape the code

The findings, with minimal repros, are in the findings log of the compiler sweep. The repros in `repros/` are older. Workarounds in the code:

- **Export rule (795ddff):** each exported function of a dependent module is written `f (..)`, so that importers can reduce it in types.
- **No-change rebuilds with `-fno-code` recompile everything** ("[Missing bytecode]"): repro `MissingBytecodeRecomp/run.sh`. Code builds are fixed on 1bf5e5c152. After a compiler promotion, delete `_build/<tag>`. Stale interfaces gave false errors in dependent-base.
- **A one-line wrapper has no source equations for a retained argument** (`WrapRetained.hs`): write the body out. `flagsOf` writes out the fixed point.
- **A function name that is not in scope in a signature becomes a type variable** (`TyVarTrap.hs`), without a diagnostic. A rule that mentions the function then says less than intended. Import every function that a signature names. Check with `--show-iface` for quantified variables whose kind contains `->`; the kernel has none.
- **A dependent case on an application does not refine** (`CaseApp.hs`): pass the result as a retained argument `r` with `r :~: f x`, and match `r` by equations (`pushOf` in `DHCore.Dep.Check`).
- **A Given between a retained variable and a constructor term is unused** (`RetainedReflGiven.hs`): match the retained value with equations, use evidence GADTs, or pass a retained copy (`IsTy`, `Got`).
- **A variable pattern for a retained argument expands to all constructors** (`EmptyCaseExpansion.hs`). Under term functions this fails, so name the constructors, and route each one to a helper with a generic argument (`reflTmWk`, `caseRScrut`, `caseRStepOf`). A nested pattern in a retained match needs every constructor listed.
- **No top-level constants in a right-hand side or a retained index** (`ConstantInRhsNotCertified/`): write the junk values out (`TCon Zero []`, `CoRefl (TCon Zero [])`, `ETy (TCon Zero [])`).
- **In types, a promoted constructor whose name is also a type needs a tick:** `'Repl`.
- **A non-dependent module (tests, drivers)** can call `foreach` functions, but its signatures cannot mention term values. Wrap such a call, as `synthTy` in `importer/DepMain.hs` does.
- **A list literal in a recursive function does not reduce in types at -O1 and above** (`repros/ListLitCert.hs`): write lists with `(:)` (`eraseTy`).
- **A dependent case on the head of an application under a GADT match** reports an empty case in an impossible alternative as non-exhaustive (`repros/DepMatchApp.hs`): match the head with one equation for each constructor (`Par.hs`).
- **`-ddump-totality` reports mutual recursion as unknown**: it does not show that the lemmas terminate. Check each recursion by hand, and never write a lemma as a loop.
- **Status of `check-repros.sh` on 1bf5e5c152:**
  - Still reproduce: `TopLevelConstantIndex`, `KindPolyRetained`, `EmptyCaseExpansion` and `TotalityVsCertification`. `LocalClosedEval` still fails, with a new message (the marker of the script is stale).
  - Fixed (they compile): `PolyRecAccumNotCertified`, `NonRecIndexedNotCertified`, `PromotedRetainedField`, `UncalledNotCertified`, `RetainedGivenCongruence`, `RetainedReflGiven`, `RetainedNestedList`, `RetainedFieldOrderLint`, `ConstantInRhsNotCertified`, `GeneratedInaccessible` and `ClosedEvalNumeral`. Some workarounds in the kernel (the `ts :~: us` fields of `IsTys`, evidence GADTs for Givens) can go in a later change.
  - `WrapperNotCertified` now fails with GHC-25897, probably because of the export rule (its export lists have no `(..)`). `NoBackendDependentCore` and `GeneratedInaccessible` print CHANGED and are not triaged. `ListLitCert` and `DepMatchApp` reproduce.

## Gotchas

- `main` is public. Push only fast-forward and never force. The author is Matthias Pall Gissurarson <mpg@mpg.is>. Commits and files must not contain local paths, workspace names, or any mention of an assistant.
- Report compiler bugs in the findings log of the compiler sweep. Do not change other repositories.
- Flip 6 dropped the implication from `-XDependentTypes` to `NoListTuplePuns` (`c6af0de`): modules that write list or tuple values in types carry `{-# LANGUAGE NoListTuplePuns #-}` on the `DependentTypes` line. New modules that do need it too (`Erase` got it for its empty lists in types). Promoted `[]` at a known kind only elaborates with an explicit kind annotation: write `[]` as a value-level pattern and `'[] @a` as a promotion.
- A change to the constructors of `Ty`, `Co` or `Expr` needs the generators: `scripts/gen-dep-lemmas.py`, `scripts/gen-dep-fresh.py` (and its `eq` mode), and `scripts/gen-dep-untyped.py` for the erased terms.
