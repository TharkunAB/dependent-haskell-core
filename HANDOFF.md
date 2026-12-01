# Handoff (2026-12-01)

## State

This tree builds, and `scripts/check.sh` is green on the current compiler
of the fork (`79e8d2325e`, `_build/current`). The last green results are:

- 186/186 tests at -O0 and at -O2, with `-dcore-lint -dstg-lint` (forcing all derivations and verifying type erasure);
- the compile-time checks (`test/Static.hs`, `test/DepStatic.hs`, and `test/CompileTime.hs` for both kernels);
- the Core importer on `Demo.hs` (at -O0, -O1 and -O2) and on `Outside.hs`;
- the dependent importer on `DepTag.hs`, `DepLazy.hs` (13/13 including `useF`, `congF`, `congF2`, `congF2b`), `DepVec.hs`, `DepPlus.hs` (15/15 at -O0, 17/17 at -O1), `DepNewtype.hs` (51/51 at -O0, 50/50 at -O1 and -O2), `DepTele.hs` (17/19 plain, 19/19 omit, including `IxR` and `BeforeR`) and `DepOutside.hs`, and in the `omit` mode on `DepReject.hs` and `DepTele.hs`;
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
  - The acceptance cases `tagDouble`, `useInType`, `callComputed`, `fieldTag` and `useF` are in the subset (`importer/examples/DepLazy.hs`). `useF` is a retained function of type `Nat -> Nat`.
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

Slice 4 is done. `TPi` and `ELamR` bind a term of any type of kind
`Type`. A use of that term as an index still needs an index datatype.
`useF`, `congF`, `congF2` and `congF2b` in `importer/examples/DepLazy.hs`
cover `TermAppTy`, `TermAppCo`, and curried `AppCo`. `DepTele.hs` covers
retained records (`Sigma`), interleaved equations, existentials after a
retained field (`IxR`, flip 7 C1.2), and ordinary fields before a
retained field in `DEFAULT` and omitted alternatives (`BeforeR`).
`ExistsTy` and matchability flags are strict extensions (PLAN.md).
Open limit from earlier importer steps: a partial retained application as
a binding (dictionary-form equation arguments, or linear multiplicity
`sub-mult` `UnivCo`).

**Slice 5 is done.** The role of a coercion is a second judgment.
`CoHas` stays nominal. NOTES.md, "Representational coercions are a
second judgment", records the decision and the thesis citations.
- **Slice 5, checkpoint 1 (done):** `Decl` gains `MkNewDecl (List Kind) Ty`,
  with `NoTmTy` (no `TTm` in the representation type), `KNew`, `WfNew`,
  and `WfDeclsNew` (`src/DHCore/Dep/Sig.hs`, `Typing.hs`, `Context.hs`,
  `Weaken.hs`, `Rel.hs`, `Subst.hs`, `Agree.hs`, `Preserve.hs`, `Ends.hs`,
  `StepLemmas.hs`, `Check.hs`). Datatype rules (`TyCon`, `TyCase`,
  `TyCaseR`, `CField`, `KPro`, `IdxFlags`) reject newtypes; datatype fields
  can hold newtype types (`paramsKind`/`substParamsAppend` handle `KNew`).
  Added repro `repros/NestedPatternFailJoinNotCertified.hs` (factoring
  `envTysDecl`/`envTysRDecl` in `Ends.hs` keeps source tables).
- **Slice 5, checkpoint 2 (done):** added roles (`Role`, `RoleTable`,
  `composeRole`, `RoleTy`/`RolesSig`), representational coercions (`RCo`,
  `RArg`, `RCoHas`/`RCoArgs` with all 13 forms including `RCoNew`,
  `RCoSub`, `RCoArr`, `RCoAll`, `RCoPi`, `RCoCon`, `RCoDom`, `RCoCod`,
  `RCoInst`, `RCoPiDom`), shift/substitution lemmas, weakening, relevance,
  and substitution preservation (`Syntax.hs`, `Sig.hs`, `Lemmas.hs`,
  `Fresh.hs`, `Eq.hs`, `Untyped.hs`, `Typing.hs`, `Context.hs`,
  `Weaken.hs`, `Rel.hs`, `Subst.hs`). Added `DHCore.Dep.Roles`
  (constructive least-fixed-point role inference `inferLeastRoles` with
  soundness and minimality proofs), fuel-free parallel newtype unfolding
  `PNew` in `DHCore.Dep.Par`, phantom-erasing `DHCore.Dep.Erase` with
  `eraseSubstParams`, `NomJoin` + `completeN` + `completeR` +
  head-consistency corollaries in `DHCore.Dep.Complete`, `rcoSynth` /
  `checkRCoClosed` in `DHCore.Dep.Check`, and 30 new role/RCo tests in
  `test/DepTests.hs` (141/141 passing). Added 3 compiler repros:
  `SameModuleWrapperNotCertified.hs`, `SimplifierFloatRetainedArgLint.hs`,
  and `FloatOutBottomCoercionOrderLint.hs`.
- **Slice 5, checkpoint 3 (done):** added representational casts
  (`ECastR`), push coercions (`CoFieldR`, `CoCoArrL`, `CoCoArrR`,
  `RCoInstR`, `RCoCoInst`, `RCoField`), `CastRValue` (`CRVLam`, `CRVNew`)
  in `Value sig`, and the 8 new reduction rules (`SCastNomR`,
  `SCastRCong`, `SCastRTrans`, `SPushRCon`, `SPushRApp`, `SPushRAppR`,
  `SPushRTApp`, `SPushRCoApp`) across `Syntax.hs`, `Lemmas.hs`,
  `Fresh.hs`, `Eq.hs`, `Ends.hs`, `Step.hs`, `Typing.hs`, `StepLemmas.hs`,
  `Context.hs`, `Weaken.hs`, `Rel.hs`, `Meta.hs`, `Subst.hs`, `Agree.hs`,
  `Par.hs`, `Erase.hs`, `Complete.hs`, `Preserve.hs`, `Eval.hs`, `Run.hs`,
  `Check.hs`, and `importer/DepMain.hs`. Mutually recursive `completeN`
  and `completeR` prove consistency; `Preserve.hs`, `Eval.hs`, and
  `Run.hs` prove type safety and progress for all push rules (including
  `FloatOutBottomCoercionOrderLint` workaround in `Eval.hs`: monomorphic
  `Progress sig e` return type on `castRNotData`). Added 41 typing,
  `RCo`, evaluation, and negative control tests in `test/DepTests.hs`
  (182/182 passing at `-O0` and `-O2`, 0 `TyVarTrap` hits).
- **Slice 5, checkpoint 4 (done):** extended `importer/DHCore/DepImport.hs`
  for newtype declarations (`MkNewDecl` via `newTyConInstRhs`, rejecting
  `TTm` in representations), newtype constructors (`newtypeConApp`),
  role-dispatched `Core.Cast` (`ECast` vs `ECastR`), representational
  coercions (`trRCo`, including eta-reduced newtype axioms under
  `AppCo`/`TransCo`/`SymCo`, `DepFunCo` with reflexive domain, and
  phantom `UnivCo` at `tyConRoles` phantom slots as `RAPhant`), and
  `DEFAULT`-only `case` on newtypes. `DepPlus.hs -O1` now checks 17/17
  (0 skipped, 14 mutated rejected). Added `importer/examples/DepNewtype.hs`
  (51/51 at `-O0`, 50/50 at `-O1` and `-O2`, 39 mutated rejected) and wired
  it into `scripts/check.sh`.
- **Type erasure theorem (thesis 5.11), derivation forcing, and compile-time
  checks (done):** added `src/DHCore/Dep/EraseThm.hs` (proving `irrelSubst`,
  `eraseStep` / Theorem C.83, `eraseSteps`, `rStepNotValue` / Lemma C.84,
  and `typesDoNotBlock` / Theorem C.86, with `evalRTerm` showing zero
  runtime steps for all nominal/representational casts and newtype
  wrap/unwrap), `src/DHCore/Dep/Force.hs` (`derivSize`, `wfSigSize`,
  `rcoSize`, `accepts`), `test/DepStatic.hs`, second-kernel checks in
  `test/CompileTime.hs`, and `test/negative-ct/NegDepAcceptsWrong.hs`
  (186/186 tests passing at `-O0` and `-O2`, 0 `TyVarTrap` hits).
- **Next:** the remaining items in `PLAN.md`:
  - **Switching to scope-indexed syntax** (`PLAN.md`, end): prototyping
    scope-indexed `DHCore.*` on `79e8d2325e` showed that although
    `PolyRecAccumNotCertified` and `NonRecIndexedNotCertified` are fixed,
    six further compiler gaps still block a clean switch without distorting
    the syntax into tagged unions and singleton witnesses:
    `MutRecIndexedNotCertified`, `NonRecPolyAppIndexNotCertified`,
    `RetainedArgNotCertified`, `SameModuleIndexedHelperNotCertified`,
    `PromotedRetainedGadtTypeable` (GHC-45510), and `ClosedEvalRetainedCtor`.
    Minimal self-contained repros for all six are in `repros/`.
  - **Strict extensions** (`PLAN.md` & `FINDINGS.md` QUESTION): `ExistsTy`,
    matchability flags, `Co_Case`, literals, and whether to wait for the
    certification fixes above before converting `DHCore.*` / `DHCore.Dep.*`.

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
- **Fixed in `e2901780fa`: a list literal in a recursive function did not reduce in types at -O1 and above** (`repros/ListLitCert.hs`). The `(:)` spelling in `eraseTy` is retained.
- **A dependent case on the head of an application under a GADT match** reports an empty case in an impossible alternative as non-exhaustive (`repros/DepMatchApp.hs`): match the head with one equation for each constructor (`Par.hs`).
- **`-ddump-totality` reports mutual recursion as unknown**: it does not show that the lemmas terminate. Check each recursion by hand, and never write a lemma as a loop.
- **Status of `check-repros.sh` on `79e8d2325e`:**
  - See `repros/README.md` for the full table. Of the original 20 repros, 17 print `CHANGED` (including `PolyRecAccumNotCertified`, `NonRecIndexedNotCertified`, `TotalityVsCertification`, and `ListLitCert`) and 3 still reproduce (`TopLevelConstantIndex`, `KindPolyRetained`, `DepMatchApp`).
  - Twelve new repros reproduce on `79e8d2325e`: `TotalityListIndexNonPositive.hs` (strictly positive GADTs indexed by `List`-containing datatypes are flagged non-positive, GHC-92841), `WriteTotalityUnexportedPanic.hs` (`-fwrite-interface -fwrite-totality` panics in `GHC.Iface.Recomp` when an exported function's totality reason names an unexported helper), `NestedPatternFailJoinNotCertified.hs` (nested multi-constructor match in column 1 with `Zero` in column 2 followed by wildcard + `Succ` desugars with a `fail` join point calling `patError` and drops its source table, GHC-83605), `SameModuleWrapperNotCertified.hs` (a non-recursive wrapper `f x y = g x y` gets no source equations in its own module even when exported with `f (..)`, GHC-83605), `SimplifierFloatRetainedArgLint.hs` (at -O2, the Simplifier floats a retained function-call argument before a case split without casting the dependent argument, failing Core Lint), `FloatOutBottomCoercionOrderLint.hs` (at -O2, FloatOut floats a bottoming expression from under a GADT match and puts coercion binders before the retained term binder they mention, failing Core Lint with `Invalid runtime index`), `MutRecIndexedNotCertified/` (mutually recursive functions on a `Nat`-indexed GADT get no source table), `NonRecPolyAppIndexNotCertified/` (non-recursive functions on `Maybe (Fin n)` get no source table), `RetainedArgNotCertified/` (recursive functions with a dependent `foreach (n :: Nat)` argument get no source table, GHC-70565), `SameModuleIndexedHelperNotCertified/` (recursive indexed functions calling a same-module helper get no source table), `PromotedRetainedGadtTypeable.hs` (promoting a retained-field constructor in a GADT constructor index fails `Typeable` with GHC-45510), and `ClosedEvalRetainedCtor/` (the closed evaluator does not reduce calls taking a retained-field constructor).
  - `-ddump-totality` over `src/DHCore/Dep`: `unknown (mutual recursion)` dropped to 0 (371 total / 529 unknown with `-fno-code`; 522 total / 378 unknown with `-fwrite-totality` before the `DHCore.Dep.Check` panic, with 35 strictly positive GADTs flagged non-positive by `kindHoldsTypes`).

## Gotchas

- `main` is public. Push only fast-forward and never force. The author is Matthias Pall Gissurarson <mpg@mpg.is>. Commits and files must not contain local paths, workspace names, or any mention of an assistant.
- Report compiler bugs in the findings log of the compiler sweep. Do not change other repositories.
- Flip 6 dropped the implication from `-XDependentTypes` to `NoListTuplePuns` (`c6af0de`): modules that write list or tuple values in types carry `{-# LANGUAGE NoListTuplePuns #-}` on the `DependentTypes` line. New modules that do need it too (`Erase` got it for its empty lists in types). Promoted `[]` at a known kind only elaborates with an explicit kind annotation: write `[]` as a value-level pattern and `'[] @a` as a promotion.
- A change to the constructors of `Ty`, `Co` or `Expr` needs the generators: `scripts/gen-dep-lemmas.py`, `scripts/gen-dep-fresh.py` (and its `eq` mode), and `scripts/gen-dep-untyped.py` for the erased terms.
