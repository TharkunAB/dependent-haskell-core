# Handoff (2026-12-02)

## State

This tree builds, and `scripts/check.sh` is green on `3f4bda2ef3` (Wave 13+14+15, `hiVersion 83`). The last green results are:

- 286/286 tests at -O0 and at -O2, with `-dcore-lint -dstg-lint` (forcing all derivations and verifying both forward and converse multi-step type erasure `eraseSteps`/`reflectSteps`; 0 warnings);
- the compile-time checks (`test/Static.hs`, `test/DepStatic.hs` including `depReflectIdApp`, `depDerivRCoPiD`, `depDerivCoPiDom`, `depDerivCoGRefl`, and `test/CompileTime.hs` for both kernels);
- the Core importer on `Demo.hs` (at -O0, -O1 and -O2) and on `Outside.hs`;
- the dependent importer on `DepTag.hs`, `DepLazy.hs` (13/13 including `useF`, `congF`, `congF2`, `congF2b`), `DepVec.hs`, `DepPlus.hs` (15/15 at -O0, 17/17 at -O1), `DepNewtype.hs` (52/52 at -O0, 51/51 at -O1 and -O2), `DepTele.hs` (17/19 plain, 19/19 omit, including `IxR` and `BeforeR`), `DepEq.hs` (28/28 at -O0, 29/29 at -O1 and -O2, including `(:~:)` and boxed `(~)` at both index kinds and kind `Type`, nominal `CoArr`/`CoDom`/`CoCod`, `useTB`, `ApartCon`/`ApartHead` omitted alternatives, and partial retained wrappers), `DepHO.hs` (19/19 at -O0, 24/24 at -O1 and -O2, including `FunBox`, `Dec`, `Iso`, `PolyBox`, `DepFunBox`, and nominal/representational casts on higher-order ADTs), `DepParamIdx.hs` (16/16 at -O0, 18/18 at -O1 and -O2, covering general `KTy` kinds, parameterized promoted constructors and `ECaseR` on `L Bool` and `Maybe Nat`, coercionless/default branches, `KTy Age`, `KTy (Nat -> Nat)`, and open `forall (x :: a)`), `DepTeleKind.hs` (17/17 at -O0 without `Opt_ExplicitWriteSourceEquations`, 18/18 at -O1 and -O2, covering native kind-polymorphic `(:~:)` and `(~)`, `Is`, `Lookup`, dependent existential `DepEx` (`TagTyK`), and open retained field coercion `coerceOpenRet`), `DepHigherKind.hs` (30/30 at -O0, 33/33 at -O1, covering higher-kinded type constructors `KFun`, curried `TCon`/`TApp`, `CoApp`/`CoAppL`/`CoAppR`/`RCoApp`, `TCast`/`RCoInstArr`/`SPushRTAppArr`/`TagTyArr`, `IsCastSpine`/`CRVCast`/`SCastCon`, partial `RCoCon`, and higher-kinded GADTs `All`/`HKEx`), `DepClass.hs` (46/46 at -O0, 44/44 at -O1 and -O2, covering unary `UnaryClassTyCon` and multi-method `DataTyCon` type-class dictionaries, superclasses, higher-kinded classes, constrained GADTs/existentials, `Dict`, equality superclasses, and dependent-indexed classes), `DepDepFunCo.hs` (16/16 at -O0, 18/18 at -O1, 17/17 at -O2, covering non-reflexive `DepFunCo` `CoPiD`/`RCoPiD`/`CoPiDom`, `CoGRefl`, `R.CastTy`, and `bridgeCastTy`), `DepOutside.hs` (2/6 checked, 4/6 cleanly skipped: `useTmBox`, `useTypeFam`, `useCoercible`), and in the `omit` mode on `DepReject.hs` (1/2: `noW` proved impossible by multi-equation `EAbsurd`, inhabited `badW` rejected) and `DepTele.hs`;
- the real-world self-hosting milestone suite (`scripts/import-selfhost.sh`): 102 runs (76 distinct modules), 1,331 real-world bindings checked (0 failed, 1,139 mutated rejected / 0 accepted), including 17 100%-checked real modules (`Data.Ord.Dependent`, `Data.Bool.Dependent` 15/15, `Data.Either.Dependent.Internal`, `Data.Maybe.Dependent.Internal`, `Data.Maybe.Dependent` 6/6, `Data.Tuple.Dependent.Internal`, `Data.List.Dependent`, `Data.Function.Dependent`, `Data.Sigma.Dependent`, `Data.Iso.Dependent.Internal`, `Data.Relation.Dependent.Internal`, `Data.Algebra.Dependent.Internal`, `Data.Lattice.FixedPoint.Dependent.Internal`, `Data.Heap.Dependent.Internal`, `Data.List.Sorted.Dependent.Internal`, `Data.List.Thinning.Dependent.Internal` omit 8/8, `Data.List.Env.Dependent.Internal` omit 7/7, and `DHCore.Subst` 14/14) plus higher-kinded and type-class modules `Data.Relation.Rewriting.Dependent` (50/52 at -O0 and -O1), `Data.List.Dependent.All` (13 plain, 20 omit, 21 at -O1), `Data.Relation.WellFounded.Dependent` (3 at -O0, 4 at -O1), `Data.Category.Functor.Dependent` (18), `Data.Category.Limits.Dependent` (3), `Data.Category.Yoneda.Dependent` (3), `Data.Category.Topos.Dependent` (11), `Data.Category.Dependent` (15 at -O0 and -O1), `Control.Monad.Chain.Dependent` (19 at -O0, 21 at -O1), `Control.Monad.Lawful.Dependent` (10), `Control.Monad.Trans.Identity.Dependent` (1), `Control.Monad.Error.Class.Dependent` (6), `Data.List.Env.Dependent` (10), `Data.Tree.Dependent` (13), and our own second kernel (`DHCore.Dep.Syntax` 77, `Sig` 18, `Untyped` 44, `Ends` 42, `Step` 6, `Typing` 10, `Roles` 36, `Context` 9 plain / 26 omit);
- 11/11 negative controls (first and second kernel, runtime and compile-time, including `NegDepNewtypeAbsurd`);
- exact `TyVarTrap` `.hi` audit: 0 quantified type variables with `->` in their kind across all `DHCore*` interface files;
- Wave 12 (`0f45ea860f`) totality audit (`-fwrite-totality` across all 35 `DHCore*` interface files): 1,662/1,692 exported bindings verified `total` (98.2%), 0 `partial`, 10/10 plain kernel modules (`DHCore.*`) at 100.0% `total`, and 27/35 modules 100% `total` (only the 12-fn SCC in `DHCore.Dep.Weaken` and 6-fn SCC in `DHCore.Dep.Check` hit the 4,096 call-graph cap).

- **Plain kernel** (`src/DHCore/*.hs`): System F with algebraic datatypes, `case`, `let` and `fix`. It has:
  - a sound and complete checker;
  - progress and preservation;
  - an evaluator whose type states preservation;
  - checks that run inside the type checker at compile time;
  - an importer for -O0 to -O2 Core (`importer/Main.hs`).
- **Second kernel** (`src/DHCore/Dep/*.hs`): dependent Core of the fork. Slices 1, 1b, 2 (GADTs), 3 (source-table families), 4 (retained fields & `TermAppTy`), 5 (newtypes, roles & `ECastR`), and kind-`Type` equations with two-polarity consistency are done.
  - Slice 1b follows Pico (Eisenberg's thesis, chapter 5): any expression of an index datatype can occur in a type (`TTm`).
  - A cast of a constructor moves into its fields (`SPush`, S_KPush).
  - Type safety rests on the consistency of closed coercions, as in the thesis (section 5.10): role-independent coercion erasure with the `UNom` barrier (`DHCore.Dep.Erase`), two-polarity parallel rewrite relations (`ParNom` and `ParRep`) with fuel-free Takahashi confluence via `dependent-math` (`DHCore.Dep.Par`), and mutually recursive completeness (`DHCore.Dep.Complete`, Lemma C.62), which directly gives `closedCon`, `absurdClosed`, and representational head consistency without a separate `Agree` module or `NomJoin` wrapper. NOTES.md records the deviations from the thesis.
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
- **Nominal equations at kind `Type`, nominal arrow/quantifier coercions,
  full `Apart`, and two-polarity parallel reduction (done):**
  generalized `KCoArr`, `TyCoLam`, `WfSlotsEq`, `CFieldR`, `CCoArrL`, and
  `CCoArrR` to any `WfKind` (including `KType`); added nominal `CoArr`,
  `CoAll`, `CoPi`, `CoDom`, `CoCod`, and `CoInst`; generalized `Apart` to
  `ApartPro`/`ApartCon`/`ApartHead`; replaced `RoleTable`-indexed erasure,
  `Agree.hs`, and `NomJoin` with role-independent `DHCore.Dep.Erase`
  (`UNom` barrier), two-polarity `ParNom`/`ParRep` with fuel-free
  Takahashi confluence in `DHCore.Dep.Par`, and unified `completeN` /
  `completeR` in `DHCore.Dep.Complete`. Extended `DepImport.hs` and
  `DepEq.hs` (`useTB`, `(:~:)` and `(~)` at `Type`, nominal `CoArr`/
  `CoDom`/`CoCod`, `ApartCon`/`ApartHead`), and expanded
  `scripts/import-selfhost.sh` to 37 runs / 473 checked bindings (11
  modules 100% checked, including `Data.Bool.Dependent` at `-O0`/`-O1`,
  `Data.Heap.Dependent.Internal`, and `Data.List.Sorted.Dependent.Internal`).
- **Slice 6a (done): General kinds `KTy Ty`, parameterized promoted constructors & `ECaseR`, Pico `S_PushIrrel`, and first-order totality in `StepLemmas`.** Replaced `KIdx Nat` with `KTy Ty`, deleted `IdxFlags`/`IdxDecl`/`flagsOf`, parameterized `TPro d i ts fs` and `CoPro d i ts kos`, added `TagRet` and `CoAllDom`/`RCoInstK`/`SPushRTAppK`, expanded `DepImport.hs` + `DepParamIdx.hs` + `import-selfhost.sh` (552 -> 721 real-world bindings checked), and refactored `DHCore.Dep.StepLemmas` endpoint helpers to first-order `IsJust`/`IsJust2` extractors (1,226/1,330 = 92.2% total, 32/35 `DHCore*` modules 100% total).
- **Slice 6b (done): Dependent parameter and slot telescopes, `irTcTyVars`/`irExTyVars`/`ir_fields` roles, and Pico `S_KPush` (`TagTyK`).** Switched declaration parameter kinds (`WfKinds`), constructor slots (`WfSlots`), `KArgs`, `SlotsOk`, and `galtTy` to standard de Bruijn `(:)` telescope order (`revTys`), deleting `ClosedKind`/`ClosedTy`/`ClosedTys`, `snocEntry`, `snocTy`, `snocRole`, `appendTys`, `slotsTys`, `conSlots`, `EqSlotAt`, `IdPrefix`, `SameLen`, and `SlotDrop`. Aligned `DHCore.Dep.Roles` (`RoleKinds`, `RSEx`, open `RSFieldR`) with GHC's `GHC.Tc.TyCl.Utils`, added `TagTyK` + `pushXsOrd`/`pushXsOrdR` reusing `CoField`/`CoFieldR` with zero-step erasure, updated `DepImport.hs` to selective `Type`-only monomorphisation (`maskOf`), polymorphic `CoCall` (`trCallCo`), heterogeneous `eqSpec` guards, omitted retained-match `EAbsurd`, and `Core.Pack`/`Core.Unpack` skips, added `DepTeleKind.hs` (`17/17` at `-O0`, `18/18` at `-O1`/`-O2`), and expanded `import-selfhost.sh` from 721 to 898 real-world bindings checked.
- **Slice 7 (done): Higher-kinded dependent kind arrows (`KFun`), curried `TCon`/`TApp`, `TCast`/`RCoInstArr`/`SPushRTAppArr`/`TagTyArr`, `IsCastSpine`/`CRVCast`/`SCastCon`, and GHC-exact roles.** Added `KFun Kind Kind` (with `TypeRetKind`), curried 0-ary `TCon Nat` + `TApp Ty Ty` (`tConApp`/`tConSpine`), higher-kinded type casts `TCast Ty RCo` restricted to `KFun` (`RCoInstArr`/`SPushRTAppArr`/`TagTyArr`), cast-headed datatype spines (`IsCastSpine`/`CRVCast`/`SCastCon`), homogeneous `CoApp`/`CoAppL`/`CoAppR`/`RCoApp`, prefix `RCoCon` with `sameLenKinds`, GHC-exact `RoleTy` (`RTCon`/`RTApp`/`RTDApp`), and curried `UNode Zero d []` + `UTyApp` Takahashi confluence (`Par` 252/252 total, `Complete` 51/51 total, `Eval` 23/23 total). Added `DepHigherKind.hs` (`30/30` at `-O0`, `33/33` at `-O1`) and expanded `import-selfhost.sh` to 95 runs / 1,159 real-world bindings checked (including `Data.Relation.Rewriting.Dependent` 50/52, `Data.List.Dependent.All` 20 at `-O1`, `Data.Category.Functor.Dependent` 10, `Data.Category.Limits.Dependent` 3, `Data.Function.Dependent` 8/8 100%, and `DHCore.Dep.*` +70 bindings).
- **Wave 12 & `AUDIT.md` closure (done):** proved converse erasure simulation (`reflectStep`/`reflectSteps`, System DC Lemma 5.13) in `DHCore.Dep.EraseThm` via strictly decreasing `headCastWeight` (`eraseStepW`, `reflectStepBound`), verified across all evaluation tests in `test/DepTests.hs` and at compile time in `test/DepStatic.hs` (`depReflectIdApp`); hardened `sourceFun` exact-owner lookup in `DepImport.hs`; removed `Opt_WriteSourceEquations`/`Opt_ExplicitWriteSourceEquations` workaround in `DepMain.hs` on Wave 12 (`0f45ea860f`); verified `Data.Category.Monad.Dependent` compiles cleanly with 0 Core Lint errors; added `repros/CseListLitCert.hs` and `repros/O0DepDropUnfoldings.hs`; documented explicit importer projection boundaries in `NOTES.md` and `README.md`; and completed the Wave 12 totality audit (1,662/1,692 exported bindings = 98.2% `total`, 10/10 plain kernel modules 100% `total`).
- **Next:** the remaining items in `PLAN.md`:
  - **Slice 8 (`8a`–`8f`, approved):** type-class dictionaries (`8a`, importer-only), non-reflexive `DepFunCo` (`8b`), `TTm` in constructor slots/equations/newtypes via `RoleExpr` (`8c`), `ExistsTy` (`8d-exists`), matchability flags (`8d-match`), unboxed primitives/literals (`8d-prim`), Pico `Co_Case` (`8e`), and scope-indexed `Fin n` syntax migration (`8f`).

## How to run

- Fast dev gate: `DHCORE_GHC=<fork ghc> scripts/check.sh fast`. Shares one `-O0 -dynamic-too` build (`-j4`) across kernel tests, `CompileTime.hs`, both importers (`both` mode compiles each module once for plain + mutate), `-O0` examples, and all 11 negative controls (zero kernel recompilations).
- Full milestone gate: `DHCORE_GHC=<fork ghc> scripts/check.sh` (or `scripts/check.sh full`). Adds `-O2 -dcore-lint -dstg-lint` (`-j4`), multi-opt examples, `scripts/import-selfhost.sh` (parallel `-O0`/`-O1` with `both` mode), and the exact `TyVarTrap` `.hi` audit. Run as a queued job, and do not edit the tree while it runs.
- Importers: `scripts/import.sh FILE [OPT ...]` (plain kernel) and `scripts/import-dep.sh FILE [OPT ...]` (second kernel). Each compiles once per opt level (`both` mode) and runs both plain checking and mutation checking.
- Repros: `DHCORE_GHC=<ghc> repros/check-repros.sh` prints REPRODUCES or CHANGED for each repro.
- Compile one module and its dependencies: `scripts/ghc.sh p1bo --make -O0 -c src/DHCore/Dep/X.hs`. A rebuild without changes does nothing. With `-fno-code` every rebuild recompiles all modules, because of the recompilation bug below.
- Generated modules:
  - `scripts/gen-dep-lemmas.py > src/DHCore/Dep/Lemmas.hs`;
  - `scripts/gen-dep-fresh.py > src/DHCore/Dep/Fresh.hs`;
  - `scripts/gen-dep-fresh.py eq > src/DHCore/Dep/Eq.hs`.

  Format each generated module after you write it.
- Formatting: `fourmolu --mode inplace`, built against the fork. It formats `f (..)` exports.

## Compiler findings that shape the code

The repros in `repros/` record compiler limitations and bugs found by this project. On `0f45ea860f` (Wave 12), 35 of 38 repros are fixed or changed, 1 (`DepMatchApp.hs`) is stock GHC `#15450`, and 2 fork bugs remain open (`CseListLitCert.hs`, `O0DepDropUnfoldings.hs`, both queued for Wave 13; `repros/README.md`). Workarounds still active in the code:

- **Export rule:** each exported function of a dependent module is written `f (..)`, so that importers can reduce it in types.
- **No-change rebuilds with `-fno-code` recompile everything** ("[Missing bytecode]"): after a compiler promotion, delete `_build/`.
- **A function name that is not in scope in a signature becomes a type variable** (`TyVarTrap`), without a diagnostic. Import every function that a signature names. Check with `--show-iface` for quantified variables whose kind contains `->`; the kernel has none.
- **A dependent case on an application does not refine:** pass the result as a retained argument `r` with `r :~: f x`, and match `r` by equations (`pushOf`, `pushROf`, `castRValNew` in `DHCore.Dep.Check`).
- **A dependent case on the head of an application under a GADT match** (`repros/DepMatchApp.hs`, stock GHC `#15450`): reports an empty case in an impossible alternative as non-exhaustive; match the head with one equation per constructor (`triangleApp`, `triangleCase`, `triangleCaseR` in `DHCore.Dep.Par`).
- **In types, a promoted constructor whose name is also a type needs a tick:** `'Repl`.
- **A non-dependent module (tests, drivers)** can call `foreach` functions, but its signatures cannot mention term values. Wrap such a call, as `synthTy` in `importer/DepMain.hs` does.
- **Status of `check-repros.sh` on `0f45ea860f`:** 35 `CHANGED`, 2 open fork bugs (`CseListLitCert`, `O0DepDropUnfoldings` — both queued for Wave 13), and 1 stock GHC `#15450` (`DepMatchApp`). Earlier workarounds for fixed bugs (monomorphic `Is*`/`Got`/`SlotVal` wrappers, `SNat` in `Roles.hs`, `-Wno-inaccessible-code` pragmas, `RetainedGivenCongruence` variable helpers, `RetainedReflGiven` destructors, `StepLemmas`/`Erase` intermediate GADTs, `SameModuleWrapperNotCertified` in `flagsOf`, `UncalledNotCertified` dummies, and `Opt_ExplicitWriteSourceEquations` in `DepMain.hs`) have been removed.

## Gotchas

- `main` is public. Push only fast-forward and never force. The author is Matthias Pall Gissurarson <mpg@mpg.is>. Commits and files must not contain local paths, workspace names, or any mention of an assistant.
- Report compiler bugs in the findings log of the compiler sweep. Do not change other repositories.
- Flip 6 dropped the implication from `-XDependentTypes` to `NoListTuplePuns` (`c6af0de`): modules that write list or tuple values in types carry `{-# LANGUAGE NoListTuplePuns #-}` on the `DependentTypes` line. New modules that do need it too (`Erase` got it for its empty lists in types). Promoted `[]` at a known kind only elaborates with an explicit kind annotation: write `[]` as a value-level pattern and `'[] @a` as a promotion.
- A change to the constructors of `Ty`, `Co` or `Expr` needs the generators: `scripts/gen-dep-lemmas.py`, `scripts/gen-dep-fresh.py` (and its `eq` mode), and `scripts/gen-dep-untyped.py` for the erased terms.
