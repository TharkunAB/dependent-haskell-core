# Handoff (2026-12-07)

## In flight (update this section at each integration)

`origin/main` includes `5ff69ed` (**Slice `9b` item 2: `KCoFun`, Option B
`TCApp Ty Co`, homogeneous `CoCApp`, `CoCoArr` / `Co_PiCo` with
`AlmostDevoid` + `EraseCoerFree`, `cappKindWf` regularity, `.ohs` v6 +
lossless `.ohs v6 <-> .dhs` Surface support**) + Slice `9f` Linear Core
elevation (`c88589f`) + Full `.hs <-> .ohs <-> .dhs` triangle
(`5a86b46..420c266`) + Surface Option 2 `.dhs` verified frontend
(`1959d4b..9c057dd`) + Align Cleanups 2 & 3 (`fe1fad3..d5a688f`) + Slice
`9b-1` COMPLETE (`a5c4245`) + Desc Stages 1–3 (`-9,561` net LOC, zero code
generators) + Part (b) Combinators & live MicroHs `eval.c` validation +
Appendix C `11d` Batches 1–3. Verified on promoted Landing 5 compiler
`433f7a2164` (`hiVersion 87`): totality `#14024` **`8,978/8,978` across
`161` kernel modules with `0/0/0`** (`5,573/5,573` source-named); full gate
`#14025` with live `MICROHS_EVAL_C`: **`905/905`** at `-O0`/`-O2`,
`PASS CompileTime.hs`, `PASS TestOhsLink` (v1/3/4/5 rejected, v6 roundtrip),
`PASS external MicroHs eval.c validation`, `PASS Surface Dependent Haskell`,
`0 TyVarTrap`, **`PASS selfhost: 90 runs (65 distinct modules), 2,154
checked (0 failed), 1,739 mutated rejected`** (`DHCore.Dep.Context` `-O0`:
`52`).

Work on the local branches, in their planned order:

- **Slice 9b** (branch `team/slice9`). Steps 1, 2, 3, 4, and **5** of
  9b-1 are on `main` (`13b41a5`, `2988f42`, `7b3cff7`, `4184542`,
  `8341126`, `75ca3e1`, `4b5fd21`):
  - Step 1: constructor telescopes take Pico argument environments
    (`Arg = ArgTy Ty | ArgCo Co`). Accepted deviation:
    `substParamsInstD` requires a type entry (`argCo (argAt ts d) :~:
    unitCo`), satisfied by `Refl` at every call site.
  - Step 2 (Option A): `SEq` binds its nominal coercion and pushes
    `ArgCo` (`WfSlots` at `I.Bounds (lenCtx ps) (lenCtx ps)`,
    `RoleSlots` pushes `RNom`, `SlotsEq`/`envTysFrom`/`instSlotAt`
    thread `kos`, `galtTy` pushes `ArgCo (CoVar Zero)`). `SEqR` does
    not bind. `TPro`/`KPro` stay vanilla-only; promoted constructors
    with `SEq` or `SRField` use `TTm (ECon ...)` via `KTm (TyCon ...)`.
  - Step 3 (`γ@ω`, `8341126`): generalized `CoInst :: Co -> Co -> Co`
    (`CInst`, Pico `Co_InstIrrel`), added `CoInstR :: Co -> Co -> Co`
    (`CInstR`, Pico `Co_InstRel`, `HasKind` premises) and
    `CoCoInst :: Co -> Co -> Co -> Co` (`CCoInst`, Pico `Co_CInst`),
    extended `Par` (`joinNomSubst2`), `Complete`, `Check`,
    `DepImport.hs` (`DepInstCo.hs` real Core 4/4 at `-O0`/`-O1`/`-O2`,
    `+4` self-host checked), `Traverse.hs`, and `OHS.hs`.
  - **Step 4 (`75ca3e1`, `-3,010` net lines deleted):** indexed `Step`,
    `Value`, `CastRValue`, `PrimFieldReduction`, `PackedWitness`, and
    `StepsTo` by the local context `g` mutually recursively with
    `HasType`/`CoHas`/`RCoHas` (`CStep` in `relCtx g`), added Pico
    coercion-typing and `SameKindTag` premises, proved unconditional
    `coUnique`/`rcoUnique`/`valueNoStep`/`stepUnique` in every `g`,
    dropped `NoCoer g`, `Complete`, and `Roles` from `preserveOpen`
    (Theorem `C.46` in arbitrary contexts, removing the last temporary
    proof hypothesis in `src/DHCore/Dep/`), and deleted dead syntactic
    endpoint calculators (`coLeft`..`rcoEndsOk`) and 3 dead `Indexed/`
    modules (`Ends`, `Reduce/Cast`, `Reduce/Push`).
  - **Step 5 (`4b5fd21`, `-404` net lines deleted):** replaced nominal
    `CoField`/`CField` in `SPush` with Pico's `build_kpush_co` (Fig.
    5.14) in `DHCore.Dep.Ends` using zero new `Co` constructors, proved
    Theorem `C.45` (`kpushParamsOk`/`pushSlotsOk`), reserved tag
    `NCoFieldReserved` in `OHS.hs` (Option B1, stable `.ohs` v4 tags),
    and kept `CoFieldR`/`RCoField` intact for representational
    `SPushRCon` (`DHCore.Dep.Ends` self-host `21/21 checked / 0 outside /
    21 mutated rejected`).
  - **Step 6 (`cf0f892`, `-242` net lines deleted):** merged `SField` and
    `SRField` into one binding `SField` slot (`TagTm`), deleted `SRField`,
    `TagRet`, `LazyRet`, and all `FieldR` judgments across kernel, `Desc`,
    `Comb`, `Surface/Resolve.hs`, `DepImport.hs`, and `OHS.hs`, switched
    `galtTy (SField f)` to `mkRetFun Required`, threaded `env :: List Arg`
    through `KFields`/`altTy` (extending `TPro`/`KPro`/`ECaseR` to
    dependent all-field constructors), and added 6 `sigDepPair` tests
    (`865/865` at `-O0`/`-O2`).
  - **Step 7 (`a5c4245`, Slice `9b-1` COMPLETE):** added the `HEq#`
    worker / `HRefl` importer view in `DepImport.hs` (zero kernel edits,
    `importer/examples/DepHEq.hs` `17/0` at `-O0`, `16/0` at `-O1`/`-O2`,
    `10` mutations rejected; clears `"heterogeneous equation in a
    constructor: HRefl"` in `Data.Vec.Dependent.Properties`).
  - **Item 2 (`5ff69ed`, `.ohs` v6):** added `KCoFun`, Option B `TCApp Ty Co`
    replacing `TCo`, `cappKindWf`/`cappKindWfLocal` regularity (`C.43`),
    homogeneous `CoCApp`, `CoCoArr` (`Co_PiCo`) with `AlmostDevoid` +
    `EraseCoerFree`, generalized `Complete` to `AllAlmostDevoid`/`AllAlmostDevoidR`,
    bumped `.ohs` to `ohsVersion = 6`, and updated lossless `.ohs v6 <-> .dhs`
    (`Surface/*`, `SurfaceDhs`, `SurfaceHs`).
  - Next: Slice `9b` item 3 (approved: heterogeneous nominal equality
    binders, compact 7-constructor `KCo` + `CoKindDom`, unified `CoAllD`/
    `RCoAllD` with matchability coercion retiring the 3 ad-hoc `CoAll*`
    constructors, Option A deferring irreducible `KCoKind` cleanly to Slice
    `11c`), followed by item 4 (`Co_Lam`/`Co_CLam`/`Co_Fix`/`Co_Let`) and
    Slices `11c`/`11d` regularity follow-ups.
- **Slice 9f — Linear Core & graded multiplicities** (branch `team/linear`):
  Phase 2a standalone `src/DHCore/Dep/Linear/*` (`Mult`, `Usage`, `Preserve`,
  `CallByNeed`, `ScopedSelector`, `Consistency`, `Linear`) in progress;
  Phase 1 (`Mult` in `Syntax`/`OHS`/`Surface`/`DepImport` + `DepLinear.hs` +
  `dependent-linear`) follows Slice `9b` item 3.
- **Orthogonal logical & sized branches:**
  - Slice `10a-1` (`team/logical-10a1-main`, `DHCore.Dep.Logical.*` + reader
    glossary & citations): totality `#14020` passed (`165` modules,
    `9,709/9,709` `0/0/0`); full gate `#14043` running for integration onto
    `main` (with ~15-line adaptation to `5ff69ed`'s `KCoFun`/`TCApp`/`CoCApp`/
    `CoCoArr`).
  - Slice `10a-2` (`team/logical-10a2`, top-level `DHCore.Dep.Sized.*`
    modeling Agda / Abel et al. sized types): building `#14061` (branch push
    only until GHC's `sized-types` branch merges).
- **Gate & build speedups** (branch `team/ohs`): linking `check.sh full`
  tools against `-O2`, parallelizing `check.sh` Phases 2–4 and
  `import-selfhost.sh`, and adding warm `_build` seeding (`scripts/seed-build.sh`).
- **Appendix C (`11d`) independent proofs** (branch `team/meta`).
  - Batch 1 is on `main` (`205a28e..0acf2cc`, 349/349 new values total,
    `0/0/0`, `1,881 PASS / 0 FAIL` on `240bbe92a7`): machine-checked
    disproof of untyped `C.83` (`C83Counterexample`), `C.5`,
    `C.6(6)/C.10(6)/C.35(6)/C.36(6)` `WfCtx` lemmas (`ContextLemmas`),
    `C.52` (`ParExt`), unconditional `C.11` strengthening across all 7
    judgments (`Strengthen`), `C.12` erased & signature scoping plus
    pre-`11c` raw coercion scoping counterexample (`Scoping`),
    unconditional `C.20(1-2)` determinacy (`Determinacy`), unified
    `C.75` canonical forms, and `C.78`/`C.86` open `IrrelOnly` progress
    and erasure (`OpenEval`), re-exported via `DHCore.Dep.AppendixC`.
  - **Batch 2 is on `main` (`a4595d4..bd118b6`, +5 modules, +226 total
    values, 5,937/5,937 across 133 modules 0/0/0, full gate `#13702`
    `1,890 PASS / 0 FAIL` on `d55a163b67`):** `C.7`/`C.8`
    subcontext-returning lookups (`SubcontextLookup`), `C.39` identity
    telescopes + `C.24`–`C.26` heterogeneous vector snoc/append +
    `C.32` telescope coercion instantiation (`Telescopes`,
    `Telescopes.IdSubst`), `C.76` bare/cast value types & head
    consistency (`ValueTypes`), and `C.90` nominal congruence lifting
    (`Congruence`).
  - **Batch 3 is on `main` (`71f4382..5776fd6`, +3 modules, +145 total
    values, 6,616/6,616 across 143 modules 0/0/0, full gate `#13782`
    `1,929 PASS / 0 FAIL`):** `C.21`–`C.23` snoc-ordered `TeleCevOk`
    prepending + `C.27` `Vec`/`Cev` equivalence + `C.28` vector lengths
    (`Telescopes.Cev`), `C.31` unified telescope application + `C.30`
    sound inversion & **second machine-checked Eisenberg thesis gap
    `c30UnrestrictedFalse`** for `f : forall a. a` (`AppSpine`), and
    `C.37` simultaneous vector substitution across all 7 judgments
    (`VecSubst`).
  - All standalone Appendix C (`11d`) items are now complete; remaining
    regularity rows (`C.9`, `C.43`, `C.44`, `C.60`, `C.62(2)`, `C.89`)
    wait on Slice `9b`/`11c`, and `team/meta` is parked cleanly.
- **`.ohs` imports** (branch `team/ohs`). Named `.ohs` v4 (Slices 1–3,
  `a0e84c9..1fec071`) and **Slice 4** (L1 transparent recursive groups,
  `274c8ae..8dca73d`) are on `main`:
  - v4 uses canonical `DeclKey` / `GlobalKey` references, per-slot
    virtual base (`SlotVal`/`SlotEq`), per-item ABI hashing recomputed
    on link, diamond bundled non-home declaration deduplication, and
    unified `DHCoreHost.Traverse` (`src/DHCore/Dep/*` untouched).
  - Slice 4 translates closed-type mutually recursive source-table
    groups as transparent rows on canonical `GKGroup`/`DKGroup`, with
    2-slot `CloseTransparent` checks and rejecting controls in
    `RawLocalGroup.hs`/`RawOhs.hs`, linear `stepN` in
    `unfoldGroupMember`, preserved external `SKGroupTuple` sharing in
    `buildPlainGroup`, and cross-module ABI stability (`DepLinkEven` /
    `DepLinkEvenDown` / `DepEvenValOnly`, zero RTS blowup).
  - **Standalone closed `.ohs` v4 `--bundle` (with `--entry`
    tree-shaking) + `-I`/`-i` search-path auto-discovery** are on `main`
    (`821d27e..390e96e`): `DHCoreHost.Link` (`discoverOhsDeps`,
    `bundleLinkedOhs`) and all 4 CLI drivers (`dhcore-check`,
    `dhcore-comb`, `dhcore-export`, `dhcore-import-dep`) auto-discover
    and topologically sort `ohsImportModules` across `-I`/`-i`
    directories (rejecting missing/ambiguous/cyclic deps), and
    `dhcore-check --bundle OUT.ohs [--entry NAME ...]` emits a closed
    v4 witness (`0` imports, `0` global imports, `DeclDef` only)
    pruned to the reachable closure while preserving `OhsTransparent`
    equations and `[assumes: ...]` on reachable `OhsAssumed` bindings.
  - **`11g` export withholding + `-O2` CSE alias unfolding** are on
    `main` (`c86dde4..6947566`): `DepImport` enforces fail-closed type-context
    (`stInType`) refusal for withheld/uninterpreted non-axiom functions
    (`WithheldBodyId`, `UninterpTableId _ _ True`, unbound non-source-table
    `Id`, directly or transitively via interface unfoldings before
    value-level caches) while preserving source-table transparent rows
    (`D:T:f`) and value-level calls; `resolveTransparent` and
    `replaceGroupMembersCo` unfold named `BTransparent` `-O2` CSE alias
    chains and fail closed on opaque targets or cycles (`RawWithheld` +
    `DepWithheld*` at `-O0`/`-O2`).
  - **Form A (declarations over slots — `.ohs` roadmap complete!)** is
    on `main` (`8dbb4c7..0aefce7`, zero `src/` diff, zero `.ohs` v4
    wire bump): `computeDeclSlots` abstracts top-level value slots
    (including lazy-EPS `BUpSlot` rows) as canonical leading `KTy`
    parameters with uniform use-site threading (`SelTyCon` `+ p`,
    `inferSigRoles` for `RCoCon`/`trNewAx`), `orderBindsForSlots`
    topologically orders binding groups, independent-slot type families
    check without pins (dependent kinds fail closed until Slice `9c`),
    and general `declRoots` pins are removed (unpinning all 10
    source-table functions in `DHCore.Dep.Typing`, keeping only
    `declCoRoots` fast-path pins — `0` in self-host — until `ECoer`
    parameters in `MkDecl`); `DepFormA*` + `SlotVal`/`SlotEq`/reorder
    ABI stability pass at `-O0`/`-O2` (`Note [Form A declarations over
    slots]`, `Note [Form A family slot ordering]`).
  - **Slice `11g` importer census burn-down** is on `main`
    (`fb33a31..10b03c0`, zero `src/` or `OHS.hs` diff, full gate `#13806`
    on `c7d5574bd0` `1,933 PASS / 0 FAIL`, self-host **`2,154 checked /
    0 failed / 1,742 mutated rejected`**): `DEFAULT [cv]` native index
    aliases (`trCaseAlias`) + dead trailing proof `CoVar` stripping
    (`free coercion variable` `19 -> 0`), inlined transparent RHS helper
    unfolding (`no reduction for the axiom` `36 -> 2`), extended
    `bridgeCastTy`, global `R.TermVarTy`, `findApartCallCo` apartness,
    3 `-O0`/`-O2` examples, 16 `Raw11g` controls, and 14 raised
    self-host thresholds (`AVL`/`RedBlack`/`NatMap`/`NatSet`/`BST` at
    100% of non-deriving bindings; all 309 `free variable in a type`
    skips root-caused to Slice `9c` `patternArgs`). `team/ohs` parked
    cleanly.
- **Slice 10a — Standalone logical soundness & AVW17 NbE** (branch
  `team/logical`, zero `system-de` dependency; branch pushed for review
  before merging onto `main`):
  - In progress: `10a-1` (`src/DHCore/Dep/Logical/{Positivity,Typing,Skeleton,NbE,Consistency}.hs`: strict positivity + acyclic newtypes, standalone `EFix`-free `LogicalHasType`, AVW17 `SkelTy`/`skelU`, SCT-total semantic model giving typed/CBN/call-by-need normalization and `Not (LogicalHasType sig [] e Void)`, plus `efix`/`negNewtype`/`negData` necessity counterexamples).
  - Next: `10a-2` (standalone AVW17 sized types matching `sized-types.rst` + sized NbE).
- **Slice 11 importer, Desc transport, and audit work** (branch `team/align`).
  - 11a, 11b, **all of 11h**, **Slice `11d` Step 1**, standalone `.ohs`
    `--bundle` + `-I`/`-i`, pure `Bool` `DHCore.Check.accepts`,
    disentangled `scripts/emit-iota.sh`, Desc Stages 1–3 (`dd6684e`,
    `a53ac35..a4f6aa7`, **`fbc4451..d718804`: `-9,561` net LOC deleted
    across Stages 1–3 + Cleanup 1; `scripts/gen-dep.hs` and
    `scripts/GenDep/*` completely retired — zero code generators remain
    in the repository; `repros/README.md` `47/48` fixed; totality
    `#13902` `7,905/7,905` across `156` modules `0/0/0`; full gate
    `#13903` `1,964 PASS / 0 FAIL`**) are ALL on `main`.
  - **Cleanups 2 & 3 (`fe1fad3..d5a688f`, on `main`):** deduplicated
    220+ inline `unitBody`/`uBullet` copies, consolidated `IsKE`/`hitKE`/
    `relSub` (`Sig.Is2`), `Eval` -> `OpenReflect`, `lookupUnique`, and
    `lookupEntryUnique`, empirically retired `8/10` legacy `-O2`
    `NOINLINE` pragmas, and cleaned `-O0` diagonal GADT fail-joins
    (`Roles` `-O0` `50`, `Context` `-O0` `48` without `--omit-absurd`).
    `team/align` / `team/cleanup2` parked cleanly.
- **Combinators & Call-by-Need** (branch `team/comb`). Milestones 1–4,
  **Milestone 5a** (`b78d12e..866837e`), and **Milestones 5b + 5c**
  (`c04e62b..fe1c2d0`, totality `#13840` `7,520/7,520` across `152`
  modules `0/0/0`, full gate `#13849` `1,952 PASS / 0 FAIL`, `859/859`
  at `-O0`/`-O2`) are ALL on `main`:
  - **Milestone 5a:** Full two-way call-by-need adequacy
    (`DHCore.Dep.EraseThm.CallByNeed.*`, 6 modules, 100% total):
    Takahashi `ParR` confluence, de Vrijer weight-bounded
    standardization (`needSoundRStep`), and two-way `needAdequate`.
  - **Milestone 5b (`c04e62b..d6dc037`):** Verified Scott encoding
    (`Comb.Lambda`, `Comb.Scott`), uniform combinator confluence &
    standardization (`Comb.Syntax`, `Comb.Confluence`), 18 CakeML-style
    one-by-one elimination passes (`Comb.Elim`, `OpElimSpec`/`OpForwardSpec`/
    `OpJoinSpec`), MicroHs bracket abstraction (`Comb.Bracket`), and
    Barker Iota confluence & simulation (`Comb.IotaSyntax`, `Comb.Iota`,
    `Comb.hs`: `mhsConIff`, `mhsBoolIff`, `iotaConIff`, `iotaBoolIff`,
    `iotaNatReadback`, `needToMhsCon`, `needToIotaCon`).
  - **Milestone 5c (`1e43a8d..fe1c2d0`):** Constructive `Ω` divergence
    (`iotaOmegaDiverges`), single-`ι` halt & total wrappers
    (`iotaHaltIff`, `iotaHaltFalseDiverges`, `iotaTotalIff`), total
    `decidePureRTerm`, verified `CheckedDefs Complete` (`.ohs`) bridge
    (`compileCheckedMhs`, `compileCheckedIota*`, `verified*`), GHC-free
    `dhcore-comb --verified --wrap raw|halt|total --format comb-print`,
    and live external validation in real MicroHs `eval.c`
    (`evalCrossModule=K`, `topBoxHead=A`, `deepTwo=(U A)`).
  - `team/comb` parked cleanly.
- **Verified Surface Dependent Haskell frontend** (branch `team/surface`).
  - **Part (c) is on `main` (`fffac00..b53cd1a`, 409/409 new values
    total, `0/0/0`, full gate `#13768` `1,921 PASS / 0 FAIL`):**
    100%-total, sound-by-construction named-binder surface Dependent
    Haskell AST (`Name = MkName (List Binary)`, zero-trust `SCoUnfold` &
    `SCoEval`), resolver, and elaborator under `src/DHCore/Dep/Surface/*`
    returning genuine `WfSig`/`CheckedDefs`/`HasType` derivations, plus
    GHC-free (`ldd`-verified) `.ohs` v4 emitter (`DepSurfaceEmit.hs`)
    checked end-to-end across 7 demos through `.ohs` v4 -> `dhcore-check`
    -> `dhcore-comb` (`.comb v8.4`) -> Barker Iota (`scripts/check.sh`).
  - **Option 2 `.dhs` verified frontend is on `main` (`1959d4b..8e7fecb`,
    totality `#13932` `8,527/8,527`, `#13939` `8,504/8,504` across `159`
    modules `0/0/0`, `881/881` at `-O0`/`-O2`, `0 TyVarTrap`):**
    100%-total in-kernel LL(1) `.dhs` byte parser over `List Binary`
    (`Surface.Parse`, zero host parser in the TCB), direct named
    `SurfaceStep` semantics + `surfaceStepToRSteps` simulation theorem
    (`Surface.Semantics`), end-to-end `DHCore.Dep.Surface.Comb`
    (`verifiedSurfaceMhsIff`, `verifiedSurfaceIotaHaltIff`,
    `verifiedSurfaceIotaHaltFalseDiverges`, `verifiedSurfaceIotaTotalIff`),
    GHC-free `dhcore-surface foo.dhs -o foo.ohs` CLI, `--emit-hs`
    differential GHC printer (`SurfaceHs.hs`), and 9 `examples/surface/*.dhs`
    files (7 positive passing BOTH verified `.ohs -> eval.c/ι` and
    `--emit-hs -> dependent-ghc -> dhcore-export` paths; 2 negatives
    rejected by both).
  - **Lossless `.ohs <-> .dhs` triangle is on `main` (`5a86b46..420c266`,
    totality `#13981` `8,722/8,722` across `159` modules `0/0/0`, full
    gate `#13982` `882/882` `-O0`/`-O2`, `0 TyVarTrap`, `2,142/0`
    self-host):** lossless `.ohs v5` Core coverage in `Surface/{AST,Parse,
    Resolve,Elaborate,Semantics}.hs`, GHC-free `--from-ohs` renderer
    (`SurfaceDhs.hs`), extended `--emit-hs` (`SurfaceHs.hs` with
    `-XTypeAbstractions` and informative `-- ASSUMED:` comment & runtime
    `error` stubs), `README.md` "Formats and pipelines" triangle, and
    real-bundle `.ohs -> .dhs -> .rt.ohs -> dhcore-check` (6/6) +
    `--emit-hs -> dependent-ghc` (5/5) gate checks. `team/surface`
    parked cleanly (small follow-up once Slice `9b` item 2 adds
    `KCoFun`/`TCApp`/`CoCApp`/`CoCoArr`).
- **`.ohs` format version cleanup (`e2dec18`, on `main`):** renamed
  `ohsFormatVersion` -> `ohsVersion` (documented like GHC's `hiVersion`
  in `Note [OHS format version]`), bumped `4 -> 5`, deleted
  `NCoFieldReserved`/`FSFieldReserved`/`FTagRetReserved`, compacted wire
  tags, and verified format `1`/`3`/`4` rejection in `TestOhsLink`
  (`#13905` `1,964 PASS / 0 FAIL`). `team/ohs` parked cleanly.
- **Slice 11j** is done. PLAN Slice 11 records the results.
- **The `Desc` spike** (untracked `spike/`) is on hold. It waits for two
  compiler fixes to be promoted:
  - source tables for constructors with a retained field that is the
    result index, or that the result index computes;
  - case refinement on `foreach` values.
  - Until the compiler supports a computed result index, the spike
    writes `Con :: foreach (o :: Op) -> (s ~ sortOf o) => Args (arity o) -> Tm s`.
  - A known compiler panic (`extendTCvSubst`) occurs if GHC infers the
    kind of a `'Con` application. Annotate the kind, for example
    `('Con OAll as :: Tm STy)`.

Decisions of 2026-12-05 and 2026-12-06 that the work above depends on:

- The scope is the union of Pico (with the extensions of thesis section
  5.13) and the Core of the fork. The forms that the corpora show do not
  decide the scope.
- Cost does not decide a design. A fast path first is acceptable.
- System DE work (PLAN Slice 10 and the `system-de` branch) is out of
  scope for now.
- Slice 9b-1 Step 2 keeps `TPro`/`KPro` vanilla-only and represents
  promoted `SEq`/`SRField` constructors via `TTm (ECon ...)`.
- `.ohs` v4 uses global `DeclKey`/`GlobalKey` names and per-item ABI
  hashes as GHC-free independent proof witnesses.

## Current checkpoint

Use compiler `3d21de8fc5` (`hiVersion 85`, same interface ABI as `c2d60c0dc5`;
fixes `collectCoreAnnotationVars` binder-`Unique` caching across sibling
bindings in `GHC.Core.FVs` and dependent `RULE` type preservation in
`GHC.Core.Rules` for `-O2` `SpecConstr`). The kernel has 5,121/5,121
standalone kernel values certified total across 116 modules (including
`DHCore.Dep.Env`, `DHCore.Dep.ScopedSelector.{OpenReflect,Release,Focus,MultiFocus,Transition}`,
and `DHCore.Dep.EraseThm.CallByNeed`). This includes 3,183 source-named
values and 1,938 generated values. The reporter lists 74 dictionaries
separately and found no unknown, partial or assumed verdicts. All tooling in
`scripts/` now runs in pure Haskell via `runhaskell -package-env=-` using GHC
boot packages only (`scripts/check-totality.hs` and `scripts/gen-dep.hs` +
`scripts/GenDep/*.hs`, zero Python scripts).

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
controls. The sequential IO model is checked. Its correspondence to
the state-token worker remains open. System DE follows Slice 9.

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
`test/DepIOTrace.hs` proves that every completed echo in a sequential
character model writes its input. Both functions in that specification
have totality certificates. A proof relating the native worker to the
model remains open. `importer/examples/OpaqueDependency.hs` demonstrates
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

1. Finish the isolated generic syntax-with-binding universe (`Desc`) spike
   below when the compiler fixes that it waits for are promoted (see "In
   flight"). Then decide whether to replace any of the 11 generated
   modules in `src/DHCore/Dep/`.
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

## Active spike: generic syntax-with-binding universe (`Desc`)

Eleven generated modules in `src/DHCore/Dep/` (`17,084` lines total, produced
by `scripts/gen-dep.hs` from the constructor table in `scripts/GenDep/Syntax.hs`)
repeat structural traversals and equational lemmas across `Kind`, `Ty`, `Co`,
`RCo`, `RArg`, `Expr`, and their lists:

- `Lemmas.hs` (2,817 lines): `substShift`, `shiftShift`, `shiftSubst`,
  `shiftInst`, `substSubst`.
- `Fresh.hs` (2,664), `Eq.hs` (826), `Scoped.hs` (313).
- `Params.hs` (4,420): parameter-substitution commutation and `iterSubst`
  equivalence.
- `Untyped.hs` (810), `EraseThm/RuntimeLemmas.hs` (377).
- `Indexed.hs` (927), `Indexed/Fixed.hs` (1,638),
  `Indexed/Operations.hs` (1,393), `Indexed/Params.hs` (899).

### Spike goal

Build a self-contained spike (isolated under `spike/`, without touching
`src/DHCore/` or `_build/`) that implements a multi-sorted syntax-with-binding
universe (`Desc`) in Dependent Haskell (`-XDependentTypes`) on compiler
`3d21de8fc5`. Evaluate whether a generic universe can cleanly replace part or
all of the generated boilerplate without hurting totality, compile-time
reduction, or downstream proof ergonomics.

### Primary references (cite in GHC-style `{- Note [...] -}` blocks)

- Guillaume Allais, Robert Atkey, James Chapman, Conor McBride, James McKinna,
  *"A Type and Scope Safe Universe of Syntaxes with Binding: Their Semantics
  and Proofs"*, PACMPL 2 (ICFP 2018), Article 90, DOI `10.1145/3236785`
  (Agda artifact DOI `10.1145/3235048`).
- Extended journal version: Guillaume Allais, Robert Atkey, James Chapman,
  Conor McBride, James McKinna, *Journal of Functional Programming* 31, e22
  (2021), DOI `10.1017/S0956796820000076`.
- Presheaf foundation: Marcelo P. Fiore, Gordon D. Plotkin, Daniele Turi,
  *"Abstract Syntax and Variable Binding"*, LICS 1999,
  DOI `10.1109/LICS.1999.782615`.
- Code-generation baseline for multi-sorted de Bruijn substitution: Kathrin
  Stark, Steven Schäfer, Jonas Kaiser, *"Autosubst 2: Reasoning with
  Multi-Sorted de Bruijn Terms and Vector Substitutions"*, CPP 2019,
  DOI `10.1145/3293880.3294101`.

### Files to read first

- `scripts/GenDep/Syntax.hs`: exact constructor table (`ctors`,
  `staticFields`, binder depths `0`, `1`, `2`).
- `src/DHCore/Dep/Syntax.hs`: raw syntax and simultaneous `Repl` (`Ty`,
  `RArg`, `Expr`).
- `src/DHCore/Dep/Indexed.hs`: dual-bound `Scope = Bounds Nat Nat`,
  `Fin`-indexed syntax, `forget*`, and `elaborate*`.
- `src/DHCore/Dep/Indexed/Operations.hs`: bounded `shift*`/`subst*` and
  `Replacement`.
- The "Compiler notes and conventions" section below (`f (..)` exports,
  `NoListTuplePuns`, `TyVarTrap`, `#15450`, and `foreach`).

### Deliverables and acceptance checks

Put the spike in `spike/DescSyntax.hs` and `spike/README.md` (compile into a
scratch build directory such as `/tmp/desc-spike-build` so `_build/` and
`src/DHCore/` stay untouched):

1. **Universe and instantiation:** define a multi-sorted `Desc` supporting
   unit/end, static payloads, recursive children under `k` binders (`k = 0, 1, 2`),
   products, finite tagged sums, and list children. Instantiate `Desc` to a
   representative 3-sort mini-Core fragment (`Ty`, `Co`, `Expr`) with
   variables, static fields (`Nat`, `MatchFlag`), 1-binder forms (`TAll`,
   `ELam`), a 2-binder form (`EUnpack`), a list-of-children form (`ECon` or
   `ECase`), and cross-sort embedding (`TTm`/`ETy`). Compare `Fin`-indexed
   scopes (including dual bounds `Bounds d n` vs single bound `n`) against raw
   `Nat`-indexed `Tm` + `Scoped`.
2. **Generic semantics and laws:** implement generic `Semantics`/`Kit`
   traversal (`sem`), renaming/weakening (`ren`), substitution (`sub` with
   `Repl`), and generic syntactic equality or freshness. Prove the five core
   commutation laws once over `Desc` (`substShift`, `shiftShift`, `shiftSubst`,
   `shiftInst`, `substSubst`, or the equivalent parallel fusion laws `renId`,
   `renRen`, `renSub`, `subRen`, `subSub`) and instantiate them on the
   mini-Core description.
3. **Verification and measurements:**
   - Compile with `DHCORE_GHC` (`3d21de8fc5`) at both `-O0` and `-O2` with
     `-dcore-lint -dstg-lint -Werror=incomplete-patterns -fwrite-totality`.
   - Confirm 100% `total` verdicts across every binding in the spike (zero
     `unknown`, `partial`, or `assumed`). Record any structural recursion
     pattern (such as list fields or `Desc` interpretation) that trips the
     totality checker and the minimal workaround.
   - Measure compile-time type-level reduction (`:~:` proofs reducing nested
     substitutions in types) and memory/time (`+RTS -s`) on the generic `Desc`
     encoding versus an equivalent concrete ADT.
4. **Decision memo (`spike/README.md`):** give a go / partial-go / no-go
   recommendation for `DHCore.Dep`. Separate the modules that fit `Desc`
   cleanly (`Lemmas`, `Fresh`, `Eq`, `Indexed`, `Untyped`) from those with
   domain-specific rules (`reflect`/`unreflect`, `coVarBelow`, `Bounds d n`,
   `AllCanon` in `Params` and `Indexed/Operations`), and assess impact on
   downstream proofs (`Preserve`, `Complete`, `Check`) and self-hosting
   (`scripts/import-selfhost.sh`).

## How to run

- **Compiler:** use the promoted compiler (`3d21de8fc5` for this checkpoint). Select a separate build directory after an incompatible interface-format change.
- **Totality:** `DHCORE_GHC=<fork ghc> ./scripts/check-totality.hs` (or `runhaskell -package-env=- scripts/check-totality.hs`). This builds source dependencies with totality metadata. The output directory contains per-module counts and one row per open verdict.
- **Fast dev gate:** `DHCORE_GHC=<fork ghc> scripts/check.sh fast`. Shares one `-O0 -dynamic-too` build (`-j4`) across kernel tests, `CompileTime.hs`, both importers (`both` mode compiles each module once for plain + mutate), `-O0` examples, and all 11 negative controls.
- **Full milestone gate:** `DHCORE_GHC=<fork ghc> scripts/check.sh` (or `scripts/check.sh full`). Adds `-O2 -dcore-lint -dstg-lint` (`-j4`), multi-opt examples, `scripts/import-selfhost.sh` (parallel `-O0`/`-O1` with `both` mode), and the exact `TyVarTrap` `.hi` audit. Run as a queued memory-capped job, and do not edit the tree while it runs.
- **Importers:** `scripts/import.sh FILE [OPT ...]` (plain kernel) and `scripts/import-dep.sh FILE [OPT ...]` (second kernel).
- **Repros:** `DHCORE_GHC=<ghc> repros/check-repros.sh` checks the recorded markers for 47 compiler examples.
- **Single module check:** `scripts/ghc.sh O0 --make -O0 -dynamic-too -c src/DHCore/Dep/X.hs` (reuses `_build/O0` without triggering unnecessary rebuilds).
- **Generated modules** (update `ctors` in `scripts/GenDep/Syntax.hs` — or `untypedCtors`/`runtimeCtors` in `scripts/GenDep/Untyped.hs` — and regenerate whenever `Kind`, `Ty`, `Co`, `RCo`, `RArg`, `Expr`, `U`, or `RTerm` constructors change):
  - `./scripts/gen-dep.hs --write all` regenerates all 11 modules (`Lemmas.hs`, `Fresh.hs`, `Eq.hs`, `Scoped.hs`, `Params.hs`, `Untyped.hs`, `EraseThm/RuntimeLemmas.hs`, `Indexed.hs`, `Indexed/Fixed.hs`, `Indexed/Operations.hs`, `Indexed/Params.hs`) in one command using only GHC boot packages (`runhaskell -package-env=-`).
  - `./scripts/gen-dep.hs <target>` writes a single target (`lemmas`, `fresh`, `eq`, `scoped`, `params`, `untyped`, `runtime`, `indexed`, `indexed-fixed`, `indexed-operations`, `indexed-params`) to stdout, and `./scripts/gen-dep.hs --write <target>` writes it in place.
  Format each generated module with `fourmolu --mode inplace` (built against the fork; supports `f (..)` exports).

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
