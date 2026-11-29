# Handoff (2026-11-29, 21:00)

## State

The branch `main` builds, and `scripts/check.sh` is green on the live compiler of the fork (`795ddfff15`, which exports function bodies only through `f (..)`). The results are:

- 57/57 tests at -O0 and at -O2, with `-dcore-lint -dstg-lint`;
- the compile-time checks;
- the Core importer on `Demo.hs` (at -O0, -O1 and -O2) and on `Outside.hs`;
- the dependent importer on `DepTag.hs`, `DepLazy.hs` and `DepOutside.hs`;
- the negative controls.

- **Plain kernel** (`src/DHCore/*.hs`): System F with algebraic datatypes, `case`, `let` and `fix`. It has:
  - a sound and complete checker;
  - progress and preservation;
  - an evaluator whose type states preservation;
  - checks that run inside the type checker at compile time;
  - an importer for -O0 to -O2 Core (`importer/Main.hs`).
- **Second kernel** (`src/DHCore/Dep/*.hs`): dependent Core of the fork. Slices 1 and 1b of PLAN.md are done.
  - Slice 1b follows Pico (Eisenberg's thesis, chapter 5): any expression of an index datatype can occur in a type (`TTm`).
  - A cast of a constructor moves into its fields (`SPush`, S_KPush).
  - Type safety rests on the consistency of closed coercions: `DHCore.Dep.Consistency` and `DHCore.Dep.Complete` (section 5.10, Lemma C.62).
  - It has weakening, substitution, preservation, progress, a typed evaluator, a sound checker, and the importer (`importer/DepMain.hs`).
  - The acceptance case `tagDouble`, and `useInType`, `callComputed` and `fieldTag`, are in the subset (`importer/examples/DepLazy.hs`).
- **Slice 1b checkpoints:** all of them are closed.
  1. The commutation families over three mutually recursive sorts.
  2. Consistency.
  3. Weakening, substitution, preservation and progress.
  4. The checker, the tests and the importer.

  PLAN.md ("Slice 1b", "Status: done") lists the modules and the design changes. `Reflect` is gone, index datatypes are closed under their fields (`IdxFlags`), and every substitution is coherent (`cohRepl`).
- **Possible gap in the thesis:** NOTES.md, "A possible gap in the preservation proof of Pico". `S_Case_Cong` keeps alternatives that `Alt_Match` typed against the old scrutinee, and the proof of C.46 says only "By induction". This is not confirmed. The kernel avoids the question with an index and a coercion on each retained match.

## Next, in the order of PLAN.md

Slice 2 (GADTs; `CoNth` is already there), then slice 3 (the equations of source-table families, for example `tagPlus`), slice 4 (the other dependent forms), and slice 5 (newtypes and representational coercions). The optional switch to scope-indexed syntax is described at the end of PLAN.md. Record new ideas as future work in PLAN.md.

## How to run

- Full check: `DHCORE_GHC=<fork ghc> scripts/check.sh`. It takes about 8 minutes. Run it as a queued job, and do not edit the tree while it runs.
- Importers: `scripts/import.sh FILE [OPT ...]` (plain kernel) and `scripts/import-dep.sh FILE [OPT ...]` (second kernel). Each one also runs a mutation pass, in which the kernel must reject every changed binding.
- Repros: `DHCORE_GHC=<ghc> repros/check-repros.sh` prints REPRODUCES or CHANGED for each repro.
- Typecheck one module without codegen:
  `scripts/ghc.sh p1b --make -O0 -fno-code -fwrite-interface src/DHCore/Dep/X.hs`.
  This takes about 55 s even when nothing changed, because of the recompilation bug below.
- Generated modules:
  - `scripts/gen-dep-lemmas.py > src/DHCore/Dep/Lemmas.hs`;
  - `scripts/gen-dep-fresh.py > src/DHCore/Dep/Fresh.hs`;
  - `scripts/gen-dep-fresh.py eq > src/DHCore/Dep/Eq.hs`.

  Format each generated module after you write it.
- Formatting: fourmolu, built against the fork. That fourmolu cannot parse `f (..)` for a variable, so for modules with such exports: remove the ` (..)` of the lowercase export items, format, and put the suffix back. Fourmolu needs a rebuild against the new parser.

## Compiler findings that shape the code

The findings, with minimal repros, are in the findings log of the compiler sweep. The repros in `repros/` are older. Workarounds in the code:

- **Export rule (795ddff):** each exported function of a dependent module is written `f (..)`, so that importers can reduce it in types.
- **No-change rebuilds recompile everything** ("[Missing bytecode]"): repro `MissingBytecodeRecomp/run.sh`. After a compiler promotion, delete `_build/<tag>`. Stale interfaces gave false errors in dependent-base.
- **A one-line wrapper has no source equations for a retained argument** (`WrapRetained.hs`, the same bug as `WrapperNotCertified`): write the body out. `pushAll` is uncertified and unused, and `flagsOf` writes out the fixed point.
- **A dependent case on an application does not refine** (`CaseApp.hs`): pass the result as a retained argument `r` with `r :~: f x`, and match `r` by equations (`pushOf` in `DHCore.Dep.Check`).
- **A Given between a retained variable and a constructor term is unused** (`RetainedReflGiven.hs`): match the retained value with equations, use evidence GADTs, or pass a retained copy (`IsTy`, `Got`).
- **A variable pattern for a retained argument expands to all constructors** (`EmptyCaseExpansion.hs`). Under term functions this fails, so name the constructors, and route each one to a helper with a generic argument (`reflTmWk`, `caseRScrut`, `caseRStepOf`). A nested pattern in a retained match needs every constructor listed.
- **No top-level constants in a right-hand side or a retained index** (`ConstantInRhsNotCertified/`): write the junk values out (`TCon Zero []`, `CoRefl (TCon Zero [])`, `ETy (TCon Zero [])`).
- **In types, a promoted constructor whose name is also a type needs a tick:** `'Repl`.
- **A non-dependent module (tests, drivers)** can call `foreach` functions, but its signatures cannot mention term values. Wrap such a call, as `synthTy` in `importer/DepMain.hs` does.
- **Status of `check-repros.sh` on 795ddff:**
  - Still REPRODUCES: `PromotedRetainedField`, `TopLevelConstantIndex`, `RetainedGivenCongruence`, `EmptyCaseExpansion`, `RetainedReflGiven`, `KindPolyRetained` and `TotalityVsCertification`.
  - `RetainedNestedList` and `RetainedFieldOrderLint` now compile, so the `ts :~: us` fields of `IsTys` can go in a later change.
  - `WrapperNotCertified` now fails with GHC-25897 instead of GHC-70565, probably because of the export rule, since its export lists have no `(..)`.
  - The other CHANGED entries need triage.

## Gotchas

- `main` is public. Push only fast-forward and never force. The author is Matthias Pall Gissurarson <mpg@mpg.is>. Commits and files must not contain local paths, workspace names, or any mention of an assistant.
- Report compiler bugs in the findings log of the compiler sweep. Do not change other repositories.
- `-XDependentTypes` implies `NoListTuplePuns`: write `List a` in types.
