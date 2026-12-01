# Compiler repros

Minimal programs for limitations and bugs of the Dependent Haskell compiler
that this project found. Each file states the expected and the actual result.
Run `repros/check-repros.sh` with `DHCORE_GHC` to check every repro.

Status below is on rev `79e8d2325e` (GHC 10.1.20261115.1; `e2901780fa` had the
same results on the first 20 repros): 9 reproduce, 17 changed.

| Repro | Kind | Status (`79e8d2325e`) | Summary |
| --- | --- | --- | --- |
| `PolyRecAccumNotCertified.hs` | limitation | fixed (compiles) | A recursive call on a nested type that changes the index and also changes another argument is not certified (GHC-68947). |
| `NonRecIndexedNotCertified/` | limitation | fixed (compiles) | A non-recursive function on a `Nat`-indexed datatype gets no source table, so other modules cannot reduce it in types at -O0. |
| `PromotedRetainedField.hs` | limitation | fixed (compiles with `-XNoListTuplePuns`) | A constructor with a retained field `k` is not promotable when a later field is `List (Ty k)` (GHC-83605). |
| `UncalledNotCertified/` | bug | fixed (compiles) | A function with three or more arguments that matches on an argument other than the first gets a source table only when another function of the same module calls it. |
| `WrapperNotCertified/` | bug (not minimised) | changed (GHC-25897; export lists lack `(..)`) | A non-recursive wrapper `betaE b e = substE Zero e b` gets no source table, while `substE` gets one. |
| `TopLevelConstantIndex/` | limitation | **reproduces** | An imported top-level constant cannot be a retained argument when the result type mentions the argument (GHC-83605), also at -O1. |
| `NoBackendDependentCore/` | limitation | fixed (`06c5df8c9a`) | The GHC API call `compileToCoreSimplified` with `noBackend` stops with a "sorry" on a module with a retained argument and an indexed result. |
| `RetainedGivenCongruence.hs` | bug | fixed (compiles) | A Given `c ~ x` between two retained variables does not give `isZ x ~ isZ c` for a term function `isZ` in a type (GHC-05617). |
| `RetainedNestedList.hs` | limitation | fixed (compiles) | A retained constructor field of type `List E` cannot be the result index of its constructor (GHC-83605) when `E` contains a list of another type. |
| `EmptyCaseExpansion.hs` | bug (diagnostics) | fixed (compiles) | An empty case in an equation with a wildcard for a retained argument gives `-Wincomplete-patterns` in the expansions where the equation cannot match. |
| `RetainedReflGiven.hs` | bug | fixed (compiles) | A Given `k ~ KB b` from a `Refl` between a retained variable and a constructor term is not used, also without a term function (GHC-05617). |
| `RetainedFieldOrderLint.hs` | bug (Core Lint) | fixed (compiles) | A match on a constructor with a retained field fails Core Lint after desugaring when the field types mention the type parameters in another order than the declaration. |
| `ClosedEvalNumeral/` | limitation | changed (numeral now reduces to `S Z`; fails GHC-83865 because `Provider` lacks `addTwo (..)`) | The closed compile-time evaluator rejects a numeral argument at kind `Nat` ("The operand has kind Natural"). |
| `KindPolyRetained.hs` | limitation | **reproduces** | A retained field of a kind-variable type that appears in the result type (`Is :: foreach (y :: a) -> Is y`) is rejected (GHC-83605). |
| `GeneratedInaccessible.hs` | bug (diagnostics) | fixed (`06c5df8c9a`, compiles) | Nested constructor patterns on a retained argument give `-Winaccessible-code` warnings for generated case alternatives, with generated names. |
| `TotalityVsCertification/` | limitation | changed (mutual recursion now reports `total`; cross-module without `-fwrite-totality` still unknown) | `-ddump-totality` reports mutual recursion and calls of imported functions as unknown, but the source-table certifier accepts the same functions. |
| `LocalClosedEval/` | limitation (diagnostics) | changed (still fails GHC-83865, without `U:` prefix) | A type-level call of an uncertified function of the same module fails with a type mismatch, without a hint. |
| `ConstantInRhsNotCertified/` | limitation | fixed (compiles) | A function whose right-hand side uses a top-level constant (`viaConstant A = c`) gets no source table. |
| `ListLitCert.hs` | bug | fixed (`e2901780fa`, compiles at -O0/-O1/-O2) | A list literal of two or more elements in a recursive function stops the equations of the function from reducing in types at -O1 and above (GHC-83865). |
| `DepMatchApp.hs` | bug (diagnostics) | **reproduces** | Under a GADT match that fixes the head of a retained application, a dependent case on the head reports the impossible alternatives as inaccessible, and an empty case in them as non-exhaustive (GHC-62161). |
| `TotalityListIndexNonPositive.hs` | bug (totality) | **reproduces** | A strictly positive GADT indexed by a first-order datatype that contains `List` is reported non-positive (GHC-92841), because `kindHoldsTypes` inspects the uninstantiated `a :: Type` field of `List`. |
| `WriteTotalityUnexportedPanic.hs` | bug (panic) | **reproduces** | Compiling with `-fwrite-interface -fwrite-totality` panics in `GHC.Iface.Recomp` (`urk! lookup local fingerprint`) when an exported function's totality reason names an unexported helper. |
| `NestedPatternFailJoinNotCertified.hs` | limitation (certification) | **reproduces** | A total, exhaustive function matching a nested 2-constructor pattern in column 1 with `Z` in column 2, followed by a wildcard in column 1 with `S n` in column 2, desugars with a `fail` join point calling `patError` and gets no source table (GHC-83605). |
| `SameModuleWrapperNotCertified.hs` | limitation (certification) | **reproduces** | A non-recursive wrapper `f x y = g x y` around a certified recursive function `g` gets no checked source equations in its own module (GHC-83605 in retained arguments, GHC-83865 in equalities), even when exported with `f (..)`, whereas importing `f (..)` from another module reduces. |
| `SimplifierFloatRetainedArgLint.hs` | bug (Core Lint, -O2) | **reproduces** | At -O2, the Simplifier floats a retained function-call argument (`flipB b`) into `let arg = flipB b` before a case split and passes `arg` to `foreach (x :: B) -> P x -> P x`, while the dependent argument keeps type `P (T:flipB b)` instead of `P arg` (Core Lint application error). |
| `FloatOutBottomCoercionOrderLint.hs` | bug (Core Lint, -O2) | **reproduces** | At -O2, FloatOut floats a bottoming expression from under a GADT match (`IsB x` binding `b ~# x`) to the top level, ordering the coercion binder `(b ~# x)` before the retained term binder `(x :: B)` (Core Lint: `Invalid runtime index`). |
