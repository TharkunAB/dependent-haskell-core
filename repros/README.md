# Compiler repros

Minimal programs for limitations and bugs of the Dependent Haskell compiler
that this project found. Each file states the expected and the actual result.
Run each one with the compiler of `scripts/ghc.sh` and `-fno-code`, or with
`--make` for a directory.

| Repro | Kind | Summary |
| --- | --- | --- |
| `PolyRecAccumNotCertified.hs` | limitation | A recursive call on a nested type that changes the index and also changes another argument is not certified (GHC-68947). Plain types allow the same accumulator. |
| `NonRecIndexedNotCertified/` | limitation | A non-recursive function on a `Nat`-indexed datatype gets no source table, so other modules cannot reduce it in types at -O0. |
| `PromotedRetainedField.hs` | limitation | A constructor with a retained field `k` is not promotable when a later field is `List (Ty k)` (GHC-83605). |
| `UncalledNotCertified/` | bug | A function with three or more arguments that matches on an argument other than the first gets a source table only when another function of the same module calls it. The interface depends on an unrelated caller. |
| `WrapperNotCertified/` | bug (not minimised) | A non-recursive wrapper `betaE b e = substE Zero e b` gets no source table, while `substE` gets one. Self-contained copies of the kernel modules. |
| `TopLevelConstantIndex/` | limitation | An imported top-level constant cannot be a retained argument when the result type mentions the argument (GHC-83605), also at -O1. It works in the defining module. |
| `NoBackendDependentCore/` | limitation | The GHC API call `compileToCoreSimplified` with `noBackend` stops with a "sorry" on a module with a retained argument and an indexed result. `ghc -fno-code` accepts the module. |
| `RetainedGivenCongruence.hs` | bug | A Given `c ~ x` between two retained variables does not give `isZ x ~ isZ c` for a term function `isZ` in a type (GHC-05617). It works with one erased variable, and with an ordinary type family. |
| `RetainedNestedList.hs` | limitation | A retained constructor field of type `List E` cannot be the result index of its constructor (GHC-83605) when `E` contains a list of another type, for example `List Entry` with `Entry` over `Ty`. As a result index, `List T` and `E` are accepted; a field of type `List E` that does not occur in the result type, or that an equality field relates to the index, is accepted. |
| `EmptyCaseExpansion.hs` | bug (diagnostics) | An empty case in an equation with a wildcard for a retained argument is copied into the alternative of each constructor, and `-Wincomplete-patterns` reports it where an earlier pattern of the equation is impossible. The same equation with an erased argument gives no warning. |
| `RetainedReflGiven.hs` | bug | A Given `k ~ KB b` from a `Refl` between a retained variable and a constructor term is not used, also without a term function (GHC-05617). With an erased variable, or with a match on the retained value itself, the same proof compiles. |
| `RetainedFieldOrderLint.hs` | bug (Core Lint) | A match on a constructor with a retained field fails Core Lint after desugaring when the field types mention the type parameters in another order than the declaration. The module does not compile, also without `-dcore-lint`. |
| `ClosedEvalNumeral/` | limitation | The closed compile-time evaluator rejects a numeral argument at kind `Nat` ("The operand has kind Natural"), although numerals at kind `Nat` work in other types. |
| `KindPolyRetained.hs` | limitation | A retained field of a kind-variable type that appears in the result type (`Is :: foreach (y :: a) -> Is y`) is rejected (GHC-83605). The same field outside the result type, or with a closed type, is accepted. |
| `GeneratedInaccessible.hs` | bug (diagnostics) | Nested constructor patterns on a retained argument give `-Winaccessible-code` warnings for generated case alternatives, with generated names. |
| `TotalityVsCertification/` | limitation | `-ddump-totality` reports mutual recursion and calls of imported functions as unknown, but the source-table certifier accepts the same functions. |
| `LocalClosedEval/` | limitation (diagnostics) | A type-level call of an uncertified function of the same module becomes the equationless family `U:addTwo` and fails with a type mismatch, without a hint; from another module, the closed evaluator runs it. |
| `ConstantInRhsNotCertified/` | limitation | A function whose right-hand side uses a top-level constant (`viaConstant A = c`) gets no source table; with the constant written out, it gets one. |
| `ListLitCert.hs` | bug | A list literal of two or more elements in a recursive function stops the equations of the function from reducing in types at -O1 and above (GHC-83865); at -O0, and with `(:)`, they reduce. |
| `DepMatchApp.hs` | bug (diagnostics) | Under a GADT match that fixes the head of a retained application, a dependent case on the head reports the impossible alternatives as inaccessible, and also reports an empty case in them as non-exhaustive (GHC-62161). Without the impossible alternatives, the module compiles. |
