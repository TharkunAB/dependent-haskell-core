# T4a work in progress (paused)

Nothing in this directory is built by Cabal. It is not in `exposed-modules`.

T4a step 1 must prove that the compiled lag head is exact for all V, P and c.
The proof needs the "natural shadow": the dot product, the vector sum and the
matrix-vector product of 0/1 rational vectors equal the rational of the
same operation on natural numbers.

## Files

* `Shadow.hs`: the draft of module `Data.Transformer.Shadow.Dependent`
  (`nQ`, `mapN`, `dotN`, `addNQ`, `mulNQ`, `dotShadow`, `addVecShadow`,
  `matVecShadow`). The proofs of `addNQ`, `mulNQ` and `dotShadow` do not compile. See Blockers.
* `number-edits.patch`: edits to `Data.Transformer.Number.Dependent` that the
  draft needs. They export `denMinusOne`, reorder its body, and make both
  `dotQ` zero cases literals. Apply them with `patch -p1` in the repository
  root. This patch shows the state of the draft. It is not a working fix.
* `DenProbe.hs`: a small probe for the denominator problem.

## Blockers

1. The denominator `denMinusOne Zero Zero` stays stuck in a proof body
   when the arguments of `addQ` or `mulQ` are open. The checker reduces the
   same closed term in a signature. So `addQ (nQ a) (nQ b) :~: nQ (plus a b)`
   cannot be proved.
2. The constant `zeroQ` does not unfold in open contexts, so `dotQ [] _`
   needs a literal. Both `dotQ` zero cases as literals give a GHC panic
   ("lookup local fingerprint T:addQ"). The patch keeps the second case as
   `dotQ [] []`.
3. A multi-clause `denMinusOne` makes `[]` literals in bodies stop
   reducing in `Data.Transformer.Decompile.Dependent`.

The three blockers were reported to the fork's developers on 2026-12-09,
with repros, against compiler 40e2eb9827.

## How to resume

1. Retest the three repros on the new compiler. If blocker 1 is fixed, apply
   the patch, finish `Shadow.hs`, and add the module to `exposed-modules`.
2. Then prove the literal score lemma, the trace reflexivity, and
   `lagExactAll`, and an `exactTermSound` variant that takes the semantic
   premise (see `PLAN.md`, side project).
3. Fallback: restrict the claim to closed instances, checked by computation
   as in `Data.Transformer.Compile.Example.Dependent`.
