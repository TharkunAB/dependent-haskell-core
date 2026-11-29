# Plan: from System F with datatypes to System FC and Dependent Core

The kernel checks System F with algebraic datatypes, `case`, `let` and
`fix`, and has a proof of progress and preservation. GHC Core is System FC:
it adds kinds, type-level functions, coercions and casts. The Dependent Core
of the fork adds term variables in types. This document describes the next
steps, what each step changes in the kernel, which parts of the proof grow,
and which compiler limitations of [NOTES.md](NOTES.md) constrain the design.

## Step 1: newtypes and casts (a small part of System FC)

Most real Core that the importer cannot read today has casts from newtypes
and from single-method classes. A cast needs a coercion.

**Syntax.**

* `Decl` gets a second form for a newtype: an arity and a representation
  type over the parameters. `TCon` refers to a newtype as to a datatype.
* A new datatype `Co` for coercions, with plain de Bruijn indices as in
  `Ty`: `CoRefl Ty`, `CoSym Co`, `CoTrans Co Co`, `CoArr Co Co`,
  `CoAll Co`, `CoCon Nat (List Co)` and `CoAxiom Nat (List Ty)` (the axiom
  of newtype `d` at the given arguments). The slice has only
  representational coercions, so it has no roles.
* `Expr` gets `ECast Expr Co`.

**Typing.** A new judgment `CoHas sig n co t1 t2` (the coercion `co` proves
`t1 ~R t2`), with one rule for each constructor of `Co`, and the rule
`TyCast :: HasType sig n g e t1 -> CoHas sig n co t1 t2 -> HasType sig n g (ECast e co) t2`.
The checker gets `synthCo :: foreach sig n co -> CoDec sig n co` that
synthesizes both sides. Uniqueness of coercion types gives completeness, as
`typeUnique` does for expressions.

**Reduction.** GHC erases casts. A typed small-step semantics instead needs
the "push" rules of System FC:

* A value is a plain value or one cast over a plain value. A cast of a cast
  merges: `ECast (ECast v c1) c2` steps to `ECast v (CoTrans c1 c2)`.
* An application of a cast function moves the cast to the argument and the
  result. This needs decomposition forms in `Co`: `CoArg` and `CoRes` (for
  the argument and the result of a coercion between two function types),
  and `CoInst` (for the body of a coercion between two universal types).
* A case of a cast constructor value (the "KPush" rule) casts each field.
  The coercion for a field of type `f[ts']` to `f[ts]` comes from the
  coercions between the type arguments `ts'` and `ts` (decomposition
  `CoNthArg`) by the lifting lemma: a function `liftCo` that substitutes
  coercions for the parameters of a type, with a typing lemma. With newtypes
  and no type families, all parameters have the representational role, so
  this decomposition is sound.
* These rules need a consistency theorem: no coercion proves
  `TArr a b ~R TCon d ts`, or `TCon d ts ~R TCon d' ts'` for distinct
  datatypes `d` and `d'`. With newtypes only, consistency follows from the
  head of a type after the unfolding of newtypes at the head: two related
  types have the same head. A newtype can be recursive
  (`newtype N = N (N -> Int)`), so the head unfolding needs fuel, and the
  theorem needs a bound on the depth of newtype unfolding.

`progress` uses the consistency theorem in the cases that are now
`case d of {}`.

**What multiplies in the proof.**

* Each function on `Expr` (`shiftE`, `shiftTE`, `substE`, `substTE`) gets a
  case for `ECast`, and `shiftTy`/`substTy` get versions on `Co`
  (`shiftCo`, `substCo`).
* Each type lemma of `DHCore.Lemmas` gets a version on coercions, but only
  for the forms that the typing lemmas use: `CoHas` must be stable under
  `shiftTy` and `substTy` (two new lemmas with list versions).
* Each typing lemma (`tyShift`, `tySubst`, `termWeaken`, `termSubst`) gets a
  case for `TyCast`; the coercion premise needs the two new lemmas.
* `preserve` gets cases for the push rules, and each push rule needs an
  inversion lemma for `CoHas` (for example, a coercion between two function
  types gives coercions between the arguments and between the results).
* The lifting lemma for `liftCo` is new, with list versions.
* The consistency theorem is new: a head-unfolding function on types (with
  fuel) and a lemma that `CoHas sig n co t1 t2` implies equal heads.

**Compiler limitations that shape the design.**

* Keep `Co` plain, without a scope index
  (`repros/PolyRecAccumNotCertified.hs`, `repros/NonRecIndexedNotCertified/`).
* Functions on `Co` with three or more arguments that do not match on the
  first argument need a caller in their module
  (`repros/UncalledNotCertified/`).
* Variable cases of the new lemmas need the helper with an erased variable
  (`repros/RetainedGivenCongruence.hs`).
* New GADTs with retained fields must declare their parameters in the
  order of first use in the fields (`repros/RetainedFieldOrderLint.hs`).

## Step 2: kinds and type-level functions (System Fω, then type families)

Real Core has higher kinds (`Maybe :: Type -> Type`, `forall (f :: Type -> Type)`)
and type families. This step comes before full FC because coercions over
type families need kinds.

* `Ty` gets type-level application `TApp Ty Ty` and type-level lambdas
  only if type synonyms are not expanded by the importer (GHC Core has no
  type lambdas, so `TApp` and `TCon` with a kind are enough).
* A kinding judgment `HasKind sig n k t` replaces `WfTy sig n t`. Type
  variables get kinds, so the type context becomes a list of kinds.
* Type families need axioms in the signature and `CoAxiom` for them;
  consistency then needs confluence of the axioms, which is a real
  theorem (closed type families with apartness checks).
* Every lemma that mentions `WfTy` moves to `HasKind`. The commutation
  lemmas do not change, because `TApp` is structural.

## Step 3: Dependent Core

The fork extends Core with `DepFunTy` (`foreach (x :: a) -> b`, where `b`
mentions the term variable `x`), `TermVarTy` (a term variable in a type),
`TermAppTy` (an application of a term function in a type), `ExistsTy`, and
matchability on arrows. The calculus is DC (Weirich et al., ICFP 2017).

**What changes.**

* Types contain terms. In DC, types and terms are one syntax with
  relevance annotations. The kernel would merge `Ty` and `Expr`, or make
  them mutually recursive, so that `TermVarTy` is a term index in a type.
* Type equality is no longer syntactic: `TermAppTy f e` reduces when `f` is
  a top-level function with certified equations. The kernel needs a
  conversion checker (definitional equality), as the Lean 4 kernel has. The
  signature then holds the equations of the top-level functions that may
  appear in types (the fork publishes them as `T:f` axioms).
* Application of a `DepFunTy` function substitutes a term into a type, so
  term substitution reaches into types.
* Matchability: an arrow kind is matchable or unmatchable, and only
  matchable applications decompose (`f a ~ g b` gives `f ~ g`). This is a
  flag on arrow kinds after step 2, and a premise of the decomposition
  rules of coercions.

**What multiplies in the proof.** Subject reduction now needs that
conversion is preserved by substitution and by reduction (confluence of
the type-level reduction, the Church–Rosser property). This is the part of
MetaCoq and Lean4Lean that takes the most work. Termination of conversion
checking needs fuel or the structural recursion that the fork certifies.

**Compiler limitations that shape the design.**

* Totality: the kernel cannot rely on `-ddump-totality`
  (`repros/TotalityVsCertification/`), so conversion checking needs explicit
  fuel and a statement of what a result means when the fuel runs out.
* Generic retained copies are not possible (`repros/KindPolyRetained.hs`),
  so the merged syntax needs one copy for each kind.
* Constants in types: the signature of a program in a test must be passed
  as an argument, not imported (`repros/TopLevelConstantIndex/`).

## Order and stop rules

1. Newtypes and casts, with consistency for newtypes. This is larger than
   the step to datatypes: the coercion syntax with four decomposition forms,
   the coercion judgment and its decision procedure, the lifting lemma, the
   consistency theorem with fuel, four push rules, and the coercion versions
   of the shift and substitution lemmas. A first part that stands alone is
   the coercion judgment, the checker and the importer for casts, without
   reduction of casts; the proof then follows in a second part.
2. Literals and primitive types (`Int#` and a few primitive operations),
   which have no binders and add only structural proof cases.
3. Kinds and type families.
4. Dependent Core, after a separate design note for the conversion checker.

## Switching to scope-indexed syntax

The kernel uses plain de Bruijn indices because GHC does not certify the
operations on a scope-indexed syntax (Note [Plain de Bruijn syntax] in
`DHCore.Type`). When the compiler certifies them, the switch below makes
scope a property of the syntax, and removes the scope judgments.

**Prerequisites.** Run `repros/check-repros.sh`. The switch needs both of
these to print `CHANGED`:

* `NonRecIndexedNotCertified`: non-recursive helpers such as `thickSucc`,
  `substVar` and `instTy` on an indexed type must get source tables.
* `PolyRecAccumNotCertified`: `shiftTy` and `substTy` change the scope index
  (`n` to `Succ n`) and the cutoff (`c` to `FS c`) under `TAll`.

`UncalledNotCertified` and `RetainedGivenCongruence` do not block the
switch: the workarounds of the current kernel (a caller in the module, and
helpers with an erased variable) also work for the indexed syntax.

**Syntax.** On a branch `scoped-syntax`:

* `data Ty (n :: Nat)` with `TVar :: Fin n -> Ty n`, `TArr`,
  `TAll :: Ty (Succ n) -> Ty n` and `TCon :: Nat -> List (Ty n) -> Ty n`.
* `data Expr (n :: Nat) (m :: Nat)` with `EVar :: Fin m -> Expr n m`,
  `ELam :: Ty n -> Expr n (Succ m) -> Expr n m`,
  `ETLam :: Expr (Succ n) m -> Expr n m`, and the other forms with the same
  indices.
* The operations take `Fin` cutoffs: `thin`, `thick`,
  `shiftTy :: Fin (Succ n) -> Ty n -> Ty (Succ n)`,
  `substTy :: Fin (Succ n) -> Ty n -> Ty (Succ n) -> Ty n`, and the same
  on expressions. The first version of `DHCore.Type` (commit `09eb0cf`) has
  `thin`, `thick` and `shiftTy` in this form.
* The term context becomes `Vec (Ty n) m`, and `Lookup` becomes
  `lookupVec` in the index of `TyVar`.
* Keep the field types of a declaration plain: `MkDecl :: foreach (k :: Nat)
  -> List (List (Ty k)) -> Decl` cannot be promoted
  (`repros/PromotedRetainedField.hs`). Keep `List (List RawTy)` with a scope
  check in `WfSig`, or index the signature by a list of arities.

**What gets simpler.** `WfTy` keeps only the arity check of `TCon`, and
`Lt`, `wfShift`, `wfSubst` and their list versions go away. `Le` premises
of the type lemmas become `Fin` cutoffs, and `tri` compares two `Fin`
values. `typeUnique` and `synth` do not change in shape.

**What gets harder.** All type lemmas use polymorphic recursion on the
scope index, so each recursive call needs a type application. The
variable cases still need helpers with an erased variable. The importer
must build `Fin` indices, and an index out of range becomes an importer
error instead of a kernel rejection.

**Order.** Port `DHCore.Type` and its lemmas first, and check that the
source tables exist (`ghc --show-iface`). Then port `DHCore.Expr`,
`DHCore.Subst` and the typing judgment, then the checker, `DHCore.Eval`
and the preservation proof. Keep the plain kernel on `main` until the
branch passes `scripts/check.sh`.
