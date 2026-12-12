{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Total combinatory algebras whose laws hold up to an equivalence
relation ('IsCombinatoryAlgebra').

See Note [Combinatory algebra up to an equivalence] and
Note [Upstreaming to dependent-math].
-}
module Data.Algebra.Combinatory.Dependent (
    -- * Combinatory algebras up to an equivalence
    IsCombinatoryAlgebra (..),
) where

import Data.Kind (Type)
import Data.Relation.Dependent (Reflexive, Transitive)
import Data.Type.Equality.Dependent (Inspect, Matchability)

{- Note [Upstreaming to dependent-math]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
dhcore-lib is a local counterpart of dependent-math (PLAN.md, Slice 14a).
It holds the definitions that do not depend on the kernel and that are
useful outside it. We keep it in this repository for speed: a change to it
goes into the same commit as the kernel change that needs it, and it needs
no release of dependent-libraries.

Rules:

  * A library module never imports a @DHCore@ module. The gate checks this.
  * Module names follow dependent-math (@Data.<Topic>.Dependent@), so a
    module can move upstream with no rename.
  * A definition about the syntax of the kernel stays in @src/DHCore@. An
    instance of a library structure for the kernel syntax (for example
    on @Expr@) also stays there. The combinator term model is in the
    library, because the combinator terms are.

To move a module upstream: copy it into dependent-math with the same name,
release dependent-math, raise the version bound in @dhcore-lib.cabal@, and
delete the module here.

We expect these to move upstream:

  * This module: combinatory algebras whose laws hold up to an
    equivalence. This record holds the evaluator of the application as
    the field 'caApply', as the class @GenCat@ of
    @Data.Category.Functor.Dependent@ holds its method @compSpec@. The law
    records of dependent-math (for example @IsMonoid@) hold no evaluator:
    a function that needs the operation at the term level takes it as a
    separate retained argument (@foldrAppend@ in @Data.Algebra.Dependent@).
    We must make the two forms agree when this module moves upstream.
  * @Data.Algebra.Combinatory.Morphism.Dependent@ (14b): applicative
    morphisms, their preorder, adjunctions and equivalences of combinatory
    algebras.
  * @Data.Algebra.Combinatory.Lowering.Dependent@ (14b): the @{S, K}@
    algebra, its inclusion in the combinator term model, the lowering
    adjunction, the retraction onto @{S, K}@, and the lemmas that the
    round trip through @{S, K}@ is not comparable with the identity.
    Upstream it sits next to the term model.
  * @Data.Algebra.Combinatory.Iota.Dependent@ (14b): the Iota calculus as
    a combinatory algebra, and the compilation of @{S, K}@ to Iota as an
    applicative morphism.
  * @Data.Automata.ECTA.Dependent@: finite equality-constrained tree
    automata, membership decisions and certified enumeration.
  * @Data.Category.Slice.Rel.Dependent@ and its submodules (14c): slice
    objects and morphisms with the triangle as a relation, the identity
    and the composite, the identity and associativity laws on the arrows,
    slice functors and adjunctions, laws with the bare family @MorEq@,
    and the slices of @NatLECat@ with pullbacks, @f*@,
    @Sigma_f -| f*@, @f* -| Pi_f@ and the record of locally Cartesian
    closed structure. They are a workaround for the positivity rule of
    the fork (Note [Slices as a positivity workaround] in
    "Data.Category.Slice.Rel.Dependent"). They do not move upstream as
    they are: the slice library moves onto the @Category@ class of
    dependent-math when the fork or dependent-math allows it. Two small
    items can go upstream now: an export of @leMinGlb@ from
    @Data.Category.Limits.Dependent@ (the local copy is @leMinLower@ in
    "Data.Category.Slice.Rel.Nat.Pi.Dependent"), and @DichR@ (a
    comparison that retains the proof of @m <= n@) next to @Dich@ in
    @Data.Nat.Order.Dependent@.
  * The rest of Slice 14 as it lands: assemblies and modest sets (14d),
    the realizability topos (14f), and the functors between categories of
    assemblies that applicative morphisms induce (14g).
  * @Data.Lambda.Dependent@ and @Data.Lambda.Substitution.Dependent@: the
    de Bruijn lambda terms, substitution, the Scott selector and the
    beta-step lemmas. Upstream they go next to
    @Data.Syntax.DeBruijn.Dependent@.
  * @Data.Combinator.Dependent@, @Data.Combinator.Confluence.Dependent@
    @Data.Combinator.Nontrivial.Dependent@ and @Data.Combinator.Properties.Dependent@:
    combinator terms (S, K, I, B, C, Y, iota), bracket abstraction,
    Takahashi confluence, the proof that K and S are not convertible,
    and the conjunction result proof. Upstream they get a @Data.Combinator@
    subtree of their own.
  * @Data.Combinator.Elimination.Dependent@ and
    @Data.Combinator.Bracket.Dependent@: the elimination of combinators
    down to a basis (S, K), and the correctness of bracket abstraction.
    Upstream they join the @Data.Combinator@ subtree.
  * @Data.Combinator.Iota.Dependent@ and
    @Data.Combinator.Iota.Properties.Dependent@: Barker's Iota calculus,
    the lowering from S, K, I and S, K, and its confluence and beta
    lemmas. Upstream they join the @Data.Combinator@ subtree.
  * @Data.Lambda.Binary.Dependent@ and
    @Data.Lambda.Binary.Properties.Dependent@: Tromp's binary lambda
    calculus (the bit codec, the 25-bit fixed point, the optimizer) and
    the proofs that the codec round-trips and the optimizer is sound.
    Upstream they join the @Data.Lambda@ subtree.
  * @Data.Logic.Hilbert.Dependent@, @Data.Logic.Hilbert.OnePoint.Dependent@,
    @Data.Logic.Hilbert.Bracket.Dependent@,
    @Data.Logic.Hilbert.Detachment.Dependent@ and
    @Data.Logic.Hilbert.FiniteModels.Dependent@: Hilbert-style implicational
    logic (formulas, proof terms, unification, condensed detachment),
    the one-point bases, bracket abstraction for proofs, and the finite
    models. Upstream they get a @Data.Logic@ subtree.
  * @Data.Logic.Hilbert.Certificate.Dependent@,
    @Data.Logic.Hilbert.Certificate.Properties.Dependent@,
    @Data.Logic.LF.Dependent@, @Data.Logic.LF.Properties.Dependent@,
    @Data.Logic.LF.Dag.Dependent@ and
    @Data.Logic.LF.Dag.Properties.Dependent@: the Hilbert proof
    certificates and the logic-agnostic Edinburgh LF checker (tree and flat
    DAG form), with their soundness proofs. Upstream they join the
    @Data.Logic@ subtree.
  * @Data.Logic.Hilbert.OnePoint.LinearBasis.Dependent@,
    @Data.Logic.Hilbert.Substructural.Dependent@ and
    @Data.Logic.Hilbert.Substructural.Properties.Dependent@: the linear
    one-point basis and the substructural (BCI, BCK, BCIW) calculi with
    their abstraction theorems. Upstream they join the @Data.Logic@
    subtree.
  * @Data.Logic.SystemT.Dependent@, @Data.Logic.SystemT.Open.Dependent@,
    @Data.Logic.SystemT.Relation.Dependent@,
    @Data.Logic.SystemT.StrongNormalization.Dependent@ and
    @Data.Logic.SystemT.Confluence.Dependent@: Goedel System T as a
    combinatory calculus, with its open terms and bracket abstraction, the
    Tait relation (strong normalization) and confluence. Upstream they join
    the @Data.Logic@ subtree.
  * @Data.Algebra.Combinatory.Term.Dependent@: the combinator terms as a
    combinatory algebra up to convertibility. Upstream it sits next to
    this module.
  * @Data.Realizability.SystemT.Dependent@: realizability of System T types
    over the combinator term model, with the fundamental theorem and the
    compiled lambda bridge. Upstream it sits next to this module.
  * @Data.Retained.Dependent@: retained copies of erased values (@Is@,
    @Is2@). It can also go to dependent-base.
  * Integers as differences (@Data.Transformer.Number.Dependent@): they may
    belong in dependent-base next to @Data.Nat.Dependent@.
  * Linear algebra (14h), with priority (Matti, 2026-12-09): linear,
    affine and relevant combinatory algebras (the BCI, BCK and BCIW tiers),
    and semirings with matrices indexed by their dimensions.

The kernel keeps every definition that mentions the kernel syntax. The
System T compiler (@DHCore.Dep.Hilbert.SystemTCompile@), the System T type
descriptors and the runtime adequacy relation of
@DHCore.Dep.Hilbert.SystemTCompileCore@ are of this kind. The kernel
modules that held moved definitions are shims that re-export the library
modules. @DHCore.Dep.Comb.Realizability@ keeps the compiled realizers
('CompiledRealizer') of the System T compiler.
-}

{- Note [Combinatory algebra up to an equivalence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A total combinatory algebra is a carrier @a@ with an application @app@ and
two elements @k@ and @s@. The K law is @k x y = x@. The S law is
@s x y z = x z (y z)@. A total combinatory algebra is a partial combinatory
algebra (PCA) whose application is total. This is the base structure of
the realizability route in Miquel, "Implicative algebras: a new foundation
for realizability and forcing", MSCS 2020 (arXiv:1802.00528). Miquel builds
an implicative structure on the subsets of such an algebra. Its arrow is
@U => V = { r | for each a in U, r a is in V }@.

The Lean counterparts are these:

  * paperlib, @PaperLib/Computability/TypeTheory/CombinatoryAlgebra.lean@,
    class @CombinatoryAlgebra@: application through @Mul A@, the fields
    @kComb@ and @sComb@, and the laws @mul_kComb@ and @mul_sComb@.
  * paperlib, @PaperLib/Computability/Realizability/Defs.lean@, class
    @Realizability.PartialCombinatoryAlgebra@: the partial version, with
    application in @Part A@.
  * EffectiveTopos,
    @EffectiveTopos/Computability/PartialCombinatoryAlgebra.lean@, structure
    @EffectiveTopos.Computability.PartialCombinatoryAlgebra@: the fields
    @app@, @k@, @s@, @k_rule@ and @s_rule@.
  * lean-rz, @Rz/Algebra/PCA.lean@, class @PCA@: it extends a partial
    applicative structure with an abstraction operation (@abs@ and
    @abs_eval@), not with K and S.
  * paperlib, @PaperLib/CategoryTheory/Logic/ImplicativeAlgebra.lean@,
    @CategoryTheory.ImplicativeAlgebra.ofCombinatoryAlgebra@: the arrow
    above, from a total combinatory algebra.

Each Lean version states the laws with @=@. A term model cannot do that:
its carrier is syntax, and @app (app k x) y@ is a different term from @x@.
The laws hold only up to convertibility. Lean can take a quotient. This
compiler has no quotient types. Thus the record carries its equivalence
@eqv@ and states every law up to @eqv@. A predicate on the carrier must
then be closed under @eqv@ before it can serve as a set of realizers.

The record follows the style of @IsOrderedMonoid@ in
@Data.Lattice.Order.Dependent@ (dependent-math): the operation and the
constants are type indices, and the relation has kind @a -> a -> Type@.
The application has a matchability-polymorphic kind, as in
@EquivalenceBundle@ (dependent-math), so that a constructor can serve as
the application.

Each field keeps as 'foreach' only the elements that a proof of @eqv@ can
need:

  * Symmetry keeps the left endpoint. A proof of convertibility can store
    the intermediate terms but not the source: a K step erases its second
    argument, so the source of a step cannot be recovered. Thus
    @Symmetric@ of @Data.Relation.Dependent@, with implicit endpoints, does
    not fit, and the record states symmetry itself.
  * The congruences keep the side that does not change.
  * The K law keeps @x@, the target. The discarded argument @y@ is a
    specified type argument.
  * The S law keeps @x@, @y@ and @z@, because the target contains them.

The application and the constants are type indices, and a type index
cannot be applied at the term level. A generic proof must build new
elements (for example @S K K@) and give them to the retained arguments of
the laws. Thus the record holds an evaluator 'caApply' of the application.
It returns the value of @app x y@ together with a proof of the equation.
This is the 'Inspect' idiom of "Data.Type.Equality.Dependent" (see
Note [The Inspect view idiom] there). For a constructor application, the
evaluator returns the constructor and 'Refl'. The elements @k@ and @s@
stay erased indices. A generic proof that applies them takes them as
retained arguments next to the record.

The record is not an instance of the category classes of dependent-math.
Those classes do not require composition to respect the equivalence on
arrows, and every law here holds only up to @eqv@.

Non-triviality (@k@ and @s@ are not equivalent) is not a field. Each
instance proves it separately.
-}

{- | Law record of a total combinatory algebra whose laws hold up to the equivalence @eqv@.
See Note [Combinatory algebra up to an equivalence].
-}
type IsCombinatoryAlgebra ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data IsCombinatoryAlgebra a app k s eqv where
    MkIsCombinatoryAlgebra ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
        { caApply :: foreach (x :: a) (y :: a) -> Inspect (app x y)
        , caRefl :: Reflexive @a eqv
        , caSym :: forall {y :: a}. foreach (x :: a) -> eqv x y -> eqv y x
        , caTrans :: Transitive @a eqv
        , caAppL :: forall {f :: a} {f' :: a}. foreach (x :: a) -> eqv f f' -> eqv (app f x) (app f' x)
        , caAppR :: forall {x :: a} {x' :: a}. foreach (f :: a) -> eqv x x' -> eqv (app f x) (app f x')
        , caK :: forall (y :: a). foreach (x :: a) -> eqv (app (app k x) y) x
        , caS ::
            foreach (x :: a) (y :: a) (z :: a) ->
            eqv (app (app (app s x) y) z) (app (app x z) (app y z))
        } ->
        IsCombinatoryAlgebra a app k s eqv
