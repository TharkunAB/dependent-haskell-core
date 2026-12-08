{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Combinatory algebras with their own equivalence relation
('IsCombinatoryAlgebra'), and the term model of the unified combinator
calculus ('combTermIsCombinatoryAlgebra').

See Note [Combinatory algebra up to an equivalence].
-}
module DHCore.Dep.Comb.Algebra (
    -- * Combinatory algebras up to an equivalence
    IsCombinatoryAlgebra (..),

    -- * The term model
    combTermIsCombinatoryAlgebra,
) where

import DHCore.Dep.Comb.Confluence (
    CombConv (..),
    CombStep (..),
    combConvAppL,
    combConvAppR,
    combConvSym,
    combConvTrans,
 )
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (..))
import Data.Kind (Type)
import Data.Relation.Dependent (Reflexive, Transitive)
import Data.Type.Equality.Dependent (Matchability)

{- Note [Combinatory algebra up to an equivalence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A total combinatory algebra is a carrier @a@ with an application @app@ and
two elements @k@ and @s@. The K law is @k x y = x@. The S law is
@s x y z = x z (y z)@. This is the base structure of the realizability route
in Miquel, "Implicative algebras: a new foundation for realizability and
forcing", MSCS 2020 (arXiv:1802.00528). Miquel builds an implicative
structure on the subsets of such an algebra. Its arrow is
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
    above, from a total combinatory algebra. Slice 13c-2 follows it.

Each Lean version states the laws with @=@. Our term model cannot do that.
The carrier is the syntax 'CombTerm', and @CApp (CApp (CComb CK) x) y@ is
a different term from @x@. The laws hold only up to convertibility
('CombConv'). Lean can take a quotient. This compiler has no quotient
types. Thus the record carries its equivalence @eqv@ and states every law
up to @eqv@. A predicate on the carrier must then be closed under @eqv@
before it can serve as a set of realizers.

Planned signatures (this module):

  * @IsCombinatoryAlgebra a app k s eqv@: a law record. It follows the
    style of @IsOrderedMonoid@ in @Data.Lattice.Order.Dependent@
    (dependent-math): the operation and the constants are type indices,
    and the relation has kind @a -> a -> Type@.
  * @combTermIsCombinatoryAlgebra ::
      IsCombinatoryAlgebra CombTerm CApp (CComb CK) (CComb CS) CombConv@.

The application has a matchability-polymorphic kind, as in
@EquivalenceBundle@ (dependent-math), because the term model applies with
the constructor 'CApp'.

Each field keeps as 'foreach' only the terms that the 'CombConv' proof
needs:

  * Symmetry keeps the left endpoint. 'CCFwd' and 'CCBwd' store the
    intermediate terms but not the source. A K step erases its second
    argument, so the source of a step cannot be recovered. Thus
    @Symmetric@ of @Data.Relation.Dependent@, with implicit endpoints, does
    not fit, and the record states symmetry itself.
  * The congruences keep the side that does not change ('combConvAppL',
    'combConvAppR').
  * The K law keeps @x@, the target. The discarded argument @y@ is a
    specified type argument.
  * The S law keeps @x@, @y@ and @z@, because the target contains them.

The record is local to this kernel. The category classes of dependent-math
let composition ignore the equivalence on arrows, so they do not fit a
structure whose laws hold only up to @eqv@.

Non-triviality (@K@ and @S@ are not convertible) is not a field. It comes
from "DHCore.Dep.Comb.Nontrivial" (Slice 13a).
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
        { caRefl :: Reflexive @a eqv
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

-- | The term model: combinator terms under 'CApp' with 'CComb' 'CK' and 'CComb' 'CS', up to 'CombConv'.
combTermIsCombinatoryAlgebra :: IsCombinatoryAlgebra CombTerm CApp (CComb CK) (CComb CS) CombConv
combTermIsCombinatoryAlgebra =
    MkIsCombinatoryAlgebra
        { caRefl = \_ -> CCRefl
        , caSym = combConvSym
        , caTrans = combConvTrans
        , caAppL = combConvAppL
        , caAppR = combConvAppR
        , caK = \x -> CCFwd x CStepK CCRefl
        , caS = \x y z -> CCFwd (CApp (CApp x z) (CApp y z)) CStepS CCRefl
        }
