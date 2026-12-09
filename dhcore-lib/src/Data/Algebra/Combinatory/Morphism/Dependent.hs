{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Applicative morphisms between total combinatory algebras whose laws hold
up to an equivalence ('ApplicativeMorphism'), the preorder on them ('AMLe',
'AMIso'), and adjunctions and equivalences of combinatory algebras
('CombAdjunction', 'CombEquivalence').

See Note [Applicative morphisms up to an equivalence],
Note [Adjunctions of applicative morphisms],
Note [Existentials in applicative morphisms] and
Note [Term-level application].
-}
module Data.Algebra.Combinatory.Morphism.Dependent (
    -- * Applicative morphisms
    Exists (..),
    CompRel (..),
    AMRealizer (..),
    ApplicativeMorphism (..),
    idAM,
    compAM,

    -- * The preorder on applicative morphisms
    AMLeBy (..),
    AMLe,
    AMIso (..),
    amLeRefl,
    amLeTrans,
    amIsoRefl,
    amIsoSym,
    amIsoTrans,

    -- * Adjunctions and equivalences of combinatory algebras
    CombAdjunction (..),
    CombEquivalence (..),
    quotientAdjunction,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [Applicative morphisms up to an equivalence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Longley defines applicative morphisms between partial combinatory algebras
(PCAs) in his thesis. We follow the restatement in van Oosten, "A general
form of relative recursion" (arXiv:math/0510189), Definition 0.1, and in
Faber and van Oosten, "More on geometric morphisms between realizability
toposes" (arXiv:1408.3984), section 1.3:

  * An applicative morphism @γ : A -> B@ maps each @a@ in @A@ to a nonempty
    subset @γ(a)@ of @B@. It has a realizer @r@ in @B@: if @b@ is in @γ(a)@
    and @b'@ is in @γ(a')@, then @r b b'@ is in @γ(a a')@.
  * The identity maps @a@ to @{a}@. The composite @δγ@ maps @a@ to the
    union of the sets @δ(b)@ for @b@ in @γ(a)@.
  * @γ ≼ δ@ if there is an @s@ in @B@ such that @s b@ is in @δ(a)@ for each
    @a@ and each @b@ in @γ(a)@. @γ@ and @δ@ are isomorphic if @γ ≼ δ@ and
    @δ ≼ γ@.
  * Two PCAs are equivalent if there are @γ : A -> B@ and @δ : B -> A@ such
    that both composites are isomorphic to the identities.

Our algebras are total, so no law has a definedness premise. Our
algebras are setoids: each law holds up to the equivalence of the algebra
(see Note [Combinatory algebra up to an equivalence] in
"Data.Algebra.Combinatory.Dependent"). Thus a morphism is a relation
@rel x y@ ("@y@ is in @γ(x)@"), with two closure fields: the relation is
closed under the equivalence of the source and under the equivalence of
the target. With the closure fields, @rel x@ is a subset of the target up
to its equivalence that depends only on the class of @x@. This is
Longley's map to the nonempty subsets.

The identity morphism is the equivalence of the algebra, and its realizer
is @I = S K K@. The composite relation is 'CompRel'. Its realizer is
@S (K rδ) (rδ c0)@, where @rδ@ is the realizer of @δ@ and @c0@ is in
@δ(rγ)@: then @S (K rδ) (rδ c0) z z'@ converts to @rδ (rδ c0 z) z'@.
The preorder is reflexive with @s = I@ and transitive with
@s = S (K s2) s1@.

Each element argument is retained ('foreach'). The proofs of an instance
can need the elements: for example, a symmetry proof keeps its left
endpoint (see Note [Combinatory algebra up to an equivalence]).

'CombAdjunction' and 'CombEquivalence' take the two relations as
parameters, so that they have no existential type variables (see
Note [Existentials in applicative morphisms]).

This module does not prove the category laws up to isomorphism
(associativity and the unit laws).
-}

{- Note [Adjunctions of applicative morphisms]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The applicative morphisms between two algebras form a preorder (see
Note [Applicative morphisms up to an equivalence]). @γ : A -> B@ is left
adjoint to @δ : B -> A@ (@γ ⊣ δ@) if @id ≼ δγ@ (the unit) and @γδ ≼ id@
(the counit). 'CombAdjunction' holds the two morphisms, the unit and the
counit. An equivalence ('CombEquivalence') gives an adjunction in each
direction.

A quotient by a coarser congruence has the preimage relation as its right
adjoint. Let @eqA@ and @eqB@ be two congruences on one carrier with one
application, such that @eqA x y@ gives @eqB x y@. Let @A@ and @B@ be the
two algebras. The quotient @γ : A -> B@ relates @x@ to each @y@ with
@eqB x y@. The preimage relation @δ : B -> A@ relates @y@ to each @x@ with
@eqB x y@. Then @γ ⊣ δ@, and @I@ realizes the unit and the counit:
@δγ(x)@ is the class of @x@ under @eqB@, which contains the class of @x@
under @eqA@, and @γδ(y)@ is the class of @y@ under @eqB@.
'quotientAdjunction' proves this fact. Both relations are @eqB@: the
preimage relation is @eqB@ read from @B@ to @A@, because @eqB@ is
symmetric. The proof uses only the laws of @B@ and the inclusion of
@eqA@ in @eqB@.

Faber and van Oosten (arXiv:1408.3984, section 1.3) give the consequences
for realizability toposes that Slice 14g uses. We cite them, and the
kernel does not check them:

  * Theorem 1.5: a computationally dense applicative morphism
    @γ : A -> B@ induces a geometric morphism from the realizability topos
    of @B@ to the realizability topos of @A@. The functor of @γ@ is its
    inverse image.
  * Theorem 1.6 (Johnstone): @γ@ is computationally dense if and only if
    there are an @r@ in @B@ and a function @g@ from @B@ to @A@ such that
    @r b' = b@ for each @b@ and each @b'@ in @γ(g(b))@.
  * Corollary 1.12: the geometric morphism is regular if @γ@ has a right
    adjoint.
  * Theorem 1.10 (i) (Longley): if @γδ ≼ id@, then @γ@ is decidable and
    @δ@ is discrete.
-}

{- Note [Existentials in applicative morphisms]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The realizer of a morphism and the witness of @≼@ are existentials, not
parameters: the realizer of a composite depends on a witness of totality.
Two rules of the compiler fix their form:

  * A data type whose kind quantifies over a matchability (the kind of
    @app@) cannot have a constructor with a retained existential
    ('foreach'). The matchability becomes @Unmatchable@ (GHC-25897). See
    @repros/ExistentialForeachMatchability.hs@.
  * An erased existential whose kind can hold types (for example
    @r :: b@) makes the data type non-positive, unless each field that
    mentions it is a law field without universal parameters. The tracker
    law mentions @rel@ and @appB@, so the realizer cannot be an erased
    existential. See Note [Sealed equational-law existentials in
    positivity] in @GHC.Core.Positivity@ of the compiler.

Thus the realizer is an index of the law type 'AMRealizer', and 'Exists'
retains it. 'Exists' has a kind without a matchability, and 'AMRealizer'
has no existential, so neither rule applies. The witness of @≼@ is an index
of 'AMLeBy' in the same way. A morphism holds
@Exists (AMRealizer appA appB rel)@, and @AMLe@ is
@Exists (AMLeBy appB relG relD)@. Totality is @Exists (rel x)@.
-}

{- Note [Term-level application]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The proofs in this module build new elements (the realizers above) and
give them to the retained arguments of the laws (for example 'caS' and
'caSym'). They apply the algebra at the term level with the evaluator
'caApply' of the law record (see Note [Combinatory algebra up to an
equivalence] in "Data.Algebra.Combinatory.Dependent").

The elements @k@ and @s@ are erased indices of the record. Thus each
function that builds an element takes them as retained arguments, next to
the record. @foldrAppend@ in "Data.Algebra.Dependent" (dependent-math)
takes its operation and its unit in the same way.

'compAM' also takes the law record of the middle algebra. The middle
element of 'CompRel' is retained, and in the tracker law it is
@rγ y y'@, an application in the middle algebra.
-}

{- | A retained element @y@ with the property @p y@.
See Note [Existentials in applicative morphisms].
-}
type Exists :: forall {b :: Type}. (b -> Type) -> Type
data Exists p where
    MkExists ::
        forall (b :: Type) (p :: b -> Type).
        foreach (y :: b) ->
        p y ->
        Exists p

-- | The composite of the relations @g@ and @d@, through the middle element @y@.
type CompRel :: forall {a :: Type} {b :: Type} {c :: Type}. (a -> b -> Type) -> (b -> c -> Type) -> a -> c -> Type
data CompRel g d x z where
    MkCompRel ::
        forall (a :: Type) (b :: Type) (c :: Type) (g :: a -> b -> Type) (d :: b -> c -> Type) (x :: a) (z :: c).
        foreach (y :: b) ->
        g x y ->
        d y z ->
        CompRel g d x z

{- | The tracker law: @r@ is a realizer of the relation @rel@. If @rel x y@
and @rel x' y'@, then @rel (appA x x') (r y y')@.
See Note [Applicative morphisms up to an equivalence].
-}
type AMRealizer ::
    forall {a :: Type} {b :: Type} {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (b %n -> b %n -> b) ->
    (a -> b -> Type) ->
    b ->
    Type
data AMRealizer appA appB rel r where
    MkAMRealizer ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (appB :: b %n -> b %n -> b)
            (rel :: a -> b -> Type)
            (r :: b).
        ( foreach (x :: a) (x' :: a) (y :: b) (y' :: b) ->
          rel x y ->
          rel x' y' ->
          rel (appA x x') (appB (appB r y) y')
        ) ->
        AMRealizer appA appB rel r

{- | An applicative morphism with the relation @rel@ from the algebra
@(a, appA, eqA)@ to the algebra @(b, appB, eqB)@. The fields are, in order:
a realizer with its tracker law, the closure under @eqA@, the closure under
@eqB@, and totality.
See Note [Applicative morphisms up to an equivalence].
-}
type ApplicativeMorphism ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    Type
data ApplicativeMorphism a b appA eqA appB eqB rel where
    MkApplicativeMorphism ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (eqA :: a -> a -> Type)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (rel :: a -> b -> Type).
        Exists (AMRealizer appA appB rel) ->
        (foreach (x :: a) (x' :: a) (y :: b) -> eqA x x' -> rel x y -> rel x' y) ->
        (foreach (x :: a) (y :: b) (y' :: b) -> eqB y y' -> rel x y -> rel x y') ->
        (foreach (x :: a) -> Exists (rel x)) ->
        ApplicativeMorphism a b appA eqA appB eqB rel

{- | The element @s@ witnesses @relG ≼ relD@: it maps each element of
@relG x@ into @relD x@.
See Note [Applicative morphisms up to an equivalence].
-}
type AMLeBy ::
    forall {a :: Type} {b :: Type} {n :: Matchability}.
    (b %n -> b %n -> b) ->
    (a -> b -> Type) ->
    (a -> b -> Type) ->
    b ->
    Type
data AMLeBy appB relG relD s where
    MkAMLeBy ::
        forall
            (a :: Type)
            (b :: Type)
            {n :: Matchability}
            (appB :: b %n -> b %n -> b)
            (relG :: a -> b -> Type)
            (relD :: a -> b -> Type)
            (s :: b).
        (foreach (x :: a) (y :: b) -> relG x y -> relD x (appB s y)) ->
        AMLeBy appB relG relD s

{- | @relG ≼ relD@: some element witnesses it.
See Note [Existentials in applicative morphisms].
-}
type AMLe :: forall {a :: Type} {b :: Type} {n :: Matchability}. (b %n -> b %n -> b) -> (a -> b -> Type) -> (a -> b -> Type) -> Type
type AMLe appB relG relD = Exists (AMLeBy appB relG relD)

-- | @relG ≼ relD@ and @relD ≼ relG@.
type AMIso :: forall {a :: Type} {b :: Type} {n :: Matchability}. (b %n -> b %n -> b) -> (a -> b -> Type) -> (a -> b -> Type) -> Type
data AMIso appB relG relD where
    MkAMIso ::
        forall
            (a :: Type)
            (b :: Type)
            {n :: Matchability}
            (appB :: b %n -> b %n -> b)
            (relG :: a -> b -> Type)
            (relD :: a -> b -> Type).
        AMLe appB relG relD ->
        AMLe appB relD relG ->
        AMIso appB relG relD

{- | An adjunction @γ ⊣ δ@ of the applicative morphisms @γ@ (relation
@relG@) and @δ@ (relation @relD@): the unit @id ≼ δγ@ and the counit
@γδ ≼ id@. @γ@ is the left adjoint.
See Note [Adjunctions of applicative morphisms].
-}
type CombAdjunction ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    (b -> a -> Type) ->
    Type
data CombAdjunction a b appA eqA appB eqB relG relD where
    MkCombAdjunction ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (eqA :: a -> a -> Type)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (relG :: a -> b -> Type)
            (relD :: b -> a -> Type).
        ApplicativeMorphism a b appA eqA appB eqB relG ->
        ApplicativeMorphism b a appB eqB appA eqA relD ->
        AMLe appA eqA (CompRel relG relD) ->
        AMLe appB (CompRel relD relG) eqB ->
        CombAdjunction a b appA eqA appB eqB relG relD

{- | An equivalence of the algebras @(a, appA, eqA)@ and @(b, appB, eqB)@
through the relations @relG@ and @relD@: two applicative morphisms whose
composites are isomorphic to the identities.
See Note [Applicative morphisms up to an equivalence].
-}
type CombEquivalence ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    (b -> a -> Type) ->
    Type
data CombEquivalence a b appA eqA appB eqB relG relD where
    MkCombEquivalence ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (eqA :: a -> a -> Type)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (relG :: a -> b -> Type)
            (relD :: b -> a -> Type).
        ApplicativeMorphism a b appA eqA appB eqB relG ->
        ApplicativeMorphism b a appB eqB appA eqA relD ->
        AMIso appA (CompRel relG relD) eqA ->
        AMIso appB (CompRel relD relG) eqB ->
        CombEquivalence a b appA eqA appB eqB relG relD

-- | Evaluate @app (app x y) z@ with 'caApply'. See Note [Term-level application].
apply2 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) (y :: a) (z :: a) ->
    Inspect (app (app x y) z)
apply2 ca x y z = case caApply ca x y of
    Reveal xy Refl -> case caApply ca xy z of
        Reveal xyz Refl -> Reveal xyz Refl

-- | The I law: @S K K y ~ y@.
iLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (y :: a) ->
    eqv (app (app (app s k) k) y) y
iLaw k ca y = caTrans ca (caS ca k k y) (caK ca @(app k y) y)

-- | The B law: @S (K f) g z ~ f (g z)@.
bLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) (z :: a) ->
    eqv (app (app (app s (app k f)) g) z) (app f (app g z))
bLaw k ca f g z = case caApply ca k f of
    Reveal kf Refl -> case caApply ca g z of
        Reveal gz Refl -> caTrans ca (caS ca kf g z) (caAppL ca gz (caK ca @z f))

{- | The identity morphism: the relation is the equivalence, and the
realizer is @I@.
-}
idAM ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    ApplicativeMorphism a a app eqv app eqv eqv
idAM k s ca = case apply2 ca s k k of
    Reveal i Refl ->
        MkApplicativeMorphism
            ( MkExists
                i
                ( MkAMRealizer
                    ( \_ x' y y' exy ex'y' -> case apply2 ca i y y' of
                        Reveal iyy' Refl ->
                            caTrans
                                ca
                                (caTrans ca (caAppL ca x' exy) (caAppR ca y ex'y'))
                                (caSym ca iyy' (caAppL ca y' (iLaw k ca y)))
                    )
                )
            )
            (\x _ _ exx' exy -> caTrans ca (caSym ca x exx') exy)
            (\_ _ _ eyy' exy -> caTrans ca exy eyy')
            (\x -> MkExists x (caRefl ca x))

{- | The composite of @γ@ (relation @g@) and @δ@ (relation @d@). It needs
the law record of the middle algebra, and the law record of the target
algebra with its @k@ and @s@.
See Note [Term-level application].
-}
compAM ::
    forall
        (a :: Type)
        (b :: Type)
        (c :: Type)
        {l :: Matchability}
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %l -> a %l -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %m -> b %m -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (appC :: c %n -> c %n -> c)
        (eqC :: c -> c -> Type)
        (g :: a -> b -> Type)
        (d :: b -> c -> Type).
    IsCombinatoryAlgebra b appB kB sB eqB ->
    foreach (k :: c) (s :: c) ->
    IsCombinatoryAlgebra c appC k s eqC ->
    ApplicativeMorphism a b appA eqA appB eqB g ->
    ApplicativeMorphism b c appB eqB appC eqC d ->
    ApplicativeMorphism a c appA eqA appC eqC (CompRel g d)
compAM
    caB
    k
    s
    ca
    (MkApplicativeMorphism (MkExists rg (MkAMRealizer gTr)) gA _ gTot)
    (MkApplicativeMorphism (MkExists rd (MkAMRealizer dTr)) _ dB dTot) =
        case dTot rg of
            MkExists c0 dc0 -> case caApply ca k rd of
                Reveal krd Refl -> case caApply ca rd c0 of
                    Reveal rdc0 Refl -> case apply2 ca s krd rdc0 of
                        Reveal t Refl ->
                            MkApplicativeMorphism
                                ( MkExists
                                    t
                                    ( MkAMRealizer
                                        ( \x x' z z' rxz rx'z' -> case rxz of
                                            MkCompRel y gxy dyz -> case rx'z' of
                                                MkCompRel y' gx'y' dy'z' -> case caApply caB rg y of
                                                    Reveal rgy Refl -> case caApply caB rgy y' of
                                                        Reveal mid Refl -> case caApply ca rdc0 z of
                                                            Reveal w1 Refl -> case apply2 ca rd w1 z' of
                                                                Reveal w Refl -> case apply2 ca t z z' of
                                                                    Reveal tzz' Refl ->
                                                                        MkCompRel
                                                                            mid
                                                                            (gTr x x' y y' gxy gx'y')
                                                                            ( dB
                                                                                mid
                                                                                w
                                                                                tzz'
                                                                                (caSym ca tzz' (caAppL ca z' (bLaw k ca rd rdc0 z)))
                                                                                (dTr rgy y' w1 z' (dTr rg y c0 z dc0 dyz) dy'z')
                                                                            )
                                        )
                                    )
                                )
                                ( \x x' _ exx' rxz -> case rxz of
                                    MkCompRel y gxy dyz -> MkCompRel y (gA x x' y exx' gxy) dyz
                                )
                                ( \_ z z' ezz' rxz -> case rxz of
                                    MkCompRel y gxy dyz -> MkCompRel y gxy (dB y z z' ezz' dyz)
                                )
                                ( \x -> case gTot x of
                                    MkExists y gxy -> case dTot y of
                                        MkExists z dyz -> MkExists z (MkCompRel y gxy dyz)
                                )

{- | Reflexivity of @≼@, with @s = I@. It needs the closure of the relation
under the equivalence of the target.
-}
amLeRefl ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (rel :: a -> b -> Type).
    foreach (k :: b) (s :: b) ->
    IsCombinatoryAlgebra b appB k s eqB ->
    ApplicativeMorphism a b appA eqA appB eqB rel ->
    AMLe appB rel rel
amLeRefl k s ca (MkApplicativeMorphism _ _ closeB _) = case apply2 ca s k k of
    Reveal i Refl ->
        MkExists
            i
            ( MkAMLeBy
                ( \x y rxy -> case caApply ca i y of
                    Reveal iy Refl -> closeB x y iy (caSym ca iy (iLaw k ca y)) rxy
                )
            )

{- | Transitivity of @≼@, with @s = S (K s2) s1@. It needs the closure of
the last relation under the equivalence of the target.
-}
amLeTrans ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (relG :: a -> b -> Type)
        (relD :: a -> b -> Type)
        (relE :: a -> b -> Type).
    foreach (k :: b) (s :: b) ->
    IsCombinatoryAlgebra b appB k s eqB ->
    ApplicativeMorphism a b appA eqA appB eqB relE ->
    AMLe appB relG relD ->
    AMLe appB relD relE ->
    AMLe appB relG relE
amLeTrans k s ca (MkApplicativeMorphism _ _ closeB _) (MkExists s1 (MkAMLeBy le1)) (MkExists s2 (MkAMLeBy le2)) =
    case caApply ca k s2 of
        Reveal ks2 Refl -> case apply2 ca s ks2 s1 of
            Reveal t Refl ->
                MkExists
                    t
                    ( MkAMLeBy
                        ( \x y rxy -> case caApply ca s1 y of
                            Reveal s1y Refl -> case caApply ca s2 s1y of
                                Reveal s2s1y Refl -> case caApply ca t y of
                                    Reveal ty Refl ->
                                        closeB
                                            x
                                            s2s1y
                                            ty
                                            (caSym ca ty (bLaw k ca s2 s1 y))
                                            (le2 x s1y (le1 x y rxy))
                        )
                    )

-- | Reflexivity of isomorphism.
amIsoRefl ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (rel :: a -> b -> Type).
    foreach (k :: b) (s :: b) ->
    IsCombinatoryAlgebra b appB k s eqB ->
    ApplicativeMorphism a b appA eqA appB eqB rel ->
    AMIso appB rel rel
amIsoRefl k s ca am = MkAMIso (amLeRefl k s ca am) (amLeRefl k s ca am)

-- | Symmetry of isomorphism.
amIsoSym ::
    forall (a :: Type) (b :: Type) {n :: Matchability} (appB :: b %n -> b %n -> b) (relG :: a -> b -> Type) (relD :: a -> b -> Type).
    AMIso appB relG relD ->
    AMIso appB relD relG
amIsoSym (MkAMIso le ge) = MkAMIso ge le

-- | Transitivity of isomorphism. It needs the closures of both end relations.
amIsoTrans ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (relG :: a -> b -> Type)
        (relD :: a -> b -> Type)
        (relE :: a -> b -> Type).
    foreach (k :: b) (s :: b) ->
    IsCombinatoryAlgebra b appB k s eqB ->
    ApplicativeMorphism a b appA eqA appB eqB relG ->
    ApplicativeMorphism a b appA eqA appB eqB relE ->
    AMIso appB relG relD ->
    AMIso appB relD relE ->
    AMIso appB relG relE
amIsoTrans k s ca amG amE (MkAMIso gd dg) (MkAMIso de ed) =
    MkAMIso (amLeTrans k s ca amE gd de) (amLeTrans k s ca amG ed dg)

{- | The quotient of @(a, app, eqA)@ by the coarser congruence @eqB@ is left
adjoint to the preimage relation. Both morphisms have the relation @eqB@,
and @I@ realizes both morphisms, the unit and the counit.
See Note [Adjunctions of applicative morphisms].
-}
quotientAdjunction ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (eqB :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqB ->
    (foreach (x :: a) (y :: a) -> eqA x y -> eqB x y) ->
    CombAdjunction a a app eqA app eqB eqB eqB
quotientAdjunction k s ca incl = case apply2 ca s k k of
    Reveal i Refl -> case idAM k s ca of
        MkApplicativeMorphism r closeB closeB' tot ->
            MkCombAdjunction
                ( MkApplicativeMorphism
                    r
                    (\x x' _ exx' exy -> caTrans ca (caSym ca x (incl x x' exx')) exy)
                    closeB'
                    tot
                )
                ( MkApplicativeMorphism
                    r
                    closeB
                    (\_ x x' exx' eyx -> caTrans ca eyx (incl x x' exx'))
                    tot
                )
                ( MkExists
                    i
                    ( MkAMLeBy
                        ( \x x' exx' -> case caApply ca i x' of
                            Reveal ix' Refl ->
                                MkCompRel
                                    x
                                    (caRefl ca x)
                                    (caTrans ca (incl x x' exx') (caSym ca ix' (iLaw k ca x')))
                        )
                    )
                )
                ( MkExists
                    i
                    ( MkAMLeBy
                        ( \_ z ryz -> case ryz of
                            MkCompRel _ eyx exz -> case caApply ca i z of
                                Reveal iz Refl -> caTrans ca (caTrans ca eyx exz) (caSym ca iz (iLaw k ca z))
                        )
                    )
                )
