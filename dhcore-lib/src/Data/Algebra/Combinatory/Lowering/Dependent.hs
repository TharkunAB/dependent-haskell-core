{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The @{S, K}@ algebra, its inclusion in the term model, the lowering
adjunction, the retraction of the term model onto @{S, K}@, and two no-go
lemmas for the round trip through @{S, K}@.

The @{S, K}@ algebra ('skIsCombinatoryAlgebra') has the carrier, the
application and the combinators of the term model
('Data.Algebra.Combinatory.Term.Dependent.combTermIsCombinatoryAlgebra').
Its equivalence 'SKEq' compares the lowerings ('lowerToSK'). The inclusion
('skInclusion') is an applicative morphism from the @{S, K}@ algebra to the
term model. The lowering ('skLowering') is an applicative morphism in the
other direction. It is a left adjoint of the preimage ('skPreimage').

See Note [The {S, K} algebra], Note [The inclusion of {S, K}],
Note [The lowering adjunction] and Note [The round trip through {S, K}].
-}
module Data.Algebra.Combinatory.Lowering.Dependent (
    -- * The {S, K} algebra
    SKEq (..),
    skIsCombinatoryAlgebra,

    -- * The inclusion in the term model
    SKIncl (..),
    skInclusion,

    -- * The lowering adjunction
    lowerToSKConv,
    skLoweringAdjunction,
    skLowering,
    skPreimage,

    -- * The retraction onto {S, K}
    lowerToSKFix,
    lowerToSKIdem,
    skRetraction,
    skInclusionLePreimage,

    -- * The round trip through {S, K}
    roundTripLower,
    roundTripToLower,
    combINotConvSKK,
    roundTripNotLeId,
    idNotLeRoundTrip,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Morphism.Dependent (
    AMIso (..),
    AMLe,
    AMLeBy (..),
    AMRealizer (..),
    ApplicativeMorphism (..),
    CombAdjunction (..),
    CompRel (..),
    Exists (..),
    quotientAdjunction,
 )
import Data.Combinator.Confluence.Dependent (
    CombConv (..),
    CombStep (..),
    combChurchRosser,
    combConvApp,
    combConvAppL,
    combConvAppR,
    combConvPsubst,
    combConvSym,
    combConvTrans,
    combJoinToConv,
 )
import Data.Combinator.Dependent (CombOp (..), CombTerm (..), lowerToSK (..), psubstComb (..))
import Data.Combinator.Elimination.Dependent (BasisSK, InBasis (..), MemOp (..), lowerToSKBasis, lowerToSKJoin)
import Data.Combinator.Nontrivial.Dependent (combNoStep)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Void (Void)

{- Note [The {S, K} algebra]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The @{S, K}@ algebra ('skIsCombinatoryAlgebra') has the carrier
'CombTerm', the application 'CApp' and the combinators @K@ and @S@ of the
term model ('combTermIsCombinatoryAlgebra' in
"Data.Algebra.Combinatory.Term.Dependent"). Its equivalence 'SKEq' relates
two terms when their lowerings to the @{S, K}@ basis ('lowerToSK') are
convertible. For example, 'SKEq' relates @I@ and @S K K@, because
'lowerToSK' maps @I@ to @S K K@. The two terms are not convertible
('combINotConvSKK').

The laws hold by computation. 'lowerToSK' maps @CApp x y@ to
@CApp (lowerToSK x) (lowerToSK y)@, and it does not change @CComb CK@ and
@CComb CS@. Thus each law of 'SKEq' is the law of the term model at the
lowered terms.

The carrier is all of 'CombTerm'. The record takes a type as its carrier,
with a total application on it. The terms in the @{S, K}@ basis are not a
type of their own, and a separate syntax for them would not have the
theorems on 'CombTerm'. Each class of 'SKEq' contains a term in the
@{S, K}@ basis: the lowering of each of its elements. 'lowerToSKBasis'
puts the lowering in the basis, and 'lowerToSKIdem' makes it equivalent to
the element (see Note [The lowering adjunction]).
-}

-- | @x@ and @y@ have convertible lowerings. See Note [The {S, K} algebra].
type SKEq :: CombTerm -> CombTerm -> Type
data SKEq x y where
    MkSKEq :: CombConv (lowerToSK x) (lowerToSK y) -> SKEq x y

-- | The @{S, K}@ algebra. See Note [The {S, K} algebra].
skIsCombinatoryAlgebra :: IsCombinatoryAlgebra CombTerm CApp (CComb CK) (CComb CS) SKEq
skIsCombinatoryAlgebra =
    MkIsCombinatoryAlgebra
        { caApply = \x y -> Reveal (CApp x y) Refl
        , caRefl = \_ -> MkSKEq CCRefl
        , caSym = \x (MkSKEq c) -> MkSKEq (combConvSym (lowerToSK x) c)
        , caTrans = \(MkSKEq c) (MkSKEq d) -> MkSKEq (combConvTrans c d)
        , caAppL = \x (MkSKEq c) -> MkSKEq (combConvAppL (lowerToSK x) c)
        , caAppR = \f (MkSKEq c) -> MkSKEq (combConvAppR (lowerToSK f) c)
        , caK = \x -> MkSKEq (CCFwd (lowerToSK x) CStepK CCRefl)
        , caS = \x y z ->
            MkSKEq
                ( CCFwd
                    (CApp (CApp (lowerToSK x) (lowerToSK z)) (CApp (lowerToSK y) (lowerToSK z)))
                    CStepS
                    CCRefl
                )
        }

{- Note [The inclusion of {S, K}]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The inclusion ('skInclusion') is an applicative morphism from the
@{S, K}@ algebra to the term model (see Note [Applicative morphisms up to
an equivalence] in "Data.Algebra.Combinatory.Morphism.Dependent"). Its
relation 'SKIncl' relates @x@ to each term that is convertible to
@lowerToSK x@.

  * Realizer: @I@. The term @I c c'@ steps to @c c'@. This term is
    convertible to @lowerToSK x (lowerToSK x')@, which is
    @lowerToSK (x x')@.
  * Closure under 'SKEq' and under 'CombConv': transitivity and symmetry
    of 'CombConv'.
  * Totality: @x@ is related to @lowerToSK x@.
-}

-- | @c@ is convertible to the lowering of @x@. See Note [The inclusion of {S, K}].
type SKIncl :: CombTerm -> CombTerm -> Type
data SKIncl x c where
    MkSKIncl :: CombConv c (lowerToSK x) -> SKIncl x c

-- | The inclusion of the @{S, K}@ algebra in the term model. See Note [The inclusion of {S, K}].
skInclusion :: ApplicativeMorphism CombTerm CombTerm CApp SKEq CApp CombConv SKIncl
skInclusion =
    MkApplicativeMorphism
        ( MkExists
            (CComb CI)
            ( MkAMRealizer
                ( \x _ c c' (MkSKIncl e) (MkSKIncl e') ->
                    MkSKIncl (CCFwd (CApp c c') (CAppL CStepI) (combConvApp (lowerToSK x) c' e e'))
                )
            )
        )
        (\_ _ _ (MkSKEq exx') (MkSKIncl e) -> MkSKIncl (combConvTrans e exx'))
        (\_ c _ ecc' (MkSKIncl e) -> MkSKIncl (combConvTrans (combConvSym c ecc') e))
        (\x -> MkExists (lowerToSK x) (MkSKIncl CCRefl))

{- Note [The lowering adjunction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'lowerToSKConv' maps convertible terms to terms with convertible
lowerings: each step becomes a joinable pair in @{S, K}@
('lowerToSKJoin'). So 'CombConv' is contained in 'SKEq', and the
@{S, K}@ algebra is a quotient of the term model by a coarser congruence.
Note [Adjunctions of applicative morphisms] in
"Data.Algebra.Combinatory.Morphism.Dependent" states the general fact, and
'quotientAdjunction' proves it. 'skLoweringAdjunction' applies it:

  * the lowering 'skLowering' relates a term @a@ to each @y@ with
    @SKEq a y@;
  * the preimage 'skPreimage' relates @x@ in @{S, K}@ to each term @a@
    with @SKEq x a@;
  * the lowering is a left adjoint of the preimage. @S K K@ realizes both
    morphisms, and it witnesses the unit and the counit.

The fixing lemma 'lowerToSKFix' says that the lowering does not change a
term in the @{S, K}@ basis. Together with 'lowerToSKBasis' it gives
idempotence ('lowerToSKIdem'). Idempotence gives two more facts:

  * 'skRetraction': the round trip from @{S, K}@ through the term model
    (the inclusion, then the lowering) is isomorphic to the identity of
    @{S, K}@. @I@ witnesses both directions. So @{S, K}@ is a retract of
    the term model.
  * 'skInclusionLePreimage': the inclusion is below the preimage, with the
    witness @I@. The inclusion is not a right adjoint of the lowering,
    because the unit of that adjunction fails ('idNotLeRoundTrip').
-}

-- | Lowering maps convertible terms to terms with convertible lowerings. See Note [The lowering adjunction].
lowerToSKConv :: foreach (a :: CombTerm) -> CombConv a b -> CombConv (lowerToSK a) (lowerToSK b)
lowerToSKConv _ CCRefl = CCRefl
lowerToSKConv a (CCFwd y st rest) =
    combConvTrans
        (combJoinToConv (lowerToSK a) (lowerToSK y) (lowerToSKJoin a (StarStep st StarRefl)))
        (lowerToSKConv y rest)
lowerToSKConv a (CCBwd y st rest) =
    combConvTrans
        (combConvSym (lowerToSK y) (combJoinToConv (lowerToSK y) (lowerToSK a) (lowerToSKJoin y (StarStep st StarRefl))))
        (lowerToSKConv y rest)

-- | The lowering is a left adjoint of the preimage. See Note [The lowering adjunction].
skLoweringAdjunction :: CombAdjunction CombTerm CombTerm CApp CombConv CApp SKEq SKEq SKEq
skLoweringAdjunction = quotientAdjunction (CComb CK) (CComb CS) skIsCombinatoryAlgebra (\x _ e -> MkSKEq (lowerToSKConv x e))

-- | The lowering from the term model to the @{S, K}@ algebra. See Note [The lowering adjunction].
skLowering :: ApplicativeMorphism CombTerm CombTerm CApp CombConv CApp SKEq SKEq
skLowering = case skLoweringAdjunction of
    MkCombAdjunction g _ _ _ -> g

-- | The preimage from the @{S, K}@ algebra to the term model. See Note [The lowering adjunction].
skPreimage :: ApplicativeMorphism CombTerm CombTerm CApp SKEq CApp CombConv SKEq
skPreimage = case skLoweringAdjunction of
    MkCombAdjunction _ d _ _ -> d

-- | Congruence of 'CApp' for equal terms.
appCong :: f :~: f' -> a :~: a' -> CApp f a :~: CApp f' a'
appCong Refl Refl = Refl

-- | Equal terms are convertible.
eqToConv :: a :~: b -> CombConv a b
eqToConv Refl = CCRefl

-- | Lowering does not change a term in the @{S, K}@ basis. See Note [The lowering adjunction].
lowerToSKFix :: InBasis BasisSK t -> lowerToSK t :~: t
lowerToSKFix IBVar = Refl
lowerToSKFix IBProbe = Refl
lowerToSKFix (IBComb MemHere) = Refl
lowerToSKFix (IBComb (MemThere MemHere)) = Refl
lowerToSKFix (IBComb (MemThere (MemThere m))) = case m of {}
lowerToSKFix (IBApp bf ba) = appCong (lowerToSKFix bf) (lowerToSKFix ba)

-- | Lowering is idempotent. See Note [The lowering adjunction].
lowerToSKIdem :: foreach (x :: CombTerm) -> lowerToSK (lowerToSK x) :~: lowerToSK x
lowerToSKIdem x = lowerToSKFix (lowerToSKBasis x)

-- | A term and its lowering are equivalent in @{S, K}@.
skLowerEq :: foreach (x :: CombTerm) -> SKEq (lowerToSK x) x
skLowerEq x = MkSKEq (eqToConv (lowerToSKIdem x))

-- | @I y@ is equivalent to @y@ in @{S, K}@: @S K K y@ steps to @y@ in two steps.
skIdLaw :: foreach (y :: CombTerm) -> SKEq y (CApp (CComb CI) y)
skIdLaw y =
    MkSKEq
        ( combConvSym
            (CApp (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)) (lowerToSK y))
            ( CCFwd
                (CApp (CApp (CComb CK) (lowerToSK y)) (CApp (CComb CK) (lowerToSK y)))
                CStepS
                (CCFwd (lowerToSK y) CStepK CCRefl)
            )
        )

-- | A term in the inclusion of @x@ is equivalent to @x@ in @{S, K}@.
inclSKEq :: foreach (x :: CombTerm) (c :: CombTerm) -> SKIncl x c -> SKEq c x
inclSKEq x c (MkSKIncl e) = caTrans skIsCombinatoryAlgebra (MkSKEq (lowerToSKConv c e)) (skLowerEq x)

-- | The round trip from @{S, K}@ through the term model is isomorphic to the identity. See Note [The lowering adjunction].
skRetraction :: AMIso CApp (CompRel SKIncl SKEq) SKEq
skRetraction =
    MkAMIso
        ( MkExists
            (CComb CI)
            ( MkAMLeBy
                ( \x y (MkCompRel c inc ecy) ->
                    caTrans
                        skIsCombinatoryAlgebra
                        (caTrans skIsCombinatoryAlgebra (caSym skIsCombinatoryAlgebra c (inclSKEq x c inc)) ecy)
                        (skIdLaw y)
                )
            )
        )
        ( MkExists
            (CComb CI)
            ( MkAMLeBy
                ( \x y exy ->
                    MkCompRel
                        (lowerToSK x)
                        (MkSKIncl CCRefl)
                        (caTrans skIsCombinatoryAlgebra (skLowerEq x) (caTrans skIsCombinatoryAlgebra exy (skIdLaw y)))
                )
            )
        )

-- | The inclusion is below the preimage. See Note [The lowering adjunction].
skInclusionLePreimage :: AMLe CApp SKIncl SKEq
skInclusionLePreimage =
    MkExists
        (CComb CI)
        ( MkAMLeBy
            ( \x c inc ->
                caTrans skIsCombinatoryAlgebra (caSym skIsCombinatoryAlgebra c (inclSKEq x c inc)) (skIdLaw c)
            )
        )

{- Note [The round trip through {S, K}]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lowering ('skLowering') is the applicative morphism from the term
model to the @{S, K}@ algebra with the relation 'SKEq'. See
Note [The lowering adjunction]. The round trip (the lowering, then the
inclusion) has the relation @CompRel SKEq SKIncl@. It relates @a@ to @c@
exactly when @c@ is convertible to @lowerToSK a@ ('roundTripLower',
'roundTripToLower'). The two lemmas below use only this relation.

The round trip and the identity of the term model are not comparable in
the preorder of Note [Applicative morphisms up to an equivalence]:

  * 'roundTripNotLeId': the round trip is not below the identity. @I@ and
    @S K K@ both lower to @S K K@. A witness @s@ thus gives
    @I ~ s (S K K)@ and @S K K ~ s (S K K)@, so @I ~ S K K@.
  * 'idNotLeRoundTrip': the identity is not below the round trip. A
    witness @s@ gives @s a ~ lowerToSK a@ for each @a@. At the variable
    @CVar 0@ this is @s (CVar 0) ~ CVar 0@, and at @I@ it is
    @s I ~ S K K@. Put @I@ in place of the variable in both
    ('combConvPsubst'). The witness can contain the variable, so the
    substitution changes it to @s'@. This gives @s' I ~ I@ and
    @s' I ~ S K K@, so @I ~ S K K@. This proof uses the open terms of the
    carrier. A carrier of closed terms needs another argument.

'combINotConvSKK' refutes @I ~ S K K@. Church-Rosser ('combChurchRosser')
gives a common reduct. Both terms are normal forms, so the common reduct
is equal to each of them. But they are different terms.

So the lowering and the inclusion are an adjunction in neither order, and
they are not an equivalence (see Note [Adjunctions of applicative
morphisms] in "Data.Algebra.Combinatory.Morphism.Dependent").
-}

-- | The round trip relates each term to its lowering, through the term itself.
roundTripLower :: foreach (x :: CombTerm) -> CompRel SKEq SKIncl x (lowerToSK x)
roundTripLower x = MkCompRel x (MkSKEq CCRefl) (MkSKIncl CCRefl)

-- | Each term that the round trip relates to @x@ is convertible to the lowering of @x@.
roundTripToLower :: foreach (x :: CombTerm) -> CompRel SKEq SKIncl x c -> CombConv c (lowerToSK x)
roundTripToLower x (MkCompRel _ (MkSKEq ex) (MkSKIncl ec)) = combConvTrans ec (combConvSym (lowerToSK x) ex)

-- | @S K@ does not step.
skNoStep :: CombStep (CApp (CComb CS) (CComb CK)) y -> Void
skNoStep st = case st of
    CAppL st' -> combNoStep st'
    CAppR st' -> combNoStep st'

-- | @S K K@ does not step.
skkNoStep :: CombStep (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)) y -> Void
skkNoStep st = case st of
    CAppL st' -> skNoStep st'
    CAppR st' -> combNoStep st'

-- | @I@ is not convertible to @S K K@. See Note [The round trip through {S, K}].
combINotConvSKK :: CombConv (CComb CI) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)) -> Void
combINotConvSKK conv = case combChurchRosser conv of
    MkJoin (StarStep st _) _ -> combNoStep st
    MkJoin StarRefl (StarStep st _) -> skkNoStep st

-- | The round trip through @{S, K}@ is not below the identity. See Note [The round trip through {S, K}].
roundTripNotLeId :: AMLe CApp (CompRel SKEq SKIncl) CombConv -> Void
roundTripNotLeId (MkExists _ (MkAMLeBy le)) =
    combINotConvSKK
        ( combConvTrans
            (le (CComb CI) (lowerToSK (CComb CI)) (roundTripLower (CComb CI)))
            ( combConvSym
                (CApp (CApp (CComb CS) (CComb CK)) (CComb CK))
                ( le
                    (CApp (CApp (CComb CS) (CComb CK)) (CComb CK))
                    (lowerToSK (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
                    (roundTripLower (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
                )
            )
        )

-- | The identity is not below the round trip through @{S, K}@. See Note [The round trip through {S, K}].
idNotLeRoundTrip :: AMLe CApp CombConv (CompRel SKEq SKIncl) -> Void
idNotLeRoundTrip (MkExists s (MkAMLeBy le)) =
    combINotConvSKK
        ( combConvTrans
            ( combConvSym
                (CApp (psubstComb [CComb CI] s) (CComb CI))
                (combConvPsubst [CComb CI] (roundTripToLower (CVar Zero) (le (CVar Zero) (CVar Zero) CCRefl)))
            )
            (combConvPsubst [CComb CI] (roundTripToLower (CComb CI) (le (CComb CI) (CComb CI) CCRefl)))
        )
