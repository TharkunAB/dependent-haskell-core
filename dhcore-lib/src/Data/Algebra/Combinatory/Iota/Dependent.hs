{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The Barker Iota calculus as a combinatory algebra up to convertibility
('iotaIsCombinatoryAlgebra'), and the compilation of the @{S, K}@ algebra
to Iota as an applicative morphism ('skToIotaMorphism').

See Note [The Iota algebra] and Note [The compilation of {S, K} to Iota].
-}
module Data.Algebra.Combinatory.Iota.Dependent (
    -- * The Iota algebra
    iotaConvAppL,
    iotaConvAppR,
    iotaIsCombinatoryAlgebra,

    -- * The compilation of {S, K} to Iota
    SKIota (..),
    skConvToIota,
    skToIotaMorphism,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq (..))
import Data.Algebra.Combinatory.Morphism.Dependent (AMRealizer (..), ApplicativeMorphism (..), Exists (..))
import Data.Combinator.Confluence.Dependent (CombConv, combChurchRosser)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..), lowerToSK (..))
import Data.Combinator.Elimination.Dependent (lowerToSKBasis)
import Data.Combinator.Iota.Dependent (IotaTerm (..), iotaOp (..), skToIota (..))
import Data.Combinator.Iota.Properties.Dependent (IotaStep (..), iotaIRed, iotaKRed, iotaSRed, iotaStepsAppL, skStepsToIota)
import Data.Kind (Type)
import Data.Relation.Rewriting.Dependent (Conv (..), Join (..), convSym, convTrans, joinToConv, starToConv)
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

{- Note [The Iota algebra]
~~~~~~~~~~~~~~~~~~~~~~~~~~
The carrier is 'IotaTerm', the application is 'IApp', and the equivalence
is convertibility under 'IotaStep' ('Conv' of dependent-math). @K@ and @S@
are the Iota trees @iotaOp CK@ and @iotaOp CS@, which contain only
'IIota'. They reduce to the constants 'IK' and 'IS' ('iotaKRed',
'iotaSRed'). Then the rules 'IStepK' and 'IStepS' give the K and S laws for
all arguments. 'Conv' is symmetric and transitive by its construction, so
the laws need no confluence. 'iotaConvAppL' and 'iotaConvAppR' put each
step of a conversion under 'IApp'.

The carrier also contains the constants 'IK', 'IS' and 'II', because a
reduction of an Iota tree goes through them. The compiled terms
('skToIota') do not contain them.
-}

-- | Convertibility under 'IotaStep' is a congruence on the left of 'IApp'.
iotaConvAppL :: Conv IotaStep f f' -> Conv IotaStep (IApp f a) (IApp f' a)
iotaConvAppL ConvRefl = ConvRefl
iotaConvAppL (ConvFwd st rest) = ConvFwd (IAppL st) (iotaConvAppL rest)
iotaConvAppL (ConvBwd st rest) = ConvBwd (IAppL st) (iotaConvAppL rest)

-- | Convertibility under 'IotaStep' is a congruence on the right of 'IApp'.
iotaConvAppR :: Conv IotaStep a a' -> Conv IotaStep (IApp f a) (IApp f a')
iotaConvAppR ConvRefl = ConvRefl
iotaConvAppR (ConvFwd st rest) = ConvFwd (IAppR st) (iotaConvAppR rest)
iotaConvAppR (ConvBwd st rest) = ConvBwd (IAppR st) (iotaConvAppR rest)

-- | The Iota algebra. See Note [The Iota algebra].
iotaIsCombinatoryAlgebra :: IsCombinatoryAlgebra IotaTerm IApp (iotaOp CK) (iotaOp CS) (Conv IotaStep)
iotaIsCombinatoryAlgebra =
    MkIsCombinatoryAlgebra
        { caApply = \x y -> Reveal (IApp x y) Refl
        , caRefl = \_ -> ConvRefl
        , caSym = \_ c -> convSym c
        , caTrans = convTrans
        , caAppL = \_ c -> iotaConvAppL c
        , caAppR = \_ c -> iotaConvAppR c
        , caK = \_ -> convTrans (starToConv (iotaStepsAppL (iotaStepsAppL iotaKRed))) (ConvFwd IStepK ConvRefl)
        , caS = \_ _ _ ->
            convTrans (starToConv (iotaStepsAppL (iotaStepsAppL (iotaStepsAppL iotaSRed)))) (ConvFwd IStepS ConvRefl)
        }

{- Note [The compilation of {S, K} to Iota]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The compilation ('skToIotaMorphism') is an applicative morphism from the
@{S, K}@ algebra ("Data.Algebra.Combinatory.Lowering.Dependent") to the
Iota algebra. Its relation 'SKIota' relates @x@ to each Iota term that is
convertible to @skToIota (lowerToSK x)@:

  * Realizer: @iotaOp CI@, that is @ι ι@. The term @ι ι i i'@ reduces to
    @i i'@ ('iotaIRed'). This term is convertible to
    @IApp (skToIota (lowerToSK x)) (skToIota (lowerToSK x'))@, which is
    the compiled lowering of @x x'@.
  * Closure under 'SKEq' ('skConvToIota'): the lowerings of @x@ and @x'@
    are convertible, so Church-Rosser ('combChurchRosser') gives a common
    reduct. Both lowerings are in the @{S, K}@ basis ('lowerToSKBasis'),
    so each reduction compiles to an Iota reduction ('skStepsToIota').
  * Closure under 'Conv': transitivity and symmetry.
  * Totality: @x@ is related to @skToIota (lowerToSK x)@.

'skToIota' maps a variable ('CVar') to @ι ι@. The simulation
'skStepsToIota' holds for open terms all the same, because the
reduction rules do not inspect a variable.
-}

-- | The compiled lowering of @x@ is convertible to the Iota term. See Note [The compilation of {S, K} to Iota].
type SKIota :: CombTerm -> IotaTerm -> Type
data SKIota x i where
    MkSKIota :: Conv IotaStep i (skToIota (lowerToSK x)) -> SKIota x i

-- | Terms with convertible lowerings compile to convertible Iota terms. See Note [The compilation of {S, K} to Iota].
skConvToIota ::
    foreach (x :: CombTerm) (x' :: CombTerm) ->
    CombConv (lowerToSK x) (lowerToSK x') ->
    Conv IotaStep (skToIota (lowerToSK x)) (skToIota (lowerToSK x'))
skConvToIota x x' c = case combChurchRosser c of
    MkJoin s s' -> joinToConv (MkJoin (skStepsToIota (lowerToSKBasis x) s) (skStepsToIota (lowerToSKBasis x') s'))

-- | The compilation of the @{S, K}@ algebra to Iota. See Note [The compilation of {S, K} to Iota].
skToIotaMorphism :: ApplicativeMorphism CombTerm IotaTerm CApp SKEq IApp (Conv IotaStep) SKIota
skToIotaMorphism =
    MkApplicativeMorphism
        ( MkExists
            (iotaOp CI)
            ( MkAMRealizer
                ( \_ _ _ _ (MkSKIota e) (MkSKIota e') ->
                    MkSKIota (convTrans (starToConv (iotaStepsAppL iotaIRed)) (convTrans (iotaConvAppL e) (iotaConvAppR e')))
                )
            )
        )
        (\x x' _ (MkSKEq exx') (MkSKIota e) -> MkSKIota (convTrans e (skConvToIota x x' exx')))
        (\_ _ _ eii' (MkSKIota e) -> MkSKIota (convTrans (convSym eii') e))
        (\x -> MkExists (skToIota (lowerToSK x)) (MkSKIota ConvRefl))
