{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Tests for Slice 14b: the applicative morphisms of
"Data.Algebra.Combinatory.Morphism.Dependent" (dhcore-lib) at the term
model 'combTermIsCombinatoryAlgebra', and the @{S, K}@ algebra, the
lowering adjunction and the retraction of
"Data.Algebra.Combinatory.Lowering.Dependent", and the Iota algebra of
"Data.Algebra.Combinatory.Iota.Dependent".

The tests instantiate the generic definitions at 'CombTerm' and compare the
realizers with the terms in Note [Applicative morphisms up to an
equivalence]. No kernel module imports the library modules, so the gate
compiles them through this module.
-}
module DepCombMorphism (combMorphismTests) where

import DHCore.Dep.Comb.Algebra (combTermIsCombinatoryAlgebra)
import DHCore.Dep.Comb.Confluence (CombConv)
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (..))
import Data.Algebra.Combinatory.Iota.Dependent (SKIota, iotaIsCombinatoryAlgebra, skToIotaMorphism)
import Data.Algebra.Combinatory.Lowering.Dependent (
    SKEq,
    SKIncl,
    combINotConvSKK,
    idNotLeRoundTrip,
    lowerToSKIdem,
    roundTripNotLeId,
    skInclusion,
    skInclusionLePreimage,
    skIsCombinatoryAlgebra,
    skLowering,
    skLoweringAdjunction,
    skRetraction,
 )
import Data.Algebra.Combinatory.Morphism.Dependent (
    AMIso (..),
    AMLe,
    ApplicativeMorphism (..),
    CombAdjunction (..),
    CompRel,
    Exists (..),
    amIsoRefl,
    amIsoSym,
    amIsoTrans,
    amLeRefl,
    amLeTrans,
    compAM,
    idAM,
    quotientAdjunction,
 )
import Data.Combinator.Iota.Dependent (IotaTerm (..), iotaOp (..))
import Data.Combinator.Iota.Properties.Dependent (IotaStep)
import Data.Kind (Type)
import Data.Relation.Rewriting.Dependent (Conv)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | The identity morphism of the term model.
idComb :: ApplicativeMorphism CombTerm CombTerm CApp CombConv CApp CombConv CombConv
idComb = idAM (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

-- | The composite of the identity morphism with itself.
idIdComb :: ApplicativeMorphism CombTerm CombTerm CApp CombConv CApp CombConv (CompRel CombConv CombConv)
idIdComb = compAM combTermIsCombinatoryAlgebra (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra idComb idComb

-- | Reflexivity of the preorder at the identity morphism.
leReflComb :: AMLe CApp CombConv CombConv
leReflComb = amLeRefl (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra idComb

-- | Transitivity of the preorder, from two reflexivity witnesses.
leTransComb :: AMLe CApp CombConv CombConv
leTransComb = amLeTrans (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra idComb leReflComb leReflComb

-- | Reflexivity of isomorphism at the identity morphism.
isoReflComb :: AMIso CApp CombConv CombConv
isoReflComb = amIsoRefl (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra idComb

-- | Transitivity of isomorphism, from reflexivity and its symmetric form.
isoTransComb :: AMIso CApp CombConv CombConv
isoTransComb = amIsoTrans (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra idComb idComb isoReflComb (amIsoSym isoReflComb)

-- | The quotient adjunction of the term model by its own equivalence.
quotientComb :: CombAdjunction CombTerm CombTerm CApp CombConv CApp CombConv CombConv CombConv
quotientComb = quotientAdjunction (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra (\_ _ e -> e)

-- | The identity morphism of the @{S, K}@ algebra.
idSK :: ApplicativeMorphism CombTerm CombTerm CApp SKEq CApp SKEq SKEq
idSK = idAM (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | The realizer of a morphism between two algebras on 'CombTerm'.
morphRealizer ::
    forall (eqA :: CombTerm -> CombTerm -> Type) (eqB :: CombTerm -> CombTerm -> Type) (rel :: CombTerm -> CombTerm -> Type).
    ApplicativeMorphism CombTerm CombTerm CApp eqA CApp eqB rel ->
    CombTerm
morphRealizer (MkApplicativeMorphism (MkExists r _) _ _ _) = r

-- | The term that the totality of 'skInclusion' gives for @x@: the lowering of @x@.
inclusionImage :: CombTerm -> CombTerm
inclusionImage x = case skInclusion of
    MkApplicativeMorphism _ _ _ tot -> case tot x of
        MkExists c _ -> c

-- | The witness of @≼@.
leWitness :: forall (relG :: CombTerm -> CombTerm -> Type) (relD :: CombTerm -> CombTerm -> Type). AMLe CApp relG relD -> CombTerm
leWitness (MkExists s _) = s

-- | The combinators @S@, @K@ and @I = S K K@.
cS, cK, cI :: CombTerm
cS = CComb CS
cK = CComb CK
cI = CApp (CApp cS cK) cK

-- | @S (K f) g@, the realizer of a composite.
sKComp :: CombTerm -> CombTerm -> CombTerm
sKComp f g = CApp (CApp cS (CApp cK f)) g

-- | The 14b tests.
combMorphismTests :: List (Tuple2 String Bool)
combMorphismTests =
    [ ("14b identity morphism of the term model: the realizer is I = S K K", morphRealizer idComb == cI)
    , ("14b composite of two identity morphisms: the realizer is S (K I) (I I)", morphRealizer idIdComb == sKComp cI (CApp cI cI))
    , ("14b preorder: I witnesses reflexivity, and S (K I) I witnesses transitivity", leWitness leReflComb == cI && leWitness leTransComb == sKComp cI cI)
    , ("14b isomorphism: transitivity of two isomorphisms has the witness S (K I) I", case isoTransComb of MkAMIso le _ -> leWitness le == sKComp cI cI)
    , ("14b quotient adjunction of the term model: I realizes both morphisms, the unit and the counit", testQuotient)
    , ("14b {S, K} algebra: the identity morphism has the realizer I = S K K", morphRealizer idSK == cI)
    , ("14b inclusion of {S, K}: the realizer is the combinator I", morphRealizer skInclusion == CComb CI)
    , ("14b round trip through {S, K}: I and S K K both have the image S K K; both no-go lemmas compile", testRoundTrip)
    , ("14b lowering adjunction: S K K realizes the lowering and the preimage, and witnesses the unit and the counit", testLoweringAdjunction)
    , ("14b retraction onto {S, K}: the combinator I witnesses both directions and the inclusion below the preimage", testRetraction)
    , ("14b round-trip composites: S (K (S K K)) (S K K I) through the term model, S (K I) (I (S K K)) through {S, K}", testComposites)
    , ("14b fixing lemma: the proof that lowering is idempotent runs at B", case lowerToSKIdem (CComb CB) of Refl -> True)
    , ("14b Iota algebra: the identity morphism has the realizer S K K in pure Iota", testIotaIdentity)
    , ("14b compilation of {S, K} to Iota: the realizer is iota iota, and the image of I is S K K in pure Iota", testSKToIota)
    , ("14b composite of the lowering and the compilation to Iota: the realizer is S (K (iota iota)) (iota iota (S K K))", testMhsToIota)
    ]

-- | The realizers of 'quotientComb' are all @I@.
testQuotient :: Bool
testQuotient = case quotientComb of
    MkCombAdjunction g d unit counit ->
        morphRealizer g == cI && morphRealizer d == cI && leWitness unit == cI && leWitness counit == cI

{- | The run checks the witness of 'roundTripNotLeId': the inclusion maps
@I@ and @S K K@ to the same term @S K K@. The no-go lemmas return 'Void',
so the test only names them at their types.
-}
testRoundTrip :: Bool
testRoundTrip =
    let _notConv :: CombConv (CComb CI) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)) -> Void
        _notConv = combINotConvSKK
        _notLe :: AMLe CApp (CompRel SKEq SKIncl) CombConv -> Void
        _notLe = roundTripNotLeId
        _notGe :: AMLe CApp CombConv (CompRel SKEq SKIncl) -> Void
        _notGe = idNotLeRoundTrip
     in inclusionImage (CComb CI) == cI && inclusionImage cI == cI

-- | The realizers of 'skLoweringAdjunction' are all @S K K@.
testLoweringAdjunction :: Bool
testLoweringAdjunction = case skLoweringAdjunction of
    MkCombAdjunction g d unit counit ->
        morphRealizer g == cI && morphRealizer d == cI && leWitness unit == cI && leWitness counit == cI

-- | The witnesses of 'skRetraction' and 'skInclusionLePreimage' are the combinator @I@.
testRetraction :: Bool
testRetraction = case skRetraction of
    MkAMIso le ge -> leWitness le == CComb CI && leWitness ge == CComb CI && leWitness skInclusionLePreimage == CComb CI

{- | The two round trips as composites ('compAM'). Their types show that
'skRetraction' and the no-go lemmas use the relations of the composites.
The realizer of a composite is @S (K rd) (rd c0)@, with @rd@ the realizer
of the second morphism and @c0@ its image of the realizer of the first.
-}
testComposites :: Bool
testComposites = morphRealizer skRoundTrip == sKComp cI (CApp cI (CComb CI)) && morphRealizer mhsRoundTrip == sKComp (CComb CI) (CApp (CComb CI) cI)
  where
    skRoundTrip :: ApplicativeMorphism CombTerm CombTerm CApp SKEq CApp SKEq (CompRel SKIncl SKEq)
    skRoundTrip = compAM combTermIsCombinatoryAlgebra (CComb CK) (CComb CS) skIsCombinatoryAlgebra skInclusion skLowering
    mhsRoundTrip :: ApplicativeMorphism CombTerm CombTerm CApp CombConv CApp CombConv (CompRel SKEq SKIncl)
    mhsRoundTrip = compAM skIsCombinatoryAlgebra (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra skLowering skInclusion

-- | @S K K@ in pure Iota.
iotaSKK :: IotaTerm
iotaSKK = IApp (IApp (iotaOp CS) (iotaOp CK)) (iotaOp CK)

-- | The identity morphism of 'iotaIsCombinatoryAlgebra' has the realizer @S K K@.
testIotaIdentity :: Bool
testIotaIdentity = case idAM (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra of
    MkApplicativeMorphism (MkExists r _) _ _ _ -> r == iotaSKK

-- | 'skToIotaMorphism' has the realizer @iotaOp CI@, and its totality maps @I@ to @S K K@ in pure Iota.
testSKToIota :: Bool
testSKToIota = case skToIotaMorphism of
    MkApplicativeMorphism (MkExists r _) _ _ tot -> r == iotaOp CI && (case tot (CComb CI) of MkExists i _ -> i == iotaSKK)

{- | The composite of 'skLowering' and 'skToIotaMorphism' ('compAM'). Its
realizer is @S (K rd) (rd c0)@ in Iota, with @rd = iotaOp CI@ and @c0@ the
compiled form of the lowering realizer @S K K@.
-}
testMhsToIota :: Bool
testMhsToIota = case mhsToIota of
    MkApplicativeMorphism (MkExists r _) _ _ _ ->
        r == IApp (IApp (iotaOp CS) (IApp (iotaOp CK) (iotaOp CI))) (IApp (iotaOp CI) iotaSKK)
  where
    mhsToIota :: ApplicativeMorphism CombTerm IotaTerm CApp CombConv IApp (Conv IotaStep) (CompRel SKEq SKIota)
    mhsToIota = compAM skIsCombinatoryAlgebra (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra skLowering skToIotaMorphism
