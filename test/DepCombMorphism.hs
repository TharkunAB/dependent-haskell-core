{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Tests for Slice 14b: the applicative morphisms of
"Data.Algebra.Combinatory.Morphism.Dependent" (dhcore-lib) at the term
model 'combTermIsCombinatoryAlgebra'.

The tests instantiate the generic definitions at 'CombTerm' and compare the
realizers with the terms in Note [Applicative morphisms up to an
equivalence]. No kernel module imports the library module, so the gate
compiles it through this module.
-}
module DepCombMorphism (combMorphismTests) where

import DHCore.Dep.Comb.Algebra (combTermIsCombinatoryAlgebra)
import DHCore.Dep.Comb.Confluence (CombConv)
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (..))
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
import Data.Kind (Type)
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

-- | The realizer of a morphism of the term model.
morphRealizer :: forall (rel :: CombTerm -> CombTerm -> Type). ApplicativeMorphism CombTerm CombTerm CApp CombConv CApp CombConv rel -> CombTerm
morphRealizer (MkApplicativeMorphism (MkExists r _) _ _ _) = r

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
    ]

-- | The realizers of 'quotientComb' are all @I@.
testQuotient :: Bool
testQuotient = case quotientComb of
    MkCombAdjunction g d unit counit ->
        morphRealizer g == cI && morphRealizer d == cI && leWitness unit == cI && leWitness counit == cI
