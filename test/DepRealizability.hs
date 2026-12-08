{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for Slice 13c (realizability over the
kernel's combinators):

  * 13c-1: the term model 'combTermIsCombinatoryAlgebra'
    ("DHCore.Dep.Comb.Algebra"). The generic lemma 'skkIdentity' derives
    @S K K x ~ x@ from the record fields alone. The test applies it to the
    term model and reads the conversion back as a reduction to a probe.
  * 13c-2: realizers of System T types ("DHCore.Dep.Comb.Realizability").
-}
module DepRealizability (
    realizabilityTests,
    skkIdentity,
    kZeroRealizesNat,
) where

import DHCore.Dep.Comb.Algebra (IsCombinatoryAlgebra (..), combTermIsCombinatoryAlgebra)
import DHCore.Dep.Comb.Confluence (CombConv (..), CombStep (..), CombStepsTo, combConvToProbe)
import DHCore.Dep.Comb.Realizability (NatReal (..), Realizes, realizesConv)
import DHCore.Dep.Comb.Syntax (CombOp (..), CombTerm (..))
import DHCore.Dep.Hilbert.BetaSyntax (TTy (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality.Dependent (Matchability)
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Derive the identity law @S K K x ~ x@ from the fields of any combinatory algebra.
skkIdentity ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) ->
    eqv (app (app (app s k) k) x) x
skkIdentity k ca x = caTrans ca (caS ca k k x) (caK ca @(app k x) x)

-- | @K K p0@ realizes 'TNat' over Scott numerals (@K@, @J@): it converts to the numeral @K@.
kZeroRealizesNat :: Realizes (CComb CK) (CComb CJ) TNat (CApp (CApp (CComb CK) (CComb CK)) (CProbe Zero))
kZeroRealizesNat =
    realizesConv
        @(CComb CK)
        @(CComb CJ)
        TNat
        (CApp (CApp (CComb CK) (CComb CK)) (CProbe Zero))
        (CCFwd (CComb CK) CStepK CCRefl)
        (MkNatReal Zero CCRefl)

-- | Number of steps in a combinator reduction path.
stepsLen :: CombStepsTo a b -> Nat
stepsLen StarRefl = Zero
stepsLen (StarStep _ rest) = Succ (stepsLen rest)

-- | In the term model, @S K K p0@ reduces to the probe @p0@ in two steps (S, then K).
testSkkTermModel :: Bool
testSkkTermModel =
    stepsLen (combConvToProbe (skkIdentity (CComb CK) combTermIsCombinatoryAlgebra (CProbe Zero)))
        == Succ (Succ Zero)

-- | All Slice 13c realizability tests.
realizabilityTests :: List (Tuple2 String Bool)
realizabilityTests =
    [ ("13c-1 term model: S K K p0 converts to p0 through the generic combinatory-algebra laws", testSkkTermModel)
    ]
