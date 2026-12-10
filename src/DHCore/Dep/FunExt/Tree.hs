{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Reconstruction of a finite constructor tree from its observations.
module DHCore.Dep.FunExt.Tree (
    ConstructorTree (..),
    reachesObservedTree,
) where

import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..))
import DHCore.Dep.Par (ParNomStar, StarArgsNom, parsNomStarCon, starArgsNomToPars)
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All (..), All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import GHC.List (List)

{- | A term made only of constructors, whose tree fits within the given depth.
A nullary constructor fits at any positive depth. Each field must
fit within the preceding depth.
-}
type ConstructorTree :: Nat -> U -> Type
data ConstructorTree depth tree where
    TreeCon ::
        foreach (d :: Nat) (i :: Nat) (fields :: List U) ->
        All (ConstructorTree depth) fields ->
        ConstructorTree (Succ depth) (UCon d i fields)

-- | A term that agrees with a whole finite tree reduces to that exact tree.
reachesObservedTree ::
    ConstructorTree depth tree ->
    ConstructorObservation sig depth tree u ->
    ParNomStar sig u tree
reachesObservedTree (TreeCon d i fields childTrees) (ObserveSucc forward _) =
    case forward d i fields StarRefl of
        MatchConstructor observedFields trace matches ->
            starTrans trace (parsNomStarCon (starArgsNomToPars observedFields (reachFields childTrees matches)))

-- | Reconstruct the tree in each field of the matched constructor.
reachFields ::
    All (ConstructorTree depth) trees ->
    All2 (ConstructorObservation sig depth) trees fields ->
    StarArgsNom sig fields trees
reachFields AllNil ANil2 = ANil2
reachFields (AllCons tree trees) (ACons2 match matches) =
    ACons2 (reachesObservedTree tree match) (reachFields trees matches)
