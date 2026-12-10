{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Reconstruction of a finite constructor tree from its observations.
module DHCore.Dep.FunExt.Tree (
    ConstructorTree (..),
    reachesObservedTree,
    AllObservations,
    SameTree (..),
    sameTreeObservations,
    observationsSameTree,
) where

import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..), observeJoin, observeTrans)
import DHCore.Dep.Par (ParNomStar, StarArgsNom, parsNomStarCon, starArgsNomToPars)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All (..), All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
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

-- | Constructor agreement at every finite depth.
type AllObservations :: Sig -> U -> U -> Type
type AllObservations sig a b = foreach (depth :: Nat) -> ConstructorObservation sig depth a b

{- | Two erased terms reduce to the same finite constructor tree.
The tree witness bounds the observation depth needed to recover the result.
A typed use also needs evidence that the erasures represent terms at the
same permitted closed index datatype.
-}
type SameTree :: Sig -> U -> U -> Type
data SameTree sig a b where
    SameTree ::
        foreach (depth :: Nat) (tree :: U) ->
        ConstructorTree depth tree ->
        ParNomStar sig a tree ->
        ParNomStar sig b tree ->
        SameTree sig a b

-- | A shared tree is a common reduct and gives agreement at every depth.
sameTreeObservations :: foreach (sig :: Sig) (a :: U) (b :: U) -> SameTree sig a b -> AllObservations sig a b
sameTreeObservations sig a b (SameTree _ _ _ fromA fromB) depth =
    observeJoin sig depth a b (MkJoin fromA fromB)

-- | If the left term reaches a tree, agreement transfers its result to the right.
observationsSameTree ::
    foreach (sig :: Sig) (a :: U) ->
    SameTree sig a a ->
    AllObservations sig a b ->
    SameTree sig a b
observationsSameTree sig a (SameTree depth tree finiteTree fromA _) observations =
    let treeAgreement = observeJoin sig depth tree a (MkJoin StarRefl fromA)
        resultAgreement = observeTrans depth treeAgreement (observations depth)
     in SameTree depth tree finiteTree fromA (reachesObservedTree finiteTree resultAgreement)
