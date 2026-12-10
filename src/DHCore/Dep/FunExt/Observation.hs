{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Finite constructor observations for the semantic equality at datatypes.
module DHCore.Dep.FunExt.Observation (
    ConstructorObservation (..),
    ConstructorMatch (..),
    observeRefl,
    observeSym,
    observeTrans,
    observeWeaken,
    observeJoin,
) where

import DHCore.Dep.Par (
    FromConNom (..),
    JoinNom,
    ParNomStar,
    StarArgsNom,
    confluenceNom,
    fromConNom,
    joinNomSym,
    starArgsNomTarget,
 )
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..), all2Map, all2Refl, all2Trans)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import GHC.List (List)

{- | Agreement of erased terms on constructor observations up to a given depth.
At positive depth, each constructor reached on either side has a match on
the other side. The two callbacks quantify over all nominal reduction traces.
The relation takes no typing or termination premise.
-}
type ConstructorObservation :: Sig -> Nat -> U -> U -> Type
data ConstructorObservation sig depth a b where
    ObserveZero :: ConstructorObservation sig Zero a b
    ObserveSucc ::
        ( foreach (d :: Nat) (i :: Nat) (as :: List U) ->
          ParNomStar sig a (UCon d i as) ->
          ConstructorMatch sig depth d i as b
        ) ->
        ( foreach (d :: Nat) (i :: Nat) (bs :: List U) ->
          ParNomStar sig b (UCon d i bs) ->
          ConstructorMatch sig depth d i bs a
        ) ->
        ConstructorObservation sig (Succ depth) a b

-- | A trace to the same datatype and constructor, with related fields.
type ConstructorMatch :: Sig -> Nat -> Nat -> Nat -> List U -> U -> Type
data ConstructorMatch sig depth d i as b where
    MatchConstructor ::
        foreach (bs :: List U) ->
        ParNomStar sig b (UCon d i bs) ->
        All2 (ConstructorObservation sig depth) as bs ->
        ConstructorMatch sig depth d i as b

-- | Every erased term agrees with itself at every finite depth.
observeRefl :: foreach (depth :: Nat) -> ConstructorObservation sig depth a a
observeRefl Zero = ObserveZero
observeRefl (Succ depth) =
    ObserveSucc
        (\_ _ as trace -> MatchConstructor as trace (all2Refl (\_ -> observeRefl depth) as))
        (\_ _ as trace -> MatchConstructor as trace (all2Refl (\_ -> observeRefl depth) as))

-- | Swap the two terms in an observation agreement.
observeSym :: ConstructorObservation sig depth a b -> ConstructorObservation sig depth b a
observeSym ObserveZero = ObserveZero
observeSym (ObserveSucc forward backward) = ObserveSucc backward forward

-- | Compose two agreements at the same depth.
observeTrans ::
    foreach (depth :: Nat) ->
    ConstructorObservation sig depth a b ->
    ConstructorObservation sig depth b c ->
    ConstructorObservation sig depth a c
observeTrans Zero ObserveZero ObserveZero = ObserveZero
observeTrans (Succ depth) (ObserveSucc ab ba) (ObserveSucc bc cb) =
    ObserveSucc
        ( \d i as trace -> case ab d i as trace of
            MatchConstructor bs middle left -> case bc d i bs middle of
                MatchConstructor cs lastTrace right -> MatchConstructor cs lastTrace (all2Trans (\f g -> observeTrans depth f g) left right)
        )
        ( \d i cs trace -> case cb d i cs trace of
            MatchConstructor bs middle left -> case ba d i bs middle of
                MatchConstructor as lastTrace right -> MatchConstructor as lastTrace (all2Trans (\f g -> observeTrans depth f g) left right)
        )

-- | An agreement at a depth implies agreement at every lesser depth.
observeWeaken :: LE smaller depth -> ConstructorObservation sig depth a b -> ConstructorObservation sig smaller a b
observeWeaken LEZero _ = ObserveZero
observeWeaken (LESucc smaller) (ObserveSucc forward backward) =
    ObserveSucc
        ( \d i as trace -> case forward d i as trace of
            MatchConstructor fieldsAtTarget matched fields -> MatchConstructor fieldsAtTarget matched (all2Map (\field -> observeWeaken smaller field) fields)
        )
        ( \d i bs trace -> case backward d i bs trace of
            MatchConstructor fieldsAtTarget matched fields -> MatchConstructor fieldsAtTarget matched (all2Map (\field -> observeWeaken smaller field) fields)
        )

-- | Nominal joinability implies agreement at every finite depth.
observeJoin ::
    foreach (sig :: Sig) (depth :: Nat) (a :: U) (b :: U) ->
    JoinNom sig a b ->
    ConstructorObservation sig depth a b
observeJoin _ Zero _ _ _ = ObserveZero
observeJoin sig (Succ depth) a b join =
    ObserveSucc
        (\d i as trace -> matchJoin sig depth a join d i as trace)
        (\d i bs trace -> matchJoin sig depth b (joinNomSym join) d i bs trace)

-- | Join a constructor observation with the given common reduct.
matchJoin ::
    foreach (sig :: Sig) (depth :: Nat) (a :: U) ->
    JoinNom sig a b ->
    foreach (d :: Nat) (i :: Nat) (as :: List U) ->
    ParNomStar sig a (UCon d i as) ->
    ConstructorMatch sig depth d i as b
matchJoin sig depth a (MkJoin fromA fromB) _ _ as observed =
    case confluenceNom sig a observed fromA of
        MkJoin fromCon fromCommon -> case fromConNom as fromCon of
            FromConNom trace -> case starArgsNomTarget as trace of
                Is bs -> MatchConstructor bs (starTrans fromB fromCommon) (observeFields sig depth as bs trace)

-- | Lift a constructor reduction to agreement of its fields.
observeFields ::
    foreach (sig :: Sig) (depth :: Nat) (as :: List U) (bs :: List U) ->
    StarArgsNom sig as bs ->
    All2 (ConstructorObservation sig depth) as bs
observeFields _ _ [] [] ANil2 = ANil2
observeFields sig depth (a : as) (b : bs) (ACons2 step steps) =
    ACons2 (observeJoin sig depth a b (MkJoin step StarRefl)) (observeFields sig depth as bs steps)
