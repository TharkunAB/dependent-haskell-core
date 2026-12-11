{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Interpret a branch premise after extending the semantic substitution.
module DHCore.Dep.Logical.FixDataPremise (actEAtAppend, closeDataPremise, openDataPremise, openDataPremiseResult) where

import DHCore.Arith (plusSucc, plusZero)
import DHCore.Dep.Logical.FixDataFields (actDropTy)
import DHCore.Dep.Logical.FixNat (appSL (..), closeEAtAppend, closeTAtAppendShift)
import DHCore.Dep.Logical.FixNatFund (ClosedIH)
import DHCore.Dep.Logical.NbE (CloseSub, Red0, SubList (..), closeE (..), closeT (..), lenEntries (..))
import DHCore.Dep.Logical.Open.FundBase (FundIH, worldHere)
import DHCore.Dep.Logical.Open.Relation (Red0O, World)
import DHCore.Dep.Logical.Open.SemSub (SemSub)
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), closeEAtEq, lenSL (..))
import DHCore.Dep.Logical.Typing (Level (L0))
import DHCore.Dep.Sig (Is (..), RoleTable, Sig)
import DHCore.Dep.Syntax (Expr, Ty, shiftTyN (..))
import DHCore.Dep.Typing (Entry)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The branch and ambient substitutions compose in the open relation.
actEAtAppend ::
    foreach (n :: Nat) (c :: Nat) (pre :: SubList) (rest :: SubList) (e :: Expr) ->
    actEAt n c (appSL pre rest) e :~: actEAt Zero c pre (actEAt n (plus c (lenSL pre)) rest e)
actEAtAppend _ c SLNil _ _ = case plusZero c of Refl -> Refl
actEAtAppend n c (SLCons _ _ pre) rest e =
    case actEAtAppend n (Succ c) pre rest e of
        Refl -> case plusSucc c (lenSL pre) of Refl -> Refl

-- | Close the branch under its field and hypothesis entries and the outer context.
closeDataPremise ::
    foreach (sig :: Sig) (rt :: RoleTable) (body :: Expr) (r :: Ty) (pre :: SubList) (ambient :: SubList) ->
    CloseSub sig rt g (appSL pre ambient) ->
    ClosedIH sig rt g body (shiftTyN (lenSL pre) r) ->
    Red0 sig rt (skel0 sig rt (closeT ambient r)) (actEAt Zero Zero pre (actEAt Zero (lenSL pre) ambient body))
closeDataPremise _ _ body r pre ambient selected premise =
    case closeTAtAppendShift pre ambient r of
        Refl -> case closeEAtAppend Zero pre ambient body of
            Refl -> case closeEAtEq (lenSL pre) ambient body of
                Refl -> case closeEAtEq Zero pre (actEAt Zero (lenSL pre) ambient body) of
                    Refl -> premise (Is (appSL pre ambient)) selected

-- | Interpret the branch premise at the current open world.
openDataPremise ::
    foreach (sig :: Sig) (rt :: RoleTable) (world :: List Entry) (body :: Expr) (r :: Ty) (pre :: SubList) (ambient :: SubList) ->
    World sig w world home ->
    SemSub sig rt world (appSL pre ambient) g ->
    FundIH sig rt g L0 body (shiftTyN (lenSL pre) r) ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries world) Zero ambient r)) world (actEAt Zero Zero pre (actEAt (lenEntries world) (lenSL pre) ambient body))
openDataPremise _ _ world body r pre ambient wd selected premise =
    case actDropTy (lenEntries world) pre ambient r of
        Refl -> case actEAtAppend (lenEntries world) Zero pre ambient body of
            Refl -> premise world (appSL pre ambient) (worldHere wd) selected

-- | Convert the result of the premise at the current open world.
openDataPremiseResult ::
    foreach (sig :: Sig) (rt :: RoleTable) (world :: List Entry) (body :: Expr) (r :: Ty) (pre :: SubList) (ambient :: SubList) ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries world) Zero (appSL pre ambient) (shiftTyN (lenSL pre) r))) world (actEAt (lenEntries world) Zero (appSL pre ambient) body) ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries world) Zero ambient r)) world (actEAt Zero Zero pre (actEAt (lenEntries world) (lenSL pre) ambient body))
openDataPremiseResult _ _ world body r pre ambient result =
    case actDropTy (lenEntries world) pre ambient r of
        Refl -> case actEAtAppend (lenEntries world) Zero pre ambient body of
            Refl -> result
