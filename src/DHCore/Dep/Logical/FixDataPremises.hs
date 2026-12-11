{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The branch contexts and the correspondence with their instantiated alternatives.
module DHCore.Dep.Logical.FixDataPremises (
    DataPremises (..),
    ChosenPremise (..),
    BranchContext,
    BranchResult,
    selectPremise,
    unactLamArgs,
    boundArgLen,
    cutoffArgLen,
    appSLNil,
    toCallArgs,
) where

import DHCore.Arith (plusSucc)
import DHCore.Dep.Logical.FixDataAct (BoundFields (..), actStructuralAlts (..), hypothesisCutoff (..))
import DHCore.Dep.Logical.FixDataBranch (FieldIHs (..))
import DHCore.Dep.Logical.FixDataFieldSub (FieldKinds)
import DHCore.Dep.Logical.FixDataHypSub (CallArgs (..), callArgLen (..), ihContext (..))
import DHCore.Dep.Logical.FixDataShape (cutoffArgLen)
import DHCore.Dep.Logical.FixDataSteps (LamArgs (..))
import DHCore.Dep.Logical.FixDataSyntax (BranchContext, BranchResult, DataFixAlt (..), DataPremises (..), positionCount (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatAct (actLamBs (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsLen (..), telCtx (..))
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.SubAction (actEAt (..))
import DHCore.Dep.Sig (Is (..), Lookup (..), Sig)
import DHCore.Dep.Syntax (Expr, Ty, shiftTyN (..))
import DHCore.Dep.Typing (Entry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The original branch premise that corresponds to one instantiated alternative.
type ChosenPremise :: Sig -> (List Entry -> Expr -> Ty -> Type) -> Ty -> Ty -> List Entry -> Nat -> SubList -> List LamB -> List Nat -> Expr -> Type
data ChosenPremise sig h d b g n ambient bs ps e where
    ChosenPremise ::
        Is origBs ->
        Is origE ->
        FieldKinds sig (ETerm d : g) origBs ->
        h (BranchContext d b g origBs ps) origE (BranchResult b origBs ps) ->
        ChosenPremise
            sig
            h
            d
            b
            g
            n
            ambient
            (actLamBs n (Succ Zero) ambient origBs)
            ps
            (actEAt n (hypothesisCutoff Zero (lamsLen (Succ Zero) origBs) ps) ambient origE)

-- | Follow the instantiated constructor index to its source premise.
selectPremise ::
    foreach (n :: Nat) (ambient :: SubList) (alts :: List DataFixAlt) ->
    DataPremises (FieldKinds sig) h d b g alts ->
    Lookup (actStructuralAlts n (Succ Zero) ambient alts) j (MkDataFixAlt bs ps e) ->
    ChosenPremise sig h d b g n ambient bs ps e
selectPremise _ _ [] PremisesEnd at = case at of {}
selectPremise _ _ (MkDataFixAlt bs _ e : _) (PremiseCons kinds hyp _) LHere = ChosenPremise (Is bs) (Is e) kinds hyp
selectPremise n ambient (_ : as) (PremiseCons _ _ ps) (LThere at) = selectPremise n ambient as ps at

-- | Acting on field annotations preserves the length of the field telescope.
unactLamArgs ::
    foreach (n :: Nat) (c :: Nat) (ambient :: SubList) (bs :: List LamB) ->
    LamArgs (actLamBs n c ambient bs) fs ->
    LamArgs bs fs
unactLamArgs _ _ _ [] NoArgs = NoArgs
unactLamArgs n c ambient (MkLamB _ _ _ : bs) (OneArg rest) = OneArg (unactLamArgs n (Succ c) ambient bs rest)

-- | There is exactly one recursive result for each selected field position.
boundArgLen ::
    foreach (ps :: List Nat) (es :: List Expr) ->
    BoundFields sl ps es ->
    callArgLen es :~: positionCount ps
boundArgLen [] [] NoBoundFields = Refl
boundArgLen (_ : ps) (_ : es) (BoundField _ tail) = case boundArgLen ps es tail of Refl -> Refl

-- | Appending an empty list leaves the branch substitution alone.
appSLNil :: foreach (pre :: SubList) -> appSL pre SLNil :~: pre
appSLNil SLNil = Refl
appSLNil (SLCons _ _ pre) = case appSLNil pre of Refl -> Refl

-- | Keep the typings and proofs at all selected recursive inputs.
toCallArgs :: FieldIHs sig g a p mask fs recs -> CallArgs sig g a p recs
toCallArgs FieldsEnd = CallArgsEnd
toCallArgs (FieldsSkip r) = toCallArgs r
toCallArgs (FieldsUse de p r) = CallArg de p (toCallArgs r)
