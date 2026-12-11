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
import DHCore.Dep.Logical.FixDataSteps (LamArgs (..), appSLNil)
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
type ChosenPremise :: Sig -> (List Entry -> Expr -> Ty -> Type) -> Nat -> Nat -> Ty -> Ty -> List Entry -> Nat -> SubList -> List LamB -> List Nat -> Expr -> Type
data ChosenPremise sig h depth cutoff rec result g n ambient bs ps e where
    ChosenPremise ::
        Is origBs ->
        Is origE ->
        FieldKinds sig g origBs ->
        h (BranchContext depth rec g origBs ps) origE (BranchResult depth result origBs ps) ->
        ChosenPremise
            sig
            h
            depth
            cutoff
            rec
            result
            g
            n
            ambient
            (actLamBs n cutoff ambient origBs)
            ps
            (actEAt n (hypothesisCutoff Zero (lamsLen cutoff origBs) ps) ambient origE)

-- | Follow the instantiated constructor index to its source premise.
selectPremise ::
    foreach (n :: Nat) (cutoff :: Nat) (ambient :: SubList) (alts :: List DataFixAlt) ->
    DataPremises (FieldKinds sig) h depth rec result g alts ->
    Lookup (actStructuralAlts n cutoff ambient alts) j (MkDataFixAlt bs ps e) ->
    ChosenPremise sig h depth cutoff rec result g n ambient bs ps e
selectPremise _ _ _ [] PremisesEnd at = case at of {}
selectPremise _ _ _ (MkDataFixAlt bs _ e : _) (PremiseCons kinds hyp _) LHere = ChosenPremise (Is bs) (Is e) kinds hyp
selectPremise n cutoff ambient (_ : as) (PremiseCons _ _ ps) (LThere at) = selectPremise n cutoff ambient as ps at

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

-- | Keep the typings and proofs at all selected recursive inputs.
toCallArgs :: FieldIHs sig g a p mask fs recs -> CallArgs sig g a p recs
toCallArgs FieldsEnd = CallArgsEnd
toCallArgs (FieldsSkip r) = toCallArgs r
toCallArgs (FieldsUse de p r) = CallArg de p (toCallArgs r)
