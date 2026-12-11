{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Derive the closed branch reducer from the branch typing induction hypotheses.
module DHCore.Dep.Logical.FixDataFundClosed (BranchClosedIH (..), closedDataBody, fixDataFundClosed) where

import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Logical.FixDataAct (
    actDataFix,
    actStructuralAlts (..),
    recursiveArgs (..),
 )
import DHCore.Dep.Logical.FixDataBranch (FieldSpineTyping (..))
import DHCore.Dep.Logical.FixDataCaseClosed (ClosedBody)
import DHCore.Dep.Logical.FixDataClosed (fixDataRedClosed)
import DHCore.Dep.Logical.FixDataFieldSem (closedSlotValues, ordinarySlots)
import DHCore.Dep.Logical.FixDataFieldSub (FieldKinds, closeDataFields)
import DHCore.Dep.Logical.FixDataFields (FixAltsShape, actFixAltsShape, fixAltScope)
import DHCore.Dep.Logical.FixDataHypSub (closeCallArgs, lenRecursiveArgs)
import DHCore.Dep.Logical.FixDataPremise (closeDataPremise)
import DHCore.Dep.Logical.FixDataPremises (ChosenPremise (..), DataPremises, appSLNil, boundArgLen, cutoffArgLen, selectPremise, toCallArgs, unactLamArgs)
import DHCore.Dep.Logical.FixDataSteps (bindArg (..), bindArgs (..), bindArgsAppend, lenBindArgs)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, dataFix (..))
import DHCore.Dep.Logical.FixNat (appSL (..), skel0Arr)
import DHCore.Dep.Logical.FixNatFund (ClosedIH)
import DHCore.Dep.Logical.FixNatSyntax (lamsLen (..))
import DHCore.Dep.Logical.NbE (CloseSub (..), Red0, Red1 (..), SemHit (..), SubList (..), closeE (..), closeEntryAtTerm, closeHasType, closeLogicalKArgs, closeLogicalRuntime, closeT (..), closeTAtArr, closeTAtConApp, closeTs (..), closeTsAtNil, skel0ConAppEq)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (CompiledSlotsRes (..), evalCompiledSlots, keepParamList (..), lenSig (..), skel0 (..), skelUsWith (..))
import DHCore.Dep.Logical.SubAction (actTyAt (..), closeEAtEq, closeTAtEq)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalKArgs, LogicalRuntimeType)
import DHCore.Dep.Sig (Decl (..), Is (..), Lookup, RoleTable, Sig, lookupUnique, rolesOf (..))
import DHCore.Dep.Syntax (Expr (..), Kind, TermMode, Ty (..), tConApp (..))
import DHCore.Dep.Typing (Entry (..), HasType, RolesSig, WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Each logical body has its closed fundamental induction hypothesis.
newtype BranchClosedIH sig rt g e a = BranchClosedIH (ClosedIH sig rt g e a)

-- | The kept parameters in a closed interpretation of a datatype.
type ClosedKept sig rt d ks ts = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts))

-- | Evaluate a selected instantiated branch using its original induction hypothesis.
closedDataBody ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (b :: Ty) (g :: List Entry) (ambient :: SubList) (f :: Expr) (alts :: List DataFixAlt) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig [] (closeTs ambient ts) ks [] ->
    LogicalRuntimeType sig [] L0 (tConApp d (closeTs ambient ts)) ->
    LogicalRuntimeType sig [] L0 (closeT ambient b) ->
    HasType sig [] f (TArr m mf mp (tConApp d (closeTs ambient ts)) (closeT ambient b)) ->
    CloseSub sig rt g ambient ->
    DataPremises (FieldKinds sig) (BranchClosedIH sig rt) (tConApp d ts) b g alts ->
    ClosedBody sig rt (skel0 sig rt (closeT ambient b)) d (closeTs ambient ts) (ClosedKept sig rt d ks (closeTs ambient ts)) cs f lam (actStructuralAlts Zero (Succ Zero) ambient alts)
closedDataBody sig rt d ks ts b g ambient f alts ws ls rsig ld lka kd kb df cs premises v _ ps _ fs recs _ j slots lcon at dv related ok lcode fields ih (FieldSpineTyping typed) positions fieldChoice lamArgs =
    let args = closeTs ambient ts
        kept = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args))
        dom = tConApp d ts
        scrut = bindArg v ambient
        branch = bindArgs fs (bindArg v SLNil)
     in case selectPremise Zero ambient alts premises at of
            ChosenPremise (Is fieldsBs) (Is orig) kinds (BranchClosedIH premise) ->
                case closeEntryAtTerm Zero ambient dom of
                    Refl -> case closeTAtConApp Zero ambient d ts of
                        Refl -> case skel0ConAppEq sig rt d args ld of
                            Refl -> case evalCompiledSlots sig rt d j ks args slots [] [] fs ws ls rsig ld lcon lka ok of
                                CompiledSlotsRes _ atCode codeMatch -> case lookupUnique lcode atCode of
                                    Refl ->
                                        let fieldValues = closedSlotValues sig rt d kept (ordinarySlots fieldChoice) ok codeMatch fields
                                            scrutSub = CSCons cs (SHTerm (Is v) dv (R1Base kd related))
                                            fieldSub = closeDataFields sig rt (ETerm dom : g) SLNil v f ambient fieldsBs fs kinds typed fieldValues scrutSub
                                         in case bindArgsAppend fs (bindArg v SLNil) ambient of
                                                Refl -> case lenBindArgs (bindArg v SLNil) fieldsBs fs (unactLamArgs Zero (Succ Zero) ambient fieldsBs lamArgs) of
                                                    Refl -> case boundArgLen ps recs positions of
                                                        Refl -> case cutoffArgLen Zero (lamsLen (Succ Zero) fieldsBs) ps of
                                                            Refl -> case appSLNil branch of
                                                                Refl -> case lenRecursiveArgs recs f branch of
                                                                    Refl -> closeDataPremise sig rt orig b (recursiveArgs recs f branch) ambient (closeCallArgs sig rt b branch ambient f recs df kb (toCallArgs ih) fieldSub) premise

-- | Close an ordinary unary structural fixed point and apply its branch premises.
fixDataFundClosed ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (b :: Ty) (g :: List Entry) (ambient :: SubList) ->
    foreach (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig g ts ks [] ->
    LogicalRuntimeType sig g L0 (tConApp d ts) ->
    LogicalRuntimeType sig g L0 b ->
    CloseSub sig rt g ambient ->
    FixAltsShape d (tConApp d ts) Zero cs alts ->
    HasType sig g (dataFix a dom tm mp [] q r alts) (TArr tmA mfA mpA (tConApp d ts) b) ->
    DataPremises (FieldKinds sig) (BranchClosedIH sig rt) (tConApp d ts) b g alts ->
    Red0 sig rt (skel0 sig rt (closeT ambient (TArr tmA mfA mpA (tConApp d ts) b))) (closeE ambient (dataFix a dom tm mp [] q r alts))
fixDataFundClosed sig rt d ks ts b g ambient a dom tm mp q r alts tmA mfA mpA ws ls rsig ld lka kd kb cs shape df bodies =
    let fix = dataFix a dom tm mp [] q r alts
        t = TArr tmA mfA mpA (tConApp d ts) b
        closedType = closeT ambient b
        args = closeTs ambient ts
        kept = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args))
        csk = skel0 sig rt closedType
     in case closeEAtEq Zero ambient fix of
            Refl -> case actDataFix Zero Zero ambient a dom tm mp [] q r alts (fixAltScope Zero alts shape) of
                Refl -> case closeTAtArr Zero ambient tmA mfA mpA (tConApp d ts) b of
                    Refl -> case closeTAtConApp Zero ambient d ts of
                        Refl -> case closeTAtEq Zero ambient (tConApp d ts) of
                            Refl -> case skel0Arr sig rt tmA (closeT ambient mfA) (closeT ambient mpA) (tConApp d args) closedType of
                                Refl -> case skel0ConAppEq sig rt d args ld of
                                    Refl ->
                                        case closeTsAtNil Zero ambient of
                                            Refl ->
                                                let a' = actTyAt Zero Zero ambient a
                                                    dom' = actTyAt Zero (Succ Zero) ambient dom
                                                    mp' = actTyAt Zero (Succ Zero) ambient mp
                                                    q' = actTyAt Zero (Succ (Succ Zero)) ambient q
                                                    r' = actTyAt Zero (Succ (Succ Zero)) ambient r
                                                    alts' = actStructuralAlts Zero (Succ Zero) ambient alts
                                                    f' = dataFix a' dom' tm mp' [] q' r' alts'
                                                    closedShape = actFixAltsShape Zero Zero ambient (tConApp d ts) alts shape
                                                    df' = closeHasType sig rt g ambient fix t cs df
                                                    lka' = closeLogicalKArgs sig rt g ambient ts ks [] cs lka
                                                    kd' = closeLogicalRuntime sig rt g ambient (tConApp d ts) cs kd
                                                    kb' = closeLogicalRuntime sig rt g ambient b cs kb
                                                 in fixDataRedClosed
                                                        sig
                                                        rt
                                                        d
                                                        args
                                                        kept
                                                        csk
                                                        a'
                                                        dom'
                                                        tm
                                                        mp'
                                                        q'
                                                        r'
                                                        alts'
                                                        ws
                                                        ld
                                                        closedShape
                                                        df'
                                                        (closedDataBody sig rt d ks ts b g ambient f' alts ws ls rsig ld lka' kd' kb' df' cs bodies)
