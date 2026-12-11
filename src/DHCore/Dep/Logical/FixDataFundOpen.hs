{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Derive the open branch reducer from the branch typing induction hypotheses.
module DHCore.Dep.Logical.FixDataFundOpen (BranchOpenIH (..), openDataBody, fixDataFundOpen) where

import DHCore.Dep.AppendixC.Determinacy (tyUnique)
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Logical.FixDataAct (
    actDataFix,
    actStructuralAlts (..),
    recursiveArgs (..),
 )
import DHCore.Dep.Logical.FixDataApplication (OpenCall (..), reduceDataCallO)
import DHCore.Dep.Logical.FixDataBranch (FieldSpineTyping (..))
import DHCore.Dep.Logical.FixDataCaseOpen (OpenBody, openStructuralCase)
import DHCore.Dep.Logical.FixDataFieldSem (openSlotValues, ordinarySlots)
import DHCore.Dep.Logical.FixDataFieldSub (FieldKinds, openDataFields)
import DHCore.Dep.Logical.FixDataFields (FixAltsShape, actFixAltsShape, fixAltScope)
import DHCore.Dep.Logical.FixDataHypSub (lenRecursiveArgs, openCallArgs)
import DHCore.Dep.Logical.FixDataPremise (openDataPremiseResult)
import DHCore.Dep.Logical.FixDataPremises (ChosenPremise (..), DataPremises, appSLNil, boundArgLen, cutoffArgLen, selectPremise, toCallArgs, unactLamArgs)
import DHCore.Dep.Logical.FixDataSteps (bindArg (..), bindArgs (..), bindArgsAppend, lenBindArgs, unaryBeta, unaryFixStep)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, dataFix (..))
import DHCore.Dep.Logical.FixNat (appSL (..), skel0Arr)
import DHCore.Dep.Logical.FixNatSyntax (lamsLen (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..), skel0ConAppEq)
import DHCore.Dep.Logical.Open.FundBase (FundIH, logicalRuntimeSubstList, worldHere)
import DHCore.Dep.Logical.Open.FundData (logicalKArgsSubstList)
import DHCore.Dep.Logical.Open.Mono (skelWkRuntime)
import DHCore.Dep.Logical.Open.Relation (ArrValO (..), Red0O, Red1O (..), RedArrO (..), World (..), worldNoCoer, worldNoTypeVar, worldOk, worldTarget, worldWk)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk, semSubWk, wkActE, wkActTy, wkSL (..))
import DHCore.Dep.Logical.Open.Steps (preserveNcs)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (CompiledSlotsRes (..), evalCompiledSlotsOpen, keepParamList (..), lenSig (..), skel0 (..), skelUsWith (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), actTysAt (..))
import DHCore.Dep.Logical.SubActionCon (actTyAtArr, actTysAtNil)
import DHCore.Dep.Logical.SubActionHelp (actTyAtConApp)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalKArgs, LogicalRuntimeType)
import DHCore.Dep.Logical.Wk (Wk (..), WkChain (..), wkEAt (..), wkOkChain)
import DHCore.Dep.Sig (Decl (..), Is (..), Lookup, RoleTable, Sig, lookupUnique, rolesOf (..))
import DHCore.Dep.Step (stepTarget, stepUnique)
import DHCore.Dep.Subst (Hit (HitTerm))
import DHCore.Dep.Syntax (Expr (..), Kind, TermMode, Ty (..), shiftE (..), tConApp (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), NonCastSteps (..), RolesSig, Star (..), Step, WfSig)
import DHCore.Dep.Weaken (stepWk)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Each logical body has its open fundamental induction hypothesis.
newtype BranchOpenIH sig rt g e a = BranchOpenIH (FundIH sig rt g L0 e a)

-- | The kept parameters in a open interpretation of a datatype.
type OpenKept sig rt d ks ts = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts))

-- | Evaluate a selected instantiated branch using its original induction hypothesis.
openDataBody ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (b :: Ty) (gt :: List Entry) (g :: List Entry) (ambient :: SubList) (f :: Expr) (alts :: List DataFixAlt) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig gt (actTysAt (lenEntries gt) Zero ambient ts) ks [] ->
    LogicalRuntimeType sig gt L0 (tConApp d (actTysAt (lenEntries gt) Zero ambient ts)) ->
    LogicalRuntimeType sig gt L0 (actTyAt (lenEntries gt) Zero ambient b) ->
    HasType sig gt f (TArr m mf mp (tConApp d (actTysAt (lenEntries gt) Zero ambient ts)) (actTyAt (lenEntries gt) Zero ambient b)) ->
    World sig w gt home ->
    SemSub sig rt gt ambient g ->
    DataPremises (FieldKinds sig) (BranchOpenIH sig rt) (tConApp d ts) b g alts ->
    OpenBody sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero ambient b)) gt d (actTysAt (lenEntries gt) Zero ambient ts) (OpenKept sig rt d ks (actTysAt (lenEntries gt) Zero ambient ts)) cs f lam (actStructuralAlts (lenEntries gt) (Succ Zero) ambient alts)
openDataBody sig rt d ks ts b gt g ambient f alts ws ls rsig ld lka kd kb df wd ss premises v _ ps _ fs recs _ j slots lcon at dv related ok lcode fields ih (FieldSpineTyping typed) positions fieldChoice lamArgs =
    let args = actTysAt (lenEntries gt) Zero ambient ts
        kept = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args))
        dom = tConApp d ts
        scrut = bindArg v ambient
        branch = bindArgs fs (bindArg v SLNil)
     in case selectPremise (lenEntries gt) ambient alts premises at of
            ChosenPremise (Is fieldsBs) (Is orig) kinds (BranchOpenIH premise) ->
                case actTyAtConApp (lenEntries gt) Zero ambient d ts of
                    Refl -> case skel0ConAppEq sig rt d args ld of
                        Refl -> case evalCompiledSlotsOpen sig rt d j ks args slots [] [] fs ws ls rsig (worldNoTypeVar wd) ld lcon lka ok of
                            CompiledSlotsRes _ atCode codeMatch -> case lookupUnique lcode atCode of
                                Refl ->
                                    let fieldValues = openSlotValues sig rt d kept (ordinarySlots fieldChoice) ok codeMatch fields
                                        scrutSub = SSCons ss (SemHitO (HitTerm (Is v) dv) LTHTerm (SPTerm (R1Base kd related)))
                                        fieldSub = openDataFields sig rt gt (ETerm dom : g) SLNil v f ambient fieldsBs fs kinds typed fieldValues scrutSub
                                     in case bindArgsAppend fs (bindArg v SLNil) ambient of
                                            Refl -> case lenBindArgs (bindArg v SLNil) fieldsBs fs (unactLamArgs (lenEntries gt) (Succ Zero) ambient fieldsBs lamArgs) of
                                                Refl -> case boundArgLen ps recs positions of
                                                    Refl -> case cutoffArgLen Zero (lamsLen (Succ Zero) fieldsBs) ps of
                                                        Refl -> case appSLNil branch of
                                                            Refl -> case lenRecursiveArgs recs f branch of
                                                                Refl ->
                                                                    let pre = recursiveArgs recs f branch
                                                                        sub = openCallArgs sig rt gt b branch ambient f recs df kb (toCallArgs ih) fieldSub
                                                                     in openDataPremiseResult sig rt gt orig b pre ambient (premise gt (appSL pre ambient) (worldHere wd) sub)

-- | One unfolding step remains one step after weakening.
stepWkChain ::
    foreach (sig :: Sig) (c :: Nat) (w :: Wk) (e :: Expr) ->
    WkChain c w g' g ->
    Step sig g e v ->
    Step sig g' (wkEAt w c e) (wkEAt w c v)
stepWkChain _ _ WkId _ WkChainId st = st
stepWkChain sig c (WkStep w) e (WkChainStep g1 wo ins) st =
    stepWk sig c g1 (wkEAt w c e) ins (stepWkChain sig c w e wo st)
stepWkChain sig c (WkLift w) e (WkChainLift wo) st = stepWkChain sig (Succ c) w e wo st

-- | An ordinary structural fixed point is reducible in every future world.
fixDataFundOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (b :: Ty) (gt :: List Entry) (g :: List Entry) (ambient :: SubList) ->
    foreach (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig g ts ks [] ->
    LogicalRuntimeType sig g L0 (tConApp d ts) ->
    LogicalRuntimeType sig g L0 b ->
    SemSub sig rt gt ambient g ->
    FixAltsShape d (tConApp d ts) Zero cs alts ->
    HasType sig g (dataFix a dom tm mp [] q r alts) (TArr tmA mfA mpA (tConApp d ts) b) ->
    DataPremises (FieldKinds sig) (BranchOpenIH sig rt) (tConApp d ts) b g alts ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero ambient (TArr tmA mfA mpA (tConApp d ts) b))) gt (actEAt (lenEntries gt) Zero ambient (dataFix a dom tm mp [] q r alts))
fixDataFundOpen sig rt d ks ts b gt g ambient a dom tm mp q r alts tmA mfA mpA ws ls rsig ld lka kd kb ss shape df bodies =
    let n = lenEntries gt
        orig = dataFix a dom tm mp [] q r alts
        a0 = actTyAt n Zero ambient a
        d0 = actTyAt n (Succ Zero) ambient dom
        mp0 = actTyAt n (Succ Zero) ambient mp
        q0 = actTyAt n (Succ (Succ Zero)) ambient q
        r0 = actTyAt n (Succ (Succ Zero)) ambient r
        alts0 = actStructuralAlts n (Succ Zero) ambient alts
        f0 = dataFix a0 d0 tm mp0 [] q0 r0 alts0
        args0 = actTysAt n Zero ambient ts
        dom0 = actTyAt n Zero ambient (tConApp d ts)
        cod0 = actTyAt n Zero ambient b
        kd0 = logicalRuntimeSubstList sig gt g ambient [] (tConApp d ts) (semSubToSubOk ss) kd
        kb0 = logicalRuntimeSubstList sig gt g ambient [] b (semSubToSubOk ss) kb
        step0 = unaryFixStep @sig @gt a0 d0 tm mp0 q0 r0 alts0
     in case actDataFix n Zero ambient a dom tm mp [] q r alts (fixAltScope Zero alts shape) of
            Refl -> case actTyAtArr n Zero ambient tmA mfA mpA (tConApp d ts) b of
                Refl -> case actTyAtConApp n Zero ambient d ts of
                    Refl -> case skel0Arr sig rt tmA (actTyAt n Zero ambient mfA) (actTyAt n Zero ambient mpA) dom0 cod0 of
                        Refl -> case skel0ConAppEq sig rt d args0 ld of
                            Refl -> case stepTarget sig gt f0 step0 of
                                il@(Is (ELam tm0 mpL domL body0)) ->
                                    RedArrO
                                        il
                                        (AVBareLam (Is tm0) (Is mpL) (Is domL) (Is body0) (StarStep step0 StarRefl))
                                        ( \wd (Is u) dapp mu -> case wd of
                                            World we _ _ _ -> case worldWk wd of
                                                Is w -> case worldTarget gt wd of
                                                    Is g1 ->
                                                        let sl1 = wkSL w ambient
                                                            ss1 = semSubWk sig rt rsig gt g ambient wd ss
                                                            n1 = lenEntries g1
                                                            a1 = actTyAt n1 Zero sl1 a
                                                            d1 = actTyAt n1 (Succ Zero) sl1 dom
                                                            mp1 = actTyAt n1 (Succ Zero) sl1 mp
                                                            q1 = actTyAt n1 (Succ (Succ Zero)) sl1 q
                                                            r1 = actTyAt n1 (Succ (Succ Zero)) sl1 r
                                                            alts1 = actStructuralAlts n1 (Succ Zero) sl1 alts
                                                            args1 = actTysAt n1 Zero sl1 ts
                                                            f1 = dataFix a1 d1 tm mp1 [] q1 r1 alts1
                                                            kept1 = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args1))
                                                            step1 = unaryFixStep @sig @g1 a1 d1 tm mp1 q1 r1 alts1
                                                         in case wkActE gt Zero ambient orig we of
                                                                Refl -> case actDataFix n1 Zero sl1 a dom tm mp [] q r alts (fixAltScope Zero alts shape) of
                                                                    Refl -> case stepUnique (stepWkChain sig Zero w f0 (wkOkChain w gt (worldOk wd)) step0) step1 of
                                                                        Refl -> case wkActTy gt Zero ambient b we of
                                                                            Refl -> case skelWkRuntime sig rt rsig w gt cod0 wd kb0 of
                                                                                Refl -> case wkActTy gt Zero ambient (tConApp d ts) we of
                                                                                    Refl -> case skelWkRuntime sig rt rsig w gt dom0 wd kd0 of
                                                                                        Refl -> case actTyAtArr n1 Zero sl1 tmA mfA mpA (tConApp d ts) b of
                                                                                            Refl -> case actTyAtConApp n1 Zero sl1 d ts of
                                                                                                Refl -> case skel0ConAppEq sig rt d args1 ld of
                                                                                                    Refl -> case stepTarget sig g1 f1 step1 of
                                                                                                        Is (ELam tmL mpL domL bodyL) ->
                                                                                                            let lam1 = ELam tmL mpL domL bodyL
                                                                                                                df1 = hasTypeSubstList sig g1 g sl1 [] orig (semSubToSubOk ss1) df
                                                                                                                unfold = NCSStep Refl step1 NCSRefl
                                                                                                                dl1 = preserveNcs sig g1 ws f1 lam1 df1 unfold
                                                                                                                shape1 = actFixAltsShape n1 Zero sl1 (tConApp d ts) alts shape
                                                                                                                lka1 = logicalKArgsSubstList sig g1 g sl1 ts ks [] (semSubToSubOk ss1) lka
                                                                                                                kd1 = logicalRuntimeSubstList sig g1 g sl1 [] (tConApp d ts) (semSubToSubOk ss1) kd
                                                                                                                kb1 = logicalRuntimeSubstList sig g1 g sl1 [] b (semSubToSubOk ss1) kb
                                                                                                                sk1 = skel0 sig rt (actTyAt n1 Zero sl1 b)
                                                                                                             in case dapp of
                                                                                                                    TyAppR lamD _ -> case lamD of {}
                                                                                                                    TyApp lamD du -> case tyUnique dl1 lamD of
                                                                                                                        Refl -> case actTysAtNil n1 Zero sl1 of
                                                                                                                            Refl -> case reduceDataCallO sig rt g1 d args1 sk1 f1 lam1 q1 r1 alts1 u ws (worldNoCoer wd) unfold (unaryBeta f1 d1 tm mp1 q1 r1 alts1) dl1 du (openStructuralCase sig rt g1 d args1 kept1 sk1 f1 lam1 q1 r1 alts1 ws (worldNoCoer wd) ld shape1 (openDataBody sig rt d ks ts b g1 g sl1 f1 alts ws ls rsig ld lka1 kd1 kb1 df1 wd ss1 bodies)) mu of
                                                                                                                                OpenCall _ result -> result
                                        )
