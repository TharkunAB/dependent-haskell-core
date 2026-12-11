{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Derive the open branch reducer from the branch typing induction hypotheses.
module DHCore.Dep.Logical.FixDataFundOpen (BranchOpenIH (..), fixDataFundOpen) where

import DHCore.Dep.AppendixC.Determinacy (tyUnique)
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Logical.FixDataAct (
    actDataFix,
    actStructuralAlts (..),
    recursiveArgs (..),
 )
import DHCore.Dep.Logical.FixDataApplication (OpenCall (..))
import DHCore.Dep.Logical.FixDataBranch (FieldSpineTyping (..))
import DHCore.Dep.Logical.FixDataCaseOpen (OpenBodyAt, openStructuralCase)
import DHCore.Dep.Logical.FixDataFieldSem (openSlotValues, ordinarySlots)
import DHCore.Dep.Logical.FixDataFieldSub (FieldKinds, openDataFields)
import DHCore.Dep.Logical.FixDataFields (FixAltsShape, actFixAltsShape, fixAltScope)
import DHCore.Dep.Logical.FixDataForce (CastIH (..))
import DHCore.Dep.Logical.FixDataFuture (
    FutureCastIH (..),
    OpenDataView (..),
    inductTrailDataO,
 )
import DHCore.Dep.Logical.FixDataHypSub (lenRecursiveArgs, openCallArgs)
import DHCore.Dep.Logical.FixDataInduction (DirectIH (..))
import DHCore.Dep.Logical.FixDataOpen (
    OpenBuildLeaf,
    OpenCallAt (..),
    OpenTrailUnfold,
    activeFixNotCast,
    buildCurriedTrailO,
    neutralTrailLeaf,
    openCaseAfterArguments,
    pairedOpenTrail,
    unfoldTrailO,
    wkActTys,
 )
import DHCore.Dep.Logical.FixDataPremise (openDataPremiseResult)
import DHCore.Dep.Logical.FixDataPremises (ChosenPremise (..), DataPremises, appSLNil, boundArgLen, cutoffArgLen, selectPremise, toCallArgs, unactLamArgs)
import DHCore.Dep.Logical.FixDataSteps (StructuralBody, bindArg (..), bindArgs (..), bindArgsAppend, lenBindArgs, scrutineeLength)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, dataFix (..), dataFixAlts (..))
import DHCore.Dep.Logical.FixDataTrail (appendScrutinee, argOfArrow)
import DHCore.Dep.Logical.FixDataTrailOpen (
    OpenTrailSub (..),
    openTrailSub,
    wkTrailSub,
 )
import DHCore.Dep.Logical.FixNat (appSL (..), arrsTy (..), lamsLenSucc, lamsLenTelLift, skArrs (..), skel0Arr)
import DHCore.Dep.Logical.FixNatSyntax (LamB, lamsE (..), lamsLen (..), shiftLamBs (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.NbE (DummyK, LogicalTypeHit (..), SubList (..), lenEntries (..), skel0ConAppEq)
import DHCore.Dep.Logical.Open.FixNatFund (arrsRuntimeCod, invBase, invStep, skelArrs, skelsAct (..))
import DHCore.Dep.Logical.Open.FundBase (FundIH, logicalRuntimeSubstList, worldHere)
import DHCore.Dep.Logical.Open.FundData (logicalKArgsSubstList)
import DHCore.Dep.Logical.Open.Mono (monoAtRed0List, skelWkRuntime)
import DHCore.Dep.Logical.Open.Relation (ArrValO (..), MuDataO, Red0ListO, Red0O, Red1O (..), RedArrO (..), World (..), worldComp, worldNoCoer, worldNoTypeVar, worldOk, worldTarget, worldWk)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk, semSubWk, wkActE, wkActTy, wkSL (..), wkSLId)
import DHCore.Dep.Logical.Open.Steps (CastStack (..), preserveNcs)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (CompiledSlotsRes (..), SkelTy (..), declBases (..), declCodes (..), evalCompiledSlotsOpen, instOpenSkels (..), keepParamList (..), lenSig (..), skel0 (..), skelUsWith (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), actTysAt (..), lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actTyAtArr, actTysAtNil)
import DHCore.Dep.Logical.SubActionHelp (actTyAtConApp)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (L0), LogicalKArgs, LogicalRuntimeType)
import DHCore.Dep.Logical.Wk (Wk (..), WkChain (..), compWk (..), wkEAt (..), wkOkChain, wkTysAt (..))
import DHCore.Dep.Sig (Decl (..), Is (..), Lookup, RoleTable, Sig, lookupUnique, rolesOf (..))
import DHCore.Dep.Step (stepTarget, stepUnique)
import DHCore.Dep.Subst (Hit (HitTerm))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), TermMode (..), Ty (..), shiftE (..), tConApp (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), NonCastSteps (..), RolesSig, Star (..), Step, WfSig)
import DHCore.Dep.Weaken (stepWk)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality (sym, (:~:) (Refl))
import GHC.List (List)

-- | Each logical body has its open fundamental induction hypothesis.
newtype BranchOpenIH sig rt g e a = BranchOpenIH (FundIH sig rt g L0 e a)

-- | The kept parameters in a open interpretation of a datatype.
type OpenKept sig rt d ks ts = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts))

-- | Evaluate the body with the trailing substitution already in place.
openDataTrailBody ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (b :: Ty) (res :: Ty) (depth :: Nat) (ctx :: List Entry) (gt :: List Entry) (ambient :: SubList) (f :: Expr) (ys :: SubList) (v :: Expr) (alts :: List DataFixAlt) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig gt (actTysAt (lenEntries gt) Zero ambient ts) ks [] ->
    LogicalRuntimeType sig gt L0 (actTyAt (lenEntries gt) Zero ambient b) ->
    HasType sig gt f (TArr m mf mp (tConApp d (actTysAt (lenEntries gt) Zero ambient ts)) (actTyAt (lenEntries gt) Zero ambient b)) ->
    World sig w gt home ->
    Succ (lenSL ys) :~: depth ->
    SemSub sig rt gt (appSL ys (bindArg v ambient)) ctx ->
    DataPremises (FieldKinds sig) (BranchOpenIH sig rt) depth b res ctx alts ->
    OpenBodyAt v sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero ambient b)) (skel0 sig rt (actTyAt (lenEntries gt) Zero ambient res)) ys gt d (actTysAt (lenEntries gt) Zero ambient ts) (OpenKept sig rt d ks (actTysAt (lenEntries gt) Zero ambient ts)) cs f lam (actStructuralAlts (lenEntries gt) depth ambient alts)
openDataTrailBody sig rt d ks ts b res depth ctx gt ambient f ys v alts ws ls rsig ld lka kb df wd depthEq tailSub premises _ ps _ fs recs _ j slots lcon at dv related ok lcode fields ih (FieldSpineTyping typed) positions fieldChoice lamArgs =
    let n = lenEntries gt
        args = actTysAt n Zero ambient ts
        kept = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args))
        pref = appSL ys (bindArg v SLNil)
        branch = bindArgs fs pref
     in case depthEq of
            Refl -> case selectPremise n depth ambient alts premises at of
                ChosenPremise (Is fieldsBs) (Is orig) kinds (BranchOpenIH premise) ->
                    case evalCompiledSlotsOpen sig rt d j ks args slots [] [] fs ws ls rsig (worldNoTypeVar wd) ld lcon lka ok of
                        CompiledSlotsRes _ atCode codeMatch -> case lookupUnique lcode atCode of
                            Refl ->
                                let fieldValues = openSlotValues sig rt d kept (ordinarySlots fieldChoice) ok codeMatch fields
                                    fieldSub = openDataFields sig rt gt ctx ys v f ambient fieldsBs fs kinds typed fieldValues tailSub
                                 in case appendScrutinee ys v ambient of
                                        Refl -> case bindArgsAppend fs pref ambient of
                                            Refl -> case lenBindArgs pref fieldsBs fs (unactLamArgs n depth ambient fieldsBs lamArgs) of
                                                Refl -> case scrutineeLength ys v of
                                                    Refl -> case boundArgLen ps recs positions of
                                                        Refl -> case cutoffArgLen Zero (lamsLen depth fieldsBs) ps of
                                                            Refl -> case appSLNil branch of
                                                                Refl -> case lenRecursiveArgs recs f branch of
                                                                    Refl ->
                                                                        let pre = recursiveArgs recs f branch
                                                                            sub = openCallArgs sig rt gt b branch ambient f recs df kb (toCallArgs ih) fieldSub
                                                                         in openDataPremiseResult sig rt gt orig res pre ambient (premise gt (appSL pre ambient) (worldHere wd) sub)

-- | Use the related trailing arguments to construct the source branch context.
openConstructorTrailLeaf ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (cbs :: List LamB) (result :: Ty) (g :: List Entry) (source :: List Entry) (ambient :: SubList) ->
    foreach (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig source ts ks [] ->
    LogicalRuntimeType sig source L0 (tConApp d ts) ->
    LogicalRuntimeType sig source L0 (arrsTy cbs result) ->
    SemSub sig rt g ambient source ->
    FixAltsShape d (tConApp d ts) (lamsLen Zero cbs) cs alts ->
    HasType sig source (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs result)) ->
    DataPremises (FieldKinds sig) (BranchOpenIH sig rt) (lamsLen (Succ Zero) cbs) (arrsTy cbs result) result (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : source)) alts ->
    OpenBuildLeaf
        sig
        rt
        g
        ambient
        (actTyAt (lenEntries g) Zero ambient (tConApp d ts))
        a
        tm
        mp
        dom
        (telLift (Succ Zero) cbs)
        q
        r
        alts
        (skelsAct sig rt (lenEntries g) ambient cbs)
        (skel0 sig rt (actTyAt (lenEntries g) Zero ambient result))
        ( OpenDataView
            sig
            rt
            d
            (actTysAt (lenEntries g) Zero ambient ts)
            (Red0ListO sig rt (instOpenSkels (OpenKept sig rt d ks (actTysAt (lenEntries g) Zero ambient ts)) (declBases sig rt d)))
            (declCodes sig rt d)
            (OpenCallAt sig rt (skArrs (skelsAct sig rt (lenEntries g) ambient cbs) (skel0 sig rt (actTyAt (lenEntries g) Zero ambient result))) ambient a tm mp dom (telLift (Succ Zero) cbs) q r alts)
        )
openConstructorTrailLeaf sig rt d ks ts cbs result g source ambient a dom tm mp q r alts tmA mfA mpA ws ls rsig ld lka kd karr ss shape df bodies wd (Is v) _ delayed target final given dt =
    case wd of
        World we1 _ _ _ -> case worldWk wd of
            Is w1 -> case worldTarget g wd of
                Is first ->
                    let n0 = lenEntries g
                        n1 = lenEntries first
                        sourceDom = tConApp d ts
                        sourceRec = arrsTy cbs result
                        sourceTy = TArr tmA mfA mpA sourceDom sourceRec
                        sourceBs = telLift (Succ Zero) cbs
                        orig = dataFix a dom tm mp sourceBs q r alts
                        depth = lamsLen (Succ Zero) cbs
                        wArgs = actTysAt n0 Zero ambient ts
                        sks = skelsAct sig rt n0 ambient cbs
                        skB = skel0 sig rt (actTyAt n0 Zero ambient result)
                        skRec = skArrs sks skB
                        kdom0 = logicalRuntimeSubstList sig g source ambient [] sourceDom (semSubToSubOk ss) kd
                        karr0 = logicalRuntimeSubstList sig g source ambient [] sourceRec (semSubToSubOk ss) karr
                        kres = arrsRuntimeCod cbs karr
                        kres0 = logicalRuntimeSubstList sig g source ambient [] result (semSubToSubOk ss) kres
                        dummy = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                        ambient1 = wkSL w1 ambient
                        f1 = actEAt n1 Zero ambient1 orig
                        ss1 = semSubWk sig rt rsig g source ambient wd ss
                        kd1 = logicalRuntimeSubstList sig first source ambient1 [] sourceDom (semSubToSubOk ss1) kd
                        args1 = actTysAt n1 Zero ambient1 ts
                     in case delayed (worldHere wd) of
                            ODVConstructor _ _ _ _ _ _ _ _ _ _ dv _ related ->
                                case wkActTy g Zero ambient sourceDom we1 of
                                    Refl -> case skelWkRuntime sig rt rsig w1 g (actTyAt n0 Zero ambient sourceDom) wd kdom0 of
                                        Refl -> case wkActTys g ambient ts wd of
                                            Refl -> case actTyAtConApp n0 Zero ambient d ts of
                                                Refl -> case skel0ConAppEq sig rt d wArgs ld of
                                                    Refl -> case actTyAtConApp n1 Zero ambient1 d ts of
                                                        Refl -> case actTysAtNil n1 Zero ambient1 of
                                                            Refl ->
                                                                let startSub = SSCons ss1 (SemHitO (HitTerm (Is v) dv) LTHTerm (SPTerm (R1Base kd1 related)))
                                                                 in case openTrailSub sig rt rsig source g ambient (ETerm sourceDom : source) first ambient1 SLNil v f1 cbs result karr (worldHere wd) (invStep sig rt rsig g ambient g ambient Zero dummy v wd (invBase sig rt g source ambient ss)) startSub given of
                                                                        OpenTrailSub wd2 (Is ys) len eqFinal tailSub -> case wd2 of
                                                                            World we2 _ _ _ -> case worldWk wd2 of
                                                                                Is w2 ->
                                                                                    let n2 = lenEntries target
                                                                                        both = worldComp wd2 wd
                                                                                        w = compWk w2 w1
                                                                                        ambient2 = wkSL w ambient
                                                                                        v2 = wkEAt w2 Zero v
                                                                                        f2 = actEAt n2 Zero ambient2 orig
                                                                                        args2 = actTysAt n2 Zero ambient2 ts
                                                                                        kept2 = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args2))
                                                                                        q2 = actTyAt n2 (Succ depth) ambient2 q
                                                                                        r2 = actTyAt n2 (Succ depth) ambient2 r
                                                                                        alts2 = actStructuralAlts n2 depth ambient2 alts
                                                                                        width = lamsLen Zero sourceBs
                                                                                        syntax = lamsE (shiftLamBs (Succ Zero) sourceBs) (ECase q (EVar width) r (dataFixAlts width alts))
                                                                                        step2 = unfoldTrailO @sig target ambient2 a tm mp dom syntax
                                                                                        ss2 = semSubWk sig rt rsig g source ambient both ss
                                                                                        df2 = hasTypeSubstList sig target source ambient2 [] orig (semSubToSubOk ss2) df
                                                                                        kb2 = logicalRuntimeSubstList sig target source ambient2 [] sourceRec (semSubToSubOk ss2) karr
                                                                                        la2 = logicalKArgsSubstList sig target source ambient2 ts ks [] (semSubToSubOk ss2) lka
                                                                                     in case wkActE first Zero ambient1 orig we2 of
                                                                                            Refl -> case wkTrailSub w2 w1 ambient of
                                                                                                Refl -> case len of
                                                                                                    Refl -> case lamsLenSucc Zero cbs of
                                                                                                        Refl -> case lamsLenTelLift Zero (Succ Zero) cbs of
                                                                                                            Refl ->
                                                                                                                let castCase = openCaseAfterArguments n2 final ys v2 f2 ambient2 (lamsLen Zero (telLift (Succ Zero) cbs)) q r alts (sym eqFinal) Refl (fixAltScope (lamsLen Zero cbs) alts shape)
                                                                                                                 in case both of
                                                                                                                        World we _ _ _ -> case wkActTy g Zero ambient sourceDom we of
                                                                                                                            Refl -> case skelWkRuntime sig rt rsig w g (actTyAt n0 Zero ambient sourceDom) both kdom0 of
                                                                                                                                Refl -> case wkActTys g ambient ts both of
                                                                                                                                    Refl -> case actTyAtConApp n2 Zero ambient2 d ts of
                                                                                                                                        Refl -> case skel0ConAppEq sig rt d args2 ld of
                                                                                                                                            Refl -> case skelOpenTypeAtWorld sig rt rsig g ambient sourceRec both karr0 of
                                                                                                                                                Refl -> case skelArrs sig rt n0 ambient cbs result of
                                                                                                                                                    Refl -> case skelOpenTypeAtWorld sig rt rsig g ambient result both kres0 of
                                                                                                                                                        Refl -> case actTyAtArr n2 Zero ambient2 tmA mfA mpA sourceDom sourceRec of
                                                                                                                                                            Refl -> case actTysAtNil n2 Zero ambient2 of
                                                                                                                                                                Refl -> case delayed wd2 of
                                                                                                                                                                    ODVConstructor j ct ord xs kos es codes pos fields ih dv2 forced related2 -> case stepTarget sig target f2 step2 of
                                                                                                                                                                        Is lam ->
                                                                                                                                                                            castOpenRed
                                                                                                                                                                                sig
                                                                                                                                                                                rt
                                                                                                                                                                                skB
                                                                                                                                                                                target
                                                                                                                                                                                castCase
                                                                                                                                                                                ( openStructuralCase
                                                                                                                                                                                    sig
                                                                                                                                                                                    rt
                                                                                                                                                                                    target
                                                                                                                                                                                    d
                                                                                                                                                                                    args2
                                                                                                                                                                                    kept2
                                                                                                                                                                                    (skel0 sig rt (actTyAt n2 Zero ambient2 sourceRec))
                                                                                                                                                                                    (skel0 sig rt (actTyAt n2 Zero ambient2 result))
                                                                                                                                                                                    ys
                                                                                                                                                                                    f2
                                                                                                                                                                                    lam
                                                                                                                                                                                    q2
                                                                                                                                                                                    r2
                                                                                                                                                                                    alts2
                                                                                                                                                                                    ws
                                                                                                                                                                                    (worldNoCoer both)
                                                                                                                                                                                    ld
                                                                                                                                                                                    (actFixAltsShape n2 (lamsLen Zero cbs) ambient2 sourceDom alts shape)
                                                                                                                                                                                    ( openDataTrailBody
                                                                                                                                                                                        sig
                                                                                                                                                                                        rt
                                                                                                                                                                                        d
                                                                                                                                                                                        ks
                                                                                                                                                                                        ts
                                                                                                                                                                                        sourceRec
                                                                                                                                                                                        result
                                                                                                                                                                                        depth
                                                                                                                                                                                        (telCtx sourceBs (ETerm sourceDom : source))
                                                                                                                                                                                        target
                                                                                                                                                                                        ambient2
                                                                                                                                                                                        f2
                                                                                                                                                                                        ys
                                                                                                                                                                                        v2
                                                                                                                                                                                        alts
                                                                                                                                                                                        ws
                                                                                                                                                                                        ls
                                                                                                                                                                                        rsig
                                                                                                                                                                                        ld
                                                                                                                                                                                        la2
                                                                                                                                                                                        kb2
                                                                                                                                                                                        df2
                                                                                                                                                                                        both
                                                                                                                                                                                        Refl
                                                                                                                                                                                        tailSub
                                                                                                                                                                                        bodies
                                                                                                                                                                                    )
                                                                                                                                                                                    j
                                                                                                                                                                                    ct
                                                                                                                                                                                    ord
                                                                                                                                                                                    xs
                                                                                                                                                                                    kos
                                                                                                                                                                                    es
                                                                                                                                                                                    codes
                                                                                                                                                                                    pos
                                                                                                                                                                                    fields
                                                                                                                                                                                    (unwrapCallIhs ih)
                                                                                                                                                                                    (Is v2)
                                                                                                                                                                                    dv2
                                                                                                                                                                                    forced
                                                                                                                                                                                    related2
                                                                                                                                                                                    (castOpenType castCase dt)
                                                                                                                                                                                )

-- | Remove the world-indexed wrapper for the actual recursive field calls.
unwrapCallIhs ::
    All2 (DirectIH (CastIH sig g ty (OpenCallAt sig rt sk ambient a tm mp dom bs q r alts w g))) ps es ->
    All2
        ( DirectIH
            ( CastIH
                sig
                g
                ty
                ( OpenCall
                    sig
                    rt
                    sk
                    g
                    (actEAt (lenEntries g) Zero (wkSL w ambient) (dataFix a dom tm mp bs q r alts))
                    (OpenTrailUnfold (actEAt (lenEntries g) Zero (wkSL w ambient) (dataFix a dom tm mp bs q r alts)) g (wkSL w ambient) tm mp dom (StructuralBody bs q r alts))
                )
            )
        )
        ps
        es
unwrapCallIhs ANil2 = ANil2
unwrapCallIhs (ACons2 (AtOther neq) rest) = ACons2 (AtOther neq) (unwrapCallIhs rest)
unwrapCallIhs (ACons2 (AtSelf (CastIH run)) rest) =
    ACons2 (AtSelf (CastIH (\e c dt -> case run e c dt of OpenCallAt out -> out))) (unwrapCallIhs rest)

-- | Start induction in the world that supplies the initial scrutinee.
reduceOpenCurriedTrail ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (cbs :: List LamB) (result :: Ty) (g :: List Entry) (source :: List Entry) (ambient :: SubList) ->
    foreach (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) (v :: Expr) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig source ts ks [] ->
    LogicalRuntimeType sig source L0 (tConApp d ts) ->
    LogicalRuntimeType sig source L0 (arrsTy cbs result) ->
    SemSub sig rt g ambient source ->
    World sig WkId g g ->
    FixAltsShape d (tConApp d ts) (lamsLen Zero cbs) cs alts ->
    HasType sig source (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs result)) ->
    DataPremises (FieldKinds sig) (BranchOpenIH sig rt) (lamsLen (Succ Zero) cbs) (arrsTy cbs result) result (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : source)) alts ->
    HasType sig g v (tConApp d (actTysAt (lenEntries g) Zero ambient ts)) ->
    MuDataO
        sig
        rt
        d
        (Red0ListO sig rt (instOpenSkels (OpenKept sig rt d ks (actTysAt (lenEntries g) Zero ambient ts)) (declBases sig rt d)))
        (declCodes sig rt d)
        g
        v ->
    OpenCallAt sig rt (skArrs (skelsAct sig rt (lenEntries g) ambient cbs) (skel0 sig rt (actTyAt (lenEntries g) Zero ambient result))) ambient a tm mp dom (telLift (Succ Zero) cbs) q r alts WkId g v
reduceOpenCurriedTrail sig rt d ks ts cbs result g source ambient a dom tm mp q r alts tmA mfA mpA v ws ls rsig ld lka kd kb ss self shape df bodies dv mu =
    let n = lenEntries g
        args = actTysAt n Zero ambient ts
        kept = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args))
        bs = telLift (Succ Zero) cbs
        rec = arrsTy cbs result
        sourceDom = tConApp d ts
        sks = skelsAct sig rt n ambient cbs
        skB = skel0 sig rt (actTyAt n Zero ambient result)
        paired = pairedOpenTrail sig rt n ambient (Succ Zero) cbs
     in case lamsLenTelLift Zero (Succ Zero) cbs of
            Refl -> case actTyAtConApp n Zero ambient d ts of
                Refl -> case inductTrailDataO
                    sig
                    g
                    d
                    args
                    ws
                    ( \wd (Is i) (Is e) rel -> case worldWk wd of
                        Is w -> monoAtRed0List sig rt (instOpenSkels kept (declBases sig rt d)) i w g e wd rel
                    )
                    ( buildCurriedTrailO
                        sig
                        rt
                        g
                        source
                        ambient
                        sourceDom
                        rec
                        a
                        dom
                        tm
                        mp
                        bs
                        q
                        r
                        alts
                        tmA
                        mfA
                        mpA
                        sks
                        skB
                        ws
                        rsig
                        paired
                        ss
                        df
                        (openConstructorTrailLeaf sig rt d ks ts cbs result g source ambient a dom tm mp q r alts tmA mfA mpA ws ls rsig ld lka kd kb ss shape df bodies)
                    )
                    ( buildCurriedTrailO
                        sig
                        rt
                        g
                        source
                        ambient
                        sourceDom
                        rec
                        a
                        dom
                        tm
                        mp
                        bs
                        q
                        r
                        alts
                        tmA
                        mfA
                        mpA
                        sks
                        skB
                        ws
                        rsig
                        paired
                        ss
                        df
                        (neutralTrailLeaf sig rt g ambient (tConApp d args) a dom tm mp bs q r alts sks skB (fixAltScope (lamsLen Zero cbs) alts shape))
                    )
                    mu of
                    FutureCastIH run -> run self (Is v) (Is CSNone) dv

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

-- | The open fundamental theorem at an ordinary curried structural fixed point.
fixDataFundOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (cbs :: List LamB) (result :: Ty) (g :: List Entry) (source :: List Entry) (ambient :: SubList) ->
    foreach (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig source ts ks [] ->
    LogicalRuntimeType sig source L0 (tConApp d ts) ->
    LogicalRuntimeType sig source L0 (arrsTy cbs result) ->
    SemSub sig rt g ambient source ->
    FixAltsShape d (tConApp d ts) (lamsLen Zero cbs) cs alts ->
    HasType sig source (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs result)) ->
    DataPremises (FieldKinds sig) (BranchOpenIH sig rt) (lamsLen (Succ Zero) cbs) (arrsTy cbs result) result (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : source)) alts ->
    Red0O
        sig
        rt
        (skel0 sig rt (actTyAt (lenEntries g) Zero ambient (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs result))))
        g
        (actEAt (lenEntries g) Zero ambient (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts))
fixDataFundOpen sig rt d ks ts cbs result g source ambient a dom tm mp q r alts tmA mfA mpA ws ls rsig ld lka kd kb ss shapes df bodies =
    let n = lenEntries g
        sourceDom = tConApp d ts
        sourceRec = arrsTy cbs result
        bs = telLift (Succ Zero) cbs
        width = lamsLen Zero bs
        body = lamsE (shiftLamBs (Succ Zero) bs) (ECase q (EVar width) r (dataFixAlts width alts))
        orig = dataFix a dom tm mp bs q r alts
        f0 = actEAt n Zero ambient orig
        step0 = unfoldTrailO @sig g ambient a tm mp dom body
        dom0 = actTyAt n Zero ambient sourceDom
        rec0 = actTyAt n Zero ambient sourceRec
        args0 = actTysAt n Zero ambient ts
        kd0 = logicalRuntimeSubstList sig g source ambient [] sourceDom (semSubToSubOk ss) kd
        kb0 = logicalRuntimeSubstList sig g source ambient [] sourceRec (semSubToSubOk ss) kb
     in case actTyAtArr n Zero ambient tmA mfA mpA sourceDom sourceRec of
            Refl -> case skel0Arr sig rt tmA (actTyAt n Zero ambient mfA) (actTyAt n Zero ambient mpA) dom0 rec0 of
                Refl -> case actTyAtConApp n Zero ambient d ts of
                    Refl -> case skel0ConAppEq sig rt d args0 ld of
                        Refl -> case stepTarget sig g f0 step0 of
                            il@(Is (ELam tm0 mp0 d0 b0)) ->
                                RedArrO
                                    il
                                    (AVBareLam (Is tm0) (Is mp0) (Is d0) (Is b0) (StarStep step0 StarRefl))
                                    ( \wd (Is v) dapp mu -> case wd of
                                        World we _ _ _ -> case worldWk wd of
                                            Is w -> case worldTarget g wd of
                                                Is first ->
                                                    let n1 = lenEntries first
                                                        ambient1 = wkSL w ambient
                                                        f1 = actEAt n1 Zero ambient1 orig
                                                        step1 = unfoldTrailO @sig first ambient1 a tm mp dom body
                                                        args1 = actTysAt n1 Zero ambient1 ts
                                                        ss1 = semSubWk sig rt rsig g source ambient wd ss
                                                     in case wkActE g Zero ambient orig we of
                                                            Refl -> case stepUnique (stepWkChain sig Zero w f0 (wkOkChain w g (worldOk wd)) step0) step1 of
                                                                Refl -> case wkActTy g Zero ambient sourceRec we of
                                                                    Refl -> case skelWkRuntime sig rt rsig w g rec0 wd kb0 of
                                                                        Refl -> case skelArrs sig rt n1 ambient1 cbs result of
                                                                            Refl -> case wkActTy g Zero ambient sourceDom we of
                                                                                Refl -> case skelWkRuntime sig rt rsig w g dom0 wd kd0 of
                                                                                    Refl -> case actTyAtConApp n1 Zero ambient1 d ts of
                                                                                        Refl -> case skel0ConAppEq sig rt d args1 ld of
                                                                                            Refl -> case actTyAtArr n1 Zero ambient1 tmA mfA mpA sourceDom sourceRec of
                                                                                                Refl -> case activeFixNotCast n1 ambient1 a dom tm mp body of
                                                                                                    Refl -> case stepTarget sig first f1 step1 of
                                                                                                        Is lam1 ->
                                                                                                            let df1 = hasTypeSubstList sig first source ambient1 [] orig (semSubToSubOk ss1) df
                                                                                                                dl1 = preserveNcs sig first ws f1 lam1 df1 (NCSStep Refl step1 NCSRefl)
                                                                                                             in case wkSLId ambient1 of
                                                                                                                    Refl -> case reduceOpenCurriedTrail sig rt d ks ts cbs result first source ambient1 a dom tm mp q r alts tmA mfA mpA v ws ls rsig ld lka kd kb ss1 (worldHere wd) shapes df bodies (argOfArrow dl1 dapp) mu of
                                                                                                                        OpenCallAt (OpenCall _ red) -> red
                                    )

-- | The instantiated runtime skeleton is preserved in a future world.
skelOpenTypeAtWorld ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (t :: Ty) ->
    World sig w gt g ->
    LogicalRuntimeType sig g L0 (actTyAt (lenEntries g) Zero sl t) ->
    skel0 sig rt (actTyAt (lenEntries gt) Zero (wkSL w sl) t) :~: skel0 sig rt (actTyAt (lenEntries g) Zero sl t)
skelOpenTypeAtWorld sig rt rsig g sl t wd k = case wd of
    World we _ _ _ -> case worldWk wd of
        Is w -> case wkActTy g Zero sl t we of
            Refl -> skelWkRuntime sig rt rsig w g (actTyAt (lenEntries g) Zero sl t) wd k

-- | Use the same typed expression after rewriting its syntax.
castOpenType :: e :~: f -> HasType sig g e t -> HasType sig g f t
castOpenType Refl dt = dt

-- | Use the case relation at the expression before the syntax rewrite.
castOpenRed :: foreach (sig :: Sig) (rt :: RoleTable) (sk :: SkelTy) (g :: List Entry) -> e :~: f -> Red0O sig rt sk g f -> Red0O sig rt sk g e
castOpenRed _ _ _ _ Refl red = red
