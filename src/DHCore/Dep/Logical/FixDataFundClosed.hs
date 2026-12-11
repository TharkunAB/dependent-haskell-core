{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Derive the closed branch reducer from the branch typing induction hypotheses.
module DHCore.Dep.Logical.FixDataFundClosed (BranchClosedIH (..), fixDataFundClosed) where

import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Logical.FixDataAct (
    actDataFix,
    actStructuralAlts (..),
    recursiveArgs (..),
 )
import DHCore.Dep.Logical.FixDataApplication (ClosedCall (..))
import DHCore.Dep.Logical.FixDataBranch (FieldSpineTyping (..))
import DHCore.Dep.Logical.FixDataCaseClosed (ClosedBodyAt, closedStructuralCase)
import DHCore.Dep.Logical.FixDataClosed (TypedTrailLeafC, trailCallC)
import DHCore.Dep.Logical.FixDataFieldSem (closedSlotValues, ordinarySlots)
import DHCore.Dep.Logical.FixDataFieldSub (FieldKinds, closeDataFields)
import DHCore.Dep.Logical.FixDataFields (FixAltsShape, actFixAltsShape, fixAltScope)
import DHCore.Dep.Logical.FixDataForce (CastIH (..), ForcedFields, inductTypedData)
import DHCore.Dep.Logical.FixDataHypSub (closeCallArgs, lenRecursiveArgs)
import DHCore.Dep.Logical.FixDataInduction (DirectIH)
import DHCore.Dep.Logical.FixDataPremise (closeDataPremise)
import DHCore.Dep.Logical.FixDataPremises (ChosenPremise (..), DataPremises, appSLNil, boundArgLen, cutoffArgLen, selectPremise, toCallArgs, unactLamArgs)
import DHCore.Dep.Logical.FixDataSteps (UnfoldedDataFixAt, bindArg (..), bindArgs (..), bindArgsAppend, lenBindArgs, scrutineeLength, unfoldDataFixAt)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, dataFix (..), dataFixAlts (..))
import DHCore.Dep.Logical.FixDataTrail (ClosedTrailArgsSub (..), PairedTrail (..), appendScrutinee, argOfArrow, closeTrailArgsSub, shiftLiftTrail)
import DHCore.Dep.Logical.FixNat (appSL (..), arrsTy (..), arrsTyClose, closeCbs (..), lamsLenClose, lamsLenShift, lamsLenSucc, lamsLenTelLift, skArrs (..), skel0Arr, skelArrsTy, skels (..), telLiftClose)
import DHCore.Dep.Logical.FixNatAct (closeLamBsAct, lamsLenAct)
import DHCore.Dep.Logical.FixNatFund (ClosedIH)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsE (..), lamsLen (..), shiftLamBs (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.NbE (ArrVal (..), CloseSub (..), InterpFields, MuData, Red0, Red0List, Red1 (..), RedArr (..), SemHit (..), SubList (..), closeE (..), closeEntryAtTerm, closeHasType, closeLogicalKArgs, closeLogicalRuntime, closeT (..), closeTAt (..), closeTAtArr, closeTAtConApp, closeTs (..), closeTsAtNil, skel0ConAppEq)
import DHCore.Dep.Logical.Open.Steps (CastStack (..), preserveNcs)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (CompiledSlotsRes (..), PosCode, SkelTy (..), declBases (..), declCodes (..), evalCompiledSlots, instOpenSkels (..), keepParamList (..), lenSig (..), skel0 (..), skelUsWith (..))
import DHCore.Dep.Logical.SubAction (actTyAt (..), closeEAtEq, closeTAtEq, lenSL (..))
import DHCore.Dep.Logical.Typing (Level (L0), LogicalKArgs, LogicalRuntimeType)
import DHCore.Dep.Sig (Decl (..), Is (..), Lookup, RoleTable, Sig, lookupUnique, rolesOf (..))
import DHCore.Dep.Step (stepTarget)
import DHCore.Dep.Syntax (Expr (..), Kind, RArg, SlotTag, TermMode, Ty (..), shiftRepl (..), substE (..), substTy (..), tConApp (..), termRepl (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), NonCastSteps (..), RolesSig, Star (..), WfSig)
import Data.List.Dependent.All (All2)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Each logical body has its closed fundamental induction hypothesis.
newtype BranchClosedIH sig rt g e a = BranchClosedIH (ClosedIH sig rt g e a)

-- | The kept parameters in a closed interpretation of a datatype.
type ClosedKept sig rt d ks ts = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts))

-- | Evaluate the body with the trailing substitution already in place.
closedDataTrailBody ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (b :: Ty) (res :: Ty) (depth :: Nat) (ctx :: List Entry) (ambient :: SubList) (f :: Expr) (ys :: SubList) (v :: Expr) (alts :: List DataFixAlt) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig [] (closeTs ambient ts) ks [] ->
    LogicalRuntimeType sig [] L0 (closeT ambient b) ->
    HasType sig [] f (TArr m mf mp (tConApp d (closeTs ambient ts)) (closeT ambient b)) ->
    Succ (lenSL ys) :~: depth ->
    CloseSub sig rt ctx (appSL ys (bindArg v ambient)) ->
    DataPremises (FieldKinds sig) (BranchClosedIH sig rt) depth b res ctx alts ->
    ClosedBodyAt v sig rt (skel0 sig rt (closeT ambient b)) (skel0 sig rt (closeT ambient res)) ys d (closeTs ambient ts) (ClosedKept sig rt d ks (closeTs ambient ts)) cs f lam (actStructuralAlts Zero depth ambient alts)
closedDataTrailBody sig rt d ks ts b res depth ctx ambient f ys v alts ws ls rsig ld lka kb df depthEq tailSub premises _ ps _ fs recs _ j slots lcon at dv related ok lcode fields ih (FieldSpineTyping typed) positions fieldChoice lamArgs =
    case depthEq of
        Refl -> case selectPremise Zero depth ambient alts premises at of
            ChosenPremise (Is fieldsBs) (Is orig) kinds (BranchClosedIH premise) ->
                let args = closeTs ambient ts
                    kept = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args))
                    pref = appSL ys (bindArg v SLNil)
                    branch = bindArgs fs pref
                 in case evalCompiledSlots sig rt d j ks args slots [] [] fs ws ls rsig ld lcon lka ok of
                        CompiledSlotsRes _ atCode codeMatch -> case lookupUnique lcode atCode of
                            Refl ->
                                let fieldValues = closedSlotValues sig rt d kept (ordinarySlots fieldChoice) ok codeMatch fields
                                    fieldSub = closeDataFields sig rt ctx ys v f ambient fieldsBs fs kinds typed fieldValues tailSub
                                 in case appendScrutinee ys v ambient of
                                        Refl -> case bindArgsAppend fs pref ambient of
                                            Refl -> case lenBindArgs pref fieldsBs fs (unactLamArgs Zero depth ambient fieldsBs lamArgs) of
                                                Refl -> case scrutineeLength ys v of
                                                    Refl -> case boundArgLen ps recs positions of
                                                        Refl -> case cutoffArgLen Zero (lamsLen depth fieldsBs) ps of
                                                            Refl -> case appSLNil branch of
                                                                Refl -> case lenRecursiveArgs recs f branch of
                                                                    Refl -> closeDataPremise sig rt orig res (recursiveArgs recs f branch) ambient (closeCallArgs sig rt b branch ambient f recs df kb (toCallArgs ih) fieldSub) premise

-- | Interpret the branch with recursive hypotheses at the full curried result.
type ClosedTrailCase sig rt d args env codes f tm mp dom bs q r alts sks skB =
    forall v.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    InterpFields sig env (MuData sig rt d env codes) cs es ->
    All2 (DirectIH (CastIH sig [] (tConApp d args) (ClosedCall sig rt (skArrs sks skB) f (UnfoldedDataFixAt f tm mp dom bs q r alts)))) cs es ->
    Is v ->
    HasType sig [] v (tConApp d args) ->
    ForcedFields sig [] d v j ord es ->
    MuData sig rt d env codes v ->
    TypedTrailLeafC
        sig
        rt
        (bindArg v (bindArg f SLNil))
        (shiftLamBs (Succ Zero) bs)
        sks
        skB
        (ECase q (EVar (lamsLen Zero bs)) r (dataFixAlts (lamsLen Zero bs) alts))

-- | The recursive inputs come from the original datatype relation.
reduceTrailDataC ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List Ty) (f :: Expr) (tm :: TermMode) (mp :: Ty) (dom :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (w :: Expr) ->
    foreach (sks :: List SkelTy) (skB :: SkelTy) ->
    WfSig sig ->
    PairedTrail (shiftLamBs (Succ Zero) bs) sks ->
    NonCastSteps sig [] f (UnfoldedDataFixAt f tm mp dom bs q r alts) ->
    HasType sig [] (UnfoldedDataFixAt f tm mp dom bs q r alts) (TArr m mf mult (tConApp d args) res) ->
    HasType sig [] w (tConApp d args) ->
    ClosedTrailCase sig rt d args env codes f tm mp dom bs q r alts sks skB ->
    MuData sig rt d env codes w ->
    ClosedCall sig rt (skArrs sks skB) f (UnfoldedDataFixAt f tm mp dom bs q r alts) w
reduceTrailDataC sig rt d args f tm mp dom bs q r alts w sks skB ws paired unfold dl dw leaf input =
    case inductTypedData
        sig
        d
        args
        ws
        ( \j ts ord xs kos es cs pos ifs ihs iv@(Is v) dv forced related ->
            trailCallC
                sig
                rt
                f
                dom
                tm
                mp
                bs
                q
                r
                alts
                v
                sks
                skB
                ws
                paired
                unfold
                (TyApp dl dv)
                (leaf j ts ord xs kos es cs pos ifs ihs iv dv forced related)
        )
        input of
        CastIH run -> run (Is w) (Is CSNone) dw

-- | One closed argument skeleton accompanies every trailing binder.
pairedClosedTrail :: foreach (sig :: Sig) (rt :: RoleTable) (k :: Nat) (bs :: List LamB) -> PairedTrail (shiftLamBs k (telLift k bs)) (skels sig rt bs)
pairedClosedTrail _ _ _ [] = TrailEnd
pairedClosedTrail sig rt k (MkLamB _ _ _ : bs) = TrailNext (pairedClosedTrail sig rt (Succ k) bs)

-- | Use the actual related arguments to form the selected branch substitution.
closedFullTrailCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (cbs :: List LamB) (result :: Ty) (g :: List Entry) (ambient :: SubList) ->
    foreach (f :: Expr) (tm :: TermMode) (mp :: Ty) (dom :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig [] (closeTs ambient ts) ks [] ->
    LogicalRuntimeType sig [] L0 (tConApp d (closeTs ambient ts)) ->
    LogicalRuntimeType sig [] L0 (closeT ambient (arrsTy cbs result)) ->
    LogicalRuntimeType sig [] L0 (arrsTy (closeCbs Zero ambient cbs) (closeT ambient result)) ->
    HasType sig [] f (TArr m mf mult (tConApp d (closeTs ambient ts)) (closeT ambient (arrsTy cbs result))) ->
    CloseSub sig rt g ambient ->
    FixAltsShape d (tConApp d (closeTs ambient ts)) (lamsLen Zero cbs) cs (actStructuralAlts Zero (lamsLen (Succ Zero) cbs) ambient alts) ->
    DataPremises (FieldKinds sig) (BranchClosedIH sig rt) (lamsLen (Succ Zero) cbs) (arrsTy cbs result) result (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : g)) alts ->
    ClosedTrailCase
        sig
        rt
        d
        (closeTs ambient ts)
        (Red0List sig rt (instOpenSkels (ClosedKept sig rt d ks (closeTs ambient ts)) (declBases sig rt d)))
        (declCodes sig rt d)
        f
        tm
        mp
        dom
        (telLift (Succ Zero) (closeCbs Zero ambient cbs))
        q
        r
        (actStructuralAlts Zero (lamsLen (Succ Zero) cbs) ambient alts)
        (skels sig rt (closeCbs Zero ambient cbs))
        (skel0 sig rt (closeT ambient result))
closedFullTrailCase sig rt d ks ts cbs result g ambient f tm mp dom q r alts ws ls rsig ld lka kd kb karr df cs shapes bodies j ts1 ord xs kos es codes pos fields ih iv@(Is v) dv forced related final given dt =
    let args = closeTs ambient ts
        kept = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args))
        source = tConApp d ts
        closedBs = closeCbs Zero ambient cbs
        bs = telLift (Succ Zero) closedBs
        sks = skels sig rt closedBs
        skB = skel0 sig rt (closeT ambient result)
        depth = lamsLen (Succ Zero) cbs
        alts' = actStructuralAlts Zero depth ambient alts
        t = lamsLen Zero bs
        cas = ECase q (EVar t) r (dataFixAlts t alts')
        lam =
            ELam
                tm
                (substTy Zero (termRepl f) mp)
                (substTy Zero (termRepl f) dom)
                (substE (Succ Zero) (shiftRepl Zero (termRepl f)) (lamsE (shiftLamBs (Succ Zero) bs) cas))
     in case shiftLiftTrail (Succ Zero) closedBs of
            Refl -> case closeEntryAtTerm Zero ambient source of
                Refl -> case closeTAtConApp Zero ambient d ts of
                    Refl -> case skel0ConAppEq sig rt d args ld of
                        Refl ->
                            let sourceSub = CSCons cs (SHTerm iv dv (R1Base kd related))
                             in case closeTrailArgsSub sig rt (ETerm source : g) ambient SLNil v f cbs result karr sourceSub given of
                                    ClosedTrailArgsSub (Is ys) len Refl tailSub -> case len of
                                        Refl -> case lamsLenSucc Zero cbs of
                                            Refl -> case lamsLenTelLift Zero (Succ Zero) closedBs of
                                                Refl -> case lamsLenCloseCbs Zero ambient cbs of
                                                    Refl -> case closeEAtEq Zero (appSL ys (bindArg v (bindArg f SLNil))) (ECase q (EVar (lenSL ys)) r (dataFixAlts (lenSL ys) (actStructuralAlts Zero (Succ (lenSL ys)) ambient alts))) of
                                                        Refl -> case skelArrsTy sig rt closedBs (closeT ambient result) of
                                                            Refl -> case arrsTyClose Zero ambient cbs result of
                                                                Refl ->
                                                                    closedStructuralCase
                                                                        sig
                                                                        rt
                                                                        d
                                                                        args
                                                                        kept
                                                                        (skArrs sks skB)
                                                                        skB
                                                                        ys
                                                                        f
                                                                        lam
                                                                        q
                                                                        r
                                                                        alts'
                                                                        ws
                                                                        ld
                                                                        shapes
                                                                        ( closedDataTrailBody
                                                                            sig
                                                                            rt
                                                                            d
                                                                            ks
                                                                            ts
                                                                            (arrsTy cbs result)
                                                                            result
                                                                            depth
                                                                            (telCtx (telLift (Succ Zero) cbs) (ETerm source : g))
                                                                            ambient
                                                                            f
                                                                            ys
                                                                            v
                                                                            alts
                                                                            ws
                                                                            ls
                                                                            rsig
                                                                            ld
                                                                            lka
                                                                            kb
                                                                            df
                                                                            Refl
                                                                            tailSub
                                                                            bodies
                                                                        )
                                                                        j
                                                                        ts1
                                                                        ord
                                                                        xs
                                                                        kos
                                                                        es
                                                                        codes
                                                                        pos
                                                                        fields
                                                                        ih
                                                                        iv
                                                                        dv
                                                                        forced
                                                                        related
                                                                        dt

-- | The closed fundamental theorem at an ordinary curried structural fixed point.
fixDataFundClosed ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (cbs :: List LamB) (result :: Ty) (g :: List Entry) (ambient :: SubList) ->
    foreach (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalKArgs sig g ts ks [] ->
    LogicalRuntimeType sig g L0 (tConApp d ts) ->
    LogicalRuntimeType sig g L0 (arrsTy cbs result) ->
    CloseSub sig rt g ambient ->
    FixAltsShape d (tConApp d ts) (lamsLen Zero cbs) cs alts ->
    HasType sig g (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs result)) ->
    DataPremises (FieldKinds sig) (BranchClosedIH sig rt) (lamsLen (Succ Zero) cbs) (arrsTy cbs result) result (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : g)) alts ->
    Red0
        sig
        rt
        (skel0 sig rt (closeT ambient (TArr tmA mfA mpA (tConApp d ts) (arrsTy cbs result))))
        (closeE ambient (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts))
fixDataFundClosed sig rt d ks ts cbs result g ambient a dom tm mp q r alts tmA mfA mpA ws ls rsig ld lka kd kb cs shape df bodies =
    let sourceDom = tConApp d ts
        rec = arrsTy cbs result
        bs = telLift (Succ Zero) cbs
        orig = dataFix a dom tm mp bs q r alts
        t = TArr tmA mfA mpA sourceDom rec
        closedBs = closeCbs Zero ambient cbs
        closedRes = closeT ambient result
        closedRec = closeT ambient rec
        closedTrail = telLift (Succ Zero) closedBs
        args = closeTs ambient ts
        kept = keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys args))
        sks = skels sig rt closedBs
        skB = skel0 sig rt closedRes
        a' = actTyAt Zero Zero ambient a
        dom' = actTyAt Zero (Succ Zero) ambient dom
        mp' = actTyAt Zero (Succ Zero) ambient mp
        depth = lamsLen (Succ Zero) cbs
        q' = actTyAt Zero (Succ depth) ambient q
        r' = actTyAt Zero (Succ depth) ambient r
        alts' = actStructuralAlts Zero depth ambient alts
        f' = dataFix a' dom' tm mp' closedTrail q' r' alts'
        step = unfoldDataFixAt @sig @[] a' dom' tm mp' closedTrail q' r' alts'
     in case closeCurriedDataTerm d sourceDom ambient cbs a dom tm mp q r alts shape of
            Refl -> case closeTAtArr Zero ambient tmA mfA mpA sourceDom rec of
                Refl -> case closeTAtConApp Zero ambient d ts of
                    Refl -> case closeTAtEq Zero ambient sourceDom of
                        Refl -> case closeTsAtNil Zero ambient of
                            Refl -> case skel0Arr sig rt tmA (closeT ambient mfA) (closeT ambient mpA) (tConApp d args) closedRec of
                                Refl -> case skel0ConAppEq sig rt d args ld of
                                    Refl -> case arrsTyClose Zero ambient cbs result of
                                        Refl -> case skelArrsTy sig rt closedBs closedRes of
                                            Refl -> case lamsLenSucc Zero cbs of
                                                Refl -> case stepTarget sig [] f' step of
                                                    il@(Is (ELam tm1 mp1 dom1 body)) ->
                                                        let lam = ELam tm1 mp1 dom1 body
                                                            unfold = NCSStep Refl step NCSRefl
                                                            df' = closeHasType sig rt g ambient orig t cs df
                                                            dl = preserveNcs sig [] ws f' lam df' unfold
                                                            shape' = actFixAltsShape Zero (lamsLen Zero cbs) ambient sourceDom alts shape
                                                            lka' = closeLogicalKArgs sig rt g ambient ts ks [] cs lka
                                                            kd' = closeLogicalRuntime sig rt g ambient sourceDom cs kd
                                                            kb' = closeLogicalRuntime sig rt g ambient rec cs kb
                                                         in RedArr
                                                                il
                                                                (AVBareLam (Is tm1) (Is mp1) (Is dom1) (Is body) (StarStep step StarRefl))
                                                                ( \(Is u) dapp mu ->
                                                                    case reduceTrailDataC
                                                                        sig
                                                                        rt
                                                                        d
                                                                        args
                                                                        f'
                                                                        tm
                                                                        mp'
                                                                        dom'
                                                                        closedTrail
                                                                        q'
                                                                        r'
                                                                        alts'
                                                                        u
                                                                        sks
                                                                        skB
                                                                        ws
                                                                        (pairedClosedTrail sig rt (Succ Zero) closedBs)
                                                                        unfold
                                                                        dl
                                                                        (argOfArrow dl dapp)
                                                                        (closedFullTrailCase sig rt d ks ts cbs result g ambient f' tm mp' dom' q' r' alts ws ls rsig ld lka' kd' kb' kb' df' cs shape' bodies)
                                                                        mu of
                                                                        ClosedCall _ out -> out
                                                                )

-- | Closing the independent argument types leaves the shape unchanged.
lamsLenCloseCbs :: foreach (k :: Nat) (ambient :: SubList) (bs :: List LamB) -> lamsLen k (closeCbs Zero ambient bs) :~: lamsLen k bs
lamsLenCloseCbs _ _ [] = Refl
lamsLenCloseCbs k ambient (MkLamB _ _ _ : bs) = lamsLenCloseCbs (Succ k) ambient bs

-- | Close the structural syntax and its trailing independent annotations.
closeCurriedDataTerm ::
    foreach (d :: Nat) (source :: Ty) (ambient :: SubList) (cbs :: List LamB) (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    FixAltsShape d source (lamsLen Zero cbs) cs alts ->
    closeE ambient (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts)
        :~: dataFix
                (actTyAt Zero Zero ambient a)
                (actTyAt Zero (Succ Zero) ambient dom)
                tm
                (actTyAt Zero (Succ Zero) ambient mp)
                (telLift (Succ Zero) (closeCbs Zero ambient cbs))
                (actTyAt Zero (Succ (lamsLen (Succ Zero) cbs)) ambient q)
                (actTyAt Zero (Succ (lamsLen (Succ Zero) cbs)) ambient r)
                (actStructuralAlts Zero (lamsLen (Succ Zero) cbs) ambient alts)
closeCurriedDataTerm _ _ ambient cbs a dom tm mp q r alts shape =
    case closeEAtEq Zero ambient (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) of
        Refl -> case lamsLenTelLift Zero (Succ Zero) cbs of
            Refl -> case actDataFix Zero Zero ambient a dom tm mp (telLift (Succ Zero) cbs) q r alts (fixAltScope (lamsLen Zero cbs) alts shape) of
                Refl -> case lamsLenTelLift (Succ Zero) (Succ Zero) cbs of
                    Refl -> case closeLamBsAct (Succ Zero) ambient (telLift (Succ Zero) cbs) of
                        Refl -> case telLiftClose (Succ Zero) Zero ambient cbs of
                            Refl -> Refl
