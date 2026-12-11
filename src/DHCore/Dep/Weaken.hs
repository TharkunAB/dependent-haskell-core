{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weakening for the judgments of the second kernel: a derivation stays
valid with one more entry in the context, for the shifted syntax. In slice
1b kinding, coercions and typing depend on each other, so the lemmas are
mutually recursive.
-}
module DHCore.Dep.Weaken (
    shiftAltTy (..),
    shiftGAltTy (..),
    slotsOkWk (..),
    apartShift (..),
    lookupShiftTy (..),
    consVal (..),
    algConsVal (..),
    shiftSizeSortKind (..),
    shiftSizeOrdPred (..),
    wfKindWk (..),
    kindWk (..),
    kcoWk (..),
    coWk (..),
    rcoWk (..),
    rcoArgsWk (..),
    subMultWk (..),
    sizeOrdWk (..),
    sizeSubWk (..),
    tyWk (..),
    runtimeWk (..),
    valueWk (..),
    delayValWk (..),
    castRValWk (..),
    fieldWk (..),
    witnessWk (..),
    stepWk (..),
    traceWk (..),
    ScopedCtx (..),
    snocCtx (..),
    insertAtEnd (..),
    snocStep (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AlmostDevoid (devoidKShift, devoidShift)
import DHCore.Dep.Context
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.Erase (eraseShiftTys (..), eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..))
import DHCore.Dep.Fresh (freshShiftTy, letIndexShift)
import DHCore.Dep.Lemmas
import DHCore.Dep.Par (shiftSelected (..))
import DHCore.Dep.Params (shiftParamsDK, shiftParamsDTy, shiftShiftArgs, shiftTyArgs)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained
import DHCore.Dep.Sig (AlgDecl (..), LookupAlg (..), galtTy (..), shiftFieldPis (..), shiftSlotPis (..), slotOrder (..))
import DHCore.Dep.Step (stepTarget, witnessOfPack)
import DHCore.Dep.StepLemmas (funSubMultShift, lamShift, lookupShiftE, readyShift, shiftAllDRight, shiftApplyOrd, shiftApplyTyArgs, shiftBranchAt, shiftCall, shiftCallE, shiftCanonTm, shiftCoArrRight, shiftCoLamBody, shiftCohRepl, shiftFieldMultsOk, shiftFixBody, shiftInstSizeSubDelay, shiftInstSlotAt, shiftKCoFunRight, shiftKFunRight, shiftKPushEs, shiftKPushKos, shiftKPushParams, shiftKPushXs, shiftLamBody, shiftNestedArms, shiftNestedPackArms, shiftObservedArms, shiftPackArms, shiftPackInst, shiftPackWitness, shiftParamsKindU, shiftParamsListU, shiftParamsU, shiftPiDRight, shiftPiDRightR, shiftPushEsOrdR, shiftPushKosOrdR, shiftPushXsOrdR, shiftReflect, shiftRevTys, shiftSlotMultsOk, shiftTConSpine, shiftTConSpineCast, shiftTLamBody, shiftUnreflect, shiftUnreflects, shiftWitnessArms, shiftWitnessInst)
import DHCore.Dep.StrictFields (FieldStep (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A shift moves into the type of an alternative of a retained match.
shiftAltTy ::
    forall d j.
    foreach (c :: Nat) (pis :: List Ty) (fs :: List Ty) (env :: List Arg) (i :: Ty) (ts :: List Ty) (r :: Ty) (acc :: List Ty) ->
    shiftTy c (altTy pis fs env i d j ts r acc)
        :~: altTy (shiftFieldPis c pis) fs (shiftArgs c env) (shiftTy c i) d j (shiftTys c ts) (shiftTy c r) (shiftTys c acc)
shiftAltTy c [] [] _ _ _ r acc = case shiftShiftTy (LEZero :: LE Zero c) r of
    Refl -> case shiftRevTys c acc of
        Refl -> Refl
shiftAltTy c (_ : pis) (f : fs) env i ts r acc =
    case shiftAltTy @d @j
        (Succ c)
        pis
        fs
        (ArgTy (TVar Zero) : shiftArgs Zero env)
        (shiftTy Zero i)
        (shiftTys Zero ts)
        (shiftTy Zero r)
        (TVar Zero : shiftTys Zero acc) of
        Refl -> case shiftParamsDTy Zero c env f of
            Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                    Refl -> case shiftShiftTys (LEZero :: LE Zero c) ts of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                            Refl -> case shiftShiftTys (LEZero :: LE Zero c) acc of
                                Refl -> Refl
shiftAltTy _ [] (_ : _) _ _ _ _ _ = Refl
shiftAltTy _ (_ : _) [] _ _ _ _ _ = Refl

-- | A lookup moves into a shifted list of types.
lookupShiftTy :: forall (c :: Nat) ts k t. Lookup ts k t -> Lookup (shiftTys c ts) k (shiftTy c t)
lookupShiftTy LHere = LHere
lookupShiftTy (LThere l) = LThere (lookupShiftTy @c l)

-- | The constructors of a declaration, as a retained value.
consVal :: forall d ks cs. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Is cs
consVal sig ld = case lookupVal sig ld of
    Is decl -> case decl of
        MkDecl _ cs' -> Is cs'

-- | The constructors of an algebraic or coinductive declaration, as a retained value.
algConsVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is cs
algConsVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs' -> Is cs'
        AlgCo -> case decl of
            MkCoDecl _ cs' -> Is cs'

-- | Shifting leaves a size sort kind unchanged.
shiftSizeSortKind :: foreach (c :: Nat) (s :: SizeSort) -> shiftKind c (sizeSortKind s) :~: sizeSortKind s
shiftSizeSortKind _ SortSize = Refl
shiftSizeSortKind _ SortExtSize = Refl

-- | Shifting moves into 'sizeOrdPred'.
shiftSizeOrdPred ::
    foreach (c :: Nat) (rel :: SizeOrdRel) (s :: SizeSort) (l :: Ty) (r :: Ty) ->
    shiftTy c (sizeOrdPred rel s l r) :~: sizeOrdPred rel s (shiftTy c l) (shiftTy c r)
shiftSizeOrdPred _ SizeLt _ _ _ = Refl
shiftSizeOrdPred _ SizeLe _ _ _ = Refl

-- | Weakening for kind well-formedness.
wfKindWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) ->
    Insert c en g g' ->
    WfKind sig g k ->
    WfKind sig g' (shiftKind c k)
wfKindWk _ _ _ KType _ WfKType = WfKType
wfKindWk _ _ _ (KTy (TPrim _)) _ WfKPrimIndex = WfKPrimIndex
wfKindWk sig c g (KTy a) ins (WfKTy ka) = WfKTy (kindWk sig c g a ins ka)
wfKindWk sig c g (KFun m k1 k2) ins (WfKFun km wk1 wk2 trk) =
    WfKFun (kindWk sig c g m ins km) (wfKindWk sig c g k1 ins wk1) (wfKindWk sig (Succ c) (EType k1 : g) k2 (InsS ins) wk2) (shiftKindTRK @(Succ c) trk)
wfKindWk sig c g (KCoFun t1 t2 k2) ins (WfKCoFun k1 ks wk2 trk) =
    WfKCoFun (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins ks) (wfKindWk sig (Succ c) (ECoer t1 t2 : g) k2 (InsS ins) wk2) (shiftKindTRK @(Succ c) trk)

-- | Weakening for kinding.
kindWk ::
    forall en g' k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    HasKind sig g t k ->
    HasKind sig g' (shiftTy c t) (shiftKind c k)
kindWk _ _ _ TMatchability _ KMatchability = KMatchability
kindWk _ _ _ TMultiplicity _ KMultiplicity = KMultiplicity
kindWk _ _ _ TMultOne _ KMultOne = KMultOne
kindWk _ _ _ TMultMany _ KMultMany = KMultMany
kindWk sig c g (TMultMul p q) ins (KMultMul hp hq) = KMultMul (kindWk sig c g p ins hp) (kindWk sig c g q ins hq)
kindWk _ _ _ TSize _ KSize = KSize
kindWk _ _ _ TExtSize _ KExtSize = KExtSize
kindWk _ _ _ TSize0 _ KSize0 = KSize0
kindWk sig c g (TSizeUp i) ins (KSizeUp hi) = KSizeUp (kindWk sig c g i ins hi)
kindWk sig c g (TSizeMax i j) ins (KSizeMax hi hj) = KSizeMax (kindWk sig c g i ins hi) (kindWk sig c g j ins hj)
kindWk sig c g (TSizeFin i) ins (KSizeFin hi) = KSizeFin (kindWk sig c g i ins hi)
kindWk _ _ _ TSizeInfty _ KSizeInfty = KSizeInfty
kindWk sig c g (TSizeLt s i j) ins (KSizeLt hi hj) = case shiftSizeSortKind c s of
    Refl -> KSizeLt (kindWk sig c g i ins hi) (kindWk sig c g j ins hj)
kindWk sig c g (TSizeLe s i j) ins (KSizeLe hi hj) = case shiftSizeSortKind c s of
    Refl -> KSizeLe (kindWk sig c g i ins hi) (kindWk sig c g j ins hj)
kindWk sig c g (TSizeSub a b) ins (KSizeSub ha hb) = KSizeSub (kindWk sig c g a ins ha) (kindWk sig c g b ins hb)
kindWk sig c g (TDelayed s i f) ins (KDelayed hi hf) = case shiftSizeSortKind c s of
    Refl -> KDelayed (kindWk sig c g i ins hi) (kindWk sig c g f ins hf)
kindWk sig c g (TSizeArr p b) ins (KSizeArr hp hb) = KSizeArr (kindWk sig c g p ins hp) (kindWk sig c g b ins hb)
kindWk _ _ g (TVar _) ins (KVarT l) = KVarT (lookupWk g ins l)
kindWk _ _ g (TVar _) ins (KVarTR l) = KVarTR (lookupWk g ins l)
kindWk _ _ g (TVar _) ins (KVarR l) = KVarR (lookupWk g ins l)
kindWk _ _ g (TVar _) ins (KVarO l) = KVarO (lookupWk g ins l)
kindWk sig c g (TSolo a) ins (KSolo ka) = KSolo (kindWk sig c g a ins ka)
kindWk sig c g (TArr _ m mp a (TSolo b)) ins (KArrSolo km kpi ka kb) =
    KArrSolo (kindWk sig c g m ins km) (kindWk sig c g mp ins kpi) (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
kindWk _ _ _ (TPrim _) _ KPrim = KPrim
kindWk sig c g (TArr _ m mp a _) ins (KArrPrim km kpi ka) = KArrPrim (kindWk sig c g m ins km) (kindWk sig c g mp ins kpi) (kindWk sig c g a ins ka)
kindWk sig c g (TArr _ m mp a b) ins (KArr km kpi ka kb) = KArr (kindWk sig c g m ins km) (kindWk sig c g mp ins kpi) (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
kindWk sig c g (TAll _ m k b) ins (KAll km wk kb) =
    KAll (kindWk sig c g m ins km) (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb)
kindWk sig c g (TExists _ k b) ins (KExists wk kb) =
    KExists (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb)
kindWk sig c g (TPi tm vis mp a b) ins (KPi Refl kpi ka kb) = case shiftRetFun c tm vis mp a b of
    Refl -> KPi Refl (kindWk sig c g mp ins kpi) (kindWk sig c g a ins ka) (kindWk sig (Succ c) (ERet a : g) b (InsS ins) kb)
kindWk sig c g (TCoArr t1 t2 b) ins (KCoArr k1 k2 kb) =
    KCoArr (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb)
kindWk sig c g (TCoArrR t1 t2 b) ins (KCoArrR k1 k2 kb) =
    KCoArrR (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb)
kindWk sig c _ (TCon _) _ (KCon l) = case lookupVal sig l of
    Is decl -> case shiftParamsKindU c [] (declKind (declParams decl)) of
        Refl -> KCon l
kindWk sig c g (TApp f a) ins (KApp hf ha trk) = case kindOfD sig g f hf of
    Is (KFun _ _ k2) -> case shiftInstK Zero c LEZero (typeRepl a) k2 of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect a) of
            Refl -> case shiftUnreflect c a of
                Refl -> KApp (kindWk sig c g f ins hf) (kindWk sig c g a ins ha) (shiftKindTRK @(Succ c) trk)
kindWk sig c g (TCApp f co) ins (KCApp hf dco trk) = case kindOfD sig g f hf of
    Is (KCoFun _ _ k) -> case shiftInstK Zero c LEZero (coerRepl co) k of
        Refl -> KCApp (kindWk sig c g f ins hf) (coWk sig c (relCtx g) co (insertRel g ins) dco) (shiftKindTRK @(Succ c) trk)
kindWk sig c g (TCast t kco) ins (KCast shk ht hkco) =
    KCast (shiftSameHigherKind @c shk) (kindWk sig c g t ins ht) (kcoWk sig c g kco ins hkco)
kindWk sig c g (THidden p) ins (KHidden trk d) = KHidden (shiftKindTRK @c trk) (tyWk sig c (relCtx g) p (insertRel g ins) d)
kindWk sig c g (TFam _ args) ins (KFamily l ka) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> KFamily l (kargsWk sig c g args ks [] ins ka)
kindWk sig c g (TPro d _ ts fs) ins (KPro l ka lc fo kf) = case algKinds sig l of
    Is ks -> case algConsVal sig l of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case fieldsVal slots fo of
                Is fts -> case shiftRevTys c ts of
                    Refl -> case shiftTyArgs c (revTys ts) of
                        Refl -> case shiftApplyTyArgs c (TCon d) ts of
                            Refl -> KPro l (kargsWk sig c g ts ks [] ins ka) lc fo (kfieldsWk sig c g fs fts (tyArgs (revTys ts)) ins kf)
kindWk sig c g (TTm e) ins (KTm de eq) = KTm (tyWk sig c (relCtx g) e (insertRel g ins) de) (shiftCanonTm c e eq)

-- | 'kindWk' on the arguments of a datatype.
kargsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Insert c en g g' ->
    KArgs sig g ts ks env ->
    KArgs sig g' (shiftTys c ts) ks (shiftTys c env)
kargsWk _ _ _ [] [] _ _ KArgsNil = KArgsNil
kargsWk sig c g (t : ts) (k : ks) env ins (KArgsCons hk ka) = case shiftParamsKindU c env k of
    Refl -> KArgsCons (kindWk sig c g t ins hk) (kargsWk sig c g ts ks (t : env) ins ka)
kargsWk _ _ _ [] (_ : _) _ _ ka = case ka of {}
kargsWk _ _ _ (_ : _) [] _ _ ka = case ka of {}

-- | 'kindWk' on the index terms of a promoted constructor.
kfieldsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (fs :: List Ty) (fts :: List Ty) (env :: List Arg) ->
    Insert c en g g' ->
    KFields sig g fs fts env ->
    KFields sig g' (shiftTys c fs) fts (shiftArgs c env)
kfieldsWk _ _ _ [] [] _ _ KFieldsNil = KFieldsNil
kfieldsWk sig c g (f : fs) (ft : fts) env ins (KFieldsCons k kf) =
    case shiftParamsDTy Zero c env ft of
        Refl -> KFieldsCons (kindWk sig c g f ins k) (kfieldsWk sig c g fs fts (ArgTy f : env) ins kf)

-- | Weakening preserves nominal head matchability.
matchHeadWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (f :: Ty) ->
    Insert c en g g' -> MatchHead sig g f -> MatchHead sig g' (shiftTy c f)
matchHeadWk _ c _ _ _ (MHRigid h) = MHRigid (rigidHeadShift @c h)
matchHeadWk sig c g f ins (MHTyped hk) = MHTyped (kindWk sig c g f ins hk)

-- | Weakening for kind coercions.
kcoWk ::
    forall en g' k1 k2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (kco :: KCo) ->
    Insert c en g g' ->
    KCoHas sig g kco k1 k2 ->
    KCoHas sig g' (shiftKCo c kco) (shiftKind c k1) (shiftKind c k2)
kcoWk sig c g (KCoRefl k) ins (KCRefl w) = KCRefl (wfKindWk sig c g k ins w)
kcoWk sig c g (KCoSym kc) ins (KCSym d) = KCSym (kcoWk sig c g kc ins d)
kcoWk sig c g (KCoTrans kc1 kc2) ins (KCTrans d1 d2) = KCTrans (kcoWk sig c g kc1 ins d1) (kcoWk sig c g kc2 ins d2)
kcoWk sig c g (KCoTy co) ins (KCTy w1 w2 d) = case coEnds sig g co d of
    Is2 a1 a2 -> KCTy (wfKindWk sig c g (KTy a1) ins w1) (wfKindWk sig c g (KTy a2) ins w2) (coWk sig c g co ins d)
kcoWk sig c g (KCoFunK cm kc1 kc2) ins (KCFun skt dm km1 km2 dk1 wk1 wk2 wkb1 wkb2 t1 t2 dk2) = case coEnds sig g cm dm of
    Is2 m1 m2 -> case kcoEnds sig g kc1 dk1 of
        Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) kc2 dk2 of
            Is2 k1b k2b -> case shiftKFunRight c k1a kc1 k2b of
                Refl ->
                    KCFun
                        (shiftSameKindTag c k1a k2a skt)
                        (coWk sig c g cm ins dm)
                        (kindWk sig c g m1 ins km1)
                        (kindWk sig c g m2 ins km2)
                        (kcoWk sig c g kc1 ins dk1)
                        (wfKindWk sig c g k1a ins wk1)
                        (wfKindWk sig c g k2a ins wk2)
                        (wfKindWk sig (Succ c) (EType k1a : g) k1b (InsS ins) wkb1)
                        (wfKindWk sig (Succ c) (EType k1a : g) k2b (InsS ins) wkb2)
                        (shiftKindTRK @(Succ c) t1)
                        (shiftKindTRK @(Succ c) t2)
                        (kcoWk sig (Succ c) (EType k1a : g) kc2 (InsS ins) dk2)
kcoWk sig c g (KCoCoFun e1 e2 kc) ins (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 t1 t2 de1 de2 dk ad) = case coEnds sig g e1 de1 of
    Is2 t1' t2' -> case coEnds sig g e2 de2 of
        Is2 s1' s2' -> case kcoEnds sig (ECoer t1' s1' : g) kc dk of
            Is2 kb1 kb2 -> case shiftKCoFunRight c e1 e2 kb2 of
                Refl ->
                    KCCoFun
                        (kindWk sig c g t1' ins kt1)
                        (kindWk sig c g s1' ins ks1)
                        (kindWk sig c g t2' ins kt2)
                        (kindWk sig c g s2' ins ks2)
                        (wfKindWk sig (Succ c) (ECoer t1' s1' : g) kb1 (InsS ins) wkb1)
                        (wfKindWk sig (Succ c) (ECoer t1' s1' : g) kb2 (InsS ins) wkb2)
                        (shiftKindTRK @(Succ c) t1)
                        (shiftKindTRK @(Succ c) t2)
                        (coWk sig c g e1 ins de1)
                        (coWk sig c g e2 ins de2)
                        (kcoWk sig (Succ c) (ECoer t1' s1' : g) kc (InsS ins) dk)
                        (devoidKShift (Succ c) (True : []) kc ad)
kcoWk sig c g (KCoAllDom rco) ins (KCAllDom r) = KCAllDom (rcoWk sig c g rco ins r)

-- | Weakening for coercions.
coWk ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) ->
    Insert c en g g' ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (shiftCo c co) (shiftTy c t1) (shiftTy c t2)
coWk sig c g (CoRefl t) ins (CRefl h) = CRefl (kindWk sig c g t ins h)
coWk sig c g (CoSym co) ins (CSym k) = CSym (coWk sig c g co ins k)
coWk sig c g (CoTrans co1 co2) ins (CTrans k1 k2) = CTrans (coWk sig c g co1 ins k1) (coWk sig c g co2 ins k2)
coWk _ _ g (CoVar _) ins (CVar l) = CVar (lookupWk g ins l)
coWk sig c g (CoFamily _ _ ts _) ins (CFamily l li ka chosen) = case lookupVal sig l of
    Is (MkFamilyDecl _ _ rules) -> case lookupVal rules li of
        Is (MkFamilyRule binds ps rhs) -> case shiftRevTys c ts of
            Refl -> case shiftParamsListU c (revTys ts) (patternArgs Zero ps) of
                Refl -> case shiftParamsU c (revTys ts) rhs of
                    Refl -> case eraseShiftTys c (substParamsList (revTys ts) (patternArgs Zero ps)) of
                        Refl -> case eraseShiftTys c (revTys ts) of
                            Refl -> CFamily l li (kargsWk sig c g ts binds [] ins ka) (shiftSelected c rules (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) chosen)
coWk sig c g (CoFamilyCong _ cs) ins (CFamilyCong l ds ka kb) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> case coEndsArgs sig g cs ds of
        Is2 as bs -> CFamilyCong l (coArgsWk sig c g cs ins ds) (kargsWk sig c g as ks [] ins ka) (kargsWk sig c g bs ks [] ins kb)
coWk sig c g (CoCon d kos) ins (CCon ks k1 k2) = case coEndsArgs sig g kos ks of
    Is2 ts1 ts2 -> case shiftApplyTyArgs c (TCon d) ts1 of
        Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
            Refl -> CCon (coArgsWk sig c g kos ins ks) (kindWk sig c g (tConApp d ts1) ins k1) (kindWk sig c g (tConApp d ts2) ins k2)
coWk sig c g (CoApp c1 c2) ins (CApp d1 d2 k1 k2) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 ->
            CApp
                (coWk sig c g c1 ins d1)
                (coWk sig c g c2 ins d2)
                (kindWk sig c g (TApp f1 a1) ins k1)
                (kindWk sig c g (TApp f2 a2) ins k2)
coWk sig c g (CoCApp c0 c1 c2) ins (CCApp d0 k1 k2) = case coEnds sig g c0 d0 of
    Is2 f1 f2 ->
        CCApp
            (coWk sig c g c0 ins d0)
            (kindWk sig c g (TCApp f1 c1) ins k1)
            (kindWk sig c g (TCApp f2 c2) ins k2)
coWk sig c g (CoAppL co) ins (CAppL h1 h2 d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) ->
        CAppL (matchHeadWk sig c g f1 ins h1) (matchHeadWk sig c g f2 ins h2) (coWk sig c g co ins d)
coWk sig c g (CoAppR co) ins (CAppR h1 h2 d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) ->
        CAppR (matchHeadWk sig c g f1 ins h1) (matchHeadWk sig c g f2 ins h2) (coWk sig c g co ins d)
coWk sig c g (CoPro d i ts kos) ins (CPro ks k1 k2) = case coEndsArgs sig g kos ks of
    Is2 fs1 fs2 -> CPro (coArgsWk sig c g kos ins ks) (kindWk sig c g (TPro d i ts fs1) ins k1) (kindWk sig c g (TPro d i ts fs2) ins k2)
coWk sig c g (CoStep e e') ins (CStep st de' de) = case shiftReflect c e' of
    Refl -> CStep (stepWk sig c (relCtx g) e (insertRel g ins) st) (tyWk sig c (relCtx g) e' (insertRel g ins) de') (tyWk sig c (relCtx g) e (insertRel g ins) de)
coWk sig c g (CoNth _ co) ins (CNthCon k eq1 eq2 l1 l2) = case coEnds sig g co k of
    Is2 u1 u2 ->
        CNthCon
            (coWk sig c g co ins k)
            (shiftTConSpine c u1 eq1)
            (shiftTConSpine c u2 eq2)
            (lookupShiftTy @c l1)
            (lookupShiftTy @c l2)
coWk sig c g (CoNth _ co) ins (CNthPro k l1 l2) = CNthPro (coWk sig c g co ins k) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoCaseR q i k1 k2 r s ks) ins (CCaseR di dr ds dks dl du) = case coEnds sig g i di of
    Is2 i1 i2 -> case coEnds sig g r dr of
        Is2 r1 r2 -> case coEnds sig g s ds of
            Is2 s1 s2 -> case coEndsArgs sig g ks dks of
                Is2 as bs -> case shiftUnreflect c s1 of
                    Refl -> case shiftUnreflect c s2 of
                        Refl -> case shiftUnreflects c as of
                            Refl -> case shiftUnreflects c bs of
                                Refl ->
                                    CCaseR
                                        (coWk sig c g i ins di)
                                        (coWk sig c g r ins dr)
                                        (coWk sig c g s ins ds)
                                        (coArgsWk sig c g ks ins dks)
                                        (tyWk sig c (relCtx g) (retainedCaseTerm q i1 k1 r1 s1 as) (insertRel g ins) dl)
                                        (tyWk sig c (relCtx g) (retainedCaseTerm q i2 k2 r2 s2 bs) (insertRel g ins) du)
coWk sig c g (CoCase q r s ks) ins (CCase dr ds dks dl du) = case coEnds sig g r dr of
    Is2 r1 r2 -> case coEnds sig g s ds of
        Is2 s1 s2 -> case coEndsArgs sig g ks dks of
            Is2 as bs -> case shiftUnreflect c s1 of
                Refl -> case shiftUnreflect c s2 of
                    Refl -> case shiftUnreflects c as of
                        Refl -> case shiftUnreflects c bs of
                            Refl ->
                                CCase
                                    (coWk sig c g r ins dr)
                                    (coWk sig c g s ins ds)
                                    (coArgsWk sig c g ks ins dks)
                                    (tyWk sig c (relCtx g) (caseTerm q r1 s1 as) (insertRel g ins) dl)
                                    (tyWk sig c (relCtx g) (caseTerm q r2 s2 bs) (insertRel g ins) du)
coWk sig c g (CoCall f kos) ins (CCall ks d1 d2) = case coEndsArgs sig g kos ks of
    Is2 ts1 ts2 -> case shiftCall c f ts1 of
        Refl -> case shiftCall c f ts2 of
            Refl -> case shiftCallE c f ts1 of
                Refl -> case shiftCallE c f ts2 of
                    Refl -> CCall (coArgsWk sig c g kos ins ks) (tyWk sig c (relCtx g) (applyArgs f (unreflects ts1)) (insertRel g ins) d1) (tyWk sig c (relCtx g) (applyArgs f (unreflects ts2)) (insertRel g ins) d2)
coWk sig c g (CoMultMul c1 c2) ins (CMultMul d1 d2) = CMultMul (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoSelMult co) ins (CSelMult v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> CSelMult (shiftFunView c t1 v1) (shiftFunView c t2 v2) (coWk sig c g co ins d)
coWk sig c g (CoSelMultR rco) ins (CSelMultR v1 v2 d) = case rcoEnds sig g rco d of
    Is2 t1 t2 -> CSelMultR (shiftFunView c t1 v1) (shiftFunView c t2 v2) (rcoWk sig c g rco ins d)
coWk sig c g (CoArr _ m cpi c1 c2) ins (CArr km dpi d1 d2) =
    CArr (kindWk sig c g m ins km) (coWk sig c g cpi ins dpi) (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoAll _ m k co) ins (CAll km wk d) = CAll (kindWk sig c g m ins km) (wfKindWk sig c g k ins wk) (coWk sig (Succ c) (EType k : g) co (InsS ins) d)
coWk sig c g (CoAllD _ cm kco cb) ins (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
            Is2 b1 b2 -> case shiftAllDRight c k1 kco b2 of
                Refl ->
                    CAllD
                        (shiftSameKindTag c k1 k2 skt)
                        (coWk sig c g cm ins dm)
                        (kindWk sig c g mf1 ins km1)
                        (kindWk sig c g mf2 ins km2)
                        (kcoWk sig c g kco ins dk)
                        (wfKindWk sig c g k1 ins wk1)
                        (wfKindWk sig c g k2 ins wk2)
                        (kindWk sig (Succ c) (EType k1 : g) b1 (InsS ins) kb1)
                        (kindWk sig (Succ c) (EType k1 : g) b2 (InsS ins) kb2)
                        (coWk sig (Succ c) (EType k1 : g) cb (InsS ins) db)
coWk sig c g (CoExists _ scoped) ins (CExists d h1 h2) = case coEnds sig g scoped d of
    Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) ->
        CExists
            (coWk sig c g scoped ins d)
            (kindWk sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) ins h1)
            (kindWk sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ins h2)
coWk sig c g (CoPi tm vl vr mp a co) ins (CPi v kpi ka k1 k2 d) = case coEnds sig (ERet a : g) co d of
    Is2 b1 b2 -> case shiftRetFun c tm vl mp a b1 of
        Refl -> case shiftRetFun c tm vr mp a b2 of
            Refl ->
                CPi
                    v
                    (kindWk sig c g mp ins kpi)
                    (kindWk sig c g a ins ka)
                    (kindWk sig (Succ c) (ERet a : g) b1 (InsS ins) k1)
                    (kindWk sig (Succ c) (ERet a : g) b2 (InsS ins) k2)
                    (coWk sig (Succ c) (ERet a : g) co (InsS ins) d)
coWk sig c g (CoPiD tm vl vr cpi c1 c2) ins (CPiD v dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 -> case shiftRetFun c tm vl mp1 a1 b1 of
                Refl -> case shiftRetFun c tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                    Refl -> case shiftPiDRight c c1 b2 of
                        Refl ->
                            CPiD
                                v
                                (coWk sig c g cpi ins dpi)
                                (kindWk sig c g mp1 ins kpi1)
                                (kindWk sig c g mp2 ins kpi2)
                                (coWk sig c g c1 ins d1)
                                (kindWk sig c g a1 ins ka1)
                                (kindWk sig c g a2 ins ka2)
                                (kindWk sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1)
                                (kindWk sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2)
                                (coWk sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2)
coWk sig c g (CoCoArr e1 e2 b) ins (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) b db of
            Is2 b1 b2 -> case shiftCoArrRight c e1 e2 b2 of
                Refl ->
                    CCoArr
                        (kindWk sig c g t1 ins kt1)
                        (kindWk sig c g s1 ins ks1)
                        (kindWk sig c g t2 ins kt2)
                        (kindWk sig c g s2 ins ks2)
                        (kindWk sig (Succ c) (ECoer t1 s1 : g) b1 (InsS ins) kb1)
                        (kindWk sig (Succ c) (ECoer t1 s1 : g) b2 (InsS ins) kb2)
                        (coWk sig c g e1 ins d1)
                        (coWk sig c g e2 ins d2)
                        (coWk sig (Succ c) (ECoer t1 s1 : g) b (InsS ins) db)
                        (devoidShift (Succ c) (True : []) b ad)
coWk sig c g (CoPiDom co) ins (CPiDom d) = CPiDom (coWk sig c g co ins d)
coWk sig c g (CoDom co) ins (CDom v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> CDom (shiftFunView c t1 v1) (shiftFunView c t2 v2) (coWk sig c g co ins d)
coWk sig c g (CoCod co) ins (CCod d) = CCod (coWk sig c g co ins d)
coWk sig c g (CoInst co arg) ins (CInst d darg kt1 kt2) = case coEnds sig g co d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) -> case coEnds sig g arg darg of
        Is2 t1 t2 -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t1) of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t2) of
                        Refl -> case shiftUnreflect c t1 of
                            Refl -> case shiftUnreflect c t2 of
                                Refl -> CInst (coWk sig c g co ins d) (coWk sig c g arg ins darg) (kindWk sig c g t1 ins kt1) (kindWk sig c g t2 ins kt2)
coWk sig c g (CoInstR co arg) ins (CInstR d darg kt1 kt2) = case coEnds sig g co d of
    Is2 (TPi _ _ _ _ b1) (TPi _ _ _ _ b2) -> case coEnds sig g arg darg of
        Is2 t1 t2 -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t1) of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t2) of
                        Refl -> case shiftUnreflect c t1 of
                            Refl -> case shiftUnreflect c t2 of
                                Refl -> CInstR (coWk sig c g co ins d) (coWk sig c g arg ins darg) (kindWk sig c g t1 ins kt1) (kindWk sig c g t2 ins kt2)
coWk sig c g (CoCoInst co c1 c2) ins (CCoInst d d1 d2) = case coEnds sig g co d of
    Is2 (TCoArr _ _ b1) (TCoArr _ _ b2) -> case shiftInstTy Zero c LEZero (coerRepl c1) b1 of
        Refl -> case shiftInstTy Zero c LEZero (coerRepl c2) b2 of
            Refl -> CCoInst (coWk sig c g co ins d) (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoGReflFun t co) ins (CGReflFun kt) = CGReflFun (kindWk sig c g (TCast t co) ins kt)
coWk sig c g (CoGRefl t co) ins (CGRefl kt d kc) = case shiftUnreflect c t of
    Refl -> CGRefl (kindWk sig c g t ins kt) (coWk sig c g co ins d) (kindWk sig c g (TTm (ECast (unreflect t) co)) ins kc)
coWk sig c g (CoFieldR j k xs kos es rco) ins (CFieldR r eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case algKinds sig ld of
                Is ks -> case sameLenKindsShift c ks ts1 of
                    Refl -> case slotVal sig ld lc sa of
                        Is2 slots _ -> case shiftRevTys c ts1 of
                            Refl -> case shiftRevTys c ts2 of
                                Refl -> case shiftPushXsOrdR c (slotOrder slots) j rco xs Zero xs kos es of
                                    Refl -> case shiftPushKosOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                        Refl -> case shiftPushEsOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                            Refl ->
                                                CFieldR
                                                    (rcoWk sig c g rco ins r)
                                                    (shiftTConSpine c u1 eqSp1)
                                                    (shiftTConSpine c u2 eqSp2)
                                                    ld
                                                    lc
                                                    sl
                                                    sa
                                                    (slotsOkWk sig c g slots xs kos es (revTys ts1) ins ok)
                                                    (shiftInstSlotAt c slots k (revTys ts1) xs kos es eq1)
                                                    ( shiftInstSlotAt
                                                        c
                                                        slots
                                                        k
                                                        (revTys ts2)
                                                        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                        (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                        eq2
                                                    )
coWk sig c g (CoCoArrL rco) ins (CCoArrL r) = CCoArrL (rcoWk sig c g rco ins r)
coWk sig c g (CoCoArrR rco) ins (CCoArrR r) = CCoArrR (rcoWk sig c g rco ins r)
coWk sig c g (CoKindDom kco) ins (CKindDom dk) = CKindDom (kcoWk sig c g kco ins dk)
coWk sig c g (CoLam _ mp ca cb) ins (CLam kpi da ka1 ka2 db du1 fr1 du2 fr2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
            Refl -> case shiftUnreflect (Succ c) u2 of
                Refl -> case shiftLamBody c ca (unreflect u2) of
                    Refl ->
                        CLam
                            (kindWk sig c g mp ins kpi)
                            (coWk sig c g ca ins da)
                            (kindWk sig c g a1 ins ka1)
                            (kindWk sig c g a2 ins ka2)
                            (coWk sig (Succ c) (ETerm a1 : g) cb (InsS ins) db)
                            (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                            (freshShiftTy (Succ c) fr1)
                            (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
                            (freshShiftTy (Succ c) fr2)
coWk sig c g (CoLamR _ _ _ mp ca cb) ins (CLamR v kpi da ka1 ka2 db kr1 du1 kr2 du2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
        Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
            Refl -> case shiftUnreflect (Succ c) u2 of
                Refl -> case shiftLamBody c ca (unreflect u2) of
                    Refl -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u1) du1 of
                        Is r1 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u2) du2 of
                            Is r2 ->
                                CLamR
                                    v
                                    (kindWk sig c g mp ins kpi)
                                    (coWk sig c g ca ins da)
                                    (kindWk sig c g a1 ins ka1)
                                    (kindWk sig c g a2 ins ka2)
                                    (coWk sig (Succ c) (ERet a1 : g) cb (InsS ins) db)
                                    (kindWk sig (Succ c) (ERet a1 : relCtx g) r1 (InsS (insertRel g ins)) kr1)
                                    (tyWk sig (Succ c) (ERet a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                    (kindWk sig (Succ c) (ERet a1 : relCtx g) r2 (InsS (insertRel g ins)) kr2)
                                    (tyWk sig (Succ c) (ERet a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
coWk sig c g (CoTLam _ kco cb) ins (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
        Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
            Refl -> case shiftUnreflect (Succ c) u2 of
                Refl -> case shiftTLamBody c k1 kco (unreflect u2) of
                    Refl -> case typeOfD sig (EType k1 : relCtx g) (unreflect u1) du1 of
                        Is r1 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u2) du2 of
                            Is r2 ->
                                CTLam
                                    (shiftSameKindTag c k1 k2 skt)
                                    (kcoWk sig c g kco ins dk)
                                    (wfKindWk sig c g k1 ins wk1)
                                    (wfKindWk sig c g k2 ins wk2)
                                    (coWk sig (Succ c) (EType k1 : g) cb (InsS ins) db)
                                    (kindWk sig (Succ c) (EType k1 : relCtx g) r1 (InsS (insertRel g ins)) kr1)
                                    (tyWk sig (Succ c) (EType k1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                    (kindWk sig (Succ c) (EType k1 : relCtx g) r2 (InsS (insertRel g ins)) kr2)
                                    (tyWk sig (Succ c) (EType k1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
coWk sig c g (CoCoLam e1 e2 cb) ins (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
                Refl -> case shiftUnreflect (Succ c) u2 of
                    Refl -> case shiftCoLamBody c e1 e2 (unreflect u2) of
                        Refl -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 of
                            Is r1 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                                Is r2 ->
                                    CCoLam
                                        (kindWk sig c g t1 ins kt1)
                                        (kindWk sig c g s1 ins ks1)
                                        (kindWk sig c g t2 ins kt2)
                                        (kindWk sig c g s2 ins ks2)
                                        (coWk sig c g e1 ins d1)
                                        (coWk sig c g e2 ins d2)
                                        (coWk sig (Succ c) (ECoer t1 s1 : g) cb (InsS ins) db)
                                        (devoidShift (Succ c) (True : []) cb ad)
                                        (kindWk sig (Succ c) (ECoer t1 s1 : relCtx g) r1 (InsS (insertRel g ins)) kr1)
                                        (tyWk sig (Succ c) (ECoer t1 s1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                        (kindWk sig (Succ c) (ECoer t1 s1 : relCtx g) r2 (InsS (insertRel g ins)) kr2)
                                        (tyWk sig (Succ c) (ECoer t1 s1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
coWk sig c g (CoFix ca cb) ins (CFix da ka1 ka2 db du1 du2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> case shiftUnreflect (Succ c) u1 of
            Refl -> case shiftUnreflect (Succ c) u2 of
                Refl -> case shiftFixBody c ca (unreflect u2) of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) a1 of
                        Refl ->
                            CFix
                                (coWk sig c g ca ins da)
                                (kindWk sig c g a1 ins ka1)
                                (kindWk sig c g a2 ins ka2)
                                (coWk sig (Succ c) (ETerm a1 : g) cb (InsS ins) db)
                                (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
coWk sig c g (CoLet mp ca ce cb) ins (CLet kpi da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig g ce de of
        Is2 v1 v2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 u1 u2 -> case shiftUnreflect c v1 of
                Refl -> case shiftUnreflect c v2 of
                    Refl -> case shiftUnreflect (Succ c) u1 of
                        Refl -> case shiftUnreflect (Succ c) u2 of
                            Refl -> case shiftLamBody c ca (unreflect u2) of
                                Refl ->
                                    CLet
                                        (kindWk sig c g mp ins kpi)
                                        (coWk sig c g ca ins da)
                                        (kindWk sig c g a1 ins ka1)
                                        (kindWk sig c g a2 ins ka2)
                                        (coWk sig c g ce ins de)
                                        (tyWk sig c (relCtx g) (unreflect v1) (insertRel g ins) dv1)
                                        (tyWk sig c (relCtx g) (unreflect v2) (insertRel g ins) dv2)
                                        (coWk sig (Succ c) (ETerm a1 : g) cb (InsS ins) db)
                                        (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u1) (InsS (insertRel g ins)) du1)
                                        (freshShiftTy (Succ c) fr1)
                                        (letIndexShift c mp (unreflect u1) li1)
                                        (tyWk sig (Succ c) (ETerm a1 : relCtx g) (unreflect u2) (InsS (insertRel g ins)) du2)
                                        (freshShiftTy (Succ c) fr2)
                                        (letIndexShift c mp (unreflect u2) li2)
coWk sig c g (CoAbsurd dr c1 c2) ins (CAbsurd ddr kr1 kr2 dc1 ap1 dc2 ap2) = case coEnds sig g dr ddr of
    Is2 r1 r2 ->
        CAbsurd
            (coWk sig c g dr ins ddr)
            (kindWk sig c g r1 ins kr1)
            (kindWk sig c g r2 ins kr2)
            (coWk sig c (relCtx g) c1 (insertRel g ins) dc1)
            (apartShift @c ap1)
            (coWk sig c (relCtx g) c2 (insertRel g ins) dc2)
            (apartShift @c ap2)
coWk sig c g (CoSizeUp co) ins (CSizeUp d) = CSizeUp (coWk sig c g co ins d)
coWk sig c g (CoSizeUpDom co) ins (CSizeUpDom d) = CSizeUpDom (coWk sig c g co ins d)
coWk sig c g (CoSizeMax c1 c2) ins (CSizeMax d1 d2) = CSizeMax (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoSizeFin co) ins (CSizeFin d) = CSizeFin (coWk sig c g co ins d)
coWk sig c g (CoSizeFinDom co) ins (CSizeFinDom d) = CSizeFinDom (coWk sig c g co ins d)
coWk sig c g (CoSizeLt _ c1 c2) ins (CSizeLt d1 d2) = CSizeLt (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoSizeLe _ c1 c2) ins (CSizeLe d1 d2) = CSizeLe (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoSizeOrdL co) ins (CSizeOrdLtL d) = CSizeOrdLtL (coWk sig c g co ins d)
coWk sig c g (CoSizeOrdL co) ins (CSizeOrdLeL d) = CSizeOrdLeL (coWk sig c g co ins d)
coWk sig c g (CoSizeOrdR co) ins (CSizeOrdLtR d) = CSizeOrdLtR (coWk sig c g co ins d)
coWk sig c g (CoSizeOrdR co) ins (CSizeOrdLeR d) = CSizeOrdLeR (coWk sig c g co ins d)
coWk sig c g (CoSizeSub c1 c2) ins (CSizeSub d1 d2) = CSizeSub (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoSizeSubL co) ins (CSizeSubL d) = CSizeSubL (coWk sig c g co ins d)
coWk sig c g (CoSizeSubR co) ins (CSizeSubR d) = CSizeSubR (coWk sig c g co ins d)
coWk sig c g (CoDelayed _ c1 c2) ins (CDelayed d1 d2) = CDelayed (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoDelayedSize rco) ins (CDelayedSize d) = CDelayedSize (rcoWk sig c g rco ins d)
coWk sig c g (CoDelayedFn rco) ins (CDelayedFn d) = CDelayedFn (rcoWk sig c g rco ins d)
coWk sig c g (CoSizeArr c1 c2) ins (CSizeArr d1 d2) = CSizeArr (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoSizeArrDom rco) ins (CSizeArrDom d) = CSizeArrDom (rcoWk sig c g rco ins d)
coWk sig c g (CoSizeArrCod co) ins (CSizeArrCod d) = CSizeArrCod (coWk sig c g co ins d)

-- | 'coWk' on each coercion of a list.
coArgsWk ::
    forall en g' ts1 ts2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (kos :: List Co) ->
    Insert c en g g' ->
    CoArgs sig g kos ts1 ts2 ->
    CoArgs sig g' (shiftCos c kos) (shiftTys c ts1) (shiftTys c ts2)
coArgsWk _ _ _ [] _ CoArgsNil = CoArgsNil
coArgsWk sig c g (co : kos) ins (CoArgsCons k ks) = CoArgsCons (coWk sig c g co ins k) (coArgsWk sig c g kos ins ks)

-- | Weakening for representational coercions.
rcoWk ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rco :: RCo) ->
    Insert c en g g' ->
    RCoHas sig g rco t1 t2 ->
    RCoHas sig g' (shiftRCo c rco) (shiftTy c t1) (shiftTy c t2)
rcoWk sig c g (RCoPackPush _ _ pkg@(EPack (TExists _ k1 b1) w e) co) ins (RCPackKind v dp kt dc) = case rcoEnds sig g co dc of
    Is2 _ target@(TExists _ k2 b2) ->
        RCPackKind (valueWk sig c g e ins v) (tyWk sig c g pkg ins dp) (kindWk sig c g target ins kt) (rcoWk sig c g co ins dc)
rcoWk sig c g (RCoPackPush _ _ pkg@(EPack (TExists _ k1 b1) w e) co) ins (RCPackField v dp kt dc) = case rcoEnds sig g co dc of
    Is2 _ target@(TExists _ k2 b2) ->
        let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
         in case shiftWitnessInst c w b1 of
                Refl -> case shiftPackInst c k2 w marker b2 of
                    Refl -> RCPackField (valueWk sig c g e ins v) (tyWk sig c g pkg ins dp) (kindWk sig c g target ins kt) (rcoWk sig c g co ins dc)
rcoWk sig c g (RCoReplay _ _ orig cur) ins (RCReplay trk obs dp dq kw tr) =
    case typeOfD sig g orig dp of
        Is schema@(TExists _ _ b) -> case witnessOfPack cur schema obs of
            Is w -> case shiftWitnessInst c w b of
                Refl -> case shiftWitnessInst c (THidden orig) b of
                    Refl -> RCReplay (shiftKindTRK @c trk) (witnessWk sig c g cur schema ins obs) (tyWk sig c g orig ins dp) (tyWk sig c g cur ins dq) (kindWk sig c g w ins kw) (traceWk sig c g orig ins tr)
rcoWk sig c g (RCoRefl t) ins (RCRefl h) = RCRefl (kindWk sig c g t ins h)
rcoWk sig c g (RCoSym r) ins (RCSym d) = RCSym (rcoWk sig c g r ins d)
rcoWk sig c g (RCoTrans r1 r2) ins (RCTrans d1 d2) = RCTrans (rcoWk sig c g r1 ins d1) (rcoWk sig c g r2 ins d2)
rcoWk sig c g (RCoSub co) ins (RCSub d) = RCSub (coWk sig c g co ins d)
rcoWk sig c g (RCoRCoArrR rco) ins (RCCoArrRR r) = RCCoArrRR (rcoWk sig c g rco ins r)
rcoWk sig c g (RCoRCoArrL rco) ins (RCCoArrLR r) = RCCoArrLR (rcoWk sig c g rco ins r)
rcoWk _ _ g (RCoVar _) ins (RCVar l) = RCVar (lookupWk g ins l)
rcoWk sig c g (RCoNew d ts) ins (RCNew ld ka) = case lookupVal sig ld of
    Is decl -> case decl of
        MkNewDecl ks rep -> case shiftRevTys c ts of
            Refl -> case shiftParamsU c (revTys ts) rep of
                Refl -> case shiftApplyTyArgs c (TCon d) ts of
                    Refl -> RCNew ld (kargsWk sig c g ts ks [] ins ka)
rcoWk sig c g (RCoArr _ m cpi r1 r2) ins (RCArr km dpi d1 d2) =
    RCArr (kindWk sig c g m ins km) (coWk sig c g cpi ins dpi) (rcoWk sig c g r1 ins d1) (rcoWk sig c g r2 ins d2)
rcoWk sig c g (RCoAll _ m k r) ins (RCAll km wk d) = RCAll (kindWk sig c g m ins km) (wfKindWk sig c g k ins wk) (rcoWk sig (Succ c) (EType k : g) r (InsS ins) d)
rcoWk sig c g (RCoAllD _ cm kco rb) ins (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case rcoEnds sig (EType k1 : g) rb db of
            Is2 b1 b2 -> case shiftAllDRight c k1 kco b2 of
                Refl ->
                    RCAllD
                        (shiftSameKindTag c k1 k2 skt)
                        (coWk sig c g cm ins dm)
                        (kindWk sig c g mf1 ins km1)
                        (kindWk sig c g mf2 ins km2)
                        (kcoWk sig c g kco ins dk)
                        (wfKindWk sig c g k1 ins wk1)
                        (wfKindWk sig c g k2 ins wk2)
                        (kindWk sig (Succ c) (EType k1 : g) b1 (InsS ins) kb1)
                        (kindWk sig (Succ c) (EType k1 : g) b2 (InsS ins) kb2)
                        (rcoWk sig (Succ c) (EType k1 : g) rb (InsS ins) db)
rcoWk sig c g (RCoExists _ scoped) ins (RCExists d h1 h2) = case rcoEnds sig g scoped d of
    Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) ->
        RCExists
            (rcoWk sig c g scoped ins d)
            (kindWk sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) ins h1)
            (kindWk sig c g (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) ins h2)
rcoWk sig c g (RCoPi tm vl vr mp a r) ins (RCPi origin kpi ka k1 k2 d) = case rcoEnds sig (ERet a : g) r d of
    Is2 b1 b2 -> case shiftRetFun c tm vl mp a b1 of
        Refl -> case shiftRetFun c tm vr mp a b2 of
            Refl ->
                RCPi
                    origin
                    (kindWk sig c g mp ins kpi)
                    (kindWk sig c g a ins ka)
                    (kindWk sig (Succ c) (ERet a : g) b1 (InsS ins) k1)
                    (kindWk sig (Succ c) (ERet a : g) b2 (InsS ins) k2)
                    (rcoWk sig (Succ c) (ERet a : g) r (InsS ins) d)
rcoWk sig c g (RCoPiD tm vl vr cpi c1 c2) ins (RCPiD origin dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case rcoEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 -> case shiftRetFun c tm vl mp1 a1 b1 of
                Refl -> case shiftRetFun c tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                    Refl -> case shiftPiDRight c c1 b2 of
                        Refl ->
                            RCPiD
                                origin
                                (coWk sig c g cpi ins dpi)
                                (kindWk sig c g mp1 ins kpi1)
                                (kindWk sig c g mp2 ins kpi2)
                                (coWk sig c g c1 ins d1)
                                (kindWk sig c g a1 ins ka1)
                                (kindWk sig c g a2 ins ka2)
                                (kindWk sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1)
                                (kindWk sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2)
                                (rcoWk sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2)
rcoWk sig c g (RCoCon d rargs) ins (RCCon rsig lr drs k1 k2) = case rcoArgsEnds sig g rargs drs of
    Is2 ts1 ts2 -> case shiftApplyTyArgs c (TCon d) ts1 of
        Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
            Refl -> RCCon rsig lr (rcoArgsWk sig c g rargs ins drs) (kindWk sig c g (tConApp d ts1) ins k1) (kindWk sig c g (tConApp d ts2) ins k2)
rcoWk sig c g (RCoApp r co) ins (RCApp dr dc k1 k2) = case rcoEnds sig g r dr of
    Is2 f1 f2 -> case coEnds sig g co dc of
        Is2 a1 a2 ->
            RCApp
                (rcoWk sig c g r ins dr)
                (coWk sig c g co ins dc)
                (kindWk sig c g (TApp f1 a1) ins k1)
                (kindWk sig c g (TApp f2 a2) ins k2)
rcoWk sig c g (RCoFunDom r) ins (RCFunDom v1 v2 d) = case rcoEnds sig g r d of
    Is2 t1 t2 -> RCFunDom (shiftFunView c t1 v1) (shiftFunView c t2 v2) (rcoWk sig c g r ins d)
rcoWk sig c g (RCoFunInst r e) ins (RCFunInst v1 v2 d de) = case rcoEnds sig g r d of
    Is2 t1 t2 -> case funParts t1 v1 of
        Is2 _ b1 -> case funParts t2 v2 of
            Is2 _ b2 -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoFunDom r)))) b1 of
                Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) (ECastR e (RCoSym (RCoFunDom r))) of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                            Refl -> RCFunInst (shiftFunView c t1 v1) (shiftFunView c t2 v2) (rcoWk sig c g r ins d) (tyWk sig c g e ins de)
rcoWk sig c g (RCoDom r) ins (RCDom d) = RCDom (rcoWk sig c g r ins d)
rcoWk sig c g (RCoSoloField r) ins (RCSoloField ka kb d) = case rcoEnds sig g r d of
    Is2 (TSolo a) (TSolo b) ->
        RCSoloField (kindWk sig c g a ins ka) (kindWk sig c g b ins kb) (rcoWk sig c g r ins d)
rcoWk sig c g (RCoCod r) ins (RCCod d) = RCCod (rcoWk sig c g r ins d)
rcoWk sig c g (RCoInst r t) ins (RCInst d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) -> case shiftInstTy Zero c LEZero (typeRepl t) b1 of
        Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                Refl -> case shiftUnreflect c t of
                    Refl -> RCInst (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoInstK r t) ins (RCInstK d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) ->
        case shiftInstTy Zero c LEZero (typeRepl (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r)))))) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                    Refl -> case shiftUnreflect c t of
                        Refl -> RCInstK (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoInstArr r t) ins (RCInstArr shk d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) ->
        case shiftInstTy Zero c LEZero (typeRepl (TCast t (KCoSym (KCoAllDom r)))) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                    Refl -> case shiftUnreflect c t of
                        Refl -> RCInstArr (shiftSameHigherKind @c shk) (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoPiDom r) ins (RCPiDom d) = RCPiDom (rcoWk sig c g r ins d)
rcoWk sig c g (RCoInstR r e) ins (RCInstR d de) = case rcoEnds sig g r d of
    Is2 (TPi _ _ _ _ b1) (TPi _ _ _ _ b2) -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b1 of
        Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (ECastR e (RCoSym (RCoPiDom r))) of
                Refl -> case shiftCohRepl c (CoRefl unitBody) e of
                    Refl -> RCInstR (rcoWk sig c g r ins d) (tyWk sig c g e ins de)
rcoWk sig c g (RCoCoInst r co) ins (RCCoInst d dco) = case rcoEnds sig g r d of
    Is2 (TCoArr _ _ b1) (TCoArr _ _ b2) -> case shiftInstTy Zero c LEZero (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b1 of
        Refl -> case shiftInstTy Zero c LEZero (coerRepl co) b2 of
            Refl -> RCCoInst (rcoWk sig c g r ins d) (coWk sig c g co ins dco)
rcoWk sig c g (RCoRCoInst r co) ins (RCCoInstR d dco) = case rcoEnds sig g r d of
    Is2 (TCoArrR _ _ b1) (TCoArrR _ _ b2) -> case shiftInstTy Zero c LEZero (repRepl (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))) b1 of
        Refl -> case shiftInstTy Zero c LEZero (repRepl co) b2 of
            Refl -> RCCoInstR (rcoWk sig c g r ins d) (rcoWk sig c g co ins dco)
rcoWk sig c g (RCoField j k xs kos es r) ins (RCField d eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case algKinds sig ld of
                Is ks -> case sameLenKindsShift c ks ts1 of
                    Refl -> case slotVal sig ld lc sa of
                        Is2 slots _ -> case shiftRevTys c ts1 of
                            Refl -> case shiftRevTys c ts2 of
                                Refl -> case shiftPushXsOrdR c (slotOrder slots) j r xs Zero xs kos es of
                                    Refl -> case shiftPushKosOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                        Refl -> case shiftPushEsOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                            Refl ->
                                                RCField
                                                    (rcoWk sig c g r ins d)
                                                    (shiftTConSpine c u1 eqSp1)
                                                    (shiftTConSpine c u2 eqSp2)
                                                    ld
                                                    lc
                                                    sl
                                                    sa
                                                    (slotsOkWk sig c g slots xs kos es (revTys ts1) ins ok)
                                                    (shiftInstSlotAt c slots k (revTys ts1) xs kos es eq1)
                                                    ( shiftInstSlotAt
                                                        c
                                                        slots
                                                        k
                                                        (revTys ts2)
                                                        (pushXsOrdR (slotOrder slots) j r xs Zero xs kos es)
                                                        (pushKosOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                        (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                        eq2
                                                    )
rcoWk sig c g (RCoSizeArr c1 r2) ins (RCSizeArr d1 d2) = RCSizeArr (coWk sig c g c1 ins d1) (rcoWk sig c g r2 ins d2)
rcoWk sig c g (RCoSizeArrCod r) ins (RCSizeArrCod d) = RCSizeArrCod (rcoWk sig c g r ins d)

-- | 'rcoWk' on the role-tagged arguments of 'RCoCon'.
rcoArgsWk ::
    forall en g' rs ts1 ts2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (rargs :: List RArg) ->
    Insert c en g g' ->
    RCoArgs sig g rargs rs ts1 ts2 ->
    RCoArgs sig g' (shiftRArgs c rargs) rs (shiftTys c ts1) (shiftTys c ts2)
rcoArgsWk _ _ _ [] _ RCoArgsNil = RCoArgsNil
rcoArgsWk sig c g (RANom co : rargs) ins (RCoArgsNom d rest) =
    RCoArgsNom (coWk sig c g co ins d) (rcoArgsWk sig c g rargs ins rest)
rcoArgsWk sig c g (RARep r : rargs) ins (RCoArgsRep d rest) =
    RCoArgsRep (rcoWk sig c g r ins d) (rcoArgsWk sig c g rargs ins rest)
rcoArgsWk sig c g (RAPhant _ _ : rargs) ins (RCoArgsPhant rest) =
    RCoArgsPhant (rcoArgsWk sig c g rargs ins rest)

-- | Weakening for directed sub-multiplicity coercions.
subMultWk ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (sc :: SubMultCo) ->
    Insert c en g g' ->
    SubMultHas sig g sc t1 t2 ->
    SubMultHas sig g' (shiftSubMultCo c sc) (shiftTy c t1) (shiftTy c t2)
subMultWk _ _ _ (SMCoRefl _) _ SMRefl = SMRefl
subMultWk sig c g (SMCoOne _ mf w a b) ins (SMOne km kw ka kb) =
    SMOne (kindWk sig c g mf ins km) (kindWk sig c g w ins kw) (kindWk sig c g a ins ka) (runtimeWk sig c g b ins kb)
subMultWk sig c g (SMCoArr _ mf mp sc1 sc2) ins (SMArr km kpi ka1 ka2 kb1 kb2 d1 d2) = case subMultEnds sig g sc1 d1 of
    Is2 a2 a1 -> case subMultEnds sig g sc2 d2 of
        Is2 b1 b2 ->
            SMArr
                (kindWk sig c g mf ins km)
                (kindWk sig c g mp ins kpi)
                (kindWk sig c g a1 ins ka1)
                (kindWk sig c g a2 ins ka2)
                (runtimeWk sig c g b1 ins kb1)
                (runtimeWk sig c g b2 ins kb2)
                (subMultWk sig c g sc1 ins d1)
                (subMultWk sig c g sc2 ins d2)
subMultWk sig c g (SMCoAll _ mf k sc) ins (SMAll km wk kb1 kb2 d) = case subMultEnds sig (EType k : g) sc d of
    Is2 b1 b2 ->
        SMAll
            (kindWk sig c g mf ins km)
            (wfKindWk sig c g k ins wk)
            (kindWk sig (Succ c) (EType k : g) b1 (InsS ins) kb1)
            (kindWk sig (Succ c) (EType k : g) b2 (InsS ins) kb2)
            (subMultWk sig (Succ c) (EType k : g) sc (InsS ins) d)
subMultWk sig c g (SMCoPi tm vis mp a sc) ins (SMPi Refl Refl kpi ka kb1 kb2 d) = case subMultEnds sig (ERet a : g) sc d of
    Is2 b1 b2 -> case shiftRetFun c tm vis mp a b1 of
        Refl -> case shiftRetFun c tm vis mp a b2 of
            Refl ->
                SMPi
                    Refl
                    Refl
                    (kindWk sig c g mp ins kpi)
                    (kindWk sig c g a ins ka)
                    (kindWk sig (Succ c) (ERet a : g) b1 (InsS ins) kb1)
                    (kindWk sig (Succ c) (ERet a : g) b2 (InsS ins) kb2)
                    (subMultWk sig (Succ c) (ERet a : g) sc (InsS ins) d)
subMultWk sig c g (SMCoTrans c1 c2) ins (SMTrans d1 d2) =
    SMTrans (subMultWk sig c g c1 ins d1) (subMultWk sig c g c2 ins d2)

-- | Weakening for directed zero-bit size ordering evidence.
sizeOrdWk ::
    forall en g' p.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ev :: SizeOrdEv) ->
    Insert c en g g' ->
    SizeOrdHas sig g ev p ->
    SizeOrdHas sig g' (shiftSizeOrd c ev) (shiftTy c p)
sizeOrdWk _ _ g (SOrdVar _) ins (SO_Var l) = SO_Var (lookupWk g ins l)
sizeOrdWk sig c g (SOrdCast ev c1 c2) ins (SO_CastLt dev d1 d2 ki2 kj2) =
    case sizeOrdPredOfD sig g ev dev of
        Is (TSizeLt s _ _) -> case coEnds sig g c1 d1 of
            Is2 _ i2 -> case coEnds sig g c2 d2 of
                Is2 _ j2 -> case shiftSizeSortKind c s of
                    Refl ->
                        SO_CastLt
                            (sizeOrdWk sig c g ev ins dev)
                            (coWk sig c g c1 ins d1)
                            (coWk sig c g c2 ins d2)
                            (kindWk sig c g i2 ins ki2)
                            (kindWk sig c g j2 ins kj2)
sizeOrdWk sig c g (SOrdCast ev c1 c2) ins (SO_CastLe dev d1 d2 ki2 kj2) =
    case sizeOrdPredOfD sig g ev dev of
        Is (TSizeLe s _ _) -> case coEnds sig g c1 d1 of
            Is2 _ i2 -> case coEnds sig g c2 d2 of
                Is2 _ j2 -> case shiftSizeSortKind c s of
                    Refl ->
                        SO_CastLe
                            (sizeOrdWk sig c g ev ins dev)
                            (coWk sig c g c1 ins d1)
                            (coWk sig c g c2 ins d2)
                            (kindWk sig c g i2 ins ki2)
                            (kindWk sig c g j2 ins kj2)
sizeOrdWk sig c g (SOrdReflLe s i) ins (SO_ReflLe ki) = case shiftSizeSortKind c s of
    Refl -> SO_ReflLe (kindWk sig c g i ins ki)
sizeOrdWk sig c g (SOrdZeroLe i) ins (SO_ZeroLe ki) = SO_ZeroLe (kindWk sig c g i ins ki)
sizeOrdWk sig c g (SOrdUpLt i) ins (SO_UpLt ki) = SO_UpLt (kindWk sig c g i ins ki)
sizeOrdWk sig c g (SOrdTransLe _ e1 e2) ins (SO_TransLe d1 d2) =
    SO_TransLe (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdTransLt _ e1 e2) ins (SO_TransLt d1 d2) =
    SO_TransLt (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdTransLtLe _ e1 e2) ins (SO_TransLtLe d1 d2) =
    SO_TransLtLe (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdTransLeLt _ e1 e2) ins (SO_TransLeLt d1 d2) =
    SO_TransLeLt (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdLtToLe e) ins (SO_LtToLe d) = SO_LtToLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdUpMonoLe e) ins (SO_UpMonoLe d) = SO_UpMonoLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdUpMonoLt e) ins (SO_UpMonoLt d) = SO_UpMonoLt (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdLtUp e) ins (SO_LtUp d) = SO_LtUp (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdUpLe e) ins (SO_UpLe d) = SO_UpLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdMaxL i j) ins (SO_MaxL ki kj) = SO_MaxL (kindWk sig c g i ins ki) (kindWk sig c g j ins kj)
sizeOrdWk sig c g (SOrdMaxR i j) ins (SO_MaxR ki kj) = SO_MaxR (kindWk sig c g i ins ki) (kindWk sig c g j ins kj)
sizeOrdWk sig c g (SOrdMaxLubLe e1 e2) ins (SO_MaxLubLe d1 d2) =
    SO_MaxLubLe (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdMaxLubLt _ e1 e2) ins (SO_MaxLubLt d1 d2) =
    SO_MaxLubLt (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)
sizeOrdWk sig c g (SOrdFinInf i) ins (SO_FinInf ki) = SO_FinInf (kindWk sig c g i ins ki)
sizeOrdWk sig c g (SOrdLeInf x) ins (SO_LeInf kx) = SO_LeInf (kindWk sig c g x ins kx)
sizeOrdWk sig c g (SOrdExtZeroLe x) ins (SO_ExtZeroLe kx) = SO_ExtZeroLe (kindWk sig c g x ins kx)
sizeOrdWk sig c g (SOrdFinMonoLe e) ins (SO_FinMonoLe d) = SO_FinMonoLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdFinUnpackLe e) ins (SO_FinUnpackLe d) = SO_FinUnpackLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdFinLt e) ins (SO_FinLt d) = SO_FinLt (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdFinUnpackLt e) ins (SO_FinUnpackLt d) = SO_FinUnpackLt (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdExtLtToLe e) ins (SO_ExtLtToLe d) = SO_ExtLtToLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdExtUpLe e) ins (SO_ExtUpLe d) = SO_ExtUpLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdExtLtToUpLe e) ins (SO_ExtLtToUpLe d) = SO_ExtLtToUpLe (sizeOrdWk sig c g e ins d)
sizeOrdWk sig c g (SOrdExtMaxLubLe e1 e2) ins (SO_ExtMaxLubLe d1 d2) =
    SO_ExtMaxLubLe (sizeOrdWk sig c g e1 ins d1) (sizeOrdWk sig c g e2 ins d2)

-- | Weakening for directed zero-bit size subtyping evidence.
sizeSubWk ::
    forall en g' a b.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (sc :: SizeSubEv) ->
    Insert c en g g' ->
    SizeSubHas sig g sc a b ->
    SizeSubHas sig g' (shiftSizeSub c sc) (shiftTy c a) (shiftTy c b)
sizeSubWk _ _ g (SSubVar _) ins (SSubVarEv l) = SSubVarEv (lookupWk g ins l)
sizeSubWk sig c g (SubCast sc co) ins (SSubCast dsc dco ka1 ka2 kb2) =
    case coEnds sig g co dco of
        Is2 (TSizeSub a1 _) (TSizeSub a2 b2) ->
            SSubCast
                (sizeSubWk sig c g sc ins dsc)
                (coWk sig c g co ins dco)
                (kindWk sig c g a1 ins ka1)
                (kindWk sig c g a2 ins ka2)
                (kindWk sig c g b2 ins kb2)
sizeSubWk sig c g (SubRefl a) ins (SSubRefl ka) = SSubRefl (kindWk sig c g a ins ka)
sizeSubWk sig c g (SubTrans s1 s2) ins (SSubTrans d1 d2) =
    SSubTrans (sizeSubWk sig c g s1 ins d1) (sizeSubWk sig c g s2 ins d2)
sizeSubWk sig c g (SubFun _ mf mp s1 s2) ins (SSubFun kmf kmp ka1 ka2 kb1 kb2 d1 d2) =
    case sizeSubEnds sig g s1 d1 of
        Is2 a2 a1 -> case sizeSubEnds sig g s2 d2 of
            Is2 b1 b2 ->
                SSubFun
                    (kindWk sig c g mf ins kmf)
                    (kindWk sig c g mp ins kmp)
                    (kindWk sig c g a1 ins ka1)
                    (kindWk sig c g a2 ins ka2)
                    (kindWk sig c g b1 ins kb1)
                    (kindWk sig c g b2 ins kb2)
                    (sizeSubWk sig c g s1 ins d1)
                    (sizeSubWk sig c g s2 ins d2)
sizeSubWk sig c g (SubDelay s i k f h le pw) ins (SSubDelay ki kk kf kh dle dpw) =
    case shiftSizeSortKind c s of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) k of
            Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero f) of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) f of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero h) of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) h of
                            Refl ->
                                SSubDelay
                                    (kindWk sig c g i ins ki)
                                    (kindWk sig c g k ins kk)
                                    (kindWk sig c g f ins kf)
                                    (kindWk sig c g h ins kh)
                                    (sizeOrdWk sig c g le ins dle)
                                    ( sizeSubWk
                                        sig
                                        (Succ (Succ c))
                                        (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KTy TSize) : g)
                                        pw
                                        (InsS (InsS ins))
                                        dpw
                                    )

-- | Weakening for typing.
tyWk ::
    forall en g' r.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    HasType sig g e r ->
    HasType sig g' (shiftE c e) (shiftTy c r)
tyWk _ _ _ (EMatch _) _ TyMatch = TyMatch
tyWk _ _ _ EMultOne _ TyMultOne = TyMultOne
tyWk _ _ _ EMultMany _ TyMultMany = TyMultMany
tyWk sig c g (EMultMul p q) ins (TyMultMul dp dq) = TyMultMul (tyWk sig c g p ins dp) (tyWk sig c g q ins dq)
tyWk _ _ _ ESize0 _ TySize0 = TySize0
tyWk sig c g (ESizeUp i) ins (TySizeUp di) = TySizeUp (tyWk sig c g i ins di)
tyWk sig c g (ESizeMax i j) ins (TySizeMax di dj) = TySizeMax (tyWk sig c g i ins di) (tyWk sig c g j ins dj)
tyWk sig c g (ESizeFin i) ins (TySizeFin di) = TySizeFin (tyWk sig c g i ins di)
tyWk _ _ _ ESizeInfty _ TySizeInfty = TySizeInfty
tyWk _ _ g (EVar _) ins (TyVar l) = TyVar (lookupWk g ins l)
tyWk _ _ g (EVar _) ins (TyVarR l) = TyVarR (lookupWk g ins l)
tyWk _ _ g (EVar _) ins (TyVarTR l) = TyVarTR (lookupWk g ins l)
tyWk _ _ _ (ELit _) _ TyLit = TyLit
tyWk sig c g (ELam _ mp a body) ins (TyLam kpi ka db fr) = case typeOfD sig (ETerm a : g) body db of
    Is b -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) b of
        Refl ->
            TyLam
                (kindWk sig c g mp ins kpi)
                (kindWk sig c g a ins ka)
                (tyWk sig (Succ c) (ETerm a : g) body (InsS ins) db)
                (freshShiftTy (Succ c) fr)
tyWk sig c g (ELamR tm vis mp a body) ins (TyLamR kpi ka kb db) = case typeOfD sig (ERet a : g) body db of
    Is b -> case shiftRetFun c tm vis mp a b of
        Refl ->
            TyLamR
                (kindWk sig c g mp ins kpi)
                (kindWk sig c g a ins ka)
                (kindWk sig (Succ c) (ERet a : g) b (InsS ins) kb)
                (tyWk sig (Succ c) (ERet a : g) body (InsS ins) db)
tyWk sig c g (EApp f e) ins (TyApp df de) = TyApp (tyWk sig c g f ins df) (tyWk sig c g e ins de)
tyWk sig c g (EApp f e) ins (TyAppR df re) = case piBody (typeOfD sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (termRepl e) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) e of
            Refl -> TyAppR (tyWk sig c g f ins df) (tyWk sig c g e ins re)
tyWk sig c g (ETLam _ k body) ins (TyTLam wk kb db) = case typeOfD sig (EType k : g) body db of
    Is b -> TyTLam (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb) (tyWk sig (Succ c) (EType k : g) body (InsS ins) db)
tyWk sig c g (ETApp e t) ins (TyTApp de kt) = case allBody (typeOfD sig g e de) of
    Is b -> case shiftInstTy Zero c LEZero (typeRepl t) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
            Refl -> case shiftUnreflect c t of
                Refl -> TyTApp (tyWk sig c g e ins de) (kindWk sig c g t ins kt)
tyWk sig c g (ECoLam t1 t2 body) ins (TyCoLam k1 k2 kb db) = case typeOfD sig (ECoer t1 t2 : g) body db of
    Is b -> TyCoLam (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb) (tyWk sig (Succ c) (ECoer t1 t2 : g) body (InsS ins) db)
tyWk sig c g (ECoLamR t1 t2 body) ins (TyCoLamR k1 k2 kb db) = case typeOfD sig (ECoerR t1 t2 : g) body db of
    Is b -> TyCoLamR (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb) (tyWk sig (Succ c) (ECoerR t1 t2 : g) body (InsS ins) db)
tyWk sig c g (EPack schema w e) ins (TyPack ks kw de) = case schema of
    TExists flag k b -> case shiftInstTy Zero c LEZero (typeRepl w) b of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
            Refl -> case shiftUnreflect c w of
                Refl ->
                    TyPack
                        (kindWk sig c g (TExists flag k b) ins ks)
                        (kindWk sig c g w ins kw)
                        (tyWk sig c g e ins de)
tyWk sig c g (EUnpack mp schema@(TExists _ k b) p r body) ins (TyUnpack kpi trk ks dp db) =
    case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl ->
                TyUnpack
                    (kindWk sig c g mp ins kpi)
                    (shiftKindTRK @c trk)
                    (kindWk sig c g schema ins ks)
                    (tyWk sig c g p ins dp)
                    (tyWk sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db)
tyWk sig c g (EPrivateField schema@(TExists _ k b) orig cur) ins (TyPrivateField trk ks dp dq tr) =
    case shiftWitnessInst c (THidden orig) b of
        Refl -> TyPrivateField (shiftKindTRK @c trk) (kindWk sig c g schema ins ks) (tyWk sig c g orig ins dp) (tyWk sig c g cur ins dq) (traceWk sig c g orig ins tr)
tyWk sig c g (EObservedField schema@(TExists _ _ b) q z) ins (TyObservedField obs dq dz tr) = case witnessOfPack z schema obs of
    Is w -> case shiftWitnessInst c w b of
        Refl -> TyObservedField (witnessWk sig c g z schema ins obs) (tyWk sig c g q ins dq) (tyWk sig c g z ins dz) (traceWk sig c g q ins tr)
tyWk sig c g (EObservedCase schema@(TExists _ k b) p q r arms) ins (TyObservedCase (Is d) (Is ts) ks dp dq tr l ka kr da) =
    case shiftApplyTyArgs (Succ c) (TCon d) ts of
        Refl -> case shiftShiftTys (LEZero :: LE Zero (Succ c)) ts of
            Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                    Refl -> case algKinds sig l of
                        Is kinds -> case algConsVal sig l of
                            Is cs ->
                                TyObservedCase
                                    (Is d)
                                    (Is (shiftTys (Succ c) ts))
                                    (kindWk sig c g schema ins ks)
                                    (tyWk sig c g p ins dp)
                                    (tyWk sig c g q ins dq)
                                    (traceWk sig c g p ins tr)
                                    l
                                    (kargsWk sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                                    (runtimeWk sig c g r ins kr)
                                    (altsWk sig (Succ (Succ c)) (ETerm b : EType k : g) TMultMany arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
tyWk sig c g (EUnpackNested schema@(TExists _ k1 (TExists _ k2 _)) p r arms) ins (TyUnpackNested (Is d) (Is ts) ks dp l ka kr da) =
    case shiftApplyTyArgs (Succ (Succ c)) (TCon d) ts of
        Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case algKinds sig l of
                    Is kinds -> case algConsVal sig l of
                        Is cs ->
                            TyUnpackNested
                                (Is d)
                                (Is (shiftTys (Succ (Succ c)) ts))
                                (kindWk sig c g schema ins ks)
                                (tyWk sig c g p ins dp)
                                l
                                (kargsWk sig (Succ (Succ c)) (EType k2 : EType k1 : g) ts kinds [] (InsS (InsS ins)) ka)
                                (runtimeWk sig c g r ins kr)
                                (altsWk sig (Succ (Succ c)) (EType k2 : EType k1 : g) TMultMany arms cs ts (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
tyWk sig c g (EUnpackCase schema@(TExists _ k _) p r arms) ins (TyUnpackCase (Is d) (Is ts) ks dp l ka kr da) =
    case shiftApplyTyArgs (Succ c) (TCon d) ts of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl -> case algKinds sig l of
                Is kinds -> case algConsVal sig l of
                    Is cs ->
                        TyUnpackCase
                            (Is d)
                            (Is (shiftTys (Succ c) ts))
                            (kindWk sig c g schema ins ks)
                            (tyWk sig c g p ins dp)
                            l
                            (kargsWk sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                            (runtimeWk sig c g r ins kr)
                            (altsWk sig (Succ c) (EType k : g) TMultMany arms cs ts (shiftTy Zero r) (InsS ins) da)
tyWk sig c g (EUnpackPack mp schema w payload body) ins (TyUnpackPack kpi (Is r) dp db) = case schema of
    TExists flag k b -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl ->
                TyUnpackPack
                    (kindWk sig c g mp ins kpi)
                    (Is (shiftTy c r))
                    (tyWk sig c g (EPack (TExists flag k b) w payload) ins dp)
                    (tyWk sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db)
tyWk sig c g (ECoApp f co) ins (TyCoApp df dco) = case coArrBody (typeOfD sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (coerRepl co) b of
        Refl -> TyCoApp (tyWk sig c g f ins df) (coWk sig c g co ins dco)
tyWk sig c g (ECoAppR f co) ins (TyCoAppR df dco) = case rcoArrBody (typeOfD sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (repRepl co) b of
        Refl -> TyCoAppR (tyWk sig c g f ins df) (rcoWk sig c g co ins dco)
tyWk sig c g (ECast e co) ins (TyCastPrim de d) = TyCastPrim (tyWk sig c g e ins de) (coWk sig c g co ins d)
tyWk sig c g (ECast e co) ins (TyCast de dco kt) = case coEnds sig g co dco of
    Is2 _ t2 -> TyCast (tyWk sig c g e ins de) (coWk sig c g co ins dco) (kindWk sig c g t2 ins kt)
tyWk sig c g (ECast e co) ins (TyCastSolo de dc kf) = case coEnds sig g co dc of
    Is2 _ (TSolo field) ->
        TyCastSolo (tyWk sig c g e ins de) (coWk sig c g co ins dc) (kindWk sig c g field ins kf)
tyWk sig c g (ECastR e co) ins (TyCastRSolo de dc kf) = case rcoEnds sig g co dc of
    Is2 _ (TSolo field) ->
        TyCastRSolo (tyWk sig c g e ins de) (rcoWk sig c g co ins dc) (kindWk sig c g field ins kf)
tyWk sig c g (ECastR e rco) ins (TyCastRPrim de d) = TyCastRPrim (tyWk sig c g e ins de) (rcoWk sig c g rco ins d)
tyWk sig c g (ECastR e rco) ins (TyCastR de drco kt) = case rcoEnds sig g rco drco of
    Is2 _ t2 -> TyCastR (tyWk sig c g e ins de) (rcoWk sig c g rco ins drco) (kindWk sig c g t2 ins kt)
tyWk sig c g (ESubMult e sc) ins (TySubMult de dsc) =
    TySubMult (tyWk sig c g e ins de) (subMultWk sig c g sc ins dsc)
tyWk sig c g (ECon d _ ts _ xs kos es) ins (TyCon l lc ka slotsOk) = case algKinds sig l of
    Is ks -> case algConsVal sig l of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case shiftRevTys c ts of
                Refl -> case shiftApplyTyArgs c (TCon d) ts of
                    Refl ->
                        TyCon
                            l
                            lc
                            (kargsWk sig c g ts ks [] ins ka)
                            (slotsOkWk sig c g slots xs kos es (revTys ts) ins slotsOk)
tyWk sig c g (ECaseMatch e r m u) ins (TyCaseMatch de kr dm du) = TyCaseMatch (tyWk sig c g e ins de) (runtimeWk sig c g r ins kr) (tyWk sig c g m ins dm) (tyWk sig c g u ins du)
tyWk sig c g (ESolo e) ins (TySolo ka de) = case typeOfD sig g e de of
    Is a -> TySolo (kindWk sig c g a ins ka) (tyWk sig c g e ins de)
tyWk sig c g (ECaseSolo e arm) ins (TyCaseSolo mult de da kr) = case typeOfD sig g arm da of
    Is (TArr _ _ _ _ r) -> case soloArmMultShift c mult of
        Refl -> TyCaseSolo mult (tyWk sig c g e ins de) (tyWk sig c g arm ins da) (kindWk sig c g r ins kr)
tyWk sig c g (EIntAdd _ a b) ins (TyIntAdd da db) =
    TyIntAdd (tyWk sig c g a ins da) (tyWk sig c g b ins db)
tyWk sig c g (ECaseLit e r _ arms def) ins (TyCaseLit de result valid ds df) = case typeOfD sig g e de of
    Is (TPrim p) -> case shiftShiftTy (LEZero :: LE Zero c) r of
        Refl -> TyCaseLit (tyWk sig c g e ins de) (runtimeWk sig c g r ins result) valid (litBranchesWk sig (Succ c) (ETerm (TPrim p) : g) arms (InsS ins) ds) (tyWk sig (Succ c) (ETerm (TPrim p) : g) def (InsS ins) df)
tyWk sig c g (ECase q e r alts) ins (TyCase kq de l@(LookupAlg ld _) ka kr ok) = case conPartsKArgs ld (typeOfD sig g e de) ka of
    Is2 d ts -> case algKinds sig l of
        Is ks -> case algConsVal sig l of
            Is cs -> case shiftApplyTyArgs c (TCon d) ts of
                Refl ->
                    TyCase
                        (kindWk sig c g q ins kq)
                        (tyWk sig c g e ins de)
                        l
                        (kargsWk sig c g ts ks [] ins ka)
                        (runtimeWk sig c g r ins kr)
                        (altsWk sig c g q alts cs ts r ins ok)
tyWk sig c g (ECaseR q i e co r alts) ins (TyCaseR kq de ki dco l@(LookupAlg ld _) ka kr ok) = case shiftReflect c e of
    Refl -> case conPartsKArgs ld (typeOfD sig g e de) ka of
        Is2 d ts -> case algKinds sig l of
            Is ks -> case algConsVal sig l of
                Is cs -> case shiftApplyTyArgs c (TCon d) ts of
                    Refl ->
                        TyCaseR
                            (kindWk sig c g q ins kq)
                            (tyWk sig c g e ins de)
                            (kindWk sig c g i ins ki)
                            (coWk sig c g co ins dco)
                            l
                            (kargsWk sig c g ts ks [] ins ka)
                            (kindWk sig c g r ins kr)
                            (altsRWk sig c g q alts cs ts i r ins ok)
tyWk sig c g (ELet mp a e b) ins (TyLet kpi ka de db fr li) = case typeOfD sig (ETerm a : g) b db of
    Is r -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl unitBody)) r of
        Refl ->
            TyLet
                (kindWk sig c g mp ins kpi)
                (kindWk sig c g a ins ka)
                (tyWk sig c g e ins de)
                (tyWk sig (Succ c) (ETerm a : g) b (InsS ins) db)
                (freshShiftTy (Succ c) fr)
                (letIndexShift c mp b li)
tyWk sig c g (EFix a e) ins (TyFix ka de) = case shiftShiftTy (LEZero :: LE Zero c) a of
    Refl -> TyFix (kindWk sig c g a ins ka) (tyWk sig (Succ c) (ETerm a : g) e (InsS ins) de)
tyWk sig c g (EAbsurd r co) ins (TyAbsurd dco ap kr) = TyAbsurd (coWk sig c g co ins dco) (apartShift @c ap) (kindWk sig c g r ins kr)
tyWk sig c g (ESizeOrdLam p e) ins (TySizeOrdLam isop kp (Is r) kr de) = case shiftShiftTy (LEZero :: LE Zero c) r of
    Refl ->
        TySizeOrdLam
            (isSizeOrdPredShift @c isop)
            (kindWk sig c g p ins kp)
            (Is (shiftTy c r))
            (kindWk sig c g r ins kr)
            (tyWk sig (Succ c) (ESizeOrd p : g) e (InsS ins) de)
tyWk sig c g (ESizeSubLam a b e) ins (TySizeSubLam ka kb (Is r) kr de) = case shiftShiftTy (LEZero :: LE Zero c) r of
    Refl ->
        TySizeSubLam
            (kindWk sig c g a ins ka)
            (kindWk sig c g b ins kb)
            (Is (shiftTy c r))
            (kindWk sig c g r ins kr)
            (tyWk sig (Succ c) (ESizeSub a b : g) e (InsS ins) de)
tyWk sig c g (ESizeOrdApp f ev) ins (TySizeOrdApp df dev) =
    TySizeOrdApp (tyWk sig c g f ins df) (sizeOrdWk sig c g ev ins dev)
tyWk sig c g (ESizeSubApp f sc) ins (TySizeSubApp df dsc) =
    TySizeSubApp (tyWk sig c g f ins df) (sizeSubWk sig c g sc ins dsc)
tyWk sig c g (EDelay s i f body) ins (TyDelay ki kf dbody) = case shiftSizeSortKind c s of
    Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) f of
            Refl -> TyDelay (kindWk sig c g i ins ki) (kindWk sig c g f ins kf) (tyWk sig c g body ins dbody)
tyWk sig c g (EForce j ev d) ins (TyForce dd kj dev) =
    TyForce (tyWk sig c g d ins dd) (kindWk sig c g j ins kj) (sizeOrdWk sig c g ev ins dev)
tyWk sig c g (ECoerceSize e sc) ins (TyCoerceSize de dsc) =
    TyCoerceSize (tyWk sig c g e ins de) (sizeSubWk sig c g sc ins dsc)
tyWk _ _ _ (ETy _) _ der = case der of {}

-- | 'tyWk' on the alternatives of an ordinary match.
altsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsOk sig g q alts cs ts r ->
    AltsOk sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c r)
altsWk _ _ _ _ [] _ _ _ _ AltsNil = AltsNil
altsWk sig c g q (alt : alts) (MkCon slots : cs) ts r ins (AltsCons sm d ds) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case shiftRevTys c ts of
            Refl -> case shiftTyArgs c (revTys ts) of
                Refl -> case shiftGAltTy c slots pis (revTys ts) r of
                    Refl -> AltsCons (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) sm) (tyWk sig c g alt ins d) (altsWk sig c g q alts cs ts r ins ds)
altsWk _ _ _ _ (_ : _) [] _ _ _ ok = case ok of {}

-- | 'tyWk' on the alternatives of a retained match.
altsRWk ::
    forall en g' d j.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsROk sig g q alts cs ts i d j r ->
    AltsROk sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c i) d j (shiftTy c r)
altsRWk _ _ _ _ [] [] _ _ _ _ AltsRNil = AltsRNil
altsRWk sig c g q (alt : alts) (MkCon slots : cs) ts i r ins (AltsRCons fo fm d ds) =
    case fieldsMultsVal slots fo of
        Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
            Is pis -> case shiftRevTys c ts of
                Refl -> case shiftTyArgs c (revTys ts) of
                    Refl -> case shiftAltTy @d @j c pis fs (tyArgs (revTys ts)) i ts r [] of
                        Refl -> AltsRCons fo (shiftFieldMultsOk c q mpis (tyArgs (revTys ts)) fm) (tyWk sig c g alt ins d) (altsRWk sig c g q alts cs ts i r ins ds)
altsRWk _ _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}
altsRWk _ _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}

-- | Weakening on the arguments of a construction.
slotsOkWkEnv ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    Insert c en g g' ->
    SlotsOk sig g slots xs kos es env ->
    SlotsOk sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftArgs c env)
slotsOkWkEnv _ _ _ [] [] [] [] _ _ SlotsNil = SlotsNil
slotsOkWkEnv sig c g (SEx k : slots) (x : xs) kos es env ins (SlotsEx kx rest) =
    case shiftParamsDK Zero c env k of
        Refl -> SlotsEx (kindWk sig c g x ins kx) (slotsOkWkEnv sig c g slots xs kos es (ArgTy x : env) ins rest)
slotsOkWkEnv sig c g (SEq (MkEqn l rt) : slots) xs (RANom k : kos) es env ins (SlotsEq dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> SlotsEq (coWk sig c g k ins dk) (slotsOkWkEnv sig c g slots xs kos es (ArgCo k : env) ins rest)
slotsOkWkEnv sig c g (SEqR (MkEqn l rt) : slots) xs (RARep k : kos) es env ins (SlotsEqR dk rest) =
    case shiftParamsDTy Zero c env l of
        Refl -> case shiftParamsDTy Zero c env rt of
            Refl -> SlotsEqR (rcoWk sig c g k ins dk) (slotsOkWkEnv sig c g slots xs kos es env ins rest)
slotsOkWkEnv sig c g (SField _ f : slots) xs kos (e : es) env ins (SlotsField de rest) =
    case shiftParamsDTy Zero c env f of
        Refl -> case shiftReflect c e of
            Refl -> SlotsField (tyWk sig c g e ins de) (slotsOkWkEnv sig c g slots xs kos es (ArgTy (reflect e) : env) ins rest)
slotsOkWkEnv sig c g (SPrimField _ : slots) xs kos (e : es) env ins (SlotsPrim de rest) =
    SlotsPrim (tyWk sig c g e ins de) (slotsOkWkEnv sig c g slots xs kos es env ins rest)
slotsOkWkEnv sig c g (SSizeOrd rel s l rt : slots) xs (RASizeOrd ev : kos) es env ins (SlotsSizeOrd dev rest) =
    case shiftSizeOrdPred c rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
        Refl -> case shiftParamsDTy Zero c env l of
            Refl -> case shiftParamsDTy Zero c env rt of
                Refl -> SlotsSizeOrd (sizeOrdWk sig c g ev ins dev) (slotsOkWkEnv sig c g slots xs kos es env ins rest)

-- | 'slotsOkWkEnv' at an environment of type entries.
slotsOkWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOk sig g slots xs kos es (tyArgs env) ->
    SlotsOk sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (tyArgs (shiftTys c env))
slotsOkWk sig c g slots xs kos es env ins ok = case shiftTyArgs c env of
    Refl -> slotsOkWkEnv sig c g slots xs kos es (tyArgs env) ins ok

-- | A shift preserves an algebraic application head.
rigidHeadShift :: forall (c :: Nat) f. RigidHead f -> RigidHead (shiftTy c f)
rigidHeadShift RigidCon = RigidCon
rigidHeadShift (RigidApp h) = RigidApp (rigidHeadShift @c h)

-- | A shift keeps the outer head tag of a type.
tyHeadShift :: forall (c :: Nat) t h. TyHead t h -> TyHead (shiftTy c t) h
tyHeadShift THArr = THArr
tyHeadShift THAll = THAll
tyHeadShift THPi = THPi
tyHeadShift THCoArr = THCoArr
tyHeadShift THCoArrR = THCoArrR
tyHeadShift THCon = THCon
tyHeadShift THPrim = THPrim
tyHeadShift THPro = THPro
tyHeadShift (THApp h) = THApp (rigidHeadShift @c h)
tyHeadShift THExists = THExists
tyHeadShift THMatchability = THMatchability
tyHeadShift THMultiplicity = THMultiplicity
tyHeadShift THMultOne = THMultOne
tyHeadShift THMultMany = THMultMany
tyHeadShift THMultMul = THMultMul
tyHeadShift THSize = THSize
tyHeadShift THExtSize = THExtSize
tyHeadShift THSize0 = THSize0
tyHeadShift THSizeUp = THSizeUp
tyHeadShift THSizeFin = THSizeFin
tyHeadShift THSizeInfty = THSizeInfty
tyHeadShift THSizeLtFin = THSizeLtFin
tyHeadShift THSizeLtExt = THSizeLtExt
tyHeadShift THSizeLeFin = THSizeLeFin
tyHeadShift THSizeLeExt = THSizeLeExt
tyHeadShift THSizeSub = THSizeSub
tyHeadShift THDelayedFin = THDelayedFin
tyHeadShift THDelayedExt = THDelayedExt
tyHeadShift THSizeArr = THSizeArr

-- | A shift keeps two types with different heads apart.
apartShift :: forall (c :: Nat) t1 t2. Apart t1 t2 -> Apart (shiftTy c t1) (shiftTy c t2)
apartShift (ApartLit same order) = ApartLit same order
apartShift (ApartMatch n) = ApartMatch n
apartShift (ApartArrMatch n) = ApartArrMatch n
apartShift (ApartArrMode n) = ApartArrMode n
apartShift (ApartAllMode n) = ApartAllMode n
apartShift (ApartPiMode n) = ApartPiMode n
apartShift (ApartPro n) = ApartPro n
apartShift (ApartCon n) = ApartCon n
apartShift (ApartHead h1 h2 n) = ApartHead (tyHeadShift @c h1) (tyHeadShift @c h2) n

-- | Shifting an empty field-multiplicity list is empty for every telescope.
shiftSlotPisNil :: foreach (c :: Nat) (slots :: List Slot) -> shiftSlotPis c slots [] :~: []
shiftSlotPisNil _ [] = Refl
shiftSlotPisNil c (SEx _ : slots) = shiftSlotPisNil (Succ c) slots
shiftSlotPisNil c (SEq _ : slots) = shiftSlotPisNil (Succ c) slots
shiftSlotPisNil c (SEqR _ : slots) = shiftSlotPisNil (Succ c) slots
shiftSlotPisNil c (SPrimField _ : slots) = shiftSlotPisNil c slots
shiftSlotPisNil c (SSizeOrd _ _ _ _ : slots) = shiftSlotPisNil c slots
shiftSlotPisNil _ (SField _ _ : _) = Refl

-- | A shift moves into the type of an alternative of an ordinary match.
shiftGAltTyEnv ::
    foreach (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (r :: Ty) ->
    shiftTy c (galtTy slots pis env r) :~: galtTy slots (shiftSlotPis c slots pis) (shiftArgs c env) (shiftTy c r)
shiftGAltTyEnv _ [] _ _ _ = Refl
shiftGAltTyEnv c (SEx k : slots) pis env r =
    case shiftGAltTyEnv (Succ c) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDK Zero c env k of
                    Refl -> Refl
shiftGAltTyEnv c (SEq (MkEqn l rt) : slots) pis env r =
    case shiftGAltTyEnv (Succ c) slots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDTy Zero c env l of
                    Refl -> case shiftParamsDTy Zero c env rt of
                        Refl -> Refl
shiftGAltTyEnv c (SEqR (MkEqn l rt) : slots) pis env r =
    case shiftGAltTyEnv (Succ c) slots pis (shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDTy Zero c env l of
                    Refl -> case shiftParamsDTy Zero c env rt of
                        Refl -> Refl
shiftGAltTyEnv c (SPrimField _ : slots) pis env r = case shiftGAltTyEnv c slots pis env r of Refl -> Refl
shiftGAltTyEnv c (SSizeOrd rel s l rt : slots) pis env r =
    case shiftSizeOrdPred c rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
        Refl -> case shiftParamsDTy Zero c env l of
            Refl -> case shiftParamsDTy Zero c env rt of
                Refl -> case shiftGAltTyEnv c slots pis env r of
                    Refl -> Refl
shiftGAltTyEnv c (SField _ f : slots) (altPi : pis) env r =
    case shiftRetFun c ModeP Required altPi (substParamsD Zero env f) (galtTy slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
        Refl ->
            case shiftGAltTyEnv (Succ c) slots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
                Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                    Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                        Refl -> case shiftParamsDTy Zero c env f of
                            Refl -> Refl
shiftGAltTyEnv c (SField _ f : slots) [] env r =
    case shiftSlotPisNil (Succ c) slots of
        Refl -> case shiftRetFun c ModeP Required TMultMany (substParamsD Zero env f) (galtTy slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
            Refl ->
                case shiftGAltTyEnv (Succ c) slots [] (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
                    Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                            Refl -> case shiftParamsDTy Zero c env f of
                                Refl -> Refl

-- | 'shiftGAltTyEnv' at an environment of type entries.
shiftGAltTy ::
    foreach (c :: Nat) (slots :: List Slot) (pis :: List Ty) (env :: List Ty) (r :: Ty) ->
    shiftTy c (galtTy slots pis (tyArgs env) r) :~: galtTy slots (shiftSlotPis c slots pis) (tyArgs (shiftTys c env)) (shiftTy c r)
shiftGAltTy c slots pis env r = case shiftTyArgs c env of
    Refl -> shiftGAltTyEnv c slots pis (tyArgs env) r

-- | Weaken a runtime result type.
runtimeWk :: foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) -> Insert c en g g' -> RuntimeType sig g t -> RuntimeType sig g' (shiftTy c t)
runtimeWk sig c g t i (LiftedResult d) = LiftedResult (kindWk sig c g t i d)
runtimeWk sig c g (TSolo a) ins (SoloResult ka) = SoloResult (kindWk sig c g a ins ka)
runtimeWk _ _ _ (TPrim _) _ PrimitiveResult = PrimitiveResult

-- | Weaken each literal branch at the same depth.
litBranchesWk :: foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (es :: List Expr) -> Insert c en g g' -> LitBranches sig g ks es t -> LitBranches sig g' ks (shiftEs c es) (shiftTy c t)
litBranchesWk _ _ _ [] _ LBNil = LBNil
litBranchesWk sig c g (e : es) ins (LBCons de ds) = LBCons (tyWk sig c g e ins de) (litBranchesWk sig c g es ins ds)

-- | Weakening preserves values.
valueWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (v :: Expr) ->
    Insert c en g g' ->
    Value sig g v ->
    Value sig g' (shiftE c v)
valueWk sig c g v ins val = case val of
    VMatch -> VMatch
    VMultOne -> VMultOne
    VMultMany -> VMultMany
    VMultMul -> VMultMul
    VSize0 -> VSize0
    VSizeUp -> VSizeUp
    VSizeMax -> VSizeMax
    VSizeFin -> VSizeFin
    VSizeInfty -> VSizeInfty
    VLam -> VLam
    VLamR -> VLamR
    VTLam -> VTLam
    VCoLam -> VCoLam
    VCoLamR -> VCoLamR
    VSizeOrdLam -> VSizeOrdLam
    VSizeSubLam -> VSizeSubLam
    VDelay -> VDelay
    VCoerceSize eq vp -> case v of
        ECoerceSize body sc -> case isAtomSizeSubShift c sc of
            Refl -> VCoerceSize eq (valueWk sig c g body ins vp)
    VCon ready -> case v of ECon _ _ _ _ _ _ es -> VCon (readyShift c es ready)
    VLit -> VLit
    VSolo -> VSolo
    VPack vp -> case v of
        EPack _ _ payload -> VPack (valueWk sig c g payload ins vp)
    VSubMult eq vp -> case v of
        ESubMult body sc -> case isAtomSubMultShift c sc of
            Refl -> VSubMult eq (valueWk sig c g body ins vp)
    VCastR crv -> case v of
        ECastR body rco -> VCastR (castRValWk sig c g body rco ins crv)

-- | Weakening preserves delayed values.
delayValWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (v :: Expr) ->
    Insert c en g g' ->
    DelayValue sig g v ->
    DelayValue sig g' (shiftE c v)
delayValWk _ _ _ _ _ DVDelay = DVDelay
delayValWk sig c g (ECoerceSize v _) ins (DVCoerceDelay vp) = DVCoerceDelay (valueWk sig c g v ins vp)

-- | Weakening preserves representational-cast values.
castRValWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (v :: Expr) (rco :: RCo) ->
    Insert c en g g' ->
    CastRValue sig g v rco ->
    CastRValue sig g' (shiftE c v) (shiftRCo c rco)
castRValWk _ _ _ _ _ _ CRVMatch = CRVMatch
castRValWk _ _ _ _ _ _ CRVMultOne = CRVMultOne
castRValWk _ _ _ _ _ _ CRVMultMany = CRVMultMany
castRValWk _ _ _ _ _ _ CRVMultMul = CRVMultMul
castRValWk _ _ _ _ _ _ CRVSize0 = CRVSize0
castRValWk _ _ _ _ _ _ CRVSizeUp = CRVSizeUp
castRValWk _ _ _ _ _ _ CRVSizeMax = CRVSizeMax
castRValWk _ _ _ _ _ _ CRVSizeFin = CRVSizeFin
castRValWk _ _ _ _ _ _ CRVSizeInfty = CRVSizeInfty
castRValWk _ _ _ _ _ _ CRVSolo = CRVSolo
castRValWk _ _ _ _ _ _ CRVLit = CRVLit
castRValWk _ c _ _ _ _ (CRVLam lv) = CRVLam (lamShift c lv)
castRValWk sig c g v _ ins (CRVPack vp) = case v of
    EPack _ _ payload -> CRVPack (valueWk sig c g payload ins vp)
castRValWk sig c g v _ ins (CRVSubMult eq vp) = case v of
    ESubMult body sc -> case isAtomSubMultShift c sc of
        Refl -> CRVSubMult eq (valueWk sig c g body ins vp)
castRValWk _ _ _ _ _ _ CRVDelay = CRVDelay
castRValWk sig c g v _ ins (CRVCoerceSize eq vp) = case v of
    ECoerceSize body sc -> case isAtomSizeSubShift c sc of
        Refl -> CRVCoerceSize eq (valueWk sig c g body ins vp)
castRValWk sig c g (ECon _ _ _ _ _ _ es) rco ins (CRVNew ready neq drco eq) =
    case rcoEnds sig g rco drco of
        Is2 _ u -> case shiftTConSpine c u eq of
            Refl -> CRVNew (readyShift c es ready) neq (rcoWk sig c g rco ins drco) Refl
castRValWk sig c g (ECon _ _ _ _ _ _ es) rco ins (CRVCast ready drco eq) =
    case rcoEnds sig g rco drco of
        Is2 _ u -> case shiftTConSpineCast c u eq of
            Refl -> CRVCast (readyShift c es ready) (rcoWk sig c g rco ins drco) Refl

-- | Weakening preserves package witness observations.
witnessWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (p :: Expr) (schema :: Ty) ->
    Insert c en g g' ->
    PackedWitness sig g p schema w ->
    PackedWitness sig g' (shiftE c p) (shiftTy c schema) (shiftTy c w)
witnessWk sig c g (EPack _ _ e) _ ins (BareWitness v) = BareWitness (valueWk sig c g e ins v)
witnessWk sig c g (ECastR pkg@(EPack (TExists _ k1 _) w e) co) (TExists _ k _) ins (CastWitness v tags) =
    case shiftPackWitness c k w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) pkg co) of
        Refl -> CastWitness (valueWk sig c g e ins v) (shiftSameKindTag c k1 k tags)

-- | Weakening preserves strict-field steps.
fieldWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (xs :: List Expr) ->
    Insert c en g g' ->
    FieldStep ELit (PrimFieldReduction sig g) ord xs ys ->
    FieldStep ELit (PrimFieldReduction sig g') ord (shiftEs c xs) (shiftEs c ys)
fieldWk sig c g (e : _) ins (FieldHere (FieldReduces st)) = FieldHere (FieldReduces (stepWk sig c g e ins st))
fieldWk sig c g (ECastR (ELit _) rco : _) ins (FieldHere (FieldDropsCast d)) = FieldHere (FieldDropsCast (rcoWk sig c g rco ins d))
fieldWk sig c g (ELit _ : xs) ins (FieldPastPrim st) = FieldPastPrim (fieldWk sig c g xs ins st)
fieldWk sig c g (_ : xs) ins (FieldPastLazy t st) = FieldPastLazy t (fieldWk sig c g xs ins st)
fieldWk sig c g xs ins (FieldPastErased t st) = FieldPastErased t (fieldWk sig c g xs ins st)

-- | Weakening preserves contextual steps.
stepWk ::
    forall en g' e'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    Step sig g e e' ->
    Step sig g' (shiftE c e) (shiftE c e')
stepWk sig c g e ins st = case st of
    SConField s -> case e of ECon _ _ _ _ _ _ es -> SConField (fieldWk sig c g es ins s)
    SBeta -> case e of
        EApp (ELam _ _ _ b) a -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl unitBody) a of
                Refl -> SBeta
    SBetaR -> case e of
        EApp (ELamR _ _ _ _ b) a -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl unitBody) a of
                Refl -> SBetaR
    STBeta -> case e of
        ETApp (ETLam _ _ b) t -> case shiftInstE Zero c LEZero (typeRepl t) b of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                Refl -> case shiftUnreflect c t of
                    Refl -> STBeta
    SCoBeta -> case e of
        ECoApp (ECoLam _ _ b) co -> case shiftInstE Zero c LEZero (coerRepl co) b of
            Refl -> SCoBeta
    SCoBetaR -> case e of
        ECoAppR (ECoLamR _ _ b) co -> case shiftInstE Zero c LEZero (repRepl co) b of
            Refl -> SCoBetaR
    SAppL st' -> case e of EApp f _ -> SAppL (stepWk sig c g f ins st')
    STAppL st' -> case e of ETApp e0 _ -> STAppL (stepWk sig c g e0 ins st')
    SCoAppL st' -> case e of ECoApp f _ -> SCoAppL (stepWk sig c g f ins st')
    SCoAppLR st' -> case e of ECoAppR f _ -> SCoAppLR (stepWk sig c g f ins st')
    SObservedScrut s -> case e of EObservedCase _ _ q _ _ -> SObservedScrut (stepWk sig c g q ins s)
    SObservedFieldScrut s -> case e of EObservedField _ q _ -> SObservedFieldScrut (stepWk sig c g q ins s)
    SObservedPack v -> case e of
        EObservedCase schema orig cur@(EPack _ w field) _ arms -> case shiftObservedArms c w (EObservedField schema orig cur) arms of
            Refl -> SObservedPack (valueWk sig c g field ins v)
    SObservedFieldPack v -> case e of EObservedField _ (EPack _ _ field) _ -> SObservedFieldPack (valueWk sig c g field ins v)
    SObservedCast v tags -> case e of
        EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
                w2 = adjustPackWitness k2 w marker
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftPackWitness c k2 w marker of
                            Refl -> case shiftObservedArms c w2 (EObservedField schema orig cur) arms of
                                Refl -> SObservedCast (valueWk sig c g field ins v) (shiftSameKindTag c k1 k2 tags)
    SObservedFieldCast v tags -> case e of
        EObservedField (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> SObservedFieldCast (valueWk sig c g field ins v) (shiftSameKindTag c k1 k2 tags)
    SNestedScrut sp -> case e of EUnpackNested _ p _ _ -> SNestedScrut (stepWk sig c g p ins sp)
    SNestedPack v -> case e of
        EUnpackNested (TExists _ _ inner) (EPack _ w field) _ arms -> case shiftWitnessInst c w inner of
            Refl -> case shiftNestedArms c w arms of
                Refl -> SNestedPack (valueWk sig c g field ins v)
    SNestedCast v tags -> case e of
        EUnpackNested (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftNestedPackArms c k2 w marker arms of
                            Refl -> SNestedCast (valueWk sig c g field ins v) (shiftSameKindTag c k1 k2 tags)
    SOpenCaseScrut sp -> case e of EUnpackCase _ p _ _ -> SOpenCaseScrut (stepWk sig c g p ins sp)
    SOpenCasePack v -> case e of
        EUnpackCase _ (EPack _ w field) _ arms -> case shiftWitnessArms c w arms of
            Refl -> SOpenCasePack (valueWk sig c g field ins v)
    SOpenCaseCast v tags -> case e of
        EUnpackCase (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftPackArms c k2 w marker arms of
                            Refl -> SOpenCaseCast (valueWk sig c g field ins v) (shiftSameKindTag c k1 k2 tags)
    SUnpack trk -> case e of
        EUnpack _ t@(TExists _ _ _) original _ b ->
            let w = THidden original; p = EPrivateField t original original
             in case shiftInstE Zero c LEZero (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) p of
                        Refl -> case shiftInstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) b of
                            Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
                                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                                    Refl -> case shiftUnreflect c w of
                                        Refl -> SUnpack (shiftKindTRK @c trk)
    SSuspendScrut sp -> case e of EPrivateField _ _ cur -> SSuspendScrut (stepWk sig c g cur ins sp)
    SSuspendPack trk v -> case e of
        EPrivateField (TExists _ _ b) orig (EPack _ w field) -> case shiftWitnessInst c w b of
            Refl -> case shiftWitnessInst c (THidden orig) b of
                Refl -> SSuspendPack (shiftKindTRK @c trk) (valueWk sig c g field ins v)
    SSuspendCast trk v tags -> case e of
        EPrivateField (TExists _ k b) orig (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) ->
            let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k w marker b of
                        Refl -> case shiftWitnessInst c (THidden orig) b of
                            Refl -> SSuspendCast (shiftKindTRK @c trk) (valueWk sig c g field ins v) (shiftSameKindTag c k1 k tags)
    SUnpackPack -> case e of
        EUnpackPack _ _ w p b -> case shiftInstE Zero c LEZero (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
            Refl -> case shiftCohRepl c (CoRefl unitBody) p of
                Refl -> case shiftInstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) b of
                    Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                            Refl -> case shiftUnreflect c w of
                                Refl -> SUnpackPack
    SPackCong st' -> case e of EPack _ _ payload -> SPackCong (stepWk sig c g payload ins st')
    SSubMultRefl -> SSubMultRefl
    SSubMultTrans -> SSubMultTrans
    SSubMultCong eq st' -> case e of
        ESubMult e0 sc -> case isAtomSubMultShift c sc of
            Refl -> SSubMultCong eq (stepWk sig c g e0 ins st')
    SSubMultAppOne vp -> case e of
        EApp (ESubMult v _) _ -> SSubMultAppOne (valueWk sig c g v ins vp)
    SSubMultAppArr vp -> case e of
        EApp (ESubMult v _) _ -> SSubMultAppArr (valueWk sig c g v ins vp)
    SSubMultTApp vp -> case e of
        ETApp (ESubMult v (SMCoAll _ _ _ sc)) t -> case shiftInstSubMultCo Zero c LEZero (typeRepl t) sc of
            Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect t) of
                Refl -> case shiftUnreflect c t of
                    Refl -> SSubMultTApp (valueWk sig c g v ins vp)
    SSubMultAppPi vp -> case e of
        EApp (ESubMult v (SMCoPi _ _ _ _ sc)) a -> case shiftInstSubMultCo Zero c LEZero (termRepl a) sc of
            Refl -> case shiftCohRepl c (CoRefl unitBody) a of
                Refl -> SSubMultAppPi (valueWk sig c g v ins vp)
    SCastMatch -> SCastMatch
    SCastMultOne -> SCastMultOne
    SCastMultMany -> SCastMultMany
    SCastMultMul -> SCastMultMul
    SCastSize0 -> SCastSize0
    SCastSizeUp -> SCastSizeUp
    SCastSizeMax -> SCastSizeMax
    SCastSizeFin -> SCastSizeFin
    SCastSizeInfty -> SCastSizeInfty
    SCastLit -> SCastLit
    SCastPack vp -> case e of ECast (EPack _ _ payload) _ -> SCastPack (valueWk sig c g payload ins vp)
    SCastSubMult eq vp -> case e of
        ECast (ESubMult v sc) _ -> case isAtomSubMultShift c sc of
            Refl -> SCastSubMult eq (valueWk sig c g v ins vp)
    SCastDelay -> SCastDelay
    SCastCoerceSize eq vp -> case e of
        ECast (ECoerceSize v sc) _ -> case isAtomSizeSubShift c sc of
            Refl -> SCastCoerceSize eq (valueWk sig c g v ins vp)
    SCastCong eq st' -> case e of
        ECast e0 _ -> case isCastShift c e0 of
            Refl -> SCastCong eq (stepWk sig c g e0 ins st')
    SCastLam lv -> SCastLam (lamShift c lv)
    SCastCon ready dco eq -> case e of
        ECast (ECon _ _ _ _ _ _ es) co -> case coEnds sig g co dco of
            Is2 _ u -> case shiftTConSpineCast c u eq of
                Refl -> SCastCon (readyShift c es ready) (coWk sig c g co ins dco) Refl
    SCastTrans -> SCastTrans
    SCastNomR -> SCastNomR
    SPush ld lc ready dco eq -> case e of
        ECast (ECon _ _ _ _ xs kos es) co -> case algKinds sig ld of
            Is ks -> case algConsVal sig ld of
                Is cs -> case lookupVal cs lc of
                    Is (MkCon slots) -> case coEnds sig g co dco of
                        Is2 _ u -> case shiftTConSpine c u eq of
                            Refl -> case shiftParamsU c [] (conPushTy ks slots) of
                                Refl ->
                                    let seed = CoRefl (substParams [] (conPushTy ks slots))
                                        c0 = kpushParams ks co seed Zero
                                     in case shiftKPushParams c ks co seed Zero of
                                            Refl -> case shiftKPushXs c slots c0 xs kos es of
                                                Refl -> case shiftKPushKos c slots c0 xs kos es of
                                                    Refl -> case shiftKPushEs c slots c0 xs kos es of
                                                        Refl -> SPush ld lc (readyShift c es ready) (coWk sig c g co ins dco) Refl
    SCastRCong eq st' -> case e of
        ECastR e0 _ -> case isCastShift c e0 of
            Refl -> SCastRCong eq (stepWk sig c g e0 ins st')
    SCastRNom -> SCastRNom
    SCastRTrans -> SCastRTrans
    SPushRCon ready drco eq -> case e of
        ECastR (ECon _ j _ ord xs kos es) rco -> case rcoEnds sig g rco drco of
            Is2 _ u -> case shiftTConSpine c u eq of
                Refl -> case shiftPushXsOrdR c ord j rco xs Zero xs kos es of
                    Refl -> case shiftPushEsOrdR c ord j rco xs Zero kos es kos es of
                        Refl -> case shiftPushKosOrdR c ord j rco xs Zero kos es kos es of
                            Refl -> SPushRCon (readyShift c es ready) (rcoWk sig c g rco ins drco) Refl
    SPushRApp -> SPushRApp
    SPushRAppR -> SPushRAppR
    SPushRAppSM fsm vp -> case e of
        EApp (ECastR (ESubMult v _) _) _ -> SPushRAppSM (funSubMultShift c fsm) (valueWk sig c g v ins vp)
    SPushRAppCS vp -> case e of
        EApp (ECastR (ECoerceSize v _) _) _ -> SPushRAppCS (valueWk sig c g v ins vp)
    SPushRTApp drco -> case e of ETApp (ECastR _ rco) _ -> SPushRTApp (rcoWk sig c g rco ins drco)
    SPushRTAppK drco -> case e of
        ETApp (ECastR _ rco) t -> case shiftUnreflect c t of
            Refl -> SPushRTAppK (rcoWk sig c g rco ins drco)
    SPushRTAppArr shk drco -> case e of ETApp (ECastR _ rco) _ -> SPushRTAppArr (shiftSameHigherKind @c shk) (rcoWk sig c g rco ins drco)
    SPushRTAppSM vp drco -> case e of
        ETApp (ECastR (ESubMult v _) rco) _ -> SPushRTAppSM (valueWk sig c g v ins vp) (rcoWk sig c g rco ins drco)
    SPushRTAppKSM vp drco -> case e of
        ETApp (ECastR (ESubMult v _) rco) t -> case shiftUnreflect c t of
            Refl -> SPushRTAppKSM (valueWk sig c g v ins vp) (rcoWk sig c g rco ins drco)
    SPushRTAppArrSM vp shk drco -> case e of
        ETApp (ECastR (ESubMult v _) rco) _ -> SPushRTAppArrSM (valueWk sig c g v ins vp) (shiftSameHigherKind @c shk) (rcoWk sig c g rco ins drco)
    SPushRCoApp -> SPushRCoApp
    SPushRCoAppR -> SPushRCoAppR
    SCaseMatchScrut st' -> case e of ECaseMatch scrut _ _ _ -> SCaseMatchScrut (stepWk sig c g scrut ins st')
    SCaseMatchM -> SCaseMatchM
    SCaseMatchU -> SCaseMatchU
    SCaseMatchCastM -> SCaseMatchCastM
    SCaseMatchCastU -> SCaseMatchCastU
    SCastSolo -> SCastSolo
    SCaseSolo -> SCaseSolo
    SCaseSoloScrut s -> case e of
        ECaseSolo producer _ -> SCaseSoloScrut (stepWk sig c g producer ins s)
    SCaseSoloCast d -> case e of
        ECaseSolo (ECastR (ESolo _) r) _ -> SCaseSoloCast (rcoWk sig c g r ins d)
    SIntAddLeft (FieldReduces s) -> case e of
        EIntAdd _ a _ -> SIntAddLeft (FieldReduces (stepWk sig c g a ins s))
    SIntAddLeft (FieldDropsCast d) -> case e of
        EIntAdd _ (ECastR (ELit _) r) _ -> SIntAddLeft (FieldDropsCast (rcoWk sig c g r ins d))
    SIntAddRight (FieldReduces s) -> case e of
        EIntAdd _ _ b -> SIntAddRight (FieldReduces (stepWk sig c g b ins s))
    SIntAddRight (FieldDropsCast d) -> case e of
        EIntAdd _ _ (ECastR (ELit _) r) -> SIntAddRight (FieldDropsCast (rcoWk sig c g r ins d))
    SIntAddValues -> case e of EIntAdd _ (ELit (LInt _)) (ELit (LInt _)) -> SIntAddValues
    SCaseLitScrut st' -> case e of ECaseLit a _ _ _ _ -> SCaseLitScrut (stepWk sig c g a ins st')
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> case shiftInstE Zero c LEZero (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
            Refl -> case shiftBranchAt (Succ c) (findLit l keys) arms def of
                Refl -> SLitCase
    SLitCaseCast drco -> case e of
        ECaseLit (ECastR (ELit l) rco) _ keys arms def -> case shiftInstE Zero c LEZero (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
            Refl -> case shiftBranchAt (Succ c) (findLit l keys) arms def of
                Refl -> SLitCaseCast (rcoWk sig c g rco ins drco)
    SCaseScrut st' -> case e of ECase _ e0 _ _ -> SCaseScrut (stepWk sig c g e0 ins st')
    SCase ready l -> case e of
        ECase _ (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts l of
            Is alt -> case shiftApplyOrd c ord alt xs kos es of
                Refl -> SCase (readyShift c es ready) (lookupShiftE c l)
    SCaseRScrut st' -> case e of ECaseR _ _ e0 _ _ _ -> SCaseRScrut (stepWk sig c g e0 ins st')
    SCaseR ready l -> case e of
        ECaseR _ _ (ECon _ _ _ ord [] [] es) _ _ alts -> case lookupVal alts l of
            Is alt -> case shiftApplyOrd c ord alt [] [] es of
                Refl -> SCaseR (readyShift c es ready) (lookupShiftE c l)
    SLet -> case e of
        ELet _ _ a b -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl unitBody) a of
                Refl -> SLet
    SFix -> case e of
        EFix t e0 -> case shiftInstE Zero c LEZero (termRepl (EFix t e0)) e0 of
            Refl -> SFix
    SSizeOrdBeta -> case e of
        ESizeOrdApp (ESizeOrdLam _ b) ev -> case shiftInstE Zero c LEZero (sizeOrdRepl ev) b of
            Refl -> SSizeOrdBeta
    SSizeSubBeta -> case e of
        ESizeSubApp (ESizeSubLam _ _ b) sc -> case shiftInstE Zero c LEZero (sizeSubRepl sc) b of
            Refl -> SSizeSubBeta
    SSizeOrdAppL st' -> case e of ESizeOrdApp f _ -> SSizeOrdAppL (stepWk sig c g f ins st')
    SSizeSubAppL st' -> case e of ESizeSubApp f _ -> SSizeSubAppL (stepWk sig c g f ins st')
    SForceCong st' -> case e of EForce _ _ d -> SForceCong (stepWk sig c g d ins st')
    SForceBeta -> SForceBeta
    SForceSubDelay vp -> case e of
        EForce j ev (ECoerceSize v (SubDelay _ _ _ _ _ _ pw)) ->
            case shiftInstSizeSubDelay c pw j ev of
                Refl -> SForceSubDelay (valueWk sig c g v ins vp)
    SCoerceSizeRefl -> SCoerceSizeRefl
    SCoerceSizeTrans -> SCoerceSizeTrans
    SCoerceSizeCast -> SCoerceSizeCast
    SCoerceSizeCong eq st' -> case e of
        ECoerceSize e0 sc -> case isAtomSizeSubShift c sc of
            Refl -> SCoerceSizeCong eq (stepWk sig c g e0 ins st')
    SCoerceSizeAppFun vp -> case e of
        EApp (ECoerceSize v _) _ -> SCoerceSizeAppFun (valueWk sig c g v ins vp)
    SPushRSizeOrdAppLt drco -> case e of
        ESizeOrdApp (ECastR _ rco) _ -> SPushRSizeOrdAppLt (rcoWk sig c g rco ins drco)
    SPushRSizeOrdAppLe drco -> case e of
        ESizeOrdApp (ECastR _ rco) _ -> SPushRSizeOrdAppLe (rcoWk sig c g rco ins drco)
    SPushRSizeSubApp drco -> case e of
        ESizeSubApp (ECastR _ rco) _ -> SPushRSizeSubApp (rcoWk sig c g rco ins drco)
    SPushRForce dv drco -> case e of
        EForce _ _ (ECastR v rco) -> SPushRForce (delayValWk sig c g v ins dv) (rcoWk sig c g rco ins drco)

-- | Weakening preserves multi-step traces.
traceWk ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (p :: Expr) ->
    Insert c en g g' ->
    StepsTo sig g p q ->
    StepsTo sig g' (shiftE c p) (shiftE c q)
traceWk _ _ _ _ _ StarRefl = StarRefl
traceWk sig c g p ins (StarStep s rest) = case stepTarget sig g p s of
    Is q -> StarStep (stepWk sig c g p ins s) (traceWk sig c g q ins rest)

-- | Every entry in @g@ has no free variables beyond the entries below it.
type ScopedCtx :: List Entry -> Type
data ScopedCtx g where
    ScopedNil :: ScopedCtx []
    ScopedCons :: shiftEntry (lenCtx g) en :~: en -> ScopedCtx g -> ScopedCtx (en : g)

-- | Append one entry at the bottom of a context without changing any existing index.
snocCtx :: List Entry -> Entry -> List Entry
snocCtx [] b = [b]
snocCtx (en : g) b = en : snocCtx g b

-- | Insertion at the end of a scoped context equals 'snocCtx'.
insertAtEnd :: ScopedCtx g -> foreach (b :: Entry) -> Insert (lenCtx g) b g (snocCtx g b)
insertAtEnd ScopedNil _ = InsZ
insertAtEnd (ScopedCons Refl sc) b = InsS (insertAtEnd sc b)

-- | Proof that @g'@ appends @b@ at the bottom of @g@.
type Snoc :: List Entry -> Entry -> List Entry -> Type
data Snoc g b g' where
    SnocNil :: Snoc [] b [b]
    SnocCons :: Snoc g b g' -> Snoc (en : g) b (en : g')

-- | Construct 'Snoc' for any context and bottom entry.
snocAll :: foreach (g :: List Entry) (b :: Entry) -> Snoc g b (snocCtx g b)
snocAll [] _ = SnocNil
snocAll (_ : g) b = SnocCons (snocAll g b)

-- | Relevance preserves bottom-appending.
snocRel :: Snoc g b g' -> Snoc (relCtx g) (relEntry b) (relCtx g')
snocRel SnocNil = SnocNil
snocRel (SnocCons r) = SnocCons (snocRel r)

-- | Appending an entry at the bottom preserves every existing context lookup verbatim.
snocLookup :: Snoc g b g' -> LookupEntry g x en -> LookupEntry g' x en
snocLookup SnocNil l = case l of {}
snocLookup (SnocCons _) EHere = EHere
snocLookup (SnocCons r) (EThere l) = EThere (snocLookup r l)

snocWfKind :: Snoc g b g' -> WfKind sig g k -> WfKind sig g' k
snocWfKind _ WfKType = WfKType
snocWfKind _ WfKPrimIndex = WfKPrimIndex
snocWfKind r (WfKTy ka) = WfKTy (snocKind r ka)
snocWfKind r (WfKFun km w1 w2 trk) = WfKFun (snocKind r km) (snocWfKind r w1) (snocWfKind (SnocCons r) w2) trk
snocWfKind r (WfKCoFun k1 ks w2 trk) = WfKCoFun (snocKind r k1) (snocKind r ks) (snocWfKind (SnocCons r) w2) trk

snocKind :: Snoc g b g' -> HasKind sig g t k -> HasKind sig g' t k
snocKind _ KMatchability = KMatchability
snocKind _ KMultiplicity = KMultiplicity
snocKind _ KMultOne = KMultOne
snocKind _ KMultMany = KMultMany
snocKind r (KMultMul hp hq) = KMultMul (snocKind r hp) (snocKind r hq)
snocKind _ KSize = KSize
snocKind _ KExtSize = KExtSize
snocKind _ KSize0 = KSize0
snocKind r (KSizeUp hi) = KSizeUp (snocKind r hi)
snocKind r (KSizeMax hi hj) = KSizeMax (snocKind r hi) (snocKind r hj)
snocKind r (KSizeFin hi) = KSizeFin (snocKind r hi)
snocKind _ KSizeInfty = KSizeInfty
snocKind r (KSizeLt hi hj) = KSizeLt (snocKind r hi) (snocKind r hj)
snocKind r (KSizeLe hi hj) = KSizeLe (snocKind r hi) (snocKind r hj)
snocKind r (KSizeSub ha hb) = KSizeSub (snocKind r ha) (snocKind r hb)
snocKind r (KDelayed hi hf) = KDelayed (snocKind r hi) (snocKind r hf)
snocKind r (KSizeArr hp hb) = KSizeArr (snocKind r hp) (snocKind r hb)
snocKind r (KVarT l) = KVarT (snocLookup r l)
snocKind r (KVarTR l) = KVarTR (snocLookup r l)
snocKind r (KVarR l) = KVarR (snocLookup r l)
snocKind r (KVarO l) = KVarO (snocLookup r l)
snocKind _ KPrim = KPrim
snocKind r (KSolo ka) = KSolo (snocKind r ka)
snocKind r (KArrSolo km kp ka kb) = KArrSolo (snocKind r km) (snocKind r kp) (snocKind r ka) (snocKind r kb)
snocKind r (KArrPrim km kpi ka) = KArrPrim (snocKind r km) (snocKind r kpi) (snocKind r ka)
snocKind r (KArr km kpi ka kb) = KArr (snocKind r km) (snocKind r kpi) (snocKind r ka) (snocKind r kb)
snocKind r (KAll km wk kb) = KAll (snocKind r km) (snocWfKind r wk) (snocKind (SnocCons r) kb)
snocKind r (KExists wk kb) = KExists (snocWfKind r wk) (snocKind (SnocCons r) kb)
snocKind r (KPi canon kpi ka kb) = KPi canon (snocKind r kpi) (snocKind r ka) (snocKind (SnocCons r) kb)
snocKind r (KCoArr k1 k2 kb) = KCoArr (snocKind r k1) (snocKind r k2) (snocKind (SnocCons r) kb)
snocKind r (KCoArrR k1 k2 kb) = KCoArrR (snocKind r k1) (snocKind r k2) (snocKind (SnocCons r) kb)
snocKind r (KHidden trk dp) = KHidden trk (snocTy (snocRel r) dp)
snocKind r (KFamily l ka) = KFamily l (snocKArgs r ka)
snocKind _ (KCon l) = KCon l
snocKind r (KApp hf ha trk) = KApp (snocKind r hf) (snocKind r ha) trk
snocKind r (KCApp hf dco trk) = KCApp (snocKind r hf) (snocCo (snocRel r) dco) trk
snocKind r (KCast shk ht hkco) = KCast shk (snocKind r ht) (snocKCo r hkco)
snocKind r (KPro ld kts lc fo kfs) = KPro ld (snocKArgs r kts) lc fo (snocKFields r kfs)
snocKind r (KTm de eq) = KTm (snocTy (snocRel r) de) eq

snocKArgs :: Snoc g b g' -> KArgs sig g ts ks env -> KArgs sig g' ts ks env
snocKArgs _ KArgsNil = KArgsNil
snocKArgs r (KArgsCons k ks) = KArgsCons (snocKind r k) (snocKArgs r ks)

snocKFields :: Snoc g b g' -> KFields sig g ts fs env -> KFields sig g' ts fs env
snocKFields _ KFieldsNil = KFieldsNil
snocKFields r (KFieldsCons k ks) = KFieldsCons (snocKind r k) (snocKFields r ks)

snocMatchHead :: Snoc g b g' -> MatchHead sig g f -> MatchHead sig g' f
snocMatchHead _ (MHRigid h) = MHRigid h
snocMatchHead r (MHTyped hk) = MHTyped (snocKind r hk)

snocKCo :: Snoc g b g' -> KCoHas sig g kco k1 k2 -> KCoHas sig g' kco k1 k2
snocKCo r (KCRefl w) = KCRefl (snocWfKind r w)
snocKCo r (KCSym d) = KCSym (snocKCo r d)
snocKCo r (KCTrans d1 d2) = KCTrans (snocKCo r d1) (snocKCo r d2)
snocKCo r (KCTy w1 w2 d) = KCTy (snocWfKind r w1) (snocWfKind r w2) (snocCo r d)
snocKCo r (KCFun skt dm km1 km2 dk1 wk1 wk2 wkb1 wkb2 t1 t2 dk2) =
    KCFun
        skt
        (snocCo r dm)
        (snocKind r km1)
        (snocKind r km2)
        (snocKCo r dk1)
        (snocWfKind r wk1)
        (snocWfKind r wk2)
        (snocWfKind (SnocCons r) wkb1)
        (snocWfKind (SnocCons r) wkb2)
        t1
        t2
        (snocKCo (SnocCons r) dk2)
snocKCo r (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 t1 t2 de1 de2 dk ad) =
    KCCoFun
        (snocKind r kt1)
        (snocKind r ks1)
        (snocKind r kt2)
        (snocKind r ks2)
        (snocWfKind (SnocCons r) wkb1)
        (snocWfKind (SnocCons r) wkb2)
        t1
        t2
        (snocCo r de1)
        (snocCo r de2)
        (snocKCo (SnocCons r) dk)
        ad
snocKCo r (KCAllDom d) = KCAllDom (snocRCo r d)

snocCo :: Snoc g b g' -> CoHas sig g co t1 t2 -> CoHas sig g' co t1 t2
snocCo r (CRefl h) = CRefl (snocKind r h)
snocCo r (CSym c) = CSym (snocCo r c)
snocCo r (CTrans c1 c2) = CTrans (snocCo r c1) (snocCo r c2)
snocCo r (CVar l) = CVar (snocLookup r l)
snocCo r (CFamily l i ka sel) = CFamily l i (snocKArgs r ka) sel
snocCo r (CFamilyCong l ds ka kb) = CFamilyCong l (snocCoArgs r ds) (snocKArgs r ka) (snocKArgs r kb)
snocCo r (CCon cs k1 k2) = CCon (snocCoArgs r cs) (snocKind r k1) (snocKind r k2)
snocCo r (CApp d1 d2 k1 k2) = CApp (snocCo r d1) (snocCo r d2) (snocKind r k1) (snocKind r k2)
snocCo r (CCApp d0 k1 k2) = CCApp (snocCo r d0) (snocKind r k1) (snocKind r k2)
snocCo r (CAppL h1 h2 d) = CAppL (snocMatchHead r h1) (snocMatchHead r h2) (snocCo r d)
snocCo r (CAppR h1 h2 d) = CAppR (snocMatchHead r h1) (snocMatchHead r h2) (snocCo r d)
snocCo r (CPro cs k1 k2) = CPro (snocCoArgs r cs) (snocKind r k1) (snocKind r k2)
snocCo r (CStep st de dr) = CStep (snocStepWith (snocRel r) st) (snocTy (snocRel r) de) (snocTy (snocRel r) dr)
snocCo r (CNthCon c eq1 eq2 l1 l2) = CNthCon (snocCo r c) eq1 eq2 l1 l2
snocCo r (CNthPro c l1 l2) = CNthPro (snocCo r c) l1 l2
snocCo r (CCaseR di dr ds ks dl du) = CCaseR (snocCo r di) (snocCo r dr) (snocCo r ds) (snocCoArgs r ks) (snocTy (snocRel r) dl) (snocTy (snocRel r) du)
snocCo r (CCase dr ds ks dl du) = CCase (snocCo r dr) (snocCo r ds) (snocCoArgs r ks) (snocTy (snocRel r) dl) (snocTy (snocRel r) du)
snocCo r (CCall cs d1 d2) = CCall (snocCoArgs r cs) (snocTy (snocRel r) d1) (snocTy (snocRel r) d2)
snocCo r (CMultMul c1 c2) = CMultMul (snocCo r c1) (snocCo r c2)
snocCo r (CSelMult v1 v2 d) = CSelMult v1 v2 (snocCo r d)
snocCo r (CSelMultR v1 v2 d) = CSelMultR v1 v2 (snocRCo r d)
snocCo r (CArr km dpi d1 d2) = CArr (snocKind r km) (snocCo r dpi) (snocCo r d1) (snocCo r d2)
snocCo r (CAll km wk d) = CAll (snocKind r km) (snocWfKind r wk) (snocCo (SnocCons r) d)
snocCo r (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    CAllD
        skt
        (snocCo r dm)
        (snocKind r km1)
        (snocKind r km2)
        (snocKCo r dk)
        (snocWfKind r wk1)
        (snocWfKind r wk2)
        (snocKind (SnocCons r) kb1)
        (snocKind (SnocCons r) kb2)
        (snocCo (SnocCons r) db)
snocCo r (CExists d h1 h2) = CExists (snocCo r d) (snocKind r h1) (snocKind r h2)
snocCo r (CPi v kpi ka k1 k2 d) = CPi v (snocKind r kpi) (snocKind r ka) (snocKind (SnocCons r) k1) (snocKind (SnocCons r) k2) (snocCo (SnocCons r) d)
snocCo r (CPiD v dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) =
    CPiD v (snocCo r dpi) (snocKind r kpi1) (snocKind r kpi2) (snocCo r d1) (snocKind r ka1) (snocKind r ka2) (snocKind (SnocCons r) k1) (snocKind (SnocCons r) k2) (snocCo (SnocCons r) d2)
snocCo r (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad) =
    CCoArr
        (snocKind r kt1)
        (snocKind r ks1)
        (snocKind r kt2)
        (snocKind r ks2)
        (snocKind (SnocCons r) kb1)
        (snocKind (SnocCons r) kb2)
        (snocCo r d1)
        (snocCo r d2)
        (snocCo (SnocCons r) db)
        ad
snocCo r (CPiDom d) = CPiDom (snocCo r d)
snocCo r (CDom v1 v2 d) = CDom v1 v2 (snocCo r d)
snocCo r (CCod d) = CCod (snocCo r d)
snocCo r (CInst d da k1 k2) = CInst (snocCo r d) (snocCo r da) (snocKind r k1) (snocKind r k2)
snocCo r (CInstR d da k1 k2) = CInstR (snocCo r d) (snocCo r da) (snocKind r k1) (snocKind r k2)
snocCo r (CCoInst d d1 d2) = CCoInst (snocCo r d) (snocCo r d1) (snocCo r d2)
snocCo r (CGReflFun kt) = CGReflFun (snocKind r kt)
snocCo r (CGRefl kt d kc) = CGRefl (snocKind r kt) (snocCo r d) (snocKind r kc)
snocCo r (CFieldR d eq1 eq2 ld lc sl sa ok e1 e2) = CFieldR (snocRCo r d) eq1 eq2 ld lc sl sa (snocSlotsOk r ok) e1 e2
snocCo r (CCoArrL d) = CCoArrL (snocRCo r d)
snocCo r (CCoArrR d) = CCoArrR (snocRCo r d)
snocCo r (CKindDom d) = CKindDom (snocKCo r d)
snocCo r (CLam kpi da ka1 ka2 db du1 fr1 du2 fr2) =
    CLam (snocKind r kpi) (snocCo r da) (snocKind r ka1) (snocKind r ka2) (snocCo (SnocCons r) db) (snocTy (SnocCons (snocRel r)) du1) fr1 (snocTy (SnocCons (snocRel r)) du2) fr2
snocCo r (CLamR v kpi da ka1 ka2 db kr1 du1 kr2 du2) =
    CLamR v (snocKind r kpi) (snocCo r da) (snocKind r ka1) (snocKind r ka2) (snocCo (SnocCons r) db) (snocKind (SnocCons (snocRel r)) kr1) (snocTy (SnocCons (snocRel r)) du1) (snocKind (SnocCons (snocRel r)) kr2) (snocTy (SnocCons (snocRel r)) du2)
snocCo r (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) =
    CTLam skt (snocKCo r dk) (snocWfKind r wk1) (snocWfKind r wk2) (snocCo (SnocCons r) db) (snocKind (SnocCons (snocRel r)) kr1) (snocTy (SnocCons (snocRel r)) du1) (snocKind (SnocCons (snocRel r)) kr2) (snocTy (SnocCons (snocRel r)) du2)
snocCo r (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2) =
    CCoLam (snocKind r kt1) (snocKind r ks1) (snocKind r kt2) (snocKind r ks2) (snocCo r d1) (snocCo r d2) (snocCo (SnocCons r) db) ad (snocKind (SnocCons (snocRel r)) kr1) (snocTy (SnocCons (snocRel r)) du1) (snocKind (SnocCons (snocRel r)) kr2) (snocTy (SnocCons (snocRel r)) du2)
snocCo r (CFix da ka1 ka2 db du1 du2) =
    CFix (snocCo r da) (snocKind r ka1) (snocKind r ka2) (snocCo (SnocCons r) db) (snocTy (SnocCons (snocRel r)) du1) (snocTy (SnocCons (snocRel r)) du2)
snocCo r (CLet kpi da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2) =
    CLet (snocKind r kpi) (snocCo r da) (snocKind r ka1) (snocKind r ka2) (snocCo r de) (snocTy (snocRel r) dv1) (snocTy (snocRel r) dv2) (snocCo (SnocCons r) db) (snocTy (SnocCons (snocRel r)) du1) fr1 li1 (snocTy (SnocCons (snocRel r)) du2) fr2 li2
snocCo r (CAbsurd dr kr1 kr2 d1 ap1 d2 ap2) =
    CAbsurd (snocCo r dr) (snocKind r kr1) (snocKind r kr2) (snocCo (snocRel r) d1) ap1 (snocCo (snocRel r) d2) ap2
snocCo r (CSizeUp d) = CSizeUp (snocCo r d)
snocCo r (CSizeUpDom d) = CSizeUpDom (snocCo r d)
snocCo r (CSizeMax d1 d2) = CSizeMax (snocCo r d1) (snocCo r d2)
snocCo r (CSizeFin d) = CSizeFin (snocCo r d)
snocCo r (CSizeFinDom d) = CSizeFinDom (snocCo r d)
snocCo r (CSizeLt d1 d2) = CSizeLt (snocCo r d1) (snocCo r d2)
snocCo r (CSizeLe d1 d2) = CSizeLe (snocCo r d1) (snocCo r d2)
snocCo r (CSizeOrdLtL d) = CSizeOrdLtL (snocCo r d)
snocCo r (CSizeOrdLeL d) = CSizeOrdLeL (snocCo r d)
snocCo r (CSizeOrdLtR d) = CSizeOrdLtR (snocCo r d)
snocCo r (CSizeOrdLeR d) = CSizeOrdLeR (snocCo r d)
snocCo r (CSizeSub d1 d2) = CSizeSub (snocCo r d1) (snocCo r d2)
snocCo r (CSizeSubL d) = CSizeSubL (snocCo r d)
snocCo r (CSizeSubR d) = CSizeSubR (snocCo r d)
snocCo r (CDelayed d1 d2) = CDelayed (snocCo r d1) (snocCo r d2)
snocCo r (CDelayedSize d) = CDelayedSize (snocRCo r d)
snocCo r (CDelayedFn d) = CDelayedFn (snocRCo r d)
snocCo r (CSizeArr d1 d2) = CSizeArr (snocCo r d1) (snocCo r d2)
snocCo r (CSizeArrDom d) = CSizeArrDom (snocRCo r d)
snocCo r (CSizeArrCod d) = CSizeArrCod (snocCo r d)

snocCoArgs :: Snoc g b g' -> CoArgs sig g kos ts1 ts2 -> CoArgs sig g' kos ts1 ts2
snocCoArgs _ CoArgsNil = CoArgsNil
snocCoArgs r (CoArgsCons c cs) = CoArgsCons (snocCo r c) (snocCoArgs r cs)

snocRCo :: Snoc g b g' -> RCoHas sig g rco t1 t2 -> RCoHas sig g' rco t1 t2
snocRCo r (RCRefl h) = RCRefl (snocKind r h)
snocRCo r (RCSym d) = RCSym (snocRCo r d)
snocRCo r (RCTrans d1 d2) = RCTrans (snocRCo r d1) (snocRCo r d2)
snocRCo r (RCSub d) = RCSub (snocCo r d)
snocRCo r (RCCoArrRR d) = RCCoArrRR (snocRCo r d)
snocRCo r (RCCoArrLR d) = RCCoArrLR (snocRCo r d)
snocRCo r (RCVar l) = RCVar (snocLookup r l)
snocRCo r (RCNew ld ka) = RCNew ld (snocKArgs r ka)
snocRCo r (RCArr km dpi d1 d2) = RCArr (snocKind r km) (snocCo r dpi) (snocRCo r d1) (snocRCo r d2)
snocRCo r (RCAll km wk d) = RCAll (snocKind r km) (snocWfKind r wk) (snocRCo (SnocCons r) d)
snocRCo r (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    RCAllD
        skt
        (snocCo r dm)
        (snocKind r km1)
        (snocKind r km2)
        (snocKCo r dk)
        (snocWfKind r wk1)
        (snocWfKind r wk2)
        (snocKind (SnocCons r) kb1)
        (snocKind (SnocCons r) kb2)
        (snocRCo (SnocCons r) db)
snocRCo r (RCReplay trk seen orig cur kw tr) = RCReplay trk (snocWitness r seen) (snocTy r orig) (snocTy r cur) (snocKind r kw) (snocTrace r tr)
snocRCo r (RCPackKind v dp kt dc) = RCPackKind (snocValue r v) (snocTy r dp) (snocKind r kt) (snocRCo r dc)
snocRCo r (RCPackField v dp kt dc) = RCPackField (snocValue r v) (snocTy r dp) (snocKind r kt) (snocRCo r dc)
snocRCo r (RCExists d h1 h2) = RCExists (snocRCo r d) (snocKind r h1) (snocKind r h2)
snocRCo r (RCPi o kpi ka k1 k2 d) = RCPi o (snocKind r kpi) (snocKind r ka) (snocKind (SnocCons r) k1) (snocKind (SnocCons r) k2) (snocRCo (SnocCons r) d)
snocRCo r (RCPiD o dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) =
    RCPiD o (snocCo r dpi) (snocKind r kpi1) (snocKind r kpi2) (snocCo r d1) (snocKind r ka1) (snocKind r ka2) (snocKind (SnocCons r) k1) (snocKind (SnocCons r) k2) (snocRCo (SnocCons r) d2)
snocRCo r (RCCon rs lr drs k1 k2) = RCCon rs lr (snocRCoArgs r drs) (snocKind r k1) (snocKind r k2)
snocRCo r (RCApp dr dc k1 k2) = RCApp (snocRCo r dr) (snocCo r dc) (snocKind r k1) (snocKind r k2)
snocRCo r (RCFunDom v1 v2 d) = RCFunDom v1 v2 (snocRCo r d)
snocRCo r (RCFunInst v1 v2 d de) = RCFunInst v1 v2 (snocRCo r d) (snocTy r de)
snocRCo r (RCDom d) = RCDom (snocRCo r d)
snocRCo r (RCSoloField ka kb d) = RCSoloField (snocKind r ka) (snocKind r kb) (snocRCo r d)
snocRCo r (RCCod d) = RCCod (snocRCo r d)
snocRCo r (RCInst d kt) = RCInst (snocRCo r d) (snocKind r kt)
snocRCo r (RCInstK d kt) = RCInstK (snocRCo r d) (snocKind r kt)
snocRCo r (RCInstArr shk d kt) = RCInstArr shk (snocRCo r d) (snocKind r kt)
snocRCo r (RCPiDom d) = RCPiDom (snocRCo r d)
snocRCo r (RCInstR d de) = RCInstR (snocRCo r d) (snocTy r de)
snocRCo r (RCCoInst d dco) = RCCoInst (snocRCo r d) (snocCo r dco)
snocRCo r (RCCoInstR d dco) = RCCoInstR (snocRCo r d) (snocRCo r dco)
snocRCo r (RCField d eq1 eq2 ld lc sl sa ok e1 e2) = RCField (snocRCo r d) eq1 eq2 ld lc sl sa (snocSlotsOk r ok) e1 e2
snocRCo r (RCSizeArr d1 d2) = RCSizeArr (snocCo r d1) (snocRCo r d2)
snocRCo r (RCSizeArrCod d) = RCSizeArrCod (snocRCo r d)

snocRCoArgs :: Snoc g b g' -> RCoArgs sig g rargs rs ts1 ts2 -> RCoArgs sig g' rargs rs ts1 ts2
snocRCoArgs _ RCoArgsNil = RCoArgsNil
snocRCoArgs r (RCoArgsNom d rest) = RCoArgsNom (snocCo r d) (snocRCoArgs r rest)
snocRCoArgs r (RCoArgsRep d rest) = RCoArgsRep (snocRCo r d) (snocRCoArgs r rest)
snocRCoArgs r (RCoArgsPhant rest) = RCoArgsPhant (snocRCoArgs r rest)

snocSlotsOk :: Snoc g b g' -> SlotsOk sig g slots xs kos es env -> SlotsOk sig g' slots xs kos es env
snocSlotsOk _ SlotsNil = SlotsNil
snocSlotsOk r (SlotsEx kx rest) = SlotsEx (snocKind r kx) (snocSlotsOk r rest)
snocSlotsOk r (SlotsEq dk rest) = SlotsEq (snocCo r dk) (snocSlotsOk r rest)
snocSlotsOk r (SlotsEqR dk rest) = SlotsEqR (snocRCo r dk) (snocSlotsOk r rest)
snocSlotsOk r (SlotsField de rest) = SlotsField (snocTy r de) (snocSlotsOk r rest)
snocSlotsOk r (SlotsPrim de rest) = SlotsPrim (snocTy r de) (snocSlotsOk r rest)
snocSlotsOk r (SlotsSizeOrd dev rest) = SlotsSizeOrd (snocSizeOrd r dev) (snocSlotsOk r rest)

snocSubMult :: Snoc g b g' -> SubMultHas sig g sc t1 t2 -> SubMultHas sig g' sc t1 t2
snocSubMult _ SMRefl = SMRefl
snocSubMult r (SMOne km kw ka kb) = SMOne (snocKind r km) (snocKind r kw) (snocKind r ka) (snocRuntime r kb)
snocSubMult r (SMArr km kpi ka1 ka2 kb1 kb2 sc1 sc2) =
    SMArr (snocKind r km) (snocKind r kpi) (snocKind r ka1) (snocKind r ka2) (snocRuntime r kb1) (snocRuntime r kb2) (snocSubMult r sc1) (snocSubMult r sc2)
snocSubMult r (SMAll km wk kb1 kb2 sc) =
    SMAll (snocKind r km) (snocWfKind r wk) (snocKind (SnocCons r) kb1) (snocKind (SnocCons r) kb2) (snocSubMult (SnocCons r) sc)
snocSubMult r (SMPi c1 c2 kpi ka kb1 kb2 sc) =
    SMPi c1 c2 (snocKind r kpi) (snocKind r ka) (snocKind (SnocCons r) kb1) (snocKind (SnocCons r) kb2) (snocSubMult (SnocCons r) sc)
snocSubMult r (SMTrans d1 d2) = SMTrans (snocSubMult r d1) (snocSubMult r d2)

snocSizeOrd :: Snoc g b g' -> SizeOrdHas sig g ev p -> SizeOrdHas sig g' ev p
snocSizeOrd r (SO_Var l) = SO_Var (snocLookup r l)
snocSizeOrd r (SO_CastLt dev d1 d2 ki kj) = SO_CastLt (snocSizeOrd r dev) (snocCo r d1) (snocCo r d2) (snocKind r ki) (snocKind r kj)
snocSizeOrd r (SO_CastLe dev d1 d2 ki kj) = SO_CastLe (snocSizeOrd r dev) (snocCo r d1) (snocCo r d2) (snocKind r ki) (snocKind r kj)
snocSizeOrd r (SO_ReflLe ki) = SO_ReflLe (snocKind r ki)
snocSizeOrd r (SO_ZeroLe ki) = SO_ZeroLe (snocKind r ki)
snocSizeOrd r (SO_UpLt ki) = SO_UpLt (snocKind r ki)
snocSizeOrd r (SO_TransLe d1 d2) = SO_TransLe (snocSizeOrd r d1) (snocSizeOrd r d2)
snocSizeOrd r (SO_TransLt d1 d2) = SO_TransLt (snocSizeOrd r d1) (snocSizeOrd r d2)
snocSizeOrd r (SO_TransLtLe d1 d2) = SO_TransLtLe (snocSizeOrd r d1) (snocSizeOrd r d2)
snocSizeOrd r (SO_TransLeLt d1 d2) = SO_TransLeLt (snocSizeOrd r d1) (snocSizeOrd r d2)
snocSizeOrd r (SO_LtToLe d) = SO_LtToLe (snocSizeOrd r d)
snocSizeOrd r (SO_UpMonoLe d) = SO_UpMonoLe (snocSizeOrd r d)
snocSizeOrd r (SO_UpMonoLt d) = SO_UpMonoLt (snocSizeOrd r d)
snocSizeOrd r (SO_LtUp d) = SO_LtUp (snocSizeOrd r d)
snocSizeOrd r (SO_UpLe d) = SO_UpLe (snocSizeOrd r d)
snocSizeOrd r (SO_MaxL ki kj) = SO_MaxL (snocKind r ki) (snocKind r kj)
snocSizeOrd r (SO_MaxR ki kj) = SO_MaxR (snocKind r ki) (snocKind r kj)
snocSizeOrd r (SO_MaxLubLe d1 d2) = SO_MaxLubLe (snocSizeOrd r d1) (snocSizeOrd r d2)
snocSizeOrd r (SO_MaxLubLt d1 d2) = SO_MaxLubLt (snocSizeOrd r d1) (snocSizeOrd r d2)
snocSizeOrd r (SO_FinInf ki) = SO_FinInf (snocKind r ki)
snocSizeOrd r (SO_LeInf kx) = SO_LeInf (snocKind r kx)
snocSizeOrd r (SO_ExtZeroLe kx) = SO_ExtZeroLe (snocKind r kx)
snocSizeOrd r (SO_FinMonoLe d) = SO_FinMonoLe (snocSizeOrd r d)
snocSizeOrd r (SO_FinUnpackLe d) = SO_FinUnpackLe (snocSizeOrd r d)
snocSizeOrd r (SO_FinLt d) = SO_FinLt (snocSizeOrd r d)
snocSizeOrd r (SO_FinUnpackLt d) = SO_FinUnpackLt (snocSizeOrd r d)
snocSizeOrd r (SO_ExtLtToLe d) = SO_ExtLtToLe (snocSizeOrd r d)
snocSizeOrd r (SO_ExtUpLe d) = SO_ExtUpLe (snocSizeOrd r d)
snocSizeOrd r (SO_ExtLtToUpLe d) = SO_ExtLtToUpLe (snocSizeOrd r d)
snocSizeOrd r (SO_ExtMaxLubLe d1 d2) = SO_ExtMaxLubLe (snocSizeOrd r d1) (snocSizeOrd r d2)

snocSizeSub :: Snoc g en g' -> SizeSubHas sig g sc a b -> SizeSubHas sig g' sc a b
snocSizeSub r (SSubVarEv l) = SSubVarEv (snocLookup r l)
snocSizeSub r (SSubCast dsc dco ka1 ka2 kb2) = SSubCast (snocSizeSub r dsc) (snocCo r dco) (snocKind r ka1) (snocKind r ka2) (snocKind r kb2)
snocSizeSub r (SSubRefl ka) = SSubRefl (snocKind r ka)
snocSizeSub r (SSubTrans d1 d2) = SSubTrans (snocSizeSub r d1) (snocSizeSub r d2)
snocSizeSub r (SSubFun kmf kmp ka1 ka2 kb1 kb2 d1 d2) =
    SSubFun (snocKind r kmf) (snocKind r kmp) (snocKind r ka1) (snocKind r ka2) (snocKind r kb1) (snocKind r kb2) (snocSizeSub r d1) (snocSizeSub r d2)
snocSizeSub r (SSubDelay ki kk kf kh dle dpw) =
    SSubDelay (snocKind r ki) (snocKind r kk) (snocKind r kf) (snocKind r kh) (snocSizeOrd r dle) (snocSizeSub (SnocCons (SnocCons r)) dpw)

snocTy :: Snoc g b g' -> HasType sig g e a -> HasType sig g' e a
snocTy _ TyMatch = TyMatch
snocTy _ TyMultOne = TyMultOne
snocTy _ TyMultMany = TyMultMany
snocTy r (TyMultMul dp dq) = TyMultMul (snocTy r dp) (snocTy r dq)
snocTy _ TySize0 = TySize0
snocTy r (TySizeUp di) = TySizeUp (snocTy r di)
snocTy r (TySizeMax di dj) = TySizeMax (snocTy r di) (snocTy r dj)
snocTy r (TySizeFin di) = TySizeFin (snocTy r di)
snocTy _ TySizeInfty = TySizeInfty
snocTy r (TyVar l) = TyVar (snocLookup r l)
snocTy r (TyVarR l) = TyVarR (snocLookup r l)
snocTy r (TyVarTR l) = TyVarTR (snocLookup r l)
snocTy _ TyLit = TyLit
snocTy r (TyLam kpi ka de fr) = TyLam (snocKind r kpi) (snocKind r ka) (snocTy (SnocCons r) de) fr
snocTy r (TyLamR kpi ka kb de) = TyLamR (snocKind r kpi) (snocKind r ka) (snocKind (SnocCons r) kb) (snocTy (SnocCons r) de)
snocTy r (TyApp df de) = TyApp (snocTy r df) (snocTy r de)
snocTy r (TyAppR df de) = TyAppR (snocTy r df) (snocTy r de)
snocTy r (TyTLam wk kb de) = TyTLam (snocWfKind r wk) (snocKind (SnocCons r) kb) (snocTy (SnocCons r) de)
snocTy r (TyTApp de kt) = TyTApp (snocTy r de) (snocKind r kt)
snocTy r (TyCoLam k1 k2 kb de) = TyCoLam (snocKind r k1) (snocKind r k2) (snocKind (SnocCons r) kb) (snocTy (SnocCons r) de)
snocTy r (TyCoLamR k1 k2 kb de) = TyCoLamR (snocKind r k1) (snocKind r k2) (snocKind (SnocCons r) kb) (snocTy (SnocCons r) de)
snocTy r (TyPack ks kw de) = TyPack (snocKind r ks) (snocKind r kw) (snocTy r de)
snocTy r (TyUnpack kpi trk k p db) = TyUnpack (snocKind r kpi) trk (snocKind r k) (snocTy r p) (snocTy (SnocCons (SnocCons r)) db)
snocTy r (TyPrivateField trk k orig cur tr) = TyPrivateField trk (snocKind r k) (snocTy r orig) (snocTy r cur) (snocTrace r tr)
snocTy r (TyObservedField obs q z tr) = TyObservedField (snocWitness r obs) (snocTy r q) (snocTy r z) (snocTrace r tr)
snocTy r (TyObservedCase d ts ks p q tr l ka kr da) = TyObservedCase d ts (snocKind r ks) (snocTy r p) (snocTy r q) (snocTrace r tr) l (snocKArgs (SnocCons r) ka) (snocRuntime r kr) (snocAlts (SnocCons (SnocCons r)) da)
snocTy r (TyUnpackNested d ts k p l ka kr arms) = TyUnpackNested d ts (snocKind r k) (snocTy r p) l (snocKArgs (SnocCons (SnocCons r)) ka) (snocRuntime r kr) (snocAlts (SnocCons (SnocCons r)) arms)
snocTy r (TyUnpackCase d ts k p l ka kr arms) = TyUnpackCase d ts (snocKind r k) (snocTy r p) l (snocKArgs (SnocCons r) ka) (snocRuntime r kr) (snocAlts (SnocCons r) arms)
snocTy r (TyUnpackPack kpi r0 dp db) = TyUnpackPack (snocKind r kpi) r0 (snocTy r dp) (snocTy (SnocCons (SnocCons r)) db)
snocTy r (TyCoApp df dco) = TyCoApp (snocTy r df) (snocCo r dco)
snocTy r (TyCoAppR df dco) = TyCoAppR (snocTy r df) (snocRCo r dco)
snocTy r (TyCastPrim de d) = TyCastPrim (snocTy r de) (snocCo r d)
snocTy r (TyCast de c kt) = TyCast (snocTy r de) (snocCo r c) (snocKind r kt)
snocTy r (TyCastSolo de d kf) = TyCastSolo (snocTy r de) (snocCo r d) (snocKind r kf)
snocTy r (TyCastRSolo de d kf) = TyCastRSolo (snocTy r de) (snocRCo r d) (snocKind r kf)
snocTy r (TyCastRPrim de d) = TyCastRPrim (snocTy r de) (snocRCo r d)
snocTy r (TyCastR de d kt) = TyCastR (snocTy r de) (snocRCo r d) (snocKind r kt)
snocTy r (TySubMult de sc) = TySubMult (snocTy r de) (snocSubMult r sc)
snocTy r (TyCon ld lc kts ok) = TyCon ld lc (snocKArgs r kts) (snocSlotsOk r ok)
snocTy r (TyCaseMatch de kr dm du) = TyCaseMatch (snocTy r de) (snocRuntime r kr) (snocTy r dm) (snocTy r du)
snocTy r (TySolo ka de) = TySolo (snocKind r ka) (snocTy r de)
snocTy r (TyCaseSolo mult de da kr) = TyCaseSolo mult (snocTy r de) (snocTy r da) (snocKind r kr)
snocTy r (TyIntAdd da db) = TyIntAdd (snocTy r da) (snocTy r db)
snocTy r (TyCaseLit de res valid ds df) = TyCaseLit (snocTy r de) (snocRuntime r res) valid (snocLitBranches (SnocCons r) ds) (snocTy (SnocCons r) df)
snocTy r (TyCase kq de ld kts kr alts) = TyCase (snocKind r kq) (snocTy r de) ld (snocKArgs r kts) (snocRuntime r kr) (snocAlts r alts)
snocTy r (TyCaseR kq de ki co ld kts kr alts) = TyCaseR (snocKind r kq) (snocTy r de) (snocKind r ki) (snocCo r co) ld (snocKArgs r kts) (snocKind r kr) (snocAltsR r alts)
snocTy r (TyLet kpi ka de db fr li) = TyLet (snocKind r kpi) (snocKind r ka) (snocTy r de) (snocTy (SnocCons r) db) fr li
snocTy r (TyFix ka de) = TyFix (snocKind r ka) (snocTy (SnocCons r) de)
snocTy r (TyAbsurd c ap kr) = TyAbsurd (snocCo r c) ap (snocKind r kr)
snocTy r (TySizeOrdLam isop kp ir kr de) = TySizeOrdLam isop (snocKind r kp) ir (snocKind r kr) (snocTy (SnocCons r) de)
snocTy r (TySizeSubLam ka kb ir kr de) = TySizeSubLam (snocKind r ka) (snocKind r kb) ir (snocKind r kr) (snocTy (SnocCons r) de)
snocTy r (TySizeOrdApp df dev) = TySizeOrdApp (snocTy r df) (snocSizeOrd r dev)
snocTy r (TySizeSubApp df dsc) = TySizeSubApp (snocTy r df) (snocSizeSub r dsc)
snocTy r (TyDelay ki kf dbody) = TyDelay (snocKind r ki) (snocKind r kf) (snocTy r dbody)
snocTy r (TyForce dd kj dev) = TyForce (snocTy r dd) (snocKind r kj) (snocSizeOrd r dev)
snocTy r (TyCoerceSize de dsc) = TyCoerceSize (snocTy r de) (snocSizeSub r dsc)

snocAlts :: Snoc g b g' -> AltsOk sig g q alts cs ts res -> AltsOk sig g' q alts cs ts res
snocAlts _ AltsNil = AltsNil
snocAlts r (AltsCons sm dx dxs) = AltsCons sm (snocTy r dx) (snocAlts r dxs)

snocAltsR :: Snoc g b g' -> AltsROk sig g q alts cs ts i d j res -> AltsROk sig g' q alts cs ts i d j res
snocAltsR _ AltsRNil = AltsRNil
snocAltsR r (AltsRCons fo fm dx dxs) = AltsRCons fo fm (snocTy r dx) (snocAltsR r dxs)

snocRuntime :: Snoc g b g' -> RuntimeType sig g t -> RuntimeType sig g' t
snocRuntime r (LiftedResult d) = LiftedResult (snocKind r d)
snocRuntime r (SoloResult ka) = SoloResult (snocKind r ka)
snocRuntime _ PrimitiveResult = PrimitiveResult

snocLitBranches :: Snoc g b g' -> LitBranches sig g ks es t -> LitBranches sig g' ks es t
snocLitBranches _ LBNil = LBNil
snocLitBranches r (LBCons de ds) = LBCons (snocTy r de) (snocLitBranches r ds)

snocValue :: Snoc g b g' -> Value sig g e -> Value sig g' e
snocValue _ VLam = VLam
snocValue _ VLamR = VLamR
snocValue _ VTLam = VTLam
snocValue _ VCoLam = VCoLam
snocValue _ VCoLamR = VCoLamR
snocValue _ VSizeOrdLam = VSizeOrdLam
snocValue _ VSizeSubLam = VSizeSubLam
snocValue _ VDelay = VDelay
snocValue r (VCoerceSize eq v) = VCoerceSize eq (snocValue r v)
snocValue _ VLit = VLit
snocValue _ VSolo = VSolo
snocValue _ (VCon ready) = VCon ready
snocValue _ VMatch = VMatch
snocValue _ VMultOne = VMultOne
snocValue _ VMultMany = VMultMany
snocValue _ VMultMul = VMultMul
snocValue _ VSize0 = VSize0
snocValue _ VSizeUp = VSizeUp
snocValue _ VSizeMax = VSizeMax
snocValue _ VSizeFin = VSizeFin
snocValue _ VSizeInfty = VSizeInfty
snocValue r (VPack v) = VPack (snocValue r v)
snocValue r (VSubMult eq v) = VSubMult eq (snocValue r v)
snocValue r (VCastR cv) = VCastR (snocCastRVal r cv)

snocDelayVal :: Snoc g b g' -> DelayValue sig g v -> DelayValue sig g' v
snocDelayVal _ DVDelay = DVDelay
snocDelayVal r (DVCoerceDelay v) = DVCoerceDelay (snocValue r v)

snocCastRVal :: Snoc g b g' -> CastRValue sig g v rco -> CastRValue sig g' v rco
snocCastRVal _ (CRVLam lv) = CRVLam lv
snocCastRVal _ CRVMatch = CRVMatch
snocCastRVal _ CRVMultOne = CRVMultOne
snocCastRVal _ CRVMultMany = CRVMultMany
snocCastRVal _ CRVMultMul = CRVMultMul
snocCastRVal _ CRVSize0 = CRVSize0
snocCastRVal _ CRVSizeUp = CRVSizeUp
snocCastRVal _ CRVSizeMax = CRVSizeMax
snocCastRVal _ CRVSizeFin = CRVSizeFin
snocCastRVal _ CRVSizeInfty = CRVSizeInfty
snocCastRVal _ CRVLit = CRVLit
snocCastRVal _ CRVSolo = CRVSolo
snocCastRVal r (CRVPack v) = CRVPack (snocValue r v)
snocCastRVal r (CRVSubMult eq v) = CRVSubMult eq (snocValue r v)
snocCastRVal _ CRVDelay = CRVDelay
snocCastRVal r (CRVCoerceSize eq v) = CRVCoerceSize eq (snocValue r v)
snocCastRVal r (CRVNew ready neq d eq) = CRVNew ready neq (snocRCo r d) eq
snocCastRVal r (CRVCast ready d eq) = CRVCast ready (snocRCo r d) eq

snocWitness :: Snoc g b g' -> PackedWitness sig g p schema w -> PackedWitness sig g' p schema w
snocWitness r (BareWitness v) = BareWitness (snocValue r v)
snocWitness r (CastWitness v tags) = CastWitness (snocValue r v) tags

snocPrimField :: Snoc g b g' -> PrimFieldReduction sig g e e' -> PrimFieldReduction sig g' e e'
snocPrimField r (FieldReduces st) = FieldReduces (snocStepWith r st)
snocPrimField r (FieldDropsCast d) = FieldDropsCast (snocRCo r d)

snocFieldStep :: Snoc g b g' -> FieldStep ELit (PrimFieldReduction sig g) ord es fs -> FieldStep ELit (PrimFieldReduction sig g') ord es fs
snocFieldStep r (FieldHere st) = FieldHere (snocPrimField r st)
snocFieldStep r (FieldPastPrim st) = FieldPastPrim (snocFieldStep r st)
snocFieldStep r (FieldPastLazy t st) = FieldPastLazy t (snocFieldStep r st)
snocFieldStep r (FieldPastErased t st) = FieldPastErased t (snocFieldStep r st)

snocStepWith :: Snoc g b g' -> Step sig g e e' -> Step sig g' e e'
snocStepWith r (SConField s) = SConField (snocFieldStep r s)
snocStepWith _ SBeta = SBeta
snocStepWith _ SBetaR = SBetaR
snocStepWith _ STBeta = STBeta
snocStepWith _ SCoBeta = SCoBeta
snocStepWith _ SCoBetaR = SCoBetaR
snocStepWith r (SAppL st) = SAppL (snocStepWith r st)
snocStepWith r (STAppL st) = STAppL (snocStepWith r st)
snocStepWith r (SCoAppL st) = SCoAppL (snocStepWith r st)
snocStepWith r (SCoAppLR st) = SCoAppLR (snocStepWith r st)
snocStepWith _ (SUnpack trk) = SUnpack trk
snocStepWith r (SSuspendScrut st) = SSuspendScrut (snocStepWith r st)
snocStepWith r (SSuspendPack trk v) = SSuspendPack trk (snocValue r v)
snocStepWith r (SSuspendCast trk v tags) = SSuspendCast trk (snocValue r v) tags
snocStepWith r (SObservedScrut st) = SObservedScrut (snocStepWith r st)
snocStepWith r (SObservedPack v) = SObservedPack (snocValue r v)
snocStepWith r (SObservedCast v tags) = SObservedCast (snocValue r v) tags
snocStepWith r (SObservedFieldScrut st) = SObservedFieldScrut (snocStepWith r st)
snocStepWith r (SObservedFieldPack v) = SObservedFieldPack (snocValue r v)
snocStepWith r (SObservedFieldCast v tags) = SObservedFieldCast (snocValue r v) tags
snocStepWith r (SNestedScrut st) = SNestedScrut (snocStepWith r st)
snocStepWith r (SNestedPack v) = SNestedPack (snocValue r v)
snocStepWith r (SNestedCast v tags) = SNestedCast (snocValue r v) tags
snocStepWith r (SOpenCaseScrut st) = SOpenCaseScrut (snocStepWith r st)
snocStepWith r (SOpenCasePack v) = SOpenCasePack (snocValue r v)
snocStepWith r (SOpenCaseCast v tags) = SOpenCaseCast (snocValue r v) tags
snocStepWith _ SUnpackPack = SUnpackPack
snocStepWith r (SPackCong st) = SPackCong (snocStepWith r st)
snocStepWith _ SSubMultRefl = SSubMultRefl
snocStepWith _ SSubMultTrans = SSubMultTrans
snocStepWith r (SSubMultCong eq st) = SSubMultCong eq (snocStepWith r st)
snocStepWith r (SSubMultAppOne v) = SSubMultAppOne (snocValue r v)
snocStepWith r (SSubMultAppArr v) = SSubMultAppArr (snocValue r v)
snocStepWith r (SSubMultTApp v) = SSubMultTApp (snocValue r v)
snocStepWith r (SSubMultAppPi v) = SSubMultAppPi (snocValue r v)
snocStepWith r (SCastCong eq st) = SCastCong eq (snocStepWith r st)
snocStepWith _ (SCastLam lv) = SCastLam lv
snocStepWith _ SCastMatch = SCastMatch
snocStepWith _ SCastMultOne = SCastMultOne
snocStepWith _ SCastMultMany = SCastMultMany
snocStepWith _ SCastMultMul = SCastMultMul
snocStepWith _ SCastSize0 = SCastSize0
snocStepWith _ SCastSizeUp = SCastSizeUp
snocStepWith _ SCastSizeMax = SCastSizeMax
snocStepWith _ SCastSizeFin = SCastSizeFin
snocStepWith _ SCastSizeInfty = SCastSizeInfty
snocStepWith _ SCastLit = SCastLit
snocStepWith r (SCastPack v) = SCastPack (snocValue r v)
snocStepWith r (SCastSubMult eq v) = SCastSubMult eq (snocValue r v)
snocStepWith _ SCastDelay = SCastDelay
snocStepWith r (SCastCoerceSize eq v) = SCastCoerceSize eq (snocValue r v)
snocStepWith r (SCastCon ready d eq) = SCastCon ready (snocCo r d) eq
snocStepWith _ SCastTrans = SCastTrans
snocStepWith _ SCastNomR = SCastNomR
snocStepWith r (SPush ld lc ready d eq) = SPush ld lc ready (snocCo r d) eq
snocStepWith r (SCastRCong eq st) = SCastRCong eq (snocStepWith r st)
snocStepWith _ SCastRNom = SCastRNom
snocStepWith _ SCastRTrans = SCastRTrans
snocStepWith r (SPushRCon ready d eq) = SPushRCon ready (snocRCo r d) eq
snocStepWith _ SPushRApp = SPushRApp
snocStepWith _ SPushRAppR = SPushRAppR
snocStepWith r (SPushRAppSM fsm v) = SPushRAppSM fsm (snocValue r v)
snocStepWith r (SPushRAppCS v) = SPushRAppCS (snocValue r v)
snocStepWith r (SPushRTApp d) = SPushRTApp (snocRCo r d)
snocStepWith r (SPushRTAppK d) = SPushRTAppK (snocRCo r d)
snocStepWith r (SPushRTAppArr shk d) = SPushRTAppArr shk (snocRCo r d)
snocStepWith r (SPushRTAppSM v d) = SPushRTAppSM (snocValue r v) (snocRCo r d)
snocStepWith r (SPushRTAppKSM v d) = SPushRTAppKSM (snocValue r v) (snocRCo r d)
snocStepWith r (SPushRTAppArrSM v shk d) = SPushRTAppArrSM (snocValue r v) shk (snocRCo r d)
snocStepWith _ SPushRCoApp = SPushRCoApp
snocStepWith _ SPushRCoAppR = SPushRCoAppR
snocStepWith _ (SCase ready l) = SCase ready l
snocStepWith r (SCaseMatchScrut st) = SCaseMatchScrut (snocStepWith r st)
snocStepWith _ SCaseMatchM = SCaseMatchM
snocStepWith _ SCaseMatchU = SCaseMatchU
snocStepWith _ SCaseMatchCastM = SCaseMatchCastM
snocStepWith _ SCaseMatchCastU = SCaseMatchCastU
snocStepWith _ SCastSolo = SCastSolo
snocStepWith _ SCaseSolo = SCaseSolo
snocStepWith r (SCaseSoloScrut s) = SCaseSoloScrut (snocStepWith r s)
snocStepWith r (SCaseSoloCast d) = SCaseSoloCast (snocRCo r d)
snocStepWith r (SIntAddLeft s) = SIntAddLeft (snocPrimField r s)
snocStepWith r (SIntAddRight s) = SIntAddRight (snocPrimField r s)
snocStepWith _ SIntAddValues = SIntAddValues
snocStepWith r (SCaseLitScrut st) = SCaseLitScrut (snocStepWith r st)
snocStepWith _ SLitCase = SLitCase
snocStepWith r (SLitCaseCast d) = SLitCaseCast (snocRCo r d)
snocStepWith r (SCaseScrut st) = SCaseScrut (snocStepWith r st)
snocStepWith _ (SCaseR ready l) = SCaseR ready l
snocStepWith r (SCaseRScrut st) = SCaseRScrut (snocStepWith r st)
snocStepWith _ SLet = SLet
snocStepWith _ SFix = SFix
snocStepWith _ SSizeOrdBeta = SSizeOrdBeta
snocStepWith _ SSizeSubBeta = SSizeSubBeta
snocStepWith r (SSizeOrdAppL st) = SSizeOrdAppL (snocStepWith r st)
snocStepWith r (SSizeSubAppL st) = SSizeSubAppL (snocStepWith r st)
snocStepWith r (SForceCong st) = SForceCong (snocStepWith r st)
snocStepWith _ SForceBeta = SForceBeta
snocStepWith r (SForceSubDelay v) = SForceSubDelay (snocValue r v)
snocStepWith _ SCoerceSizeRefl = SCoerceSizeRefl
snocStepWith _ SCoerceSizeTrans = SCoerceSizeTrans
snocStepWith _ SCoerceSizeCast = SCoerceSizeCast
snocStepWith r (SCoerceSizeCong eq st) = SCoerceSizeCong eq (snocStepWith r st)
snocStepWith r (SCoerceSizeAppFun v) = SCoerceSizeAppFun (snocValue r v)
snocStepWith r (SPushRSizeOrdAppLt d) = SPushRSizeOrdAppLt (snocRCo r d)
snocStepWith r (SPushRSizeOrdAppLe d) = SPushRSizeOrdAppLe (snocRCo r d)
snocStepWith r (SPushRSizeSubApp d) = SPushRSizeSubApp (snocRCo r d)
snocStepWith r (SPushRForce dv d) = SPushRForce (snocDelayVal r dv) (snocRCo r d)

-- | Appending an entry at the bottom of @g@ preserves every step without shifting.
snocStep :: foreach (g :: List Entry) (b :: Entry) -> Step sig g e e' -> Step sig (snocCtx g b) e e'
snocStep g b st = snocStepWith (snocAll g b) st

snocTrace :: Snoc g b g' -> StepsTo sig g p q -> StepsTo sig g' p q
snocTrace _ StarRefl = StarRefl
snocTrace r (StarStep st rest) = StarStep (snocStepWith r st) (snocTrace r rest)
