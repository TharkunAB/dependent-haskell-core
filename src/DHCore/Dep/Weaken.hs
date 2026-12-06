{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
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
    wfKindWk (..),
    kindWk (..),
    coWk (..),
    rcoWk (..),
    rcoArgsWk (..),
    tyWk (..),
    runtimeWk (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..), pushKosOrd (..), pushKosOrdR (..), pushXsOrd (..), pushXsOrdR (..))
import DHCore.Dep.Erase (eraseShiftTys (..), eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..))
import DHCore.Dep.Fresh (freshShiftTy)
import DHCore.Dep.Lemmas
import DHCore.Dep.Par (shiftSelected (..))
import DHCore.Dep.Params (shiftParamsDK, shiftParamsDTy, shiftShiftArgs, shiftTyArgs)
import DHCore.Dep.Retained
import DHCore.Dep.Sig (galtTy (..), slotOrder (..))
import DHCore.Dep.Step (witnessOfPack)
import DHCore.Dep.StepLemmas (shiftAdjusted, shiftApplyTyArgs, shiftCall, shiftCanonTm, shiftCohRepl, shiftInstSlotAt, shiftPackInst, shiftParamsKindU, shiftParamsListU, shiftParamsU, shiftPiDRight, shiftPiDRightR, shiftPushEsOrd, shiftPushEsOrdR, shiftPushKosOrd, shiftPushKosOrdR, shiftPushXsOrd, shiftPushXsOrdR, shiftReflect, shiftRevTys, shiftTConSpine, shiftUnreflect, shiftUnreflects, shiftWitnessInst, stepShift, valueShift)
import DHCore.Dep.Syntax
import DHCore.Dep.Trace (traceShift, witnessShift)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A shift moves into the type of an alternative of a retained match.
shiftAltTy ::
    forall d j.
    foreach (c :: Nat) (fs :: List Ty) (i :: Ty) (ts :: List Ty) (r :: Ty) (acc :: List Ty) ->
    shiftTy c (altTy fs i d j ts r acc)
        :~: altTy fs (shiftTy c i) d j (shiftTys c ts) (shiftTy c r) (shiftTys c acc)
shiftAltTy c [] _ _ r acc = case shiftShiftTy (LEZero :: LE Zero c) r of
    Refl -> case shiftRevTys c acc of
        Refl -> Refl
shiftAltTy c (f : fs) i ts r acc =
    case shiftAltTy @d @j
        (Succ c)
        fs
        (shiftTy Zero i)
        (shiftTys Zero ts)
        (shiftTy Zero r)
        (TVar Zero : shiftTys Zero acc) of
        Refl -> case shiftRevTys c ts of
            Refl -> case shiftParamsU c (revTys ts) f of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) i of
                    Refl -> case shiftShiftTys (LEZero :: LE Zero c) ts of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                            Refl -> case shiftShiftTys (LEZero :: LE Zero c) acc of
                                Refl -> Refl

-- | A lookup moves into a shifted list of types.
lookupShiftTy :: forall (c :: Nat) ts k t. Lookup ts k t -> Lookup (shiftTys c ts) k (shiftTy c t)
lookupShiftTy LHere = LHere
lookupShiftTy (LThere l) = LThere (lookupShiftTy @c l)

-- | The constructors of a declaration, as a retained value.
consVal :: forall d ks cs. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Is cs
consVal sig ld = case lookupVal sig ld of
    Is decl -> case decl of
        MkDecl _ cs' -> Is cs'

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

-- | Weakening for kinding.
kindWk ::
    forall en g' k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    HasKind sig g t k ->
    HasKind sig g' (shiftTy c t) (shiftKind c k)
kindWk _ _ _ TMatchability _ KMatchability = KMatchability
kindWk _ _ g (TVar _) ins (KVarT l) = KVarT (lookupWk g ins l)
kindWk _ _ g (TVar _) ins (KVarTR l) = KVarTR (lookupWk g ins l)
kindWk _ _ g (TVar _) ins (KVarR l) = KVarR (lookupWk g ins l)
kindWk _ _ g (TVar _) ins (KVarO l) = KVarO (lookupWk g ins l)
kindWk _ _ _ (TPrim _) _ KPrim = KPrim
kindWk sig c g (TArr m a _) ins (KArrPrim km ka) = KArrPrim (kindWk sig c g m ins km) (kindWk sig c g a ins ka)
kindWk sig c g (TArr m a b) ins (KArr km ka kb) = KArr (kindWk sig c g m ins km) (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
kindWk sig c g (TAll m k b) ins (KAll km wk kb) =
    KAll (kindWk sig c g m ins km) (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb)
kindWk sig c g (TExists _ k b) ins (KExists wk kb) =
    KExists (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb)
kindWk sig c g (TPi vis a b) ins (KPi Refl ka kb) = case shiftRetFun c vis a b of
    Refl -> KPi Refl (kindWk sig c g a ins ka) (kindWk sig (Succ c) (ERet a : g) b (InsS ins) kb)
kindWk sig c g (TCoArr t1 t2 b) ins (KCoArr k1 k2 kb) =
    KCoArr (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb)
kindWk sig c g (TCoArrR t1 t2 b) ins (KCoArrR k1 k2 kb) =
    KCoArrR (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb)
kindWk sig c _ (TCon _) _ (KCon l) = case lookupVal sig l of
    Is decl -> case shiftParamsKindU c [] (declKind (declParams decl)) of
        Refl -> KCon l
kindWk sig c g (TApp f a) ins (KApp hf ha trk) = case kindOfD sig g f hf of
    Is (KFun _ _ k2) -> case shiftInstK Zero c LEZero (typeRepl a) k2 of
        Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect a) of
            Refl -> case shiftUnreflect c a of
                Refl -> KApp (kindWk sig c g f ins hf) (kindWk sig c g a ins ha) (shiftKindTRK @(Succ c) trk)
kindWk sig c g (TCast t rco) ins (KCast ht hr) =
    KCast (kindWk sig c g t ins ht) (rcoWk sig c g rco ins hr)
kindWk sig c g (THidden p) ins (KHidden trk d) = KHidden (shiftKindTRK @c trk) (tyWk sig c (relCtx g) p (insertRel g ins) d)
kindWk sig c g (TFam _ args) ins (KFamily l ka) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> KFamily l (kargsWk sig c g args ks [] ins ka)
kindWk sig c g (TPro d _ ts fs) ins (KPro l ka lc fo kf) = case declKinds sig l of
    Is ks -> case consVal sig l of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case fieldsVal slots fo of
                Is fts -> case shiftRevTys c ts of
                    Refl -> case shiftParamsListU c (revTys ts) fts of
                        Refl -> case shiftApplyTyArgs c (TCon d) ts of
                            Refl -> KPro l (kargsWk sig c g ts ks [] ins ka) lc fo (kfieldsWk sig c g fs ins kf)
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
    forall en g' fts.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (fs :: List Ty) ->
    Insert c en g g' ->
    KFields sig g fs fts ->
    KFields sig g' (shiftTys c fs) (shiftTys c fts)
kfieldsWk _ _ _ [] _ KFieldsNil = KFieldsNil
kfieldsWk sig c g (f : fs) ins (KFieldsCons k kf) = KFieldsCons (kindWk sig c g f ins k) (kfieldsWk sig c g fs ins kf)

-- | Weakening preserves nominal head matchability.
matchHeadWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (f :: Ty) ->
    Insert c en g g' -> MatchHead sig g f -> MatchHead sig g' (shiftTy c f)
matchHeadWk _ c _ _ _ (MHRigid h) = MHRigid (rigidHeadShift @c h)
matchHeadWk sig c g f ins (MHTyped hk) = MHTyped (kindWk sig c g f ins hk)

-- | Weakening for coercions.
coWk ::
    forall en g' t1 t2.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (co :: Co) ->
    Insert c en g g' ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (shiftCo c co) (shiftTy c t1) (shiftTy c t2)
coWk _ _ _ (CoRefl _) _ CRefl = CRefl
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
coWk sig c g (CoCon d kos) ins (CCon ks) = case coEndsArgs sig g kos ks of
    Is2 ts1 ts2 -> case shiftApplyTyArgs c (TCon d) ts1 of
        Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
            Refl -> CCon (coArgsWk sig c g kos ins ks)
coWk sig c g (CoApp c1 c2) ins (CApp d1 d2 k1 k2) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 ->
            CApp
                (coWk sig c g c1 ins d1)
                (coWk sig c g c2 ins d2)
                (kindWk sig c g (TApp f1 a1) ins k1)
                (kindWk sig c g (TApp f2 a2) ins k2)
coWk sig c g (CoAppL co) ins (CAppL h1 h2 d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) ->
        CAppL (matchHeadWk sig c g f1 ins h1) (matchHeadWk sig c g f2 ins h2) (coWk sig c g co ins d)
coWk sig c g (CoAppR co) ins (CAppR h1 h2 d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) ->
        CAppR (matchHeadWk sig c g f1 ins h1) (matchHeadWk sig c g f2 ins h2) (coWk sig c g co ins d)
coWk sig c g (CoPro _ _ _ kos) ins (CPro ks) = CPro (coArgsWk sig c g kos ins ks)
coWk sig c g (CoStep e e') ins (CStep st de') = case shiftReflect c e' of
    Refl -> CStep (stepShift sig c e st) (tyWk sig c (relCtx g) e' (insertRel g ins) de')
coWk sig c g (CoNth _ co) ins (CNthCon k eq1 eq2 l1 l2) = case coEnds sig g co k of
    Is2 u1 u2 ->
        CNthCon
            (coWk sig c g co ins k)
            (shiftTConSpine c u1 eq1)
            (shiftTConSpine c u2 eq2)
            (lookupShiftTy @c l1)
            (lookupShiftTy @c l2)
coWk sig c g (CoNth _ co) ins (CNthPro k l1 l2) = CNthPro (coWk sig c g co ins k) (lookupShiftTy @c l1) (lookupShiftTy @c l2)
coWk sig c g (CoCaseR i k1 k2 r s ks) ins (CCaseR di dr ds dks dl du) = case coEnds sig g i di of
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
                                        (tyWk sig c (relCtx g) (retainedCaseTerm i1 k1 r1 s1 as) (insertRel g ins) dl)
                                        (tyWk sig c (relCtx g) (retainedCaseTerm i2 k2 r2 s2 bs) (insertRel g ins) du)
coWk sig c g (CoCase r s ks) ins (CCase dr ds dks dl du) = case coEnds sig g r dr of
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
                                    (tyWk sig c (relCtx g) (caseTerm r1 s1 as) (insertRel g ins) dl)
                                    (tyWk sig c (relCtx g) (caseTerm r2 s2 bs) (insertRel g ins) du)
coWk sig c g (CoCall f kos) ins (CCall ks) = case coEndsArgs sig g kos ks of
    Is2 ts1 ts2 -> case shiftCall c f ts1 of
        Refl -> case shiftCall c f ts2 of
            Refl -> CCall (coArgsWk sig c g kos ins ks)
coWk sig c g (CoArr m c1 c2) ins (CArr km d1 d2) = CArr (kindWk sig c g m ins km) (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoAllFunBody mf fc a b r) ins (CAllFunBody df kl kh) = case coEnds sig g fc df of
    Is2 m1 m2 -> case shiftAdjusted c (RCoSub (CoAllFunFlag mf fc a b TMatchability)) r of
        Refl ->
            CAllFunBody
                (coWk sig c g fc ins df)
                (kindWk sig c g (TAll mf (KFun m1 a b) r) ins kl)
                (kindWk sig c g (TAll mf (KFun m2 a b) (instTy (shiftTy (Succ Zero) r) (TCast (TVar Zero) (shiftRCo Zero (RCoSub (CoAllFunFlag mf fc a b TMatchability)))))) ins kh)
coWk sig c g (CoAllIndexDom mf m dc r) ins (CAllIndexDom df kr kl kh) = case coEnds sig g dc df of
    Is2 a1 a2 -> case shiftShiftTy (LEZero :: LE Zero c) r of
        Refl -> CAllIndexDom (coWk sig c g dc ins df) (kindWk sig c g r ins kr) (kindWk sig c g (TAll mf (KFun m (KTy a1) KType) (shiftTy Zero r)) ins kl) (kindWk sig c g (TAll mf (KFun m (KTy a2) KType) (shiftTy Zero r)) ins kh)
coWk sig c g (CoAllFunFlag mf fc a b r) ins (CAllFunFlag df kr kl kh) = case coEnds sig g fc df of
    Is2 m1 m2 -> case shiftShiftTy (LEZero :: LE Zero c) r of
        Refl ->
            CAllFunFlag
                (coWk sig c g fc ins df)
                (kindWk sig c g r ins kr)
                (kindWk sig c g (TAll mf (KFun m1 a b) (shiftTy Zero r)) ins kl)
                (kindWk sig c g (TAll mf (KFun m2 a b) (shiftTy Zero r)) ins kh)
coWk sig c g (CoAll m k co) ins (CAll km wk d) = CAll (kindWk sig c g m ins km) (wfKindWk sig c g k ins wk) (coWk sig (Succ c) (EType k : g) co (InsS ins) d)
coWk sig c g (CoExists _ scoped) ins (CExists d h1 h2) = case coEnds sig g scoped d of
    Is2 (TAll _ k1 b1) (TAll _ k2 b2) ->
        CExists
            (coWk sig c g scoped ins d)
            (kindWk sig c g (TAll (TTm (EMatch Unmatchable)) k1 b1) ins h1)
            (kindWk sig c g (TAll (TTm (EMatch Unmatchable)) k2 b2) ins h2)
coWk sig c g (CoPi vl vr a co) ins (CPi v ka k1 k2 d) = case coEnds sig (ERet a : g) co d of
    Is2 b1 b2 -> case shiftRetFun c vl a b1 of
        Refl -> case shiftRetFun c vr a b2 of
            Refl ->
                CPi
                    v
                    (kindWk sig c g a ins ka)
                    (kindWk sig (Succ c) (ERet a : g) b1 (InsS ins) k1)
                    (kindWk sig (Succ c) (ERet a : g) b2 (InsS ins) k2)
                    (coWk sig (Succ c) (ERet a : g) co (InsS ins) d)
coWk sig c g (CoPiD vl vr c1 c2) ins (CPiD v d1 ka1 ka2 k1 k2 d2) = case coEnds sig g c1 d1 of
    Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 d2 of
        Is2 b1 b2 -> case shiftRetFun c vl a1 b1 of
            Refl -> case shiftRetFun c vr a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                Refl -> case shiftPiDRight c c1 b2 of
                    Refl ->
                        CPiD
                            v
                            (coWk sig c g c1 ins d1)
                            (kindWk sig c g a1 ins ka1)
                            (kindWk sig c g a2 ins ka2)
                            (kindWk sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1)
                            (kindWk sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2)
                            (coWk sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2)
coWk sig c g (CoPiDom co) ins (CPiDom d) = CPiDom (coWk sig c g co ins d)
coWk sig c g (CoDom co) ins (CDom v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> CDom (shiftFunView c t1 v1) (shiftFunView c t2 v2) (coWk sig c g co ins d)
coWk sig c g (CoCod co) ins (CCod d) = CCod (coWk sig c g co ins d)
coWk sig c g (CoInst co arg) ins (CInst d darg kt1 kt2) = case coEnds sig g co d of
    Is2 (TAll _ _ b1) (TAll _ _ b2) -> case coEnds sig g arg darg of
        Is2 t1 t2 -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t1) of
                    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t2) of
                        Refl -> case shiftUnreflect c t1 of
                            Refl -> case shiftUnreflect c t2 of
                                Refl -> CInst (coWk sig c g co ins d) (coWk sig c g arg ins darg) (kindWk sig c g t1 ins kt1) (kindWk sig c g t2 ins kt2)
coWk sig c g (CoInstR co arg) ins (CInstR d darg kt1 kt2) = case coEnds sig g co d of
    Is2 (TPi _ _ b1) (TPi _ _ b2) -> case coEnds sig g arg darg of
        Is2 t1 t2 -> case shiftInstTy Zero c LEZero (typeRepl t1) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t2) b2 of
                Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t1) of
                    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t2) of
                        Refl -> case shiftUnreflect c t1 of
                            Refl -> case shiftUnreflect c t2 of
                                Refl -> CInstR (coWk sig c g co ins d) (coWk sig c g arg ins darg) (kindWk sig c g t1 ins kt1) (kindWk sig c g t2 ins kt2)
coWk sig c g (CoCoInst co c1 c2) ins (CCoInst d d1 d2) = case coEnds sig g co d of
    Is2 (TCoArr _ _ b1) (TCoArr _ _ b2) -> case shiftInstTy Zero c LEZero (coerRepl c1) b1 of
        Refl -> case shiftInstTy Zero c LEZero (coerRepl c2) b2 of
            Refl -> CCoInst (coWk sig c g co ins d) (coWk sig c g c1 ins d1) (coWk sig c g c2 ins d2)
coWk sig c g (CoGReflFun t co) ins (CGReflFun kt) = CGReflFun (kindWk sig c g (TCast t co) ins kt)
coWk sig c g (CoGRefl t co) ins (CGRefl kt d) = case shiftUnreflect c t of
    Refl -> CGRefl (kindWk sig c g t ins kt) (coWk sig c g co ins d)
coWk sig c g (CoField j k xs kos es co) ins (CField dk eqSp1 eqSp2 ld lc sa ok eq1 eq2) = case coEnds sig g co dk of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case slotVal sig ld lc sa of
                Is2 slots _ -> case shiftRevTys c ts1 of
                    Refl -> case shiftRevTys c ts2 of
                        Refl -> case shiftPushXsOrd c (slotOrder slots) j co xs Zero xs kos es of
                            Refl -> case shiftPushKosOrd c (slotOrder slots) j co xs Zero kos es kos es of
                                Refl -> case shiftPushEsOrd c (slotOrder slots) j co xs Zero kos es kos es of
                                    Refl ->
                                        CField
                                            (coWk sig c g co ins dk)
                                            (shiftTConSpine c u1 eqSp1)
                                            (shiftTConSpine c u2 eqSp2)
                                            ld
                                            lc
                                            sa
                                            (slotsOkWk sig c g slots xs kos es (revTys ts1) ins ok)
                                            (shiftInstSlotAt c slots k (revTys ts1) xs kos es eq1)
                                            ( shiftInstSlotAt
                                                c
                                                slots
                                                k
                                                (revTys ts2)
                                                (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
                                                (pushKosOrd (slotOrder slots) j co xs Zero kos es kos es)
                                                (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
                                                eq2
                                            )
coWk sig c g (CoFieldR j k xs kos es rco) ins (CFieldR r eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case declKinds sig ld of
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
coWk sig c g (CoAllDom rco) ins (CAllDom r) = CAllDom (rcoWk sig c g rco ins r)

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
        RCPackKind (valueShift sig c e v) (tyWk sig c g pkg ins dp) (kindWk sig c g target ins kt) (rcoWk sig c g co ins dc)
rcoWk sig c g (RCoPackPush _ _ pkg@(EPack (TExists _ k1 b1) w e) co) ins (RCPackField v dp kt dc) = case rcoEnds sig g co dc of
    Is2 _ target@(TExists _ k2 b2) ->
        let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
         in case shiftWitnessInst c w b1 of
                Refl -> case shiftPackInst c k2 w marker b2 of
                    Refl -> RCPackField (valueShift sig c e v) (tyWk sig c g pkg ins dp) (kindWk sig c g target ins kt) (rcoWk sig c g co ins dc)
rcoWk sig c g (RCoReplay _ _ orig cur) ins (RCReplay trk obs dp dq kw tr) =
    case typeOfD sig g orig dp of
        Is schema@(TExists _ _ b) -> case witnessOfPack cur schema obs of
            Is w -> case shiftWitnessInst c w b of
                Refl -> case shiftWitnessInst c (THidden orig) b of
                    Refl -> RCReplay (shiftKindTRK @c trk) (witnessShift sig c cur schema obs) (tyWk sig c g orig ins dp) (tyWk sig c g cur ins dq) (kindWk sig c g w ins kw) (traceShift sig c orig tr)
rcoWk _ _ _ (RCoRefl _) _ RCRefl = RCRefl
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
rcoWk sig c g (RCoArr m r1 r2) ins (RCArr km d1 d2) = RCArr (kindWk sig c g m ins km) (rcoWk sig c g r1 ins d1) (rcoWk sig c g r2 ins d2)
rcoWk sig c g (RCoAll m k r) ins (RCAll km wk d) = RCAll (kindWk sig c g m ins km) (wfKindWk sig c g k ins wk) (rcoWk sig (Succ c) (EType k : g) r (InsS ins) d)
rcoWk sig c g (RCoExists _ scoped) ins (RCExists d h1 h2) = case rcoEnds sig g scoped d of
    Is2 (TAll _ k1 b1) (TAll _ k2 b2) ->
        RCExists
            (rcoWk sig c g scoped ins d)
            (kindWk sig c g (TAll (TTm (EMatch Unmatchable)) k1 b1) ins h1)
            (kindWk sig c g (TAll (TTm (EMatch Unmatchable)) k2 b2) ins h2)
rcoWk sig c g (RCoPi vl vr a r) ins (RCPi origin ka k1 k2 d) = case rcoEnds sig (ERet a : g) r d of
    Is2 b1 b2 -> case shiftRetFun c vl a b1 of
        Refl -> case shiftRetFun c vr a b2 of
            Refl ->
                RCPi
                    origin
                    (kindWk sig c g a ins ka)
                    (kindWk sig (Succ c) (ERet a : g) b1 (InsS ins) k1)
                    (kindWk sig (Succ c) (ERet a : g) b2 (InsS ins) k2)
                    (rcoWk sig (Succ c) (ERet a : g) r (InsS ins) d)
rcoWk sig c g (RCoPiD vl vr c1 c2) ins (RCPiD origin d1 ka1 ka2 k1 k2 d2) = case coEnds sig g c1 d1 of
    Is2 a1 a2 -> case rcoEnds sig (ERet a1 : g) c2 d2 of
        Is2 b1 b2 -> case shiftRetFun c vl a1 b1 of
            Refl -> case shiftRetFun c vr a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                Refl -> case shiftPiDRight c c1 b2 of
                    Refl ->
                        RCPiD
                            origin
                            (coWk sig c g c1 ins d1)
                            (kindWk sig c g a1 ins ka1)
                            (kindWk sig c g a2 ins ka2)
                            (kindWk sig (Succ c) (ERet a1 : g) b1 (InsS ins) k1)
                            (kindWk sig (Succ c) (ERet a1 : g) b2 (InsS ins) k2)
                            (rcoWk sig (Succ c) (ERet a1 : g) c2 (InsS ins) d2)
rcoWk sig c g (RCoCon d rargs) ins (RCCon rsig lr drs) = case rcoArgsEnds sig g rargs drs of
    Is2 ts1 ts2 -> case shiftApplyTyArgs c (TCon d) ts1 of
        Refl -> case shiftApplyTyArgs c (TCon d) ts2 of
            Refl -> RCCon rsig lr (rcoArgsWk sig c g rargs ins drs)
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
                    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (ECastR e (RCoSym (RCoFunDom r))) of
                        Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e of
                            Refl -> RCFunInst (shiftFunView c t1 v1) (shiftFunView c t2 v2) (rcoWk sig c g r ins d) (tyWk sig c g e ins de)
rcoWk sig c g (RCoDom r) ins (RCDom d) = RCDom (rcoWk sig c g r ins d)
rcoWk sig c g (RCoCod r) ins (RCCod d) = RCCod (rcoWk sig c g r ins d)
rcoWk sig c g (RCoInst r t) ins (RCInst d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ b1) (TAll _ _ b2) -> case shiftInstTy Zero c LEZero (typeRepl t) b1 of
        Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
            Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t) of
                Refl -> case shiftUnreflect c t of
                    Refl -> RCInst (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoInstK r t) ins (RCInstK d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ b1) (TAll _ _ b2) ->
        case shiftInstTy Zero c LEZero (typeRepl (TTm (ECast (unreflect t) (CoSym (CoAllDom r))))) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t) of
                    Refl -> case shiftUnreflect c t of
                        Refl -> RCInstK (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoInstArr r t) ins (RCInstArr d kt) = case rcoEnds sig g r d of
    Is2 (TAll _ _ b1) (TAll _ _ b2) ->
        case shiftInstTy Zero c LEZero (typeRepl (TCast t r)) b1 of
            Refl -> case shiftInstTy Zero c LEZero (typeRepl t) b2 of
                Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t) of
                    Refl -> case shiftUnreflect c t of
                        Refl -> RCInstArr (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoPiDom r) ins (RCPiDom d) = RCPiDom (rcoWk sig c g r ins d)
rcoWk sig c g (RCoInstR r e) ins (RCInstR d de) = case rcoEnds sig g r d of
    Is2 (TPi _ _ b1) (TPi _ _ b2) -> case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b1 of
        Refl -> case shiftInstTy Zero c LEZero (termRepl e) b2 of
            Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (ECastR e (RCoSym (RCoPiDom r))) of
                Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e of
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
            Is2 _ ts2 -> case declKinds sig ld of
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

-- | Weakening for typing.
tyWk ::
    forall en g' r.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    HasType sig g e r ->
    HasType sig g' (shiftE c e) (shiftTy c r)
tyWk _ _ _ (EMatch _) _ TyMatch = TyMatch
tyWk _ _ g (EVar _) ins (TyVar l) = TyVar (lookupWk g ins l)
tyWk _ _ g (EVar _) ins (TyVarR l) = TyVarR (lookupWk g ins l)
tyWk _ _ g (EVar _) ins (TyVarTR l) = TyVarTR (lookupWk g ins l)
tyWk _ _ _ (ELit _) _ TyLit = TyLit
tyWk sig c g (ELam a body) ins (TyLam ka db fr) = case typeOfD sig (ETerm a : g) body db of
    Is b -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) b of
        Refl ->
            TyLam
                (kindWk sig c g a ins ka)
                (tyWk sig (Succ c) (ETerm a : g) body (InsS ins) db)
                (freshShiftTy (Succ c) fr)
tyWk sig c g (ELamR vis a body) ins (TyLamR ka kb db) = case typeOfD sig (ERet a : g) body db of
    Is b -> case shiftRetFun c vis a b of
        Refl -> TyLamR (kindWk sig c g a ins ka) (kindWk sig (Succ c) (ERet a : g) b (InsS ins) kb) (tyWk sig (Succ c) (ERet a : g) body (InsS ins) db)
tyWk sig c g (EApp f e) ins (TyApp df de) = TyApp (tyWk sig c g f ins df) (tyWk sig c g e ins de)
tyWk sig c g (EApp f e) ins (TyAppR df re) = case piBody (typeOfD sig g f df) of
    Is b -> case shiftInstTy Zero c LEZero (termRepl e) b of
        Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e of
            Refl -> TyAppR (tyWk sig c g f ins df) (tyWk sig c g e ins re)
tyWk sig c g (ETLam k body) ins (TyTLam wk kb db) = case typeOfD sig (EType k : g) body db of
    Is b -> TyTLam (wfKindWk sig c g k ins wk) (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb) (tyWk sig (Succ c) (EType k : g) body (InsS ins) db)
tyWk sig c g (ETApp e t) ins (TyTApp de kt) = case allBody (typeOfD sig g e de) of
    Is b -> case shiftInstTy Zero c LEZero (typeRepl t) b of
        Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t) of
            Refl -> case shiftUnreflect c t of
                Refl -> TyTApp (tyWk sig c g e ins de) (kindWk sig c g t ins kt)
tyWk sig c g (ECoLam t1 t2 body) ins (TyCoLam k1 k2 kb db) = case typeOfD sig (ECoer t1 t2 : g) body db of
    Is b -> TyCoLam (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb) (tyWk sig (Succ c) (ECoer t1 t2 : g) body (InsS ins) db)
tyWk sig c g (ECoLamR t1 t2 body) ins (TyCoLamR k1 k2 kb db) = case typeOfD sig (ECoerR t1 t2 : g) body db of
    Is b -> TyCoLamR (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoerR t1 t2 : g) b (InsS ins) kb) (tyWk sig (Succ c) (ECoerR t1 t2 : g) body (InsS ins) db)
tyWk sig c g (EPack schema w e) ins (TyPack ks kw de) = case schema of
    TExists flag k b -> case shiftInstTy Zero c LEZero (typeRepl w) b of
        Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect w) of
            Refl -> case shiftUnreflect c w of
                Refl ->
                    TyPack
                        (kindWk sig c g (TExists flag k b) ins ks)
                        (kindWk sig c g w ins kw)
                        (tyWk sig c g e ins de)
tyWk sig c g (EUnpack schema@(TExists _ k b) p r body) ins (TyUnpack trk ks dp db) =
    case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl -> TyUnpack (shiftKindTRK @c trk) (kindWk sig c g schema ins ks) (tyWk sig c g p ins dp) (tyWk sig (Succ (Succ c)) (ETerm b : EType k : g) body (InsS (InsS ins)) db)
tyWk sig c g (EPrivateField schema@(TExists _ k b) orig cur) ins (TyPrivateField trk ks dp dq tr) =
    case shiftWitnessInst c (THidden orig) b of
        Refl -> TyPrivateField (shiftKindTRK @c trk) (kindWk sig c g schema ins ks) (tyWk sig c g orig ins dp) (tyWk sig c g cur ins dq) (traceShift sig c orig tr)
tyWk sig c g (EObservedField schema@(TExists _ _ b) q z) ins (TyObservedField obs dq dz tr) = case witnessOfPack z schema obs of
    Is w -> case shiftWitnessInst c w b of
        Refl -> TyObservedField (witnessShift sig c z schema obs) (tyWk sig c g q ins dq) (tyWk sig c g z ins dz) (traceShift sig c q tr)
tyWk sig c g (EObservedCase schema@(TExists _ k b) p q r arms) ins (TyObservedCase (Is d) (Is ts) ks dp dq tr l ka kr da) =
    case shiftApplyTyArgs (Succ c) (TCon d) ts of
        Refl -> case shiftShiftTys (LEZero :: LE Zero (Succ c)) ts of
            Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                    Refl -> case declKinds sig l of
                        Is kinds -> case consVal sig l of
                            Is cs ->
                                TyObservedCase
                                    (Is d)
                                    (Is (shiftTys (Succ c) ts))
                                    (kindWk sig c g schema ins ks)
                                    (tyWk sig c g p ins dp)
                                    (tyWk sig c g q ins dq)
                                    (traceShift sig c p tr)
                                    l
                                    (kargsWk sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                                    (runtimeWk sig c g r ins kr)
                                    (altsWk sig (Succ (Succ c)) (ETerm b : EType k : g) arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
tyWk sig c g (EUnpackNested schema@(TExists _ k1 (TExists _ k2 _)) p r arms) ins (TyUnpackNested (Is d) (Is ts) ks dp l ka kr da) =
    case shiftApplyTyArgs (Succ (Succ c)) (TCon d) ts of
        Refl -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case declKinds sig l of
                    Is kinds -> case consVal sig l of
                        Is cs ->
                            TyUnpackNested
                                (Is d)
                                (Is (shiftTys (Succ (Succ c)) ts))
                                (kindWk sig c g schema ins ks)
                                (tyWk sig c g p ins dp)
                                l
                                (kargsWk sig (Succ (Succ c)) (EType k2 : EType k1 : g) ts kinds [] (InsS (InsS ins)) ka)
                                (runtimeWk sig c g r ins kr)
                                (altsWk sig (Succ (Succ c)) (EType k2 : EType k1 : g) arms cs ts (shiftTy Zero (shiftTy Zero r)) (InsS (InsS ins)) da)
tyWk sig c g (EUnpackCase schema@(TExists _ k _) p r arms) ins (TyUnpackCase (Is d) (Is ts) ks dp l ka kr da) =
    case shiftApplyTyArgs (Succ c) (TCon d) ts of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl -> case declKinds sig l of
                Is kinds -> case consVal sig l of
                    Is cs ->
                        TyUnpackCase
                            (Is d)
                            (Is (shiftTys (Succ c) ts))
                            (kindWk sig c g schema ins ks)
                            (tyWk sig c g p ins dp)
                            l
                            (kargsWk sig (Succ c) (EType k : g) ts kinds [] (InsS ins) ka)
                            (runtimeWk sig c g r ins kr)
                            (altsWk sig (Succ c) (EType k : g) arms cs ts (shiftTy Zero r) (InsS ins) da)
tyWk sig c g (EUnpackPack schema w payload body) ins (TyUnpackPack (Is r) dp db) = case schema of
    TExists flag k b -> case shiftShiftTy (LEZero :: LE Zero (Succ c)) (shiftTy Zero r) of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl ->
                TyUnpackPack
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
tyWk sig c g (ECastR e rco) ins (TyCastRPrim de d) = TyCastRPrim (tyWk sig c g e ins de) (rcoWk sig c g rco ins d)
tyWk sig c g (ECastR e rco) ins (TyCastR de drco kt) = case rcoEnds sig g rco drco of
    Is2 _ t2 -> TyCastR (tyWk sig c g e ins de) (rcoWk sig c g rco ins drco) (kindWk sig c g t2 ins kt)
tyWk sig c g (ECon d _ ts _ xs kos es) ins (TyCon l lc ka slotsOk) = case declKinds sig l of
    Is ks -> case consVal sig l of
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
tyWk sig c g (ECaseLit e r _ arms def) ins (TyCaseLit de result valid ds df) = case typeOfD sig g e de of
    Is (TPrim p) -> case shiftShiftTy (LEZero :: LE Zero c) r of
        Refl -> TyCaseLit (tyWk sig c g e ins de) (runtimeWk sig c g r ins result) valid (litBranchesWk sig (Succ c) (ETerm (TPrim p) : g) arms (InsS ins) ds) (tyWk sig (Succ c) (ETerm (TPrim p) : g) def (InsS ins) df)
tyWk sig c g (ECase e r alts) ins (TyCase de l ka kr ok) = case conPartsKArgs l (typeOfD sig g e de) ka of
    Is2 d ts -> case declKinds sig l of
        Is ks -> case consVal sig l of
            Is cs -> case shiftApplyTyArgs c (TCon d) ts of
                Refl ->
                    TyCase
                        (tyWk sig c g e ins de)
                        l
                        (kargsWk sig c g ts ks [] ins ka)
                        (runtimeWk sig c g r ins kr)
                        (altsWk sig c g alts cs ts r ins ok)
tyWk sig c g (ECaseR i e co r alts) ins (TyCaseR de ki dco l ka kr ok) = case shiftReflect c e of
    Refl -> case conPartsKArgs l (typeOfD sig g e de) ka of
        Is2 d ts -> case declKinds sig l of
            Is ks -> case consVal sig l of
                Is cs -> case shiftApplyTyArgs c (TCon d) ts of
                    Refl ->
                        TyCaseR
                            (tyWk sig c g e ins de)
                            (kindWk sig c g i ins ki)
                            (coWk sig c g co ins dco)
                            l
                            (kargsWk sig c g ts ks [] ins ka)
                            (kindWk sig c g r ins kr)
                            (altsRWk sig c g alts cs ts i r ins ok)
tyWk sig c g (ELet a e b) ins (TyLet ka de db fr) = case typeOfD sig (ETerm a : g) b db of
    Is r -> case shiftInstTy Zero c LEZero (coerRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))) r of
        Refl ->
            TyLet
                (kindWk sig c g a ins ka)
                (tyWk sig c g e ins de)
                (tyWk sig (Succ c) (ETerm a : g) b (InsS ins) db)
                (freshShiftTy (Succ c) fr)
tyWk sig c g (EFix a e) ins (TyFix ka de) = case shiftShiftTy (LEZero :: LE Zero c) a of
    Refl -> TyFix (kindWk sig c g a ins ka) (tyWk sig (Succ c) (ETerm a : g) e (InsS ins) de)
tyWk sig c g (EAbsurd r co) ins (TyAbsurd dco ap kr) = TyAbsurd (coWk sig c g co ins dco) (apartShift @c ap) (kindWk sig c g r ins kr)
tyWk _ _ _ (ETy _) _ der = case der of {}

-- | 'tyWk' on the alternatives of an ordinary match.
altsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsOk sig g alts cs ts r ->
    AltsOk sig g' (shiftEs c alts) cs (shiftTys c ts) (shiftTy c r)
altsWk _ _ _ [] _ _ _ _ AltsNil = AltsNil
altsWk sig c g (alt : alts) (MkCon slots : cs) ts r ins (AltsCons d ds) =
    case shiftRevTys c ts of
        Refl -> case shiftGAltTy c slots (revTys ts) r of
            Refl -> AltsCons (tyWk sig c g alt ins d) (altsWk sig c g alts cs ts r ins ds)
altsWk _ _ _ (_ : _) [] _ _ _ ok = case ok of {}

-- | 'tyWk' on the alternatives of a retained match.
altsRWk ::
    forall en g' d j.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsROk sig g alts cs ts i d j r ->
    AltsROk sig g' (shiftEs c alts) cs (shiftTys c ts) (shiftTy c i) d j (shiftTy c r)
altsRWk _ _ _ [] [] _ _ _ _ AltsRNil = AltsRNil
altsRWk sig c g (alt : alts) (MkCon slots : cs) ts i r ins (AltsRCons fo d ds) =
    case fieldsVal slots fo of
        Is fs -> case shiftAltTy @d @j c fs i ts r [] of
            Refl -> AltsRCons fo (tyWk sig c g alt ins d) (altsRWk sig c g alts cs ts i r ins ds)
altsRWk _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}
altsRWk _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}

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
slotsOkWkEnv sig c g (SField f : slots) xs kos (e : es) env ins (SlotsField de rest) =
    case shiftParamsDTy Zero c env f of
        Refl -> SlotsField (tyWk sig c g e ins de) (slotsOkWkEnv sig c g slots xs kos es env ins rest)
slotsOkWkEnv sig c g (SPrimField _ : slots) xs kos (e : es) env ins (SlotsPrim de rest) =
    SlotsPrim (tyWk sig c g e ins de) (slotsOkWkEnv sig c g slots xs kos es env ins rest)
slotsOkWkEnv sig c g (SRField f : slots) xs kos (e : es) env ins (SlotsFieldR de rest) =
    case shiftParamsDTy Zero c env f of
        Refl -> case shiftReflect c e of
            Refl -> SlotsFieldR (tyWk sig c g e ins de) (slotsOkWkEnv sig c g slots xs kos es (ArgTy (reflect e) : env) ins rest)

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

-- | A shift keeps two types with different heads apart.
apartShift :: forall (c :: Nat) t1 t2. Apart t1 t2 -> Apart (shiftTy c t1) (shiftTy c t2)
apartShift (ApartLit same order) = ApartLit same order
apartShift (ApartMatch n) = ApartMatch n
apartShift (ApartArrMatch n) = ApartArrMatch n
apartShift (ApartPro n) = ApartPro n
apartShift (ApartCon n) = ApartCon n
apartShift (ApartHead h1 h2 n) = ApartHead (tyHeadShift @c h1) (tyHeadShift @c h2) n

-- | A shift moves into the type of an alternative of an ordinary match.
shiftGAltTyEnv ::
    foreach (c :: Nat) (slots :: List Slot) (env :: List Arg) (r :: Ty) ->
    shiftTy c (galtTy slots env r) :~: galtTy slots (shiftArgs c env) (shiftTy c r)
shiftGAltTyEnv _ [] _ _ = Refl
shiftGAltTyEnv c (SEx k : slots) env r =
    case shiftGAltTyEnv (Succ c) slots (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDK Zero c env k of
                    Refl -> Refl
shiftGAltTyEnv c (SEq (MkEqn l rt) : slots) env r =
    case shiftGAltTyEnv (Succ c) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDTy Zero c env l of
                    Refl -> case shiftParamsDTy Zero c env rt of
                        Refl -> Refl
shiftGAltTyEnv c (SEqR (MkEqn l rt) : slots) env r =
    case shiftGAltTyEnv (Succ c) slots (shiftArgs Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                Refl -> case shiftParamsDTy Zero c env l of
                    Refl -> case shiftParamsDTy Zero c env rt of
                        Refl -> Refl
shiftGAltTyEnv c (SPrimField _ : slots) env r = case shiftGAltTyEnv c slots env r of Refl -> Refl
shiftGAltTyEnv c (SField f : slots) env r =
    case shiftGAltTyEnv c slots env r of
        Refl -> case shiftParamsDTy Zero c env f of
            Refl -> Refl
shiftGAltTyEnv c (SRField f : slots) env r = case shiftRetFun c Required (substParamsD Zero env f) (galtTy slots (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r)) of
    Refl ->
        case shiftGAltTyEnv (Succ c) slots (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) of
            Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
                    Refl -> case shiftParamsDTy Zero c env f of
                        Refl -> Refl

-- | 'shiftGAltTyEnv' at an environment of type entries.
shiftGAltTy ::
    foreach (c :: Nat) (slots :: List Slot) (env :: List Ty) (r :: Ty) ->
    shiftTy c (galtTy slots (tyArgs env) r) :~: galtTy slots (tyArgs (shiftTys c env)) (shiftTy c r)
shiftGAltTy c slots env r = case shiftTyArgs c env of
    Refl -> shiftGAltTyEnv c slots (tyArgs env) r

-- | Weaken a runtime result type.
runtimeWk :: foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) -> Insert c en g g' -> RuntimeType sig g t -> RuntimeType sig g' (shiftTy c t)
runtimeWk sig c g t i (LiftedResult d) = LiftedResult (kindWk sig c g t i d)
runtimeWk _ _ _ (TPrim _) _ PrimitiveResult = PrimitiveResult

-- | Weaken each literal branch at the same depth.
litBranchesWk :: foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (es :: List Expr) -> Insert c en g g' -> LitBranches sig g ks es t -> LitBranches sig g' ks (shiftEs c es) (shiftTy c t)
litBranchesWk _ _ _ [] _ LBNil = LBNil
litBranchesWk sig c g (e : es) ins (LBCons de ds) = LBCons (tyWk sig c g e ins de) (litBranchesWk sig c g es ins ds)
