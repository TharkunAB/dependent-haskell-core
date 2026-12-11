{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime sorts of source terms in a checked context.
module DHCore.Dep.SourceRegularity where

import DHCore.Dep.Context
import DHCore.Dep.LocalContext
import DHCore.Dep.Meta (kArgsToKind)
import DHCore.Dep.Regularity
import DHCore.Dep.Rel (relWk)
import DHCore.Dep.Sig (LookupAlg (..), lookupAlgParams, lookupAlgRigid)
import DHCore.Dep.Step (PackedWitness (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Test the result-producing subterm for an internal observed cast.
sourceResultForm :: Expr -> Bool
sourceResultForm (ELam _ _ _ e) = sourceResultForm e
sourceResultForm (EApp f _) = sourceResultForm f
sourceResultForm (ETApp f _) = sourceResultForm f
sourceResultForm (EUnpack _ _ _ _ body) = sourceResultForm body
sourceResultForm (EUnpackPack _ _ _ _ body) = sourceResultForm body
sourceResultForm (ECoApp f _) = sourceResultForm f
sourceResultForm (ECoAppR f _) = sourceResultForm f
sourceResultForm (ESubMult e _) = sourceResultForm e
sourceResultForm (ESizeOrdApp f _) = sourceResultForm f
sourceResultForm (ESizeSubApp f _) = sourceResultForm f
sourceResultForm (EForce _ _ d) = sourceResultForm d
sourceResultForm (ELet _ _ _ body) = sourceResultForm body
sourceResultForm (EObservedField _ _ (ECastR _ _)) = False
sourceResultForm _ = True

{- | Return the result sort whenever the typing uses source rules.
A reduction-only observed cast can rely on an inconsistent local given.
-}
sourceRuntime ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g -> sourceResultForm e :~: True -> HasType sig g e a -> RuntimeType sig g a
sourceRuntime sig g (EVar _) wg _ (TyVar l) = case lookupEntryWf sig g wg l of TermEntry r -> r
sourceRuntime sig g (EVar _) wg _ (TyVarR l) = case lookupEntryWf sig g wg l of RetEntry r -> r
sourceRuntime sig g (EVar _) wg _ (TyVarTR l) = case lookupEntryWf sig g wg l of RelevantEntry r -> r
sourceRuntime _ _ (EMatch _) _ _ TyMatch = LiftedResult KMatchability
sourceRuntime _ _ EMultOne _ _ TyMultOne = LiftedResult KMultiplicity
sourceRuntime _ _ EMultMany _ _ TyMultMany = LiftedResult KMultiplicity
sourceRuntime _ _ (EMultMul _ _) _ _ (TyMultMul _ _) = LiftedResult KMultiplicity
sourceRuntime _ _ ESize0 _ _ TySize0 = LiftedResult KSize
sourceRuntime _ _ (ESizeUp _) _ _ (TySizeUp _) = LiftedResult KSize
sourceRuntime _ _ (ESizeMax _ _) _ _ (TySizeMax _ _) = LiftedResult KSize
sourceRuntime _ _ (ESizeFin _) _ _ (TySizeFin _) = LiftedResult KExtSize
sourceRuntime _ _ ESizeInfty _ _ TySizeInfty = LiftedResult KExtSize
sourceRuntime _ _ (ELit _) _ _ TyLit = PrimitiveResult
sourceRuntime sig g (ELam tm mp a e) wg ok (TyLam kpi ka de fresh) = case typeOfD sig (ETerm a : g) e de of
    Is b -> LiftedResult (lambdaResult sig g tm mp a b kpi ka fresh (sourceRuntime sig (ETerm a : g) e (ExtendCtx (TermEntry (LiftedResult ka)) wg) ok de))
sourceRuntime sig g (ELamR tm vis mp a e) _ _ (TyLamR kpi ka kb de) = case typeOfD sig (ERet a : g) e de of
    Is b -> LiftedResult (retainedResult sig g tm vis mp a b kpi ka kb)
sourceRuntime sig g (EApp f _) wg ok (TyApp df _) = appResult (sourceRuntime sig g f wg ok df)
sourceRuntime sig g (EApp f e) wg ok (TyAppR df de) = case piParts (typeOfD sig g f df) of
    PiParts _ _ a b -> LiftedResult (appRetResult sig g a b e de (sourceRuntime sig g f wg ok df))
sourceRuntime _ _ (ETLam _ _ _) _ _ (TyTLam wk kb _) = LiftedResult (KAll (KTm TyMatch Refl) wk kb)
sourceRuntime sig g (ETApp e t) wg ok (TyTApp de kt) = case allParts (typeOfD sig g e de) of
    AllParts _ k b -> LiftedResult (appTypeResult sig g k b t kt (sourceRuntime sig g e wg ok de))
sourceRuntime _ _ (ECoLam _ _ _) _ _ (TyCoLam k1 k2 kb _) = LiftedResult (KCoArr k1 k2 kb)
sourceRuntime _ _ (ECoLamR _ _ _) _ _ (TyCoLamR k1 k2 kb _) = LiftedResult (KCoArrR k1 k2 kb)
sourceRuntime _ _ (EPack _ _ _) _ _ (TyPack ks _ _) = LiftedResult ks
sourceRuntime sig g (EUnpack _ (TExists _ k b) p r body) wg ok (TyUnpack _ trk (KExists wk kb) dp db) =
    openResult sig g k b (THidden p) r kb (KHidden trk (relWk g dp)) (sourceRuntime sig (ETerm b : EType k : g) body (ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)) ok db)
sourceRuntime sig g (EPrivateField (TExists _ k b) p _) _ _ (TyPrivateField trk (KExists _ kb) dp _ _) =
    LiftedResult (schemaResult sig g k b (THidden p) kb (KHidden trk (relWk g dp)))
sourceRuntime _ _ (EObservedCase _ _ _ _ _) _ _ (TyObservedCase _ _ _ _ _ _ _ _ kr _) = kr
sourceRuntime sig g (EObservedField (TExists _ k b) _ terminal) _ ok (TyObservedField witness _ dt _) =
    case witness of
        BareWitness _ -> case terminal of
            EPack _ w _ -> case dt of
                TyPack (KExists _ kb) kw _ -> LiftedResult (schemaResult sig g k b w kb kw)
        CastWitness _ _ -> case ok of {}
sourceRuntime _ _ (EUnpackNested _ _ _ _) _ _ (TyUnpackNested _ _ _ _ _ _ kr _) = kr
sourceRuntime _ _ (EUnpackCase _ _ _ _) _ _ (TyUnpackCase _ _ _ _ _ _ kr _) = kr
sourceRuntime sig g (EUnpackPack _ (TExists _ k b) w _ e) wg ok (TyUnpackPack _ (Is r) (TyPack (KExists wk kb) kw _) de) =
    openResult sig g k b w r kb kw (sourceRuntime sig (ETerm b : EType k : g) e (ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)) ok de)
sourceRuntime sig g (ECoApp e c) wg ok (TyCoApp de dc) = case coArrParts (typeOfD sig g e de) of
    CoArrParts a z b -> LiftedResult (appCoResult sig g a z b c dc (sourceRuntime sig g e wg ok de))
sourceRuntime sig g (ECoAppR e c) wg ok (TyCoAppR de dc) = case rcoArrParts (typeOfD sig g e de) of
    RCoArrParts a z b -> LiftedResult (appRCoResult sig g a z b c dc (sourceRuntime sig g e wg ok de))
sourceRuntime _ _ (ECast _ _) _ _ (TyCastSolo _ _ kf) = SoloResult kf
sourceRuntime _ _ (ECastR _ _) _ _ (TyCastRSolo _ _ kf) = SoloResult kf
sourceRuntime _ _ (ECast _ _) _ _ (TyCastPrim _ _) = PrimitiveResult
sourceRuntime _ _ (ECast _ _) _ _ (TyCast _ _ ku) = LiftedResult ku
sourceRuntime _ _ (ECastR _ _) _ _ (TyCastRPrim _ _) = PrimitiveResult
sourceRuntime _ _ (ECastR _ _) _ _ (TyCastR _ _ ku) = LiftedResult ku
sourceRuntime sig g (ESubMult e sc) wg ok (TySubMult de dsc) =
    subMultRuntime sig g sc (sourceRuntime sig g e wg ok de) dsc
sourceRuntime sig _ (ECon d _ ts _ _ _ _) _ _ (TyCon l@(LookupAlg ld alg) _ ka _) = case lookupAlgParams alg of
    Refl -> case lookupAlgRigid alg of
        Refl -> case algKinds sig l of
            Is ks -> LiftedResult (kArgsToKind d ts ks Refl ld ka)
sourceRuntime _ _ (ECaseMatch _ _ _ _) _ _ (TyCaseMatch _ kr _ _) = kr
sourceRuntime _ _ (ESolo _) _ _ (TySolo ka _) = SoloResult ka
sourceRuntime _ _ (ECaseSolo _ _) _ _ (TyCaseSolo _ _ _ kr) = LiftedResult kr
sourceRuntime _ _ (EIntAdd _ _ _) _ _ TyIntAdd{} = PrimitiveResult
sourceRuntime _ _ (ECaseLit _ _ _ _ _) _ _ (TyCaseLit _ kr _ _ _) = kr
sourceRuntime _ _ (ECase _ _ _ _) _ _ (TyCase _ _ _ _ kr _) = kr
sourceRuntime _ _ (ECaseR _ _ _ _ _ _) _ _ (TyCaseR _ _ _ _ _ _ kr _) = LiftedResult kr
sourceRuntime sig g (ELet _ a _ b) wg ok (TyLet _ ka _ db fr _) = case typeOfD sig (ETerm a : g) b db of
    Is r -> lowerFreshTerm sig g a r ka fr (sourceRuntime sig (ETerm a : g) b (ExtendCtx (TermEntry (LiftedResult ka)) wg) ok db)
sourceRuntime _ _ (EFix _ _) _ _ (TyFix ka _) = LiftedResult ka
sourceRuntime _ _ (EAbsurd _ _) _ _ (TyAbsurd _ _ kr) = LiftedResult kr
sourceRuntime _ _ (ESizeOrdLam _ _) _ _ (TySizeOrdLam _ kp _ kr _) = LiftedResult (KSizeArr kp kr)
sourceRuntime _ _ (ESizeSubLam _ _ _) _ _ (TySizeSubLam ka kb _ kr _) = LiftedResult (KSizeArr (KSizeSub ka kb) kr)
sourceRuntime sig g (ESizeOrdApp f _) wg ok (TySizeOrdApp df _) = case sourceRuntime sig g f wg ok df of
    LiftedResult (KSizeArr _ kr) -> LiftedResult kr
sourceRuntime sig g (ESizeSubApp f _) wg ok (TySizeSubApp df _) = case sourceRuntime sig g f wg ok df of
    LiftedResult (KSizeArr _ kr) -> LiftedResult kr
sourceRuntime _ _ (EDelay _ _ _ _) _ _ (TyDelay ki kf _) = LiftedResult (KDelayed ki kf)
sourceRuntime sig g (EForce _ _ d) wg ok (TyForce dd kj _) = case sourceRuntime sig g d wg ok dd of
    LiftedResult (KDelayed _ kf) -> LiftedResult (KApp kf kj TRKType)
sourceRuntime sig g (ECoerceSize _ sc) wg _ (TyCoerceSize _ dsc) = LiftedResult (sizeSubTargetKind sig g wg sc dsc)
sourceRuntime _ _ (ETy _) _ _ d = case d of {}

-- | Extract the target kind of a directed size subtyping witness in a checked context.
sizeSubTargetKind ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: SizeSubEv) ->
    SizeSubHas sig g sc a b ->
    HasKind sig g b KType
sizeSubTargetKind sig g wg (SSubVar _) (SSubVarEv l) = case lookupEntryWf sig g wg l of
    SizeSubEntry _ kb -> kb
sizeSubTargetKind _ _ _ (SubCast _ _) (SSubCast _ _ _ _ kb2) = kb2
sizeSubTargetKind _ _ _ (SubRefl _) (SSubRefl ka) = ka
sizeSubTargetKind sig g wg (SubTrans _ s2) (SSubTrans _ d2) = sizeSubTargetKind sig g wg s2 d2
sizeSubTargetKind _ _ _ (SubFun _ _ _ _ _) (SSubFun kmf kmp _ ka2 _ kb2 _ _) = KArr kmf kmp ka2 kb2
sizeSubTargetKind _ _ _ (SubDelay _ _ _ _ _ _ _) (SSubDelay _ kk _ kh _ _) = KDelayed kk kh
