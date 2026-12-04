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
import DHCore.Dep.Step (PackedWitness (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Test the result-producing subterm for an internal observed cast.
sourceResultForm :: Expr -> Bool
sourceResultForm (ELam _ e) = sourceResultForm e
sourceResultForm (EApp f _) = sourceResultForm f
sourceResultForm (ETApp f _) = sourceResultForm f
sourceResultForm (EUnpack _ _ _ body) = sourceResultForm body
sourceResultForm (EUnpackPack _ _ _ body) = sourceResultForm body
sourceResultForm (ECoApp f _) = sourceResultForm f
sourceResultForm (ECoAppR f _) = sourceResultForm f
sourceResultForm (ELet _ _ body) = sourceResultForm body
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
sourceRuntime _ _ (ELit _) _ _ TyLit = PrimitiveResult
sourceRuntime sig g (ELam a e) wg ok (TyLam ka de fresh) = case typeOfD sig (ETerm a : g) e de of
    Is b -> LiftedResult (lambdaResult sig g a b ka fresh (sourceRuntime sig (ETerm a : g) e (ExtendCtx (TermEntry (LiftedResult ka)) wg) ok de))
sourceRuntime sig g (ELamR vis a e) _ _ (TyLamR ka kb de) = case typeOfD sig (ERet a : g) e de of
    Is b -> LiftedResult (retainedResult sig g vis a b ka kb)
sourceRuntime sig g (EApp f _) wg ok (TyApp df _) = appResult (sourceRuntime sig g f wg ok df)
sourceRuntime sig g (EApp f e) wg ok (TyAppR df de) = case piParts (typeOfD sig g f df) of
    PiParts _ a b -> LiftedResult (appRetResult sig g a b e de (sourceRuntime sig g f wg ok df))
sourceRuntime _ _ (ETLam _ _) _ _ (TyTLam wk kb _) = LiftedResult (KAll (KTm TyMatch Refl) wk kb)
sourceRuntime sig g (ETApp e t) wg ok (TyTApp de kt) = case allParts (typeOfD sig g e de) of
    AllParts _ k b -> LiftedResult (appTypeResult sig g k b t kt (sourceRuntime sig g e wg ok de))
sourceRuntime _ _ (ECoLam _ _ _) _ _ (TyCoLam k1 k2 kb _) = LiftedResult (KCoArr k1 k2 kb)
sourceRuntime _ _ (ECoLamR _ _ _) _ _ (TyCoLamR k1 k2 kb _) = LiftedResult (KCoArrR k1 k2 kb)
sourceRuntime _ _ (EPack _ _ _) _ _ (TyPack ks _ _) = LiftedResult ks
sourceRuntime sig g (EUnpack (TExists _ k b) p r body) wg ok (TyUnpack trk (KExists wk kb) dp db) =
    openResult sig g k b (THidden p) r kb (KHidden trk (relWk g dp)) (sourceRuntime sig (ETerm b : EType k : g) body (ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)) ok db)
sourceRuntime sig g (EPrivateField (TExists _ k b) p _) _ _ (TyPrivateField trk (KExists _ kb) dp _ _) =
    LiftedResult (schemaResult sig g k b (THidden p) kb (KHidden trk (relWk g dp)))
sourceRuntime _ _ (EObservedCase _ _ _ _ _) _ _ (TyObservedCase _ _ _ _ _ _ _ _ kr _) = kr
sourceRuntime sig g (EObservedField (TExists _ k b) _ terminal) _ ok (TyObservedField witness _ dt _) =
    case witness of
        BareWitness _ -> case terminal of
            EPack _ w _ -> case dt of
                TyPack (KExists _ kb) kw _ -> LiftedResult (schemaResult sig g k b w kb kw)
        CastWitness _ -> case ok of {}
sourceRuntime _ _ (EUnpackNested _ _ _ _) _ _ (TyUnpackNested _ _ _ _ _ _ kr _) = kr
sourceRuntime _ _ (EUnpackCase _ _ _ _) _ _ (TyUnpackCase _ _ _ _ _ _ kr _) = kr
sourceRuntime sig g (EUnpackPack (TExists _ k b) w _ e) wg ok (TyUnpackPack (Is r) (TyPack (KExists wk kb) kw _) de) =
    openResult sig g k b w r kb kw (sourceRuntime sig (ETerm b : EType k : g) e (ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)) ok de)
sourceRuntime sig g (ECoApp e c) wg ok (TyCoApp de dc) = case coArrParts (typeOfD sig g e de) of
    CoArrParts a z b -> LiftedResult (appCoResult sig g a z b c dc (sourceRuntime sig g e wg ok de))
sourceRuntime sig g (ECoAppR e c) wg ok (TyCoAppR de dc) = case rcoArrParts (typeOfD sig g e de) of
    RCoArrParts a z b -> LiftedResult (appRCoResult sig g a z b c dc (sourceRuntime sig g e wg ok de))
sourceRuntime _ _ (ECast _ _) _ _ (TyCastPrim _ _) = PrimitiveResult
sourceRuntime _ _ (ECast _ _) _ _ (TyCast _ _ ku) = LiftedResult ku
sourceRuntime _ _ (ECastR _ _) _ _ (TyCastRPrim _ _) = PrimitiveResult
sourceRuntime _ _ (ECastR _ _) _ _ (TyCastR _ _ ku) = LiftedResult ku
sourceRuntime sig _ (ECon d _ ts _ _ _ _) _ _ (TyCon l _ ka _) = case declKinds sig l of
    Is ks -> LiftedResult (kArgsToKind d ts ks Refl l ka)
sourceRuntime _ _ (ECaseMatch _ _ _ _) _ _ (TyCaseMatch _ kr _ _) = kr
sourceRuntime _ _ (ECaseLit _ _ _ _ _) _ _ (TyCaseLit _ kr _ _ _) = kr
sourceRuntime _ _ (ECase _ _ _) _ _ (TyCase _ _ _ kr _) = kr
sourceRuntime _ _ (ECaseR _ _ _ _ _) _ _ (TyCaseR _ _ _ _ _ kr _) = LiftedResult kr
sourceRuntime sig g (ELet a e b) wg ok (TyLet ka de db fr) = case typeOfD sig (ETerm a : g) b db of
    Is r -> lowerTermResult sig g a r e fr de (sourceRuntime sig (ETerm a : g) b (ExtendCtx (TermEntry (LiftedResult ka)) wg) ok db)
sourceRuntime _ _ (EFix _ _) _ _ (TyFix ka _) = LiftedResult ka
sourceRuntime _ _ (EAbsurd _ _) _ _ (TyAbsurd _ _ kr) = LiftedResult kr
sourceRuntime _ _ (ETy _) _ _ d = case d of {}
