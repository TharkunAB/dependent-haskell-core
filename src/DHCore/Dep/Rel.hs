{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Relevance weakening: a derivation in a context holds in the context with
type variables of index kinds in their relevant form ('relCtx'). See Note
[Relevance in types] in "DHCore.Dep.Typing".
-}
module DHCore.Dep.Rel (
    relWk (..),
    relWkWfKind (..),
    relWkKind (..),
    relWkKArgs (..),
    relWkKCo (..),
    relWkCo (..),
    relWkRCo (..),
    relWkSubMult (..),
    relWkSizeOrd (..),
    relWkSizeSub (..),
    relWkStep (..),
    relWkValue (..),
    relWkDelayValue (..),
    relWkCastRVal (..),
    relWkWitness (..),
    relWkTrace (..),
    rxTy (..),
    rxKind (..),
    rxKArgs (..),
    rxCo (..),
    rxRCo (..),
    rxSubMult (..),
    rxSizeOrd (..),
    rxSizeSub (..),
    rxStep (..),
    rxValue (..),
    rxDelayValue (..),
    rxCastRVal (..),
    rxWitness (..),
    rxTrace (..),
) where

import DHCore.Dep.Context (Relax (..), RelaxLookup (..), lookupRelax, relaxAll, relaxRel)
import DHCore.Dep.StrictFields (FieldStep (..))
import DHCore.Dep.Syntax (Expr (ELit))
import DHCore.Dep.Typing
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A typing derivation holds in @Rel(Γ)@.
relWk :: foreach (g :: List Entry) -> HasType sig g e a -> HasType sig (relCtx g) e a
relWk g d = rxTy (relaxAll g) d

-- | A kind well-formedness derivation holds in @Rel(Γ)@.
relWkWfKind :: foreach (g :: List Entry) -> WfKind sig g k -> WfKind sig (relCtx g) k
relWkWfKind g d = rxWfKind (relaxAll g) d

-- | A kinding derivation holds in @Rel(Γ)@.
relWkKind :: foreach (g :: List Entry) -> HasKind sig g t k -> HasKind sig (relCtx g) t k
relWkKind g d = rxKind (relaxAll g) d

-- | Datatype argument kinding holds in @Rel(Γ)@.
relWkKArgs :: foreach (g :: List Entry) -> KArgs sig g ts ks env -> KArgs sig (relCtx g) ts ks env
relWkKArgs g d = rxKArgs (relaxAll g) d

-- | A kind coercion derivation holds in @Rel(Γ)@.
relWkKCo :: foreach (g :: List Entry) -> KCoHas sig g kco k1 k2 -> KCoHas sig (relCtx g) kco k1 k2
relWkKCo g d = rxKCo (relaxAll g) d

-- | A coercion derivation holds in @Rel(Γ)@.
relWkCo :: foreach (g :: List Entry) -> CoHas sig g co t1 t2 -> CoHas sig (relCtx g) co t1 t2
relWkCo g d = rxCo (relaxAll g) d

-- | A representational coercion derivation holds in @Rel(Γ)@.
relWkRCo :: foreach (g :: List Entry) -> RCoHas sig g rco t1 t2 -> RCoHas sig (relCtx g) rco t1 t2
relWkRCo g d = rxRCo (relaxAll g) d

-- | A sub-multiplicity coercion derivation holds in @Rel(Γ)@.
relWkSubMult :: foreach (g :: List Entry) -> SubMultHas sig g sc t1 t2 -> SubMultHas sig (relCtx g) sc t1 t2
relWkSubMult g d = rxSubMult (relaxAll g) d

-- | A size-ordering evidence derivation holds in @Rel(Γ)@.
relWkSizeOrd :: foreach (g :: List Entry) -> SizeOrdHas sig g ev p -> SizeOrdHas sig (relCtx g) ev p
relWkSizeOrd g d = rxSizeOrd (relaxAll g) d

-- | A size-subtyping evidence derivation holds in @Rel(Γ)@.
relWkSizeSub :: foreach (g :: List Entry) -> SizeSubHas sig g sc a b -> SizeSubHas sig (relCtx g) sc a b
relWkSizeSub g d = rxSizeSub (relaxAll g) d

-- | A step derivation holds in @Rel(Γ)@.
relWkStep :: foreach (g :: List Entry) -> Step sig g e e' -> Step sig (relCtx g) e e'
relWkStep g st = rxStep (relaxAll g) st

-- | A value derivation holds in @Rel(Γ)@.
relWkValue :: foreach (g :: List Entry) -> Value sig g e -> Value sig (relCtx g) e
relWkValue g v = rxValue (relaxAll g) v

-- | A delayed-value derivation holds in @Rel(Γ)@.
relWkDelayValue :: foreach (g :: List Entry) -> DelayValue sig g e -> DelayValue sig (relCtx g) e
relWkDelayValue g dv = rxDelayValue (relaxAll g) dv

-- | A representational-cast value derivation holds in @Rel(Γ)@.
relWkCastRVal :: foreach (g :: List Entry) -> CastRValue sig g v rco -> CastRValue sig (relCtx g) v rco
relWkCastRVal g cv = rxCastRVal (relaxAll g) cv

-- | A packed-witness derivation holds in @Rel(Γ)@.
relWkWitness :: foreach (g :: List Entry) -> PackedWitness sig g p schema w -> PackedWitness sig (relCtx g) p schema w
relWkWitness g obs = rxWitness (relaxAll g) obs

-- | A multi-step trace holds in @Rel(Γ)@.
relWkTrace :: foreach (g :: List Entry) -> StepsTo sig g p q -> StepsTo sig (relCtx g) p q
relWkTrace g tr = rxTrace (relaxAll g) tr

-- | Kind well-formedness in a relaxed context.
rxWfKind :: Relax g g' -> WfKind sig g k -> WfKind sig g' k
rxWfKind _ WfKType = WfKType
rxWfKind _ WfKPrimIndex = WfKPrimIndex
rxWfKind r (WfKTy ka) = WfKTy (rxKind r ka)
rxWfKind r (WfKFun km wk1 wk2 trk) = WfKFun (rxKind r km) (rxWfKind r wk1) (rxWfKind (RSame r) wk2) trk
rxWfKind r (WfKCoFun k1 k2 wk2 trk) = WfKCoFun (rxKind r k1) (rxKind r k2) (rxWfKind (RSame r) wk2) trk

-- | Kinding in a relaxed context.
rxKind :: Relax g g' -> HasKind sig g t k -> HasKind sig g' t k
rxKind _ KMatchability = KMatchability
rxKind _ KMultiplicity = KMultiplicity
rxKind _ KMultOne = KMultOne
rxKind _ KMultMany = KMultMany
rxKind r (KMultMul hp hq) = KMultMul (rxKind r hp) (rxKind r hq)
rxKind _ KSize = KSize
rxKind _ KExtSize = KExtSize
rxKind _ KSize0 = KSize0
rxKind r (KSizeUp ki) = KSizeUp (rxKind r ki)
rxKind r (KSizeMax ki kj) = KSizeMax (rxKind r ki) (rxKind r kj)
rxKind r (KSizeFin ki) = KSizeFin (rxKind r ki)
rxKind _ KSizeInfty = KSizeInfty
rxKind r (KSizeLt ki kj) = KSizeLt (rxKind r ki) (rxKind r kj)
rxKind r (KSizeLe ki kj) = KSizeLe (rxKind r ki) (rxKind r kj)
rxKind r (KSizeSub ka kb) = KSizeSub (rxKind r ka) (rxKind r kb)
rxKind r (KDelayed ki kf) = KDelayed (rxKind r ki) (rxKind r kf)
rxKind r (KSizeArr kp kb) = KSizeArr (rxKind r kp) (rxKind r kb)
rxKind r (KVarT l) = case lookupRelax r l of
    RLSame l' -> KVarT l'
    RLRel l' -> KVarTR l'
rxKind r (KVarTR l) = case lookupRelax r l of
    RLSame l' -> KVarTR l'
rxKind r (KVarR l) = case lookupRelax r l of
    RLSame l' -> KVarR l'
rxKind r (KVarO l) = case lookupRelax r l of
    RLSame l' -> KVarO l'
rxKind _ KPrim = KPrim
rxKind r (KSolo ka) = KSolo (rxKind r ka)
rxKind r (KArrSolo km kp ka kb) = KArrSolo (rxKind r km) (rxKind r kp) (rxKind r ka) (rxKind r kb)
rxKind r (KArrPrim km kpi ka) = KArrPrim (rxKind r km) (rxKind r kpi) (rxKind r ka)
rxKind r (KArr km kpi ka kb) = KArr (rxKind r km) (rxKind r kpi) (rxKind r ka) (rxKind r kb)
rxKind r (KAll km wk kb) = KAll (rxKind r km) (rxWfKind r wk) (rxKind (RSame r) kb)
rxKind r (KExists wk kb) = KExists (rxWfKind r wk) (rxKind (RSame r) kb)
rxKind r (KPi canonical kpi ka kb) = KPi canonical (rxKind r kpi) (rxKind r ka) (rxKind (RSame r) kb)
rxKind r (KCoArr k1 k2 kb) = KCoArr (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb)
rxKind r (KCoArrR k1 k2 kb) = KCoArrR (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb)
rxKind r (KHidden trk dp) = case relaxRel r of Refl -> KHidden trk dp
rxKind r (KFamily l ka) = KFamily l (rxKArgs r ka)
rxKind _ (KCon ld) = KCon ld
rxKind r (KApp hf ha trk) = KApp (rxKind r hf) (rxKind r ha) trk
rxKind r (KCApp hf dco trk) = case relaxRel r of Refl -> KCApp (rxKind r hf) dco trk
rxKind r (KCast shk ht hkco) = KCast shk (rxKind r ht) (rxKCo r hkco)
rxKind r (KPro ld kts lc fo kfs) = KPro ld (rxKArgs r kts) lc fo (rxKFields r kfs)
rxKind r (KTm de eq) = case relaxRel r of
    Refl -> KTm de eq

-- | 'rxKind' on the arguments of a datatype.
rxKArgs :: Relax g g' -> KArgs sig g ts ks env -> KArgs sig g' ts ks env
rxKArgs _ KArgsNil = KArgsNil
rxKArgs r (KArgsCons k ks) = KArgsCons (rxKind r k) (rxKArgs r ks)

-- | 'rxKind' on the index terms of a promoted constructor.
rxKFields :: Relax g g' -> KFields sig g ts fs env -> KFields sig g' ts fs env
rxKFields _ KFieldsNil = KFieldsNil
rxKFields r (KFieldsCons k ks) = KFieldsCons (rxKind r k) (rxKFields r ks)

-- | Context relaxation preserves nominal head matchability.
rxMatchHead :: Relax g g' -> MatchHead sig g f -> MatchHead sig g' f
rxMatchHead _ (MHRigid h) = MHRigid h
rxMatchHead r (MHTyped hk) = MHTyped (rxKind r hk)

-- | Kind coercions in a relaxed context.
rxKCo :: Relax g g' -> KCoHas sig g kco k1 k2 -> KCoHas sig g' kco k1 k2
rxKCo r (KCRefl w) = KCRefl (rxWfKind r w)
rxKCo r (KCSym d) = KCSym (rxKCo r d)
rxKCo r (KCTrans d1 d2) = KCTrans (rxKCo r d1) (rxKCo r d2)
rxKCo r (KCTy w1 w2 d) = KCTy (rxWfKind r w1) (rxWfKind r w2) (rxCo r d)
rxKCo r (KCFun skt dm km1 km2 dk1 wk1 wk2 wkb1 wkb2 t1 t2 dk2) =
    KCFun
        skt
        (rxCo r dm)
        (rxKind r km1)
        (rxKind r km2)
        (rxKCo r dk1)
        (rxWfKind r wk1)
        (rxWfKind r wk2)
        (rxWfKind (RSame r) wkb1)
        (rxWfKind (RSame r) wkb2)
        t1
        t2
        (rxKCo (RSame r) dk2)
rxKCo r (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 t1 t2 de1 de2 dk ad) =
    KCCoFun
        (rxKind r kt1)
        (rxKind r ks1)
        (rxKind r kt2)
        (rxKind r ks2)
        (rxWfKind (RSame r) wkb1)
        (rxWfKind (RSame r) wkb2)
        t1
        t2
        (rxCo r de1)
        (rxCo r de2)
        (rxKCo (RSame r) dk)
        ad
rxKCo r (KCAllDom d) = KCAllDom (rxRCo r d)

-- | Coercions in a relaxed context.
rxCo :: Relax g g' -> CoHas sig g co t1 t2 -> CoHas sig g' co t1 t2
rxCo r (CRefl h) = CRefl (rxKind r h)
rxCo r (CSym c) = CSym (rxCo r c)
rxCo r (CTrans c1 c2) = CTrans (rxCo r c1) (rxCo r c2)
rxCo r (CVar l) = case lookupRelax r l of
    RLSame l' -> CVar l'
rxCo r (CFamily l i ka sel) = CFamily l i (rxKArgs r ka) sel
rxCo r (CFamilyCong l ds ka kb) = CFamilyCong l (rxCoArgs r ds) (rxKArgs r ka) (rxKArgs r kb)
rxCo r (CCon cs k1 k2) = CCon (rxCoArgs r cs) (rxKind r k1) (rxKind r k2)
rxCo r (CApp d1 d2 k1 k2) = CApp (rxCo r d1) (rxCo r d2) (rxKind r k1) (rxKind r k2)
rxCo r (CCApp d0 k1 k2) = CCApp (rxCo r d0) (rxKind r k1) (rxKind r k2)
rxCo r (CAppL h1 h2 d) = CAppL (rxMatchHead r h1) (rxMatchHead r h2) (rxCo r d)
rxCo r (CAppR h1 h2 d) = CAppR (rxMatchHead r h1) (rxMatchHead r h2) (rxCo r d)
rxCo r (CPro cs k1 k2) = CPro (rxCoArgs r cs) (rxKind r k1) (rxKind r k2)
rxCo r (CStep st de dr) = case relaxRel r of
    Refl -> CStep st de dr
rxCo r (CNthCon c eq1 eq2 l1 l2) = CNthCon (rxCo r c) eq1 eq2 l1 l2
rxCo r (CNthPro c l1 l2) = CNthPro (rxCo r c) l1 l2
rxCo r (CCaseR di dr ds ks dl du) = case relaxRel r of
    Refl -> CCaseR (rxCo r di) (rxCo r dr) (rxCo r ds) (rxCoArgs r ks) dl du
rxCo r (CCase dr ds ks dl du) = case relaxRel r of
    Refl -> CCase (rxCo r dr) (rxCo r ds) (rxCoArgs r ks) dl du
rxCo r (CCall cs d1 d2) = case relaxRel r of
    Refl -> CCall (rxCoArgs r cs) d1 d2
rxCo r (CMultMul c1 c2) = CMultMul (rxCo r c1) (rxCo r c2)
rxCo r (CSelMult v1 v2 d) = CSelMult v1 v2 (rxCo r d)
rxCo r (CSelMultR v1 v2 d) = CSelMultR v1 v2 (rxRCo r d)
rxCo r (CArr km dpi d1 d2) = CArr (rxKind r km) (rxCo r dpi) (rxCo r d1) (rxCo r d2)
rxCo r (CAll km wk d) = CAll (rxKind r km) (rxWfKind r wk) (rxCo (RSame r) d)
rxCo r (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    CAllD
        skt
        (rxCo r dm)
        (rxKind r km1)
        (rxKind r km2)
        (rxKCo r dk)
        (rxWfKind r wk1)
        (rxWfKind r wk2)
        (rxKind (RSame r) kb1)
        (rxKind (RSame r) kb2)
        (rxCo (RSame r) db)
rxCo r (CExists d h1 h2) = CExists (rxCo r d) (rxKind r h1) (rxKind r h2)
rxCo r (CPi v kpi ka k1 k2 d) = CPi v (rxKind r kpi) (rxKind r ka) (rxKind (RSame r) k1) (rxKind (RSame r) k2) (rxCo (RSame r) d)
rxCo r (CPiD v dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) =
    CPiD v (rxCo r dpi) (rxKind r kpi1) (rxKind r kpi2) (rxCo r d1) (rxKind r ka1) (rxKind r ka2) (rxKind (RSame r) k1) (rxKind (RSame r) k2) (rxCo (RSame r) d2)
rxCo r (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad) =
    CCoArr
        (rxKind r kt1)
        (rxKind r ks1)
        (rxKind r kt2)
        (rxKind r ks2)
        (rxKind (RSame r) kb1)
        (rxKind (RSame r) kb2)
        (rxCo r d1)
        (rxCo r d2)
        (rxCo (RSame r) db)
        ad
rxCo r (CPiDom d) = CPiDom (rxCo r d)
rxCo r (CDom v1 v2 d) = CDom v1 v2 (rxCo r d)
rxCo r (CCod d) = CCod (rxCo r d)
rxCo r (CInst d darg kt1 kt2) = CInst (rxCo r d) (rxCo r darg) (rxKind r kt1) (rxKind r kt2)
rxCo r (CInstR d darg kt1 kt2) = CInstR (rxCo r d) (rxCo r darg) (rxKind r kt1) (rxKind r kt2)
rxCo r (CCoInst d d1 d2) = CCoInst (rxCo r d) (rxCo r d1) (rxCo r d2)
rxCo r (CGReflFun kt) = CGReflFun (rxKind r kt)
rxCo r (CGRefl kt d kc) = CGRefl (rxKind r kt) (rxCo r d) (rxKind r kc)
rxCo r (CFieldR d eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) = CFieldR (rxRCo r d) eqSp1 eqSp2 ld lc sl sa (rxSlotsOk r ok) eq1 eq2
rxCo r (CCoArrL d) = CCoArrL (rxRCo r d)
rxCo r (CCoArrR d) = CCoArrR (rxRCo r d)
rxCo r (CKindDom d) = CKindDom (rxKCo r d)
rxCo r (CLam kpi da ka1 ka2 db du1 fr1 du2 fr2) = case relaxRel r of
    Refl -> CLam (rxKind r kpi) (rxCo r da) (rxKind r ka1) (rxKind r ka2) (rxCo (RSame r) db) du1 fr1 du2 fr2
rxCo r (CLamR v kpi da ka1 ka2 db kr1 du1 kr2 du2) = case relaxRel r of
    Refl -> CLamR v (rxKind r kpi) (rxCo r da) (rxKind r ka1) (rxKind r ka2) (rxCo (RSame r) db) kr1 du1 kr2 du2
rxCo r (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) = case relaxRel r of
    Refl -> CTLam skt (rxKCo r dk) (rxWfKind r wk1) (rxWfKind r wk2) (rxCo (RSame r) db) kr1 du1 kr2 du2
rxCo r (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2) = case relaxRel r of
    Refl -> CCoLam (rxKind r kt1) (rxKind r ks1) (rxKind r kt2) (rxKind r ks2) (rxCo r d1) (rxCo r d2) (rxCo (RSame r) db) ad kr1 du1 kr2 du2
rxCo r (CFix da ka1 ka2 db du1 du2) = case relaxRel r of
    Refl -> CFix (rxCo r da) (rxKind r ka1) (rxKind r ka2) (rxCo (RSame r) db) du1 du2
rxCo r (CLet kpi da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2) = case relaxRel r of
    Refl -> CLet (rxKind r kpi) (rxCo r da) (rxKind r ka1) (rxKind r ka2) (rxCo r de) dv1 dv2 (rxCo (RSame r) db) du1 fr1 li1 du2 fr2 li2
rxCo r (CAbsurd dr kr1 kr2 d1 ap1 d2 ap2) = case relaxRel r of
    Refl -> CAbsurd (rxCo r dr) (rxKind r kr1) (rxKind r kr2) d1 ap1 d2 ap2
rxCo r (CSizeUp d) = CSizeUp (rxCo r d)
rxCo r (CSizeUpDom d) = CSizeUpDom (rxCo r d)
rxCo r (CSizeMax d1 d2) = CSizeMax (rxCo r d1) (rxCo r d2)
rxCo r (CSizeFin d) = CSizeFin (rxCo r d)
rxCo r (CSizeFinDom d) = CSizeFinDom (rxCo r d)
rxCo r (CSizeLt d1 d2) = CSizeLt (rxCo r d1) (rxCo r d2)
rxCo r (CSizeLe d1 d2) = CSizeLe (rxCo r d1) (rxCo r d2)
rxCo r (CSizeOrdLtL d) = CSizeOrdLtL (rxCo r d)
rxCo r (CSizeOrdLtR d) = CSizeOrdLtR (rxCo r d)
rxCo r (CSizeOrdLeL d) = CSizeOrdLeL (rxCo r d)
rxCo r (CSizeOrdLeR d) = CSizeOrdLeR (rxCo r d)
rxCo r (CSizeSub d1 d2) = CSizeSub (rxCo r d1) (rxCo r d2)
rxCo r (CSizeSubL d) = CSizeSubL (rxCo r d)
rxCo r (CSizeSubR d) = CSizeSubR (rxCo r d)
rxCo r (CDelayed d1 d2) = CDelayed (rxCo r d1) (rxCo r d2)
rxCo r (CDelayedSize d) = CDelayedSize (rxRCo r d)
rxCo r (CDelayedFn d) = CDelayedFn (rxRCo r d)
rxCo r (CSizeArr d1 d2) = CSizeArr (rxCo r d1) (rxCo r d2)
rxCo r (CSizeArrDom d) = CSizeArrDom (rxRCo r d)
rxCo r (CSizeArrCod d) = CSizeArrCod (rxCo r d)

-- | 'rxCo' on each coercion of a list.
rxCoArgs :: Relax g g' -> CoArgs sig g kos ts1 ts2 -> CoArgs sig g' kos ts1 ts2
rxCoArgs _ CoArgsNil = CoArgsNil
rxCoArgs r (CoArgsCons c cs) = CoArgsCons (rxCo r c) (rxCoArgs r cs)

-- | Representational coercions in a relaxed context.
rxRCo :: Relax g g' -> RCoHas sig g rco t1 t2 -> RCoHas sig g' rco t1 t2
rxRCo r (RCRefl h) = RCRefl (rxKind r h)
rxRCo r (RCSym d) = RCSym (rxRCo r d)
rxRCo r (RCTrans d1 d2) = RCTrans (rxRCo r d1) (rxRCo r d2)
rxRCo r (RCSub d) = RCSub (rxCo r d)
rxRCo r (RCCoArrRR d) = RCCoArrRR (rxRCo r d)
rxRCo r (RCCoArrLR d) = RCCoArrLR (rxRCo r d)
rxRCo r (RCVar l) = case lookupRelax r l of
    RLSame l' -> RCVar l'
rxRCo r (RCNew ld ka) = RCNew ld (rxKArgs r ka)
rxRCo r (RCArr km dpi d1 d2) = RCArr (rxKind r km) (rxCo r dpi) (rxRCo r d1) (rxRCo r d2)
rxRCo r (RCAll km wk d) = RCAll (rxKind r km) (rxWfKind r wk) (rxRCo (RSame r) d)
rxRCo r (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) =
    RCAllD
        skt
        (rxCo r dm)
        (rxKind r km1)
        (rxKind r km2)
        (rxKCo r dk)
        (rxWfKind r wk1)
        (rxWfKind r wk2)
        (rxKind (RSame r) kb1)
        (rxKind (RSame r) kb2)
        (rxRCo (RSame r) db)
rxRCo r (RCReplay trk seen orig cur kw tr) = RCReplay trk (rxWitness r seen) (rxTy r orig) (rxTy r cur) (rxKind r kw) (rxTrace r tr)
rxRCo r (RCPackKind v dp kt dc) = RCPackKind (rxValue r v) (rxTy r dp) (rxKind r kt) (rxRCo r dc)
rxRCo r (RCPackField v dp kt dc) = RCPackField (rxValue r v) (rxTy r dp) (rxKind r kt) (rxRCo r dc)
rxRCo r (RCExists d h1 h2) = RCExists (rxRCo r d) (rxKind r h1) (rxKind r h2)
rxRCo r (RCPi origin kpi ka k1 k2 d) = RCPi origin (rxKind r kpi) (rxKind r ka) (rxKind (RSame r) k1) (rxKind (RSame r) k2) (rxRCo (RSame r) d)
rxRCo r (RCPiD origin dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) =
    RCPiD origin (rxCo r dpi) (rxKind r kpi1) (rxKind r kpi2) (rxCo r d1) (rxKind r ka1) (rxKind r ka2) (rxKind (RSame r) k1) (rxKind (RSame r) k2) (rxRCo (RSame r) d2)
rxRCo r (RCCon rsig lr drs k1 k2) = RCCon rsig lr (rxRCoArgs r drs) (rxKind r k1) (rxKind r k2)
rxRCo r (RCApp dr dc k1 k2) = RCApp (rxRCo r dr) (rxCo r dc) (rxKind r k1) (rxKind r k2)
rxRCo r (RCFunDom v1 v2 d) = RCFunDom v1 v2 (rxRCo r d)
rxRCo r (RCFunInst v1 v2 d de) = RCFunInst v1 v2 (rxRCo r d) (rxTy r de)
rxRCo r (RCDom d) = RCDom (rxRCo r d)
rxRCo r (RCSoloField ka kb d) = RCSoloField (rxKind r ka) (rxKind r kb) (rxRCo r d)
rxRCo r (RCCod d) = RCCod (rxRCo r d)
rxRCo r (RCInst d kt) = RCInst (rxRCo r d) (rxKind r kt)
rxRCo r (RCInstK d kt) = RCInstK (rxRCo r d) (rxKind r kt)
rxRCo r (RCInstArr shk d kt) = RCInstArr shk (rxRCo r d) (rxKind r kt)
rxRCo r (RCPiDom d) = RCPiDom (rxRCo r d)
rxRCo r (RCInstR d de) = RCInstR (rxRCo r d) (rxTy r de)
rxRCo r (RCCoInst d dco) = RCCoInst (rxRCo r d) (rxCo r dco)
rxRCo r (RCCoInstR d dco) = RCCoInstR (rxRCo r d) (rxRCo r dco)
rxRCo r (RCField d eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) = RCField (rxRCo r d) eqSp1 eqSp2 ld lc sl sa (rxSlotsOk r ok) eq1 eq2
rxRCo r (RCSizeArr d1 d2) = RCSizeArr (rxCo r d1) (rxRCo r d2)
rxRCo r (RCSizeArrCod d) = RCSizeArrCod (rxRCo r d)

-- | 'rxRCo' on the arguments of 'RCoCon'.
rxRCoArgs :: Relax g g' -> RCoArgs sig g rargs rs ts1 ts2 -> RCoArgs sig g' rargs rs ts1 ts2
rxRCoArgs _ RCoArgsNil = RCoArgsNil
rxRCoArgs r (RCoArgsNom d rest) = RCoArgsNom (rxCo r d) (rxRCoArgs r rest)
rxRCoArgs r (RCoArgsRep d rest) = RCoArgsRep (rxRCo r d) (rxRCoArgs r rest)
rxRCoArgs r (RCoArgsPhant rest) = RCoArgsPhant (rxRCoArgs r rest)

-- | The arguments of a construction in a relaxed context.
rxSlotsOk :: Relax g g' -> SlotsOk sig g slots xs kos es env -> SlotsOk sig g' slots xs kos es env
rxSlotsOk _ SlotsNil = SlotsNil
rxSlotsOk r (SlotsEx kx rest) = SlotsEx (rxKind r kx) (rxSlotsOk r rest)
rxSlotsOk r (SlotsEq dk rest) = SlotsEq (rxCo r dk) (rxSlotsOk r rest)
rxSlotsOk r (SlotsEqR dk rest) = SlotsEqR (rxRCo r dk) (rxSlotsOk r rest)
rxSlotsOk r (SlotsField de rest) = SlotsField (rxTy r de) (rxSlotsOk r rest)
rxSlotsOk r (SlotsPrim de rest) = SlotsPrim (rxTy r de) (rxSlotsOk r rest)
rxSlotsOk r (SlotsSizeOrd dev rest) = SlotsSizeOrd (rxSizeOrd r dev) (rxSlotsOk r rest)

-- | Sub-multiplicity coercions in a relaxed context.
rxSubMult :: Relax g g' -> SubMultHas sig g sc t1 t2 -> SubMultHas sig g' sc t1 t2
rxSubMult _ SMRefl = SMRefl
rxSubMult r (SMOne km kw ka kb) = SMOne (rxKind r km) (rxKind r kw) (rxKind r ka) (rxRuntime r kb)
rxSubMult r (SMArr km kpi ka1 ka2 kb1 kb2 sc1 sc2) =
    SMArr (rxKind r km) (rxKind r kpi) (rxKind r ka1) (rxKind r ka2) (rxRuntime r kb1) (rxRuntime r kb2) (rxSubMult r sc1) (rxSubMult r sc2)
rxSubMult r (SMAll km wk kb1 kb2 sc) =
    SMAll (rxKind r km) (rxWfKind r wk) (rxKind (RSame r) kb1) (rxKind (RSame r) kb2) (rxSubMult (RSame r) sc)
rxSubMult r (SMPi c1 c2 kpi ka kb1 kb2 sc) =
    SMPi c1 c2 (rxKind r kpi) (rxKind r ka) (rxKind (RSame r) kb1) (rxKind (RSame r) kb2) (rxSubMult (RSame r) sc)
rxSubMult r (SMTrans d1 d2) = SMTrans (rxSubMult r d1) (rxSubMult r d2)

-- | Size-ordering evidence in a relaxed context.
rxSizeOrd :: Relax g g' -> SizeOrdHas sig g ev p -> SizeOrdHas sig g' ev p
rxSizeOrd r (SO_Var l) = case lookupRelax r l of
    RLSame l' -> SO_Var l'
rxSizeOrd r (SO_CastLt dev c1 c2 k1 k2) = SO_CastLt (rxSizeOrd r dev) (rxCo r c1) (rxCo r c2) (rxKind r k1) (rxKind r k2)
rxSizeOrd r (SO_CastLe dev c1 c2 k1 k2) = SO_CastLe (rxSizeOrd r dev) (rxCo r c1) (rxCo r c2) (rxKind r k1) (rxKind r k2)
rxSizeOrd r (SO_ReflLe ki) = SO_ReflLe (rxKind r ki)
rxSizeOrd r (SO_ZeroLe ki) = SO_ZeroLe (rxKind r ki)
rxSizeOrd r (SO_UpLt ki) = SO_UpLt (rxKind r ki)
rxSizeOrd r (SO_TransLe d1 d2) = SO_TransLe (rxSizeOrd r d1) (rxSizeOrd r d2)
rxSizeOrd r (SO_TransLt d1 d2) = SO_TransLt (rxSizeOrd r d1) (rxSizeOrd r d2)
rxSizeOrd r (SO_TransLtLe d1 d2) = SO_TransLtLe (rxSizeOrd r d1) (rxSizeOrd r d2)
rxSizeOrd r (SO_TransLeLt d1 d2) = SO_TransLeLt (rxSizeOrd r d1) (rxSizeOrd r d2)
rxSizeOrd r (SO_LtToLe d) = SO_LtToLe (rxSizeOrd r d)
rxSizeOrd r (SO_UpMonoLe d) = SO_UpMonoLe (rxSizeOrd r d)
rxSizeOrd r (SO_UpMonoLt d) = SO_UpMonoLt (rxSizeOrd r d)
rxSizeOrd r (SO_LtUp d) = SO_LtUp (rxSizeOrd r d)
rxSizeOrd r (SO_UpLe d) = SO_UpLe (rxSizeOrd r d)
rxSizeOrd r (SO_MaxL ki kj) = SO_MaxL (rxKind r ki) (rxKind r kj)
rxSizeOrd r (SO_MaxR ki kj) = SO_MaxR (rxKind r ki) (rxKind r kj)
rxSizeOrd r (SO_MaxLubLe d1 d2) = SO_MaxLubLe (rxSizeOrd r d1) (rxSizeOrd r d2)
rxSizeOrd r (SO_MaxLubLt d1 d2) = SO_MaxLubLt (rxSizeOrd r d1) (rxSizeOrd r d2)
rxSizeOrd r (SO_FinInf ki) = SO_FinInf (rxKind r ki)
rxSizeOrd r (SO_LeInf kx) = SO_LeInf (rxKind r kx)
rxSizeOrd r (SO_ExtZeroLe kx) = SO_ExtZeroLe (rxKind r kx)
rxSizeOrd r (SO_FinMonoLe d) = SO_FinMonoLe (rxSizeOrd r d)
rxSizeOrd r (SO_FinUnpackLe d) = SO_FinUnpackLe (rxSizeOrd r d)
rxSizeOrd r (SO_FinLt d) = SO_FinLt (rxSizeOrd r d)
rxSizeOrd r (SO_FinUnpackLt d) = SO_FinUnpackLt (rxSizeOrd r d)
rxSizeOrd r (SO_ExtLtToLe d) = SO_ExtLtToLe (rxSizeOrd r d)
rxSizeOrd r (SO_ExtUpLe d) = SO_ExtUpLe (rxSizeOrd r d)
rxSizeOrd r (SO_ExtLtToUpLe d) = SO_ExtLtToUpLe (rxSizeOrd r d)
rxSizeOrd r (SO_ExtMaxLubLe d1 d2) = SO_ExtMaxLubLe (rxSizeOrd r d1) (rxSizeOrd r d2)

-- | Size-subtyping evidence in a relaxed context.
rxSizeSub :: Relax g g' -> SizeSubHas sig g sc a b -> SizeSubHas sig g' sc a b
rxSizeSub r (SSubVarEv l) = case lookupRelax r l of
    RLSame l' -> SSubVarEv l'
rxSizeSub r (SSubCast dsc dco ka1 ka2 kb2) = SSubCast (rxSizeSub r dsc) (rxCo r dco) (rxKind r ka1) (rxKind r ka2) (rxKind r kb2)
rxSizeSub r (SSubRefl ka) = SSubRefl (rxKind r ka)
rxSizeSub r (SSubTrans d1 d2) = SSubTrans (rxSizeSub r d1) (rxSizeSub r d2)
rxSizeSub r (SSubFun km kpi ka1 ka2 kb1 kb2 d1 d2) =
    SSubFun (rxKind r km) (rxKind r kpi) (rxKind r ka1) (rxKind r ka2) (rxKind r kb1) (rxKind r kb2) (rxSizeSub r d1) (rxSizeSub r d2)
rxSizeSub r (SSubDelay ki kk kf kh dle dpw) =
    SSubDelay (rxKind r ki) (rxKind r kk) (rxKind r kf) (rxKind r kh) (rxSizeOrd r dle) (rxSizeSub (RSame (RSame r)) dpw)

-- | Typing in a relaxed context.
rxTy :: Relax g g' -> HasType sig g e a -> HasType sig g' e a
rxTy _ TyMatch = TyMatch
rxTy _ TyMultOne = TyMultOne
rxTy _ TyMultMany = TyMultMany
rxTy r (TyMultMul dp dq) = TyMultMul (rxTy r dp) (rxTy r dq)
rxTy _ TySize0 = TySize0
rxTy r (TySizeUp di) = TySizeUp (rxTy r di)
rxTy r (TySizeMax di dj) = TySizeMax (rxTy r di) (rxTy r dj)
rxTy r (TySizeFin di) = TySizeFin (rxTy r di)
rxTy _ TySizeInfty = TySizeInfty
rxTy r (TyVar l) = case lookupRelax r l of
    RLSame l' -> TyVar l'
rxTy r (TyVarR l) = case lookupRelax r l of
    RLSame l' -> TyVarR l'
rxTy r (TyVarTR l) = case lookupRelax r l of
    RLSame l' -> TyVarTR l'
rxTy _ TyLit = TyLit
rxTy r (TyLam kpi ka de fr) = TyLam (rxKind r kpi) (rxKind r ka) (rxTy (RSame r) de) fr
rxTy r (TyLamR kpi ka kb de) = TyLamR (rxKind r kpi) (rxKind r ka) (rxKind (RSame r) kb) (rxTy (RSame r) de)
rxTy r (TyApp df de) = TyApp (rxTy r df) (rxTy r de)
rxTy r (TyAppR df de) = TyAppR (rxTy r df) (rxTy r de)
rxTy r (TyTLam wk kb de) = TyTLam (rxWfKind r wk) (rxKind (RSame r) kb) (rxTy (RSame r) de)
rxTy r (TyTApp de kt) = TyTApp (rxTy r de) (rxKind r kt)
rxTy r (TyCoLam k1 k2 kb de) = TyCoLam (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb) (rxTy (RSame r) de)
rxTy r (TyCoLamR k1 k2 kb de) = TyCoLamR (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb) (rxTy (RSame r) de)
rxTy r (TyPack ks kw de) = TyPack (rxKind r ks) (rxKind r kw) (rxTy r de)
rxTy rel (TyUnpack kpi trk k p b) = TyUnpack (rxKind rel kpi) trk (rxKind rel k) (rxTy rel p) (rxTy (RSame (RSame rel)) b)
rxTy rel (TyPrivateField trk k orig cur tr) = TyPrivateField trk (rxKind rel k) (rxTy rel orig) (rxTy rel cur) (rxTrace rel tr)
rxTy rel (TyObservedField obs q z tr) = TyObservedField (rxWitness rel obs) (rxTy rel q) (rxTy rel z) (rxTrace rel tr)
rxTy rel (TyObservedCase d ts ks p q tr l ka kr da) = TyObservedCase d ts (rxKind rel ks) (rxTy rel p) (rxTy rel q) (rxTrace rel tr) l (rxKArgs (RSame rel) ka) (rxRuntime rel kr) (rxAlts (RSame (RSame rel)) da)
rxTy rel (TyUnpackNested d ts k p l ka kr arms) = TyUnpackNested d ts (rxKind rel k) (rxTy rel p) l (rxKArgs (RSame (RSame rel)) ka) (rxRuntime rel kr) (rxAlts (RSame (RSame rel)) arms)
rxTy rel (TyUnpackCase d ts k p l ka kr arms) = TyUnpackCase d ts (rxKind rel k) (rxTy rel p) l (rxKArgs (RSame rel) ka) (rxRuntime rel kr) (rxAlts (RSame rel) arms)
rxTy rx (TyUnpackPack kpi r dp db) = TyUnpackPack (rxKind rx kpi) r (rxTy rx dp) (rxTy (RSame (RSame rx)) db)
rxTy r (TyCoApp df dco) = TyCoApp (rxTy r df) (rxCo r dco)
rxTy r (TyCoAppR df dco) = TyCoAppR (rxTy r df) (rxRCo r dco)
rxTy r (TyCastPrim de d) = TyCastPrim (rxTy r de) (rxCo r d)
rxTy r (TyCast de c kt) = TyCast (rxTy r de) (rxCo r c) (rxKind r kt)
rxTy r (TyCastSolo de d kf) = TyCastSolo (rxTy r de) (rxCo r d) (rxKind r kf)
rxTy r (TyCastRSolo de d kf) = TyCastRSolo (rxTy r de) (rxRCo r d) (rxKind r kf)
rxTy r (TyCastRPrim de d) = TyCastRPrim (rxTy r de) (rxRCo r d)
rxTy r (TyCastR de d kt) = TyCastR (rxTy r de) (rxRCo r d) (rxKind r kt)
rxTy r (TySubMult de sc) = TySubMult (rxTy r de) (rxSubMult r sc)
rxTy r (TyCon ld lc kts slotsOk) = TyCon ld lc (rxKArgs r kts) (rxSlotsOk r slotsOk)
rxTy r (TyCaseMatch de kr dm du) = TyCaseMatch (rxTy r de) (rxRuntime r kr) (rxTy r dm) (rxTy r du)
rxTy r (TySolo ka de) = TySolo (rxKind r ka) (rxTy r de)
rxTy r (TyCaseSolo mult de da kr) = TyCaseSolo mult (rxTy r de) (rxTy r da) (rxKind r kr)
rxTy r (TyIntAdd da db) = TyIntAdd (rxTy r da) (rxTy r db)
rxTy r (TyCaseLit de result valid ds df) = TyCaseLit (rxTy r de) (rxRuntime r result) valid (rxLitBranches (RSame r) ds) (rxTy (RSame r) df)
rxTy r (TyCase kq de ld kts kr alts) = TyCase (rxKind r kq) (rxTy r de) ld (rxKArgs r kts) (rxRuntime r kr) (rxAlts r alts)
rxTy r (TyCaseR kq de ki co ld kts kr alts) = TyCaseR (rxKind r kq) (rxTy r de) (rxKind r ki) (rxCo r co) ld (rxKArgs r kts) (rxKind r kr) (rxAltsR r alts)
rxTy r (TyLet kpi ka de db fr li) = TyLet (rxKind r kpi) (rxKind r ka) (rxTy r de) (rxTy (RSame r) db) fr li
rxTy r (TyFix ka de) = TyFix (rxKind r ka) (rxTy (RSame r) de)
rxTy r (TyAbsurd c ap kr) = TyAbsurd (rxCo r c) ap (rxKind r kr)
rxTy r (TySizeOrdLam isop kp ir kr de) = TySizeOrdLam isop (rxKind r kp) ir (rxKind r kr) (rxTy (RSame r) de)
rxTy r (TySizeSubLam ka kb ir kr de) = TySizeSubLam (rxKind r ka) (rxKind r kb) ir (rxKind r kr) (rxTy (RSame r) de)
rxTy r (TySizeOrdApp df dev) = TySizeOrdApp (rxTy r df) (rxSizeOrd r dev)
rxTy r (TySizeSubApp df dsc) = TySizeSubApp (rxTy r df) (rxSizeSub r dsc)
rxTy r (TyDelay ki kf dg) = TyDelay (rxKind r ki) (rxKind r kf) (rxTy r dg)
rxTy r (TyForce dd kj dev) = TyForce (rxTy r dd) (rxKind r kj) (rxSizeOrd r dev)
rxTy r (TyCoerceSize de dsc) = TyCoerceSize (rxTy r de) (rxSizeSub r dsc)

-- | 'rxTy' on the alternatives of an ordinary match.
rxAlts :: Relax g g' -> AltsOk sig g q alts cs ts res -> AltsOk sig g' q alts cs ts res
rxAlts _ AltsNil = AltsNil
rxAlts r (AltsCons sm dx dxs) = AltsCons sm (rxTy r dx) (rxAlts r dxs)

-- | 'rxTy' on the alternatives of a retained match.
rxAltsR :: Relax g g' -> AltsROk sig g q alts cs ts i d j res -> AltsROk sig g' q alts cs ts i d j res
rxAltsR _ AltsRNil = AltsRNil
rxAltsR r (AltsRCons fo fm dx dxs) = AltsRCons fo fm (rxTy r dx) (rxAltsR r dxs)

-- | Relax the context in a runtime result type.
rxRuntime :: Relax g g' -> RuntimeType sig g t -> RuntimeType sig g' t
rxRuntime r (LiftedResult d) = LiftedResult (rxKind r d)
rxRuntime r (SoloResult ka) = SoloResult (rxKind r ka)
rxRuntime _ PrimitiveResult = PrimitiveResult

-- | Relax the context for each literal branch.
rxLitBranches :: Relax g g' -> LitBranches sig g ks es t -> LitBranches sig g' ks es t
rxLitBranches _ LBNil = LBNil
rxLitBranches r (LBCons de ds) = LBCons (rxTy r de) (rxLitBranches r ds)

-- | Values in a relaxed context.
rxValue :: Relax g g' -> Value sig g e -> Value sig g' e
rxValue _ VLam = VLam
rxValue _ VLamR = VLamR
rxValue _ VTLam = VTLam
rxValue _ VCoLam = VCoLam
rxValue _ VCoLamR = VCoLamR
rxValue _ VSizeOrdLam = VSizeOrdLam
rxValue _ VSizeSubLam = VSizeSubLam
rxValue _ VDelay = VDelay
rxValue r (VCoerceSize eq v) = VCoerceSize eq (rxValue r v)
rxValue _ VSolo = VSolo
rxValue _ VLit = VLit
rxValue _ (VCon ready) = VCon ready
rxValue _ VMatch = VMatch
rxValue _ VMultOne = VMultOne
rxValue _ VMultMany = VMultMany
rxValue _ VMultMul = VMultMul
rxValue _ VSize0 = VSize0
rxValue _ VSizeUp = VSizeUp
rxValue _ VSizeMax = VSizeMax
rxValue _ VSizeFin = VSizeFin
rxValue _ VSizeInfty = VSizeInfty
rxValue r (VPack v) = VPack (rxValue r v)
rxValue r (VSubMult eq v) = VSubMult eq (rxValue r v)
rxValue r (VCastR cv) = VCastR (rxCastRVal r cv)

-- | Delayed values in a relaxed context.
rxDelayValue :: Relax g g' -> DelayValue sig g e -> DelayValue sig g' e
rxDelayValue _ DVDelay = DVDelay
rxDelayValue r (DVCoerceDelay v) = DVCoerceDelay (rxValue r v)

-- | Representational-cast values in a relaxed context.
rxCastRVal :: Relax g g' -> CastRValue sig g v rco -> CastRValue sig g' v rco
rxCastRVal _ (CRVLam lv) = CRVLam lv
rxCastRVal _ CRVMatch = CRVMatch
rxCastRVal _ CRVMultOne = CRVMultOne
rxCastRVal _ CRVMultMany = CRVMultMany
rxCastRVal _ CRVMultMul = CRVMultMul
rxCastRVal _ CRVSize0 = CRVSize0
rxCastRVal _ CRVSizeUp = CRVSizeUp
rxCastRVal _ CRVSizeMax = CRVSizeMax
rxCastRVal _ CRVSizeFin = CRVSizeFin
rxCastRVal _ CRVSizeInfty = CRVSizeInfty
rxCastRVal _ CRVSolo = CRVSolo
rxCastRVal _ CRVLit = CRVLit
rxCastRVal r (CRVPack v) = CRVPack (rxValue r v)
rxCastRVal r (CRVSubMult eq v) = CRVSubMult eq (rxValue r v)
rxCastRVal _ CRVDelay = CRVDelay
rxCastRVal r (CRVCoerceSize eq v) = CRVCoerceSize eq (rxValue r v)
rxCastRVal r (CRVNew ready neq d eq) = CRVNew ready neq (rxRCo r d) eq
rxCastRVal r (CRVCast ready d eq) = CRVCast ready (rxRCo r d) eq

-- | Package witness observations in a relaxed context.
rxWitness :: Relax g g' -> PackedWitness sig g p schema w -> PackedWitness sig g' p schema w
rxWitness r (BareWitness v) = BareWitness (rxValue r v)
rxWitness r (CastWitness v tags) = CastWitness (rxValue r v) tags

-- | Primitive field steps in a relaxed context.
rxPrimField :: Relax g g' -> PrimFieldReduction sig g e e' -> PrimFieldReduction sig g' e e'
rxPrimField r (FieldReduces st) = FieldReduces (rxStep r st)
rxPrimField r (FieldDropsCast d) = FieldDropsCast (rxRCo r d)

-- | Strict-field reduction in a relaxed context.
rxFieldStep :: Relax g g' -> FieldStep ELit (PrimFieldReduction sig g) ord es fs -> FieldStep ELit (PrimFieldReduction sig g') ord es fs
rxFieldStep r (FieldHere st) = FieldHere (rxPrimField r st)
rxFieldStep r (FieldPastPrim st) = FieldPastPrim (rxFieldStep r st)
rxFieldStep r (FieldPastLazy t st) = FieldPastLazy t (rxFieldStep r st)
rxFieldStep r (FieldPastErased t st) = FieldPastErased t (rxFieldStep r st)

-- | Steps in a relaxed context.
rxStep :: Relax g g' -> Step sig g e e' -> Step sig g' e e'
rxStep r (SConField s) = SConField (rxFieldStep r s)
rxStep _ SBeta = SBeta
rxStep _ SBetaR = SBetaR
rxStep _ STBeta = STBeta
rxStep _ SCoBeta = SCoBeta
rxStep _ SCoBetaR = SCoBetaR
rxStep r (SAppL st) = SAppL (rxStep r st)
rxStep r (STAppL st) = STAppL (rxStep r st)
rxStep r (SCoAppL st) = SCoAppL (rxStep r st)
rxStep r (SCoAppLR st) = SCoAppLR (rxStep r st)
rxStep _ (SUnpack trk) = SUnpack trk
rxStep r (SSuspendScrut st) = SSuspendScrut (rxStep r st)
rxStep r (SSuspendPack trk v) = SSuspendPack trk (rxValue r v)
rxStep r (SSuspendCast trk v tags) = SSuspendCast trk (rxValue r v) tags
rxStep r (SObservedScrut st) = SObservedScrut (rxStep r st)
rxStep r (SObservedPack v) = SObservedPack (rxValue r v)
rxStep r (SObservedCast v tags) = SObservedCast (rxValue r v) tags
rxStep r (SObservedFieldScrut st) = SObservedFieldScrut (rxStep r st)
rxStep r (SObservedFieldPack v) = SObservedFieldPack (rxValue r v)
rxStep r (SObservedFieldCast v tags) = SObservedFieldCast (rxValue r v) tags
rxStep r (SNestedScrut st) = SNestedScrut (rxStep r st)
rxStep r (SNestedPack v) = SNestedPack (rxValue r v)
rxStep r (SNestedCast v tags) = SNestedCast (rxValue r v) tags
rxStep r (SOpenCaseScrut st) = SOpenCaseScrut (rxStep r st)
rxStep r (SOpenCasePack v) = SOpenCasePack (rxValue r v)
rxStep r (SOpenCaseCast v tags) = SOpenCaseCast (rxValue r v) tags
rxStep _ SUnpackPack = SUnpackPack
rxStep r (SPackCong st) = SPackCong (rxStep r st)
rxStep _ SSubMultRefl = SSubMultRefl
rxStep _ SSubMultTrans = SSubMultTrans
rxStep r (SSubMultCong eq st) = SSubMultCong eq (rxStep r st)
rxStep r (SSubMultAppOne v) = SSubMultAppOne (rxValue r v)
rxStep r (SSubMultAppArr v) = SSubMultAppArr (rxValue r v)
rxStep r (SSubMultTApp v) = SSubMultTApp (rxValue r v)
rxStep r (SSubMultAppPi v) = SSubMultAppPi (rxValue r v)
rxStep r (SCastCong eq st) = SCastCong eq (rxStep r st)
rxStep _ (SCastLam lv) = SCastLam lv
rxStep _ SCastMatch = SCastMatch
rxStep _ SCastMultOne = SCastMultOne
rxStep _ SCastMultMany = SCastMultMany
rxStep _ SCastMultMul = SCastMultMul
rxStep _ SCastSize0 = SCastSize0
rxStep _ SCastSizeUp = SCastSizeUp
rxStep _ SCastSizeMax = SCastSizeMax
rxStep _ SCastSizeFin = SCastSizeFin
rxStep _ SCastSizeInfty = SCastSizeInfty
rxStep _ SCastLit = SCastLit
rxStep r (SCastPack v) = SCastPack (rxValue r v)
rxStep r (SCastSubMult eq v) = SCastSubMult eq (rxValue r v)
rxStep _ SCastDelay = SCastDelay
rxStep r (SCastCoerceSize eq v) = SCastCoerceSize eq (rxValue r v)
rxStep r (SCastCon ready d eq) = SCastCon ready (rxCo r d) eq
rxStep _ SCastTrans = SCastTrans
rxStep _ SCastNomR = SCastNomR
rxStep r (SPush ld lc ready d eq) = SPush ld lc ready (rxCo r d) eq
rxStep r (SCastRCong eq st) = SCastRCong eq (rxStep r st)
rxStep _ SCastRNom = SCastRNom
rxStep _ SCastRTrans = SCastRTrans
rxStep r (SPushRCon ready d eq) = SPushRCon ready (rxRCo r d) eq
rxStep _ SPushRApp = SPushRApp
rxStep _ SPushRAppR = SPushRAppR
rxStep r (SPushRAppSM fsm v) = SPushRAppSM fsm (rxValue r v)
rxStep r (SPushRAppCS v) = SPushRAppCS (rxValue r v)
rxStep r (SPushRTApp d) = SPushRTApp (rxRCo r d)
rxStep r (SPushRTAppK d) = SPushRTAppK (rxRCo r d)
rxStep r (SPushRTAppArr shk d) = SPushRTAppArr shk (rxRCo r d)
rxStep r (SPushRTAppSM v d) = SPushRTAppSM (rxValue r v) (rxRCo r d)
rxStep r (SPushRTAppKSM v d) = SPushRTAppKSM (rxValue r v) (rxRCo r d)
rxStep r (SPushRTAppArrSM v shk d) = SPushRTAppArrSM (rxValue r v) shk (rxRCo r d)
rxStep _ SPushRCoApp = SPushRCoApp
rxStep _ SPushRCoAppR = SPushRCoAppR
rxStep _ (SCase ready l) = SCase ready l
rxStep r (SCaseMatchScrut st) = SCaseMatchScrut (rxStep r st)
rxStep _ SCaseMatchM = SCaseMatchM
rxStep _ SCaseMatchU = SCaseMatchU
rxStep _ SCaseMatchCastM = SCaseMatchCastM
rxStep _ SCaseMatchCastU = SCaseMatchCastU
rxStep r (SCaseSoloScrut s) = SCaseSoloScrut (rxStep r s)
rxStep _ SCaseSolo = SCaseSolo
rxStep r (SCaseSoloCast d) = SCaseSoloCast (rxRCo r d)
rxStep _ SCastSolo = SCastSolo
rxStep r (SIntAddLeft s) = SIntAddLeft (rxPrimField r s)
rxStep r (SIntAddRight s) = SIntAddRight (rxPrimField r s)
rxStep _ SIntAddValues = SIntAddValues
rxStep r (SCaseLitScrut st) = SCaseLitScrut (rxStep r st)
rxStep _ SLitCase = SLitCase
rxStep r (SLitCaseCast d) = SLitCaseCast (rxRCo r d)
rxStep r (SCaseScrut st) = SCaseScrut (rxStep r st)
rxStep _ (SCaseR ready l) = SCaseR ready l
rxStep r (SCaseRScrut st) = SCaseRScrut (rxStep r st)
rxStep _ SLet = SLet
rxStep _ SFix = SFix
rxStep _ SSizeOrdBeta = SSizeOrdBeta
rxStep _ SSizeSubBeta = SSizeSubBeta
rxStep r (SSizeOrdAppL st) = SSizeOrdAppL (rxStep r st)
rxStep r (SSizeSubAppL st) = SSizeSubAppL (rxStep r st)
rxStep r (SForceCong st) = SForceCong (rxStep r st)
rxStep _ SForceBeta = SForceBeta
rxStep r (SForceSubDelay v) = SForceSubDelay (rxValue r v)
rxStep _ SCoerceSizeRefl = SCoerceSizeRefl
rxStep _ SCoerceSizeTrans = SCoerceSizeTrans
rxStep _ SCoerceSizeCast = SCoerceSizeCast
rxStep r (SCoerceSizeCong eq st) = SCoerceSizeCong eq (rxStep r st)
rxStep r (SCoerceSizeAppFun v) = SCoerceSizeAppFun (rxValue r v)
rxStep r (SPushRSizeOrdAppLt d) = SPushRSizeOrdAppLt (rxRCo r d)
rxStep r (SPushRSizeOrdAppLe d) = SPushRSizeOrdAppLe (rxRCo r d)
rxStep r (SPushRSizeSubApp d) = SPushRSizeSubApp (rxRCo r d)
rxStep r (SPushRForce dv d) = SPushRForce (rxDelayValue r dv) (rxRCo r d)

-- | Multi-step traces in a relaxed context.
rxTrace :: Relax g g' -> StepsTo sig g p q -> StepsTo sig g' p q
rxTrace _ StarRefl = StarRefl
rxTrace r (StarStep st rest) = StarStep (rxStep r st) (rxTrace r rest)
