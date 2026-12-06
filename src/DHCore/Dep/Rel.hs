{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Relevance weakening: a derivation in a context holds in the context with
type variables of index kinds in their relevant form ('relCtx'). See Note
[Relevance in types] in "DHCore.Dep.Typing".
-}
module DHCore.Dep.Rel (
    relWk (..),
    relWkKind (..),
    relWkKArgs (..),
    relWkCo (..),
    relWkRCo (..),
    rxTy (..),
    rxKind (..),
    rxKArgs (..),
    rxRCo (..),
) where

import DHCore.Dep.Context (Relax (..), RelaxLookup (..), lookupRelax, relaxAll, relaxRel)
import DHCore.Dep.Typing
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A typing derivation holds in @Rel(Γ)@.
relWk :: foreach (g :: List Entry) -> HasType sig g e a -> HasType sig (relCtx g) e a
relWk g d = rxTy (relaxAll g) d

-- | A kinding derivation holds in @Rel(Γ)@.
relWkKind :: foreach (g :: List Entry) -> HasKind sig g t k -> HasKind sig (relCtx g) t k
relWkKind g d = rxKind (relaxAll g) d

-- | Datatype argument kinding holds in @Rel(Γ)@.
relWkKArgs :: foreach (g :: List Entry) -> KArgs sig g ts ks env -> KArgs sig (relCtx g) ts ks env
relWkKArgs g d = rxKArgs (relaxAll g) d

-- | A coercion derivation holds in @Rel(Γ)@.
relWkCo :: foreach (g :: List Entry) -> CoHas sig g co t1 t2 -> CoHas sig (relCtx g) co t1 t2
relWkCo g d = rxCo (relaxAll g) d

-- | A representational coercion derivation holds in @Rel(Γ)@.
relWkRCo :: foreach (g :: List Entry) -> RCoHas sig g rco t1 t2 -> RCoHas sig (relCtx g) rco t1 t2
relWkRCo g d = rxRCo (relaxAll g) d

-- | Kind well-formedness in a relaxed context.
rxWfKind :: Relax g g' -> WfKind sig g k -> WfKind sig g' k
rxWfKind _ WfKType = WfKType
rxWfKind _ WfKPrimIndex = WfKPrimIndex
rxWfKind r (WfKTy ka) = WfKTy (rxKind r ka)
rxWfKind r (WfKFun km wk1 wk2 trk) = WfKFun (rxKind r km) (rxWfKind r wk1) (rxWfKind (RSame r) wk2) trk

-- | Kinding in a relaxed context.
rxKind :: Relax g g' -> HasKind sig g t k -> HasKind sig g' t k
rxKind _ KMatchability = KMatchability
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
rxKind r (KArrPrim km ka) = KArrPrim (rxKind r km) (rxKind r ka)
rxKind r (KArr km ka kb) = KArr (rxKind r km) (rxKind r ka) (rxKind r kb)
rxKind r (KAll km wk kb) = KAll (rxKind r km) (rxWfKind r wk) (rxKind (RSame r) kb)
rxKind r (KExists wk kb) = KExists (rxWfKind r wk) (rxKind (RSame r) kb)
rxKind r (KPi canonical ka kb) = KPi canonical (rxKind r ka) (rxKind (RSame r) kb)
rxKind r (KCoArr k1 k2 kb) = KCoArr (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb)
rxKind r (KCoArrR k1 k2 kb) = KCoArrR (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb)
rxKind r (KHidden trk dp) = case relaxRel r of Refl -> KHidden trk dp
rxKind r (KFamily l ka) = KFamily l (rxKArgs r ka)
rxKind _ (KCon ld) = KCon ld
rxKind r (KApp hf ha trk) = KApp (rxKind r hf) (rxKind r ha) trk
rxKind r (KCast ht hr) = KCast (rxKind r ht) (rxRCo r hr)
rxKind r (KPro ld kts lc fo kfs) = KPro ld (rxKArgs r kts) lc fo (rxKFields r kfs)
rxKind r (KTm de eq) = case relaxRel r of
    Refl -> KTm de eq

-- | 'rxKind' on the arguments of a datatype.
rxKArgs :: Relax g g' -> KArgs sig g ts ks env -> KArgs sig g' ts ks env
rxKArgs _ KArgsNil = KArgsNil
rxKArgs r (KArgsCons k ks) = KArgsCons (rxKind r k) (rxKArgs r ks)

-- | 'rxKind' on the index terms of a promoted constructor.
rxKFields :: Relax g g' -> KFields sig g ts fs -> KFields sig g' ts fs
rxKFields _ KFieldsNil = KFieldsNil
rxKFields r (KFieldsCons k ks) = KFieldsCons (rxKind r k) (rxKFields r ks)

-- | Context relaxation preserves nominal head matchability.
rxMatchHead :: Relax g g' -> MatchHead sig g f -> MatchHead sig g' f
rxMatchHead _ (MHRigid h) = MHRigid h
rxMatchHead r (MHTyped hk) = MHTyped (rxKind r hk)

-- | Coercions in a relaxed context.
rxCo :: Relax g g' -> CoHas sig g co t1 t2 -> CoHas sig g' co t1 t2
rxCo _ CRefl = CRefl
rxCo r (CSym c) = CSym (rxCo r c)
rxCo r (CTrans c1 c2) = CTrans (rxCo r c1) (rxCo r c2)
rxCo r (CVar l) = case lookupRelax r l of
    RLSame l' -> CVar l'
rxCo r (CFamily l i ka sel) = CFamily l i (rxKArgs r ka) sel
rxCo r (CFamilyCong l ds ka kb) = CFamilyCong l (rxCoArgs r ds) (rxKArgs r ka) (rxKArgs r kb)
rxCo r (CCon cs) = CCon (rxCoArgs r cs)
rxCo r (CApp d1 d2 k1 k2) = CApp (rxCo r d1) (rxCo r d2) (rxKind r k1) (rxKind r k2)
rxCo r (CAppL h1 h2 d) = CAppL (rxMatchHead r h1) (rxMatchHead r h2) (rxCo r d)
rxCo r (CAppR h1 h2 d) = CAppR (rxMatchHead r h1) (rxMatchHead r h2) (rxCo r d)
rxCo r (CPro cs) = CPro (rxCoArgs r cs)
rxCo r (CStep st de) = case relaxRel r of
    Refl -> CStep st de
rxCo r (CNthCon c eq1 eq2 l1 l2) = CNthCon (rxCo r c) eq1 eq2 l1 l2
rxCo r (CNthPro c l1 l2) = CNthPro (rxCo r c) l1 l2
rxCo r (CField c eqSp1 eqSp2 ld lc sa ok eq1 eq2) = CField (rxCo r c) eqSp1 eqSp2 ld lc sa (rxSlotsOk r ok) eq1 eq2
rxCo r (CCaseR di dr ds ks dl du) = case relaxRel r of
    Refl -> CCaseR (rxCo r di) (rxCo r dr) (rxCo r ds) (rxCoArgs r ks) dl du
rxCo r (CCase dr ds ks dl du) = case relaxRel r of
    Refl -> CCase (rxCo r dr) (rxCo r ds) (rxCoArgs r ks) dl du
rxCo r (CCall cs) = CCall (rxCoArgs r cs)
rxCo r (CArr km d1 d2) = CArr (rxKind r km) (rxCo r d1) (rxCo r d2)
rxCo r (CAllFunBody df kl kh) = CAllFunBody (rxCo r df) (rxKind r kl) (rxKind r kh)
rxCo r (CAllIndexDom df kr kl kh) = CAllIndexDom (rxCo r df) (rxKind r kr) (rxKind r kl) (rxKind r kh)
rxCo r (CAllFunFlag df kr kl kh) = CAllFunFlag (rxCo r df) (rxKind r kr) (rxKind r kl) (rxKind r kh)
rxCo r (CAll km wk d) = CAll (rxKind r km) (rxWfKind r wk) (rxCo (RSame r) d)
rxCo r (CExists d h1 h2) = CExists (rxCo r d) (rxKind r h1) (rxKind r h2)
rxCo r (CPi v ka k1 k2 d) = CPi v (rxKind r ka) (rxKind (RSame r) k1) (rxKind (RSame r) k2) (rxCo (RSame r) d)
rxCo r (CPiD v d1 ka1 ka2 k1 k2 d2) = CPiD v (rxCo r d1) (rxKind r ka1) (rxKind r ka2) (rxKind (RSame r) k1) (rxKind (RSame r) k2) (rxCo (RSame r) d2)
rxCo r (CPiDom d) = CPiDom (rxCo r d)
rxCo r (CDom v1 v2 d) = CDom v1 v2 (rxCo r d)
rxCo r (CCod d) = CCod (rxCo r d)
rxCo r (CInst d darg kt1 kt2) = CInst (rxCo r d) (rxCo r darg) (rxKind r kt1) (rxKind r kt2)
rxCo r (CInstR d darg kt1 kt2) = CInstR (rxCo r d) (rxCo r darg) (rxKind r kt1) (rxKind r kt2)
rxCo r (CCoInst d d1 d2) = CCoInst (rxCo r d) (rxCo r d1) (rxCo r d2)
rxCo r (CGReflFun kt) = CGReflFun (rxKind r kt)
rxCo r (CGRefl kt d) = CGRefl (rxKind r kt) (rxCo r d)
rxCo r (CFieldR d eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) = CFieldR (rxRCo r d) eqSp1 eqSp2 ld lc sl sa (rxSlotsOk r ok) eq1 eq2
rxCo r (CCoArrL d) = CCoArrL (rxRCo r d)
rxCo r (CCoArrR d) = CCoArrR (rxRCo r d)
rxCo r (CAllDom d) = CAllDom (rxRCo r d)

-- | 'rxCo' on each coercion of a list.
rxCoArgs :: Relax g g' -> CoArgs sig g kos ts1 ts2 -> CoArgs sig g' kos ts1 ts2
rxCoArgs _ CoArgsNil = CoArgsNil
rxCoArgs r (CoArgsCons c cs) = CoArgsCons (rxCo r c) (rxCoArgs r cs)

-- | Representational coercions in a relaxed context.
rxRCo :: Relax g g' -> RCoHas sig g rco t1 t2 -> RCoHas sig g' rco t1 t2
rxRCo _ RCRefl = RCRefl
rxRCo r (RCSym d) = RCSym (rxRCo r d)
rxRCo r (RCTrans d1 d2) = RCTrans (rxRCo r d1) (rxRCo r d2)
rxRCo r (RCSub d) = RCSub (rxCo r d)
rxRCo r (RCCoArrRR d) = RCCoArrRR (rxRCo r d)
rxRCo r (RCCoArrLR d) = RCCoArrLR (rxRCo r d)
rxRCo r (RCVar l) = case lookupRelax r l of
    RLSame l' -> RCVar l'
rxRCo r (RCNew ld ka) = RCNew ld (rxKArgs r ka)
rxRCo r (RCArr km d1 d2) = RCArr (rxKind r km) (rxRCo r d1) (rxRCo r d2)
rxRCo r (RCAll km wk d) = RCAll (rxKind r km) (rxWfKind r wk) (rxRCo (RSame r) d)
rxRCo r (RCReplay trk seen orig cur kw tr) = RCReplay trk seen (rxTy r orig) (rxTy r cur) (rxKind r kw) tr
rxRCo r (RCPackKind v dp kt dc) = RCPackKind v (rxTy r dp) (rxKind r kt) (rxRCo r dc)
rxRCo r (RCPackField v dp kt dc) = RCPackField v (rxTy r dp) (rxKind r kt) (rxRCo r dc)
rxRCo r (RCExists d h1 h2) = RCExists (rxRCo r d) (rxKind r h1) (rxKind r h2)
rxRCo r (RCPi origin ka k1 k2 d) = RCPi origin (rxKind r ka) (rxKind (RSame r) k1) (rxKind (RSame r) k2) (rxRCo (RSame r) d)
rxRCo r (RCPiD origin d1 ka1 ka2 k1 k2 d2) = RCPiD origin (rxCo r d1) (rxKind r ka1) (rxKind r ka2) (rxKind (RSame r) k1) (rxKind (RSame r) k2) (rxRCo (RSame r) d2)
rxRCo r (RCCon rsig lr drs) = RCCon rsig lr (rxRCoArgs r drs)
rxRCo r (RCApp dr dc k1 k2) = RCApp (rxRCo r dr) (rxCo r dc) (rxKind r k1) (rxKind r k2)
rxRCo r (RCFunDom v1 v2 d) = RCFunDom v1 v2 (rxRCo r d)
rxRCo r (RCFunInst v1 v2 d de) = RCFunInst v1 v2 (rxRCo r d) (rxTy r de)
rxRCo r (RCDom d) = RCDom (rxRCo r d)
rxRCo r (RCCod d) = RCCod (rxRCo r d)
rxRCo r (RCInst d kt) = RCInst (rxRCo r d) (rxKind r kt)
rxRCo r (RCInstK d kt) = RCInstK (rxRCo r d) (rxKind r kt)
rxRCo r (RCInstArr d kt) = RCInstArr (rxRCo r d) (rxKind r kt)
rxRCo r (RCPiDom d) = RCPiDom (rxRCo r d)
rxRCo r (RCInstR d de) = RCInstR (rxRCo r d) (rxTy r de)
rxRCo r (RCCoInst d dco) = RCCoInst (rxRCo r d) (rxCo r dco)
rxRCo r (RCCoInstR d dco) = RCCoInstR (rxRCo r d) (rxRCo r dco)
rxRCo r (RCField d eqSp1 eqSp2 ld lc sl sa ok eq1 eq2) = RCField (rxRCo r d) eqSp1 eqSp2 ld lc sl sa (rxSlotsOk r ok) eq1 eq2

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
rxSlotsOk r (SlotsFieldR de rest) = SlotsFieldR (rxTy r de) (rxSlotsOk r rest)

-- | Typing in a relaxed context.
rxTy :: Relax g g' -> HasType sig g e a -> HasType sig g' e a
rxTy _ TyMatch = TyMatch
rxTy r (TyVar l) = case lookupRelax r l of
    RLSame l' -> TyVar l'
rxTy r (TyVarR l) = case lookupRelax r l of
    RLSame l' -> TyVarR l'
rxTy r (TyVarTR l) = case lookupRelax r l of
    RLSame l' -> TyVarTR l'
rxTy _ TyLit = TyLit
rxTy r (TyLam ka de fr) = TyLam (rxKind r ka) (rxTy (RSame r) de) fr
rxTy r (TyLamR ka kb de) = TyLamR (rxKind r ka) (rxKind (RSame r) kb) (rxTy (RSame r) de)
rxTy r (TyApp df de) = TyApp (rxTy r df) (rxTy r de)
rxTy r (TyAppR df de) = TyAppR (rxTy r df) (rxTy r de)
rxTy r (TyTLam wk kb de) = TyTLam (rxWfKind r wk) (rxKind (RSame r) kb) (rxTy (RSame r) de)
rxTy r (TyTApp de kt) = TyTApp (rxTy r de) (rxKind r kt)
rxTy r (TyCoLam k1 k2 kb de) = TyCoLam (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb) (rxTy (RSame r) de)
rxTy r (TyCoLamR k1 k2 kb de) = TyCoLamR (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb) (rxTy (RSame r) de)
rxTy r (TyPack ks kw de) = TyPack (rxKind r ks) (rxKind r kw) (rxTy r de)
rxTy rel (TyUnpack trk k p b) = TyUnpack trk (rxKind rel k) (rxTy rel p) (rxTy (RSame (RSame rel)) b)
rxTy rel (TyPrivateField trk k orig cur tr) = TyPrivateField trk (rxKind rel k) (rxTy rel orig) (rxTy rel cur) tr
rxTy rel (TyObservedField obs q z tr) = TyObservedField obs (rxTy rel q) (rxTy rel z) tr
rxTy rel (TyObservedCase d ts ks p q tr l ka kr da) = TyObservedCase d ts (rxKind rel ks) (rxTy rel p) (rxTy rel q) tr l (rxKArgs (RSame rel) ka) (rxRuntime rel kr) (rxAlts (RSame (RSame rel)) da)
rxTy rel (TyUnpackNested d ts k p l ka kr arms) = TyUnpackNested d ts (rxKind rel k) (rxTy rel p) l (rxKArgs (RSame (RSame rel)) ka) (rxRuntime rel kr) (rxAlts (RSame (RSame rel)) arms)
rxTy rel (TyUnpackCase d ts k p l ka kr arms) = TyUnpackCase d ts (rxKind rel k) (rxTy rel p) l (rxKArgs (RSame rel) ka) (rxRuntime rel kr) (rxAlts (RSame rel) arms)
rxTy rx (TyUnpackPack r dp db) = TyUnpackPack r (rxTy rx dp) (rxTy (RSame (RSame rx)) db)
rxTy r (TyCoApp df dco) = TyCoApp (rxTy r df) (rxCo r dco)
rxTy r (TyCoAppR df dco) = TyCoAppR (rxTy r df) (rxRCo r dco)
rxTy r (TyCastPrim de d) = TyCastPrim (rxTy r de) (rxCo r d)
rxTy r (TyCast de c kt) = TyCast (rxTy r de) (rxCo r c) (rxKind r kt)
rxTy r (TyCastRPrim de d) = TyCastRPrim (rxTy r de) (rxRCo r d)
rxTy r (TyCastR de d kt) = TyCastR (rxTy r de) (rxRCo r d) (rxKind r kt)
rxTy r (TyCon ld lc kts slotsOk) = TyCon ld lc (rxKArgs r kts) (rxSlotsOk r slotsOk)
rxTy r (TyCaseMatch de kr dm du) = TyCaseMatch (rxTy r de) (rxRuntime r kr) (rxTy r dm) (rxTy r du)
rxTy r (TyCaseLit de result valid ds df) = TyCaseLit (rxTy r de) (rxRuntime r result) valid (rxLitBranches (RSame r) ds) (rxTy (RSame r) df)
rxTy r (TyCase de ld kts kr alts) = TyCase (rxTy r de) ld (rxKArgs r kts) (rxRuntime r kr) (rxAlts r alts)
rxTy r (TyCaseR de ki co ld kts kr alts) = TyCaseR (rxTy r de) (rxKind r ki) (rxCo r co) ld (rxKArgs r kts) (rxKind r kr) (rxAltsR r alts)
rxTy r (TyLet ka de db fr) = TyLet (rxKind r ka) (rxTy r de) (rxTy (RSame r) db) fr
rxTy r (TyFix ka de) = TyFix (rxKind r ka) (rxTy (RSame r) de)
rxTy r (TyAbsurd c ap kr) = TyAbsurd (rxCo r c) ap (rxKind r kr)

-- | 'rxTy' on the alternatives of an ordinary match.
rxAlts :: Relax g g' -> AltsOk sig g alts cs ts res -> AltsOk sig g' alts cs ts res
rxAlts _ AltsNil = AltsNil
rxAlts r (AltsCons dx dxs) = AltsCons (rxTy r dx) (rxAlts r dxs)

-- | 'rxTy' on the alternatives of a retained match.
rxAltsR :: Relax g g' -> AltsROk sig g alts cs ts i d j res -> AltsROk sig g' alts cs ts i d j res
rxAltsR _ AltsRNil = AltsRNil
rxAltsR r (AltsRCons fo dx dxs) = AltsRCons fo (rxTy r dx) (rxAltsR r dxs)

-- | Relax the context in a runtime result type.
rxRuntime :: Relax g g' -> RuntimeType sig g t -> RuntimeType sig g' t
rxRuntime r (LiftedResult d) = LiftedResult (rxKind r d)
rxRuntime _ PrimitiveResult = PrimitiveResult

-- | Relax the context for each literal branch.
rxLitBranches :: Relax g g' -> LitBranches sig g ks es t -> LitBranches sig g' ks es t
rxLitBranches _ LBNil = LBNil
rxLitBranches r (LBCons de ds) = LBCons (rxTy r de) (rxLitBranches r ds)
