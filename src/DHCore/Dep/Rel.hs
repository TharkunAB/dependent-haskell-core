{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Relevance weakening: a derivation in a context holds in the context with
type variables of index kinds in their relevant form ('relCtx'). See Note
[Relevance in types] in "DHCore.Dep.Typing".
-}
module DHCore.Dep.Rel (
    relWk (..),
    relWkKind (..),
    relWkCo (..),
    rxTy (..),
    rxKind (..),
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

-- | A coercion derivation holds in @Rel(Γ)@.
relWkCo :: foreach (g :: List Entry) -> CoHas sig g co t1 t2 -> CoHas sig (relCtx g) co t1 t2
relWkCo g d = rxCo (relaxAll g) d

-- | Kinding in a relaxed context.
rxKind :: Relax g g' -> HasKind sig g t k -> HasKind sig g' t k
rxKind r (KVarT l) = case lookupRelax r l of
    RLSame l' -> KVarT l'
    RLRel l' -> KVarTR l'
rxKind r (KVarTR l) = case lookupRelax r l of
    RLSame l' -> KVarTR l'
rxKind r (KVarR l idx) = case lookupRelax r l of
    RLSame l' -> KVarR l' idx
rxKind r (KVarO l idx) = case lookupRelax r l of
    RLSame l' -> KVarO l' idx
rxKind r (KArr ka kb) = KArr (rxKind r ka) (rxKind r kb)
rxKind r (KAll wk kb) = KAll wk (rxKind (RSame r) kb)
rxKind r (KPi ka kb) = KPi (rxKind r ka) (rxKind (RSame r) kb)
rxKind r (KCoArr k1 k2 kb) = KCoArr (rxKind r k1) (rxKind r k2) (rxKind (RSame r) kb)
rxKind r (KCon ld kas) = KCon ld (rxKArgs r kas)
rxKind r (KNew ld kas) = KNew ld (rxKArgs r kas)
rxKind r (KPro ld lc fo kfs) = KPro ld lc fo (rxKFields r kfs)
rxKind r (KTm de idx eq) = case relaxRel r of
    Refl -> KTm de idx eq

-- | 'rxKind' on the arguments of a datatype.
rxKArgs :: Relax g g' -> KArgs sig g ts ks -> KArgs sig g' ts ks
rxKArgs _ KArgsNil = KArgsNil
rxKArgs r (KArgsCons k ks) = KArgsCons (rxKind r k) (rxKArgs r ks)

-- | 'rxKind' on the index terms of a promoted constructor.
rxKFields :: Relax g g' -> KFields sig g ts fs -> KFields sig g' ts fs
rxKFields _ KFieldsNil = KFieldsNil
rxKFields r (KFieldsCons k ks) = KFieldsCons (rxKind r k) (rxKFields r ks)

-- | Coercions in a relaxed context.
rxCo :: Relax g g' -> CoHas sig g co t1 t2 -> CoHas sig g' co t1 t2
rxCo _ CRefl = CRefl
rxCo r (CSym c) = CSym (rxCo r c)
rxCo r (CTrans c1 c2) = CTrans (rxCo r c1) (rxCo r c2)
rxCo r (CVar l) = case lookupRelax r l of
    RLSame l' -> CVar l'
rxCo r (CCon cs) = CCon (rxCoArgs r cs)
rxCo r (CPro cs) = CPro (rxCoArgs r cs)
rxCo r (CStep st de) = case relaxRel r of
    Refl -> CStep st de
rxCo r (CNthCon c l1 l2) = CNthCon (rxCo r c) l1 l2
rxCo r (CNthPro c l1 l2) = CNthPro (rxCo r c) l1 l2
rxCo r (CField c ld lc lk fo ok) = CField (rxCo r c) ld lc lk fo (rxSlotsOk r ok)
rxCo r (CCall cs) = CCall (rxCoArgs r cs)

-- | 'rxCo' on each coercion of a list.
rxCoArgs :: Relax g g' -> CoArgs sig g kos ts1 ts2 -> CoArgs sig g' kos ts1 ts2
rxCoArgs _ CoArgsNil = CoArgsNil
rxCoArgs r (CoArgsCons c cs) = CoArgsCons (rxCo r c) (rxCoArgs r cs)

-- | The arguments of a construction in a relaxed context.
rxSlotsOk :: Relax g g' -> SlotsOk sig g slots xs kos es env -> SlotsOk sig g' slots xs kos es env
rxSlotsOk _ SlotsNil = SlotsNil
rxSlotsOk r (SlotsEx kx rest) = SlotsEx (rxKind r kx) (rxSlotsOk r rest)
rxSlotsOk r (SlotsEq dk rest) = SlotsEq (rxCo r dk) (rxSlotsOk r rest)
rxSlotsOk r (SlotsField de rest) = SlotsField (rxTy r de) (rxSlotsOk r rest)
rxSlotsOk r (SlotsFieldR de rest) = SlotsFieldR (rxTy r de) (rxSlotsOk r rest)

-- | Typing in a relaxed context.
rxTy :: Relax g g' -> HasType sig g e a -> HasType sig g' e a
rxTy r (TyVar l) = case lookupRelax r l of
    RLSame l' -> TyVar l'
rxTy r (TyVarR l) = case lookupRelax r l of
    RLSame l' -> TyVarR l'
rxTy r (TyVarTR l) = case lookupRelax r l of
    RLSame l' -> TyVarTR l'
rxTy r (TyLam ka de fr) = TyLam (rxKind r ka) (rxTy (RSame r) de) fr
rxTy r (TyLamR ka de) = TyLamR (rxKind r ka) (rxTy (RSame r) de)
rxTy r (TyApp df de) = TyApp (rxTy r df) (rxTy r de)
rxTy r (TyAppR df de) = TyAppR (rxTy r df) (rxTy r de)
rxTy r (TyTLam wk de) = TyTLam wk (rxTy (RSame r) de)
rxTy r (TyTApp de kt) = TyTApp (rxTy r de) (rxKind r kt)
rxTy r (TyCoLam k1 k2 de) = TyCoLam (rxKind r k1) (rxKind r k2) (rxTy (RSame r) de)
rxTy r (TyCoApp df dco) = TyCoApp (rxTy r df) (rxCo r dco)
rxTy r (TyCast de c kt) = TyCast (rxTy r de) (rxCo r c) (rxKind r kt)
rxTy r (TyCon ld lc kts slotsOk) = TyCon ld lc (rxKArgs r kts) (rxSlotsOk r slotsOk)
rxTy r (TyCase de ld kts kr alts) = TyCase (rxTy r de) ld (rxKArgs r kts) (rxKind r kr) (rxAlts r alts)
rxTy r (TyCaseR de ki co idx ld kr alts) = TyCaseR (rxTy r de) (rxKind r ki) (rxCo r co) idx ld (rxKind r kr) (rxAltsR r alts)
rxTy r (TyLet ka de db fr) = TyLet (rxKind r ka) (rxTy r de) (rxTy (RSame r) db) fr
rxTy r (TyFix ka de) = TyFix (rxKind r ka) (rxTy (RSame r) de)
rxTy r (TyAbsurd c ap kr) = TyAbsurd (rxCo r c) ap (rxKind r kr)

-- | 'rxTy' on the fields of a constructor.
rxArgs :: Relax g g' -> ArgsOk sig g es ts -> ArgsOk sig g' es ts
rxArgs _ ArgsNil = ArgsNil
rxArgs r (ArgsCons dx dxs) = ArgsCons (rxTy r dx) (rxArgs r dxs)

-- | 'rxTy' on the alternatives of an ordinary match.
rxAlts :: Relax g g' -> AltsOk sig g alts cs ts res -> AltsOk sig g' alts cs ts res
rxAlts _ AltsNil = AltsNil
rxAlts r (AltsCons dx dxs) = AltsCons (rxTy r dx) (rxAlts r dxs)

-- | 'rxTy' on the alternatives of a retained match.
rxAltsR :: Relax g g' -> AltsROk sig g alts cs i d j res -> AltsROk sig g' alts cs i d j res
rxAltsR _ AltsRNil = AltsRNil
rxAltsR r (AltsRCons fo dx dxs) = AltsRCons fo (rxTy r dx) (rxAltsR r dxs)
