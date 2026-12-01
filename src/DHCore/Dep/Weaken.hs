{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Weakening for the judgments of the second kernel: a derivation stays
valid with one more entry in the context, for the shifted syntax. In slice
1b kinding, coercions and typing depend on each other, so the lemmas are
mutually recursive.
-}
module DHCore.Dep.Weaken (
    shiftTysSnoc (..),
    shiftAltTy (..),
    shiftGAltTy (..),
    slotsOkWk (..),
    apartShift (..),
    arrowsShift (..),
    lookupShiftTy (..),
    consVal (..),
    kindWk (..),
    coWk (..),
    rcoWk (..),
    rcoArgsWk (..),
    tyWk (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Context
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..))
import DHCore.Dep.Fresh (freshShiftTy)
import DHCore.Dep.Lemmas
import DHCore.Dep.Sig (envTys (..), fieldsOfUnique, galtTy, slotOrder (..))
import DHCore.Dep.StepLemmas (shiftAppendTys, shiftCall, shiftCanonTm, shiftCohRepl, shiftEnvTys, shiftParamsListU, shiftParamsU, shiftPushEsOrd, shiftPushEsOrdR, shiftReflect, shiftUnreflect, stepShift)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | 'shiftTy' on a list with an added type.
shiftTysSnoc ::
    foreach (c :: Nat) (us :: List Ty) (t :: Ty) ->
    shiftTys c (snocTy us t) :~: snocTy (shiftTys c us) (shiftTy c t)
shiftTysSnoc _ [] _ = Refl
shiftTysSnoc c (_ : us) t = case shiftTysSnoc c us t of
    Refl -> Refl

-- | A shift moves into the type of an alternative of a retained match.
shiftAltTy ::
    forall d j sig fl fs.
    foreach (c :: Nat) ->
    IdxFields sig fl fs ->
    foreach (i :: Ty) (r :: Ty) (acc :: List Ty) ->
    shiftTy c (altTy fs i d j r acc) :~: altTy fs (shiftTy c i) d j (shiftTy c r) (shiftTys c acc)
shiftAltTy c IdxFieldsNil _ r _ = case shiftShiftTy (LeZero :: Le Zero c) r of
    Refl -> Refl
shiftAltTy c (IdxFieldsCons _ _ fs) i r acc =
    case shiftAltTy @d @j (Succ c) fs (shiftTy Zero i) (shiftTy Zero r) (snocTy (shiftTys Zero acc) (TVar Zero)) of
        Refl -> case shiftShiftTy (LeZero :: Le Zero c) i of
            Refl -> case shiftShiftTy (LeZero :: Le Zero c) r of
                Refl -> case shiftTysSnoc (Succ c) (shiftTys Zero acc) (TVar Zero) of
                    Refl -> case shiftShiftTys (LeZero :: Le Zero c) acc of
                        Refl -> Refl

-- | A shift moves into a function type with many arguments.
arrowsShift :: foreach (c :: Nat) (us :: List Ty) (r :: Ty) -> shiftTy c (arrows us r) :~: arrows (shiftTys c us) (shiftTy c r)
arrowsShift _ [] _ = Refl
arrowsShift c (_ : us) r = case arrowsShift c us r of
    Refl -> Refl

-- | A lookup moves into a shifted list of types.
lookupShiftTy :: foreach (c :: Nat) -> Lookup ts k t -> Lookup (shiftTys c ts) k (shiftTy c t)
lookupShiftTy _ Here = Here
lookupShiftTy c (There l) = There (lookupShiftTy c l)

-- | The constructors of a declaration, as a retained value.
consVal :: forall d ks cs. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Got cs
consVal sig ld = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkDecl _ cs' -> Got cs' Refl

-- | Weakening for kinding.
kindWk ::
    forall en g' k.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    HasKind sig g t k ->
    HasKind sig g' (shiftTy c t) k
kindWk _ _ g (TVar _) ins (KVarT l) = KVarT (lookupWk g ins l)
kindWk _ _ g (TVar _) ins (KVarTR l) = KVarTR (lookupWk g ins l)
kindWk _ _ g (TVar _) ins (KVarR l idx) = KVarR (lookupWk g ins l) idx
kindWk _ _ g (TVar _) ins (KVarO l idx) = KVarO (lookupWk g ins l) idx
kindWk sig c g (TArr a b) ins (KArr ka kb) = KArr (kindWk sig c g a ins ka) (kindWk sig c g b ins kb)
kindWk sig c g (TAll k b) ins (KAll wk kb) = KAll wk (kindWk sig (Succ c) (EType k : g) b (InsS ins) kb)
kindWk sig c g (TPi a b) ins (KPi ka kb) =
    KPi (kindWk sig c g a ins ka) (kindWk sig (Succ c) (ERet a : g) b (InsS ins) kb)
kindWk sig c g (TCoArr t1 t2 b) ins (KCoArr k1 k2 kb) =
    KCoArr (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (kindWk sig (Succ c) (ECoer t1 t2 : g) b (InsS ins) kb)
kindWk sig c g (TCon _ ts) ins (KCon l ka) = KCon l (kargsWk sig c g ts ins ka)
kindWk sig c g (TCon _ ts) ins (KNew l ka) = KNew l (kargsWk sig c g ts ins ka)
kindWk sig c g (TPro _ _ ts) ins (KPro l lc fo kf) = KPro l lc fo (kfieldsWk sig c g ts ins kf)
kindWk sig c g (TTm e) ins (KTm de idx eq) = KTm (tyWk sig c (relCtx g) e (insertRel g ins) de) idx (shiftCanonTm c e eq)

-- | 'kindWk' on the arguments of a datatype.
kargsWk ::
    forall en g' ks.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ts :: List Ty) ->
    Insert c en g g' ->
    KArgs sig g ts ks ->
    KArgs sig g' (shiftTys c ts) ks
kargsWk _ _ _ [] _ KArgsNil = KArgsNil
kargsWk sig c g (t : ts) ins (KArgsCons k ka) = KArgsCons (kindWk sig c g t ins k) (kargsWk sig c g ts ins ka)

-- | 'kindWk' on the index terms of a promoted constructor.
kfieldsWk ::
    forall en g' fs.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ts :: List Ty) ->
    Insert c en g g' ->
    KFields sig g ts fs ->
    KFields sig g' (shiftTys c ts) fs
kfieldsWk _ _ _ [] _ KFieldsNil = KFieldsNil
kfieldsWk sig c g (t : ts) ins (KFieldsCons k kf) = KFieldsCons (kindWk sig c g t ins k) (kfieldsWk sig c g ts ins kf)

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
coWk sig c g (CoCon _ kos) ins (CCon ks) = CCon (coArgsWk sig c g kos ins ks)
coWk sig c g (CoPro _ _ kos) ins (CPro ks) = CPro (coArgsWk sig c g kos ins ks)
coWk sig c g (CoStep e e') ins (CStep st de') = case shiftReflect c e' of
    Refl -> CStep (stepShift sig c e st) (tyWk sig c (relCtx g) e' (insertRel g ins) de')
coWk sig c g (CoNth _ co) ins (CNthCon k l1 l2) = CNthCon (coWk sig c g co ins k) (lookupShiftTy c l1) (lookupShiftTy c l2)
coWk sig c g (CoNth _ co) ins (CNthPro k l1 l2) = CNthPro (coWk sig c g co ins k) (lookupShiftTy c l1) (lookupShiftTy c l2)
coWk sig c g (CoCall f kos) ins (CCall ks) = case coEndsArgs sig g kos ks of
    IsTys2 ts1 ts2 Refl Refl -> case shiftCall c f ts1 of
        Refl -> case shiftCall c f ts2 of
            Refl -> CCall (coArgsWk sig c g kos ins ks)
coWk sig c g (CoField j _ xs kos es co) ins (CField k ld lc lf fo ok) = case coEnds sig g co k of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case fieldVal sig ld lc lf of
                IsTy f -> case lookupVal sig ld of
                    Got decl Refl -> case decl of
                        MkDecl _ cs' -> case lookupVal cs' lc of
                            Got con Refl -> case con of
                                MkCon slots -> case shiftParamsU c (appendTys ts1 (envTys slots xs es)) f of
                                    Refl -> case shiftParamsU c (appendTys ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es))) f of
                                        Refl -> case shiftAppendTys c ts1 (envTys slots xs es) of
                                            Refl -> case shiftAppendTys c ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)) of
                                                Refl -> case shiftEnvTys c slots xs es of
                                                    Refl -> case shiftPushEsOrd c (slotOrder slots) j co xs Zero kos es kos es of
                                                        Refl -> case shiftEnvTys c slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es) of
                                                            Refl -> CField (coWk sig c g co ins k) ld lc lf fo (slotsOkWk sig c g slots xs kos es ts1 ins ok)
coWk sig c g (CoFieldR j _ xs kos es rco) ins (CFieldR r ld lc eqs fo ok k1 k2) = case rcoEnds sig g rco r of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case fieldVal sig ld lc (eqSlotLookup eqs) of
                IsTy f -> case lookupVal sig ld of
                    Got decl Refl -> case decl of
                        MkDecl _ cs' -> case lookupVal cs' lc of
                            Got con Refl -> case con of
                                MkCon slots -> case shiftParamsU c (appendTys ts1 (envTys slots xs es)) f of
                                    Refl -> case shiftParamsU c (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f of
                                        Refl -> case shiftAppendTys c ts1 (envTys slots xs es) of
                                            Refl -> case shiftAppendTys c ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)) of
                                                Refl -> case shiftEnvTys c slots xs es of
                                                    Refl -> case shiftPushEsOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                                                        Refl -> case shiftEnvTys c slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es) of
                                                            Refl ->
                                                                CFieldR
                                                                    (rcoWk sig c g rco ins r)
                                                                    ld
                                                                    lc
                                                                    eqs
                                                                    fo
                                                                    (slotsOkWk sig c g slots xs kos es ts1 ins ok)
                                                                    (kindWk sig c g (substParams (appendTys ts1 (envTys slots xs es)) f) ins k1)
                                                                    (kindWk sig c g (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f) ins k2)
coWk sig c g (CoCoArrL rco) ins (CCoArrL r k1 k2) = case rcoEnds sig g rco r of
    IsTy2 u1 u2 -> case coArrL (IsTy u1) of
        IsTy t1 -> case coArrL (IsTy u2) of
            IsTy t2 -> CCoArrL (rcoWk sig c g rco ins r) (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2)
coWk sig c g (CoCoArrR rco) ins (CCoArrR r k1 k2) = case rcoEnds sig g rco r of
    IsTy2 u1 u2 -> case coArrR (IsTy u1) of
        IsTy t1 -> case coArrR (IsTy u2) of
            IsTy t2 -> CCoArrR (rcoWk sig c g rco ins r) (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2)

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
rcoWk _ _ _ (RCoRefl _) _ RCRefl = RCRefl
rcoWk sig c g (RCoSym r) ins (RCSym d) = RCSym (rcoWk sig c g r ins d)
rcoWk sig c g (RCoTrans r1 r2) ins (RCTrans d1 d2) = RCTrans (rcoWk sig c g r1 ins d1) (rcoWk sig c g r2 ins d2)
rcoWk sig c g (RCoSub co) ins (RCSub d) = RCSub (coWk sig c g co ins d)
rcoWk sig c g (RCoNew _ ts) ins (RCNew ld ka) = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkNewDecl _ rep -> case shiftParamsU c ts rep of
            Refl -> RCNew ld (kargsWk sig c g ts ins ka)
rcoWk sig c g (RCoArr r1 r2) ins (RCArr d1 d2) = RCArr (rcoWk sig c g r1 ins d1) (rcoWk sig c g r2 ins d2)
rcoWk sig c g (RCoAll k r) ins (RCAll wk d) = RCAll wk (rcoWk sig (Succ c) (EType k : g) r (InsS ins) d)
rcoWk sig c g (RCoPi a r) ins (RCPi ka d) = RCPi (kindWk sig c g a ins ka) (rcoWk sig (Succ c) (ERet a : g) r (InsS ins) d)
rcoWk sig c g (RCoCon _ rargs) ins (RCCon rsig lr drs) = RCCon rsig lr (rcoArgsWk sig c g rargs ins drs)
rcoWk sig c g (RCoDom r) ins (RCDom d) = RCDom (rcoWk sig c g r ins d)
rcoWk sig c g (RCoCod r) ins (RCCod d) = RCCod (rcoWk sig c g r ins d)
rcoWk sig c g (RCoInst r t) ins (RCInst d kt) = case rcoEnds sig g r d of
    IsTy2 u1 u2 -> case allBody (IsTy u1) of
        IsTy b1 -> case allBody (IsTy u2) of
            IsTy b2 -> case shiftInstTy Zero c LeZero (typeRepl t) b1 of
                Refl -> case shiftInstTy Zero c LeZero (typeRepl t) b2 of
                    Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) (unreflect t) of
                        Refl -> case shiftUnreflect c t of
                            Refl -> RCInst (rcoWk sig c g r ins d) (kindWk sig c g t ins kt)
rcoWk sig c g (RCoPiDom r) ins (RCPiDom d) = RCPiDom (rcoWk sig c g r ins d)
rcoWk sig c g (RCoInstR r e) ins (RCInstR d de) = case rcoEnds sig g r d of
    IsTy2 u1 u2 -> case piBody (IsTy u1) of
        IsTy b1 -> case piBody (IsTy u2) of
            IsTy b2 -> case shiftInstTy Zero c LeZero (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b1 of
                Refl -> case shiftInstTy Zero c LeZero (termRepl e) b2 of
                    Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) (ECastR e (RCoSym (RCoPiDom r))) of
                        Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) e of
                            Refl -> RCInstR (rcoWk sig c g r ins d) (tyWk sig c g e ins de)
rcoWk sig c g (RCoCoInst r co) ins (RCCoInst d dco) = case rcoEnds sig g r d of
    IsTy2 u1 u2 -> case coArrBody (IsTy u1) of
        IsTy b1 -> case coArrBody (IsTy u2) of
            IsTy b2 -> case shiftInstTy Zero c LeZero (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b1 of
                Refl -> case shiftInstTy Zero c LeZero (coerRepl co) b2 of
                    Refl -> RCCoInst (rcoWk sig c g r ins d) (coWk sig c g co ins dco)
rcoWk sig c g (RCoField j _ xs kos es r) ins (RCField d ld lc lf fo ok) = case rcoEnds sig g r d of
    IsTy2 u1 u2 -> case conArgs (IsTy u1) of
        IsTys ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case fieldVal sig ld lc lf of
                IsTy f -> case lookupVal sig ld of
                    Got decl Refl -> case decl of
                        MkDecl _ cs' -> case lookupVal cs' lc of
                            Got con Refl -> case con of
                                MkCon slots -> case shiftParamsU c (appendTys ts1 (envTys slots xs es)) f of
                                    Refl -> case shiftParamsU c (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es))) f of
                                        Refl -> case shiftAppendTys c ts1 (envTys slots xs es) of
                                            Refl -> case shiftAppendTys c ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es)) of
                                                Refl -> case shiftEnvTys c slots xs es of
                                                    Refl -> case shiftPushEsOrdR c (slotOrder slots) j r xs Zero kos es kos es of
                                                        Refl -> case shiftEnvTys c slots xs (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es) of
                                                            Refl -> RCField (rcoWk sig c g r ins d) ld lc lf fo (slotsOkWk sig c g slots xs kos es ts1 ins ok)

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
tyWk _ _ g (EVar _) ins (TyVar l) = TyVar (lookupWk g ins l)
tyWk _ _ g (EVar _) ins (TyVarR l) = TyVarR (lookupWk g ins l)
tyWk _ _ g (EVar _) ins (TyVarTR l) = TyVarTR (lookupWk g ins l)
tyWk sig c g (ELam a body) ins (TyLam ka db fr) = case typeOfD sig (ETerm a : g) body db of
    IsTy b -> case shiftInstTy Zero c LeZero (Repl (TCon Zero []) (CoRefl (TCon Zero [])) (ETy (TCon Zero []))) b of
        Refl ->
            TyLam
                (kindWk sig c g a ins ka)
                (tyWk sig (Succ c) (ETerm a : g) body (InsS ins) db)
                (freshShiftTy (Succ c) fr)
tyWk sig c g (ELamR a body) ins (TyLamR ka db) =
    TyLamR (kindWk sig c g a ins ka) (tyWk sig (Succ c) (ERet a : g) body (InsS ins) db)
tyWk sig c g (EApp f e) ins (TyApp df de) = TyApp (tyWk sig c g f ins df) (tyWk sig c g e ins de)
tyWk sig c g (EApp f e) ins (TyAppR df re) = case piBody (typeOfD sig g f df) of
    IsTy b -> case shiftInstTy Zero c LeZero (termRepl e) b of
        Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) e of
            Refl -> TyAppR (tyWk sig c g f ins df) (tyWk sig c g e ins re)
tyWk sig c g (ETLam k body) ins (TyTLam wk db) = TyTLam wk (tyWk sig (Succ c) (EType k : g) body (InsS ins) db)
tyWk sig c g (ETApp e t) ins (TyTApp de kt) = case allBody (typeOfD sig g e de) of
    IsTy b -> case shiftInstTy Zero c LeZero (typeRepl t) b of
        Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) (unreflect t) of
            Refl -> case shiftUnreflect c t of
                Refl -> TyTApp (tyWk sig c g e ins de) (kindWk sig c g t ins kt)
tyWk sig c g (ECoLam t1 t2 body) ins (TyCoLam k1 k2 db) =
    TyCoLam (kindWk sig c g t1 ins k1) (kindWk sig c g t2 ins k2) (tyWk sig (Succ c) (ECoer t1 t2 : g) body (InsS ins) db)
tyWk sig c g (ECoApp f co) ins (TyCoApp df dco) = case coArrBody (typeOfD sig g f df) of
    IsTy b -> case shiftInstTy Zero c LeZero (Repl (TCon Zero []) co (ETy (TCon Zero []))) b of
        Refl -> TyCoApp (tyWk sig c g f ins df) (coWk sig c g co ins dco)
tyWk sig c g (ECast e co) ins (TyCast de dco kt) = case coEnds sig g co dco of
    IsTy2 _ t2 -> TyCast (tyWk sig c g e ins de) (coWk sig c g co ins dco) (kindWk sig c g t2 ins kt)
tyWk sig c g (ECastR e rco) ins (TyCastR de drco kt) = case rcoEnds sig g rco drco of
    IsTy2 _ t2 -> TyCastR (tyWk sig c g e ins de) (rcoWk sig c g rco ins drco) (kindWk sig c g t2 ins kt)
tyWk sig c g (ECon _ _ ts _ xs kos es) ins (TyCon l lc ka slotsOk) = case consVal sig l of
    Got cs Refl -> case lookupVal cs lc of
        Got con Refl -> case con of
            MkCon slots ->
                TyCon
                    l
                    lc
                    (kargsWk sig c g ts ins ka)
                    (slotsOkWk sig c g slots xs kos es ts ins slotsOk)
tyWk sig c g (ECase e r alts) ins (TyCase de l ka kr ok) = case conArgs (typeOfD sig g e de) of
    IsTys ts Refl -> case consVal sig l of
        Got cs Refl ->
            TyCase
                (tyWk sig c g e ins de)
                l
                (kargsWk sig c g ts ins ka)
                (kindWk sig c g r ins kr)
                (altsWk sig c g alts cs ts r ins ok)
tyWk sig c g (ECaseR i e co r alts) ins (TyCaseR de ki dco idx l kr ok) = case shiftReflect c e of
    Refl -> case idxConsOf idx l of
        IdxConsOf _ ic ->
            TyCaseR
                (tyWk sig c g e ins de)
                (kindWk sig c g i ins ki)
                (coWk sig c g co ins dco)
                idx
                l
                (kindWk sig c g r ins kr)
                (altsRWk sig c g alts i r ins ic ok)
tyWk sig c g (ELet a e b) ins (TyLet ka de db fr) = case typeOfD sig (ETerm a : g) b db of
    IsTy r -> case shiftInstTy Zero c LeZero (Repl (TCon Zero []) (CoRefl (TCon Zero [])) (ETy (TCon Zero []))) r of
        Refl ->
            TyLet
                (kindWk sig c g a ins ka)
                (tyWk sig c g e ins de)
                (tyWk sig (Succ c) (ETerm a : g) b (InsS ins) db)
                (freshShiftTy (Succ c) fr)
tyWk sig c g (EFix a e) ins (TyFix ka de) = case shiftShiftTy (LeZero :: Le Zero c) a of
    Refl -> TyFix (kindWk sig c g a ins ka) (tyWk sig (Succ c) (ETerm a : g) e (InsS ins) de)
tyWk sig c g (EAbsurd r co) ins (TyAbsurd dco ap kr) = TyAbsurd (coWk sig c g co ins dco) (apartShift c ap) (kindWk sig c g r ins kr)
tyWk _ _ _ (ETy _) _ der = case der of {}

-- | 'tyWk' on the arguments of a constructor.
argsWk ::
    forall en g' ts.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (es :: List Expr) ->
    Insert c en g g' ->
    ArgsOk sig g es ts ->
    ArgsOk sig g' (shiftEs c es) (shiftTys c ts)
argsWk _ _ _ [] _ ArgsNil = ArgsNil
argsWk sig c g (e : es) ins (ArgsCons d ds) = ArgsCons (tyWk sig c g e ins d) (argsWk sig c g es ins ds)

-- | 'tyWk' on the alternatives of an ordinary match.
altsWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsOk sig g alts cs ts r ->
    AltsOk sig g' (shiftEs c alts) cs (shiftTys c ts) (shiftTy c r)
altsWk _ _ _ [] _ _ _ _ AltsNil = AltsNil
altsWk sig c g (alt : alts) (MkCon slots : cs) ts r ins (AltsCons d ds) =
    case shiftGAltTy c slots ts r of
        Refl -> AltsCons (tyWk sig c g alt ins d) (altsWk sig c g alts cs ts r ins ds)
altsWk _ _ _ (_ : _) [] _ _ _ ok = case ok of {}

-- | 'tyWk' on the alternatives of a retained match.
altsRWk ::
    forall en g' cs d j fl.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (alts :: List Expr) (i :: Ty) (r :: Ty) ->
    Insert c en g g' ->
    IdxCons sig fl cs ->
    AltsROk sig g alts cs i d j r ->
    AltsROk sig g' (shiftEs c alts) cs (shiftTy c i) d j (shiftTy c r)
altsRWk _ _ _ [] _ _ _ _ AltsRNil = AltsRNil
altsRWk sig c g (alt : alts) i r ins (IdxConsCons foI ifs ic) (AltsRCons fo d ds) =
    case fieldsOfUnique foI fo of
        Refl -> case shiftAltTy @d @j c ifs i r [] of
            Refl -> AltsRCons fo (tyWk sig c g alt ins d) (altsRWk sig c g alts i r ins ic ds)
altsRWk _ _ _ (_ : _) _ _ _ IdxConsNil ok = case ok of {}

-- | Weakening on the arguments of a construction.
slotsOkWk ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOk sig g slots xs kos es env ->
    SlotsOk sig g' slots (shiftTys c xs) (shiftCos c kos) (shiftEs c es) (shiftTys c env)
slotsOkWk _ _ _ [] [] [] [] _ _ SlotsNil = SlotsNil
slotsOkWk _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}
slotsOkWk _ _ _ [] [] (_ : _) _ _ _ ok = case ok of {}
slotsOkWk _ _ _ [] [] [] (_ : _) _ _ ok = case ok of {}
slotsOkWk sig c g (s0 : slots) xs kos es env ins ok = case s0 of
    SEx k0 -> slotsWkEx sig c g k0 slots xs kos es env ins ok
    SEq (MkEqn l0 rt0) -> slotsWkEq sig c g l0 rt0 slots xs kos es env ins ok
    SField f0 -> slotsWkField sig c g f0 slots xs kos es env ins ok
    SRField f0 -> slotsWkFieldR sig c g f0 slots xs kos es env ins ok

-- | 'slotsOkWk' at an existential slot.
slotsWkEx ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (k :: Kind) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOk sig g (SEx k : slots) xs kos es env ->
    SlotsOk sig g' (SEx k : slots) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) (shiftTys c env)
slotsWkEx sig c g _ slots (x : xs) kos es env ins (SlotsEx kx rest) =
    case shiftTysSnoc c env x of
        Refl -> SlotsEx (kindWk sig c g x ins kx) (slotsOkWk sig c g slots xs kos es (snocTy env x) ins rest)

-- | 'slotsOkWk' at an equation slot.
slotsWkEq ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (l :: Ty) (rt :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOk sig g (SEq (MkEqn l rt) : slots) xs kos es env ->
    SlotsOk sig g' (SEq (MkEqn l rt) : slots) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) (shiftTys c env)
slotsWkEq sig c g l rt slots xs (k : kos) es env ins (SlotsEq dk rest) =
    case shiftParamsU c env l of
        Refl -> case shiftParamsU c env rt of
            Refl -> SlotsEq (coWk sig c g k ins dk) (slotsOkWk sig c g slots xs kos es env ins rest)

-- | 'slotsOkWk' at a field slot.
slotsWkField ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (f :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOk sig g (SField f : slots) xs kos es env ->
    SlotsOk sig g' (SField f : slots) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) (shiftTys c env)
slotsWkField sig c g f slots xs kos (e : es) env ins (SlotsField de rest) =
    case shiftParamsU c env f of
        Refl -> SlotsField (tyWk sig c g e ins de) (slotsOkWk sig c g slots xs kos es env ins rest)

-- | 'slotsOkWk' at a retained field slot.
slotsWkFieldR ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (f :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) ->
    Insert c en g g' ->
    SlotsOk sig g (SRField f : slots) xs kos es env ->
    SlotsOk sig g' (SRField f : slots) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) (shiftTys c env)
slotsWkFieldR sig c g _ slots xs kos (e : es) env ins (SlotsFieldR de rest) =
    case shiftTysSnoc c env (reflect e) of
        Refl -> case shiftReflect c e of
            Refl -> SlotsFieldR (tyWk sig c g e ins de) (slotsOkWk sig c g slots xs kos es (snocTy env (reflect e)) ins rest)

-- | A shift keeps two types with different heads apart.
apartShift :: foreach (c :: Nat) -> Apart t1 t2 -> Apart (shiftTy c t1) (shiftTy c t2)
apartShift _ (ApartPro n) = ApartPro n

-- | A shift moves into the type of an alternative of an ordinary match.
shiftGAltTy ::
    foreach (c :: Nat) (slots :: List Slot) (env :: List Ty) (r :: Ty) ->
    shiftTy c (galtTy slots env r) :~: galtTy slots (shiftTys c env) (shiftTy c r)
shiftGAltTy _ [] _ _ = Refl
shiftGAltTy c (SEx _ : slots) env r =
    case shiftGAltTy (Succ c) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
        Refl -> case shiftTysSnoc (Succ c) (shiftTys Zero env) (TVar Zero) of
            Refl -> case shiftShiftTys (LeZero :: Le Zero c) env of
                Refl -> case shiftShiftTy (LeZero :: Le Zero c) r of
                    Refl -> Refl
shiftGAltTy c (SEq (MkEqn l rt) : slots) env r =
    case shiftGAltTy (Succ c) slots (shiftTys Zero env) (shiftTy Zero r) of
        Refl -> case shiftShiftTys (LeZero :: Le Zero c) env of
            Refl -> case shiftShiftTy (LeZero :: Le Zero c) r of
                Refl -> case shiftParamsU c env l of
                    Refl -> case shiftParamsU c env rt of
                        Refl -> Refl
shiftGAltTy c (SField f : slots) env r =
    case shiftGAltTy c slots env r of
        Refl -> case shiftParamsU c env f of
            Refl -> Refl
shiftGAltTy c (SRField f : slots) env r =
    case shiftGAltTy (Succ c) slots (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r) of
        Refl -> case shiftTysSnoc (Succ c) (shiftTys Zero env) (TVar Zero) of
            Refl -> case shiftShiftTys (LeZero :: Le Zero c) env of
                Refl -> case shiftShiftTy (LeZero :: Le Zero c) r of
                    Refl -> case shiftParamsU c env f of
                        Refl -> Refl
