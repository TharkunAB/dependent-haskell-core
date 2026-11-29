{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Weakening for the judgments of the second kernel: a derivation stays
valid with one more entry in the context, for the shifted syntax.
-}
module DHCore.Dep.Weaken (
    SameLen (..),
    sameLenShift,
    sameLenSubst,
    kargsSameLen,
    shiftTysSnoc,
    shiftParams,
    shiftParamsList,
    shiftParamsFields,
    arrowsShiftFields,
    shiftAltTy,
    kindWk,
    coWk,
    reflWk,
    reflsWk,
    tyWk,
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Context
import DHCore.Dep.Lemmas
import DHCore.Dep.Meta (reflectEq)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Two lists of the same length.
type SameLen :: List Ty -> List Entry -> Type
data SameLen ts ctx where
    SLNil :: SameLen [] []
    SLCons :: SameLen ts ctx -> SameLen (t : ts) (en : ctx)

-- | A shift keeps the length of a list.
sameLenShift :: forall c ts ctx. SameLen ts ctx -> SameLen (shiftTys c ts) ctx
sameLenShift SLNil = SLNil
sameLenShift (SLCons sl) = SLCons (sameLenShift @c sl)

-- | A substitution keeps the length of a list.
sameLenSubst :: forall c s ts ctx. SameLen ts ctx -> SameLen (substTys c s ts) ctx
sameLenSubst SLNil = SLNil
sameLenSubst (SLCons sl) = SLCons (sameLenSubst @c @s sl)

-- | The arguments of a datatype have the length of its parameter context.
kargsSameLen :: KArgs sig g ts ks -> SameLen ts (paramCtx ks)
kargsSameLen KArgsNil = SLNil
kargsSameLen (KArgsCons _ ka) = SLCons (kargsSameLen ka)

-- | A shift moves into a list lookup in range.
nthShift :: forall c ts ctx x en. SameLen ts ctx -> LookupEntry ctx x en -> shiftTy c (nthTy ts x) :~: nthTy (shiftTys c ts) x
nthShift (SLCons _) EHere = Refl
nthShift (SLCons sl) (EThere l) = nthShift @c sl l
nthShift SLNil l = case l of {}

-- | 'shiftTy' on a list with an added type.
shiftTysSnoc ::
    foreach (c :: Nat) (us :: List Ty) (t :: Ty) ->
    shiftTys c (snocTy us t) :~: snocTy (shiftTys c us) (shiftTy c t)
shiftTysSnoc _ [] _ = Refl
shiftTysSnoc c (_ : us) t = case shiftTysSnoc c us t of
    Refl -> Refl

-- | A shift moves into the instantiation of a well-kinded field type.
shiftParams ::
    forall c sig ctx f k.
    foreach (ts :: List Ty) ->
    SameLen ts ctx ->
    HasKind sig ctx f k ->
    shiftTy c (substParams ts f) :~: substParams (shiftTys c ts) f
shiftParams _ sl (KVarT l) = nthShift @c sl l
shiftParams _ sl (KVarR l) = nthShift @c sl l
shiftParams ts sl (KArr ka kb) = case shiftParams @c ts sl ka of
    Refl -> case shiftParams @c ts sl kb of
        Refl -> Refl
shiftParams ts sl (KAll _ kb) = case shiftShiftTys (LeZero :: Le Zero c) ts of
    Refl -> case shiftParams @(Succ c) (TVar Zero : shiftTys Zero ts) (SLCons (sameLenShift @Zero sl)) kb of
        Refl -> Refl
shiftParams ts sl (KPi _ kb) = case shiftShiftTys (LeZero :: Le Zero c) ts of
    Refl -> case shiftParams @(Succ c) (TVar Zero : shiftTys Zero ts) (SLCons (sameLenShift @Zero sl)) kb of
        Refl -> Refl
shiftParams ts sl (KCoArr k1 k2 kb) = case shiftParams @c ts sl k1 of
    Refl -> case shiftParams @c ts sl k2 of
        Refl -> case shiftShiftTys (LeZero :: Le Zero c) ts of
            Refl -> case shiftParams @(Succ c) (TVar Zero : shiftTys Zero ts) (SLCons (sameLenShift @Zero sl)) kb of
                Refl -> Refl
shiftParams ts sl (KCon _ ka) = case shiftParamsArgs @c ts sl ka of
    Refl -> Refl
shiftParams ts sl (KPro _ _ kf) = case shiftParamsKFields @c ts sl kf of
    Refl -> Refl

-- | 'shiftParams' on the arguments of a datatype.
shiftParamsArgs ::
    forall c sig ctx us ks.
    foreach (ts :: List Ty) ->
    SameLen ts ctx ->
    KArgs sig ctx us ks ->
    shiftTys c (substParamsList ts us) :~: substParamsList (shiftTys c ts) us
shiftParamsArgs _ _ KArgsNil = Refl
shiftParamsArgs ts sl (KArgsCons k ka) = case shiftParams @c ts sl k of
    Refl -> case shiftParamsArgs @c ts sl ka of
        Refl -> Refl

-- | 'shiftParams' on the index terms of a promoted constructor.
shiftParamsKFields ::
    forall c sig ctx us fs.
    foreach (ts :: List Ty) ->
    SameLen ts ctx ->
    KFields sig ctx us fs ->
    shiftTys c (substParamsList ts us) :~: substParamsList (shiftTys c ts) us
shiftParamsKFields _ _ KFieldsNil = Refl
shiftParamsKFields ts sl (KFieldsCons k kf) = case shiftParams @c ts sl k of
    Refl -> case shiftParamsKFields @c ts sl kf of
        Refl -> Refl

-- | 'shiftParams' on the field types of a constructor.
shiftParamsList :: forall c sig ctx fs. foreach (ts :: List Ty) -> SameLen ts ctx -> WfFields sig ctx fs -> shiftTys c (substParamsList ts fs) :~: substParamsList (shiftTys c ts) fs
shiftParamsList _ _ WfFieldsNil = Refl
shiftParamsList ts sl (WfFieldsCons k wf) = case shiftParams @c ts sl k of
    Refl -> case shiftParamsList @c ts sl wf of
        Refl -> Refl

-- | The same as 'shiftParamsList'.
shiftParamsFields :: forall c sig ctx fs. foreach (ts :: List Ty) -> SameLen ts ctx -> WfFields sig ctx fs -> shiftTys c (substParamsList ts fs) :~: substParamsList (shiftTys c ts) fs
shiftParamsFields = shiftParamsList @c

-- | A shift moves into a function type with many arguments.
arrowsShiftFields ::
    forall c r ts sig ctx fs.
    WfFields sig ctx fs ->
    shiftTy c (arrows (substParamsList ts fs) r) :~: arrows (shiftTys c (substParamsList ts fs)) (shiftTy c r)
arrowsShiftFields WfFieldsNil = Refl
arrowsShiftFields (WfFieldsCons _ wf) = case arrowsShiftFields @c @r @ts wf of
    Refl -> Refl

-- | A shift moves into the type of an alternative of a retained match.
shiftAltTy ::
    forall d j sig fs.
    foreach (c :: Nat) ->
    IdxFields sig fs ->
    foreach (i :: Ty) (r :: Ty) (acc :: List Ty) ->
    shiftTy c (altTy fs i d j r acc) :~: altTy fs (shiftTy c i) d j (shiftTy c r) (shiftTys c acc)
shiftAltTy c IdxFieldsNil _ r _ = case shiftShiftTy (LeZero :: Le Zero c) r of
    Refl -> Refl
shiftAltTy c (IdxFieldsCons _ fs) i r acc =
    case shiftAltTy @d @j (Succ c) fs (shiftTy Zero i) (shiftTy Zero r) (snocTy (shiftTys Zero acc) (TVar Zero)) of
        Refl -> case shiftShiftTy (LeZero :: Le Zero c) i of
            Refl -> case shiftShiftTy (LeZero :: Le Zero c) r of
                Refl -> case shiftTysSnoc (Succ c) (shiftTys Zero acc) (TVar Zero) of
                    Refl -> case shiftShiftTys (LeZero :: Le Zero c) acc of
                        Refl -> Refl

-- | Weakening for kinding.
kindWk ::
    forall c en g' k sig.
    foreach (g :: List Entry) (t :: Ty) ->
    Insert c en g g' ->
    HasKind sig g t k ->
    HasKind sig g' (shiftTy c t) k
kindWk g (TVar _) ins (KVarT l) = KVarT (lookupWk g ins l)
kindWk g (TVar _) ins (KVarR l) = KVarR (lookupWk g ins l)
kindWk g (TArr a b) ins (KArr ka kb) = KArr (kindWk g a ins ka) (kindWk g b ins kb)
kindWk g (TAll k b) ins (KAll wk kb) = KAll wk (kindWk (EType k : g) b (InsS ins) kb)
kindWk g (TPi (TCon d []) b) ins (KPi idx kb) = KPi idx (kindWk (ERet (TCon d []) : g) b (InsS ins) kb)
kindWk _ (TPi (TCon _ (_ : _)) _) _ k = case k of {}
kindWk _ (TPi (TVar _) _) _ k = case k of {}
kindWk _ (TPi (TArr _ _) _) _ k = case k of {}
kindWk _ (TPi (TAll _ _) _) _ k = case k of {}
kindWk _ (TPi (TPi _ _) _) _ k = case k of {}
kindWk _ (TPi (TCoArr _ _ _) _) _ k = case k of {}
kindWk _ (TPi (TPro _ _ _) _) _ k = case k of {}
kindWk g (TCoArr t1 t2 b) ins (KCoArr k1 k2 kb) =
    KCoArr (kindWk g t1 ins k1) (kindWk g t2 ins k2) (kindWk (ECoer t1 t2 : g) b (InsS ins) kb)
kindWk g (TCon _ ts) ins (KCon l ka) = KCon l (kargsWk g ts ins ka)
kindWk g (TPro _ _ ts) ins (KPro l lc kf) = KPro l lc (kfieldsWk g ts ins kf)

-- | 'kindWk' on the arguments of a datatype.
kargsWk ::
    forall c en g' ks sig.
    foreach (g :: List Entry) (ts :: List Ty) ->
    Insert c en g g' ->
    KArgs sig g ts ks ->
    KArgs sig g' (shiftTys c ts) ks
kargsWk _ [] _ KArgsNil = KArgsNil
kargsWk g (t : ts) ins (KArgsCons k ka) = KArgsCons (kindWk g t ins k) (kargsWk g ts ins ka)

-- | 'kindWk' on the index terms of a promoted constructor.
kfieldsWk ::
    forall c en g' fs sig.
    foreach (g :: List Entry) (ts :: List Ty) ->
    Insert c en g g' ->
    KFields sig g ts fs ->
    KFields sig g' (shiftTys c ts) fs
kfieldsWk _ [] _ KFieldsNil = KFieldsNil
kfieldsWk g (t : ts) ins (KFieldsCons k kf) = KFieldsCons (kindWk g t ins k) (kfieldsWk g ts ins kf)

-- | Weakening for coercions.
coWk ::
    forall c en g' co t1 t2 sig.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (shiftCo c co) (shiftTy c t1) (shiftTy c t2)
coWk _ _ CRefl = CRefl
coWk g ins (CSym k) = CSym (coWk g ins k)
coWk g ins (CTrans k1 k2) = CTrans (coWk g ins k1) (coWk g ins k2)
coWk g ins (CVar l) = CVar (lookupWk g ins l)
coWk g ins (CCon ks) = CCon (coArgsWk g ins ks)
coWk g ins (CPro ks) = CPro (coArgsWk g ins ks)

-- | 'coWk' on each coercion of a list.
coArgsWk ::
    forall c en g' kos ts1 ts2 sig.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    CoArgs sig g kos ts1 ts2 ->
    CoArgs sig g' (shiftCos c kos) (shiftTys c ts1) (shiftTys c ts2)
coArgsWk _ _ CoArgsNil = CoArgsNil
coArgsWk g ins (CoArgsCons k ks) = CoArgsCons (coWk g ins k) (coArgsWk g ins ks)

-- | Weakening for index terms.
reflWk ::
    forall c en g' e i.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    Reflect g e i ->
    Reflect g' (shiftE c e) (shiftTy c i)
reflWk g ins (RVar l) = RVar (lookupWk g ins l)
reflWk g ins (RCon rs) = RCon (reflsWk g ins rs)

-- | 'reflWk' on each expression of a list.
reflsWk ::
    forall c en g' es is.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    Reflects g es is ->
    Reflects g' (shiftEs c es) (shiftTys c is)
reflsWk _ _ RNil = RNil
reflsWk g ins (RCons r rs) = RCons (reflWk g ins r) (reflsWk g ins rs)

-- | Weakening for typing.
tyWk ::
    forall en g' r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (e :: Expr) ->
    Insert c en g g' ->
    HasType sig g e r ->
    HasType sig g' (shiftE c e) (shiftTy c r)
tyWk _ _ _ g (EVar _) ins (TyVar l) = TyVar (lookupWk g ins l)
tyWk _ _ _ g (EVar _) ins (TyVarR l) = TyVarR (lookupWk g ins l)
tyWk sig ws c g (ELam a body) ins (TyLam ka db) = case typeOfD sig (ETerm a : g) body db of
    IsTy b -> case shiftInstTy Zero c LeZero (TCon Zero []) b of
        Refl -> TyLam (kindWk g a ins ka) (tyWk sig ws (Succ c) (ETerm a : g) body (InsS ins) db)
tyWk sig ws c g (ELamR (TCon d []) body) ins (TyLamR idx db) =
    TyLamR idx (tyWk sig ws (Succ c) (ERet (TCon d []) : g) body (InsS ins) db)
tyWk _ _ _ _ (ELamR (TCon _ (_ : _)) _) _ der = case der of {}
tyWk _ _ _ _ (ELamR (TVar _) _) _ der = case der of {}
tyWk _ _ _ _ (ELamR (TArr _ _) _) _ der = case der of {}
tyWk _ _ _ _ (ELamR (TAll _ _) _) _ der = case der of {}
tyWk _ _ _ _ (ELamR (TPi _ _) _) _ der = case der of {}
tyWk _ _ _ _ (ELamR (TCoArr _ _ _) _) _ der = case der of {}
tyWk _ _ _ _ (ELamR (TPro _ _ _) _) _ der = case der of {}
tyWk sig ws c g (EApp f e) ins (TyApp df de) = TyApp (tyWk sig ws c g f ins df) (tyWk sig ws c g e ins de)
tyWk sig ws c g (EApp f e) ins (TyAppR df de re) = case piBody (typeOfD sig g f df) of
    IsTy b -> case reflectEq re of
        Refl -> case shiftInstTy Zero c LeZero (reflect e) b of
            Refl -> TyAppR (tyWk sig ws c g f ins df) (tyWk sig ws c g e ins de) (reflWk g ins re)
tyWk sig ws c g (ETLam k body) ins (TyTLam wk db) = TyTLam wk (tyWk sig ws (Succ c) (EType k : g) body (InsS ins) db)
tyWk sig ws c g (ETApp e t) ins (TyTApp de kt) = case allBody (typeOfD sig g e de) of
    IsTy b -> case shiftInstTy Zero c LeZero t b of
        Refl -> TyTApp (tyWk sig ws c g e ins de) (kindWk g t ins kt)
tyWk sig ws c g (ECoLam t1 t2 body) ins (TyCoLam k1 k2 db) =
    TyCoLam (kindWk g t1 ins k1) (kindWk g t2 ins k2) (tyWk sig ws (Succ c) (ECoer t1 t2 : g) body (InsS ins) db)
tyWk sig ws c g (ECoApp f _) ins (TyCoApp df dco) = case coArrBody (typeOfD sig g f df) of
    IsTy b -> case shiftInstTy Zero c LeZero (TCon Zero []) b of
        Refl -> TyCoApp (tyWk sig ws c g f ins df) (coWk g ins dco)
tyWk sig ws c g (ECast e co) ins (TyCast de dco kt) = case coEnds g co dco of
    IsTy2 _ t2 -> TyCast (tyWk sig ws c g e ins de) (coWk g ins dco) (kindWk g t2 ins kt)
tyWk sig ws c g (ECon _ _ ts es) ins (TyCon l lc ka args) =
    case shiftParamsFields @c ts (kargsSameLen ka) (wfConAt (wfDeclAt ws l) lc) of
        Refl -> TyCon l lc (kargsWk g ts ins ka) (argsWk sig ws c g es ins args)
tyWk sig ws c g (ECase e r alts) ins (TyCase de l ka kr ok) = case conArgs (typeOfD sig g e de) of
    IsTys ts ->
        TyCase
            (tyWk sig ws c g e ins de)
            l
            (kargsWk g ts ins ka)
            (kindWk g r ins kr)
            (altsWk sig ws c g alts ts r ins (wfDeclAt ws l) (kargsSameLen ka) ok)
tyWk sig ws c g (ECaseR e r alts) ins (TyCaseR de idx l re kr ok) = case reflectEq re of
    Refl ->
        TyCaseR
            (tyWk sig ws c g e ins de)
            idx
            l
            (reflWk g ins re)
            (kindWk g r ins kr)
            (altsRWk sig ws c g alts (reflect e) r ins (idxConsOf idx l) ok)
tyWk sig ws c g (ELet a e b) ins (TyLet ka de db) = case typeOfD sig (ETerm a : g) b db of
    IsTy r -> case shiftInstTy Zero c LeZero (TCon Zero []) r of
        Refl -> TyLet (kindWk g a ins ka) (tyWk sig ws c g e ins de) (tyWk sig ws (Succ c) (ETerm a : g) b (InsS ins) db)
tyWk sig ws c g (EFix a e) ins (TyFix ka de) = case shiftShiftTy (LeZero :: Le Zero c) a of
    Refl -> TyFix (kindWk g a ins ka) (tyWk sig ws (Succ c) (ETerm a : g) e (InsS ins) de)

-- | 'tyWk' on the arguments of a constructor.
argsWk ::
    forall en g' ts.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (es :: List Expr) ->
    Insert c en g g' ->
    ArgsOk sig g es ts ->
    ArgsOk sig g' (shiftEs c es) (shiftTys c ts)
argsWk _ _ _ _ [] _ ArgsNil = ArgsNil
argsWk sig ws c g (e : es) ins (ArgsCons d ds) = ArgsCons (tyWk sig ws c g e ins d) (argsWk sig ws c g es ins ds)

-- | 'tyWk' on the alternatives of an ordinary match.
altsWk ::
    forall en g' cs ctx.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (alts :: List Expr) (ts :: List Ty) (r :: Ty) ->
    Insert c en g g' ->
    WfCons sig ctx cs ->
    SameLen ts ctx ->
    AltsOk sig g alts cs ts r ->
    AltsOk sig g' (shiftEs c alts) cs (shiftTys c ts) (shiftTy c r)
altsWk _ _ _ _ [] _ _ _ _ _ AltsNil = AltsNil
altsWk sig ws c g (alt : alts) ts r ins (WfConsCons wf wc) sl (AltsCons d ds) =
    case arrowsShiftFields @c @r @ts wf of
        Refl -> case shiftParamsFields @c ts sl wf of
            Refl -> AltsCons (tyWk sig ws c g alt ins d) (altsWk sig ws c g alts ts r ins wc sl ds)
altsWk _ _ _ _ (_ : _) _ _ _ WfConsNil _ ok = case ok of {}

-- | 'tyWk' on the alternatives of a retained match.
altsRWk ::
    forall en g' cs d j.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (c :: Nat) (g :: List Entry) (alts :: List Expr) (i :: Ty) (r :: Ty) ->
    Insert c en g g' ->
    IdxCons sig cs ->
    AltsROk sig g alts cs i d j r ->
    AltsROk sig g' (shiftEs c alts) cs (shiftTy c i) d j (shiftTy c r)
altsRWk _ _ _ _ [] _ _ _ _ AltsRNil = AltsRNil
altsRWk sig ws c g (alt : alts) i r ins (IdxConsCons fs ic) (AltsRCons d ds) =
    case shiftAltTy @d @j c fs i r [] of
        Refl -> AltsRCons (tyWk sig ws c g alt ins d) (altsRWk sig ws c g alts i r ins ic ds)
altsRWk _ _ _ _ (_ : _) _ _ _ IdxConsNil ok = case ok of {}
