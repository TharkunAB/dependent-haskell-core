{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Preservation for the second kernel: a step keeps the type of a closed
expression. The push of a cast into a constructor (Pico: @S_KPush@,
section 5.9) and the removal of a cast from a lambda use consistency
("DHCore.Dep.Complete"). See Note [Preservation of the push].
-}
module DHCore.Dep.Preserve (
    CoEndsOk (..),
    coEndsOk (..),
    lamRigid (..),
    stepReflect (..),
    preserve (..),
) where

import DHCore.Dep.Agree (JoinCon (..), Rigid (..), closedCon, closedFun)
import DHCore.Dep.Context
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (freshIndepTy)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Meta (appendSnoc, applyAlt, applyArgsTyping, applyGAlt, slotsOkArgs)
import DHCore.Dep.Sig (appendKinds, fieldsOfUnique, galtTy, lookupUnique, slotOrder (..), slotsTys)
import DHCore.Dep.Step
import DHCore.Dep.StepLemmas (applyOrdSlotOrder, applySlotsFields, pushEsOrdSlotOrder, pushKosOrdSlotOrder)
import DHCore.Dep.Subst
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Preservation of the push]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The step 'SPush' takes a cast with a closed coercion @co@ from a
constructor @ECon d j ts ord xs kos es@ to the constructor at the right
type of @co@ (Note [The push into a GADT constructor] in
"DHCore.Dep.Step"). Consistency ('closedCon') gives that the right type of
@co@ is a datatype type @TCon d ts2@, and 'coEndsOk' gives that 'coRight'
computes it, so the step gives the constructor the arguments @ts2@ and
the same existential types @xs@. Each slot type is first order in the
parameters and the existential slots before it (Note [First-order field
types] in "DHCore.Dep.Sig"), so 'CField' types the coercion of each slot
at the full arguments, and 'substParamsAppend' takes it to the arguments
before the slot. 'pushSlotsOk' walks the telescope once. It casts each
field, with 'paramsKind' for the kind of its type at the new arguments,
and it rebuilds each equation coercion. A 'Drop' gives the position of
each slot type.
-}

-- | The position of a lookup, as the result of 'nthMay'.
lookupNthMay :: Lookup xs k x -> nthMay xs k :~: Just x
lookupNthMay Here = Refl
lookupNthMay (There l) = case lookupNthMay l of
    Refl -> Refl

-- | 'coLeft' and 'coRight' compute the types of a closed coercion.
type CoEndsOk :: Sig -> Co -> Ty -> Ty -> Type
data CoEndsOk sig co t1 t2 where
    CoEndsOk :: coLeft sig co :~: Just t1 -> coRight sig co :~: Just t2 -> CoEndsOk sig co t1 t2

-- | 'CoEndsOk' on each coercion of a list.
type CoEndsArgsOk :: Sig -> List Co -> List Ty -> List Ty -> Type
data CoEndsArgsOk sig kos ts1 ts2 where
    CoEndsArgsOk :: coLefts sig kos :~: Just ts1 -> coRights sig kos :~: Just ts2 -> CoEndsArgsOk sig kos ts1 ts2

-- | The types of a closed coercion are the results of 'coLeft' and 'coRight'.
coEndsOk :: CoHas sig [] co t1 t2 -> CoEndsOk sig co t1 t2
coEndsOk CRefl = CoEndsOk Refl Refl
coEndsOk (CSym c) = case coEndsOk c of
    CoEndsOk l r -> CoEndsOk r l
coEndsOk (CTrans c1 c2) = case coEndsOk c1 of
    CoEndsOk l _ -> case coEndsOk c2 of
        CoEndsOk _ r -> CoEndsOk l r
coEndsOk (CVar l) = case l of {}
coEndsOk (CCon cs) = case coEndsArgsOk cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk (CPro cs) = case coEndsArgsOk cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk (CStep _ _) = CoEndsOk Refl Refl
coEndsOk (CCall cs) = case coEndsArgsOk cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk (CNthCon c l1 l2) = case coEndsOk c of
    CoEndsOk Refl Refl -> case lookupNthMay l1 of
        Refl -> case lookupNthMay l2 of
            Refl -> CoEndsOk Refl Refl
coEndsOk (CNthPro c l1 l2) = case coEndsOk c of
    CoEndsOk Refl Refl -> case lookupNthMay l1 of
        Refl -> case lookupNthMay l2 of
            Refl -> CoEndsOk Refl Refl
coEndsOk (CField c ld lc lf _) = case coEndsOk c of
    CoEndsOk Refl Refl -> case lookupNthMay ld of
        Refl -> case lookupNthMay lc of
            Refl -> case lookupNthMay lf of
                Refl -> CoEndsOk Refl Refl

-- | 'coEndsOk' on each coercion of a list.
coEndsArgsOk :: CoArgs sig [] kos ts1 ts2 -> CoEndsArgsOk sig kos ts1 ts2
coEndsArgsOk CoArgsNil = CoEndsArgsOk Refl Refl
coEndsArgsOk (CoArgsCons c cs) = case coEndsOk c of
    CoEndsOk Refl Refl -> case coEndsArgsOk cs of
        CoEndsArgsOk Refl Refl -> CoEndsArgsOk Refl Refl

-- | A type variable of the parameter context of a declaration.
type ParamAt :: List Kind -> Nat -> Entry -> Type
data ParamAt ks x en where
    ParamAt :: Lookup ks x k -> ParamAt ks x (EType k)

-- | The parameter context of a declaration holds only type variables.
lookupParam :: foreach (ks :: List Kind) -> LookupEntry (paramCtx ks) x en -> ParamAt ks x en
lookupParam (_ : _) EHere = ParamAt Here
lookupParam (_ : ks) (EThere l) = case lookupParam ks l of
    ParamAt lk -> ParamAt (There lk)
lookupParam [] l = case l of {}

-- | The kind of an argument of a datatype type.
kargsAt :: KArgs sig g ts ks -> Lookup ks p k -> HasKind sig g (nthTy ts p) k
kargsAt (KArgsCons kt _) Here = kt
kargsAt (KArgsCons _ ka) (There l) = kargsAt ka l
kargsAt KArgsNil l = case l of {}

{- | A first-order field type at well-kinded arguments is well kinded. See
Note [Preservation of the push].
-}
paramsKind ::
    forall sig g ts f k.
    foreach (ks :: List Kind) ->
    KArgs sig g ts ks ->
    FoField f ->
    HasKind sig (paramCtx ks) f k ->
    HasKind sig g (substParams ts f) k
paramsKind ks ka (FoVar _) (KVarT l) = case lookupParam ks l of
    ParamAt lk -> kargsAt ka lk
paramsKind ks _ (FoVar _) (KVarR l _) = case lookupParam ks l of {}
paramsKind ks _ (FoVar _) (KVarTR l) = case lookupParam ks l of {}
paramsKind ks _ (FoVar _) (KVarO l _) = case lookupParam ks l of {}
paramsKind ks ka (FoCon fos) (KCon l ka') = KCon l (paramsKArgs ks ka fos ka')
paramsKind ks ka (FoPro fos) (KPro l lc fo kf) = KPro l lc fo (paramsKFields ks ka fos kf)

-- | 'paramsKind' on the arguments of a datatype.
paramsKArgs ::
    forall sig g ts us ks'.
    foreach (ks :: List Kind) ->
    KArgs sig g ts ks ->
    FoFields us ->
    KArgs sig (paramCtx ks) us ks' ->
    KArgs sig g (substParamsList ts us) ks'
paramsKArgs _ _ FoNil KArgsNil = KArgsNil
paramsKArgs ks ka (FoCons fo fos) (KArgsCons k ka') = KArgsCons (paramsKind ks ka fo k) (paramsKArgs ks ka fos ka')

-- | 'paramsKind' on the index terms of a promoted constructor.
paramsKFields ::
    forall sig g ts us fs.
    foreach (ks :: List Kind) ->
    KArgs sig g ts ks ->
    FoFields us ->
    KFields sig (paramCtx ks) us fs ->
    KFields sig g (substParamsList ts us) fs
paramsKFields _ _ FoNil KFieldsNil = KFieldsNil
paramsKFields ks ka (FoCons fo fos) (KFieldsCons k kf) = KFieldsCons (paramsKind ks ka fo k) (paramsKFields ks ka fos kf)

-- | @Drop k xs ys@: @ys@ is @xs@ without its first @k@ elements.
type Drop :: Nat -> List Ty -> List Ty -> Type
data Drop k xs ys where
    DZ :: Drop Zero xs xs
    DS :: Drop k xs ys -> Drop (Succ k) (x : xs) ys

-- | The first element after a 'Drop' is at its position.
dropLookup :: Drop k xs (y : ys) -> Lookup xs k y
dropLookup DZ = Here
dropLookup (DS d) = There (dropLookup d)

-- | Drop one more element.
dropNext :: Drop k xs (y : ys) -> Drop (Succ k) xs ys
dropNext DZ = DS DZ
dropNext (DS d) = DS (dropNext d)

-- | The element at a kinded position does not change under an append.
nthAppendKArgs ::
    foreach (env :: List Ty) (rest :: List Ty) ->
    KArgs sig g env ks ->
    Lookup ks p k ->
    nthTy env p :~: nthTy (appendTys env rest) p
nthAppendKArgs (_ : _) _ (KArgsCons _ _) Here = Refl
nthAppendKArgs (_ : env) rest (KArgsCons _ ka) (There l) = nthAppendKArgs env rest ka l
nthAppendKArgs _ _ KArgsNil l = case l of {}

{- | A first-order slot type does not change when the environment grows at
the end: it mentions only the parameters and the existential slots before
it. See Note [Preservation of the push].
-}
substParamsAppend ::
    foreach (ks :: List Kind) (env :: List Ty) (rest :: List Ty) (f :: Ty) ->
    KArgs sig g env ks ->
    FoField f ->
    HasKind sig (paramCtx ks) f k ->
    substParams env f :~: substParams (appendTys env rest) f
substParamsAppend ks env rest (TVar _) ka (FoVar _) (KVarT l) = case lookupParam ks l of
    ParamAt lk -> nthAppendKArgs env rest ka lk
substParamsAppend ks _ _ (TVar _) _ (FoVar _) (KVarR l _) = case lookupParam ks l of {}
substParamsAppend ks _ _ (TVar _) _ (FoVar _) (KVarTR l) = case lookupParam ks l of {}
substParamsAppend ks _ _ (TVar _) _ (FoVar _) (KVarO l _) = case lookupParam ks l of {}
substParamsAppend ks env rest (TCon _ us) ka (FoCon fos) (KCon _ ka') =
    case substParamsListAppend ks env rest us ka fos ka' of
        Refl -> Refl
substParamsAppend ks env rest (TPro _ _ us) ka (FoPro fos) (KPro _ _ _ kf) =
    case substParamsFieldsAppend ks env rest us ka fos kf of
        Refl -> Refl

-- | 'substParamsAppend' on the arguments of a datatype.
substParamsListAppend ::
    foreach (ks :: List Kind) (env :: List Ty) (rest :: List Ty) (us :: List Ty) ->
    KArgs sig g env ks ->
    FoFields us ->
    KArgs sig (paramCtx ks) us ks' ->
    substParamsList env us :~: substParamsList (appendTys env rest) us
substParamsListAppend _ _ _ [] _ FoNil KArgsNil = Refl
substParamsListAppend ks env rest (u : us) ka (FoCons fo fos) (KArgsCons k ka') =
    case substParamsAppend ks env rest u ka fo k of
        Refl -> case substParamsListAppend ks env rest us ka fos ka' of
            Refl -> Refl

-- | 'substParamsAppend' on the index terms of a promoted constructor.
substParamsFieldsAppend ::
    foreach (ks :: List Kind) (env :: List Ty) (rest :: List Ty) (us :: List Ty) ->
    KArgs sig g env ks ->
    FoFields us ->
    KFields sig (paramCtx ks) us fs ->
    substParamsList env us :~: substParamsList (appendTys env rest) us
substParamsFieldsAppend _ _ _ [] _ FoNil KFieldsNil = Refl
substParamsFieldsAppend ks env rest (u : us) ka (FoCons fo fos) (KFieldsCons k kf) =
    case substParamsAppend ks env rest u ka fo k of
        Refl -> case substParamsFieldsAppend ks env rest us ka fos kf of
            Refl -> Refl

-- | The parameter context of kinds with one more kind at the end.
paramCtxSnoc ::
    foreach (ks :: List Kind) (k :: Kind) ->
    paramCtx (appendKinds ks (k : [])) :~: snocEntry (paramCtx ks) (EType k)
paramCtxSnoc [] _ = Refl
paramCtxSnoc (_ : ks) k = case paramCtxSnoc ks k of
    Refl -> Refl

-- | The arguments at kinds with one more kind at the end.
kargsSnocAppend ::
    foreach (ts :: List Ty) ->
    KArgs sig g ts ks ->
    foreach (t :: Ty) (k :: Kind) ->
    HasKind sig g t k ->
    KArgs sig g (snocTy ts t) (appendKinds ks (k : []))
kargsSnocAppend [] KArgsNil _ _ kt = KArgsCons kt KArgsNil
kargsSnocAppend (_ : ts) (KArgsCons ku ka) t k kt = KArgsCons ku (kargsSnocAppend ts ka t k kt)

-- | An append equality at one more type at the end of the first list.
snocAppendEq ::
    foreach (env :: List Ty) (x :: Ty) (rest :: List Ty) ->
    appendTys env (x : rest) :~: full ->
    appendTys (snocTy env x) rest :~: full
snocAppendEq env x rest eq = case appendSnoc env x rest of
    Refl -> eq

{- | The pushed arguments of a constructor. See Note [Preservation of the
push]. The environments @env@ and @env2@ hold the types of the parameters
and of the existential slots before the current slot, at the old and at
the new type arguments. A slot type is first order in them, so
'substParamsAppend' takes its instantiations to the full environments of
'CField'.
-}
pushSlotsOk ::
    forall sig d ts ts2 ks cs j co.
    foreach (allSlots :: List Slot) (slots :: List Slot) (xsAll :: List Ty) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (pks :: List Kind) (k :: Nat) ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys slots) ->
    appendTys env xs :~: appendTys ts xsAll ->
    appendTys env2 xs :~: appendTys ts2 xsAll ->
    KArgs sig [] env pks ->
    KArgs sig [] env2 pks ->
    WfSlots sig (paramCtx pks) slots ->
    SlotsOk sig [] slots xs kos es env ->
    SlotsOk sig [] slots xs (pushKos slots j co xsAll k kos es) (pushEs slots j co xsAll k kos es) env2
pushSlotsOk _ [] _ [] [] [] _ _ _ _ _ _ _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOk _ [] _ (_ : _) kos es env env2 pks k dco ld lc dr eq eq2 ka ka2 wf ok = case ok of {}
pushSlotsOk _ [] _ [] (_ : _) es env env2 pks k dco ld lc dr eq eq2 ka ka2 wf ok = case ok of {}
pushSlotsOk _ [] _ [] [] (_ : _) env env2 pks k dco ld lc dr eq eq2 ka ka2 wf ok = case ok of {}
pushSlotsOk allSlots (s0 : slots) xsAll xs kos es env env2 pks k dco ld lc dr eq eq2 ka ka2 wf ok = case s0 of
    SEx k0 -> pushEx allSlots k0 slots xsAll xs kos es env env2 pks k dco ld lc dr eq eq2 ka ka2 wf ok
    SEq (MkEqn l0 rt0) -> pushEq allSlots l0 rt0 slots xsAll xs kos es env env2 pks k dco ld lc dr eq eq2 ka ka2 wf ok
    SField f0 -> pushField allSlots f0 slots xsAll xs kos es env env2 pks k dco ld lc dr eq eq2 ka ka2 wf ok

-- | 'pushSlotsOk' at an existential slot: the existential types do not change.
pushEx ::
    forall sig d ts ts2 ks cs j co.
    foreach (allSlots :: List Slot) (k0 :: Kind) (slots :: List Slot) (xsAll :: List Ty) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (pks :: List Kind) (k :: Nat) ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys (SEx k0 : slots)) ->
    appendTys env xs :~: appendTys ts xsAll ->
    appendTys env2 xs :~: appendTys ts2 xsAll ->
    KArgs sig [] env pks ->
    KArgs sig [] env2 pks ->
    WfSlots sig (paramCtx pks) (SEx k0 : slots) ->
    SlotsOk sig [] (SEx k0 : slots) xs kos es env ->
    SlotsOk sig [] (SEx k0 : slots) xs (pushKos (SEx k0 : slots) j co xsAll k kos es) (pushEs (SEx k0 : slots) j co xsAll k kos es) env2
pushEx allSlots k0 slots xsAll (x : xs) kos es env env2 pks k dco ld lc dr eq eq2 ka ka2 (WfSlotsEx _ wf) (SlotsEx kx rest) =
    case paramCtxSnoc pks k0 of
        Refl ->
            SlotsEx
                kx
                ( pushSlotsOk
                    allSlots
                    slots
                    xsAll
                    xs
                    kos
                    es
                    (snocTy env x)
                    (snocTy env2 x)
                    (appendKinds pks (k0 : []))
                    k
                    dco
                    ld
                    lc
                    dr
                    (snocAppendEq env x xs eq)
                    (snocAppendEq env2 x xs eq2)
                    (kargsSnocAppend env ka x k0 kx)
                    (kargsSnocAppend env2 ka2 x k0 kx)
                    wf
                    rest
                )

-- | 'pushSlotsOk' at an equation slot.
pushEq ::
    forall sig d ts ts2 ks cs j co.
    foreach (allSlots :: List Slot) (l0 :: Ty) (rt0 :: Ty) (slots :: List Slot) (xsAll :: List Ty) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (pks :: List Kind) (k :: Nat) ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys (SEq (MkEqn l0 rt0) : slots)) ->
    appendTys env xs :~: appendTys ts xsAll ->
    appendTys env2 xs :~: appendTys ts2 xsAll ->
    KArgs sig [] env pks ->
    KArgs sig [] env2 pks ->
    WfSlots sig (paramCtx pks) (SEq (MkEqn l0 rt0) : slots) ->
    SlotsOk sig [] (SEq (MkEqn l0 rt0) : slots) xs kos es env ->
    SlotsOk sig [] (SEq (MkEqn l0 rt0) : slots) xs (pushKos (SEq (MkEqn l0 rt0) : slots) j co xsAll k kos es) (pushEs (SEq (MkEqn l0 rt0) : slots) j co xsAll k kos es) env2
pushEq allSlots l rt slots xsAll xs (ko : kos) es env env2 pks k dco ld lc dr eq eq2 ka ka2 (WfSlotsEq kl kr fol for wf) (SlotsEq dk rest) =
    case substParamsAppend pks env xs l ka fol kl of
        Refl -> case substParamsAppend pks env xs rt ka for kr of
            Refl -> case substParamsAppend pks env2 xs l ka2 fol kl of
                Refl -> case substParamsAppend pks env2 xs rt ka2 for kr of
                    Refl -> case eq of
                        Refl -> case eq2 of
                            Refl ->
                                SlotsEq
                                    ( CTrans
                                        (CSym (CField dco ld lc (dropLookup dr) fol))
                                        (CTrans dk (CField dco ld lc (dropLookup (dropNext dr)) for))
                                    )
                                    (pushSlotsOk allSlots slots xsAll xs kos es env env2 pks (Succ (Succ k)) dco ld lc (dropNext (dropNext dr)) eq eq2 ka ka2 wf rest)

-- | 'pushSlotsOk' at a field slot.
pushField ::
    forall sig d ts ts2 ks cs j co.
    foreach (allSlots :: List Slot) (f0 :: Ty) (slots :: List Slot) (xsAll :: List Ty) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (pks :: List Kind) (k :: Nat) ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys (SField f0 : slots)) ->
    appendTys env xs :~: appendTys ts xsAll ->
    appendTys env2 xs :~: appendTys ts2 xsAll ->
    KArgs sig [] env pks ->
    KArgs sig [] env2 pks ->
    WfSlots sig (paramCtx pks) (SField f0 : slots) ->
    SlotsOk sig [] (SField f0 : slots) xs kos es env ->
    SlotsOk sig [] (SField f0 : slots) xs (pushKos (SField f0 : slots) j co xsAll k kos es) (pushEs (SField f0 : slots) j co xsAll k kos es) env2
pushField allSlots f slots xsAll xs kos (e : es) env env2 pks k dco ld lc dr eq eq2 ka ka2 (WfSlotsField kf fo wf) (SlotsField de rest) =
    case substParamsAppend pks env xs f ka fo kf of
        Refl -> case substParamsAppend pks env2 xs f ka2 fo kf of
            Refl -> case eq of
                Refl -> case eq2 of
                    Refl ->
                        SlotsField
                            (TyCast de (CField dco ld lc (dropLookup dr) fo) (paramsKind pks ka2 fo kf))
                            (pushSlotsOk allSlots slots xsAll xs kos es env env2 pks (Succ k) dco ld lc (dropNext dr) eq eq2 ka ka2 wf rest)

-- | The kinds of the parameters and then of the existentials.
kargsAppend :: KArgs sig g ts ks -> KArgs sig g xs xks -> KArgs sig g (appendTys ts xs) (appendKinds ks xks)
kargsAppend KArgsNil kx = kx
kargsAppend (KArgsCons k ka) kx = KArgsCons k (kargsAppend ka kx)

-- | The parameter kinds of a declaration, as a retained value.
kindsVal :: forall d ks cs. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Got ks
kindsVal sig ld = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkDecl ks' _ -> Got ks' Refl

-- | The type of a lambda value is a function type.
lamRigid :: LamValue v -> HasType sig g v t -> Rigid t
lamRigid LVLam TyLam{} = RigArr
lamRigid LVLamR TyLamR{} = RigPi
lamRigid LVTLam TyTLam{} = RigAll
lamRigid LVCoLam TyCoLam{} = RigCoArr

{- | An expression that steps is not a variable, a constructor or a type, so
its type form is 'TTm'.
-}
stepReflect :: forall sig e'. foreach (e :: Expr) -> Step sig e e' -> reflect e :~: TTm e
stepReflect (EVar _) st = case st of {}
stepReflect (ECon _ _ _ _ _ _ _) st = case st of {}
stepReflect (EAbsurd _ _) st = absurdNoStep st
stepReflect (ETy _) st = case st of {}
stepReflect (ELam _ _) _ = Refl
stepReflect (ELamR _ _) _ = Refl
stepReflect (EApp _ _) _ = Refl
stepReflect (ETLam _ _) _ = Refl
stepReflect (ETApp _ _) _ = Refl
stepReflect (ECoLam _ _ _) _ = Refl
stepReflect (ECoApp _ _) _ = Refl
stepReflect (ECast _ _) _ = Refl
stepReflect (ECase _ _ _) _ = Refl
stepReflect (ECaseR _ _ _ _ _) _ = Refl
stepReflect (ELet _ _ _) _ = Refl
stepReflect (EFix _ _) _ = Refl

-- | @Plus n m k@: @n + m = k@.
type Plus :: Nat -> Nat -> Nat -> Type
data Plus n m k where
    PlusZ :: Plus Zero m m
    PlusS :: Plus n (Succ m) k -> Plus (Succ n) m k

-- | A successor on the second argument moves to the result.
plusSuccR :: Plus n m k -> Plus n (Succ m) (Succ k)
plusSuccR PlusZ = PlusZ
plusSuccR (PlusS p) = PlusS (plusSuccR p)

-- | Zero is a right unit, for the position of a lookup.
plusZeroR :: Lookup xs n x -> Plus n Zero n
plusZeroR Here = PlusZ
plusZeroR (There l) = PlusS (plusSuccR (plusZeroR l))

-- | The alternative of constructor @i@ of an ordinary match.
altAt ::
    AltsOk sig g alts cs ts r ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i alt ->
    HasType sig g alt (galtTy slots ts r)
altAt AltsNil lc _ = case lc of {}
altAt (AltsCons d _) Here Here = d
altAt (AltsCons _ ok) (There lc) (There la) = altAt ok lc la

-- | The alternative of a retained match, with the fields of its constructor.
type AltRHit :: Sig -> List Entry -> Expr -> Ty -> Nat -> Nat -> Ty -> List Slot -> Type
data AltRHit sig g alt i d j r slots where
    AltRHit :: FieldsOf slots fs -> HasType sig g alt (altTy fs i d j r []) -> AltRHit sig g alt i d j r slots

{- | The alternative at position @n@ of a retained match whose alternatives
start at constructor @j0@: it is the alternative of constructor @n + j0@.
-}
altRAt ::
    AltsROk sig g alts cs i d j0 r ->
    Lookup alts n alt ->
    Lookup cs n (MkCon slots) ->
    Plus n j0 j ->
    AltRHit sig g alt i d j r slots
altRAt AltsRNil la _ _ = case la of {}
altRAt (AltsRCons fo d _) Here Here PlusZ = AltRHit fo d
altRAt (AltsRCons _ _ ok) (There la) (There lc) (PlusS p) = altRAt ok la lc p

-- | 'EAbsurd' does not step. See Note [Omitted alternatives] in "DHCore.Dep.Typing".
absurdNoStep :: Step sig (EAbsurd r co) e' -> a
absurdNoStep st = case st of {}

-- | A constructor of a declaration, as a retained value.
conVal :: forall d ks cs j con. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Lookup cs j con -> Got con
conVal sig ld lc = case lookupVal sig ld of
    Got decl Refl -> case decl of
        MkDecl _ cs' -> lookupVal cs' lc

-- | Preservation: a step keeps the type of a closed expression.
preserve ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Step sig e e' ->
    HasType sig [] e' a
preserve sig _ (EApp (ELam a body) e) (TyApp (TyLam _ db fr) de) SBeta =
    case freshIndepTy @(termRepl e) @('Repl (TCon Zero []) (CoRefl (TCon Zero [])) (ETy (TCon Zero []))) fr of
        Refl -> tySubst sig Zero [ETerm a] [] (CoRefl (TCon Zero [])) e body (SZ (IsEntry (ETerm a)) (HitTerm (IsExpr e) de)) db
preserve _ _ (EApp (ELam _ _) _) (TyAppR df _) SBeta = case df of {}
preserve sig _ (EApp (ELamR a body) e) (TyAppR (TyLamR _ db) de) SBetaR =
    tySubst sig Zero [ERet a] [] (CoRefl (TCon Zero [])) e body (SZ (IsEntry (ERet a)) (HitRet (IsExpr e) de)) db
preserve _ _ (EApp (ELamR _ _) _) (TyApp df _) SBetaR = case df of {}
preserve sig ws (EApp f _) (TyApp df de) (SAppL st) = TyApp (preserve sig ws f df st) de
preserve sig ws (EApp f _) (TyAppR df de) (SAppL st) = TyAppR (preserve sig ws f df st) de
preserve sig _ (ETApp (ETLam k body) t) (TyTApp (TyTLam _ db) kt) STBeta =
    tySubst sig Zero [EType k] [] (CoRefl (TCon Zero [])) (unreflect t) body (SZ (IsEntry (EType k)) (HitType (IsTy t) kt)) db
preserve sig ws (ETApp e _) (TyTApp de kt) (STAppL st) = TyTApp (preserve sig ws e de st) kt
preserve sig _ (ECoApp (ECoLam t1 t2 body) co) (TyCoApp (TyCoLam _ _ db) dco) SCoBeta =
    tySubst
        sig
        Zero
        [ECoer t1 t2]
        []
        co
        (ETy (TCon Zero []))
        body
        (SZ (IsEntry (ECoer t1 t2)) (HitCoer (IsCo co) dco))
        db
preserve sig ws (ECoApp f _) (TyCoApp df dco) (SCoAppL st) = TyCoApp (preserve sig ws f df st) dco
preserve sig ws (ECast e _) (TyCast de dco kt) (SCastCong st) = TyCast (preserve sig ws e de st) dco kt
preserve _ _ (ECast _ co) (TyCast dv dco _) (SCastLam lv) = case closedFun co dco (lamRigid lv dv) of
    Refl -> dv
preserve sig ws (ECast (ECon d j ts ord xs kos es) co) (TyCast (TyCon l lc ka0 slotsOk) dco kt) (SPush eq) =
    case closedCon co dco of
        JoinCon _ -> case conArgs (typeOfD sig [] (ECast (ECon d j ts ord xs kos es) co) (TyCast (TyCon l lc ka0 slotsOk) dco kt)) of
            IsTys ts2 Refl -> case coEndsOk dco of
                CoEndsOk _ Refl -> case eq of
                    Refl -> case kt of
                        KCon l' ka2 -> case lookupUnique l l' of
                            Refl -> case kindsVal sig l of
                                Got ks Refl -> case conVal sig l lc of
                                    Got con Refl -> case con of
                                        MkCon slots -> case pushKosOrdSlotOrder slots j co xs Zero kos es of
                                            Refl -> case pushEsOrdSlotOrder slots j co xs Zero kos es of
                                                Refl -> case wfConAt (wfDeclAt ws l) lc of
                                                    WfCon wf ->
                                                        TyCon
                                                            l
                                                            lc
                                                            ka2
                                                            (pushSlotsOk slots slots xs xs kos es ts ts2 ks Zero dco l lc DZ Refl Refl ka0 ka2 wf slotsOk)
preserve sig _ (ECase (ECon d i ts ord xs kos es) r alts) (TyCase (TyCon l' lc _ slotsOk) l _ _ ok) (SCase la) =
    case lookupUnique l l' of
        Refl -> case lookupVal alts la of
            Got alt Refl -> case conVal sig l lc of
                Got con Refl -> case con of
                    MkCon slots -> case applyOrdSlotOrder slots alt xs kos es of
                        Refl -> applyGAlt alt slots xs kos es ts r (altAt ok lc la) slotsOk
preserve sig ws (ECase e _ _) (TyCase de l ka kr ok) (SCaseScrut st) =
    TyCase (preserve sig ws e de st) l ka kr ok
preserve sig _ (ECaseR i (ECon d j [] ord [] [] es) co r alts) (TyCaseR (TyCon l' lc KArgsNil slotsOk) _ dco idx l _ ok) (SCaseR la) =
    case lookupUnique l l' of
        Refl -> case conVal sig l lc of
            Got con Refl -> case con of
                MkCon slots -> caseRPres sig i d j ord slots es co r alts slotsOk Refl dco idx l lc ok la
preserve sig ws (ECaseR _ (ELam a b) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ELam a b) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ELamR a b) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ELamR a b) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (EApp f x) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (EApp f x) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ETLam k b) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ETLam k b) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ETApp f t) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ETApp f t) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ECoLam t1 t2 b) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ECoLam t1 t2 b) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ECoApp f k) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ECoApp f k) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ECast x k) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ECast x k) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ECase x r' xs) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ECase x r' xs) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ECaseR i' x k r' xs) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ECaseR i' x k r' xs) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (ELet a x b) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (ELet a x b) st de ki dco idx l kr ok
preserve sig ws (ECaseR _ (EFix a x) _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    caseRScrut sig ws (EFix a x) st de ki dco idx l kr ok
preserve _ _ (ECaseR _ (EVar _) _ _ _) _ (SCaseRScrut st) = case st of {}
preserve _ _ (ECaseR _ (ECon _ _ [] _ [] [] _) _ _ _) _ (SCaseRScrut st) = valueNoStep VCon st
preserve _ _ (ECaseR _ (ECon _ _ (_ : _) _ _ _ _) _ _ _) _ (SCaseRScrut st) = valueNoStep VCon st
preserve _ _ (ECaseR _ (ECon _ _ [] _ (_ : _) _ _) _ _ _) _ (SCaseRScrut st) = valueNoStep VCon st
preserve _ _ (ECaseR _ (ECon _ _ [] _ [] (_ : _) _) _ _ _) _ (SCaseRScrut st) = valueNoStep VCon st
preserve _ _ (ECaseR _ (EAbsurd _ _) _ _ _) _ (SCaseRScrut st) = absurdNoStep st
preserve _ _ (ECaseR _ (ETy _) _ _ _) _ (SCaseRScrut st) = case st of {}
preserve sig _ (ELet a e b) (TyLet _ de db fr) SLet =
    case freshIndepTy @(termRepl e) @('Repl (TCon Zero []) (CoRefl (TCon Zero [])) (ETy (TCon Zero []))) fr of
        Refl -> tySubst sig Zero [ETerm a] [] (CoRefl (TCon Zero [])) e b (SZ (IsEntry (ETerm a)) (HitTerm (IsExpr e) de)) db
preserve sig _ (EFix a e) (TyFix ka de) SFix = case substShiftTy Zero (termRepl (EFix a e)) a of
    Refl ->
        tySubst
            sig
            Zero
            [ETerm a]
            []
            (CoRefl (TCon Zero []))
            (EFix a e)
            e
            (SZ (IsEntry (ETerm a)) (HitTerm (IsExpr (EFix a e)) (TyFix ka de)))
            de
preserve _ _ (EVar _) _ st = case st of {}
preserve _ _ (ELam _ _) _ st = case st of {}
preserve _ _ (ELamR _ _) _ st = case st of {}
preserve _ _ (ETLam _ _) _ st = case st of {}
preserve _ _ (ECoLam _ _ _) _ st = case st of {}
preserve _ _ (ECon _ _ _ _ _ _ _) _ st = case st of {}
preserve _ _ (EAbsurd _ _) _ st = absurdNoStep st
preserve _ _ (ETy _) d _ = case d of {}

{- | Preservation for the match step of a retained match, with a generic
scrutinee. See Note [Retained subterms in the step lemmas] in
"DHCore.Dep.StepLemmas".
-}
caseRPres ::
    forall cs alt.
    foreach (sig :: Sig) (i :: Ty) (d :: Nat) (j :: Nat) (ord :: List SlotTag) (slots :: List Slot) (es :: List Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    SlotsOk sig [] slots [] [] es [] ->
    ord :~: slotOrder slots ->
    CoHas sig [] co i (reflect (ECon d j [] ord [] [] es)) ->
    IdxDecl sig d ->
    Lookup sig d (MkDecl [] cs) ->
    Lookup cs j (MkCon slots) ->
    AltsROk sig [] alts cs i d Zero r ->
    Lookup alts j alt ->
    HasType sig [] (ECoApp (applyOrd ord alt [] [] es) co) r
caseRPres sig i d j ord slots es co r alts slotsOk Refl dco idx l lc ok la =
    case reflectFieldsOk ord es slotsOk Refl of
        Refl -> case lookupVal alts la of
            Got alt Refl -> case idxConsOf idx l of
                IdxConsOf _ ic -> case idxFieldsOfAt ic lc of
                    IdxFieldsOf foI ifs -> case altRAt ok la lc (plusZeroR la) of
                        AltRHit fo dalt -> case fieldsOfUnique fo foI of
                            Refl -> case applyOrdSlotOrder slots alt [] [] es of
                                Refl -> case applySlotsFields slots alt es slotsOk of
                                    Refl -> case substShiftTy Zero (coerRepl co) r of
                                        Refl ->
                                            TyCoApp
                                                (applyAlt ifs alt i d j r [] dalt (slotsOkArgs es fo slotsOk) es Refl)
                                                dco

{- | Preservation for a step of the scrutinee of a retained match, with a
generic scrutinee. The step coercion extends the coercion of the match. See
Note [Retained subterms in the step lemmas] in "DHCore.Dep.StepLemmas".
-}
caseRScrut ::
    forall e1 i co d cs r alts.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    Step sig e e1 ->
    HasType sig [] e (TCon d []) ->
    HasKind sig [] i (KIdx d) ->
    CoHas sig [] co i (reflect e) ->
    IdxDecl sig d ->
    Lookup sig d (MkDecl [] cs) ->
    HasKind sig [] r KType ->
    AltsROk sig [] alts cs i d Zero r ->
    HasType sig [] (ECaseR i e1 (CoTrans co (CoStep e e1)) r alts) r
caseRScrut sig ws e st de ki dco idx l kr ok = case stepReflect e st of
    Refl ->
        let de' = preserve sig ws e de st
         in TyCaseR de' ki (CTrans dco (CStep st de')) idx l kr ok
