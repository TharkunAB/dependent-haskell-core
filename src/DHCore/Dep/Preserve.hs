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

import DHCore.Dep.Agree (JoinCon (..), Rigid (..), closedCon, closedFun, envTysFromAppend)
import DHCore.Dep.Context
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (freshIndepTy)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Meta (applyAlt, applyArgsTyping, applyGAlt, reflectKind, slotsOkArgs)
import DHCore.Dep.Sig (appendKinds (..), envTys (..), envTysFrom (..), fieldsOfUnique, galtTy, lookupUnique, slotOrder (..), slotsTys (..))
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

-- | Addition of positions, for the counter of 'envTysRCons'.
addNat :: Nat -> Nat -> Nat
addNat Zero j = j
addNat (Succ a) j = Succ (addNat a j)

-- | A position plus zero, at the end.
addNatZero :: foreach (a :: Nat) -> addNat a Zero :~: a
addNatZero Zero = Refl
addNatZero (Succ a) = case addNatZero a of
    Refl -> Refl

-- | A position plus a successor, at the end.
addNatSuccR :: foreach (a :: Nat) (j :: Nat) -> addNat a (Succ j) :~: Succ (addNat a j)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ a) j = case addNatSuccR a j of
    Refl -> Refl

-- | The environment entries at a looked-up constructor.
envTysConsLookup ::
    foreach (cs :: List Con) (j :: Nat) (xs :: List Ty) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    envTysCons cs j xs es :~: envTys slots xs es
envTysConsLookup (MkCon _ : _) Zero _ _ Here = Refl
envTysConsLookup (MkCon _ : cs) (Succ j) xs es (There l) = envTysConsLookup cs j xs es l
envTysConsLookup [] _ _ _ l = case l of {}

-- | The environment entries at a looked-up constructor of a signature.
envTysOfLookup ::
    foreach (sig :: Sig) (j :: Nat) (xs :: List Ty) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    envTysOf sig d j xs es :~: envTys slots xs es
envTysOfLookup (MkDecl _ cs : _) j xs es Here lc = envTysConsLookup cs j xs es lc
envTysOfLookup (MkDecl _ _ : sig) j xs es (There ld) lc = envTysOfLookup sig j xs es ld lc
envTysOfLookup (MkNewDecl _ _ : sig) j xs es (There ld) lc = envTysOfLookup sig j xs es ld lc
envTysOfLookup [] _ _ _ ld _ = case ld of {}

{- | The environment entries at the pushed fields of a looked-up
constructor. The counter of 'envTysRCons' starts at @a@, so the pushed
fields are at constructor index @a@ plus the position.
-}
envTysRConsLookup ::
    foreach (cs :: List Con) (a :: Nat) (j :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    envTysRCons cs a j co xs kos es :~: envTys slots xs (pushEsOrd (slotOrder slots) (addNat a j) co xs Zero kos es kos es)
envTysRConsLookup (MkCon _ : _) a Zero _ _ _ _ Here = case addNatZero a of
    Refl -> Refl
envTysRConsLookup (MkCon _ : cs) a (Succ j) co xs kos es (There l) = case addNatSuccR a j of
    Refl -> envTysRConsLookup cs (Succ a) j co xs kos es l
envTysRConsLookup [] _ _ _ _ _ _ l = case l of {}

-- | The environment entries at the pushed fields, in a signature.
envTysROfLookup ::
    foreach (sig :: Sig) (j :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    envTysROf sig d j co xs kos es :~: envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
envTysROfLookup (MkDecl _ cs : _) j co xs kos es Here lc = envTysRConsLookup cs Zero j co xs kos es lc
envTysROfLookup (MkDecl _ _ : sig) j co xs kos es (There ld) lc = envTysROfLookup sig j co xs kos es ld lc
envTysROfLookup (MkNewDecl _ _ : sig) j co xs kos es (There ld) lc = envTysROfLookup sig j co xs kos es ld lc
envTysROfLookup [] _ _ _ _ _ ld _ = case ld of {}

-- | 'coLeft' and 'coRight' compute the types of a closed coercion.
type CoEndsOk :: Sig -> Co -> Ty -> Ty -> Type
data CoEndsOk sig co t1 t2 where
    CoEndsOk :: coLeft sig co :~: Just t1 -> coRight sig co :~: Just t2 -> CoEndsOk sig co t1 t2

-- | 'CoEndsOk' on each coercion of a list.
type CoEndsArgsOk :: Sig -> List Co -> List Ty -> List Ty -> Type
data CoEndsArgsOk sig kos ts1 ts2 where
    CoEndsArgsOk :: coLefts sig kos :~: Just ts1 -> coRights sig kos :~: Just ts2 -> CoEndsArgsOk sig kos ts1 ts2

-- | The types of a closed coercion are the results of 'coLeft' and 'coRight'.
coEndsOk :: foreach (sig :: Sig) (co :: Co) -> CoHas sig [] co t1 t2 -> CoEndsOk sig co t1 t2
coEndsOk _ (CoRefl _) CRefl = CoEndsOk Refl Refl
coEndsOk sig (CoSym co) (CSym c) = case coEndsOk sig co c of
    CoEndsOk l r -> CoEndsOk r l
coEndsOk sig (CoTrans c1 c2) (CTrans d1 d2) = case coEndsOk sig c1 d1 of
    CoEndsOk l _ -> case coEndsOk sig c2 d2 of
        CoEndsOk _ r -> CoEndsOk l r
coEndsOk _ (CoVar _) (CVar l) = case l of {}
coEndsOk sig (CoCon _ kos) (CCon cs) = case coEndsArgsOk sig kos cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig (CoPro _ _ kos) (CPro cs) = case coEndsArgsOk sig kos cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk _ (CoStep _ _) (CStep _ _) = CoEndsOk Refl Refl
coEndsOk sig (CoCall _ kos) (CCall cs) = case coEndsArgsOk sig kos cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig (CoNth _ co) (CNthCon c l1 l2) = case coEndsOk sig co c of
    CoEndsOk Refl Refl -> case lookupNthMay l1 of
        Refl -> case lookupNthMay l2 of
            Refl -> CoEndsOk Refl Refl
coEndsOk sig (CoNth _ co) (CNthPro c l1 l2) = case coEndsOk sig co c of
    CoEndsOk Refl Refl -> case lookupNthMay l1 of
        Refl -> case lookupNthMay l2 of
            Refl -> CoEndsOk Refl Refl
coEndsOk sig (CoField j _ xs kos es co) (CField c ld lc lf _ _) = case coEndsOk sig co c of
    CoEndsOk Refl Refl -> case lookupNthMay ld of
        Refl -> case lookupNthMay lc of
            Refl -> case lookupNthMay lf of
                Refl -> case envTysOfLookup sig j xs es ld lc of
                    Refl -> case envTysROfLookup sig j co xs kos es ld lc of
                        Refl -> CoEndsOk Refl Refl

-- | 'coEndsOk' on each coercion of a list.
coEndsArgsOk :: foreach (sig :: Sig) (kos :: List Co) -> CoArgs sig [] kos ts1 ts2 -> CoEndsArgsOk sig kos ts1 ts2
coEndsArgsOk _ [] CoArgsNil = CoEndsArgsOk Refl Refl
coEndsArgsOk sig (co : kos) (CoArgsCons c cs) = case coEndsOk sig co c of
    CoEndsOk Refl Refl -> case coEndsArgsOk sig kos cs of
        CoEndsArgsOk Refl Refl -> CoEndsArgsOk Refl Refl

-- | The kind of an argument of a datatype type.
kargsAt :: KArgs sig g ts ks -> Lookup ks p k -> HasKind sig g (nthTy ts p) k
kargsAt (KArgsCons kt _) Here = kt
kargsAt (KArgsCons _ ka) (There l) = kargsAt ka l
kargsAt KArgsNil l = case l of {}

{- | A first-order field type at well-kinded arguments is well kinded. The
arguments give a type for each position of the telescope context @ps@, at
the kind of its entry ('entryKinds'): each variable rule of a slot type
has that kind, also at a retained position. See Note [Preservation of
the push].
-}
paramsKind ::
    forall sig g ts f k.
    foreach (ps :: List Entry) ->
    KArgs sig g ts (entryKinds ps) ->
    FoField f ->
    HasKind sig ps f k ->
    HasKind sig g (substParams ts f) k
paramsKind ps ka (FoVar _) (KVarT l) = kargsAt ka (entryKindAt ps l)
paramsKind ps ka (FoVar _) (KVarTR l) = kargsAt ka (entryKindAt ps l)
paramsKind ps ka (FoVar _) (KVarR l _) = kargsAt ka (entryKindAt ps l)
paramsKind ps ka (FoVar _) (KVarO l _) = kargsAt ka (entryKindAt ps l)
paramsKind ps ka (FoCon fos) (KCon l ka') = KCon l (paramsKArgs ps ka fos ka')
paramsKind ps ka (FoCon fos) (KNew l ka') = KNew l (paramsKArgs ps ka fos ka')
paramsKind ps ka (FoPro fos) (KPro l lc fo kf) = KPro l lc fo (paramsKFields ps ka fos kf)

-- | 'paramsKind' on the arguments of a datatype.
paramsKArgs ::
    forall sig g ts us ks'.
    foreach (ps :: List Entry) ->
    KArgs sig g ts (entryKinds ps) ->
    FoFields us ->
    KArgs sig ps us ks' ->
    KArgs sig g (substParamsList ts us) ks'
paramsKArgs _ _ FoNil KArgsNil = KArgsNil
paramsKArgs ps ka (FoCons fo fos) (KArgsCons k ka') = KArgsCons (paramsKind ps ka fo k) (paramsKArgs ps ka fos ka')

-- | 'paramsKind' on the index terms of a promoted constructor.
paramsKFields ::
    forall sig g ts us fs.
    foreach (ps :: List Entry) ->
    KArgs sig g ts (entryKinds ps) ->
    FoFields us ->
    KFields sig ps us fs ->
    KFields sig g (substParamsList ts us) fs
paramsKFields _ _ FoNil KFieldsNil = KFieldsNil
paramsKFields ps ka (FoCons fo fos) (KFieldsCons k kf) = KFieldsCons (paramsKind ps ka fo k) (paramsKFields ps ka fos kf)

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
the end: it mentions only the parameters, the existential slots and the
retained fields before it. See Note [Preservation of the push].
-}
substParamsAppend ::
    foreach (ps :: List Entry) (env :: List Ty) (rest :: List Ty) (f :: Ty) ->
    KArgs sig g env (entryKinds ps) ->
    FoField f ->
    HasKind sig ps f k ->
    substParams env f :~: substParams (appendTys env rest) f
substParamsAppend ps env rest (TVar _) ka (FoVar _) (KVarT l) = nthAppendKArgs env rest ka (entryKindAt ps l)
substParamsAppend ps env rest (TVar _) ka (FoVar _) (KVarTR l) = nthAppendKArgs env rest ka (entryKindAt ps l)
substParamsAppend ps env rest (TVar _) ka (FoVar _) (KVarR l _) = nthAppendKArgs env rest ka (entryKindAt ps l)
substParamsAppend ps env rest (TVar _) ka (FoVar _) (KVarO l _) = nthAppendKArgs env rest ka (entryKindAt ps l)
substParamsAppend ps env rest (TCon _ us) ka (FoCon fos) (KCon _ ka') =
    case substParamsListAppend ps env rest us ka fos ka' of
        Refl -> Refl
substParamsAppend ps env rest (TCon _ us) ka (FoCon fos) (KNew _ ka') =
    case substParamsListAppend ps env rest us ka fos ka' of
        Refl -> Refl
substParamsAppend ps env rest (TPro _ _ us) ka (FoPro fos) (KPro _ _ _ kf) =
    case substParamsFieldsAppend ps env rest us ka fos kf of
        Refl -> Refl

-- | 'substParamsAppend' on the arguments of a datatype.
substParamsListAppend ::
    foreach (ps :: List Entry) (env :: List Ty) (rest :: List Ty) (us :: List Ty) ->
    KArgs sig g env (entryKinds ps) ->
    FoFields us ->
    KArgs sig ps us ks' ->
    substParamsList env us :~: substParamsList (appendTys env rest) us
substParamsListAppend _ _ _ [] _ FoNil KArgsNil = Refl
substParamsListAppend ps env rest (u : us) ka (FoCons fo fos) (KArgsCons k ka') =
    case substParamsAppend ps env rest u ka fo k of
        Refl -> case substParamsListAppend ps env rest us ka fos ka' of
            Refl -> Refl

-- | 'substParamsAppend' on the index terms of a promoted constructor.
substParamsFieldsAppend ::
    foreach (ps :: List Entry) (env :: List Ty) (rest :: List Ty) (us :: List Ty) ->
    KArgs sig g env (entryKinds ps) ->
    FoFields us ->
    KFields sig ps us fs ->
    substParamsList env us :~: substParamsList (appendTys env rest) us
substParamsFieldsAppend _ _ _ [] _ FoNil KFieldsNil = Refl
substParamsFieldsAppend ps env rest (u : us) ka (FoCons fo fos) (KFieldsCons k kf) =
    case substParamsAppend ps env rest u ka fo k of
        Refl -> case substParamsFieldsAppend ps env rest us ka fos kf of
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

{- | The pushed arguments of a constructor. See Note [Preservation of the
push]. The environments @env@ and @env2@ hold the types of the parameters,
of the existential slots and of the retained fields before the current
slot, at the old and at the new arguments. A slot type is first order in
them, so 'substParamsAppend' and 'envTysFromAppend' take its
instantiations to the full arguments of 'CField'. The full construction
@okAll@ goes to each 'CField'.
-}
pushSlotsOk ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (co :: Co) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll ts ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys slots) ->
    envTysFrom env slots xs es :~: envTysFrom ts allSlots xsAll esAll ->
    envTysFrom env2 slots xs (pushEs slots j co xsAll k kos es kosAll esAll) :~: envTysFrom ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) ->
    KArgs sig [] env (entryKinds ps) ->
    KArgs sig [] env2 (entryKinds ps) ->
    WfSlots sig ps slots ->
    SlotsOk sig [] slots xs kos es env ->
    SlotsOk sig [] slots xs (pushKos slots j co xsAll k kos es kosAll esAll) (pushEs slots j co xsAll k kos es kosAll esAll) env2
pushSlotsOk _ _ [] _ _ _ [] [] [] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOk _ _ [] _ _ _ (_ : _) kos es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 wf ok = case ok of {}
pushSlotsOk _ _ [] _ _ _ [] (_ : _) es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 wf ok = case ok of {}
pushSlotsOk _ _ [] _ _ _ [] [] (_ : _) env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 wf ok = case ok of {}
pushSlotsOk sig allSlots (s0 : slots) xsAll kosAll esAll xs kos es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 wf ok = case s0 of
    SEx k0 -> pushEx sig allSlots k0 slots xsAll kosAll esAll xs kos es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 wf ok
    SEq (MkEqn l0 rt0) -> pushEq sig allSlots l0 rt0 slots xsAll kosAll esAll xs kos es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 wf ok
    SField f0 -> pushField sig allSlots f0 slots xsAll kosAll esAll xs kos es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 wf ok
    SRField f0 -> pushFieldR sig allSlots f0 slots xsAll kosAll esAll xs kos es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 wf ok

-- | 'pushSlotsOk' at an existential slot: the existential types do not change.
pushEx ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (k0 :: Kind) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (co :: Co) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll ts ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys (SEx k0 : slots)) ->
    envTysFrom env (SEx k0 : slots) xs es :~: envTysFrom ts allSlots xsAll esAll ->
    envTysFrom env2 (SEx k0 : slots) xs (pushEs (SEx k0 : slots) j co xsAll k kos es kosAll esAll) :~: envTysFrom ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) ->
    KArgs sig [] env (entryKinds ps) ->
    KArgs sig [] env2 (entryKinds ps) ->
    WfSlots sig ps (SEx k0 : slots) ->
    SlotsOk sig [] (SEx k0 : slots) xs kos es env ->
    SlotsOk sig [] (SEx k0 : slots) xs (pushKos (SEx k0 : slots) j co xsAll k kos es kosAll esAll) (pushEs (SEx k0 : slots) j co xsAll k kos es kosAll esAll) env2
pushEx sig allSlots k0 slots xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 (WfSlotsEx _ wf) (SlotsEx kx rest) =
    case entryKindsSnoc ps (EType k0) of
        Refl ->
            SlotsEx
                kx
                ( pushSlotsOk
                    sig
                    allSlots
                    slots
                    xsAll
                    kosAll
                    esAll
                    xs
                    kos
                    es
                    (snocTy env x)
                    (snocTy env2 x)
                    (snocEntry ps (EType k0))
                    k
                    ts
                    ts2
                    co
                    j
                    okAll
                    dco
                    ld
                    lc
                    dr
                    eq
                    eq2
                    (kargsSnocAppend env ka x k0 kx)
                    (kargsSnocAppend env2 ka2 x k0 kx)
                    wf
                    rest
                )

-- | 'pushSlotsOk' at an equation slot.
pushEq ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (l0 :: Ty) (rt0 :: Ty) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (co :: Co) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll ts ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys (SEq (MkEqn l0 rt0) : slots)) ->
    envTysFrom env (SEq (MkEqn l0 rt0) : slots) xs es :~: envTysFrom ts allSlots xsAll esAll ->
    envTysFrom env2 (SEq (MkEqn l0 rt0) : slots) xs (pushEs (SEq (MkEqn l0 rt0) : slots) j co xsAll k kos es kosAll esAll) :~: envTysFrom ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) ->
    KArgs sig [] env (entryKinds ps) ->
    KArgs sig [] env2 (entryKinds ps) ->
    WfSlots sig ps (SEq (MkEqn l0 rt0) : slots) ->
    SlotsOk sig [] (SEq (MkEqn l0 rt0) : slots) xs kos es env ->
    SlotsOk sig [] (SEq (MkEqn l0 rt0) : slots) xs (pushKos (SEq (MkEqn l0 rt0) : slots) j co xsAll k kos es kosAll esAll) (pushEs (SEq (MkEqn l0 rt0) : slots) j co xsAll k kos es kosAll esAll) env2
pushEq sig allSlots l rt slots xsAll kosAll esAll xs (ko : kos) es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 (WfSlotsEq kl kr fol for wf) (SlotsEq dk rest) =
    case substParamsAppend ps env (envTys slots xs es) l ka fol kl of
        Refl -> case substParamsAppend ps env (envTys slots xs es) rt ka for kr of
            Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEs slots j co xsAll (Succ (Succ k)) kos es kosAll esAll)) l ka2 fol kl of
                Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEs slots j co xsAll (Succ (Succ k)) kos es kosAll esAll)) rt ka2 for kr of
                    Refl -> case envTysFromAppend env (SEq (MkEqn l rt) : slots) xs es of
                        Refl -> case envTysFromAppend env2 (SEq (MkEqn l rt) : slots) xs (pushEs (SEq (MkEqn l rt) : slots) j co xsAll k (ko : kos) es kosAll esAll) of
                            Refl -> case eq of
                                Refl -> case eq2 of
                                    Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                        Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) of
                                            Refl -> case pushEsOrdSlotOrder allSlots j co xsAll Zero kosAll esAll kosAll esAll of
                                                Refl ->
                                                    SlotsEq
                                                        ( CTrans
                                                            (CSym (CField dco ld lc (dropLookup dr) fol okAll))
                                                            (CTrans dk (CField dco ld lc (dropLookup (dropNext dr)) for okAll))
                                                        )
                                                        (pushSlotsOk sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 co j okAll dco ld lc (dropNext (dropNext dr)) eq eq2 ka ka2 wf rest)

-- | 'pushSlotsOk' at a field slot.
pushField ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (f0 :: Ty) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (co :: Co) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll ts ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys (SField f0 : slots)) ->
    envTysFrom env (SField f0 : slots) xs es :~: envTysFrom ts allSlots xsAll esAll ->
    envTysFrom env2 (SField f0 : slots) xs (pushEs (SField f0 : slots) j co xsAll k kos es kosAll esAll) :~: envTysFrom ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) ->
    KArgs sig [] env (entryKinds ps) ->
    KArgs sig [] env2 (entryKinds ps) ->
    WfSlots sig ps (SField f0 : slots) ->
    SlotsOk sig [] (SField f0 : slots) xs kos es env ->
    SlotsOk sig [] (SField f0 : slots) xs (pushKos (SField f0 : slots) j co xsAll k kos es kosAll esAll) (pushEs (SField f0 : slots) j co xsAll k kos es kosAll esAll) env2
pushField sig allSlots f slots xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 (WfSlotsField kf fo wf) (SlotsField de rest) =
    case substParamsAppend ps env (envTys slots xs es) f ka fo kf of
        Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEs slots j co xsAll (Succ k) kos es kosAll esAll)) f ka2 fo kf of
            Refl -> case envTysFromAppend env (SField f : slots) xs (e : es) of
                Refl -> case envTysFromAppend env2 (SField f : slots) xs (pushEs (SField f : slots) j co xsAll k kos (e : es) kosAll esAll) of
                    Refl -> case eq of
                        Refl -> case eq2 of
                            Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) of
                                    Refl -> case pushEsOrdSlotOrder allSlots j co xsAll Zero kosAll esAll kosAll esAll of
                                        Refl ->
                                            SlotsField
                                                (TyCast de (CField dco ld lc (dropLookup dr) fo okAll) (paramsKind ps ka2 fo kf))
                                                (pushSlotsOk sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 co j okAll dco ld lc (dropNext dr) eq eq2 ka ka2 wf rest)

{- | 'pushSlotsOk' at a retained field slot. The field is cast as at an
ordinary field, and the entries of the form of the field, before and after
the cast, kind the later slot types at the index kind ('reflectKind').
-}
pushFieldR ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (f0 :: Ty) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (co :: Co) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll ts ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys (SRField f0 : slots)) ->
    envTysFrom env (SRField f0 : slots) xs es :~: envTysFrom ts allSlots xsAll esAll ->
    envTysFrom env2 (SRField f0 : slots) xs (pushEs (SRField f0 : slots) j co xsAll k kos es kosAll esAll) :~: envTysFrom ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) ->
    KArgs sig [] env (entryKinds ps) ->
    KArgs sig [] env2 (entryKinds ps) ->
    WfSlots sig ps (SRField f0 : slots) ->
    SlotsOk sig [] (SRField f0 : slots) xs kos es env ->
    SlotsOk sig [] (SRField f0 : slots) xs (pushKos (SRField f0 : slots) j co xsAll k kos es kosAll esAll) (pushEs (SRField f0 : slots) j co xsAll k kos es kosAll esAll) env2
pushFieldR sig allSlots f slots xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 (WfSlotsFieldR idx kf fo wf) (SlotsFieldR de rest) =
    case substParamsAppend ps env (envTys slots xs es) f ka fo kf of
        Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEs slots j co xsAll (Succ k) kos es kosAll esAll)) f ka2 fo kf of
            Refl -> case envTysFromAppend env (SRField f : slots) xs (e : es) of
                Refl -> case envTysFromAppend env2 (SRField f : slots) xs (pushEs (SRField f : slots) j co xsAll k kos (e : es) kosAll esAll) of
                    Refl -> case eq of
                        Refl -> case eq2 of
                            Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) of
                                    Refl -> case pushEsOrdSlotOrder allSlots j co xsAll Zero kosAll esAll kosAll esAll of
                                        Refl -> case entryKindsSnoc ps (ERet f) of
                                            Refl ->
                                                SlotsFieldR
                                                    (TyCast de (CField dco ld lc (dropLookup dr) fo okAll) (paramsKind ps ka2 fo kf))
                                                    ( pushSlotsOk
                                                        sig
                                                        allSlots
                                                        slots
                                                        xsAll
                                                        kosAll
                                                        esAll
                                                        xs
                                                        kos
                                                        es
                                                        (snocTy env (reflect e))
                                                        (snocTy env2 (reflect (ECast e (CoField j k xsAll kosAll esAll co))))
                                                        (snocEntry ps (ERet f))
                                                        (Succ k)
                                                        ts
                                                        ts2
                                                        co
                                                        j
                                                        okAll
                                                        dco
                                                        ld
                                                        lc
                                                        (dropNext dr)
                                                        eq
                                                        eq2
                                                        (kargsSnocAppend env ka (reflect e) (entryKind (ERet f)) (reflectKind sig [] e de idx))
                                                        (kargsSnocAppend env2 ka2 (reflect (ECast e (CoField j k xsAll kosAll esAll co))) (entryKind (ERet f)) (reflectKind sig [] (ECast e (CoField j k xsAll kosAll esAll co)) (TyCast de (CField dco ld lc (dropLookup dr) fo okAll) (paramsKind ps ka2 fo kf)) idx))
                                                        wf
                                                        rest
                                                    )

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
preserve sig _ (ECast _ co) (TyCast dv dco _) (SCastLam lv) = case closedFun sig co dco (lamRigid lv dv) of
    Refl -> dv
preserve sig ws (ECast (ECon d j ts ord xs kos es) co) (TyCast (TyCon l lc ka0 slotsOk) dco kt) (SPush eq) =
    case closedCon sig co dco of
        JoinCon _ -> case conArgs (typeOfD sig [] (ECast (ECon d j ts ord xs kos es) co) (TyCast (TyCon l lc ka0 slotsOk) dco kt)) of
            IsTys ts2 Refl -> case coEndsOk sig co dco of
                CoEndsOk _ Refl -> case eq of
                    Refl -> case kt of
                        KNew l' _ -> case lookupUnique l l' of {}
                        KCon l' ka2 -> case lookupUnique l l' of
                            Refl -> case kindsVal sig l of
                                Got ks Refl -> case conVal sig l lc of
                                    Got con Refl -> case con of
                                        MkCon slots -> case pushKosOrdSlotOrder slots j co xs Zero kos es kos es of
                                            Refl -> case pushEsOrdSlotOrder slots j co xs Zero kos es kos es of
                                                Refl -> case entryKindsParamCtx ks of
                                                    Refl -> case wfConAt (wfDeclAt ws l) lc of
                                                        WfCon wf ->
                                                            TyCon
                                                                l
                                                                lc
                                                                ka2
                                                                (pushSlotsOk sig slots slots xs kos es xs kos es ts ts2 (paramCtx ks) Zero ts ts2 co j slotsOk dco l lc DZ Refl Refl ka0 ka2 wf slotsOk)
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
