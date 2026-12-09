{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Cast closure, forcing and the Level-0 eliminators of the open relation
of Slice 13b-3 (step 13b-3b), and reflection and reification (step
13b-3c). This module copies Section 4 of "DHCore.Dep.Logical.NbE" at a
general context.

See Note [Eliminators of the open relation].
-}
module DHCore.Dep.Logical.Open.Elim (
    -- * Cast closure
    AllCastClosedO,
    castClosedMu,
    applyCastNom,
    applyCastRep,
    castClosedPosNom,
    castClosedPosRep,
    castClosedRed0,
    allCastClosedRed0,

    -- * Casts of constructors
    ConSlotsOkO (..),
    algDeclVal,
    castConSlotsOk,
    castRConSlotsOk,
    castPushFieldsNom,
    castPushFieldsRep,

    -- * No blocked path
    readyNoActive,
    castConNoActive,
    castRConNoActive,
    tlamCastNoActive,

    -- * Forcing
    ForcedConValO (..),
    ForcedMuDataO (..),
    forceConValWhnf,
    forceMuData,

    -- * Reflection and reification
    reflect0,
    reify0,
    reify1,

    -- * Eliminators
    elimRedArr,
    elimRedBox,
    elimRedCoArr,
    elimRedCoArrR,
) where

import DHCore.Dep.Context (NoCoer, coEnds, isConSpineVal, lookupVal, rcoEnds)
import DHCore.Dep.Ends (
    conPushTy (..),
    kpushEs (..),
    kpushKos (..),
    kpushNextEq (..),
    kpushParams (..),
    kpushXs (..),
    pushEsOrdR (..),
    pushKosOrdR (..),
    pushXsOrdR (..),
 )
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..), Whnf (..), forceNeVal (..), prependNeReach, prependWhnf)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.Steps
import DHCore.Dep.Logical.Skeleton (PosCode (..), SkelTy (..), skel0 (..))
import DHCore.Dep.Logical.Wk (Wk (..), wkEAt (..))
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.ScopedSelector.Occurrence (Active (..), Edge (..), Field (..))
import DHCore.Dep.ScopedSelector.OpenReflect (OpenProgress (..), progressOpen)
import DHCore.Dep.Sig
import DHCore.Dep.Step
import DHCore.Dep.StrictFields (FieldsReady (..), disjointFields)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Eliminators of the open relation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module copies Section 4 of "DHCore.Dep.Logical.NbE" at a context
@g@. Three changes are necessary.

  * The cast closure does not take a step. A cast of a 'MuDataO' adds one
    layer to its 'ConValO'. A cast of a neutral witness adds one layer to
    its 'NeVal'. Thus the cast closure needs no premise on @g@.
  * Forcing takes steps, so it uses 'progressOpen'. 'progressOpen' needs
    'NoCoer'. It can also give a blocked 'Active' path to a variable. A
    cast of a ready constructor, or a cast of a type lambda, has no such
    path: the path can only go into a strict primitive field, and a ready
    field is a literal ('readyNoActive').
  * An eliminator takes the identity world @World sig WkId g g@. The
    world gives 'NoCoer' for 'progressOpen' and is the argument of the
    Kripke field. @wkEAt WkId Zero lam@ reduces to @lam@. For a neutral
    witness, the eliminator forces the 'NeVal' with 'forceNeVal', lifts the
    trace into the head of the elimination, and gives the neutral result
    to 'reflect0'.

'reflect0' is the neutral constructor at each skeleton, and reflection at
Level 1 is the constructor 'R1Ne'. Thus reflection takes no recursion.
Reification goes to a weak head normal form ('Whnf') only. 'reify0'
forces a constructor value with 'forceConValWhnf' and a neutral reduct
with 'forceNeVal'. 'reify1' takes the lambda of a function witness as a
value, and calls 'reify0' at 'R1Base'. See Note [Slice 13b-3 design] in
"DHCore.Dep.Logical.KripkeProbe", part 3.
-}

--------------------------------------------------------------------------------
-- Cast closure
--------------------------------------------------------------------------------

-- | Pointwise 'CastClosedO' for a list of context-indexed predicates.
type AllCastClosedO sig g ps = forall (n :: Nat). Is n -> CastClosedO sig g (AtO sig ps n)

-- | Zero-premise cast closure for 'MuDataO': add one cast layer.
castClosedMu :: CastClosedO sig g (MuDataO sig rt d env codes)
castClosedMu =
    CastClosedO
        ( \(Is e) (Is co) _ _ _ mu -> case mu of
            MkMuData j ts ord xs kos es codes lcode cv ifields -> MkMuData j ts ord xs kos es codes lcode (CVNom e co cv NCSRefl) ifields
            MuNe nv -> MuNe (NVNom e co nv NCSRefl)
        )
        ( \(Is e) (Is rco) _ _ _ mu -> case mu of
            MkMuData j ts ord xs kos es codes lcode cv ifields -> MkMuData j ts ord xs kos es codes lcode (CVRep e rco cv NCSRefl) ifields
            MuNe nv -> MuNe (NVRep e rco nv NCSRefl)
        )

-- | Apply a 'CastClosedO' witness to a nominal cast.
applyCastNom ::
    CastClosedO sig g p ->
    foreach (e :: Expr) (co :: Co) ->
    HasType sig g e t1 ->
    CoHas sig g co t1 t2 ->
    HasType sig g (ECast e co) t2 ->
    p g e ->
    p g (ECast e co)
applyCastNom (CastClosedO fNom _) e co de hco dcast pe = fNom (Is e) (Is co) de hco dcast pe

-- | Apply a 'CastClosedO' witness to a representational cast.
applyCastRep ::
    CastClosedO sig g p ->
    foreach (e :: Expr) (rco :: RCo) ->
    HasType sig g e t1 ->
    RCoHas sig g rco t1 t2 ->
    HasType sig g (ECastR e rco) t2 ->
    p g e ->
    p g (ECastR e rco)
applyCastRep (CastClosedO _ fRep) e rco de hrco dcast pe = fRep (Is e) (Is rco) de hrco dcast pe

-- | Push a nominal cast through one 'InterpPosO' field.
castClosedPosNom ::
    foreach (sig :: Sig) (g :: List Entry) ->
    AllCastClosedO sig g env ->
    foreach (e :: Expr) (co :: Co) ->
    HasType sig g e t1 ->
    CoHas sig g co t1 t2 ->
    HasType sig g (ECast e co) t2 ->
    InterpPosO sig env (MuDataO sig rt d env codes) code g e ->
    InterpPosO sig env (MuDataO sig rt d env codes) code g (ECast e co)
castClosedPosNom _ _ acc e co de hco dcast (IPBase (Is n) r) = IPBase (Is n) (applyCastNom (acc (Is n)) e co de hco dcast r)
castClosedPosNom _ _ _ e co de hco dcast (IPSelf mu) = IPSelf (applyCastNom castClosedMu e co de hco dcast mu)
castClosedPosNom sig g _ e co de hco dcast (IPArr r) = IPArr (applyCastNom (castClosedArr sig g) e co de hco dcast r)
castClosedPosNom sig g _ e co de hco dcast (IPBox r) = IPBox (applyCastNom (castClosedBox sig g) e co de hco dcast r)
castClosedPosNom sig g _ e co de hco dcast (IPCoArr r) = IPCoArr (applyCastNom (castClosedCoArr sig g) e co de hco dcast r)
castClosedPosNom sig g _ e co de hco dcast (IPCoArrR r) = IPCoArrR (applyCastNom (castClosedCoArrR sig g) e co de hco dcast r)

-- | Push a representational cast through one 'InterpPosO' field.
castClosedPosRep ::
    foreach (sig :: Sig) (g :: List Entry) ->
    AllCastClosedO sig g env ->
    foreach (e :: Expr) (rco :: RCo) ->
    HasType sig g e t1 ->
    RCoHas sig g rco t1 t2 ->
    HasType sig g (ECastR e rco) t2 ->
    InterpPosO sig env (MuDataO sig rt d env codes) code g e ->
    InterpPosO sig env (MuDataO sig rt d env codes) code g (ECastR e rco)
castClosedPosRep _ _ acc e rco de hrco dcast (IPBase (Is n) r) = IPBase (Is n) (applyCastRep (acc (Is n)) e rco de hrco dcast r)
castClosedPosRep _ _ _ e rco de hrco dcast (IPSelf mu) = IPSelf (applyCastRep castClosedMu e rco de hrco dcast mu)
castClosedPosRep sig g _ e rco de hrco dcast (IPArr r) = IPArr (applyCastRep (castClosedArr sig g) e rco de hrco dcast r)
castClosedPosRep sig g _ e rco de hrco dcast (IPBox r) = IPBox (applyCastRep (castClosedBox sig g) e rco de hrco dcast r)
castClosedPosRep sig g _ e rco de hrco dcast (IPCoArr r) = IPCoArr (applyCastRep (castClosedCoArr sig g) e rco de hrco dcast r)
castClosedPosRep sig g _ e rco de hrco dcast (IPCoArrR r) = IPCoArrR (applyCastRep (castClosedCoArrR sig g) e rco de hrco dcast r)

-- | Every Level-0 predicate is cast closed, at each context.
castClosedRed0 :: foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) (g :: List Entry) -> CastClosedO sig g (Red0O sig rt s)
castClosedRed0 sig _ SKMatch g = castClosedMatch sig g
castClosedRed0 sig _ SKMult g = castClosedMult sig g
castClosedRed0 sig _ (SKPrim _) g = castClosedPrim sig g
castClosedRed0 sig _ (SKArr _ _) g = castClosedArr sig g
castClosedRed0 sig _ (SKBox _) g = castClosedBox sig g
castClosedRed0 sig _ (SKCoArr _) g = castClosedCoArr sig g
castClosedRed0 sig _ (SKCoArrR _) g = castClosedCoArrR sig g
castClosedRed0 _ _ (SKCon _ _) _ = castClosedMu

-- | Pointwise 'CastClosedO' for any 'Red0ListO' (structural on the list).
allCastClosedRed0 :: foreach (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) (g :: List Entry) -> AllCastClosedO sig g (Red0ListO sig rt ss)
allCastClosedRed0 sig _ [] g _ = castClosedMatch sig g
allCastClosedRed0 sig rt (s : _) g (Is Zero) = castClosedRed0 sig rt s g
allCastClosedRed0 sig rt (_ : ss) g (Is (Succ n)) = allCastClosedRed0 sig rt ss g (Is n)

--------------------------------------------------------------------------------
-- Casts of constructors
--------------------------------------------------------------------------------

-- | The 'SlotsOk' evidence of a bare constructor expression.
data ConSlotsOkO (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) where
    ConSlotsOkO :: SlotsOk sig g slots xs kos es env -> ConSlotsOkO sig g slots xs kos es

-- | The parameter kinds and constructors of an algebraic declaration.
algDeclVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is2 ks cs
algDeclVal sig (LookupAlg ld AlgInd) = case lookupVal sig ld of Is (MkDecl ks cs) -> Is2 ks cs
algDeclVal sig (LookupAlg ld AlgCo) = case lookupVal sig ld of Is (MkCoDecl ks cs) -> Is2 ks cs

-- | The 'SlotsOk' evidence of the bare constructor inside a typed nominal cast.
castConSlotsOk ::
    HasType sig g (ECast (ECon d j ts ord xs kos es) co) t2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    ConSlotsOkO sig g slots xs kos es
castConSlotsOk (TyCast (TyCon ld0 lcon0 _ ok0) _ _) ld lcon =
    case lookupAlgUnique ld ld0 of
        AlgEq Refl Refl -> case lookupUnique lcon lcon0 of
            Refl -> ConSlotsOkO ok0
castConSlotsOk (TyCastPrim (TyCon ld0 lcon0 _ ok0) _) ld lcon =
    case lookupAlgUnique ld ld0 of
        AlgEq Refl Refl -> case lookupUnique lcon lcon0 of
            Refl -> ConSlotsOkO ok0

-- | The 'SlotsOk' evidence of the bare constructor inside a typed representational cast.
castRConSlotsOk ::
    HasType sig g (ECastR (ECon d j ts ord xs kos es) rco) t2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    ConSlotsOkO sig g slots xs kos es
castRConSlotsOk (TyCastR (TyCon ld0 lcon0 _ ok0) _ _) ld lcon =
    case lookupAlgUnique ld ld0 of
        AlgEq Refl Refl -> case lookupUnique lcon lcon0 of
            Refl -> ConSlotsOkO ok0
castRConSlotsOk (TyCastRPrim (TyCon ld0 lcon0 _ ok0) _) ld lcon =
    case lookupAlgUnique ld ld0 of
        AlgEq Refl Refl -> case lookupUnique lcon lcon0 of
            Refl -> ConSlotsOkO ok0

-- | Push a nominal cast across each field of 'kpushEs'.
castPushFieldsNom ::
    foreach (sig :: Sig) (g :: List Entry) ->
    AllCastClosedO sig g env ->
    foreach (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (slots :: List Slot) ->
    SlotsOk sig g slots xs kos es slotEnvOrig ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsOk sig g slots xs' kos' (kpushEs slots c xs kos es) slotEnv ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g (kpushEs slots c xs kos es)
castPushFieldsNom _ _ _ _ _ _ _ [] ok0 _ SlotsNil ifields = case ok0 of
    SlotsNil -> case ifields of
        IFNil -> IFNil
castPushFieldsNom sig g acc c (x : xs) kos es (SEx KType : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig g acc (CoInst c (CoRefl x)) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c (x : xs) kos es (SEx (KUnboxed _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig g acc (CoInst c (CoRefl x)) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c (x : xs) kos es (SEx (KTy _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig g acc (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c (x : xs) kos es (SEx (KFun _ _ _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig g acc (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c (x : xs) kos es (SEx (KCoFun _ _ _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig g acc (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c xs (ko : kos) es (SEq _ : slots) (SlotsEq _ ok0) rdy (SlotsEq _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig g acc (kpushNextEq c ko) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c xs (_ : kos) es (SEqR _ : slots) (SlotsEqR _ ok0) rdy (SlotsEqR _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig g acc (CoCod (CoCod c)) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c xs (_ : kos) es (SSizeOrd _ _ _ _ : slots) (SlotsSizeOrd _ ok0) rdy (SlotsSizeOrd _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNom sig g acc (CoSizeArrCod c) xs kos es slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c xs kos (_ : es) (SPrimField _ : slots) (SlotsPrim _ ok0) rdy (SlotsPrim _ rest) (IFCons ip irest) = case rdy of
    ReadyPrim rdy' -> IFCons ip (castPushFieldsNom sig g acc c xs kos es slots ok0 rdy' rest irest)
    ReadyErased er _ -> case er of {}
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNom sig g acc c xs kos (e : es) (SField _ _ : slots) (SlotsField _ ok0) rdy (SlotsField dcast rest) (IFCons ip irest) = case rdy of
    ReadyErased er _ -> case er of {}
    ReadyLazy _ rdy' -> case dcast of
        TyCast de hco _ ->
            IFCons
                (castClosedPosNom sig g acc e (CoPiDom c) de hco dcast ip)
                (castPushFieldsNom sig g acc (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es slots ok0 rdy' rest irest)
        TyCastPrim de hco ->
            IFCons
                (castClosedPosNom sig g acc e (CoPiDom c) de hco dcast ip)
                (castPushFieldsNom sig g acc (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es slots ok0 rdy' rest irest)

-- | Push a representational cast across each field of 'pushEsOrdR'.
castPushFieldsRep ::
    foreach (sig :: Sig) (g :: List Entry) ->
    AllCastClosedO sig g env ->
    foreach (j :: Nat) (rco :: RCo) (xs0 :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) (slots :: List Slot) ->
    SlotsOk sig g slots xsOrig kos es slotEnvOrig ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsOk sig g slots xs' kos' (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0) slotEnv ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0)
castPushFieldsRep _ _ _ _ _ _ _ _ _ _ _ [] ok0 _ SlotsNil ifields = case ok0 of
    SlotsNil -> case ifields of
        IFNil -> IFNil
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SEx KType : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SEx (KUnboxed _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SEx (KTy _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig g acc j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SEx (KFun _ _ _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig g acc j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SEx (KCoFun _ _ _) : slots) (SlotsEx _ ok0) rdy (SlotsEx _ rest) ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRep sig g acc j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' rest ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SEq _ : slots) (SlotsEq _ ok0) rdy okNext ifields = case kos of
    _ : kos' -> case okNext of
        SlotsEq _ rest -> case rdy of
            ReadyErased _ rdy' -> castPushFieldsRep sig g acc j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' rest ifields
            ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SEqR _ : slots) (SlotsEqR _ ok0) rdy okNext ifields = case kos of
    _ : kos' -> case okNext of
        SlotsEqR _ rest -> case rdy of
            ReadyErased _ rdy' -> castPushFieldsRep sig g acc j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' rest ifields
            ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SSizeOrd _ _ _ _ : slots) (SlotsSizeOrd _ ok0) rdy okNext ifields = case kos of
    _ : kos' -> case okNext of
        SlotsSizeOrd _ rest -> case rdy of
            ReadyErased _ rdy' -> castPushFieldsRep sig g acc j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' rest ifields
            ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SPrimField _ : slots) (SlotsPrim _ ok0) rdy okNext ifields = case es of
    _ : es' -> case okNext of
        SlotsPrim _ rest -> case ifields of
            IFCons ip irest -> case rdy of
                ReadyPrim rdy' -> IFCons ip (castPushFieldsRep sig g acc j rco xs0 (Succ k) kos es' kos0 es0 slots ok0 rdy' rest irest)
                ReadyErased er _ -> case er of {}
                ReadyLazy lz _ -> case lz of {}
castPushFieldsRep sig g acc j rco xs0 k kos es kos0 es0 (SField _ _ : slots) (SlotsField _ ok0) rdy okNext ifields = case es of
    e : es' -> case okNext of
        SlotsField dcast rest -> case ifields of
            IFCons ip irest -> case rdy of
                ReadyErased er _ -> case er of {}
                ReadyLazy _ rdy' -> case dcast of
                    TyCastR de hrco _ ->
                        IFCons
                            (castClosedPosRep sig g acc e (RCoField j k xs0 kos0 es0 rco) de hrco dcast ip)
                            (castPushFieldsRep sig g acc j rco xs0 (Succ k) kos es' kos0 es0 slots ok0 rdy' rest irest)
                    TyCastRPrim de hrco ->
                        IFCons
                            (castClosedPosRep sig g acc e (RCoField j k xs0 kos0 es0 rco) de hrco dcast ip)
                            (castPushFieldsRep sig g acc j rco xs0 (Succ k) kos es' kos0 es0 slots ok0 rdy' rest irest)

--------------------------------------------------------------------------------
-- No blocked path
--------------------------------------------------------------------------------

-- | A literal has no 'Active' path.
litNoActive :: Active sig g (ELit l) a i -> r
litNoActive (Through _ edge _) = case edge of {}

-- | The selected field of ready fields is a literal, so it has no 'Active' path.
readyNoActive :: FieldsReady ELit ord es -> Field sig g ord es sub -> Active sig g sub a i -> r
readyNoActive rdy Selected act = case rdy of
    ReadyPrim _ -> litNoActive act
    ReadyErased er _ -> case er of {}
    ReadyLazy lz _ -> case lz of {}
readyNoActive rdy (AfterLiteral _ _ _ f) act = case rdy of
    ReadyPrim rdy' -> readyNoActive rdy' f act
    ReadyErased er _ -> case er of {}
    ReadyLazy lz _ -> case lz of {}
readyNoActive rdy (AfterLazy lz f) act = case rdy of
    ReadyLazy _ rdy' -> readyNoActive rdy' f act
    ReadyErased er _ -> disjointFields er lz
    ReadyPrim _ -> case lz of {}
readyNoActive rdy (AfterErased er f) act = case rdy of
    ReadyErased _ rdy' -> readyNoActive rdy' f act
    ReadyLazy lz _ -> disjointFields er lz
    ReadyPrim _ -> case er of {}

-- | A nominal cast of a ready constructor has no 'Active' path.
castConNoActive :: FieldsReady ELit ord es -> Active sig g (ECast (ECon d j ts ord xs kos es) co) a i -> r
castConNoActive rdy (Through _ NomCast (Through _ (PrimitiveField f) act)) = readyNoActive rdy f act

-- | A representational cast of a ready constructor has no 'Active' path.
castRConNoActive :: FieldsReady ELit ord es -> Active sig g (ECastR (ECon d j ts ord xs kos es) rco) a i -> r
castRConNoActive rdy (Through _ RepCast (Through _ (PrimitiveField f) act)) = readyNoActive rdy f act

-- | A type application of a cast type lambda has no 'Active' path.
tlamCastNoActive :: Active sig g (ETApp (ECastR (ETLam tm k b) r0) t) a i -> r
tlamCastNoActive (Through _ TypeFunction (Through _ RepCast (Through _ edge _))) = case edge of {}

--------------------------------------------------------------------------------
-- Forcing
--------------------------------------------------------------------------------

-- | A constructor value after the cast stack is forced: a bare constructor or a 'CastRValue'.
type ForcedConValO :: Sig -> Nat -> List Entry -> Expr -> Nat -> List Ty -> List SlotTag -> List Ty -> List RArg -> List Expr -> Type
data ForcedConValO sig d g e j ts ord xs kos es where
    FCVBare ::
        StepsTo sig g e (ECon d j ts ord xs kos es) ->
        FieldsReady ELit ord es ->
        ForcedConValO sig d g e j ts ord xs kos es
    FCVCast ::
        foreach (r0 :: RCo) ->
        StepsTo sig g e (ECastR (ECon d j ts ord xs kos es) r0) ->
        CastRValue sig g (ECon d j ts ord xs kos es) r0 ->
        FieldsReady ELit ord es ->
        ForcedConValO sig d g e j ts ord xs kos es

-- | A 'MuDataO' after the cast stack is forced, or a neutral reduct.
type ForcedMuDataO :: Sig -> RoleTable -> Nat -> List (List Entry -> Expr -> Type) -> List (List PosCode) -> List Entry -> Expr -> Type
data ForcedMuDataO sig rt d env codes g e where
    MkForcedMuData ::
        forall sig rt d env codes g e.
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
        Lookup codes j conCodes ->
        ForcedConValO sig d g e j ts ord xs kos es ->
        InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g es ->
        ForcedMuDataO sig rt d env codes g e
    FMNe :: NeReach sig g e -> ForcedMuDataO sig rt d env codes g e

-- | Prepend reduction steps to a 'ForcedConValO'.
prependForcedConVal ::
    StepsTo sig g e1 e2 ->
    ForcedConValO sig d g e2 j ts ord xs kos es ->
    ForcedConValO sig d g e1 j ts ord xs kos es
prependForcedConVal s (FCVBare st rdy) = FCVBare (stepsTrans s st) rdy
prependForcedConVal s (FCVCast r0 st crv rdy) = FCVCast r0 (stepsTrans s st) crv rdy

-- | Prepend reduction steps to a 'ForcedMuDataO'.
prependForcedMuData ::
    StepsTo sig g e1 e2 ->
    ForcedMuDataO sig rt d env codes g e2 ->
    ForcedMuDataO sig rt d env codes g e1
prependForcedMuData s (MkForcedMuData j ts ord xs kos es conCodes lcode fcv ifields) =
    MkForcedMuData j ts ord xs kos es conCodes lcode (prependForcedConVal s fcv) ifields
prependForcedMuData s (FMNe nr) = FMNe (prependNeReach s nr)

-- | Force a 'ConValO' under a pending 'CastStack' to a value (structural on 'ConValO').
forceConValWhnf ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) ->
    WfSig sig ->
    NoCoer g ->
    foreach (cs :: CastStack) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    HasType sig g (wrapCS cs e) t ->
    ConValO sig d g e j ts ord xs kos es ->
    Whnf sig g (wrapCS cs e)
forceConValWhnf sig g d ws nc cs e j ts ord xs kos es de (CVBare ncs rdy) = case cs of
    CSNone ->
        WhnfVal (ECon d j ts ord xs kos es) (ncsToSteps ncs) (VCon rdy)
    CSNom co ->
        let stepsToCast = liftCastNonCast co ncs
            dcastV0 = preserveSteps sig g ws (ECast e co) (ECast (ECon d j ts ord xs kos es) co) de stepsToCast
         in case progressOpen sig g ws nc (ECast (ECon d j ts ord xs kos es) co) dcastV0 of
                OpenDone v -> case v of {}
                OpenBlocked _ act -> castConNoActive rdy act
                OpenNext (Is eNext) stPush -> case stPush of
                    SCastCong _ stBad -> valueNoStep (VCon rdy) stBad
                    SCastLam lv -> case lv of {}
                    SCastCon ready' hco eqSp ->
                        WhnfVal
                            (ECastR (ECon d j ts ord xs kos es) (RCoSub co))
                            (stepsTrans stepsToCast (stepsSingle stPush))
                            (VCastR (CRVCast ready' (RCSub hco) eqSp))
                    SPush ld lcon ready' _ _ ->
                        case algDeclVal sig ld of
                            Is2 ks csCons -> case lookupVal csCons lcon of
                                Is (MkCon slots) -> case castConSlotsOk dcastV0 ld lcon of
                                    ConSlotsOkO ok0 ->
                                        let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                         in WhnfVal
                                                eNext
                                                (stepsTrans stepsToCast (stepsSingle stPush))
                                                (VCon (readyKpushEs slots c0 xs kos es ok0 ready'))
    CSRep rco ->
        let stepsToCast = liftCastRNonCast rco ncs
            dcastV0 = preserveSteps sig g ws (ECastR e rco) (ECastR (ECon d j ts ord xs kos es) rco) de stepsToCast
         in case progressOpen sig g ws nc (ECastR (ECon d j ts ord xs kos es) rco) dcastV0 of
                OpenDone v -> WhnfVal (ECastR (ECon d j ts ord xs kos es) rco) stepsToCast v
                OpenBlocked _ act -> castRConNoActive rdy act
                OpenNext (Is eNext) stPush -> case stPush of
                    SCastRCong _ stBad -> valueNoStep (VCon rdy) stBad
                    SPushRCon ready' _ _ ->
                        WhnfVal
                            eNext
                            (stepsTrans stepsToCast (stepsSingle stPush))
                            (VCon (readyPushEsOrdR ord j rco xs Zero kos es kos es ready'))
forceConValWhnf sig g d ws nc cs e j ts ord xs kos es de (CVNom e0 c0 cv0 ncs) = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig g ws e (ECast e0 c0) de steps0
         in prependWhnf steps0 (forceConValWhnf sig g d ws nc (CSNom c0) e0 j ts ord xs kos es de0 cv0)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastTrans)
            de0 = preserveSteps sig g ws (ECast e c1) (ECast e0 (CoTrans c0 c1)) de steps0
         in prependWhnf steps0 (forceConValWhnf sig g d ws nc (CSNom (CoTrans c0 c1)) e0 j ts ord xs kos es de0 cv0)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRNom)
            de0 = preserveSteps sig g ws (ECastR e r1) (ECastR e0 (RCoTrans (RCoSub c0) r1)) de steps0
         in prependWhnf steps0 (forceConValWhnf sig g d ws nc (CSRep (RCoTrans (RCoSub c0) r1)) e0 j ts ord xs kos es de0 cv0)
forceConValWhnf sig g d ws nc cs e j ts ord xs kos es de (CVRep e0 r0 cv0 ncs) = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig g ws e (ECastR e0 r0) de steps0
         in prependWhnf steps0 (forceConValWhnf sig g d ws nc (CSRep r0) e0 j ts ord xs kos es de0 cv0)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastNomR)
            de0 = preserveSteps sig g ws (ECast e c1) (ECastR e0 (RCoTrans r0 (RCoSub c1))) de steps0
         in prependWhnf steps0 (forceConValWhnf sig g d ws nc (CSRep (RCoTrans r0 (RCoSub c1))) e0 j ts ord xs kos es de0 cv0)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRTrans)
            de0 = preserveSteps sig g ws (ECastR e r1) (ECastR e0 (RCoTrans r0 r1)) de steps0
         in prependWhnf steps0 (forceConValWhnf sig g d ws nc (CSRep (RCoTrans r0 r1)) e0 j ts ord xs kos es de0 cv0)

-- | Finish a nominal constructor-cast push after 'SPush'.
castClosedMuNomPush ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) ->
    WfSig sig ->
    AllCastClosedO sig g env ->
    foreach (e :: Expr) (co :: Co) (j :: Nat) (ts :: List Ty) (ks :: List Kind) (cs :: List Con) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) (eNext :: Expr) ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    StepsTo sig g (ECast e co) (ECast (ECon d j ts (slotOrder slots) xs kos es) co) ->
    HasType sig g (ECast (ECon d j ts (slotOrder slots) xs kos es) co) t2 ->
    Lookup codes j conCodes ->
    FieldsReady ELit (slotOrder slots) es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g es ->
    Step sig g (ECast (ECon d j ts (slotOrder slots) xs kos es) co) eNext ->
    CoHas sig g co u1 u2 ->
    tConSpine u2 :~: IsConSpine d ts' ->
    eNext
        :~: ECon
                d
                j
                ts'
                (slotOrder slots)
                (kpushXs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                (kpushKos slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                (kpushEs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es) ->
    ForcedMuDataO sig rt d env codes g (ECast e co)
castClosedMuNomPush sig g d ws acc _ co j ts ks _ slots xs kos es conCodes _ ld lcon stepsToCast dcastV0 lcode ready' ifields stPush hco eqPush eqNext =
    case coEnds sig g co hco of
        Is2 _ u2 -> case isConSpineVal (tConSpine u2) eqPush of
            Is2 _ ts2 -> case eqNext of
                Refl ->
                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                        dNext = preserveOpen sig g ws (ECast (ECon d j ts (slotOrder slots) xs kos es) co) dcastV0 stPush
                     in case dNext of
                            TyCon ld' lcon' _ okNext -> case lookupAlgUnique ld ld' of
                                AlgEq Refl Refl -> case lookupUnique lcon lcon' of
                                    Refl -> case castConSlotsOk dcastV0 ld lcon of
                                        ConSlotsOkO ok0 ->
                                            MkForcedMuData
                                                j
                                                ts2
                                                (slotOrder slots)
                                                (kpushXs slots c0 xs kos es)
                                                (kpushKos slots c0 xs kos es)
                                                (kpushEs slots c0 xs kos es)
                                                conCodes
                                                lcode
                                                (FCVBare (stepsTrans stepsToCast (stepsSingle stPush)) (readyKpushEs slots c0 xs kos es ok0 ready'))
                                                (castPushFieldsNom sig g acc c0 xs kos es slots ok0 ready' okNext ifields)

-- | Finish a representational constructor-cast push after 'SPushRCon'.
castClosedMuRepPush ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) ->
    WfSig sig ->
    AllCastClosedO sig g env ->
    foreach (rco :: RCo) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) (eNext :: Expr) ->
    HasType sig g (ECastR (ECon d j ts ord xs kos es) rco) t2 ->
    Lookup codes j conCodes ->
    FieldsReady ELit ord es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g es ->
    Step sig g (ECastR (ECon d j ts ord xs kos es) rco) eNext ->
    RCoHas sig g rco u1 u2 ->
    tConSpine u2 :~: IsConSpine d ts' ->
    eNext :~: ECon d j ts' ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es) ->
    ForcedMuDataO sig rt d env codes g (ECastR (ECon d j ts ord xs kos es) rco)
castClosedMuRepPush sig g d ws acc rco j ts ord xs kos es conCodes _ dcastR lcode ready' ifields stPush hrco eqPush eqNext =
    case rcoEnds sig g rco hrco of
        Is2 _ u2 -> case isConSpineVal (tConSpine u2) eqPush of
            Is2 _ ts2 -> case eqNext of
                Refl ->
                    let dNext = preserveOpen sig g ws (ECastR (ECon d j ts ord xs kos es) rco) dcastR stPush
                     in case dNext of
                            TyCon ld lcon _ okNext -> case algDeclVal sig ld of
                                Is2 _ cs -> case lookupVal cs lcon of
                                    Is (MkCon slots) -> case castRConSlotsOk dcastR ld lcon of
                                        ConSlotsOkO ok0 ->
                                            MkForcedMuData
                                                j
                                                ts2
                                                ord
                                                (pushXsOrdR ord j rco xs Zero xs kos es)
                                                (pushKosOrdR ord j rco xs Zero kos es kos es)
                                                (pushEsOrdR ord j rco xs Zero kos es kos es)
                                                conCodes
                                                lcode
                                                (FCVBare (stepsSingle stPush) (readyPushEsOrdR ord j rco xs Zero kos es kos es ready'))
                                                (castPushFieldsRep sig g acc j rco xs Zero kos es kos es slots ok0 ready' okNext ifields)

-- | Force an unpacked 'MuDataO' under a pending 'CastStack' (structural on 'ConValO').
forceMuDataCV ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) ->
    WfSig sig ->
    NoCoer g ->
    AllCastClosedO sig g env ->
    foreach (cs :: CastStack) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
    HasType sig g (wrapCS cs e) t ->
    Lookup codes j conCodes ->
    ConValO sig d g e j ts ord xs kos es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g es ->
    ForcedMuDataO sig rt d env codes g (wrapCS cs e)
forceMuDataCV sig g d ws nc acc cs e j ts ord xs kos es conCodes de lcode (CVBare ncs ready) ifields = case cs of
    CSNone ->
        MkForcedMuData j ts ord xs kos es conCodes lcode (FCVBare (ncsToSteps ncs) ready) ifields
    CSNom co ->
        let stepsToCast = liftCastNonCast co ncs
            dcastV0 = preserveSteps sig g ws (ECast e co) (ECast (ECon d j ts ord xs kos es) co) de stepsToCast
         in case progressOpen sig g ws nc (ECast (ECon d j ts ord xs kos es) co) dcastV0 of
                OpenDone v -> case v of {}
                OpenBlocked _ act -> castConNoActive ready act
                OpenNext (Is eNext) stPush -> case stPush of
                    SCastCong _ stBad -> valueNoStep (VCon ready) stBad
                    SCastLam lv -> case lv of {}
                    SCastCon ready' hco eqSp ->
                        MkForcedMuData
                            j
                            ts
                            ord
                            xs
                            kos
                            es
                            conCodes
                            lcode
                            (FCVCast (RCoSub co) (stepsTrans stepsToCast (stepsSingle stPush)) (CRVCast ready' (RCSub hco) eqSp) ready')
                            ifields
                    SPush ld lcon ready' hco eqPush ->
                        case algDeclVal sig ld of
                            Is2 ks csCons -> case lookupVal csCons lcon of
                                Is (MkCon slots) ->
                                    castClosedMuNomPush sig g d ws acc e co j ts ks csCons slots xs kos es conCodes eNext ld lcon stepsToCast dcastV0 lcode ready' ifields stPush hco eqPush Refl
    CSRep rco ->
        let stepsToCast = liftCastRNonCast rco ncs
            dcastV0 = preserveSteps sig g ws (ECastR e rco) (ECastR (ECon d j ts ord xs kos es) rco) de stepsToCast
         in case progressOpen sig g ws nc (ECastR (ECon d j ts ord xs kos es) rco) dcastV0 of
                OpenDone (VCastR crv) ->
                    MkForcedMuData j ts ord xs kos es conCodes lcode (FCVCast rco stepsToCast crv ready) ifields
                OpenBlocked _ act -> castRConNoActive ready act
                OpenNext (Is eNext) stPush -> case stPush of
                    SCastRCong _ stBad -> valueNoStep (VCon ready) stBad
                    SPushRCon ready' hrco eqPush ->
                        prependForcedMuData
                            stepsToCast
                            (castClosedMuRepPush sig g d ws acc rco j ts ord xs kos es conCodes eNext dcastV0 lcode ready' ifields stPush hrco eqPush Refl)
forceMuDataCV sig g d ws nc acc cs e j ts ord xs kos es conCodes de lcode (CVNom e0 c0 cv0 ncs) ifields = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig g ws e (ECast e0 c0) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig g d ws nc acc (CSNom c0) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastTrans)
            de0 = preserveSteps sig g ws (ECast e c1) (ECast e0 (CoTrans c0 c1)) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig g d ws nc acc (CSNom (CoTrans c0 c1)) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRNom)
            de0 = preserveSteps sig g ws (ECastR e r1) (ECastR e0 (RCoTrans (RCoSub c0) r1)) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig g d ws nc acc (CSRep (RCoTrans (RCoSub c0) r1)) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
forceMuDataCV sig g d ws nc acc cs e j ts ord xs kos es conCodes de lcode (CVRep e0 r0 cv0 ncs) ifields = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig g ws e (ECastR e0 r0) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig g d ws nc acc (CSRep r0) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastNomR)
            de0 = preserveSteps sig g ws (ECast e c1) (ECastR e0 (RCoTrans r0 (RCoSub c1))) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig g d ws nc acc (CSRep (RCoTrans r0 (RCoSub c1))) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRTrans)
            de0 = preserveSteps sig g ws (ECastR e r1) (ECastR e0 (RCoTrans r0 r1)) de steps0
         in prependForcedMuData steps0 (forceMuDataCV sig g d ws nc acc (CSRep (RCoTrans r0 r1)) e0 j ts ord xs kos es conCodes de0 lcode cv0 ifields)

-- | Force a 'MuDataO' under a pending 'CastStack'. A neutral witness gives 'FMNe'.
forceMuData ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) ->
    WfSig sig ->
    NoCoer g ->
    AllCastClosedO sig g env ->
    foreach (cs :: CastStack) (e :: Expr) ->
    HasType sig g (wrapCS cs e) t ->
    MuDataO sig rt d env codes g e ->
    ForcedMuDataO sig rt d env codes g (wrapCS cs e)
forceMuData sig g d ws nc acc cs e de (MkMuData j ts ord xs kos es conCodes lcode cv ifields) =
    forceMuDataCV sig g d ws nc acc cs e j ts ord xs kos es conCodes de lcode cv ifields
forceMuData _ _ _ _ _ _ cs _ _ (MuNe nv) = FMNe (forceNeVal cs nv)

-- | Reflection at Level 0: the neutral constructor at each skeleton.
reflect0 :: foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) -> NeVal sig g e -> Red0O sig rt s g e
reflect0 _ _ SKMatch nv = MVNe nv
reflect0 _ _ SKMult nv = MLVNe nv
reflect0 _ _ (SKPrim _) nv = PVNe nv
reflect0 _ _ (SKArr _ _) nv = RANe nv
reflect0 _ _ (SKBox _) nv = RBNe nv
reflect0 _ _ (SKCoArr _) nv = RCNe nv
reflect0 _ _ (SKCoArrR _) nv = RCRNe nv
reflect0 _ _ (SKCon _ _) nv = MuNe nv

-- | A forced neutral reduct is a 'Whnf'.
neReachWhnf :: NeReach sig g e -> Whnf sig g e
neReachWhnf (NeReach n st ne) = WhnfNe n st ne

-- | The weak-head normal form of an 'ArrValO'.
arrValWhnf :: ArrValO sig g e lam -> Whnf sig g e
arrValWhnf (AVBareLam (Is tm) (Is mp) (Is a) (Is b) st) = WhnfVal (ELam tm mp a b) st VLam
arrValWhnf (AVBareLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) st) = WhnfVal (ELamR tm vis mp a b) st VLamR
arrValWhnf (AVCastLam (Is tm) (Is mp) (Is a) (Is b) (Is r0) st) = WhnfVal (ECastR (ELam tm mp a b) r0) st (VCastR (CRVLam LVLam))
arrValWhnf (AVCastLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) (Is r0) st) = WhnfVal (ECastR (ELamR tm vis mp a b) r0) st (VCastR (CRVLam LVLamR))

-- | Reification at Level 0: each 'Red0O' witness reduces to a value or to a neutral term.
reify0 ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (s :: SkelTy) (e :: Expr) ->
    HasType sig g e a ->
    Red0O sig rt s g e ->
    Whnf sig g e
reify0 _ _ _ _ _ SKMatch _ _ (MVBare (Is m) st) = WhnfVal (EMatch m) st VMatch
reify0 _ _ _ _ _ SKMatch _ _ (MVCast (Is m) (Is r0) st) = WhnfVal (ECastR (EMatch m) r0) st (VCastR CRVMatch)
reify0 _ _ _ _ _ SKMatch _ _ (MVNe nv) = neReachWhnf (forceNeVal CSNone nv)
reify0 _ _ _ _ _ SKMult _ _ (MLVOneBare st) = WhnfVal EMultOne st VMultOne
reify0 _ _ _ _ _ SKMult _ _ (MLVOneCast (Is r0) st) = WhnfVal (ECastR EMultOne r0) st (VCastR CRVMultOne)
reify0 _ _ _ _ _ SKMult _ _ (MLVManyBare st) = WhnfVal EMultMany st VMultMany
reify0 _ _ _ _ _ SKMult _ _ (MLVManyCast (Is r0) st) = WhnfVal (ECastR EMultMany r0) st (VCastR CRVMultMany)
reify0 _ _ _ _ _ SKMult _ _ (MLVMulBare (Is p) (Is q) st) = WhnfVal (EMultMul p q) st VMultMul
reify0 _ _ _ _ _ SKMult _ _ (MLVMulCast (Is p) (Is q) (Is r0) st) = WhnfVal (ECastR (EMultMul p q) r0) st (VCastR CRVMultMul)
reify0 _ _ _ _ _ SKMult _ _ (MLVNe nv) = neReachWhnf (forceNeVal CSNone nv)
reify0 _ _ _ _ _ (SKPrim _) _ _ (PVBare (Is l) _ st) = WhnfVal (ELit l) st VLit
reify0 _ _ _ _ _ (SKPrim _) _ _ (PVCast (Is l) (Is r0) _ st) = WhnfVal (ECastR (ELit l) r0) st (VCastR CRVLit)
reify0 _ _ _ _ _ (SKPrim _) _ _ (PVNe nv) = neReachWhnf (forceNeVal CSNone nv)
reify0 _ _ _ _ _ (SKArr _ _) _ _ (RedArrO _ av _) = arrValWhnf av
reify0 _ _ _ _ _ (SKArr _ _) _ _ (RANe nv) = neReachWhnf (forceNeVal CSNone nv)
reify0 _ _ _ _ _ (SKBox _) _ _ (RedBoxO _ bv _) = case bv of
    BVBare (Is tm) (Is a) (Is b) st -> WhnfVal (ETLam tm (KTy a) b) st VTLam
    BVCast (Is tm) (Is a) (Is b) (Is r0) st -> WhnfVal (ECastR (ETLam tm (KTy a) b) r0) st (VCastR (CRVLam LVTLam))
reify0 _ _ _ _ _ (SKBox _) _ _ (RBNe nv) = neReachWhnf (forceNeVal CSNone nv)
reify0 _ _ _ _ _ (SKCoArr _) _ _ (RedCoArrO _ cv _) = case cv of
    CAVBare (Is t1) (Is t2) (Is b) st -> WhnfVal (ECoLam t1 t2 b) st VCoLam
    CAVCast (Is t1) (Is t2) (Is b) (Is r0) st -> WhnfVal (ECastR (ECoLam t1 t2 b) r0) st (VCastR (CRVLam LVCoLam))
reify0 _ _ _ _ _ (SKCoArr _) _ _ (RCNe nv) = neReachWhnf (forceNeVal CSNone nv)
reify0 _ _ _ _ _ (SKCoArrR _) _ _ (RedCoArrRO _ cv _) = case cv of
    CARBare (Is t1) (Is t2) (Is b) st -> WhnfVal (ECoLamR t1 t2 b) st VCoLamR
    CARCast (Is t1) (Is t2) (Is b) (Is r0) st -> WhnfVal (ECastR (ECoLamR t1 t2 b) r0) st (VCastR (CRVLam LVCoLamR))
reify0 _ _ _ _ _ (SKCoArrR _) _ _ (RCRNe nv) = neReachWhnf (forceNeVal CSNone nv)
reify0 sig _ g ws nc (SKCon d _) e de (MkMuData j ts ord xs kos es _ _ cv _) =
    forceConValWhnf sig g d ws nc CSNone e j ts ord xs kos es de cv
reify0 _ _ _ _ _ (SKCon _ _) _ _ (MuNe nv) = neReachWhnf (forceNeVal CSNone nv)

-- | Reification at Level 1: each 'Red1O' witness reduces to a value or to a neutral term.
reify1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (t :: Ty) (e :: Expr) ->
    HasType sig g e a ->
    Red1O sig rt t g e ->
    Whnf sig g e
reify1 sig rt g ws nc t e de (R1Base _ r0) = reify0 sig rt g ws nc (skel0 sig rt t) e de r0
reify1 _ _ _ _ _ _ _ _ (R1AllType (Is tm) (Is body) st _) = WhnfVal (ETLam tm KType body) st VTLam
reify1 _ _ _ _ _ (TAll _ _ (KTy a) _) _ _ (R1AllIdx (Is tm) (Is body) st _) = WhnfVal (ETLam tm (KTy a) body) st VTLam
reify1 _ _ _ _ _ _ _ _ (R1Arr _ bav _ _) = case bav of
    BAVLam (Is tm) (Is mp) (Is a) (Is b) st -> WhnfVal (ELam tm mp a b) st VLam
    BAVLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) st -> WhnfVal (ELamR tm vis mp a b) st VLamR
reify1 _ _ _ _ _ (TPi _ vis mp a _) _ _ (R1Pi (Is tm) (Is body) st _ _) = WhnfVal (ELamR tm vis mp a body) st VLamR
reify1 _ _ _ _ _ (TCoArr t1 t2 _) _ _ (R1CoArr (Is body) st _) = WhnfVal (ECoLam t1 t2 body) st VCoLam
reify1 _ _ _ _ _ (TCoArrR t1 t2 _) _ _ (R1CoArrR (Is body) st _) = WhnfVal (ECoLamR t1 t2 body) st VCoLamR
reify1 _ _ _ _ _ _ _ _ (R1Ne nv) = neReachWhnf (forceNeVal CSNone nv)

--------------------------------------------------------------------------------
-- Eliminators
--------------------------------------------------------------------------------

{- | Eliminate 'RedArrO' on an application @EApp f u@ at @g@. A cast lambda
pushes the cast with 'SPushRApp' or 'SPushRAppR'. See Note [Eliminators of
the open relation].
-}
elimRedArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    World sig WkId g g ->
    foreach (sA :: SkelTy) (sB :: SkelTy) (f :: Expr) (u :: Expr) ->
    HasType sig g (EApp f u) res ->
    Red0O sig rt (SKArr sA sB) g f ->
    Red0O sig rt sA g u ->
    Red0O sig rt sB g (EApp f u)
elimRedArr sig rt _ _ _ _ sB _ u _ (RANe nv) _ = case forceNeVal CSNone nv of
    NeReach n st ne -> reflect0 sig rt sB (NVBase (EApp n u) (NeApp ne) (stepsAppL st))
elimRedArr sig rt g ws wid sA sB f u dapp (RedArrO _ av fn) ru =
    case av of
        AVBareLam (Is tm) (Is mp) (Is a) (Is b) st ->
            let stepsL = stepsAppL st
                dLamApp = preserveNcs sig g ws (EApp f u) (EApp (ELam tm mp a b) u) dapp stepsL
             in red0Expand sig rt sB stepsL (fn wid (Is u) dLamApp ru)
        AVBareLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) st ->
            let stepsL = stepsAppL st
                dLamApp = preserveNcs sig g ws (EApp f u) (EApp (ELamR tm vis mp a b) u) dapp stepsL
             in red0Expand sig rt sB stepsL (fn wid (Is u) dLamApp ru)
        AVCastLam (Is tm) (Is mp) (Is a) (Is b) (Is r0) st ->
            let stepsToPush = ncsTrans (stepsAppL st) (ncsSingle Refl SPushRApp)
                dPushed = preserveNcs sig g ws (EApp f u) (ECastR (EApp (ELam tm mp a b) (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) dapp stepsToPush
             in elimPushedApp sig rt g sA sB (ELam tm mp a b) u r0 dPushed (\ix d rx -> fn wid ix d rx) ru stepsToPush
        AVCastLamR (Is tm) (Is vis) (Is mp) (Is a) (Is b) (Is r0) st ->
            let stepsToPush = ncsTrans (stepsAppL st) (ncsSingle Refl SPushRAppR)
                dPushed = preserveNcs sig g ws (EApp f u) (ECastR (EApp (ELamR tm vis mp a b) (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) dapp stepsToPush
             in elimPushedApp sig rt g sA sB (ELamR tm vis mp a b) u r0 dPushed (\ix d rx -> fn wid ix d rx) ru stepsToPush

-- | Eliminate a pushed application @ECastR (EApp lam (ECastR u _)) _@.
elimPushedApp ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sA :: SkelTy) (sB :: SkelTy) (lam :: Expr) (u :: Expr) (r0 :: RCo) ->
    HasType sig g (ECastR (EApp lam (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) res ->
    (forall (x :: Expr) (r :: Ty). Is x -> HasType sig g (EApp lam x) r -> Red0O sig rt sA g x -> Red0O sig rt sB g (EApp lam x)) ->
    Red0O sig rt sA g u ->
    NonCastSteps sig g orig (ECastR (EApp lam (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) ->
    Red0O sig rt sB g orig
elimPushedApp sig rt g sA sB lam u r0 dPushed fn ru stepsToPush =
    case dPushed of
        TyCastR dInner hrcoRes _ -> pushedAppInner sig rt g sA sB lam u r0 dInner hrcoRes dPushed fn ru stepsToPush
        TyCastRPrim dInner hrcoRes -> pushedAppInner sig rt g sA sB lam u r0 dInner hrcoRes dPushed fn ru stepsToPush

-- | The shared part of 'elimPushedApp': cast the argument, apply, and cast the result.
pushedAppInner ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sA :: SkelTy) (sB :: SkelTy) (lam :: Expr) (u :: Expr) (r0 :: RCo) ->
    HasType sig g (EApp lam (ECastR u (RCoSym (RCoFunDom r0)))) res1 ->
    RCoHas sig g (RCoFunInst r0 u) res1 res2 ->
    HasType sig g (ECastR (EApp lam (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) res2 ->
    (forall (x :: Expr) (r :: Ty). Is x -> HasType sig g (EApp lam x) r -> Red0O sig rt sA g x -> Red0O sig rt sB g (EApp lam x)) ->
    Red0O sig rt sA g u ->
    NonCastSteps sig g orig (ECastR (EApp lam (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u)) ->
    Red0O sig rt sB g orig
pushedAppInner sig rt g sA sB lam u r0 dInner hrcoRes dP fn ru steps =
    let castArg :: HasType sig g (ECastR u (RCoSym (RCoFunDom r0))) dom -> Red0O sig rt sA g (ECastR u (RCoSym (RCoFunDom r0)))
        castArg duCast@(TyCastR du hrcoDom _) = applyCastRep (castClosedRed0 sig rt sA g) u (RCoSym (RCoFunDom r0)) du hrcoDom duCast ru
        castArg duCast@(TyCastRPrim du hrcoDom) = applyCastRep (castClosedRed0 sig rt sA g) u (RCoSym (RCoFunDom r0)) du hrcoDom duCast ru
        ruCast = case dInner of
            TyApp _ duCast -> castArg duCast
            TyAppR _ duCast -> castArg duCast
        rbInner = fn (Is (ECastR u (RCoSym (RCoFunDom r0)))) dInner ruCast
        rbPushed = applyCastRep (castClosedRed0 sig rt sB g) (EApp lam (ECastR u (RCoSym (RCoFunDom r0)))) (RCoFunInst r0 u) dInner hrcoRes dP rbInner
     in red0Expand sig rt sB steps rbPushed

-- | Eliminate 'RedBoxO' on an index-type application @ETApp f t@ at @g@.
elimRedBox ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    World sig WkId g g ->
    foreach (sB :: SkelTy) (f :: Expr) (t :: Ty) ->
    HasType sig g (ETApp f t) res ->
    Red0O sig rt (SKBox sB) g f ->
    Red0O sig rt sB g (ETApp f t)
elimRedBox sig rt _ _ _ sB _ t _ (RBNe nv) = case forceNeVal CSNone nv of
    NeReach n st ne -> reflect0 sig rt sB (NVBase (ETApp n t) (NeTApp ne) (stepsTAppL st))
elimRedBox sig rt g ws wid sB f t dtapp (RedBoxO _ bv fn) =
    case bv of
        BVBare (Is tm) (Is a) (Is b) st ->
            let stepsL = stepsTAppL st
                dLam = preserveNcs sig g ws (ETApp f t) (ETApp (ETLam tm (KTy a) b) t) dtapp stepsL
             in red0Expand sig rt sB stepsL (fn wid (Is t) dLam)
        BVCast (Is tm) (Is a) (Is b) (Is r0) st ->
            let stepsL = stepsTAppL st
                dCastApp = preserveNcs sig g ws (ETApp f t) (ETApp (ECastR (ETLam tm (KTy a) b) r0) t) dtapp stepsL
             in case progressOpen sig g ws (worldNoCoer wid) (ETApp (ECastR (ETLam tm (KTy a) b) r0) t) dCastApp of
                    OpenDone v -> case v of {}
                    OpenBlocked _ act -> tlamCastNoActive act
                    OpenNext _ stPush -> case stPush of
                        STAppL stBad -> valueNoStep (VCastR (CRVLam LVTLam)) stBad
                        SPushRTAppArr shk _ -> case shk of {}
                        SPushRTAppK _ ->
                            let stepsToPush = ncsTrans stepsL (ncsSingle Refl stPush)
                                dPushed = preserveNcs sig g ws (ETApp f t) (ECastR (ETApp (ETLam tm (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) (RCoInstK r0 t)) dtapp stepsToPush
                             in case dPushed of
                                    TyCastR dInner hrcoRes _ ->
                                        red0Expand
                                            sig
                                            rt
                                            sB
                                            stepsToPush
                                            (applyCastRep (castClosedRed0 sig rt sB g) (ETApp (ETLam tm (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) (RCoInstK r0 t) dInner hrcoRes dPushed (fn wid (Is (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) dInner))
                                    TyCastRPrim dInner hrcoRes ->
                                        red0Expand
                                            sig
                                            rt
                                            sB
                                            stepsToPush
                                            (applyCastRep (castClosedRed0 sig rt sB g) (ETApp (ETLam tm (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) (RCoInstK r0 t) dInner hrcoRes dPushed (fn wid (Is (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r0)))))) dInner))

-- | Eliminate 'RedCoArrO' on a nominal coercion application @ECoApp f co@ at @g@.
elimRedCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    World sig WkId g g ->
    foreach (sB :: SkelTy) (f :: Expr) (co :: Co) ->
    HasType sig g (ECoApp f co) res ->
    Red0O sig rt (SKCoArr sB) g f ->
    Red0O sig rt sB g (ECoApp f co)
elimRedCoArr sig rt _ _ _ sB _ co _ (RCNe nv) = case forceNeVal CSNone nv of
    NeReach n st ne -> reflect0 sig rt sB (NVBase (ECoApp n co) (NeCoApp ne) (stepsCoAppL st))
elimRedCoArr sig rt g ws wid sB f co dcoapp (RedCoArrO _ cv fn) =
    case cv of
        CAVBare (Is t1) (Is t2) (Is b) st ->
            let stepsL = stepsCoAppL st
                dLam = preserveNcs sig g ws (ECoApp f co) (ECoApp (ECoLam t1 t2 b) co) dcoapp stepsL
             in red0Expand sig rt sB stepsL (fn wid (Is co) dLam)
        CAVCast (Is t1) (Is t2) (Is b) (Is r0) st ->
            let stepsToPush = ncsTrans (stepsCoAppL st) (ncsSingle Refl SPushRCoApp)
                dPushed = preserveNcs sig g ws (ECoApp f co) (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) (RCoCoInst r0 co)) dcoapp stepsToPush
             in case dPushed of
                    TyCastR dInner hrcoRes _ ->
                        red0Expand
                            sig
                            rt
                            sB
                            stepsToPush
                            (applyCastRep (castClosedRed0 sig rt sB g) (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) (RCoCoInst r0 co) dInner hrcoRes dPushed (fn wid (Is (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) dInner))
                    TyCastRPrim dInner hrcoRes ->
                        red0Expand
                            sig
                            rt
                            sB
                            stepsToPush
                            (applyCastRep (castClosedRed0 sig rt sB g) (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) (RCoCoInst r0 co) dInner hrcoRes dPushed (fn wid (Is (CoTrans (CoCoArrL r0) (CoTrans co (CoSym (CoCoArrR r0))))) dInner))

-- | Eliminate 'RedCoArrRO' on a representational coercion application @ECoAppR f rco@ at @g@.
elimRedCoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    World sig WkId g g ->
    foreach (sB :: SkelTy) (f :: Expr) (rco :: RCo) ->
    HasType sig g (ECoAppR f rco) res ->
    Red0O sig rt (SKCoArrR sB) g f ->
    Red0O sig rt sB g (ECoAppR f rco)
elimRedCoArrR sig rt _ _ _ sB _ rco _ (RCRNe nv) = case forceNeVal CSNone nv of
    NeReach n st ne -> reflect0 sig rt sB (NVBase (ECoAppR n rco) (NeCoAppR ne) (stepsCoAppRL st))
elimRedCoArrR sig rt g ws wid sB f rco dcoapp (RedCoArrRO _ cv fn) =
    case cv of
        CARBare (Is t1) (Is t2) (Is b) st ->
            let stepsL = stepsCoAppRL st
                dLam = preserveNcs sig g ws (ECoAppR f rco) (ECoAppR (ECoLamR t1 t2 b) rco) dcoapp stepsL
             in red0Expand sig rt sB stepsL (fn wid (Is rco) dLam)
        CARCast (Is t1) (Is t2) (Is b) (Is r0) st ->
            let stepsToPush = ncsTrans (stepsCoAppRL st) (ncsSingle Refl SPushRCoAppR)
                dPushed = preserveNcs sig g ws (ECoAppR f rco) (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) (RCoRCoInst r0 rco)) dcoapp stepsToPush
             in case dPushed of
                    TyCastR dInner hrcoRes _ ->
                        red0Expand
                            sig
                            rt
                            sB
                            stepsToPush
                            (applyCastRep (castClosedRed0 sig rt sB g) (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) (RCoRCoInst r0 rco) dInner hrcoRes dPushed (fn wid (Is (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) dInner))
                    TyCastRPrim dInner hrcoRes ->
                        red0Expand
                            sig
                            rt
                            sB
                            stepsToPush
                            (applyCastRep (castClosedRed0 sig rt sB g) (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) (RCoRCoInst r0 rco) dInner hrcoRes dPushed (fn wid (Is (RCoTrans (RCoRCoArrL r0) (RCoTrans rco (RCoSym (RCoRCoArrR r0))))) dInner))
