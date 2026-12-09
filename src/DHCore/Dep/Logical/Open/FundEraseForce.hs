{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Forcing of a constructor value of the binary erasure relation (step
13b-5b): the source pushes its casts into the constructor, and the runtime
term does not move. See Note [Binary forcing].
-}
module DHCore.Dep.Logical.Open.FundEraseForce (
    castAtE,
    castPosE,
    ForcedE (..),
    forceConValE,
    BareE (..),
    bareAtConAppE,
) where

import DHCore.Dep.Context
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
import DHCore.Dep.EraseThm (RStepsTo, RTerm (..))
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Logical.NbE (tConAppAbsurd (..))
import DHCore.Dep.Logical.Open.Elim (ConSlotsOkO (..), ForcedConValO (..), algDeclVal, castConNoActive, castConSlotsOk, castRConNoActive)
import DHCore.Dep.Logical.Open.EraseRel (
    AtE,
    InterpFieldsE (..),
    InterpPosE (..),
    MuDataE (..),
    RelArr (..),
    RelBox (..),
    RelCoArr (..),
    RelCoArrR (..),
    RelE0List,
    castArrVal,
    castBoxVal,
    castCoArrRVal,
    castCoArrVal,
    castConVal,
    relCast,
 )
import DHCore.Dep.Logical.Open.Relation (ConValO (..))
import DHCore.Dep.Logical.Open.Steps
import DHCore.Dep.Logical.Skeleton (PosCode, SkelTy (..))
import DHCore.Dep.ScopedSelector.OpenReflect (OpenProgress (..), progressOpen)
import DHCore.Dep.Sig
import DHCore.Dep.Step
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Binary forcing]
~~~~~~~~~~~~~~~~~~~~~~~~
A case reduces only when its scrutinee is a bare constructor. In the
binary relation the scrutinee is a 'MuDataE' value: the source reaches a
constructor through cast layers ('ConValO'), and the runtime term reaches
'RCon', because erasure removes the casts. 'forceConValE' fuses the cast
layers and pushes the cast into the constructor, as 'forceMuData' in
"DHCore.Dep.Logical.Open.Elim" does. The push puts a cast on each lazy
field. The runtime fields do not change. So the field relation
('InterpFieldsE') moves only on the source side, by the cast closure
'castPosE'.

The cast closure of 'RelE0' takes no premise ('relCast'). So the push
needs only the 'SlotsOk' of the constructor before the push, for the shape
of the fields. It does not need the typing after the push, unlike
'castPushFieldsNom' and 'castPushFieldsRep'. The closed context has no
coercion variables ('NCNil'), so 'progressOpen' applies.
-}

-- | One outer cast on the source side of a base parameter relation.
castAtE ::
    foreach (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) (n :: Nat) (e :: Expr) (oc :: OuterCast) ->
    AtE sig (RelE0List sig rt ss) n e r ->
    AtE sig (RelE0List sig rt ss) n (wrapOC oc e) r
castAtE sig rt [] _ e oc rel = relCast sig rt SKMatch e oc rel
castAtE sig rt (s : _) Zero e oc rel = relCast sig rt s e oc rel
castAtE sig rt (_ : ss) (Succ n) e oc rel = castAtE sig rt ss n e oc rel

-- | One outer cast on the source side of a field relation.
castPosE ::
    foreach (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) (e :: Expr) (oc :: OuterCast) ->
    InterpPosE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) code e r ->
    InterpPosE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) code (wrapOC oc e) r
castPosE sig rt ss e oc (IPBaseE (Is n) rel) = IPBaseE (Is n) (castAtE sig rt ss n e oc rel)
castPosE _ _ _ e oc (IPSelfE (MkMuDataE j ts ord xs kos es rs codes lcode cv rst rdy ifs)) =
    IPSelfE (MkMuDataE j ts ord xs kos es rs codes lcode (castConVal e oc cv) rst rdy ifs)
castPosE sig _ _ e oc (IPArrE (RelArr av rst fn)) = IPArrE (RelArr (castArrVal sig e oc av) rst fn)
castPosE sig _ _ e oc (IPBoxE (RelBox bv rst fn)) = IPBoxE (RelBox (castBoxVal sig e oc bv) rst fn)
castPosE sig _ _ e oc (IPCoArrE (RelCoArr cv rst fn)) = IPCoArrE (RelCoArr (castCoArrVal sig e oc cv) rst fn)
castPosE sig _ _ e oc (IPCoArrRE (RelCoArrR cv rst fn)) = IPCoArrRE (RelCoArrR (castCoArrRVal sig e oc cv) rst fn)

-- | Push a nominal cast across each field of 'kpushEs', as 'castPushFieldsNom'.
castPushFieldsNomE ::
    foreach (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (slots :: List Slot) ->
    SlotsOk sig [] slots xs kos es slotEnvOrig ->
    FieldsReady ELit (slotOrder slots) es ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes es rs ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes (kpushEs slots c xs kos es) rs
castPushFieldsNomE _ _ _ _ _ _ _ [] ok0 _ ifields = case ok0 of
    SlotsNil -> case ifields of
        IFNilE -> IFNilE
castPushFieldsNomE sig rt ss c (x : xs) kos es (SEx KType : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNomE sig rt ss (CoInst c (CoRefl x)) xs kos es slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c (x : xs) kos es (SEx (KUnboxed _) : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNomE sig rt ss (CoInst c (CoRefl x)) xs kos es slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c (x : xs) kos es (SEx (KTy _) : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNomE sig rt ss (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c (x : xs) kos es (SEx (KFun _ _ _) : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNomE sig rt ss (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c (x : xs) kos es (SEx (KCoFun _ _ _) : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNomE sig rt ss (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c xs (ko : kos) es (SEq _ : slots) (SlotsEq _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNomE sig rt ss (kpushNextEq c ko) xs kos es slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c xs (_ : kos) es (SEqR _ : slots) (SlotsEqR _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNomE sig rt ss (CoCod (CoCod c)) xs kos es slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c xs (_ : kos) es (SSizeOrd _ _ _ _ : slots) (SlotsSizeOrd _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsNomE sig rt ss (CoSizeArrCod c) xs kos es slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c xs kos (_ : es) (SPrimField _ : slots) (SlotsPrim _ ok0) rdy (IFConsE ip irest) = case rdy of
    ReadyPrim rdy' -> IFConsE ip (castPushFieldsNomE sig rt ss c xs kos es slots ok0 rdy' irest)
    ReadyErased er _ -> case er of {}
    ReadyLazy lz _ -> case lz of {}
castPushFieldsNomE sig rt ss c xs kos (e : es) (SField _ _ : slots) (SlotsField _ ok0) rdy (IFConsE ip irest) = case rdy of
    ReadyErased er _ -> case er of {}
    ReadyLazy _ rdy' ->
        IFConsE
            (castPosE sig rt ss e (OCNom (CoPiDom c)) ip)
            (castPushFieldsNomE sig rt ss (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es slots ok0 rdy' irest)

-- | Push a representational cast across each field of 'pushEsOrdR', as 'castPushFieldsRep'.
castPushFieldsRepE ::
    foreach (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) (j :: Nat) (rco :: RCo) (xs0 :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) (slots :: List Slot) ->
    SlotsOk sig [] slots xsOrig kos es slotEnvOrig ->
    FieldsReady ELit (slotOrder slots) es ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes es rs ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0) rs
castPushFieldsRepE _ _ _ _ _ _ _ _ _ _ _ [] ok0 _ ifields = case ok0 of
    SlotsNil -> case ifields of
        IFNilE -> IFNilE
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SEx KType : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SEx (KUnboxed _) : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SEx (KTy _) : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRepE sig rt ss j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SEx (KFun _ _ _) : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRepE sig rt ss j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SEx (KCoFun _ _ _) : slots) (SlotsEx _ ok0) rdy ifields = case rdy of
    ReadyErased _ rdy' -> castPushFieldsRepE sig rt ss j rco xs0 (Succ k) kos es kos0 es0 slots ok0 rdy' ifields
    ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SEq _ : slots) (SlotsEq _ ok0) rdy ifields = case kos of
    _ : kos' -> case rdy of
        ReadyErased _ rdy' -> castPushFieldsRepE sig rt ss j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' ifields
        ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SEqR _ : slots) (SlotsEqR _ ok0) rdy ifields = case kos of
    _ : kos' -> case rdy of
        ReadyErased _ rdy' -> castPushFieldsRepE sig rt ss j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' ifields
        ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SSizeOrd _ _ _ _ : slots) (SlotsSizeOrd _ ok0) rdy ifields = case kos of
    _ : kos' -> case rdy of
        ReadyErased _ rdy' -> castPushFieldsRepE sig rt ss j rco xs0 (Succ (Succ k)) kos' es kos0 es0 slots ok0 rdy' ifields
        ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SPrimField _ : slots) (SlotsPrim _ ok0) rdy ifields = case es of
    _ : es' -> case ifields of
        IFConsE ip irest -> case rdy of
            ReadyPrim rdy' -> IFConsE ip (castPushFieldsRepE sig rt ss j rco xs0 (Succ k) kos es' kos0 es0 slots ok0 rdy' irest)
            ReadyErased er _ -> case er of {}
            ReadyLazy lz _ -> case lz of {}
castPushFieldsRepE sig rt ss j rco xs0 k kos es kos0 es0 (SField _ _ : slots) (SlotsField _ ok0) rdy ifields = case es of
    e : es' -> case ifields of
        IFConsE ip irest -> case rdy of
            ReadyErased er _ -> case er of {}
            ReadyLazy _ rdy' ->
                IFConsE
                    (castPosE sig rt ss e (OCRep (RCoField j k xs0 kos0 es0 rco)) ip)
                    (castPushFieldsRepE sig rt ss j rco xs0 (Succ k) kos es' kos0 es0 slots ok0 rdy' irest)

-- | A constructor value after the cast stack is forced, with the field relation at the forced fields.
type ForcedE :: Sig -> RoleTable -> Nat -> List SkelTy -> List (List PosCode) -> List PosCode -> Expr -> Nat -> List SlotTag -> List RTerm -> Type
data ForcedE sig rt d ss codes conCodes e j ord rs where
    ForcedE ::
        foreach (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
        ForcedConValO sig d [] e j ts ord xs kos es ->
        InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes es rs ->
        ForcedE sig rt d ss codes conCodes e j ord rs

-- | Prepend source steps to a 'ForcedE'.
prependForcedE :: StepsTo sig [] e1 e2 -> ForcedE sig rt d ss codes conCodes e2 j ord rs -> ForcedE sig rt d ss codes conCodes e1 j ord rs
prependForcedE s (ForcedE ts xs kos es (FCVBare st rdy) ifields) = ForcedE ts xs kos es (FCVBare (stepsTrans s st) rdy) ifields
prependForcedE s (ForcedE ts xs kos es (FCVCast r0 st crv rdy) ifields) = ForcedE ts xs kos es (FCVCast r0 (stepsTrans s st) crv rdy) ifields

-- | Finish a nominal constructor-cast push after 'SPush', as 'castClosedMuNomPush'.
nomPushE ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ss :: List SkelTy) ->
    foreach (e :: Expr) (co :: Co) (j :: Nat) (ts :: List Ty) (ks :: List Kind) (cs :: List Con) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (eNext :: Expr) ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    StepsTo sig [] (ECast e co) (ECast (ECon d j ts (slotOrder slots) xs kos es) co) ->
    HasType sig [] (ECast (ECon d j ts (slotOrder slots) xs kos es) co) t2 ->
    FieldsReady ELit (slotOrder slots) es ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes es rs ->
    Step sig [] (ECast (ECon d j ts (slotOrder slots) xs kos es) co) eNext ->
    CoHas sig [] co u1 u2 ->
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
    ForcedE sig rt d ss codes conCodes (ECast e co) j (slotOrder slots) rs
nomPushE sig rt _ ss _ co j _ ks _ slots xs kos es _ ld lcon stepsToCast dcastV0 ready' ifields stPush hco eqPush eqNext =
    case coEnds sig [] co hco of
        Is2 _ u2 -> case isConSpineVal (tConSpine u2) eqPush of
            Is2 _ ts2 -> case eqNext of
                Refl -> case castConSlotsOk dcastV0 ld lcon of
                    ConSlotsOkO ok0 ->
                        ForcedE
                            ts2
                            (kpushXs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                            (kpushKos slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                            (kpushEs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es)
                            ( FCVBare
                                (stepsTrans stepsToCast (stepsSingle stPush))
                                (readyKpushEs slots (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es ok0 ready')
                            )
                            (castPushFieldsNomE sig rt ss (kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero) xs kos es slots ok0 ready' ifields)

-- | Finish a representational constructor-cast push after 'SPushRCon', as 'castClosedMuRepPush'.
repPushE ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ss :: List SkelTy) ->
    WfSig sig ->
    foreach (rco :: RCo) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (eNext :: Expr) ->
    HasType sig [] (ECastR (ECon d j ts ord xs kos es) rco) t2 ->
    FieldsReady ELit ord es ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes es rs ->
    Step sig [] (ECastR (ECon d j ts ord xs kos es) rco) eNext ->
    RCoHas sig [] rco u1 u2 ->
    tConSpine u2 :~: IsConSpine d ts' ->
    eNext :~: ECon d j ts' ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es) ->
    ForcedE sig rt d ss codes conCodes (ECastR (ECon d j ts ord xs kos es) rco) j ord rs
repPushE sig rt _ ss _ rco j _ ord xs kos es _ dcastR ready' ifields stPush hrco eqPush eqNext =
    case rcoEnds sig [] rco hrco of
        Is2 _ u2 -> case isConSpineVal (tConSpine u2) eqPush of
            Is2 _ ts2 -> case eqNext of
                Refl -> case dcastR of
                    TyCastR (TyCon ld lcon _ ok0) _ _ -> case algDeclVal sig ld of
                        Is2 _ cs -> case lookupVal cs lcon of
                            Is (MkCon slots) ->
                                ForcedE
                                    ts2
                                    (pushXsOrdR ord j rco xs Zero xs kos es)
                                    (pushKosOrdR ord j rco xs Zero kos es kos es)
                                    (pushEsOrdR ord j rco xs Zero kos es kos es)
                                    (FCVBare (stepsSingle stPush) (readyPushEsOrdR ord j rco xs Zero kos es kos es ready'))
                                    (castPushFieldsRepE sig rt ss j rco xs Zero kos es kos es slots ok0 ready' ifields)
                    TyCastRPrim (TyCon ld lcon _ ok0) _ -> case algDeclVal sig ld of
                        Is2 _ cs -> case lookupVal cs lcon of
                            Is (MkCon slots) ->
                                ForcedE
                                    ts2
                                    (pushXsOrdR ord j rco xs Zero xs kos es)
                                    (pushKosOrdR ord j rco xs Zero kos es kos es)
                                    (pushEsOrdR ord j rco xs Zero kos es kos es)
                                    (FCVBare (stepsSingle stPush) (readyPushEsOrdR ord j rco xs Zero kos es kos es ready'))
                                    (castPushFieldsRepE sig rt ss j rco xs Zero kos es kos es slots ok0 ready' ifields)

-- | Force a 'ConValO' under a pending 'CastStack', with its field relation (structural on 'ConValO'), as 'forceMuDataCV'.
forceConValE ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ss :: List SkelTy) ->
    WfSig sig ->
    foreach (cs :: CastStack) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    HasType sig [] (wrapCS cs e) t ->
    ConValO sig d [] e j ts ord xs kos es ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes es rs ->
    ForcedE sig rt d ss codes conCodes (wrapCS cs e) j ord rs
forceConValE sig rt d ss ws cs e j ts ord xs kos es de (CVBare ncs ready) ifields = case cs of
    CSNone -> ForcedE ts xs kos es (FCVBare (ncsToSteps ncs) ready) ifields
    CSNom co ->
        let stepsToCast = liftCastNonCast co ncs
            dcastV0 = preserveSteps sig [] ws (ECast e co) (ECast (ECon d j ts ord xs kos es) co) de stepsToCast
         in case progressOpen sig [] ws NCNil (ECast (ECon d j ts ord xs kos es) co) dcastV0 of
                OpenDone v -> case v of {}
                OpenBlocked _ act -> castConNoActive ready act
                OpenNext (Is eNext) stPush -> case stPush of
                    SCastCong _ stBad -> valueNoStep (VCon ready) stBad
                    SCastLam lv -> case lv of {}
                    SCastCon ready' hco eqSp ->
                        ForcedE ts xs kos es (FCVCast (RCoSub co) (stepsTrans stepsToCast (stepsSingle stPush)) (CRVCast ready' (RCSub hco) eqSp) ready') ifields
                    SPush ld lcon ready' hco eqPush ->
                        case algDeclVal sig ld of
                            Is2 ks csCons -> case lookupVal csCons lcon of
                                Is (MkCon slots) ->
                                    nomPushE sig rt d ss e co j ts ks csCons slots xs kos es eNext ld lcon stepsToCast dcastV0 ready' ifields stPush hco eqPush Refl
    CSRep rco ->
        let stepsToCast = liftCastRNonCast rco ncs
            dcastV0 = preserveSteps sig [] ws (ECastR e rco) (ECastR (ECon d j ts ord xs kos es) rco) de stepsToCast
         in case progressOpen sig [] ws NCNil (ECastR (ECon d j ts ord xs kos es) rco) dcastV0 of
                OpenDone (VCastR crv) -> ForcedE ts xs kos es (FCVCast rco stepsToCast crv ready) ifields
                OpenBlocked _ act -> castRConNoActive ready act
                OpenNext (Is eNext) stPush -> case stPush of
                    SCastRCong _ stBad -> valueNoStep (VCon ready) stBad
                    SPushRCon ready' hrco eqPush ->
                        prependForcedE stepsToCast (repPushE sig rt d ss ws rco j ts ord xs kos es eNext dcastV0 ready' ifields stPush hrco eqPush Refl)
forceConValE sig rt d ss ws cs e j ts ord xs kos es de (CVNom e0 c0 cv0 ncs) ifields = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig [] ws e (ECast e0 c0) de steps0
         in prependForcedE steps0 (forceConValE sig rt d ss ws (CSNom c0) e0 j ts ord xs kos es de0 cv0 ifields)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastTrans)
            de0 = preserveSteps sig [] ws (ECast e c1) (ECast e0 (CoTrans c0 c1)) de steps0
         in prependForcedE steps0 (forceConValE sig rt d ss ws (CSNom (CoTrans c0 c1)) e0 j ts ord xs kos es de0 cv0 ifields)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRNom)
            de0 = preserveSteps sig [] ws (ECastR e r1) (ECastR e0 (RCoTrans (RCoSub c0) r1)) de steps0
         in prependForcedE steps0 (forceConValE sig rt d ss ws (CSRep (RCoTrans (RCoSub c0) r1)) e0 j ts ord xs kos es de0 cv0 ifields)
forceConValE sig rt d ss ws cs e j ts ord xs kos es de (CVRep e0 r0 cv0 ncs) ifields = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig [] ws e (ECastR e0 r0) de steps0
         in prependForcedE steps0 (forceConValE sig rt d ss ws (CSRep r0) e0 j ts ord xs kos es de0 cv0 ifields)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastNomR)
            de0 = preserveSteps sig [] ws (ECast e c1) (ECastR e0 (RCoTrans r0 (RCoSub c1))) de steps0
         in prependForcedE steps0 (forceConValE sig rt d ss ws (CSRep (RCoTrans r0 (RCoSub c1))) e0 j ts ord xs kos es de0 cv0 ifields)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRTrans)
            de0 = preserveSteps sig [] ws (ECastR e r1) (ECastR e0 (RCoTrans r0 r1)) de steps0
         in prependForcedE steps0 (forceConValE sig rt d ss ws (CSRep (RCoTrans r0 r1)) e0 j ts ord xs kos es de0 cv0 ifields)

-- | A constructor value at a constructor type after forcing: a bare constructor, with the field relation.
type BareE :: Sig -> RoleTable -> Nat -> List SkelTy -> List (List PosCode) -> Expr -> RTerm -> Type
data BareE sig rt d ss codes e r where
    BareE ::
        foreach (j :: Nat) (ord :: List SlotTag) (rs :: List RTerm) (conCodes :: List PosCode) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
        Lookup codes j conCodes ->
        RStepsTo r (RCon (Succ d) j ord rs) ->
        FieldsReady RLit ord rs ->
        StepsTo sig [] e (ECon d j ts ord xs kos es) ->
        FieldsReady ELit ord es ->
        InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) conCodes es rs ->
        BareE sig rt d ss codes e r

-- | A constructor value at @tConApp d ts@ does not end in a representational cast, as 'muDataBareAtConAppO'.
bareAtConAppE ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (ss :: List SkelTy) ->
    WfSig sig ->
    foreach (ts0 :: List Ty) (e :: Expr) ->
    HasType sig [] e (tConApp d ts0) ->
    MuDataE sig rt d (RelE0List sig rt ss) codes e r ->
    BareE sig rt d ss codes e r
bareAtConAppE sig rt d ss ws ts0 e de (MkMuDataE j ts ord xs kos es rs conCodes lcode cv rst rrdy ifields) =
    case forceConValE sig rt d ss ws CSNone e j ts ord xs kos es de cv ifields of
        ForcedE ts2 xs2 kos2 es2 fcv ifields2 -> case fcv of
            FCVBare st ready -> BareE j ord rs conCodes ts2 xs2 kos2 es2 lcode rst rrdy st ready ifields2
            FCVCast r0 st crv _ ->
                case preserveSteps sig [] ws e (ECastR (ECon d j ts2 ord xs2 kos2 es2) r0) de st of
                    TyCastR _ hrco _ -> case crv of
                        CRVLam lv -> case lv of {}
                        CRVNew _ neq hrco' eqSp -> case rcoUnique hrco hrco' of
                            Eq2 Refl Refl -> case tConSpineConApp d ts0 of
                                Refl -> case eqSp of
                                    Refl -> neqIrrefl neq
                        CRVCast _ hrco' eqSp -> case rcoUnique hrco hrco' of
                            Eq2 Refl Refl -> case tConSpineConApp d ts0 of
                                Refl -> case eqSp of {}
                    TyCastRPrim _ _ -> tConAppAbsurd d ts0 Refl
