{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typed data induction with constructor casts.
module DHCore.Dep.Logical.FixDataForce (
    FieldCasts (..),
    ForcedFields (..),
    CastIH (..),
    inductTypedData,
    inductTypedDataO,
    forceDataCon,
    wrapOpenCon,
    sameConstructorFields,
) where

import DHCore.Dep.Context (NoCoer (NCNil), tConSpineConApp)
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos, kpushNextEq (..), kpushParams (..), kpushXs, pushEsOrdR (..), pushKosOrdR, pushXsOrdR)
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Logical.FixDataInduction (DirectIH, inductData, inductDataO)
import DHCore.Dep.Logical.NbE (ConVal, InterpFields, MuData)
import qualified DHCore.Dep.Logical.NbE as Closed
import DHCore.Dep.Logical.Neutral (NeReach, forceNeVal)
import DHCore.Dep.Logical.Open.Elim (ConSlotsOkO (..), algDeclVal, castConNoActive, castConSlotsOk, castRConNoActive)
import DHCore.Dep.Logical.Open.Relation (ConValO (..), InterpFieldsO, MuDataO (..))
import DHCore.Dep.Logical.Open.Steps (CastStack (..), liftCastNonCast, liftCastRNonCast, ncsToSteps, preserveSteps, readyKpushEs, readyPushEsOrdR, stepsSingle, stepsTrans, wrapCS (..))
import DHCore.Dep.Logical.Skeleton (PosCode)
import DHCore.Dep.ScopedSelector.OpenReflect (OpenProgress (..), progressOpen)
import DHCore.Dep.Sig (Con (..), Is (..), Is2 (..), Lookup, RoleTable, Sig, Slot (..), lookupVal, slotOrder (..))
import DHCore.Dep.Step (Eq2 (..), coUnique, rcoUnique, stepUnique, valueNoStep)
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.List.Dependent.All (All2)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Origin of forced fields]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Nominal and representational constructor pushes wrap each lazy field in
a cast. A structural recursion proof must recurse on the original field
derivation. That derivation is a child of the scrutinee's semantic
evidence. The cast and the typing of the wrapped field are premises of the
induction hypothesis at that child.
-}

-- | Each observed field is the corresponding original field under one cast stack.
type FieldCasts :: List Expr -> List Expr -> Type
data FieldCasts es fs where
    FCNil :: FieldCasts [] []
    FCCons :: Is c -> FieldCasts es fs -> FieldCasts (e : es) (wrapCS c e : fs)

-- | Unchanged fields.
unchangedFields :: foreach (es :: List Expr) -> FieldCasts es es
unchangedFields [] = FCNil
unchangedFields (_ : es) = FCCons (Is CSNone) (unchangedFields es)

-- | The field casts introduced by a nominal constructor push.
nominalFields ::
    foreach (slots :: List Slot) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    FieldCasts es (kpushEs slots co xs kos es)
nominalFields [] _ [] [] [] SlotsNil = FCNil
nominalFields (SEx k : slots) co (x : xs) kos es (SlotsEx _ ok) = case k of
    KType -> nominalFields slots (CoInst co (CoRefl x)) xs kos es ok
    KUnboxed _ -> nominalFields slots (CoInst co (CoRefl x)) xs kos es ok
    KTy _ -> nominalFields slots (CoInst co (CoGRefl x (CoKindDom (KCoAllDom (RCoSub co))))) xs kos es ok
    KFun _ _ _ -> nominalFields slots (CoInst co (CoGReflFun x (KCoAllDom (RCoSub co)))) xs kos es ok
    KCoFun _ _ _ -> nominalFields slots (CoInst co (CoGReflFun x (KCoAllDom (RCoSub co)))) xs kos es ok
nominalFields (SEq _ : slots) co xs (ko : kos) es (SlotsEq _ ok) =
    nominalFields slots (kpushNextEq co ko) xs kos es ok
nominalFields (SEqR _ : slots) co xs (_ : kos) es (SlotsEqR _ ok) =
    nominalFields slots (CoCod (CoCod co)) xs kos es ok
nominalFields (SPrimField _ : slots) co xs kos (_ : es) (SlotsPrim _ ok) =
    FCCons (Is CSNone) (nominalFields slots co xs kos es ok)
nominalFields (SSizeOrd _ _ _ _ : slots) co xs (_ : kos) es (SlotsSizeOrd _ ok) =
    nominalFields slots (CoSizeArrCod co) xs kos es ok
nominalFields (SField _ _ : slots) co xs kos (e : es) (SlotsField _ ok) =
    FCCons (Is (CSNom (CoPiDom co))) (nominalFields slots (CoInstR co (CoGRefl (reflect e) (CoPiDom co))) xs kos es ok)

-- | The field casts introduced by a representational constructor push.
representationalFields ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs0 :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    FieldCasts es (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0)
representationalFields [] _ _ _ _ [] [] _ _ SlotsNil = FCNil
representationalFields (SEx kind : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ ok) = case kind of
    KType -> representationalFields slots j rco xs0 k kos es kos0 es0 ok
    KUnboxed _ -> representationalFields slots j rco xs0 k kos es kos0 es0 ok
    KTy _ -> representationalFields slots j rco xs0 (Succ k) kos es kos0 es0 ok
    KFun _ _ _ -> representationalFields slots j rco xs0 (Succ k) kos es kos0 es0 ok
    KCoFun _ _ _ -> representationalFields slots j rco xs0 (Succ k) kos es kos0 es0 ok
representationalFields (SEq _ : slots) j rco xs0 k (_ : kos) es kos0 es0 (SlotsEq _ ok) =
    representationalFields slots j rco xs0 (Succ (Succ k)) kos es kos0 es0 ok
representationalFields (SEqR _ : slots) j rco xs0 k (_ : kos) es kos0 es0 (SlotsEqR _ ok) =
    representationalFields slots j rco xs0 (Succ (Succ k)) kos es kos0 es0 ok
representationalFields (SPrimField _ : slots) j rco xs0 k kos (_ : es) kos0 es0 (SlotsPrim _ ok) =
    FCCons (Is CSNone) (representationalFields slots j rco xs0 (Succ k) kos es kos0 es0 ok)
representationalFields (SSizeOrd _ _ _ _ : slots) j rco xs0 k (_ : kos) es kos0 es0 (SlotsSizeOrd _ ok) =
    representationalFields slots j rco xs0 (Succ (Succ k)) kos es kos0 es0 ok
representationalFields (SField _ _ : slots) j rco xs0 k kos (_ : es) kos0 es0 (SlotsField _ ok) =
    FCCons (Is (CSRep (RCoField j k xs0 kos0 es0 rco))) (representationalFields slots j rco xs0 (Succ k) kos es kos0 es0 ok)

-- | The constructor and its field origins after forcing a typed term.
type ForcedFields :: Sig -> List Entry -> Nat -> Expr -> Nat -> List SlotTag -> List Expr -> Type
data ForcedFields sig g d e j ord es where
    ForcedFields ::
        foreach (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (fs :: List Expr) ->
        StepsTo sig g e (ECon d j ts ord xs kos fs) ->
        FieldsReady ELit ord fs ->
        FieldCasts es fs ->
        ForcedFields sig g d e j ord es

-- | Prepend steps to a constructor forcing derivation.
prependForce :: StepsTo sig g a b -> ForcedFields sig g d b j ord es -> ForcedFields sig g d a j ord es
prependForce s (ForcedFields ts xs kos fs st ready casts) =
    ForcedFields ts xs kos fs (stepsTrans s st) ready casts

-- | Regard closed constructor evidence as evidence at the empty world.
closedConVal :: Closed.ConVal sig d e j ts ord xs kos es -> ConValO sig d [] e j ts ord xs kos es
closedConVal (Closed.CVBare steps ready) = CVBare steps ready
closedConVal (Closed.CVNom e c cv steps) = CVNom e c (closedConVal cv) steps
closedConVal (Closed.CVRep e c cv steps) = CVRep e c (closedConVal cv) steps

-- | Reach the bare constructor at its datatype type, preserving field origins.
forceDataCon ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (args :: List Ty) ->
    WfSig sig ->
    NoCoer g ->
    foreach (cs :: CastStack) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    HasType sig g (wrapCS cs e) (tConApp d args) ->
    ConValO sig d g e j ts ord xs kos es ->
    ForcedFields sig g d (wrapCS cs e) j ord es
forceDataCon sig g d args ws nc cs e j ts ord xs kos es de (CVBare ncs ready) = case cs of
    CSNone -> ForcedFields ts xs kos es (ncsToSteps ncs) ready (unchangedFields es)
    CSNom co ->
        let stepsToCast = liftCastNonCast co ncs
            dc = preserveSteps sig g ws (ECast e co) (ECast (ECon d j ts ord xs kos es) co) de stepsToCast
         in case dc of
                TyCast _ hco _ -> case progressOpen sig g ws nc (ECast (ECon d j ts ord xs kos es) co) dc of
                    OpenDone v -> case v of {}
                    OpenBlocked _ act -> castConNoActive ready act
                    OpenNext _ st -> case st of
                        SCastCong _ bad -> valueNoStep (VCon ready) bad
                        SCastLam lv -> case lv of {}
                        SCastCon _ hco' eqSp -> case coUnique hco hco' of
                            Eq2 Refl Refl -> case tConSpineConApp d args of
                                Refl -> case eqSp of {}
                        SPush ld lcon rdy hco' eqSp -> case coUnique hco hco' of
                            Eq2 Refl Refl -> case tConSpineConApp d args of
                                Refl -> case eqSp of
                                    Refl -> case algDeclVal sig ld of
                                        Is2 ks cons -> case lookupVal cons lcon of
                                            Is (MkCon slots) -> case castConSlotsOk dc ld lcon of
                                                ConSlotsOkO ok ->
                                                    let c = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                                     in ForcedFields
                                                            args
                                                            (kpushXs slots c xs kos es)
                                                            (kpushKos slots c xs kos es)
                                                            (kpushEs slots c xs kos es)
                                                            (stepsTrans stepsToCast (stepsSingle st))
                                                            (readyKpushEs slots c xs kos es ok rdy)
                                                            (nominalFields slots c xs kos es ok)
                TyCastPrim _ _ -> Closed.tConAppAbsurd d args Refl
                TyCastSolo _ _ _ -> Closed.tConAppAbsurd d args Refl
    CSRep rco ->
        let stepsToCast = liftCastRNonCast rco ncs
            dc = preserveSteps sig g ws (ECastR e rco) (ECastR (ECon d j ts ord xs kos es) rco) de stepsToCast
         in case dc of
                TyCastR (TyCon ld lcon _ ok) hrco _ -> case progressOpen sig g ws nc (ECastR (ECon d j ts ord xs kos es) rco) dc of
                    OpenDone (VCastR crv) -> case crv of
                        CRVLam lv -> case lv of {}
                        CRVNew _ neq hrco' eqSp -> case rcoUnique hrco hrco' of
                            Eq2 Refl Refl -> case tConSpineConApp d args of
                                Refl -> case eqSp of
                                    Refl -> neqIrrefl neq
                        CRVCast _ hrco' eqSp -> case rcoUnique hrco hrco' of
                            Eq2 Refl Refl -> case tConSpineConApp d args of
                                Refl -> case eqSp of {}
                    OpenBlocked _ act -> castRConNoActive ready act
                    OpenNext _ st -> case st of
                        SCastRCong _ bad -> valueNoStep (VCon ready) bad
                        SPushRCon rdy hrco' eqSp -> case rcoUnique hrco hrco' of
                            Eq2 Refl Refl -> case tConSpineConApp d args of
                                Refl -> case eqSp of
                                    Refl -> case algDeclVal sig ld of
                                        Is2 _ cons -> case lookupVal cons lcon of
                                            Is (MkCon slots) ->
                                                ForcedFields
                                                    args
                                                    (pushXsOrdR ord j rco xs Zero xs kos es)
                                                    (pushKosOrdR ord j rco xs Zero kos es kos es)
                                                    (pushEsOrdR ord j rco xs Zero kos es kos es)
                                                    (stepsTrans stepsToCast (stepsSingle st))
                                                    (readyPushEsOrdR ord j rco xs Zero kos es kos es rdy)
                                                    (representationalFields slots j rco xs Zero kos es kos es ok)
                TyCastRPrim _ _ -> Closed.tConAppAbsurd d args Refl
                TyCastRSolo _ _ _ -> Closed.tConAppAbsurd d args Refl
forceDataCon sig g d args ws nc cs e j ts ord xs kos es de (CVNom e0 co cv ncs) = case cs of
    CSNone ->
        let st = ncsToSteps ncs
            dc = preserveSteps sig g ws e (ECast e0 co) de st
         in prependForce st (forceDataCon sig g d args ws nc (CSNom co) e0 j ts ord xs kos es dc cv)
    CSNom c ->
        let st = stepsTrans (liftCastNonCast c ncs) (stepsSingle SCastTrans)
            dc = preserveSteps sig g ws (ECast e c) (ECast e0 (CoTrans co c)) de st
         in prependForce st (forceDataCon sig g d args ws nc (CSNom (CoTrans co c)) e0 j ts ord xs kos es dc cv)
    CSRep c ->
        let st = stepsTrans (liftCastRNonCast c ncs) (stepsSingle SCastRNom)
            dc = preserveSteps sig g ws (ECastR e c) (ECastR e0 (RCoTrans (RCoSub co) c)) de st
         in prependForce st (forceDataCon sig g d args ws nc (CSRep (RCoTrans (RCoSub co) c)) e0 j ts ord xs kos es dc cv)
forceDataCon sig g d args ws nc cs e j ts ord xs kos es de (CVRep e0 co cv ncs) = case cs of
    CSNone ->
        let st = ncsToSteps ncs
            dc = preserveSteps sig g ws e (ECastR e0 co) de st
         in prependForce st (forceDataCon sig g d args ws nc (CSRep co) e0 j ts ord xs kos es dc cv)
    CSNom c ->
        let st = stepsTrans (liftCastNonCast c ncs) (stepsSingle SCastNomR)
            dc = preserveSteps sig g ws (ECast e c) (ECastR e0 (RCoTrans co (RCoSub c))) de st
         in prependForce st (forceDataCon sig g d args ws nc (CSRep (RCoTrans co (RCoSub c))) e0 j ts ord xs kos es dc cv)
    CSRep c ->
        let st = stepsTrans (liftCastRNonCast c ncs) (stepsSingle SCastRTrans)
            dc = preserveSteps sig g ws (ECastR e c) (ECastR e0 (RCoTrans co c)) de st
         in prependForce st (forceDataCon sig g d args ws nc (CSRep (RCoTrans co c)) e0 j ts ord xs kos es dc cv)

{- Note [Induction through constructor casts]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A case first reaches a bare constructor. Pushing a cast changes its
fields and may change its parameter instantiation. The induction
hypotheses refer to the original field evidence, so the recursive calls
are still on strict subderivations. Each hypothesis accepts a new
pending cast and a typing derivation for the field after that cast.
-}

-- | An induction hypothesis available under a pending cast.
type CastIH :: Sig -> List Entry -> Ty -> (Expr -> Type) -> Expr -> Type
data CastIH sig g ty p e where
    CastIH ::
        (forall (cs :: CastStack). Is e -> Is cs -> HasType sig g (wrapCS cs e) ty -> p (wrapCS cs e)) ->
        CastIH sig g ty p e

-- | The constructor case of typed closed induction.
type TypedConCase :: Sig -> RoleTable -> Nat -> List Ty -> List (Expr -> Type) -> List (List PosCode) -> (Expr -> Type) -> Type
type TypedConCase sig rt d args env codes p =
    forall (v :: Expr).
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    InterpFields sig env (MuData sig rt d env codes) cs es ->
    All2 (DirectIH (CastIH sig [] (tConApp d args) p)) cs es ->
    Is v ->
    HasType sig [] v (tConApp d args) ->
    ForcedFields sig [] d v j ord es ->
    MuData sig rt d env codes v ->
    p v

-- | Induct on closed datatype evidence while passing casts to the field hypotheses.
inductTypedData ::
    foreach (sig :: Sig) (d :: Nat) (args :: List Ty) ->
    WfSig sig ->
    TypedConCase sig rt d args env codes p ->
    MuData sig rt d env codes e ->
    CastIH sig [] (tConApp d args) p e
inductTypedData sig d args ws con =
    inductData (atClosedCon sig d args ws con)

-- | Use the closed constructor case after forcing its pending cast.
atClosedCon ::
    foreach (sig :: Sig) (d :: Nat) (args :: List Ty) ->
    WfSig sig ->
    TypedConCase sig rt d args env codes p ->
    forall e.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    ConVal sig d e j ts ord xs kos es ->
    InterpFields sig env (MuData sig rt d env codes) cs es ->
    All2 (DirectIH (CastIH sig [] (tConApp d args) p)) cs es ->
    CastIH sig [] (tConApp d args) p e
atClosedCon sig d args ws con j ts ord xs kos es cs at cv fields ih =
    CastIH
        ( \(Is e) (Is cast) dt ->
            con
                j
                ts
                ord
                xs
                kos
                es
                cs
                at
                fields
                ih
                (Is (wrapCS cast e))
                dt
                (forceDataCon sig [] d args ws NCNil cast e j ts ord xs kos es dt (closedConVal cv))
                (Closed.MkMuData j ts ord xs kos es cs at (wrapClosedCon cast e cv) fields)
        )

-- | The constructor case of typed induction at an open world.
type TypedConCaseO :: Sig -> RoleTable -> Nat -> List Ty -> List (List Entry -> Expr -> Type) -> List (List PosCode) -> List Entry -> (Expr -> Type) -> Type
type TypedConCaseO sig rt d args env codes g p =
    forall (v :: Expr).
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) cs g es ->
    All2 (DirectIH (CastIH sig g (tConApp d args) p)) cs es ->
    Is v ->
    HasType sig g v (tConApp d args) ->
    ForcedFields sig g d v j ord es ->
    MuDataO sig rt d env codes g v ->
    p v

-- | Induct on typed open data with a separate neutral case.
inductTypedDataO ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (args :: List Ty) ->
    WfSig sig ->
    NoCoer g ->
    TypedConCaseO sig rt d args env codes g p ->
    (forall x. Is x -> HasType sig g x (tConApp d args) -> NeReach sig g x -> p x) ->
    MuDataO sig rt d env codes g e ->
    CastIH sig g (tConApp d args) p e
inductTypedDataO sig g d args ws nc con neutral =
    inductDataO
        (atOpenCon sig g d args ws nc con)
        (\nv -> CastIH (\(Is e) (Is cast) dt -> neutral (Is (wrapCS cast e)) dt (forceNeVal cast nv)))

-- | Use the open constructor case after forcing its pending cast.
atOpenCon ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (args :: List Ty) ->
    WfSig sig ->
    NoCoer g ->
    TypedConCaseO sig rt d args env codes g p ->
    forall e.
    foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (cs :: List PosCode) ->
    Lookup codes j cs ->
    ConValO sig d g e j ts ord xs kos es ->
    InterpFieldsO sig env (MuDataO sig rt d env codes) cs g es ->
    All2 (DirectIH (CastIH sig g (tConApp d args) p)) cs es ->
    CastIH sig g (tConApp d args) p e
atOpenCon sig g d args ws nc con j ts ord xs kos es cs at cv fields ih =
    CastIH
        ( \(Is e) (Is cast) dt ->
            con
                j
                ts
                ord
                xs
                kos
                es
                cs
                at
                fields
                ih
                (Is (wrapCS cast e))
                dt
                (forceDataCon sig g d args ws nc cast e j ts ord xs kos es dt cv)
                (MkMuData j ts ord xs kos es cs at (wrapOpenCon cast e cv) fields)
        )

-- | Lift a pending cast into the closed constructor relation.
wrapClosedCon ::
    foreach (cs :: CastStack) (e :: Expr) ->
    ConVal sig d e j ts ord xs kos es ->
    ConVal sig d (wrapCS cs e) j ts ord xs kos es
wrapClosedCon CSNone _ cv = cv
wrapClosedCon (CSNom c) e cv = Closed.CVNom e c cv NCSRefl
wrapClosedCon (CSRep c) e cv = Closed.CVRep e c cv NCSRefl

-- | Lift a pending cast into the open constructor relation.
wrapOpenCon ::
    foreach (cs :: CastStack) (e :: Expr) ->
    ConValO sig d g e j ts ord xs kos es ->
    ConValO sig d g (wrapCS cs e) j ts ord xs kos es
wrapOpenCon CSNone _ cv = cv
wrapOpenCon (CSNom c) e cv = CVNom e c cv NCSRefl
wrapOpenCon (CSRep c) e cv = CVRep e c cv NCSRefl

-- | Semantic forcing and provenance forcing expose the same constructor.
sameConstructorFields ::
    StepsTo sig g e (ECon d j ts ord xs kos es) ->
    FieldsReady ELit ord es ->
    StepsTo sig g e (ECon d j' ts' ord' xs' kos' es') ->
    FieldsReady ELit ord' es' ->
    ECon d j ts ord xs kos es :~: ECon d j' ts' ord' xs' kos' es'
sameConstructorFields StarRefl _ StarRefl _ = Refl
sameConstructorFields StarRefl ready (StarStep s _) _ = valueNoStep (VCon ready) s
sameConstructorFields (StarStep s _) _ StarRefl ready = valueNoStep (VCon ready) s
sameConstructorFields (StarStep s st) ready (StarStep t rest) rdy =
    case stepUnique s t of Refl -> sameConstructorFields st ready rest rdy
