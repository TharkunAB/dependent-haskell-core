{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Value types and canonical head classification for the second kernel
(Eisenberg's thesis, Appendix C, Lemma C.76).

See Note [Bare values versus cast values in Lemma C.76].
-}
module DHCore.Dep.AppendixC.ValueTypes (
    -- * Value types and bare (uncast) values
    ValueTy (..),
    BareValue (..),
    bareValueToValue (..),
    castRInnerBare (..),

    -- * Lemma C.76 (Value types)
    bareValueType (..),
    ValueTypeResult (..),
    valueType (..),
    ValueTypeJoinRep (..),
    valueTypeJoinRep (..),

    -- * Why cast values exceed bare ValueTy (newtype counterexample)
    NewtypeFnSig,
    NewtypeFnVal,
    newtypeFnVal (..),
    newtypeFnIsValue (..),
    newtypeFnHasType (..),
    newtypeFnNotValueTy (..),

    -- * Head consistency and spine classification
    ValueTySameHead (..),
    valueTyRepConsistent (..),
    closedValueTyRepConsistent (..),
    closedFunTypeHead (..),
    openFunTypeHead (..),
) where

import DHCore.Dep.Complete (
    ClosedFunSpine (..),
    NonMatchHead (..),
    NonMultHead (..),
    NonPrimHead (..),
    OpenFunSpine (..),
    RigidNodeHead (..),
    SameKindTag (..),
    closedFunSpine,
    completeR,
    openFunSpine,
    rOpenAllNotCoArr,
    rOpenAllNotCoArrR,
    rOpenAllNotPi,
    rOpenAllSameKind,
    rOpenArrNotAll,
    rOpenArrNotCoArr,
    rOpenArrNotCoArrR,
    rOpenCoArrRoles,
    rOpenDataEq,
    rOpenDataNotAll,
    rOpenDataNotArr,
    rOpenDataNotCoArr,
    rOpenDataNotCoArrR,
    rOpenDataNotExists,
    rOpenDataNotMatch,
    rOpenDataNotMult,
    rOpenDataNotPi,
    rOpenDataNotPrim,
    rOpenDataNotRigid,
    rOpenDelayedSortEq,
    rOpenExistsNotAll,
    rOpenExistsNotArr,
    rOpenExistsNotCoArr,
    rOpenExistsNotCoArrR,
    rOpenExistsNotPi,
    rOpenMatchNotHead,
    rOpenMultNotHead,
    rOpenPiNotCoArr,
    rOpenPiNotCoArrR,
    rOpenPrimEq,
    rOpenPrimNotHead,
    rOpenRigidDisjoint,
 )
import DHCore.Dep.Context (Is (..), Is2 (..), NoCoer (..), rcoEnds, typeOfD)
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Fresh (fTyTMatchability)
import DHCore.Dep.Par (JoinRep, joinRepRefl)
import DHCore.Dep.Retained (RetFunView (..), retFunView)
import DHCore.Dep.Roles (LeastRoles)
import DHCore.Dep.Sig (AlgDecl (..), Decl (..), LookupAlg (..), RoleTable, Sig)
import DHCore.Dep.Step (CastRValue (..), LamValue (..), Value (..))
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Syntax (
    Co,
    Expr (..),
    Kind (..),
    MatchFlag (..),
    PrimLit,
    PrimTy,
    RArg,
    RCo (..),
    RetVis,
    SizeSort,
    SizeSubEv,
    SlotTag,
    SubMultCo,
    TermMode (..),
    Ty (..),
    applyTyArgs (..),
    isAtomSizeSub (..),
    isAtomSubMult (..),
    tConApp (..),
 )
import DHCore.Dep.Typing (
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    Lookup (..),
    LookupEntry (..),
    RCoHas (..),
    SizeSubHas (..),
    SubMultHas (..),
    WfSig,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Bare values versus cast values in Lemma C.76]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Eisenberg's thesis (Appendix C, Lemma C.76, page 256), values @v@ exclude
casts; coerced values @v |> gamma@ belong to a separate syntactic class @w@.
Lemma C.76 states that every value @v@ has a canonical value type (a function
type, quantifier, or datatype application).

In our kernel, 'Value' folds representational cast values ('VCastR') into
'Value' so that newtype-wrapped values and cast lambdas are already values.
Consequently:

  * Every bare (uncast) value ('BareValue') unconditionally has a 'ValueTy'
    ('bareValueType', matching Pico Lemma C.76 verbatim across all nine
    canonical value heads).
  * Every general 'Value' (including 'VCastR') either has a 'ValueTy' directly
    or is representationally coerced from a 'ValueTy' ('valueType'), and is
    therefore representationally joinable to a 'ValueTy' in any coercion-free
    context ('valueTypeJoinRep').
  * A 'VCastR' value need not itself have a 'ValueTy': 'newtypeFnVal' wraps a
    lambda in a zero-parameter newtype, yielding a 'Value' of non-algebraic
    type @TCon Zero@ ('newtypeFnNotValueTy').

'valueTyRepConsistent' packages head disjointness across all pairs of
'ValueTy' heads under coercion-free representational equality, noting that
'TArr' and 'TPi' share the visible function erasure class when the retained
binder is 'Required'.
-}

-- | Canonical value type forms of the second kernel (Pico Lemma C.76).
type ValueTy :: Sig -> Ty -> Type
data ValueTy sig t where
    VTArr :: ValueTy sig (TArr tm mf mp a b)
    VTPi :: ValueTy sig (TPi tm vis mp a b)
    VTAll :: ValueTy sig (TAll tm mf k b)
    VTCoArr :: ValueTy sig (TCoArr t1 t2 b)
    VTCoArrR :: ValueTy sig (TCoArrR t1 t2 b)
    VTExists :: ValueTy sig (TExists flag k b)
    VTData :: Is d -> Is ts -> LookupAlg sig d ks cs -> ValueTy sig (tConApp d ts)
    VTMatchability :: ValueTy sig TMatchability
    VTMultiplicity :: ValueTy sig TMultiplicity
    VTSolo :: ValueTy sig (TSolo a)
    VTPrim :: ValueTy sig (TPrim p)
    VTSize :: ValueTy sig TSize
    VTExtSize :: ValueTy sig TExtSize
    VTDelayed :: ValueTy sig (TDelayed s i f)
    VTSizeArr :: ValueTy sig (TSizeArr p b)

-- | Bare (uncast) values: 'Value' excluding 'VCastR', matching Pico's @v@.
type BareValue :: Sig -> List Entry -> Expr -> Type
data BareValue sig g e where
    BVLam :: BareValue sig g (ELam tm mp a b)
    BVLamR :: BareValue sig g (ELamR tm vis mp a b)
    BVTLam :: BareValue sig g (ETLam tm k b)
    BVCoLam :: BareValue sig g (ECoLam t1 t2 b)
    BVCoLamR :: BareValue sig g (ECoLamR t1 t2 b)
    BVSizeOrdLam :: BareValue sig g (ESizeOrdLam p b)
    BVSizeSubLam :: BareValue sig g (ESizeSubLam a b e)
    BVDelay :: BareValue sig g (EDelay s i f body)
    BVCoerceSize :: isAtomSizeSub sc :~: True -> Value sig g v -> BareValue sig g (ECoerceSize v sc)
    BVSolo :: BareValue sig g (ESolo e)
    BVLit :: BareValue sig g (ELit l)
    BVCon :: FieldsReady ELit ord es -> BareValue sig g (ECon d i ts ord xs kos es)
    BVMatch :: BareValue sig g (EMatch m)
    BVMultOne :: BareValue sig g EMultOne
    BVMultMany :: BareValue sig g EMultMany
    BVMultMul :: BareValue sig g (EMultMul p q)
    BVSize0 :: BareValue sig g ESize0
    BVSizeUp :: BareValue sig g (ESizeUp i)
    BVSizeMax :: BareValue sig g (ESizeMax i j)
    BVSizeFin :: BareValue sig g (ESizeFin i)
    BVSizeInfty :: BareValue sig g ESizeInfty
    BVPack :: Value sig g v -> BareValue sig g (EPack schema w v)
    BVSubMult :: isAtomSubMult sc :~: True -> Value sig g v -> BareValue sig g (ESubMult v sc)

-- | Embed a bare value into 'Value'.
bareValueToValue :: BareValue sig g v -> Value sig g v
bareValueToValue BVLam = VLam
bareValueToValue BVLamR = VLamR
bareValueToValue BVTLam = VTLam
bareValueToValue BVCoLam = VCoLam
bareValueToValue BVCoLamR = VCoLamR
bareValueToValue BVSizeOrdLam = VSizeOrdLam
bareValueToValue BVSizeSubLam = VSizeSubLam
bareValueToValue BVDelay = VDelay
bareValueToValue (BVCoerceSize eq v) = VCoerceSize eq v
bareValueToValue BVSolo = VSolo
bareValueToValue BVLit = VLit
bareValueToValue (BVCon ready) = VCon ready
bareValueToValue BVMatch = VMatch
bareValueToValue BVMultOne = VMultOne
bareValueToValue BVMultMany = VMultMany
bareValueToValue BVMultMul = VMultMul
bareValueToValue BVSize0 = VSize0
bareValueToValue BVSizeUp = VSizeUp
bareValueToValue BVSizeMax = VSizeMax
bareValueToValue BVSizeFin = VSizeFin
bareValueToValue BVSizeInfty = VSizeInfty
bareValueToValue (BVPack v) = VPack v
bareValueToValue (BVSubMult eq v) = VSubMult eq v

-- | Every 'CastRValue' wraps an inner 'BareValue'.
castRInnerBare :: CastRValue sig g v rco -> BareValue sig g v
castRInnerBare (CRVLam LVLam) = BVLam
castRInnerBare (CRVLam LVLamR) = BVLamR
castRInnerBare (CRVLam LVTLam) = BVTLam
castRInnerBare (CRVLam LVCoLam) = BVCoLam
castRInnerBare (CRVLam LVCoLamR) = BVCoLamR
castRInnerBare (CRVLam LVSizeOrdLam) = BVSizeOrdLam
castRInnerBare (CRVLam LVSizeSubLam) = BVSizeSubLam
castRInnerBare CRVMatch = BVMatch
castRInnerBare CRVMultOne = BVMultOne
castRInnerBare CRVMultMany = BVMultMany
castRInnerBare CRVMultMul = BVMultMul
castRInnerBare CRVSize0 = BVSize0
castRInnerBare CRVSizeUp = BVSizeUp
castRInnerBare CRVSizeMax = BVSizeMax
castRInnerBare CRVSizeFin = BVSizeFin
castRInnerBare CRVSizeInfty = BVSizeInfty
castRInnerBare CRVSolo = BVSolo
castRInnerBare CRVLit = BVLit
castRInnerBare (CRVPack v) = BVPack v
castRInnerBare (CRVSubMult eq v) = BVSubMult eq v
castRInnerBare CRVDelay = BVDelay
castRInnerBare (CRVCoerceSize eq v) = BVCoerceSize eq v
castRInnerBare (CRVNew ready _ _ _) = BVCon ready
castRInnerBare (CRVCast ready _ _) = BVCon ready

-- | Lemma C.76 (Value types): every typed bare value has a 'ValueTy'.
bareValueType ::
    foreach (sig :: Sig) (g :: List Entry) (v :: Expr) ->
    BareValue sig g v ->
    HasType sig g v a ->
    ValueTy sig a
bareValueType _ _ (ELam _ _ _ _) BVLam (TyLam _ _ _ _) = VTArr
bareValueType sig g (ELamR tm vis mp a e) BVLamR (TyLamR _ _ _ de) =
    case typeOfD sig (ERet a : g) e de of
        Is b -> case retFunView tm vis mp a b of
            RequiredUnused _ -> VTArr
            KeptRetained -> VTPi
bareValueType _ _ (ETLam _ _ _) BVTLam (TyTLam _ _ _) = VTAll
bareValueType _ _ (ECoLam _ _ _) BVCoLam (TyCoLam _ _ _ _) = VTCoArr
bareValueType _ _ (ECoLamR _ _ _) BVCoLamR (TyCoLamR _ _ _ _) = VTCoArrR
bareValueType _ _ (ESizeOrdLam _ _) BVSizeOrdLam (TySizeOrdLam _ _ _ _ _) = VTSizeArr
bareValueType _ _ (ESizeSubLam _ _ _) BVSizeSubLam (TySizeSubLam _ _ _ _ _) = VTSizeArr
bareValueType _ _ (EDelay _ _ _ _) BVDelay (TyDelay _ _ _) = VTDelayed
bareValueType _ _ (ECoerceSize _ _) (BVCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubFun{} -> VTArr
    SSubDelay{} -> VTDelayed
    SSubVarEv{} -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubRefl{} -> case eq of {}
    SSubTrans{} -> case eq of {}
bareValueType _ _ (ESolo _) BVSolo TySolo{} = VTSolo
bareValueType _ _ (ELit _) BVLit TyLit = VTPrim
bareValueType _ _ (ECon d _ ts _ _ _ _) (BVCon _) (TyCon ld _ _ _) = VTData (Is d) (Is ts) ld
bareValueType _ _ (EMatch _) BVMatch TyMatch = VTMatchability
bareValueType _ _ EMultOne BVMultOne TyMultOne = VTMultiplicity
bareValueType _ _ EMultMany BVMultMany TyMultMany = VTMultiplicity
bareValueType _ _ (EMultMul _ _) BVMultMul (TyMultMul _ _) = VTMultiplicity
bareValueType _ _ ESize0 BVSize0 TySize0 = VTSize
bareValueType _ _ (ESizeUp _) BVSizeUp (TySizeUp _) = VTSize
bareValueType _ _ (ESizeMax _ _) BVSizeMax (TySizeMax _ _) = VTSize
bareValueType _ _ (ESizeFin _) BVSizeFin (TySizeFin _) = VTExtSize
bareValueType _ _ ESizeInfty BVSizeInfty TySizeInfty = VTExtSize
bareValueType _ _ (EPack _ _ _) (BVPack _) (TyPack _ _ _) = VTExists
bareValueType _ _ (ESubMult _ _) (BVSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMOne{} -> VTArr
    SMArr{} -> VTArr
    SMAll{} -> VTAll
    SMPi{} -> VTPi
    SMRefl{} -> case eq of {}
    SMTrans{} -> case eq of {}

-- | Outcome of classifying a general 'Value' (including 'VCastR').
type ValueTypeResult :: Sig -> List Entry -> Ty -> Type
data ValueTypeResult sig g a where
    IsValueTy :: ValueTy sig a -> ValueTypeResult sig g a
    CoercedFromValueTy ::
        Is t1 ->
        Is rco ->
        ValueTy sig t1 ->
        RCoHas sig g rco t1 a ->
        ValueTypeResult sig g a

-- | Classify the type of any 'Value' (bare or representationally cast).
valueType ::
    foreach (sig :: Sig) (g :: List Entry) (v :: Expr) ->
    Value sig g v ->
    HasType sig g v a ->
    ValueTypeResult sig g a
valueType sig g v VLam d = IsValueTy (bareValueType sig g v BVLam d)
valueType sig g v VLamR d = IsValueTy (bareValueType sig g v BVLamR d)
valueType sig g v VTLam d = IsValueTy (bareValueType sig g v BVTLam d)
valueType sig g v VCoLam d = IsValueTy (bareValueType sig g v BVCoLam d)
valueType sig g v VCoLamR d = IsValueTy (bareValueType sig g v BVCoLamR d)
valueType sig g v VSizeOrdLam d = IsValueTy (bareValueType sig g v BVSizeOrdLam d)
valueType sig g v VSizeSubLam d = IsValueTy (bareValueType sig g v BVSizeSubLam d)
valueType sig g v VDelay d = IsValueTy (bareValueType sig g v BVDelay d)
valueType sig g v (VCoerceSize eq pv) d = IsValueTy (bareValueType sig g v (BVCoerceSize eq pv) d)
valueType sig g v VSolo d = IsValueTy (bareValueType sig g v BVSolo d)
valueType sig g v VLit d = IsValueTy (bareValueType sig g v BVLit d)
valueType sig g v (VCon ready) d = IsValueTy (bareValueType sig g v (BVCon ready) d)
valueType sig g v VMatch d = IsValueTy (bareValueType sig g v BVMatch d)
valueType sig g v VMultOne d = IsValueTy (bareValueType sig g v BVMultOne d)
valueType sig g v VMultMany d = IsValueTy (bareValueType sig g v BVMultMany d)
valueType sig g v VMultMul d = IsValueTy (bareValueType sig g v BVMultMul d)
valueType sig g v VSize0 d = IsValueTy (bareValueType sig g v BVSize0 d)
valueType sig g v VSizeUp d = IsValueTy (bareValueType sig g v BVSizeUp d)
valueType sig g v VSizeMax d = IsValueTy (bareValueType sig g v BVSizeMax d)
valueType sig g v VSizeFin d = IsValueTy (bareValueType sig g v BVSizeFin d)
valueType sig g v VSizeInfty d = IsValueTy (bareValueType sig g v BVSizeInfty d)
valueType sig g v (VPack pv) d = IsValueTy (bareValueType sig g v (BVPack pv) d)
valueType sig g v (VSubMult eq pv) d = IsValueTy (bareValueType sig g v (BVSubMult eq pv) d)
valueType _ _ (ECastR _ _) (VCastR _) TyCastRSolo{} = IsValueTy VTSolo
valueType _ _ (ECastR _ _) (VCastR _) (TyCastRPrim _ _) = IsValueTy VTPrim
valueType sig g (ECastR v0 rco) (VCastR crv) (TyCastR dv dr _) =
    case typeOfD sig g v0 dv of
        Is t1 -> CoercedFromValueTy (Is t1) (Is rco) (bareValueType sig g v0 (castRInnerBare crv) dv) dr

-- | Witness that @a@ is representationally joinable to a 'ValueTy'.
type ValueTypeJoinRep :: Sig -> RoleTable -> Ty -> Type
data ValueTypeJoinRep sig rt a where
    ValueTypeJoinRep ::
        Is t1 ->
        ValueTy sig t1 ->
        JoinRep sig rt (eraseTy t1) (eraseTy a) ->
        ValueTypeJoinRep sig rt a

-- | In any coercion-free context, every 'Value' has a type joinable to a 'ValueTy'.
valueTypeJoinRep ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (v :: Expr) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    Value sig g v ->
    HasType sig g v a ->
    ValueTypeJoinRep sig rt a
valueTypeJoinRep sig rt g v ws lr nc val d = case valueType sig g v val d of
    IsValueTy vt -> case typeOfD sig g v d of
        Is a -> ValueTypeJoinRep (Is a) vt joinRepRefl
    CoercedFromValueTy (Is t1) (Is rco) vt1 dr ->
        ValueTypeJoinRep (Is t1) vt1 (completeR sig rt g rco ws lr nc dr)

--------------------------------------------------------------------------------
-- Newtype cast counterexample for general Value
--------------------------------------------------------------------------------

-- | Single-declaration signature containing a zero-parameter newtype over functions.
type NewtypeFnSig =
    [MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)]

-- | A lambda wrapped in a newtype cast (type level).
type NewtypeFnVal =
    ECastR (ELam ModeP TMultMany TMatchability (EVar Zero)) (RCoSym (RCoNew Zero []))

-- | A lambda wrapped in a newtype cast (term level).
newtypeFnVal :: Expr
newtypeFnVal = ECastR (ELam ModeP TMultMany TMatchability (EVar Zero)) (RCoSym (RCoNew Zero []))

-- | 'newtypeFnVal' is a 'Value' in 'NewtypeFnSig'.
newtypeFnIsValue :: Value NewtypeFnSig [] NewtypeFnVal
newtypeFnIsValue = VCastR (CRVLam LVLam)

-- | 'newtypeFnVal' has the newtype type @TCon Zero@.
newtypeFnHasType :: HasType NewtypeFnSig [] NewtypeFnVal (TCon Zero)
newtypeFnHasType =
    TyCastR
        (TyLam KMultMany KMatchability (TyVar EHere) fTyTMatchability)
        (RCSym (RCNew LHere KArgsNil))
        (KCon LHere)

-- | A non-empty 'TApp' spine never equals a bare 'TCon'.
applyTyArgsAppNotCon ::
    foreach (f :: Ty) (a :: Ty) (ts :: List Ty) ->
    applyTyArgs (TApp f a) ts :~: TCon d ->
    r
applyTyArgsAppNotCon _ _ [] eq = case eq of {}
applyTyArgsAppNotCon f a (t : ts) eq = applyTyArgsAppNotCon (TApp f a) t ts eq

-- | The newtype type @TCon Zero@ in 'NewtypeFnSig' is not a 'ValueTy'.
newtypeFnNotValueTy :: ValueTy NewtypeFnSig (TCon Zero) -> r
newtypeFnNotValueTy (VTData (Is d) (Is ts) (LookupAlg ld alg)) = case ts of
    [] -> case alg of
        AlgInd -> case ld of {}
        AlgCo -> case ld of {}
    t : ts' -> applyTyArgsAppNotCon (TCon d) t ts' Refl

--------------------------------------------------------------------------------
-- Head consistency and spine classification
--------------------------------------------------------------------------------

-- | Two 'ValueTy' types share a compatible representational head.
type ValueTySameHead :: Ty -> Ty -> Type
data ValueTySameHead t1 t2 where
    SHArrArr :: ValueTySameHead (TArr tm1 mf1 mp1 a1 b1) (TArr tm2 mf2 mp2 a2 b2)
    SHArrPi :: ValueTySameHead (TArr tm1 mf1 mp1 a1 b1) (TPi tm2 vis mp2 a2 b2)
    SHPiArr :: ValueTySameHead (TPi tm1 vis mp1 a1 b1) (TArr tm2 mf2 mp2 a2 b2)
    SHPiPi :: ValueTySameHead (TPi tm1 v1 mp1 a1 b1) (TPi tm2 v2 mp2 a2 b2)
    SHAll :: SameKindTag k1 k2 -> ValueTySameHead (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2)
    SHCoArr :: ValueTySameHead (TCoArr a1 b1 c1) (TCoArr a2 b2 c2)
    SHCoArrR :: ValueTySameHead (TCoArrR a1 b1 c1) (TCoArrR a2 b2 c2)
    SHExists :: ValueTySameHead (TExists f1 k1 b1) (TExists f2 k2 b2)
    SHData :: Is ts1 -> Is ts2 -> d1 :~: d2 -> ValueTySameHead (tConApp d1 ts1) (tConApp d2 ts2)
    SHMatchability :: ValueTySameHead TMatchability TMatchability
    SHMultiplicity :: ValueTySameHead TMultiplicity TMultiplicity
    SHSolo :: ValueTySameHead (TSolo a) (TSolo b)
    SHPrim :: p :~: q -> ValueTySameHead (TPrim p) (TPrim q)
    SHSize :: ValueTySameHead TSize TSize
    SHExtSize :: ValueTySameHead TExtSize TExtSize
    SHDelayed :: s1 :~: s2 -> ValueTySameHead (TDelayed s1 i1 f1) (TDelayed s2 i2 f2)
    SHSizeArr :: ValueTySameHead (TSizeArr p1 b1) (TSizeArr p2 b2)

-- | Coercion-free representational equality between two 'ValueTy' types forces compatible heads.
valueTyRepConsistent ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    ValueTy sig t1 ->
    ValueTy sig t2 ->
    RCoHas sig g rco t1 t2 ->
    ValueTySameHead t1 t2
valueTyRepConsistent sig rt g rco ws lr nc vt1 vt2 d = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case vt1 of
        VTArr -> case u1 of
            TArr _ _ _ a1 b1 -> case vt2 of
                VTArr -> SHArrArr
                VTPi -> SHArrPi
                VTAll -> case u2 of
                    TAll _ _ k2 c2 -> rOpenArrNotAll sig rt g rco a1 b1 k2 c2 ws lr nc d
                VTCoArr -> case u2 of
                    TCoArr x1 x2 c2 -> rOpenArrNotCoArr sig rt g rco a1 b1 x1 x2 c2 ws lr nc d
                VTCoArrR -> case u2 of
                    TCoArrR x1 x2 c2 -> rOpenArrNotCoArrR sig rt g rco a1 b1 x1 x2 c2 ws lr nc d
                VTExists -> rOpenExistsNotArr sig rt g (RCoSym rco) ws lr nc (RCSym d)
                VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr nc ld2 (RCSym d)
                VTMatchability -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMArr
                VTMultiplicity -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuArr
                VTPrim -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPArr
                VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHArr RNHSize Refl
                VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHArr RNHExtSize Refl
                VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHArr RNHDelayed Refl
                VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHArr RNHSolo Refl
                VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHArr RNHSizeArr Refl
        VTPi -> case u1 of
            TPi _ _ _ a1 b1 -> case vt2 of
                VTArr -> SHPiArr
                VTPi -> SHPiPi
                VTAll -> case u2 of
                    TAll _ _ k2 c2 -> rOpenAllNotPi sig rt g (RCoSym rco) k2 c2 a1 b1 ws lr nc (RCSym d)
                VTCoArr -> case u2 of
                    TCoArr x1 x2 c2 -> rOpenPiNotCoArr sig rt g rco a1 b1 x1 x2 c2 ws lr nc d
                VTCoArrR -> case u2 of
                    TCoArrR x1 x2 c2 -> rOpenPiNotCoArrR sig rt g rco a1 b1 x1 x2 c2 ws lr nc d
                VTExists -> rOpenExistsNotPi sig rt g (RCoSym rco) ws lr nc (RCSym d)
                VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotPi sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr nc ld2 (RCSym d)
                VTMatchability -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMPi
                VTMultiplicity -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuPi
                VTPrim -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPPi
                VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPi RNHSize Refl
                VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPi RNHExtSize Refl
                VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPi RNHDelayed Refl
                VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPi RNHSolo Refl
                VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPi RNHSizeArr Refl
        VTAll -> case u1 of
            TAll _ _ k1 b1 -> case vt2 of
                VTArr -> case u2 of
                    TArr _ _ _ a2 b2 -> rOpenArrNotAll sig rt g (RCoSym rco) a2 b2 k1 b1 ws lr nc (RCSym d)
                VTPi -> case u2 of
                    TPi _ _ _ a2 b2 -> rOpenAllNotPi sig rt g rco k1 b1 a2 b2 ws lr nc d
                VTAll -> SHAll (rOpenAllSameKind sig rt g rco ws lr nc d)
                VTCoArr -> case u2 of
                    TCoArr x1 x2 c2 -> rOpenAllNotCoArr sig rt g rco k1 b1 x1 x2 c2 ws lr nc d
                VTCoArrR -> case u2 of
                    TCoArrR x1 x2 c2 -> rOpenAllNotCoArrR sig rt g rco k1 b1 x1 x2 c2 ws lr nc d
                VTExists -> rOpenExistsNotAll sig rt g (RCoSym rco) ws lr nc (RCSym d)
                VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotAll sig rt g (RCoSym rco) d2 ts2 k1 b1 ws lr nc ld2 (RCSym d)
                VTMatchability -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMAll
                VTMultiplicity -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuAll
                VTPrim -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPAll
                VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHAll RNHSize Refl
                VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHAll RNHExtSize Refl
                VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHAll RNHDelayed Refl
                VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHAll RNHSolo Refl
                VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHAll RNHSizeArr Refl
        VTCoArr -> case u1 of
            TCoArr x1 x2 c1 -> case vt2 of
                VTArr -> case u2 of
                    TArr _ _ _ a2 b2 -> rOpenArrNotCoArr sig rt g (RCoSym rco) a2 b2 x1 x2 c1 ws lr nc (RCSym d)
                VTPi -> case u2 of
                    TPi _ _ _ a2 b2 -> rOpenPiNotCoArr sig rt g (RCoSym rco) a2 b2 x1 x2 c1 ws lr nc (RCSym d)
                VTAll -> case u2 of
                    TAll _ _ k2 b2 -> rOpenAllNotCoArr sig rt g (RCoSym rco) k2 b2 x1 x2 c1 ws lr nc (RCSym d)
                VTCoArr -> SHCoArr
                VTCoArrR -> rOpenCoArrRoles sig rt g rco ws lr nc d
                VTExists -> rOpenExistsNotCoArr sig rt g (RCoSym rco) ws lr nc (RCSym d)
                VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotCoArr sig rt g (RCoSym rco) d2 ts2 x1 x2 c1 ws lr nc ld2 (RCSym d)
                VTMatchability -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMCoArr
                VTMultiplicity -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuCoArr
                VTPrim -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPCoArr
                VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArr RNHSize Refl
                VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArr RNHExtSize Refl
                VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArr RNHDelayed Refl
                VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArr RNHSolo Refl
                VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArr RNHSizeArr Refl
        VTCoArrR -> case u1 of
            TCoArrR x1 x2 c1 -> case vt2 of
                VTArr -> case u2 of
                    TArr _ _ _ a2 b2 -> rOpenArrNotCoArrR sig rt g (RCoSym rco) a2 b2 x1 x2 c1 ws lr nc (RCSym d)
                VTPi -> case u2 of
                    TPi _ _ _ a2 b2 -> rOpenPiNotCoArrR sig rt g (RCoSym rco) a2 b2 x1 x2 c1 ws lr nc (RCSym d)
                VTAll -> case u2 of
                    TAll _ _ k2 b2 -> rOpenAllNotCoArrR sig rt g (RCoSym rco) k2 b2 x1 x2 c1 ws lr nc (RCSym d)
                VTCoArr -> rOpenCoArrRoles sig rt g (RCoSym rco) ws lr nc (RCSym d)
                VTCoArrR -> SHCoArrR
                VTExists -> rOpenExistsNotCoArrR sig rt g (RCoSym rco) ws lr nc (RCSym d)
                VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotCoArrR sig rt g (RCoSym rco) d2 ts2 x1 x2 c1 ws lr nc ld2 (RCSym d)
                VTMatchability -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMCoArrR
                VTMultiplicity -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuCoArrR
                VTPrim -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPCoArrR
                VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArrR RNHSize Refl
                VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArrR RNHExtSize Refl
                VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArrR RNHDelayed Refl
                VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArrR RNHSolo Refl
                VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHCoArrR RNHSizeArr Refl
        VTExists -> case vt2 of
            VTArr -> rOpenExistsNotArr sig rt g rco ws lr nc d
            VTPi -> rOpenExistsNotPi sig rt g rco ws lr nc d
            VTAll -> rOpenExistsNotAll sig rt g rco ws lr nc d
            VTCoArr -> rOpenExistsNotCoArr sig rt g rco ws lr nc d
            VTCoArrR -> rOpenExistsNotCoArrR sig rt g rco ws lr nc d
            VTExists -> SHExists
            VTData (Is d2) (Is ts2) ld2 -> case u1 of
                TExists _ k1 b1 -> rOpenDataNotExists sig rt g (RCoSym rco) d2 ts2 k1 b1 ws lr nc ld2 (RCSym d)
            VTMatchability -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMExists
            VTMultiplicity -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuExists
            VTPrim -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPExists
            VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExists RNHSize Refl
            VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExists RNHExtSize Refl
            VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExists RNHDelayed Refl
            VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExists RNHSolo Refl
            VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExists RNHSizeArr Refl
        VTData (Is d1) (Is ts1) ld1 -> case vt2 of
            VTArr -> case u2 of
                TArr _ _ _ a2 b2 -> rOpenDataNotArr sig rt g rco d1 ts1 a2 b2 ws lr nc ld1 d
            VTPi -> case u2 of
                TPi _ _ _ a2 b2 -> rOpenDataNotPi sig rt g rco d1 ts1 a2 b2 ws lr nc ld1 d
            VTAll -> case u2 of
                TAll _ _ k2 b2 -> rOpenDataNotAll sig rt g rco d1 ts1 k2 b2 ws lr nc ld1 d
            VTCoArr -> case u2 of
                TCoArr x1 x2 c2 -> rOpenDataNotCoArr sig rt g rco d1 ts1 x1 x2 c2 ws lr nc ld1 d
            VTCoArrR -> case u2 of
                TCoArrR x1 x2 c2 -> rOpenDataNotCoArrR sig rt g rco d1 ts1 x1 x2 c2 ws lr nc ld1 d
            VTExists -> case u2 of
                TExists _ k2 b2 -> rOpenDataNotExists sig rt g rco d1 ts1 k2 b2 ws lr nc ld1 d
            VTData (Is d2) (Is ts2) ld2 -> SHData (Is ts1) (Is ts2) (rOpenDataEq sig rt g rco d1 ts1 d2 ts2 ws lr nc ld1 ld2 d)
            VTMatchability -> rOpenDataNotMatch sig rt g rco d1 ts1 ws lr nc ld1 d
            VTMultiplicity -> rOpenDataNotMult sig rt g rco d1 ts1 ws lr nc ld1 d
            VTPrim -> rOpenDataNotPrim sig rt g rco d1 ts1 ws lr nc ld1 d
            VTSize -> rOpenDataNotRigid sig rt g rco d1 ts1 ws lr nc ld1 d RNHSize
            VTExtSize -> rOpenDataNotRigid sig rt g rco d1 ts1 ws lr nc ld1 d RNHExtSize
            VTDelayed -> rOpenDataNotRigid sig rt g rco d1 ts1 ws lr nc ld1 d RNHDelayed
            VTSolo -> rOpenDataNotRigid sig rt g rco d1 ts1 ws lr nc ld1 d RNHSolo
            VTSizeArr -> rOpenDataNotRigid sig rt g rco d1 ts1 ws lr nc ld1 d RNHSizeArr
        VTMatchability -> case vt2 of
            VTArr -> rOpenMatchNotHead sig rt g rco ws lr nc d NMArr
            VTPi -> rOpenMatchNotHead sig rt g rco ws lr nc d NMPi
            VTAll -> rOpenMatchNotHead sig rt g rco ws lr nc d NMAll
            VTCoArr -> rOpenMatchNotHead sig rt g rco ws lr nc d NMCoArr
            VTCoArrR -> rOpenMatchNotHead sig rt g rco ws lr nc d NMCoArrR
            VTExists -> rOpenMatchNotHead sig rt g rco ws lr nc d NMExists
            VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotMatch sig rt g (RCoSym rco) d2 ts2 ws lr nc ld2 (RCSym d)
            VTMatchability -> SHMatchability
            VTMultiplicity -> rOpenMatchNotHead sig rt g rco ws lr nc d NMMult
            VTPrim -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMatchability
            VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMatch RNHSize Refl
            VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMatch RNHExtSize Refl
            VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMatch RNHDelayed Refl
            VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMatch RNHSolo Refl
            VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMatch RNHSizeArr Refl
        VTMultiplicity -> case vt2 of
            VTArr -> rOpenMultNotHead sig rt g rco ws lr nc d NMuArr
            VTPi -> rOpenMultNotHead sig rt g rco ws lr nc d NMuPi
            VTAll -> rOpenMultNotHead sig rt g rco ws lr nc d NMuAll
            VTCoArr -> rOpenMultNotHead sig rt g rco ws lr nc d NMuCoArr
            VTCoArrR -> rOpenMultNotHead sig rt g rco ws lr nc d NMuCoArrR
            VTExists -> rOpenMultNotHead sig rt g rco ws lr nc d NMuExists
            VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotMult sig rt g (RCoSym rco) d2 ts2 ws lr nc ld2 (RCSym d)
            VTMatchability -> rOpenMultNotHead sig rt g rco ws lr nc d NMuMatchability
            VTMultiplicity -> SHMultiplicity
            VTPrim -> rOpenMultNotHead sig rt g rco ws lr nc d NMuPrim
            VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMult RNHSize Refl
            VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMult RNHExtSize Refl
            VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMult RNHDelayed Refl
            VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMult RNHSolo Refl
            VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHMult RNHSizeArr Refl
        VTPrim -> case vt2 of
            VTArr -> rOpenPrimNotHead sig rt g rco ws lr nc d NPArr
            VTPi -> rOpenPrimNotHead sig rt g rco ws lr nc d NPPi
            VTAll -> rOpenPrimNotHead sig rt g rco ws lr nc d NPAll
            VTCoArr -> rOpenPrimNotHead sig rt g rco ws lr nc d NPCoArr
            VTCoArrR -> rOpenPrimNotHead sig rt g rco ws lr nc d NPCoArrR
            VTExists -> rOpenPrimNotHead sig rt g rco ws lr nc d NPExists
            VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotPrim sig rt g (RCoSym rco) d2 ts2 ws lr nc ld2 (RCSym d)
            VTMatchability -> rOpenPrimNotHead sig rt g rco ws lr nc d NPMatchability
            VTMultiplicity -> rOpenPrimNotHead sig rt g rco ws lr nc d NPMult
            VTPrim -> SHPrim (rOpenPrimEq sig rt g rco ws lr nc d)
            VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPrim RNHSize Refl
            VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPrim RNHExtSize Refl
            VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPrim RNHDelayed Refl
            VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPrim RNHSolo Refl
            VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHPrim RNHSizeArr Refl
        VTSize -> case vt2 of
            VTArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHArr Refl
            VTPi -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHPi Refl
            VTAll -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHAll Refl
            VTCoArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHCoArr Refl
            VTCoArrR -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHCoArrR Refl
            VTExists -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHExists Refl
            VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc ld2 (RCSym d) RNHSize
            VTMatchability -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHMatch Refl
            VTMultiplicity -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHMult Refl
            VTPrim -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHPrim Refl
            VTSize -> SHSize
            VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHExtSize Refl
            VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHDelayed Refl
            VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHSolo Refl
            VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHSizeArr Refl
        VTExtSize -> case vt2 of
            VTArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHArr Refl
            VTPi -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHPi Refl
            VTAll -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHAll Refl
            VTCoArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHCoArr Refl
            VTCoArrR -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHCoArrR Refl
            VTExists -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHExists Refl
            VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc ld2 (RCSym d) RNHExtSize
            VTMatchability -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHMatch Refl
            VTMultiplicity -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHMult Refl
            VTPrim -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHPrim Refl
            VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHSize Refl
            VTExtSize -> SHExtSize
            VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHDelayed Refl
            VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHSolo Refl
            VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHSizeArr Refl
        VTDelayed -> case vt2 of
            VTArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHArr Refl
            VTPi -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHPi Refl
            VTAll -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHAll Refl
            VTCoArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHCoArr Refl
            VTCoArrR -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHCoArrR Refl
            VTExists -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHExists Refl
            VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc ld2 (RCSym d) RNHDelayed
            VTMatchability -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHMatch Refl
            VTMultiplicity -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHMult Refl
            VTPrim -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHPrim Refl
            VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHSize Refl
            VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHExtSize Refl
            VTDelayed -> SHDelayed (rOpenDelayedSortEq sig rt g rco ws lr nc d)
            VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHSolo Refl
            VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHSizeArr Refl
        VTSizeArr -> case vt2 of
            VTArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHArr Refl
            VTPi -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHPi Refl
            VTAll -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHAll Refl
            VTCoArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHCoArr Refl
            VTCoArrR -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHCoArrR Refl
            VTExists -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHExists Refl
            VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc ld2 (RCSym d) RNHSizeArr
            VTMatchability -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHMatch Refl
            VTMultiplicity -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHMult Refl
            VTPrim -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHPrim Refl
            VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHSize Refl
            VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHExtSize Refl
            VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHDelayed Refl
            VTSolo -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHSolo Refl
            VTSizeArr -> SHSizeArr
        VTSolo -> case vt2 of
            VTArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHArr Refl
            VTPi -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHPi Refl
            VTAll -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHAll Refl
            VTCoArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHCoArr Refl
            VTCoArrR -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHCoArrR Refl
            VTExists -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHExists Refl
            VTMatchability -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHMatch Refl
            VTMultiplicity -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHMult Refl
            VTPrim -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHPrim Refl
            VTSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHSize Refl
            VTExtSize -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHExtSize Refl
            VTDelayed -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHDelayed Refl
            VTSizeArr -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHSizeArr Refl
            VTData (Is d2) (Is ts2) ld2 -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc ld2 (RCSym d) RNHSolo
            VTSolo -> SHSolo

-- | Closed specialization of 'valueTyRepConsistent'.
closedValueTyRepConsistent ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    ValueTy sig t1 ->
    ValueTy sig t2 ->
    RCoHas sig [] rco t1 t2 ->
    ValueTySameHead t1 t2
closedValueTyRepConsistent sig rt rco ws lr = valueTyRepConsistent sig rt [] rco ws lr NCNil

-- | Closed function-kind spine classification packaged from "DHCore.Dep.Complete".
closedFunTypeHead ::
    forall sig m k1 k2.
    foreach (t :: Ty) ->
    HasKind sig [] t (KFun m k1 k2) ->
    ClosedFunSpine t
closedFunTypeHead = closedFunSpine

-- | Open function-kind spine classification packaged from "DHCore.Dep.Complete".
openFunTypeHead ::
    forall sig g m k1 k2.
    foreach (t :: Ty) ->
    HasKind sig g t (KFun m k1 k2) ->
    OpenFunSpine t
openFunTypeHead = openFunSpine
