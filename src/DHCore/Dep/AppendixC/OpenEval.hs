{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone canonical forms (Appendix C, Lemma C.75), open progress in
arbitrary irrelevant-only contexts (Theorem C.78), and open forward and
converse type erasure (Theorem C.86 and System DC Lemma 5.13).
-}
module DHCore.Dep.AppendixC.OpenEval (
    -- * Irrelevant-only contexts
    IrrelOnly (..),
    irrelNoCoer (..),
    irrelNoBinding (..),
    irrelNoActive (..),

    -- * Standalone canonical forms (Lemma C.75)
    CanonArr (..),
    CanonPi (..),
    CanonAll (..),
    CanonCoArr (..),
    CanonCoArrR (..),
    CanonCon (..),
    CanonMatch (..),
    CanonMult (..),
    CanonPrim (..),
    CanonHead (..),
    CanonicalForm (..),
    canonArr (..),
    canonPi (..),
    canonAll (..),
    canonCoArr (..),
    canonCoArrR (..),
    canonExists (..),
    canonCon (..),
    canonMatch (..),
    canonMult (..),
    canonPrim (..),
    canonicalForms (..),

    -- * Open progress and open erasure (Theorems C.78 and C.86)
    OpenStepProgress (..),
    VisiblePackageOpen (..),
    OpenReflectStep (..),
    OpenReflectSteps (..),
    openProgress (..),
    openEraseSteps (..),
    openTypesDoNotBlock (..),
    openReflectStep (..),
    openReflectSteps (..),
    noCoerReflectSteps (..),
) where

import DHCore.Dep.Complete (
    NonMatchHead (..),
    NonMultHead (..),
    NonPrimHead (..),
    RigidNodeHead (..),
    rOpenAllNotCoArr,
    rOpenAllNotCoArrR,
    rOpenAllNotPi,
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
import DHCore.Dep.Context (
    AllParts (..),
    ArrParts (..),
    CoArrParts (..),
    Is (..),
    Is2 (..),
    NoCoer (..),
    RCoArrParts (..),
    allParts,
    arrParts,
    coArrParts,
    conPartsKArgs,
    noSizeSubLookup,
    rcoArrParts,
    rcoEnds,
    tConSpineConApp,
    typeOfD,
 )
import DHCore.Dep.EraseThm (rStepNotValue)
import DHCore.Dep.EraseThm.Runtime (RTerm)
import DHCore.Dep.EraseThm.Step (Absurd, RStep, RStepsTo, eraseStep, eraseTerm (..), rStepUnique)
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Prim (PrimTy, litType (..))
import DHCore.Dep.Retained (FunView (..), retFunction)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles, inferLeastRoles)
import DHCore.Dep.ScopedSelector.Occurrence (Active (..), Binding (..))
import DHCore.Dep.ScopedSelector.OpenReflect (
    OpenProgress (..),
    OpenStepProgress (..),
    ReflectOpen (..),
    VisiblePackageOpen (..),
    observePackageOpen,
    progressOpen,
    reflectOpenStep,
 )
import DHCore.Dep.Sig (AlgEq (..), Con, Decl (..), LookupAlg (..), RoleTable, lookupAlgInd, lookupAlgUnique, lookupUnique)
import DHCore.Dep.Step (CastRValue (..), Eq2 (..), FunSubMult (..), LamValue (..), Step, StepsTo, Value (..), rcoUnique, stepTarget)
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Syntax (ConSpine (..), ExistsFlag, Expr (..), Kind, RCo (..), RetVis, SizeSubEv (..), SubMultCo (..), TermMode (..), Ty (..), tConApp (..))
import DHCore.Dep.Typing (Entry (..), HasType (..), Lookup, LookupEntry (..), RCoHas (..), Sig, SizeSubHas (..), SubMultHas (..), WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat)
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A context containing only irrelevant type variable bindings ('EType').
type IrrelOnly :: List Entry -> Type
data IrrelOnly g where
    IONil :: IrrelOnly []
    IOType :: IrrelOnly g -> IrrelOnly (EType k : g)

-- | Every irrelevant-only context is coercion-free.
irrelNoCoer :: IrrelOnly g -> NoCoer g
irrelNoCoer IONil = NCNil
irrelNoCoer (IOType io) = NCType (irrelNoCoer io)

-- | Witness that a context entry is an irrelevant type binding.
type IsTypeEntry :: Entry -> Type
data IsTypeEntry en where
    IsTypeEntry :: IsTypeEntry (EType k)

-- | Every entry looked up in an irrelevant-only context is an 'EType' binding.
irrelLookupType :: IrrelOnly g -> LookupEntry g x en -> IsTypeEntry en
irrelLookupType IONil l = case l of {}
irrelLookupType (IOType _) EHere = IsTypeEntry
irrelLookupType (IOType io) (EThere l) = case irrelLookupType io l of
    IsTypeEntry -> IsTypeEntry

-- | No runtime-relevant binding exists in an irrelevant-only context.
irrelNoBinding :: IrrelOnly g -> Binding g i a -> Absurd
irrelNoBinding io (Term l) = case irrelLookupType io l of {}
irrelNoBinding io (Retained l) = case irrelLookupType io l of {}
irrelNoBinding io (RelevantType l) = case irrelLookupType io l of {}

-- | No active evaluation demand can block on a variable in an irrelevant-only context.
irrelNoActive :: IrrelOnly g -> Active sig g e a i -> Absurd
irrelNoActive io (At b) = irrelNoBinding io b
irrelNoActive io (Through _ _ sub) = irrelNoActive io sub

-- | 'NoConSpine' cannot equal 'IsConSpine'.
absurdConSpine :: NoConSpine :~: IsConSpine d ts -> a
absurdConSpine eq = case eq of {}

-- | Function head produced by a retained lambda.
data RetLamHead t where
    RLOrdinary :: RetLamHead (TArr tm mf mp a b)
    RLRetained :: RetLamHead (TPi tm vis mp a b)

retLamHead ::
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) ->
    HasType sig g (ELamR tm vis mp a body) t ->
    RetLamHead t
retLamHead sig g tm vis mp a body (TyLamR _ _ _ db) = case typeOfD sig (ERet a : g) body db of
    Is b -> case retFunction tm vis mp a b of
        OrdinaryFun -> RLOrdinary
        RetainedFun -> RLRetained

-- | Canonical form of a value at an ordinary arrow type @TArr mf mp a b@.
type CanonArr :: Sig -> Expr -> Type
data CanonArr sig v where
    CanonArrLam :: CanonArr sig (ELam tm mp a body)
    CanonArrLamR :: CanonArr sig (ELamR tm vis mp a body)
    CanonArrSubMult :: FunSubMult sc -> CanonArr sig (ESubMult v sc)
    CanonArrCoerceSize :: CanonArr sig (ECoerceSize v (SubFun tm mf mp s1 s2))
    CanonArrCastLam :: CanonArr sig (ECastR (ELam tm mp a body) rco)
    CanonArrCastLamR :: CanonArr sig (ECastR (ELamR tm vis mp a body) rco)
    CanonArrCastSubMult :: FunSubMult sc -> CanonArr sig (ECastR (ESubMult v sc) rco)
    CanonArrCastCoerceSize :: CanonArr sig (ECastR (ECoerceSize v (SubFun tm mf mp s1 s2)) rco)

-- | Canonical form of a value at a dependent retained arrow type @TPi vis mp a b@.
type CanonPi :: Sig -> Expr -> Type
data CanonPi sig v where
    CanonPiLamR :: CanonPi sig (ELamR tm vis mp a body)
    CanonPiSubMult :: CanonPi sig (ESubMult v (SMCoPi tm vis mp a sc))
    CanonPiCastLam :: CanonPi sig (ECastR (ELam tm mp a body) rco)
    CanonPiCastLamR :: CanonPi sig (ECastR (ELamR tm vis mp a body) rco)
    CanonPiCastSubMult :: FunSubMult sc -> CanonPi sig (ECastR (ESubMult v sc) rco)
    CanonPiCastCoerceSize :: CanonPi sig (ECastR (ECoerceSize v (SubFun tm mf mp s1 s2)) rco)

-- | Canonical form of a value at a universal type @TAll mf k b@.
type CanonAll :: Sig -> Expr -> Type
data CanonAll sig v where
    CanonAllTLam :: CanonAll sig (ETLam tm k body)
    CanonAllSubMult :: CanonAll sig (ESubMult v (SMCoAll tm mf k sc))
    CanonAllCastTLam :: CanonAll sig (ECastR (ETLam tm k body) rco)
    CanonAllCastSubMult :: CanonAll sig (ECastR (ESubMult v (SMCoAll tm mf k sc)) rco)

-- | Canonical form of a value at a nominal coercion abstraction type @TCoArr t1 t2 b@.
type CanonCoArr :: Sig -> Expr -> Type
data CanonCoArr sig v where
    CanonCoArrLam :: CanonCoArr sig (ECoLam t1 t2 body)
    CanonCoArrCastLam :: CanonCoArr sig (ECastR (ECoLam t1 t2 body) rco)

-- | Canonical form of a value at a representational coercion abstraction type @TCoArrR t1 t2 b@.
type CanonCoArrR :: Sig -> Expr -> Type
data CanonCoArrR sig v where
    CanonCoArrRLam :: CanonCoArrR sig (ECoLamR t1 t2 body)
    CanonCoArrRCastLam :: CanonCoArrR sig (ECastR (ECoLamR t1 t2 body) rco)

-- | Canonical form of a value at an algebraic datatype @tConApp d ts@.
type CanonCon :: Sig -> Nat -> List Ty -> Expr -> Type
data CanonCon sig d ts v where
    CanonCon :: FieldsReady ELit ord es -> CanonCon sig d ts (ECon d i ts ord xs kos es)

-- | Canonical form of a value at @TMatchability@.
type CanonMatch :: Sig -> Expr -> Type
data CanonMatch sig v where
    CanonMatch :: CanonMatch sig (EMatch m)
    CanonMatchCast :: CanonMatch sig (ECastR (EMatch m) rco)

-- | Canonical form of a value at @TMultiplicity@.
type CanonMult :: Sig -> Expr -> Type
data CanonMult sig v where
    CanonMultOne :: CanonMult sig EMultOne
    CanonMultMany :: CanonMult sig EMultMany
    CanonMultMul :: CanonMult sig (EMultMul p q)
    CanonMultCastOne :: CanonMult sig (ECastR EMultOne rco)
    CanonMultCastMany :: CanonMult sig (ECastR EMultMany rco)
    CanonMultCastMul :: CanonMult sig (ECastR (EMultMul p q) rco)

-- | Canonical form of a value at a primitive type @TPrim p@.
type CanonPrim :: Sig -> PrimTy -> Expr -> Type
data CanonPrim sig p v where
    CanonPrim :: litType l :~: p -> CanonPrim sig p (ELit l)
    CanonPrimCast :: litType l :~: p -> CanonPrim sig p (ECastR (ELit l) rco)

-- | Type-head index for the unified canonical forms theorem ('canonicalForms').
type CanonHead :: Sig -> Ty -> Type
data CanonHead sig t where
    CHArr :: CanonHead sig (TArr tm mf mp a b)
    CHPi :: CanonHead sig (TPi tm vis mp a b)
    CHAll :: CanonHead sig (TAll tm mf k b)
    CHCoArr :: CanonHead sig (TCoArr t1 t2 b)
    CHCoArrR :: CanonHead sig (TCoArrR t1 t2 b)
    CHExists :: Is flag -> Is k -> Is b -> CanonHead sig (TExists flag k b)
    CHCon :: Is d -> Is ts -> Lookup sig d (MkDecl ks cs) -> CanonHead sig (tConApp d ts)
    CHMatch :: CanonHead sig TMatchability
    CHMult :: CanonHead sig TMultiplicity
    CHPrim :: CanonHead sig (TPrim p)

-- | Unified canonical form outcome indexed by the value's type head (Lemma C.75).
type CanonicalForm :: Sig -> List Entry -> Ty -> Expr -> Type
data CanonicalForm sig g t v where
    CFArr :: CanonArr sig v -> CanonicalForm sig g (TArr tm mf mp a b) v
    CFPi :: CanonPi sig v -> CanonicalForm sig g (TPi tm vis mp a b) v
    CFAll :: CanonAll sig v -> CanonicalForm sig g (TAll tm mf k b) v
    CFCoArr :: CanonCoArr sig v -> CanonicalForm sig g (TCoArr t1 t2 b) v
    CFCoArrR :: CanonCoArrR sig v -> CanonicalForm sig g (TCoArrR t1 t2 b) v
    CFExists :: VisiblePackageOpen sig g v (TExists flag k b) -> CanonicalForm sig g (TExists flag k b) v
    CFCon :: CanonCon sig d ts v -> CanonicalForm sig g (tConApp d ts) v
    CFMatch :: CanonMatch sig v -> CanonicalForm sig g TMatchability v
    CFMult :: CanonMult sig v -> CanonicalForm sig g TMultiplicity v
    CFPrim :: CanonPrim sig p v -> CanonicalForm sig g (TPrim p) v

-- | Canonical forms for ordinary arrow types in any coercion-free context.
canonArrWith ::
    forall tm mf mp a b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TArr tm mf mp a b) ->
    CanonArr sig v
canonArrWith _ _ _ _ _ _ (ELam _ _ _ _) VLam _ = CanonArrLam
canonArrWith _ _ _ _ _ _ (ELamR _ _ _ _ _) VLamR _ = CanonArrLamR
canonArrWith _ _ _ _ _ _ _ VTLam d = case d of {}
canonArrWith _ _ _ _ _ _ _ VCoLam d = case d of {}
canonArrWith _ _ _ _ _ _ _ VCoLamR d = case d of {}
canonArrWith _ _ _ _ _ _ _ (VPack _) d = case d of {}
canonArrWith _ _ _ _ _ _ _ VMatch d = case d of {}
canonArrWith _ _ _ _ _ _ _ VMultOne d = case d of {}
canonArrWith _ _ _ _ _ _ _ VMultMany d = case d of {}
canonArrWith _ _ _ _ _ _ _ VMultMul d = case d of {}
canonArrWith _ _ _ _ _ _ _ VSize0 d = case d of {}
canonArrWith _ _ _ _ _ _ _ VSizeUp d = case d of {}
canonArrWith _ _ _ _ _ _ _ VSizeMax d = case d of {}
canonArrWith _ _ _ _ _ _ _ VSizeFin d = case d of {}
canonArrWith _ _ _ _ _ _ _ VSizeInfty d = case d of {}
canonArrWith _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
canonArrWith _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
canonArrWith _ _ _ _ _ _ _ VSolo d = case d of {}
canonArrWith _ _ _ _ _ _ _ VDelay d = case d of {}
canonArrWith _ _ _ _ _ _ _ VLit d = case d of {}
canonArrWith _ _ _ _ _ _ (ESubMult _ _) (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> CanonArrSubMult FSMOne
    SMArr{} -> CanonArrSubMult FSMArr
canonArrWith _ _ g _ _ nc (ECoerceSize _ _) (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubFun{} -> CanonArrCoerceSize
canonArrWith _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
canonArrWith sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVLam -> case v of ELam _ _ _ _ -> CanonArrCastLam
    CRVLam LVLamR -> case v of ELamR _ _ _ _ _ -> CanonArrCastLamR
    CRVLam LVTLam -> case dv of
        TyTLam{} -> case rcoEnds sig g rco drco of
            Is2 (TAll _ _ k b1) (TArr _ _ _ a2 b2) -> rOpenArrNotAll sig rt g (RCoSym rco) a2 b2 k b1 ws lr nc (RCSym drco)
    CRVLam LVCoLam -> case dv of
        TyCoLam{} -> case rcoEnds sig g rco drco of
            Is2 (TCoArr x y b1) (TArr _ _ _ a2 b2) -> rOpenArrNotCoArr sig rt g (RCoSym rco) a2 b2 x y b1 ws lr nc (RCSym drco)
    CRVLam LVCoLamR -> case dv of
        TyCoLamR{} -> case rcoEnds sig g rco drco of
            Is2 (TCoArrR x y b1) (TArr _ _ _ a2 b2) -> rOpenArrNotCoArrR sig rt g (RCoSym rco) a2 b2 x y b1 ws lr nc (RCSym drco)
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHArr Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHArr Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHArr Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHArr Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHArr Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHArr Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHArr Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHArr Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHArr Refl
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMArr
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuArr
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuArr
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuArr
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPArr
    CRVPack _ -> case dv of TyPack{} -> rOpenExistsNotArr sig rt g rco ws lr nc drco
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> CanonArrCastSubMult FSMOne
            SMArr{} -> CanonArrCastSubMult FSMArr
            SMPi{} -> CanonArrCastSubMult FSMPi
            SMAll{} -> case rcoEnds sig g rco drco of
                Is2 (TAll _ _ k b1) (TArr _ _ _ a2 b2) -> rOpenArrNotAll sig rt g (RCoSym rco) a2 b2 k b1 ws lr nc (RCSym drco)
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> CanonArrCastCoerceSize
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHArr Refl
    CRVNew _ _ _ _ -> case v of
        ECon d _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> case rcoEnds sig g rco drco of
                Is2 _ (TArr _ _ _ a2 b2) -> rOpenDataNotArr sig rt g rco d ts a2 b2 ws lr nc l drco
    CRVCast _ _ _ -> case v of
        ECon d _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> case rcoEnds sig g rco drco of
                Is2 _ (TArr _ _ _ a2 b2) -> rOpenDataNotArr sig rt g rco d ts a2 b2 ws lr nc l drco

-- | Canonical forms for dependent retained arrow types in any coercion-free context.
canonPiWith ::
    forall tm vis mp a b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TPi tm vis mp a b) ->
    CanonPi sig v
canonPiWith _ _ _ _ _ _ (ELamR _ _ _ _ _) VLamR _ = CanonPiLamR
canonPiWith _ _ _ _ _ _ _ VLam d = case d of {}
canonPiWith _ _ _ _ _ _ _ VTLam d = case d of {}
canonPiWith _ _ _ _ _ _ _ VCoLam d = case d of {}
canonPiWith _ _ _ _ _ _ _ VCoLamR d = case d of {}
canonPiWith _ _ _ _ _ _ _ (VPack _) d = case d of {}
canonPiWith _ _ _ _ _ _ _ VMatch d = case d of {}
canonPiWith _ _ _ _ _ _ _ VMultOne d = case d of {}
canonPiWith _ _ _ _ _ _ _ VMultMany d = case d of {}
canonPiWith _ _ _ _ _ _ _ VMultMul d = case d of {}
canonPiWith _ _ _ _ _ _ _ VSize0 d = case d of {}
canonPiWith _ _ _ _ _ _ _ VSizeUp d = case d of {}
canonPiWith _ _ _ _ _ _ _ VSizeMax d = case d of {}
canonPiWith _ _ _ _ _ _ _ VSizeFin d = case d of {}
canonPiWith _ _ _ _ _ _ _ VSizeInfty d = case d of {}
canonPiWith _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
canonPiWith _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
canonPiWith _ _ _ _ _ _ _ VSolo d = case d of {}
canonPiWith _ _ _ _ _ _ _ VDelay d = case d of {}
canonPiWith _ _ _ _ _ _ _ VLit d = case d of {}
canonPiWith _ _ _ _ _ _ (ESubMult _ _) (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMPi{} -> CanonPiSubMult
canonPiWith _ _ g _ _ nc _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
canonPiWith _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
canonPiWith sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVLam -> case v of ELam _ _ _ _ -> CanonPiCastLam
    CRVLam LVLamR -> case v of ELamR _ _ _ _ _ -> CanonPiCastLamR
    CRVLam LVTLam -> case dv of
        TyTLam{} -> case rcoEnds sig g rco drco of
            Is2 (TAll _ _ k b1) (TPi _ _ _ a2 b2) -> rOpenAllNotPi sig rt g rco k b1 a2 b2 ws lr nc drco
    CRVLam LVCoLam -> case dv of
        TyCoLam{} -> case rcoEnds sig g rco drco of
            Is2 (TCoArr x y b1) (TPi _ _ _ a2 b2) -> rOpenPiNotCoArr sig rt g (RCoSym rco) a2 b2 x y b1 ws lr nc (RCSym drco)
    CRVLam LVCoLamR -> case dv of
        TyCoLamR{} -> case rcoEnds sig g rco drco of
            Is2 (TCoArrR x y b1) (TPi _ _ _ a2 b2) -> rOpenPiNotCoArrR sig rt g (RCoSym rco) a2 b2 x y b1 ws lr nc (RCSym drco)
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHPi Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHPi Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHPi Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHPi Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHPi Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHPi Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHPi Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHPi Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHPi Refl
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMPi
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuPi
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuPi
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuPi
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPPi
    CRVPack _ -> case dv of TyPack{} -> rOpenExistsNotPi sig rt g rco ws lr nc drco
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> CanonPiCastSubMult FSMOne
            SMArr{} -> CanonPiCastSubMult FSMArr
            SMPi{} -> CanonPiCastSubMult FSMPi
            SMAll{} -> case rcoEnds sig g rco drco of
                Is2 (TAll _ _ k b1) (TPi _ _ _ a2 b2) -> rOpenAllNotPi sig rt g rco k b1 a2 b2 ws lr nc drco
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> CanonPiCastCoerceSize
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHPi Refl
    CRVNew _ _ _ _ -> case v of
        ECon d _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> case rcoEnds sig g rco drco of
                Is2 _ (TPi _ _ _ a2 b2) -> rOpenDataNotPi sig rt g rco d ts a2 b2 ws lr nc l drco
    CRVCast _ _ _ -> case v of
        ECon d _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> case rcoEnds sig g rco drco of
                Is2 _ (TPi _ _ _ a2 b2) -> rOpenDataNotPi sig rt g rco d ts a2 b2 ws lr nc l drco

-- | Canonical forms for universal types in any coercion-free context.
canonAllWith ::
    forall tm mf k b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TAll tm mf k b) ->
    CanonAll sig v
canonAllWith _ _ _ _ _ _ (ETLam _ _ _) VTLam _ = CanonAllTLam
canonAllWith _ _ _ _ _ _ _ VLam d = case d of {}
canonAllWith sig _ g _ _ _ (ELamR tm vis mp a body) VLamR d = case retLamHead sig g tm vis mp a body d of {}
canonAllWith _ _ _ _ _ _ _ VCoLam d = case d of {}
canonAllWith _ _ _ _ _ _ _ VCoLamR d = case d of {}
canonAllWith _ _ _ _ _ _ _ (VPack _) d = case d of {}
canonAllWith _ _ _ _ _ _ _ VMatch d = case d of {}
canonAllWith _ _ _ _ _ _ _ VMultOne d = case d of {}
canonAllWith _ _ _ _ _ _ _ VMultMany d = case d of {}
canonAllWith _ _ _ _ _ _ _ VMultMul d = case d of {}
canonAllWith _ _ _ _ _ _ _ VSize0 d = case d of {}
canonAllWith _ _ _ _ _ _ _ VSizeUp d = case d of {}
canonAllWith _ _ _ _ _ _ _ VSizeMax d = case d of {}
canonAllWith _ _ _ _ _ _ _ VSizeFin d = case d of {}
canonAllWith _ _ _ _ _ _ _ VSizeInfty d = case d of {}
canonAllWith _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
canonAllWith _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
canonAllWith _ _ _ _ _ _ _ VSolo d = case d of {}
canonAllWith _ _ _ _ _ _ _ VDelay d = case d of {}
canonAllWith _ _ _ _ _ _ _ VLit d = case d of {}
canonAllWith _ _ _ _ _ _ (ESubMult _ _) (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMAll{} -> CanonAllSubMult
canonAllWith _ _ g _ _ nc _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
canonAllWith _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
canonAllWith sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVTLam -> case v of ETLam _ _ _ -> CanonAllCastTLam
    CRVLam LVLam -> case dv of
        TyLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case arrParts (Is u1) of
                ArrParts _ _ a1 b1 -> case allParts (Is u2) of
                    AllParts _ k2 b2 -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr nc drco
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case rcoEnds sig g rco drco of
            Is2 u1 (TAll _ _ k2 b2) -> case retLamHead sig g tm vis mp a body dv of
                RLOrdinary -> case u1 of TArr _ _ _ a1 b1 -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr nc drco
                RLRetained -> case u1 of TPi _ _ _ a1 b1 -> rOpenAllNotPi sig rt g (RCoSym rco) k2 b2 a1 b1 ws lr nc (RCSym drco)
    CRVLam LVCoLam -> case dv of
        TyCoLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case coArrParts (Is u1) of
                CoArrParts t1' t2' b1 -> case allParts (Is u2) of
                    AllParts _ k2 b2 -> rOpenAllNotCoArr sig rt g (RCoSym rco) k2 b2 t1' t2' b1 ws lr nc (RCSym drco)
    CRVLam LVCoLamR -> case dv of
        TyCoLamR{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case rcoArrParts (Is u1) of
                RCoArrParts t1' t2' b1 -> case allParts (Is u2) of
                    AllParts _ k2 b2 -> rOpenAllNotCoArrR sig rt g (RCoSym rco) k2 b2 t1' t2' b1 ws lr nc (RCSym drco)
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHAll Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHAll Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHAll Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHAll Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHAll Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHAll Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHAll Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHAll Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHAll Refl
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMAll
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuAll
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuAll
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuAll
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPAll
    CRVPack _ -> case dv of TyPack{} -> rOpenExistsNotAll sig rt g rco ws lr nc drco
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMAll{} -> CanonAllCastSubMult
            SMOne{} -> case rcoEnds sig g rco drco of
                Is2 u1 u2 -> case arrParts (Is u1) of
                    ArrParts _ _ a1 b1 -> case allParts (Is u2) of
                        AllParts _ k2 b2 -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr nc drco
            SMArr{} -> case rcoEnds sig g rco drco of
                Is2 u1 u2 -> case arrParts (Is u1) of
                    ArrParts _ _ a1 b1 -> case allParts (Is u2) of
                        AllParts _ k2 b2 -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr nc drco
            SMPi{} -> case rcoEnds sig g rco drco of
                Is2 (TPi _ _ _ a1 b1) (TAll _ _ k2 b2) -> rOpenAllNotPi sig rt g (RCoSym rco) k2 b2 a1 b1 ws lr nc (RCSym drco)
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHAll Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHAll Refl
    CRVNew _ _ _ _ -> case dv of
        TyCon l@(LookupAlg l' _) _ ka _ -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case conPartsKArgs l' (Is u1) ka of
                Is2 d0 ts0 -> case allParts (Is u2) of
                    AllParts _ k2 b2 -> rOpenDataNotAll sig rt g rco d0 ts0 k2 b2 ws lr nc l drco
    CRVCast _ _ _ -> case dv of
        TyCon l@(LookupAlg l' _) _ ka _ -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case conPartsKArgs l' (Is u1) ka of
                Is2 d0 ts0 -> case allParts (Is u2) of
                    AllParts _ k2 b2 -> rOpenDataNotAll sig rt g rco d0 ts0 k2 b2 ws lr nc l drco

-- | Canonical forms for nominal coercion arrow types in any coercion-free context.
canonCoArrWith ::
    forall t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TCoArr t1 t2 b) ->
    CanonCoArr sig v
canonCoArrWith _ _ _ _ _ _ (ECoLam _ _ _) VCoLam _ = CanonCoArrLam
canonCoArrWith _ _ _ _ _ _ _ VLam d = case d of {}
canonCoArrWith sig _ g _ _ _ (ELamR tm vis mp a body) VLamR d = case retLamHead sig g tm vis mp a body d of {}
canonCoArrWith _ _ _ _ _ _ _ VTLam d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VCoLamR d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ (VPack _) d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VMatch d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VMultOne d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VMultMany d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VMultMul d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VSize0 d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VSizeUp d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VSizeMax d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VSizeFin d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VSizeInfty d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VSolo d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VDelay d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ VLit d = case d of {}
canonCoArrWith _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
canonCoArrWith _ _ g _ _ nc _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
canonCoArrWith _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
canonCoArrWith sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVCoLam -> case v of ECoLam _ _ _ -> CanonCoArrCastLam
    CRVLam LVLam -> case dv of
        TyLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case arrParts (Is u1) of
                ArrParts _ _ a1 b1 -> case coArrParts (Is u2) of
                    CoArrParts v1 v2 b2 -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case rcoEnds sig g rco drco of
            Is2 u1 (TCoArr v1 v2 b2) -> case retLamHead sig g tm vis mp a body dv of
                RLOrdinary -> case u1 of TArr _ _ _ a1 b1 -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
                RLRetained -> case u1 of TPi _ _ _ a1 b1 -> rOpenPiNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
    CRVLam LVTLam -> case dv of
        TyTLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case allParts (Is u1) of
                AllParts _ k1 b1 -> case coArrParts (Is u2) of
                    CoArrParts v1 v2 b2 -> rOpenAllNotCoArr sig rt g rco k1 b1 v1 v2 b2 ws lr nc drco
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenCoArrRoles sig rt g (RCoSym rco) ws lr nc (RCSym drco)
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHCoArr Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHCoArr Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHCoArr Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHCoArr Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHCoArr Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHCoArr Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHCoArr Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHCoArr Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHCoArr Refl
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMCoArr
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArr
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArr
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArr
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPCoArr
    CRVPack _ -> case dv of TyPack{} -> rOpenExistsNotCoArr sig rt g rco ws lr nc drco
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> case rcoEnds sig g rco drco of
                Is2 u1 u2 -> case arrParts (Is u1) of
                    ArrParts _ _ a1 b1 -> case coArrParts (Is u2) of
                        CoArrParts v1 v2 b2 -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
            SMArr{} -> case rcoEnds sig g rco drco of
                Is2 u1 u2 -> case arrParts (Is u1) of
                    ArrParts _ _ a1 b1 -> case coArrParts (Is u2) of
                        CoArrParts v1 v2 b2 -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
            SMAll{} -> case rcoEnds sig g rco drco of
                Is2 u1 u2 -> case allParts (Is u1) of
                    AllParts _ k1 b1 -> case coArrParts (Is u2) of
                        CoArrParts v1 v2 b2 -> rOpenAllNotCoArr sig rt g rco k1 b1 v1 v2 b2 ws lr nc drco
            SMPi{} -> case rcoEnds sig g rco drco of
                Is2 (TPi _ _ _ a1 b1) (TCoArr v1 v2 b2) -> rOpenPiNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHCoArr Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHCoArr Refl
    CRVNew _ _ _ _ -> case dv of
        TyCon l@(LookupAlg l' _) _ ka _ -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case conPartsKArgs l' (Is u1) ka of
                Is2 d0 ts0 -> case coArrParts (Is u2) of
                    CoArrParts v1 v2 b2 -> rOpenDataNotCoArr sig rt g rco d0 ts0 v1 v2 b2 ws lr nc l drco
    CRVCast _ _ _ -> case dv of
        TyCon l@(LookupAlg l' _) _ ka _ -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case conPartsKArgs l' (Is u1) ka of
                Is2 d0 ts0 -> case coArrParts (Is u2) of
                    CoArrParts v1 v2 b2 -> rOpenDataNotCoArr sig rt g rco d0 ts0 v1 v2 b2 ws lr nc l drco

-- | Canonical forms for representational coercion arrow types in any coercion-free context.
canonCoArrRWith ::
    forall t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TCoArrR t1 t2 b) ->
    CanonCoArrR sig v
canonCoArrRWith _ _ _ _ _ _ (ECoLamR _ _ _) VCoLamR _ = CanonCoArrRLam
canonCoArrRWith _ _ _ _ _ _ _ VLam d = case d of {}
canonCoArrRWith sig _ g _ _ _ (ELamR tm vis mp a body) VLamR d = case retLamHead sig g tm vis mp a body d of {}
canonCoArrRWith _ _ _ _ _ _ _ VTLam d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VCoLam d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ (VPack _) d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VMatch d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VMultOne d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VMultMany d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VMultMul d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VSize0 d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VSizeUp d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VSizeMax d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VSizeFin d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VSizeInfty d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VSolo d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VDelay d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ VLit d = case d of {}
canonCoArrRWith _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
canonCoArrRWith _ _ g _ _ nc _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
canonCoArrRWith _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
canonCoArrRWith sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVCoLamR -> case v of ECoLamR _ _ _ -> CanonCoArrRCastLam
    CRVLam LVLam -> case dv of
        TyLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case arrParts (Is u1) of
                ArrParts _ _ a1 b1 -> case rcoArrParts (Is u2) of
                    RCoArrParts v1 v2 b2 -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case rcoEnds sig g rco drco of
            Is2 u1 (TCoArrR v1 v2 b2) -> case retLamHead sig g tm vis mp a body dv of
                RLOrdinary -> case u1 of TArr _ _ _ a1 b1 -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
                RLRetained -> case u1 of TPi _ _ _ a1 b1 -> rOpenPiNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
    CRVLam LVTLam -> case dv of
        TyTLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case allParts (Is u1) of
                AllParts _ k1 b1 -> case rcoArrParts (Is u2) of
                    RCoArrParts v1 v2 b2 -> rOpenAllNotCoArrR sig rt g rco k1 b1 v1 v2 b2 ws lr nc drco
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenCoArrRoles sig rt g rco ws lr nc drco
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHCoArrR Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHCoArrR Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHCoArrR Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHCoArrR Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHCoArrR Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHCoArrR Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHCoArrR Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHCoArrR Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHCoArrR Refl
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMCoArrR
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArrR
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArrR
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArrR
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPCoArrR
    CRVPack _ -> case dv of TyPack{} -> rOpenExistsNotCoArrR sig rt g rco ws lr nc drco
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> case rcoEnds sig g rco drco of
                Is2 u1 u2 -> case arrParts (Is u1) of
                    ArrParts _ _ a1 b1 -> case rcoArrParts (Is u2) of
                        RCoArrParts v1 v2 b2 -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
            SMArr{} -> case rcoEnds sig g rco drco of
                Is2 u1 u2 -> case arrParts (Is u1) of
                    ArrParts _ _ a1 b1 -> case rcoArrParts (Is u2) of
                        RCoArrParts v1 v2 b2 -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
            SMAll{} -> case rcoEnds sig g rco drco of
                Is2 u1 u2 -> case allParts (Is u1) of
                    AllParts _ k1 b1 -> case rcoArrParts (Is u2) of
                        RCoArrParts v1 v2 b2 -> rOpenAllNotCoArrR sig rt g rco k1 b1 v1 v2 b2 ws lr nc drco
            SMPi{} -> case rcoEnds sig g rco drco of
                Is2 (TPi _ _ _ a1 b1) (TCoArrR v1 v2 b2) -> rOpenPiNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHCoArrR Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHCoArrR Refl
    CRVNew _ _ _ _ -> case dv of
        TyCon l@(LookupAlg l' _) _ ka _ -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case conPartsKArgs l' (Is u1) ka of
                Is2 d0 ts0 -> case rcoArrParts (Is u2) of
                    RCoArrParts v1 v2 b2 -> rOpenDataNotCoArrR sig rt g rco d0 ts0 v1 v2 b2 ws lr nc l drco
    CRVCast _ _ _ -> case dv of
        TyCon l@(LookupAlg l' _) _ ka _ -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case conPartsKArgs l' (Is u1) ka of
                Is2 d0 ts0 -> case rcoArrParts (Is u2) of
                    RCoArrParts v1 v2 b2 -> rOpenDataNotCoArrR sig rt g rco d0 ts0 v1 v2 b2 ws lr nc l drco

-- | Canonical forms for algebraic datatypes in any coercion-free context.
canonConWith ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (d :: Nat) (ts :: List Ty) (v :: Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Value sig g v ->
    HasType sig g v (tConApp d ts) ->
    CanonCon sig d ts v
canonConWith _ _ _ _ _ _ d ts (ECon d' _ ts' _ _ _ _) l (VCon ready) (TyCon l' _ _ _) =
    case tConSpineConApp d ts of
        Refl -> case tConSpineConApp d' ts' of
            Refl -> case lookupAlgUnique (lookupAlgInd l) l' of
                AlgEq Refl Refl -> CanonCon ready
canonConWith sig rt g ws lr nc d ts (ECastR v rco) l0 (VCastR crv) (TyCastR dv drco _) =
    let l = lookupAlgInd l0
     in case rcoEnds sig g rco drco of
            Is2 u1 _ -> case crv of
                CRVLam LVLam -> case dv of
                    TyLam{} -> case u1 of TArr _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d ts a1 b1 ws lr nc l (RCSym drco)
                CRVLam LVLamR -> case v of
                    ELamR tm vis mp a body -> case retLamHead sig g tm vis mp a body dv of
                        RLOrdinary -> case u1 of TArr _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d ts a1 b1 ws lr nc l (RCSym drco)
                        RLRetained -> case u1 of TPi _ _ _ a1 b1 -> rOpenDataNotPi sig rt g (RCoSym rco) d ts a1 b1 ws lr nc l (RCSym drco)
                CRVLam LVTLam -> case dv of
                    TyTLam{} -> case u1 of TAll _ _ k1 b1 -> rOpenDataNotAll sig rt g (RCoSym rco) d ts k1 b1 ws lr nc l (RCSym drco)
                CRVLam LVCoLam -> case dv of
                    TyCoLam{} -> case u1 of TCoArr t1' t2' b1 -> rOpenDataNotCoArr sig rt g (RCoSym rco) d ts t1' t2' b1 ws lr nc l (RCSym drco)
                CRVLam LVCoLamR -> case dv of
                    TyCoLamR{} -> case u1 of TCoArrR t1' t2' b1 -> rOpenDataNotCoArrR sig rt g (RCoSym rco) d ts t1' t2' b1 ws lr nc l (RCSym drco)
                CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHSizeArr
                CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHSizeArr
                CRVMatch -> case dv of TyMatch -> rOpenDataNotMatch sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco)
                CRVMultOne -> case dv of TyMultOne -> rOpenDataNotMult sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco)
                CRVMultMany -> case dv of TyMultMany -> rOpenDataNotMult sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco)
                CRVMultMul -> case dv of TyMultMul{} -> rOpenDataNotMult sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco)
                CRVSize0 -> case dv of TySize0 -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHSize
                CRVSizeUp -> case dv of TySizeUp{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHSize
                CRVSizeMax -> case dv of TySizeMax{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHSize
                CRVSizeFin -> case dv of TySizeFin{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHExtSize
                CRVSizeInfty -> case dv of TySizeInfty -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHExtSize
                CRVSolo -> case dv of TySolo{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHSolo
                CRVDelay -> case dv of TyDelay{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHDelayed
                CRVLit -> case dv of TyLit -> rOpenDataNotPrim sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco)
                CRVPack _ -> case dv of
                    TyPack{} -> case u1 of TExists _ k b -> rOpenDataNotExists sig rt g (RCoSym rco) d ts k b ws lr nc l (RCSym drco)
                CRVSubMult eq _ -> case dv of
                    TySubMult _ dsc -> case dsc of
                        SMRefl -> case eq of {}
                        SMTrans _ _ -> case eq of {}
                        SMOne{} -> case u1 of TArr _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d ts a1 b1 ws lr nc l (RCSym drco)
                        SMArr{} -> case u1 of TArr _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d ts a1 b1 ws lr nc l (RCSym drco)
                        SMAll{} -> case u1 of TAll _ _ k1 b1 -> rOpenDataNotAll sig rt g (RCoSym rco) d ts k1 b1 ws lr nc l (RCSym drco)
                        SMPi{} -> case u1 of TPi _ _ _ a1 b1 -> rOpenDataNotPi sig rt g (RCoSym rco) d ts a1 b1 ws lr nc l (RCSym drco)
                CRVCoerceSize eq _ -> case dv of
                    TyCoerceSize _ dsc -> case dsc of
                        SSubVarEv l1 -> noSizeSubLookup g nc l1
                        SSubRefl _ -> case eq of {}
                        SSubTrans _ _ -> case eq of {}
                        SSubCast{} -> case eq of {}
                        SSubFun{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHArr
                        SSubDelay{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d ts ws lr nc l (RCSym drco) RNHDelayed
                CRVNew _ neq drco' eq1 -> case dv of
                    TyCon l1@(LookupAlg l1' _) _ ka0 _ -> case conPartsKArgs l1' (Is u1) ka0 of
                        Is2 d0 ts0 -> case rcoUnique drco' drco of
                            Eq2 _ Refl -> case tConSpineConApp d ts of
                                Refl -> case eq1 of
                                    Refl -> case rOpenDataEq sig rt g rco d0 ts0 d ts ws lr nc l1 l drco of
                                        Refl -> neqIrrefl neq
                CRVCast _ drco' eq1 -> case rcoUnique drco' drco of
                    Eq2 _ Refl -> case tConSpineConApp d ts of
                        Refl -> case eq1 of {}
canonConWith _ _ _ _ _ _ d ts _ _ (VPack _) TyPack{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VMatch TyMatch = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VMultOne TyMultOne = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VMultMany TyMultMany = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VMultMul TyMultMul{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VSize0 TySize0 = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VSizeUp TySizeUp{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VSizeMax TySizeMax{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VSizeFin TySizeFin{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VSizeInfty TySizeInfty = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VSizeOrdLam TySizeOrdLam{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VSizeSubLam TySizeSubLam{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VSolo TySolo{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VDelay TyDelay{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VLit TyLit = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d ts)
    SMArr{} -> absurdConSpine (tConSpineConApp d ts)
    SMAll{} -> absurdConSpine (tConSpineConApp d ts)
    SMPi{} -> absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ g _ _ nc d ts _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubFun{} -> absurdConSpine (tConSpineConApp d ts)
    SSubDelay{} -> absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ (VCastR _) TyCastRSolo{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ (VCastR _) TyCastRPrim{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VLam TyLam{} = absurdConSpine (tConSpineConApp d ts)
canonConWith sig _ g _ _ _ d ts (ELamR tm vis mp a body) _ VLamR dt = case retLamHead sig g tm vis mp a body dt of
    RLOrdinary -> absurdConSpine (tConSpineConApp d ts)
    RLRetained -> absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VTLam TyTLam{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VCoLam TyCoLam{} = absurdConSpine (tConSpineConApp d ts)
canonConWith _ _ _ _ _ _ d ts _ _ VCoLamR TyCoLamR{} = absurdConSpine (tConSpineConApp d ts)

-- | Canonical forms for @TMatchability@ in any coercion-free context.
canonMatchWith ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v TMatchability ->
    CanonMatch sig v
canonMatchWith _ _ _ _ _ _ (EMatch _) VMatch TyMatch = CanonMatch
canonMatchWith _ _ _ _ _ _ _ VMultOne d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VMultMany d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VMultMul d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VLit d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VLam d = case d of {}
canonMatchWith sig _ g _ _ _ (ELamR tm vis mp a body) VLamR d = case retLamHead sig g tm vis mp a body d of {}
canonMatchWith _ _ _ _ _ _ _ VTLam d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VCoLam d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VCoLamR d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VSize0 d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VSizeUp d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VSizeMax d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VSizeFin d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VSizeInfty d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VSolo d = case d of {}
canonMatchWith _ _ _ _ _ _ _ VDelay d = case d of {}
canonMatchWith _ _ _ _ _ _ _ (VPack _) d = case d of {}
canonMatchWith _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
canonMatchWith _ _ g _ _ nc _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
canonMatchWith _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
canonMatchWith sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastR dv d _) = case crv of
    CRVMatch -> case v of EMatch _ -> CanonMatchCast
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc d NMuMatchability
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc d NMuMatchability
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc d NMuMatchability
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc d NPMatchability
    CRVLam LVLam -> case dv of TyLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retLamHead sig g tm vis mp a body dv of
            RLOrdinary -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMArr
            RLRetained -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMPi
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMAll
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMCoArr
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMCoArrR
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHMatch Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHMatch Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHMatch Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHMatch Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHMatch Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHMatch Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHMatch Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHMatch Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHMatch Refl
    CRVPack _ -> case dv of TyPack{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMExists
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMArr
            SMArr{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMArr
            SMAll{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMAll
            SMPi{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMPi
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHArr RNHMatch Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHMatch Refl
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of TyCon l _ _ _ -> rOpenDataNotMatch sig rt g rco tc ts ws lr nc l d
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of TyCon l _ _ _ -> rOpenDataNotMatch sig rt g rco tc ts ws lr nc l d

-- | Canonical forms for @TMultiplicity@ in any coercion-free context.
canonMultWith ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v TMultiplicity ->
    CanonMult sig v
canonMultWith _ _ _ _ _ _ EMultOne VMultOne TyMultOne = CanonMultOne
canonMultWith _ _ _ _ _ _ EMultMany VMultMany TyMultMany = CanonMultMany
canonMultWith _ _ _ _ _ _ (EMultMul _ _) VMultMul TyMultMul{} = CanonMultMul
canonMultWith _ _ _ _ _ _ _ VMatch d = case d of {}
canonMultWith _ _ _ _ _ _ _ VLit d = case d of {}
canonMultWith _ _ _ _ _ _ _ VLam d = case d of {}
canonMultWith sig _ g _ _ _ (ELamR tm vis mp a body) VLamR d = case retLamHead sig g tm vis mp a body d of {}
canonMultWith _ _ _ _ _ _ _ VTLam d = case d of {}
canonMultWith _ _ _ _ _ _ _ VCoLam d = case d of {}
canonMultWith _ _ _ _ _ _ _ VCoLamR d = case d of {}
canonMultWith _ _ _ _ _ _ _ VSize0 d = case d of {}
canonMultWith _ _ _ _ _ _ _ VSizeUp d = case d of {}
canonMultWith _ _ _ _ _ _ _ VSizeMax d = case d of {}
canonMultWith _ _ _ _ _ _ _ VSizeFin d = case d of {}
canonMultWith _ _ _ _ _ _ _ VSizeInfty d = case d of {}
canonMultWith _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
canonMultWith _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
canonMultWith _ _ _ _ _ _ _ VSolo d = case d of {}
canonMultWith _ _ _ _ _ _ _ VDelay d = case d of {}
canonMultWith _ _ _ _ _ _ _ (VPack _) d = case d of {}
canonMultWith _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
canonMultWith _ _ g _ _ nc _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
canonMultWith _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
canonMultWith sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastR dv d _) = case crv of
    CRVMultOne -> case v of EMultOne -> CanonMultCastOne
    CRVMultMany -> case v of EMultMany -> CanonMultCastMany
    CRVMultMul -> case v of EMultMul _ _ -> CanonMultCastMul
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc d NMMult
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc d NPMult
    CRVLam LVLam -> case dv of TyLam{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retLamHead sig g tm vis mp a body dv of
            RLOrdinary -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuArr
            RLRetained -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuPi
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuAll
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuCoArr
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuCoArrR
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHMult Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHMult Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHMult Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHMult Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHMult Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHMult Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHMult Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHMult Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHMult Refl
    CRVPack _ -> case dv of TyPack{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuExists
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuArr
            SMArr{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuArr
            SMAll{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuAll
            SMPi{} -> rOpenMultNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMuPi
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHArr RNHMult Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHMult Refl
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of TyCon l _ _ _ -> rOpenDataNotMult sig rt g rco tc ts ws lr nc l d
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of TyCon l _ _ _ -> rOpenDataNotMult sig rt g rco tc ts ws lr nc l d

-- | Canonical forms for primitive types in any coercion-free context.
canonPrimWith ::
    forall p.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TPrim p) ->
    CanonPrim sig p v
canonPrimWith _ _ _ _ _ _ (ELit _) VLit TyLit = CanonPrim Refl
canonPrimWith _ _ _ _ _ _ _ VMatch d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VMultOne d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VMultMany d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VMultMul d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VLam d = case d of {}
canonPrimWith sig _ g _ _ _ (ELamR tm vis mp a body) VLamR d = case retLamHead sig g tm vis mp a body d of {}
canonPrimWith _ _ _ _ _ _ _ VTLam d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VCoLam d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VCoLamR d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VSize0 d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VSizeUp d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VSizeMax d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VSizeFin d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VSizeInfty d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VSolo d = case d of {}
canonPrimWith _ _ _ _ _ _ _ VDelay d = case d of {}
canonPrimWith _ _ _ _ _ _ _ (VPack _) d = case d of {}
canonPrimWith _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
canonPrimWith _ _ g _ _ nc _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
canonPrimWith _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
canonPrimWith _ _ _ _ _ _ _ (VCastR _) (TyCastR _ _ kt) = case kt of {}
canonPrimWith sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastRPrim dv d) = case crv of
    CRVLit -> case v of
        ELit _ -> case dv of
            TyLit -> CanonPrimCast (rOpenPrimEq sig rt g rco ws lr nc d)
    CRVMatch -> case dv of TyMatch -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMatchability
    CRVMultOne -> case dv of TyMultOne -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMult
    CRVMultMany -> case dv of TyMultMany -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMult
    CRVMultMul -> case dv of TyMultMul{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMult
    CRVLam LVLam -> case dv of TyLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retLamHead sig g tm vis mp a body dv of
            RLOrdinary -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPArr
            RLRetained -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPPi
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPAll
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPCoArr
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPCoArrR
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHPrim Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHPrim Refl
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHPrim Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHPrim Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHPrim Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHPrim Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHPrim Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHPrim Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHPrim Refl
    CRVPack _ -> case dv of TyPack{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPExists
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPArr
            SMArr{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPArr
            SMAll{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPAll
            SMPi{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPPi
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHArr RNHPrim Refl
            SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHPrim Refl
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of TyCon l _ _ _ -> rOpenDataNotPrim sig rt g rco tc ts ws lr nc l d
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of TyCon l _ _ _ -> rOpenDataNotPrim sig rt g rco tc ts ws lr nc l d

-- | Lemma C.75 (ordinary arrows): canonical form of a value at @TArr mf mp a b@.
canonArr ::
    forall tm mf mp a b.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TArr tm mf mp a b) ->
    CanonArr sig v
canonArr sig g ws nc v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonArrWith sig rt g ws lr nc v val d

-- | Lemma C.75 (dependent retained arrows): canonical form of a value at @TPi vis mp a b@.
canonPi ::
    forall tm vis mp a b.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TPi tm vis mp a b) ->
    CanonPi sig v
canonPi sig g ws nc v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonPiWith sig rt g ws lr nc v val d

-- | Lemma C.75 (universal types): canonical form of a value at @TAll mf k b@.
canonAll ::
    forall tm mf k b.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TAll tm mf k b) ->
    CanonAll sig v
canonAll sig g ws nc v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonAllWith sig rt g ws lr nc v val d

-- | Lemma C.75 (nominal coercion arrows): canonical form of a value at @TCoArr t1 t2 b@.
canonCoArr ::
    forall t1 t2 b.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TCoArr t1 t2 b) ->
    CanonCoArr sig v
canonCoArr sig g ws nc v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonCoArrWith sig rt g ws lr nc v val d

-- | Lemma C.75 (representational coercion arrows): canonical form of a value at @TCoArrR t1 t2 b@.
canonCoArrR ::
    forall t1 t2 b.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TCoArrR t1 t2 b) ->
    CanonCoArrR sig v
canonCoArrR sig g ws nc v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonCoArrRWith sig rt g ws lr nc v val d

-- | Lemma C.75 (existential packages): canonical form of a value at @TExists flag k b@.
canonExists ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (flag :: ExistsFlag) (k :: Kind) (b :: Ty) (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TExists flag k b) ->
    VisiblePackageOpen sig g v (TExists flag k b)
canonExists sig g ws nc flag k b v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> observePackageOpen sig rt g ws lr nc flag k b v val d

-- | Lemma C.75 (algebraic datatypes): canonical form of a value at @tConApp d ts@.
canonCon ::
    forall ks cs.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (d :: Nat) (ts :: List Ty) (v :: Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Value sig g v ->
    HasType sig g v (tConApp d ts) ->
    CanonCon sig d ts v
canonCon sig g ws nc d ts v l val dt = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonConWith sig rt g ws lr nc d ts v l val dt

-- | Lemma C.75 (matchability): canonical form of a value at @TMatchability@.
canonMatch ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v TMatchability ->
    CanonMatch sig v
canonMatch sig g ws nc v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonMatchWith sig rt g ws lr nc v val d

-- | Lemma C.75 (multiplicity): canonical form of a value at @TMultiplicity@.
canonMult ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v TMultiplicity ->
    CanonMult sig v
canonMult sig g ws nc v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonMultWith sig rt g ws lr nc v val d

-- | Lemma C.75 (primitives): canonical form of a value at @TPrim p@.
canonPrim ::
    forall p.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v (TPrim p) ->
    CanonPrim sig p v
canonPrim sig g ws nc v val d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> canonPrimWith sig rt g ws lr nc v val d

{- | Lemma C.75 (unified standalone canonical forms): classifies any typed
value in any coercion-free context across all ten runtime value type heads.
-}
canonicalForms ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    CanonHead sig t ->
    foreach (v :: Expr) ->
    Value sig g v ->
    HasType sig g v t ->
    CanonicalForm sig g t v
canonicalForms sig g ws nc CHArr v val d = CFArr (canonArr sig g ws nc v val d)
canonicalForms sig g ws nc CHPi v val d = CFPi (canonPi sig g ws nc v val d)
canonicalForms sig g ws nc CHAll v val d = CFAll (canonAll sig g ws nc v val d)
canonicalForms sig g ws nc CHCoArr v val d = CFCoArr (canonCoArr sig g ws nc v val d)
canonicalForms sig g ws nc CHCoArrR v val d = CFCoArrR (canonCoArrR sig g ws nc v val d)
canonicalForms sig g ws nc (CHExists (Is flag) (Is k) (Is b)) v val d = CFExists (canonExists sig g ws nc flag k b v val d)
canonicalForms sig g ws nc (CHCon (Is d) (Is ts) l) v val dt = CFCon (canonCon sig g ws nc d ts v l val dt)
canonicalForms sig g ws nc CHMatch v val d = CFMatch (canonMatch sig g ws nc v val d)
canonicalForms sig g ws nc CHMult v val d = CFMult (canonMult sig g ws nc v val d)
canonicalForms sig g ws nc CHPrim v val d = CFPrim (canonPrim sig g ws nc v val d)

-- | Outcome of Theorem C.86 in an open context @g@.
type OpenReflectStep :: Sig -> List Entry -> Expr -> RTerm -> Type
data OpenReflectStep sig g e r' where
    OpenReflectZero :: foreach (e' :: Expr) -> Step sig g e e' -> eraseTerm e' :~: eraseTerm e -> OpenReflectStep sig g e r'
    OpenReflectOne :: foreach (e' :: Expr) -> Step sig g e e' -> eraseTerm e' :~: r' -> OpenReflectStep sig g e r'

-- | Multi-step converse erasure simulation outcome in an open context @g@.
type OpenReflectSteps :: Sig -> List Entry -> Expr -> RTerm -> Type
data OpenReflectSteps sig g e r' where
    OpenReflectSteps :: foreach (e' :: Expr) -> StepsTo sig g e e' -> eraseTerm e' :~: r' -> OpenReflectSteps sig g e r'

{- | Theorem C.78 (Open Progress): in any irrelevant-only context @g@, every
well-typed expression is either a value (including coerced values 'VCastR')
or takes a step.
-}
openProgress ::
    forall a.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    IrrelOnly g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    OpenStepProgress sig g e
openProgress sig g ws io e d = case progressOpen sig g ws (irrelNoCoer io) e d of
    OpenDone v -> OSDone v
    OpenNext (Is e') st -> OSNext e' st
    OpenBlocked _ act -> case irrelNoActive io act of {}

{- | Open multi-step forward type erasure (Theorem C.83 iterated in any
context, without requiring 'NoCoer').
-}
openEraseSteps ::
    forall a e'.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    StepsTo sig g e e' ->
    RStepsTo (eraseTerm e) (eraseTerm e')
openEraseSteps _ _ _ _ _ StarRefl = StarRefl
openEraseSteps sig g ws e de (StarStep st rest) = case stepTarget sig g e st of
    Is e1 ->
        let de1 = preserveOpen sig g ws e de st
         in case eraseStep sig e de st of
                OptZero -> openEraseSteps sig g ws e1 de1 rest
                OptOne rs -> StarStep rs (openEraseSteps sig g ws e1 de1 rest)

{- | Theorem C.86 (Open Types Do Not Prevent Evaluation): in any
irrelevant-only context @g@, if the erased term takes a step @r'@, then the
typed expression takes a step @e -> e'@ whose erasure is either @r'@ or
still @eraseTerm e@.
-}
openTypesDoNotBlock ::
    forall a r'.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    IrrelOnly g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    RStep (eraseTerm e) r' ->
    OpenReflectStep sig g e r'
openTypesDoNotBlock sig g ws io e d rs = case openProgress sig g ws io e d of
    OSDone v -> case rStepNotValue rs v of {}
    OSNext e' st -> case eraseStep sig e d st of
        OptZero -> OpenReflectZero e' st Refl
        OptOne rs' -> case rStepUnique rs' rs of
            Refl -> OpenReflectOne e' st Refl

{- | Single-step open converse erasure simulation (System DC Lemma 5.13) in
any irrelevant-only context.
-}
openReflectStep ::
    forall a r'.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    IrrelOnly g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    RStep (eraseTerm e) r' ->
    OpenReflectSteps sig g e r'
openReflectStep sig g ws io e d rs = case reflectOpenStep sig g ws (irrelNoCoer io) e d rs of
    ReflectOpen (Is e') ss _ eq -> OpenReflectSteps e' ss eq

-- | Multi-step converse erasure simulation in any coercion-free context.
noCoerReflectSteps ::
    forall a r'.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    RStepsTo (eraseTerm e) r' ->
    OpenReflectSteps sig g e r'
noCoerReflectSteps _ _ _ _ e _ StarRefl = OpenReflectSteps e StarRefl Refl
noCoerReflectSteps sig g ws nc e d (StarStep rs rest) =
    case reflectOpenStep sig g ws nc e d rs of
        ReflectOpen (Is e1) ss1 d1 Refl ->
            case noCoerReflectSteps sig g ws nc e1 d1 rest of
                OpenReflectSteps e2 ss2 eq2 -> OpenReflectSteps e2 (starTrans ss1 ss2) eq2

{- | Multi-step open converse erasure simulation in any irrelevant-only
context (generalizing "DHCore.Dep.EraseThm".'DHCore.Dep.EraseThm.reflectSteps'
from @[]@ to arbitrary 'IrrelOnly').
-}
openReflectSteps ::
    forall a r'.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    IrrelOnly g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    RStepsTo (eraseTerm e) r' ->
    OpenReflectSteps sig g e r'
openReflectSteps sig g ws io = noCoerReflectSteps sig g ws (irrelNoCoer io)
