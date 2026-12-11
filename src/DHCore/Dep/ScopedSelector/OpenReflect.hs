{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime-guided open progress, head observation, and general 'BodyStep'
reflection in any coercion-free context ('NoCoer').
-}
module DHCore.Dep.ScopedSelector.OpenReflect (
    framesNoCoer,
    preserveOpenSteps,
    OpenStepProgress (..),
    VisiblePackageOpen (..),
    observePackageOpen,
    progressRValueOpen,
    progressRStepOpen,
    OpenProgress (..),
    progressOpen,
    OpenWitnessAt (..),
    observeHeadOpen,
    OpenWitnessKind (..),
    witnessKindOpen,
    ReflectOpen (..),
    reflectOpenStep,
    OpenStrippedLit (..),
    stripLitCastsOpen,
) where

import DHCore.Arith (LE, ltLeTrans)
import DHCore.Dep.Complete
import DHCore.Dep.Context (
    AllParts (..),
    ArrParts (..),
    CoArrParts (..),
    Is (..),
    Is2 (..),
    NoCoer (..),
    RCoArrParts (..),
    allParts,
    applyTyArgsAppend,
    arrParts,
    coArrParts,
    conPartsKArgs,
    lookupVal,
    noSizeOrdLookup,
    noSizeSubLookup,
    rcoArrParts,
    rcoEnds,
    tConSpineConApp,
    typeOfD,
 )
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.EraseThm.Step (
    RStep (..),
    RTerm (..),
    RValue (..),
    SimStepW (..),
    eraseStepW,
    eraseTerm (..),
    eraseTerms (..),
    eraseValue,
    headCastWeight (..),
    rStepUnique,
    rValueNoStep,
 )
import DHCore.Dep.Eval (IsVanilla (..), Picked (..), SoloSelection (..), altsRVanilla, pickAlt, pickAltR, selectSoloValue, slotsNoEq, slotsNoEx)
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Preserve.Inversion (SplitAppKind (..), splitAppKind)
import DHCore.Dep.Preserve.Package (pushedPackageTypingOpen)
import DHCore.Dep.Prim (Signed)
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (FunView (..), retFunction)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles, inferLeastRoles)
import DHCore.Dep.ScopedSelector.Nesting (Frames (..))
import DHCore.Dep.ScopedSelector.Occurrence (Active (..), Binding (..), Edge (..), Field (..))
import DHCore.Dep.Sig (AlgDecl (..), AlgEq (..), LookupAlg (..), RoleTable, lookupAlgCo, lookupAlgInd, lookupAlgUnique, lookupUnique, slotOrder (..))
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import qualified DHCore.Dep.Syntax as Syn
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (Tri (..), leRefl, ltSuccToLe, notLtZero, tri, triGtToLt)
import Data.Relation.Rewriting.Dependent (Star (..), starSingle)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Runtime-guided open reflection under unresolved frames]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A lexical frame stack 'Frames sig [] r ps local t' pushes only 'EType' and
'ETerm' entries, never coercion assumptions, so 'framesNoCoer' proves
@NoCoer local@. Consistency ('Complete.completeN' and 'Complete.completeR')
and preservation ('Preserve.preserveOpen') hold in every coercion-free context.

An arbitrary open expression in @local@ can be blocked on a free term variable
'EVar', so full closed progress does not hold. However, whenever its erased
form either is already a runtime value ('RValue') or takes an erased step
('RStep'), no active evaluation position can be a bare 'EVar'. Therefore:

  * 'progressRValueOpen' shows every open term with @RValue (eraseTerm e)@ is
    either a typed 'Value' or takes a silent 'SimZeroW' cast/push step.
  * 'progressRStepOpen' shows every open term with @RStep (eraseTerm e) next@
    takes a typed 'Step' (either a silent 'SimZeroW' step or the unique
    'SimOneW' step matching @next@).

Weight-bounded induction on 'headCastWeight' then closes both 'observeHeadOpen'
(authenticating open packages at any depth) and 'reflectOpenStep' (general open
'BodyStep' reflection across all 'Step' rules, not just 'Principal').
-}

-- | Every lexical frame stack over a coercion-free outer context stays coercion-free.
framesNoCoer :: Frames sig g r ps local t -> NoCoer g -> NoCoer local
framesNoCoer Base nc = nc
framesNoCoer (Push _ frames) nc = NCTerm (NCType (framesNoCoer frames nc))

-- | Progress outcome in an open context @g@ (either a value or a contextual step).
data OpenStepProgress (sig :: Sig) (g :: List Entry) (e :: Expr) where
    OSDone :: Value sig g e -> OpenStepProgress sig g e
    OSNext :: foreach (e' :: Expr) -> Step sig g e e' -> OpenStepProgress sig g e

-- | Hide the witness index until an open package is observed.
data VisiblePackageOpen sig g p schema where
    VisiblePackageOpen :: PackedWitness sig g p schema w -> VisiblePackageOpen sig g p schema

-- | Multi-step preservation in any context @g@.
preserveOpenSteps ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (e' :: Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    StepsTo sig g e e' ->
    HasType sig g e' a
preserveOpenSteps _ _ _ _ _ d StarRefl = d
preserveOpenSteps sig g e e' ws d (StarStep st rest) = case stepTarget sig g e st of
    Is mid -> preserveOpenSteps sig g mid e' ws (preserveOpen sig g ws e d st) rest

-- | 'NoConSpine' cannot equal 'IsConSpine'.
absurdConSpine :: NoConSpine :~: IsConSpine d ts -> a
absurdConSpine eq = case eq of {}

-- | The function types eliminated by a term application.
type FunctionHead :: Ty -> Type
data FunctionHead t where
    OrdinaryArrow :: FunctionHead (TArr tm mf mp a b)
    RetainedArrow :: FunctionHead (TPi tm vis mp a b)

-- | Recover the normalized function head of a retained lambda in any context.
retainedLambdaHeadOpen ::
    foreach (sig :: Sig) (g :: List Entry) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) ->
    HasType sig g (ELamR tm vis mp a body) t ->
    FunctionHead t
retainedLambdaHeadOpen sig g tm vis mp a body (TyLamR _ _ _ db) = case typeOfD sig (ERet a : g) body db of
    Is b -> case retFunction tm vis mp a b of
        OrdinaryFun -> OrdinaryArrow
        RetainedFun -> RetainedArrow

-- | Coercion-free consistency excludes all non-package values at an existential type.
observePackageOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) ->
    Value sig g p ->
    HasType sig g p (TExists h k2 b2) ->
    VisiblePackageOpen sig g p (TExists h k2 b2)
observePackageOpen _ _ _ _ _ _ _ _ _ _ (VPack v) TyPack{} = VisiblePackageOpen (BareWitness v)
observePackageOpen sig rt g ws lr nc _ k2 _ (ECastR pkg co) (VCastR (CRVPack v)) (TyCastR dp@TyPack{} dc kt) = case pkg of
    EPack (TExists _ k1 _) _ _ ->
        let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
            tags = rOpenAllSameKind sig rt g marker ws lr nc (RCPackKind v dp kt dc)
         in VisiblePackageOpen (CastWitness v tags)
observePackageOpen _ _ _ _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
observePackageOpen sig _ g _ _ _ _ _ _ (ELamR tm vis mp a body) VLamR dt = case retainedLambdaHeadOpen sig g tm vis mp a body dt of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
observePackageOpen _ _ g _ _ nc _ _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ VSize0 d = case d of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
observePackageOpen _ _ _ _ _ _ _ _ _ _ VDelay d = case d of {}
observePackageOpen sig rt g ws lr nc _ k b (ECastR (ECon d _ ts _ _ _ _) co) (VCastR _) (TyCastR (TyCon l _ _ _) dc _) =
    rOpenDataNotExists sig rt g co d ts k b ws lr nc l dc
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVMatch) (TyCastR TyMatch dc _) =
    rOpenMatchNotHead sig rt g co ws lr nc dc NMExists
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVMultOne) (TyCastR TyMultOne dc _) =
    rOpenMultNotHead sig rt g co ws lr nc dc NMuExists
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVMultMany) (TyCastR TyMultMany dc _) =
    rOpenMultNotHead sig rt g co ws lr nc dc NMuExists
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVMultMul) (TyCastR TyMultMul{} dc _) =
    rOpenMultNotHead sig rt g co ws lr nc dc NMuExists
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVSize0) (TyCastR TySize0 dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHSize RNHExists Refl
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVSizeUp) (TyCastR TySizeUp{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHSize RNHExists Refl
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVSizeMax) (TyCastR TySizeMax{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHSize RNHExists Refl
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVSizeFin) (TyCastR TySizeFin{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHExtSize RNHExists Refl
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVSizeInfty) (TyCastR TySizeInfty dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHExtSize RNHExists Refl
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVDelay) (TyCastR TyDelay{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHDelayed RNHExists Refl
observePackageOpen _ _ _ _ _ _ _ _ _ _ VSolo d = case d of {}
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVSolo) (TyCastR TySolo{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHSolo RNHExists Refl
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR CRVLit) (TyCastR TyLit dc _) =
    rOpenPrimNotHead sig rt g co ws lr nc dc NPExists
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR (CRVLam LVLam)) (TyCastR TyLam{} dc _) =
    rOpenExistsNotArr sig rt g (RCoSym co) ws lr nc (RCSym dc)
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR (ELamR tm vis mp a e) co) (VCastR (CRVLam LVLamR)) (TyCastR dt dc _) =
    case retainedLambdaHeadOpen sig g tm vis mp a e dt of
        OrdinaryArrow -> rOpenExistsNotArr sig rt g (RCoSym co) ws lr nc (RCSym dc)
        RetainedArrow -> rOpenExistsNotPi sig rt g (RCoSym co) ws lr nc (RCSym dc)
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR (CRVLam LVTLam)) (TyCastR TyTLam{} dc _) =
    rOpenExistsNotAll sig rt g (RCoSym co) ws lr nc (RCSym dc)
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR (CRVLam LVCoLam)) (TyCastR TyCoLam{} dc _) =
    rOpenExistsNotCoArr sig rt g (RCoSym co) ws lr nc (RCSym dc)
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR (CRVLam LVCoLamR)) (TyCastR TyCoLamR{} dc _) =
    rOpenExistsNotCoArrR sig rt g (RCoSym co) ws lr nc (RCSym dc)
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR (CRVLam LVSizeOrdLam)) (TyCastR TySizeOrdLam{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHSizeArr RNHExists Refl
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR (CRVLam LVSizeSubLam)) (TyCastR TySizeSubLam{} dc _) =
    rOpenRigidDisjoint sig rt g co ws lr nc dc RNHSizeArr RNHExists Refl
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR (CRVSubMult eq _)) (TyCastR (TySubMult _ dsc) dc _) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rOpenExistsNotArr sig rt g (RCoSym co) ws lr nc (RCSym dc)
    SMArr{} -> rOpenExistsNotArr sig rt g (RCoSym co) ws lr nc (RCSym dc)
    SMAll{} -> rOpenExistsNotAll sig rt g (RCoSym co) ws lr nc (RCSym dc)
    SMPi{} -> rOpenExistsNotPi sig rt g (RCoSym co) ws lr nc (RCSym dc)
observePackageOpen sig rt g ws lr nc _ _ _ (ECastR _ co) (VCastR (CRVCoerceSize eq _)) (TyCastR (TyCoerceSize _ dsc) dc _) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g co ws lr nc dc RNHArr RNHExists Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g co ws lr nc dc RNHDelayed RNHExists Refl

-- | Coercion-free primitive values have a literal observation.
primitiveObservationOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (e :: Expr) ->
    Value sig g e ->
    HasType sig g e (TPrim p) ->
    Observation ELit (PrimFieldReduction sig g) e
primitiveObservationOpen _ _ _ _ _ _ (ELit l) VLit TyLit = Observed (Is l)
primitiveObservationOpen _ _ _ _ _ _ _ VSolo d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VMatch d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VMultOne d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VMultMany d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VMultMul d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VLam d = case d of {}
primitiveObservationOpen sig _ g _ _ _ (ELamR tm vis mp a body) VLamR d = case retainedLambdaHeadOpen sig g tm vis mp a body d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VTLam d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VCoLam d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VCoLamR d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VSize0 d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VSizeUp d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VSizeMax d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VSizeFin d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VSizeInfty d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ VDelay d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ (VPack _) d = case d of {}
primitiveObservationOpen _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
primitiveObservationOpen _ _ g _ _ nc _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
primitiveObservationOpen _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
primitiveObservationOpen _ _ _ _ _ _ _ (VCastR _) (TyCastR _ _ kt) = case kt of {}
primitiveObservationOpen sig rt g ws lr nc (ECastR v rco) (VCastR crv) (TyCastRPrim dv d) = case crv of
    CRVMatch -> case dv of TyMatch -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMatchability
    CRVMultOne -> case dv of TyMultOne -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMult
    CRVMultMany -> case dv of TyMultMany -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMult
    CRVMultMul -> case dv of TyMultMul{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPMult
    CRVSize0 -> case dv of TySize0 -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHPrim Refl
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHPrim Refl
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSize RNHPrim Refl
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHPrim Refl
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHExtSize RNHPrim Refl
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHDelayed RNHPrim Refl
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHPrim Refl
    CRVLit -> case v of
        ELit l -> case dv of
            TyLit -> case rOpenPrimEq sig rt g rco ws lr nc d of
                Refl -> Reduces (Is (ELit l)) (FieldDropsCast d)
    CRVLam LVLam -> case dv of TyLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadOpen sig g tm vis mp a body dv of
            OrdinaryArrow -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPArr
            RetainedArrow -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPPi
    CRVLam LVTLam -> case dv of TyTLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPAll
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPCoArr
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rOpenPrimNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NPCoArrR
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHPrim Refl
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSizeArr RNHPrim Refl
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
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotPrim sig rt g rco tc ts ws lr nc l d
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rOpenDataNotPrim sig rt g rco tc ts ws lr nc l d

-- | Nominal cast of a value in a coercion-free context.
castStepOpen ::
    forall t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) (co :: Co) ->
    Value sig g v ->
    HasType sig g v t1 ->
    CoHas sig g co t1 t2 ->
    RuntimeType sig g t2 ->
    OpenStepProgress sig g (ECast v co)
castStepOpen _ _ _ _ _ _ v co VMatch _ _ _ = OSNext (ECastR v (RCoSub co)) SCastMatch
castStepOpen _ _ _ _ _ _ v co VMultOne _ _ _ = OSNext (ECastR v (RCoSub co)) SCastMultOne
castStepOpen _ _ _ _ _ _ v co VMultMany _ _ _ = OSNext (ECastR v (RCoSub co)) SCastMultMany
castStepOpen _ _ _ _ _ _ v co VMultMul _ _ _ = OSNext (ECastR v (RCoSub co)) SCastMultMul
castStepOpen _ _ _ _ _ _ v co VSize0 _ _ _ = OSNext (ECastR v (RCoSub co)) SCastSize0
castStepOpen _ _ _ _ _ _ v co VSizeUp _ _ _ = OSNext (ECastR v (RCoSub co)) SCastSizeUp
castStepOpen _ _ _ _ _ _ v co VSizeMax _ _ _ = OSNext (ECastR v (RCoSub co)) SCastSizeMax
castStepOpen _ _ _ _ _ _ v co VSizeFin _ _ _ = OSNext (ECastR v (RCoSub co)) SCastSizeFin
castStepOpen _ _ _ _ _ _ v co VSizeInfty _ _ _ = OSNext (ECastR v (RCoSub co)) SCastSizeInfty
castStepOpen _ _ _ _ _ _ v co VLit _ _ _ = OSNext (ECastR v (RCoSub co)) SCastLit
castStepOpen _ _ _ _ _ _ v co VSolo _ _ _ = OSNext (ECastR v (RCoSub co)) SCastSolo
castStepOpen _ _ _ _ _ _ v co VLam _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastLam LVLam)
castStepOpen _ _ _ _ _ _ v co VLamR _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastLam LVLamR)
castStepOpen _ _ _ _ _ _ v co VTLam _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastLam LVTLam)
castStepOpen _ _ _ _ _ _ v co VCoLam _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastLam LVCoLam)
castStepOpen _ _ _ _ _ _ v co VCoLamR _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastLam LVCoLamR)
castStepOpen _ _ _ _ _ _ v co VSizeOrdLam _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastLam LVSizeOrdLam)
castStepOpen _ _ _ _ _ _ v co VSizeSubLam _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastLam LVSizeSubLam)
castStepOpen _ _ _ _ _ _ v co VDelay _ _ _ = OSNext (ECastR v (RCoSub co)) SCastDelay
castStepOpen _ _ _ _ _ _ v co (VPack vp) _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastPack vp)
castStepOpen _ _ _ _ _ _ v co (VSubMult eq vv) _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastSubMult eq vv)
castStepOpen _ _ _ _ _ _ v co (VCoerceSize eq vv) _ _ _ = OSNext (ECastR v (RCoSub co)) (SCastCoerceSize eq vv)
castStepOpen _ _ _ _ _ _ v co (VCastR _) _ _ _ = case v of
    ECastR v0 rco -> OSNext (ECastR v0 (RCoTrans rco (RCoSub co))) SCastNomR
castStepOpen sig rt g ws lr nc (ECon d _ ts _ _ _ _) co (VCon _) (TyCon l _ _ _) dco PrimitiveResult =
    rOpenDataNotPrim sig rt g (RCoSub co) d ts ws lr nc l (RCSub dco)
castStepOpen sig rt g ws lr nc (ECon d _ ts _ _ _ _) co (VCon _) (TyCon l _ _ _) dco (SoloResult _) =
    rOpenDataNotRigid sig rt g (RCoSub co) d ts ws lr nc l (RCSub dco) RNHSolo
castStepOpen sig rt g ws lr nc v co (VCon ready) (TyCon ld@(LookupAlg ld' alg) lc _ _) dco (LiftedResult kt) = case v of
    ECon d j ts ord xs kos es -> case openConWith sig rt g ws lr nc co d ts dco kt of
        JoinCon ts2 eqSp -> case alg of
            AlgInd -> case lookupVal sig ld' of
                Is (MkDecl ks cs) -> case lookupVal cs lc of
                    Is (MkCon slots) ->
                        let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                         in OSNext
                                (ECon d j ts2 ord (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                                (SPush ld lc ready dco eqSp)
            AlgCo -> case lookupVal sig ld' of
                Is (MkCoDecl ks cs) -> case lookupVal cs lc of
                    Is (MkCon slots) ->
                        let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                         in OSNext
                                (ECon d j ts2 ord (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                                (SPush ld lc ready dco eqSp)
        JoinConCast eqCast -> OSNext (ECastR (ECon d j ts ord xs kos es) (RCoSub co)) (SCastCon ready dco eqCast)

-- | Dispatch a representational cast of a constructor against a target type-constructor spine in @g@.
castRConTargetOpen ::
    forall ks cs decl2.
    (rigidDecl decl2 ~ True) =>
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (d2 :: Nat) (ts2 :: List Ty) ->
    LookupAlg sig d ks cs ->
    Lookup sig d2 decl2 ->
    RCoHas sig g rco (tConApp d ts) (tConApp d2 ts2) ->
    FieldsReady ELit ord es ->
    OpenStepProgress sig g (ECastR (ECon d j ts ord xs kos es) rco)
castRConTargetOpen sig rt g ws lr nc d j ts ord xs kos es rco d2 ts2 l@(LookupAlg l' alg) l2 drco ready = case lookupVal sig l2 of
    Is (MkDecl _ _) -> case rOpenDataEq sig rt g rco d ts d2 ts2 ws lr nc l (lookupAlgInd l2) drco of
        Refl ->
            OSNext
                (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon ready drco (tConSpineConApp d ts2))
    Is (MkCoDecl _ _) -> case rOpenDataEq sig rt g rco d ts d2 ts2 ws lr nc l (lookupAlgCo l2) drco of
        Refl ->
            OSNext
                (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon ready drco (tConSpineConApp d ts2))
    Is (MkNewDecl _ _) -> case tri d d2 of
        TriEq Refl -> case alg of
            AlgInd -> case lookupUnique l' l2 of {}
            AlgCo -> case lookupUnique l' l2 of {}
        TriLt lt -> OSDone (VCastR (CRVNew ready (NeqLt lt) drco (tConSpineConApp d2 ts2)))
        TriGt _ eqD le -> OSDone (VCastR (CRVNew ready (NeqGt (triGtToLt eqD le)) drco (tConSpineConApp d2 ts2)))

-- | Representational cast of a constructor in a coercion-free context.
castRConStepOpen ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (u2 :: Ty) ->
    LookupAlg sig d ks cs ->
    RCoHas sig g rco (tConApp d ts) u2 ->
    HasKind sig g u2 KType ->
    FieldsReady ELit ord es ->
    OpenStepProgress sig g (ECastR (ECon d j ts ord xs kos es) rco)
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco TMatchability l drco KMatchability _ =
    rOpenDataNotMatch sig rt g rco d ts ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco TMultiplicity l drco KMultiplicity _ =
    rOpenDataNotMult sig rt g rco d ts ws lr nc l drco
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ TMultOne _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ TMultMany _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TMultMul _ _) _ _ kt _ = case kt of {}
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco TSize l drco KSize _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHSize
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco TExtSize l drco KExtSize _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHExtSize
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ TSize0 _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TSizeUp _) _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TSizeMax _ _) _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TSizeFin _) _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ TSizeInfty _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TSizeLt _ _ _) _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TSizeLe _ _ _) _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TSizeSub _ _) _ _ kt _ = case kt of {}
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TDelayed _ _ _) l drco (KDelayed _ _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHDelayed
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TSizeArr _ _) l drco (KSizeArr _ _) _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHSizeArr
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (THidden _) _ drco (KHidden _ _) ready = OSDone (VCastR (CRVCast ready drco Refl))
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TFam _ _) _ drco (KFamily _ _) ready = OSDone (VCastR (CRVCast ready drco Refl))
castRConStepOpen sig rt g ws lr nc d j ts ord xs kos es rco (TCon d2) l drco (KCon l2) ready =
    castRConTargetOpen sig rt g ws lr nc d j ts ord xs kos es rco d2 [] l l2 drco ready
castRConStepOpen sig rt g ws lr nc d j ts ord xs kos es rco (TApp f a) l drco kt@(KApp kf _ _) ready =
    case openFunSpine f kf of
        OFSCon d2 ts2' Refl -> case applyTyArgsAppend (TCon d2) ts2' [a] of
            Refl -> case splitAppKind (TCon d2) (appendTys ts2' [a]) kt of
                SplitAppKind (KCon l2) _ ->
                    castRConTargetOpen sig rt g ws lr nc d j ts ord xs kos es rco d2 (appendTys ts2' [a]) l l2 drco ready
        OFSCast eqCast -> OSDone (VCastR (CRVCast ready drco (tConSpineAccCast f [] [a] eqCast)))
        OFSVar x ts2' Refl -> case applyTyArgsAppend (TVar x) ts2' [a] of
            Refl -> rOpenDataNotVarApp sig rt g rco d ts x (appendTys ts2' [a]) ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TArr _ _ _ a b) l drco (KArrPrim _ _ _) _ =
    rOpenDataNotArr sig rt g rco d ts a b ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TArr _ _ _ a b) l drco (KArrSolo _ _ _ _) _ =
    rOpenDataNotArr sig rt g rco d ts a b ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TArr _ _ _ a b) l drco (KArr _ _ _ _) _ =
    rOpenDataNotArr sig rt g rco d ts a b ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TAll _ _ k b) l drco (KAll _ _ _) _ =
    rOpenDataNotAll sig rt g rco d ts k b ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TExists _ k b) l drco (KExists _ _) _ =
    rOpenDataNotExists sig rt g rco d ts k b ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TPi _ _ _ a b) l drco (KPi _ _ _ _) _ =
    rOpenDataNotPi sig rt g rco d ts a b ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TCoArr t1 t2 b) l drco (KCoArr _ _ _) _ =
    rOpenDataNotCoArr sig rt g rco d ts t1 t2 b ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TCoArrR t1 t2 b) l drco (KCoArrR _ _ _) _ =
    rOpenDataNotCoArrR sig rt g rco d ts t1 t2 b ws lr nc l drco
castRConStepOpen sig rt g ws lr nc d _ ts _ _ _ _ rco (TVar x) l drco (KVarT _) _ =
    rOpenDataNotVarApp sig rt g rco d ts x [] ws lr nc l drco
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TCast _ _) _ _ (KCast shk _ _) _ = case shk of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TCApp _ _) _ drco (KCApp _ _ _) ready = OSDone (VCastR (CRVCast ready drco Refl))
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ kt _ = case kt of {}
castRConStepOpen _ _ _ _ _ _ _ _ _ _ _ _ _ _ (TTm _) _ _ kt _ = case kt of {}

-- | Representational cast of a value in a coercion-free context.
castRStepOpen ::
    forall t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) (rco :: RCo) ->
    Value sig g v ->
    HasType sig g v t1 ->
    RCoHas sig g rco t1 t2 ->
    RuntimeType sig g t2 ->
    OpenStepProgress sig g (ECastR v rco)
castRStepOpen _ _ _ _ _ _ _ _ VMatch _ _ _ = OSDone (VCastR CRVMatch)
castRStepOpen _ _ _ _ _ _ _ _ VMultOne _ _ _ = OSDone (VCastR CRVMultOne)
castRStepOpen _ _ _ _ _ _ _ _ VMultMany _ _ _ = OSDone (VCastR CRVMultMany)
castRStepOpen _ _ _ _ _ _ _ _ VMultMul _ _ _ = OSDone (VCastR CRVMultMul)
castRStepOpen _ _ _ _ _ _ _ _ VSize0 _ _ _ = OSDone (VCastR CRVSize0)
castRStepOpen _ _ _ _ _ _ _ _ VSizeUp _ _ _ = OSDone (VCastR CRVSizeUp)
castRStepOpen _ _ _ _ _ _ _ _ VSizeMax _ _ _ = OSDone (VCastR CRVSizeMax)
castRStepOpen _ _ _ _ _ _ _ _ VSizeFin _ _ _ = OSDone (VCastR CRVSizeFin)
castRStepOpen _ _ _ _ _ _ _ _ VSizeInfty _ _ _ = OSDone (VCastR CRVSizeInfty)
castRStepOpen _ _ _ _ _ _ _ _ VLit _ _ _ = OSDone (VCastR CRVLit)
castRStepOpen _ _ _ _ _ _ _ _ VSolo _ _ _ = OSDone (VCastR CRVSolo)
castRStepOpen _ _ _ _ _ _ _ _ VLam _ _ _ = OSDone (VCastR (CRVLam LVLam))
castRStepOpen _ _ _ _ _ _ _ _ VLamR _ _ _ = OSDone (VCastR (CRVLam LVLamR))
castRStepOpen _ _ _ _ _ _ _ _ VTLam _ _ _ = OSDone (VCastR (CRVLam LVTLam))
castRStepOpen _ _ _ _ _ _ _ _ VCoLam _ _ _ = OSDone (VCastR (CRVLam LVCoLam))
castRStepOpen _ _ _ _ _ _ _ _ VCoLamR _ _ _ = OSDone (VCastR (CRVLam LVCoLamR))
castRStepOpen _ _ _ _ _ _ _ _ VSizeOrdLam _ _ _ = OSDone (VCastR (CRVLam LVSizeOrdLam))
castRStepOpen _ _ _ _ _ _ _ _ VSizeSubLam _ _ _ = OSDone (VCastR (CRVLam LVSizeSubLam))
castRStepOpen _ _ _ _ _ _ _ _ VDelay _ _ _ = OSDone (VCastR CRVDelay)
castRStepOpen _ _ _ _ _ _ _ _ (VPack vp) _ _ _ = OSDone (VCastR (CRVPack vp))
castRStepOpen _ _ _ _ _ _ _ _ (VSubMult eq vv) _ _ _ = OSDone (VCastR (CRVSubMult eq vv))
castRStepOpen _ _ _ _ _ _ _ _ (VCoerceSize eq vv) _ _ _ = OSDone (VCastR (CRVCoerceSize eq vv))
castRStepOpen _ _ _ _ _ _ v r2 (VCastR _) _ _ _ = case v of
    ECastR v0 r1 -> OSNext (ECastR v0 (RCoTrans r1 r2)) SCastRTrans
castRStepOpen sig rt g ws lr nc (ECon d _ ts _ _ _ _) rco (VCon _) (TyCon l _ _ _) drco PrimitiveResult =
    rOpenDataNotPrim sig rt g rco d ts ws lr nc l drco
castRStepOpen sig rt g ws lr nc (ECon d _ ts _ _ _ _) rco (VCon _) (TyCon l _ _ _) drco (SoloResult _) =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHSolo
castRStepOpen sig rt g ws lr nc v rco (VCon ready) (TyCon l _ _ _) drco (LiftedResult kt) = case v of
    ECon d j ts ord xs kos es -> case rcoEnds sig g rco drco of
        Is2 _ u2 -> castRConStepOpen sig rt g ws lr nc d j ts ord xs kos es rco u2 l drco kt ready

-- | Check strict primitive fields of a constructor whose erasure is already an 'RValue'.
strictFieldRValueOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    FieldsReady RLit (slotOrder slots) (eraseTerms es) ->
    FieldProgress ELit (PrimFieldReduction sig g) (slotOrder slots) es
strictFieldRValueOpen _ _ _ _ _ _ [] [] SlotsNil ReadyEnd = AllReady ReadyEnd
strictFieldRValueOpen sig rt g ws lr nc (SEx k : slots) es (SlotsEx _ rest) ready = case k of
    KType -> case ready of
        ReadyErased _ r' -> skipErased EraseTy (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
        ReadyLazy l _ -> disjointFields EraseTy l
    KUnboxed _ -> case ready of
        ReadyErased _ r' -> skipErased EraseTy (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
        ReadyLazy l _ -> disjointFields EraseTy l
    KTy _ -> case ready of
        ReadyErased _ r' -> skipErased EraseTyK (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
        ReadyLazy l _ -> disjointFields EraseTyK l
    KFun _ _ _ -> case ready of
        ReadyErased _ r' -> skipErased EraseTyArr (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
        ReadyLazy l _ -> disjointFields EraseTyArr l
    KCoFun _ _ _ -> case ready of
        ReadyErased _ r' -> skipErased EraseTyArr (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
        ReadyLazy l _ -> disjointFields EraseTyArr l
strictFieldRValueOpen sig rt g ws lr nc (SEq _ : slots) es (SlotsEq _ rest) ready = case ready of
    ReadyErased _ r' -> skipErased EraseCo (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
    ReadyLazy l _ -> disjointFields EraseCo l
strictFieldRValueOpen sig rt g ws lr nc (SEqR _ : slots) es (SlotsEqR _ rest) ready = case ready of
    ReadyErased _ r' -> skipErased EraseCo (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
    ReadyLazy l _ -> disjointFields EraseCo l
strictFieldRValueOpen sig rt g ws lr nc (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd _ rest) ready = case ready of
    ReadyErased _ r' -> skipErased EraseCo (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
    ReadyLazy l _ -> disjointFields EraseCo l
strictFieldRValueOpen sig rt g ws lr nc (SField _ _ : slots) (e : es) (SlotsField _ rest) ready = case ready of
    ReadyLazy _ r' -> skipLazy e LazyTm (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
    ReadyErased er _ -> disjointFields er LazyTm
strictFieldRValueOpen sig rt g ws lr nc (SPrimField _ : slots) (e : es) (SlotsPrim de rest) ready = case ready of
    ReadyPrim r' -> case progressRValueOpen sig rt g ws lr nc e de RVLit of
        OSNext v st -> NextField (Is (v : es)) (FieldHere (FieldReduces st))
        OSDone value -> case primitiveObservationOpen sig rt g ws lr nc e value de of
            Observed (Is l) -> skipLiteral l e Refl (strictFieldRValueOpen sig rt g ws lr nc slots es rest r')
            Reduces (Is v) st -> NextField (Is (v : es)) (FieldHere st)
    ReadyLazy l _ -> case l of {}
    ReadyErased er _ -> case er of {}

{- | Every open expression in a coercion-free context whose erasure is an
'RValue' is either a typed 'Value' or takes a silent 'SimZeroW' step.
-}
progressRValueOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    RValue (eraseTerm e) ->
    OpenStepProgress sig g e
progressRValueOpen _ _ _ _ _ _ (EVar _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EMatch _) TyMatch _ = OSDone VMatch
progressRValueOpen _ _ _ _ _ _ EMultOne TyMultOne _ = OSDone VMultOne
progressRValueOpen _ _ _ _ _ _ EMultMany TyMultMany _ = OSDone VMultMany
progressRValueOpen _ _ _ _ _ _ (EMultMul _ _) TyMultMul{} _ = OSDone VMultMul
progressRValueOpen _ _ _ _ _ _ ESize0 TySize0 _ = OSDone VSize0
progressRValueOpen _ _ _ _ _ _ (ESizeUp _) TySizeUp{} _ = OSDone VSizeUp
progressRValueOpen _ _ _ _ _ _ (ESizeMax _ _) TySizeMax{} _ = OSDone VSizeMax
progressRValueOpen _ _ _ _ _ _ (ESizeFin _) TySizeFin{} _ = OSDone VSizeFin
progressRValueOpen _ _ _ _ _ _ ESizeInfty TySizeInfty _ = OSDone VSizeInfty
progressRValueOpen _ _ _ _ _ _ (ELit _) TyLit _ = OSDone VLit
progressRValueOpen _ _ _ _ _ _ (ESolo _) TySolo{} _ = OSDone VSolo
progressRValueOpen _ _ _ _ _ _ (ELam _ _ _ _) _ _ = OSDone VLam
progressRValueOpen _ _ _ _ _ _ (ELamR _ _ _ _ _) _ _ = OSDone VLamR
progressRValueOpen _ _ _ _ _ _ (ETLam _ _ _) _ _ = OSDone VTLam
progressRValueOpen _ _ _ _ _ _ (ECoLam _ _ _) _ _ = OSDone VCoLam
progressRValueOpen _ _ _ _ _ _ (ECoLamR _ _ _) _ _ = OSDone VCoLamR
progressRValueOpen _ _ _ _ _ _ (ESizeOrdLam _ _) _ _ = OSDone VSizeOrdLam
progressRValueOpen _ _ _ _ _ _ (ESizeSubLam _ _ _) _ _ = OSDone VSizeSubLam
progressRValueOpen _ _ _ _ _ _ (EDelay _ _ _ _) _ _ = OSDone VDelay
progressRValueOpen sig rt g ws lr nc (ECon d i ts ord xs kos es) (TyCon (LookupAlg ld alg) lc _ ok) (RVCon ready) =
    case alg of
        AlgInd -> case lookupVal sig ld of
            Is (MkDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) -> case strictFieldRValueOpen sig rt g ws lr nc slots es ok ready of
                    AllReady readyE -> OSDone (VCon readyE)
                    NextField (Is fs) st -> OSNext (ECon d i ts ord xs kos fs) (SConField st)
        AlgCo -> case lookupVal sig ld of
            Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) -> case strictFieldRValueOpen sig rt g ws lr nc slots es ok ready of
                    AllReady readyE -> OSDone (VCon readyE)
                    NextField (Is fs) st -> OSNext (ECon d i ts ord xs kos fs) (SConField st)
progressRValueOpen sig rt g ws lr nc (EPack schema w e) (TyPack _ _ de) rv =
    case progressRValueOpen sig rt g ws lr nc e de rv of
        OSNext e' st -> OSNext (EPack schema w e') (SPackCong st)
        OSDone v -> OSDone (VPack v)
progressRValueOpen sig rt g ws lr nc (ECast e co) (TyCast de dco kt) rv =
    case castView e of
        NotCast eq -> case progressRValueOpen sig rt g ws lr nc e de rv of
            OSNext e' st -> OSNext (ECast e' co) (SCastCong eq st)
            OSDone v -> castStepOpen sig rt g ws lr nc e co v de dco (LiftedResult kt)
        IsNomCast v c1 -> OSNext (ECast v (CoTrans c1 co)) SCastTrans
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressRValueOpen sig rt g ws lr nc (ECast e co) (TyCastPrim de dco) rv =
    case castView e of
        NotCast eq -> case progressRValueOpen sig rt g ws lr nc e de rv of
            OSNext e' st -> OSNext (ECast e' co) (SCastCong eq st)
            OSDone v -> castStepOpen sig rt g ws lr nc e co v de dco PrimitiveResult
        IsNomCast v c1 -> OSNext (ECast v (CoTrans c1 co)) SCastTrans
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressRValueOpen sig rt g ws lr nc (ECast e co) (TyCastSolo de dco ka) rv =
    case castView e of
        NotCast eq -> case progressRValueOpen sig rt g ws lr nc e de rv of
            OSNext e' st -> OSNext (ECast e' co) (SCastCong eq st)
            OSDone v -> castStepOpen sig rt g ws lr nc e co v de dco (SoloResult ka)
        IsNomCast v c1 -> OSNext (ECast v (CoTrans c1 co)) SCastTrans
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressRValueOpen sig rt g ws lr nc (ECastR e rco) (TyCastR de drco kt) rv =
    case castView e of
        NotCast eq -> case progressRValueOpen sig rt g ws lr nc e de rv of
            OSNext e' st -> OSNext (ECastR e' rco) (SCastRCong eq st)
            OSDone v -> castRStepOpen sig rt g ws lr nc e rco v de drco (LiftedResult kt)
        IsNomCast v c1 -> OSNext (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressRValueOpen sig rt g ws lr nc (ECastR e rco) (TyCastRPrim de drco) rv =
    case castView e of
        NotCast eq -> case progressRValueOpen sig rt g ws lr nc e de rv of
            OSNext e' st -> OSNext (ECastR e' rco) (SCastRCong eq st)
            OSDone v -> castRStepOpen sig rt g ws lr nc e rco v de drco PrimitiveResult
        IsNomCast v c1 -> OSNext (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressRValueOpen sig rt g ws lr nc (ECastR e rco) (TyCastRSolo de drco ka) rv =
    case castView e of
        NotCast eq -> case progressRValueOpen sig rt g ws lr nc e de rv of
            OSNext e' st -> OSNext (ECastR e' rco) (SCastRCong eq st)
            OSDone v -> castRStepOpen sig rt g ws lr nc e rco v de drco (SoloResult ka)
        IsNomCast v c1 -> OSNext (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressRValueOpen sig rt g ws lr nc (ESubMult e sc) (TySubMult de _) rv = case sc of
    SMCoRefl _ -> OSNext e SSubMultRefl
    SMCoTrans c1 c2 -> OSNext (ESubMult (ESubMult e c1) c2) SSubMultTrans
    SMCoOne _ _ _ _ _ -> case progressRValueOpen sig rt g ws lr nc e de rv of
        OSNext e' st -> OSNext (ESubMult e' sc) (SSubMultCong Refl st)
        OSDone v -> OSDone (VSubMult Refl v)
    SMCoArr _ _ _ _ _ -> case progressRValueOpen sig rt g ws lr nc e de rv of
        OSNext e' st -> OSNext (ESubMult e' sc) (SSubMultCong Refl st)
        OSDone v -> OSDone (VSubMult Refl v)
    SMCoAll _ _ _ _ -> case progressRValueOpen sig rt g ws lr nc e de rv of
        OSNext e' st -> OSNext (ESubMult e' sc) (SSubMultCong Refl st)
        OSDone v -> OSDone (VSubMult Refl v)
    SMCoPi _ _ _ _ _ -> case progressRValueOpen sig rt g ws lr nc e de rv of
        OSNext e' st -> OSNext (ESubMult e' sc) (SSubMultCong Refl st)
        OSDone v -> OSDone (VSubMult Refl v)
progressRValueOpen sig rt g ws lr nc (ECoerceSize e sc) (TyCoerceSize de dsc) rv = case sc of
    SSubVar _ -> case dsc of SSubVarEv l -> noSizeSubLookup g nc l
    SubRefl _ -> OSNext e SCoerceSizeRefl
    SubTrans s1 s2 -> OSNext (ECoerceSize (ECoerceSize e s1) s2) SCoerceSizeTrans
    SubCast sc0 co -> OSNext (ECast (ECoerceSize (ECast e (CoSym (CoSizeSubL co))) sc0) (CoSizeSubR co)) SCoerceSizeCast
    SubFun _ _ _ _ _ -> case progressRValueOpen sig rt g ws lr nc e de rv of
        OSNext e' st -> OSNext (ECoerceSize e' sc) (SCoerceSizeCong Refl st)
        OSDone v -> OSDone (VCoerceSize Refl v)
    SubDelay _ _ _ _ _ _ _ -> case progressRValueOpen sig rt g ws lr nc e de rv of
        OSNext e' st -> OSNext (ECoerceSize e' sc) (SCoerceSizeCong Refl st)
        OSDone v -> OSDone (VCoerceSize Refl v)
progressRValueOpen sig rt g ws lr nc (EPrivateField schema@(TExists h k b) orig cur) (TyPrivateField trk _ _ dq _) rv =
    case progressRValueOpen sig rt g ws lr nc cur dq rv of
        OSNext q' st -> OSNext (EPrivateField schema orig q') (SSuspendScrut st)
        OSDone v -> case observePackageOpen sig rt g ws lr nc h k b cur v dq of
            VisiblePackageOpen (BareWitness fieldValue) -> case cur of
                EPack _ w field -> OSNext (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur)) (SSuspendPack trk fieldValue)
            VisiblePackageOpen (CastWitness fieldValue tags) -> case cur of
                ECastR (EPack source w field) gamma -> case dq of
                    TyCastR TyPack{} _ _ -> case source of
                        TExists f k1 b1 -> case pushedParts f k1 b1 k b w field gamma of
                            Is2 w2 e2 -> OSNext (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur)) (SSuspendCast trk fieldValue tags)
progressRValueOpen sig _ g _ _ _ (EObservedField schema@(TExists _ k2 b2) p end) (TyObservedField obs _ _ tr) _ =
    case tr of
        StarStep st _ -> case stepTarget sig g p st of Is q -> OSNext (EObservedField schema q end) (SObservedFieldScrut st)
        StarRefl -> case obs of
            BareWitness v -> case p of EPack _ _ e -> OSNext e (SObservedFieldPack v)
            CastWitness v tags -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 _ e2 -> OSNext e2 (SObservedFieldCast v tags)
progressRValueOpen _ _ _ _ _ _ (EApp _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ETApp _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ECoApp _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ECoAppR _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ESizeOrdApp _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ESizeSubApp _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EForce _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EUnpack _ _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EUnpackPack _ _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EUnpackCase _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EUnpackNested _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EObservedCase _ _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ECase _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ECaseR _ _ _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EIntAdd _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ECaseLit _ _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ECaseMatch _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ECaseSolo _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ELet _ _ _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EFix _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (EAbsurd _ _) _ rv = case rv of {}
progressRValueOpen _ _ _ _ _ _ (ETy _) d _ = case d of {}

-- | Apply a function value in a coercion-free context.
appStepOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (f :: Expr) (e :: Expr) ->
    FunctionHead t ->
    Value sig g f ->
    HasType sig g f t ->
    OpenStepProgress sig g (EApp f e)
appStepOpen _ _ _ _ _ _ (ELam _ _ _ body) e _ VLam _ = OSNext (substE Zero (termRepl e) body) SBeta
appStepOpen _ _ _ _ _ _ (ELamR _ _ _ _ body) e _ VLamR _ = OSNext (substE Zero (termRepl e) body) SBetaR
appStepOpen _ _ _ _ _ _ _ _ target VTLam TyTLam{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VCoLam TyCoLam{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VCoLamR TyCoLamR{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target (VPack _) TyPack{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VMatch TyMatch = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VMultOne TyMultOne = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VMultMany TyMultMany = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VMultMul TyMultMul{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VSize0 TySize0 = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VSizeUp TySizeUp{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VSizeMax TySizeMax{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VSizeFin TySizeFin{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VSizeInfty TySizeInfty = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VSizeOrdLam TySizeOrdLam{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VSizeSubLam TySizeSubLam{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VDelay TyDelay{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VLit TyLit = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target VSolo TySolo{} = case target of {}
appStepOpen _ _ _ _ _ _ (ESubMult v sc) e target (VSubMult eq vv) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMAll{} -> case target of {}
    SMOne{} -> case sc of SMCoOne _ _ _ _ _ -> OSNext (EApp v e) (SSubMultAppOne vv)
    SMArr{} -> case sc of SMCoArr _ _ _ sc1 sc2 -> OSNext (ESubMult (EApp v (ESubMult e sc1)) sc2) (SSubMultAppArr vv)
    SMPi{} -> case sc of SMCoPi _ _ _ _ sc2 -> OSNext (ESubMult (EApp v e) (substSubMultCo Zero (termRepl e) sc2)) (SSubMultAppPi vv)
appStepOpen _ _ g _ _ nc (ECoerceSize v sc) e target (VCoerceSize eq vv) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubDelay{} -> case target of {}
    SSubFun{} -> case sc of SubFun _ _ _ s1 s2 -> OSNext (ECoerceSize (EApp v (ECoerceSize e s1)) s2) (SCoerceSizeAppFun vv)
appStepOpen _ _ _ _ _ _ (ECon d _ ts _ _ _ _) _ target (VCon _) TyCon{} = case target of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
appStepOpen _ _ _ _ _ _ _ _ target (VCastR _) TyCastRPrim{} = case target of {}
appStepOpen _ _ _ _ _ _ _ _ target (VCastR _) TyCastRSolo{} = case target of {}
appStepOpen sig rt g ws lr nc (ECastR v rco) e target (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVLam -> OSNext (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) SPushRApp
    CRVLam LVLamR -> OSNext (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) SPushRAppR
    CRVLam LVTLam -> case dv of
        TyTLam{} -> case rcoEnds sig g rco drco of
            Is2 (TAll _ _ k b1) t2 -> case target of
                OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rOpenArrNotAll sig rt g (RCoSym rco) a b k b1 ws lr nc (RCSym drco)
                RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenAllNotPi sig rt g rco k b1 a b ws lr nc drco
    CRVLam LVCoLam -> case dv of
        TyCoLam{} -> case rcoEnds sig g rco drco of
            Is2 (TCoArr x y b1) t2 -> case target of
                OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rOpenArrNotCoArr sig rt g (RCoSym rco) a b x y b1 ws lr nc (RCSym drco)
                RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenPiNotCoArr sig rt g (RCoSym rco) a b x y b1 ws lr nc (RCSym drco)
    CRVLam LVCoLamR -> case dv of
        TyCoLamR{} -> case rcoEnds sig g rco drco of
            Is2 (TCoArrR x y b1) t2 -> case target of
                OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rOpenArrNotCoArrR sig rt g (RCoSym rco) a b x y b1 ws lr nc (RCSym drco)
                RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenPiNotCoArrR sig rt g (RCoSym rco) a b x y b1 ws lr nc (RCSym drco)
    CRVLam LVSizeOrdLam -> case dv of
        TySizeOrdLam{} -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHPi Refl
    CRVLam LVSizeSubLam -> case dv of
        TySizeSubLam{} -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHPi Refl
    CRVSize0 -> case dv of
        TySize0 -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHPi Refl
    CRVSizeUp -> case dv of
        TySizeUp{} -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHPi Refl
    CRVSizeMax -> case dv of
        TySizeMax{} -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHPi Refl
    CRVSizeFin -> case dv of
        TySizeFin{} -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHPi Refl
    CRVSizeInfty -> case dv of
        TySizeInfty -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHPi Refl
    CRVDelay -> case dv of
        TyDelay{} -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHPi Refl
    CRVMatch -> case dv of
        TyMatch -> case target of
            OrdinaryArrow -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMArr
            RetainedArrow -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMPi
    CRVMultOne -> case dv of
        TyMultOne -> case target of
            OrdinaryArrow -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuArr
            RetainedArrow -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuPi
    CRVMultMany -> case dv of
        TyMultMany -> case target of
            OrdinaryArrow -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuArr
            RetainedArrow -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuPi
    CRVMultMul -> case dv of
        TyMultMul{} -> case target of
            OrdinaryArrow -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuArr
            RetainedArrow -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuPi
    CRVLit -> case dv of
        TyLit -> case target of
            OrdinaryArrow -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPArr
            RetainedArrow -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPPi
    CRVSolo -> case dv of
        TySolo{} -> case target of
            OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHArr Refl
            RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHPi Refl
    CRVPack _ -> case dv of
        TyPack{} -> case target of
            OrdinaryArrow -> rOpenExistsNotArr sig rt g rco ws lr nc drco
            RetainedArrow -> rOpenExistsNotPi sig rt g rco ws lr nc drco
    CRVSubMult eq vv -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> OSNext (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMOne vv)
            SMArr{} -> OSNext (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMArr vv)
            SMPi{} -> OSNext (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMPi vv)
            SMAll{} -> case rcoEnds sig g rco drco of
                Is2 (TAll _ _ k b1) t2 -> case target of
                    OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rOpenArrNotAll sig rt g (RCoSym rco) a b k b1 ws lr nc (RCSym drco)
                    RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenAllNotPi sig rt g rco k b1 a b ws lr nc drco
    CRVCoerceSize eq vv -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l -> noSizeSubLookup g nc l
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> OSNext (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppCS vv)
            SSubDelay{} -> case target of
                OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHArr Refl
                RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHPi Refl
    CRVNew _ _ _ _ -> case v of
        ECon d _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> case rcoEnds sig g rco drco of
                Is2 _ t2 -> case target of
                    OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rOpenDataNotArr sig rt g rco d ts a b ws lr nc l drco
                    RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenDataNotPi sig rt g rco d ts a b ws lr nc l drco
    CRVCast _ _ _ -> case v of
        ECon d _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> case rcoEnds sig g rco drco of
                Is2 _ t2 -> case target of
                    OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rOpenDataNotArr sig rt g rco d ts a b ws lr nc l drco
                    RetainedArrow -> case t2 of TPi _ _ _ a b -> rOpenDataNotPi sig rt g rco d ts a b ws lr nc l drco

-- | Type application of a value in a coercion-free context.
tappStepOpen ::
    forall tm mf k b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (e :: Expr) (t :: Ty) ->
    Value sig g e ->
    HasType sig g e (TAll tm mf k b) ->
    OpenStepProgress sig g (ETApp e t)
tappStepOpen _ _ _ _ _ _ e t VTLam _ = case e of
    ETLam _ _ body -> OSNext (substE Zero (typeRepl t) body) STBeta
tappStepOpen _ _ _ _ _ _ _ _ VLam d = case d of {}
tappStepOpen sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadOpen sig g tm vis mp a body d of {}
tappStepOpen _ _ _ _ _ _ _ _ VCoLam d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VCoLamR d = case d of {}
tappStepOpen _ _ _ _ _ _ (ECon d _ ts _ _ _ _) _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
tappStepOpen _ _ _ _ _ _ _ _ (VPack _) d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VMatch d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VMultOne d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VMultMany d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VMultMul d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VSize0 d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VDelay d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VLit d = case d of {}
tappStepOpen _ _ _ _ _ _ _ _ VSolo d = case d of {}
tappStepOpen _ _ _ _ _ _ (ESubMult v sc) t (VSubMult eq vv) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMAll{} -> case sc of SMCoAll _ _ _ sc2 -> OSNext (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc2)) (SSubMultTApp vv)
tappStepOpen _ _ g _ _ nc _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
tappStepOpen sig rt g ws lr nc (ECastR v rco) t (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVTLam -> case dv of
        TyTLam wk _ _ -> case v of
            ETLam _ (KUnboxed _) _ -> case wk of {}
            ETLam _ KType _ -> case rOpenAllSameKind sig rt g rco ws lr nc drco of
                SKType -> OSNext (ECastR (ETApp v t) (RCoInst rco t)) (SPushRTApp drco)
            ETLam _ (KTy _) _ -> case rOpenAllSameKind sig rt g rco ws lr nc drco of
                SKTy -> OSNext (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t)) (SPushRTAppK drco)
            ETLam _ (KFun _ _ _) _ -> case rOpenAllSameKind sig rt g rco ws lr nc drco of
                SKFun -> OSNext (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArr SHKFun drco)
            ETLam _ (KCoFun _ _ _) _ -> case rOpenAllSameKind sig rt g rco ws lr nc drco of
                SKCoFun -> OSNext (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArr SHKCoFun drco)
    CRVLam LVLam -> case dv of
        TyLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case arrParts (Is u1) of
                ArrParts _ _ a1 b1 -> case allParts (Is u2) of
                    AllParts _ k2 b2 -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr nc drco
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case rcoEnds sig g rco drco of
            Is2 u1 (TAll _ _ k2 b2) -> case retainedLambdaHeadOpen sig g tm vis mp a body dv of
                OrdinaryArrow -> case u1 of TArr _ _ _ a1 b1 -> rOpenArrNotAll sig rt g rco a1 b1 k2 b2 ws lr nc drco
                RetainedArrow -> case u1 of TPi _ _ _ a1 b1 -> rOpenAllNotPi sig rt g (RCoSym rco) k2 b2 a1 b1 ws lr nc (RCSym drco)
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
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHAll Refl
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMAll
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuAll
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuAll
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuAll
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPAll
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHAll Refl
    CRVPack _ -> case dv of TyPack{} -> rOpenExistsNotAll sig rt g rco ws lr nc drco
    CRVSubMult eq vv -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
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
            SMAll _ wk _ _ _ -> case v of
                ESubMult _ (SMCoAll _ _ (KUnboxed _) _) -> case wk of {}
                ESubMult _ (SMCoAll _ _ KType _) -> case rOpenAllSameKind sig rt g rco ws lr nc drco of
                    SKType -> OSNext (ECastR (ETApp v t) (RCoInst rco t)) (SPushRTAppSM vv drco)
                ESubMult _ (SMCoAll _ _ (KTy _) _) -> case rOpenAllSameKind sig rt g rco ws lr nc drco of
                    SKTy -> OSNext (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t)) (SPushRTAppKSM vv drco)
                ESubMult _ (SMCoAll _ _ (KFun _ _ _) _) -> case rOpenAllSameKind sig rt g rco ws lr nc drco of
                    SKFun -> OSNext (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArrSM vv SHKFun drco)
                ESubMult _ (SMCoAll _ _ (KCoFun _ _ _) _) -> case rOpenAllSameKind sig rt g rco ws lr nc drco of
                    SKCoFun -> OSNext (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArrSM vv SHKCoFun drco)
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

-- | Nominal coercion application of a value in a coercion-free context.
coappStepOpen ::
    forall t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (f :: Expr) (co :: Co) ->
    Value sig g f ->
    HasType sig g f (TCoArr t1 t2 b) ->
    OpenStepProgress sig g (ECoApp f co)
coappStepOpen _ _ _ _ _ _ f co VCoLam _ = case f of
    ECoLam _ _ body -> OSNext (substE Zero (coerRepl co) body) SCoBeta
coappStepOpen _ _ _ _ _ _ _ _ VLam d = case d of {}
coappStepOpen sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadOpen sig g tm vis mp a body d of {}
coappStepOpen _ _ _ _ _ _ _ _ VTLam d = case d of {}
coappStepOpen _ _ _ _ _ _ (ECon d _ ts _ _ _ _) _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
coappStepOpen _ _ _ _ _ _ _ _ (VPack _) d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VMatch d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VMultOne d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VMultMany d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VMultMul d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VLit d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VSolo d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VCoLamR d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VSize0 d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ VDelay d = case d of {}
coappStepOpen _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
coappStepOpen _ _ g _ _ nc _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
coappStepOpen sig rt g ws lr nc (ECastR v rco) co (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVCoLam ->
        OSNext (ECastR (ECoApp v (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co)) SPushRCoApp
    CRVLam LVLam -> case dv of
        TyLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case arrParts (Is u1) of
                ArrParts _ _ a1 b1 -> case coArrParts (Is u2) of
                    CoArrParts v1 v2 b2 -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case rcoEnds sig g rco drco of
            Is2 u1 (TCoArr v1 v2 b2) -> case retainedLambdaHeadOpen sig g tm vis mp a body dv of
                OrdinaryArrow -> case u1 of TArr _ _ _ a1 b1 -> rOpenArrNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
                RetainedArrow -> case u1 of TPi _ _ _ a1 b1 -> rOpenPiNotCoArr sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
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
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHCoArr Refl
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMCoArr
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArr
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArr
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArr
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPCoArr
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHCoArr Refl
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

-- | Representational coercion application of a value in a coercion-free context.
rcoappStepOpen ::
    forall t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (f :: Expr) (co :: RCo) ->
    Value sig g f ->
    HasType sig g f (TCoArrR t1 t2 b) ->
    OpenStepProgress sig g (ECoAppR f co)
rcoappStepOpen _ _ _ _ _ _ f co VCoLamR _ = case f of
    ECoLamR _ _ body -> OSNext (substE Zero (repRepl co) body) SCoBetaR
rcoappStepOpen _ _ _ _ _ _ _ _ VLam d = case d of {}
rcoappStepOpen sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadOpen sig g tm vis mp a body d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VTLam d = case d of {}
rcoappStepOpen _ _ _ _ _ _ (ECon d _ ts _ _ _ _) _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
rcoappStepOpen _ _ _ _ _ _ _ _ (VPack _) d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VMatch d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VMultOne d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VMultMany d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VMultMul d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VLit d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VSolo d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VCoLam d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VSize0 d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ VDelay d = case d of {}
rcoappStepOpen _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
rcoappStepOpen _ _ g _ _ nc _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
rcoappStepOpen sig rt g ws lr nc (ECastR v rco) co (VCastR crv) (TyCastR dv drco _) = case crv of
    CRVLam LVCoLamR ->
        OSNext (ECastR (ECoAppR v (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co)) SPushRCoAppR
    CRVLam LVLam -> case dv of
        TyLam{} -> case rcoEnds sig g rco drco of
            Is2 u1 u2 -> case arrParts (Is u1) of
                ArrParts _ _ a1 b1 -> case rcoArrParts (Is u2) of
                    RCoArrParts v1 v2 b2 -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case rcoEnds sig g rco drco of
            Is2 u1 (TCoArrR v1 v2 b2) -> case retainedLambdaHeadOpen sig g tm vis mp a body dv of
                OrdinaryArrow -> case u1 of TArr _ _ _ a1 b1 -> rOpenArrNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
                RetainedArrow -> case u1 of TPi _ _ _ a1 b1 -> rOpenPiNotCoArrR sig rt g rco a1 b1 v1 v2 b2 ws lr nc drco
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
    CRVDelay -> case dv of TyDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHCoArrR Refl
    CRVMatch -> case dv of TyMatch -> rOpenMatchNotHead sig rt g rco ws lr nc drco NMCoArrR
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArrR
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArrR
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc drco NMuCoArrR
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc drco NPCoArrR
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHCoArrR Refl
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

-- | Matchability case step on a value in a coercion-free context.
matchStepOpen ::
    forall r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (e :: Expr) (m :: Expr) (u :: Expr) ->
    Value sig g e ->
    HasType sig g e TMatchability ->
    OpenStepProgress sig g (ECaseMatch e r m u)
matchStepOpen _ _ _ _ _ _ (EMatch Matchable) m _ VMatch TyMatch = OSNext m SCaseMatchM
matchStepOpen _ _ _ _ _ _ (EMatch Unmatchable) _ u VMatch TyMatch = OSNext u SCaseMatchU
matchStepOpen _ _ _ _ _ _ _ _ _ VMultOne d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VMultMany d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VMultMul d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VLit d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VSolo d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VLam d = case d of {}
matchStepOpen sig _ g _ _ _ (ELamR tm vis mp a body) _ _ VLamR d = case retainedLambdaHeadOpen sig g tm vis mp a body d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VTLam d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VCoLam d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VCoLamR d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VSize0 d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ VDelay d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ (VPack _) d = case d of {}
matchStepOpen _ _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
matchStepOpen _ _ g _ _ nc _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
matchStepOpen _ _ _ _ _ _ (ECon d _ ts _ _ _ _) _ _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
matchStepOpen sig rt g ws lr nc (ECastR v rco) m u (VCastR crv) (TyCastR dv d _) = case crv of
    CRVLit -> case dv of TyLit -> rOpenPrimNotHead sig rt g rco ws lr nc d NPMatchability
    CRVSolo -> case dv of TySolo{} -> rOpenRigidDisjoint sig rt g rco ws lr nc d RNHSolo RNHMatch Refl
    CRVMatch -> case v of
        EMatch Matchable -> OSNext m SCaseMatchCastM
        EMatch Unmatchable -> OSNext u SCaseMatchCastU
    CRVMultOne -> case dv of TyMultOne -> rOpenMultNotHead sig rt g rco ws lr nc d NMuMatchability
    CRVMultMany -> case dv of TyMultMany -> rOpenMultNotHead sig rt g rco ws lr nc d NMuMatchability
    CRVMultMul -> case dv of TyMultMul{} -> rOpenMultNotHead sig rt g rco ws lr nc d NMuMatchability
    CRVLam LVLam -> case dv of TyLam{} -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadOpen sig g tm vis mp a body dv of
            OrdinaryArrow -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMArr
            RetainedArrow -> rOpenMatchNotHead sig rt g (RCoSym rco) ws lr nc (RCSym d) NMPi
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

-- | A typed Int operand exposes its literal or takes a strict step.
data OpenIntOperand sig g e where
    IntReady :: Is (n :: Signed) -> OpenIntOperand sig g (ELit (LInt n))
    IntMoves :: Is e' -> PrimFieldReduction sig g e e' -> OpenIntOperand sig g e

-- | Observe an Int operand in a coercion-free context.
observeIntOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig -> LeastRoles sig rt -> NoCoer g ->
    foreach (e :: Expr) ->
    Value sig g e -> HasType sig g e (TPrim PInt) -> OpenIntOperand sig g e
observeIntOpen sig rt g ws lr nc e v d = case primitiveObservationOpen sig rt g ws lr nc e v d of
    Reduces e' st -> IntMoves e' st
    Observed (Is l) -> case d of
        TyLit -> case l of LInt n -> IntReady (Is n)

-- | Literal case step on a value in a coercion-free context.
literalStepOpen ::
    forall r p.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (e :: Expr) (keys :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    Value sig g e ->
    HasType sig g e (TPrim p) ->
    OpenStepProgress sig g (ECaseLit e r keys arms def)
literalStepOpen sig rt g ws lr nc e keys arms def v de = case primitiveObservationOpen sig rt g ws lr nc e v de of
    Observed (Is l) -> OSNext (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)) SLitCase
    Reduces _ (FieldReduces st) -> valueNoStep v st
    Reduces (Is (ELit l)) (FieldDropsCast drco) -> OSNext (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)) (SLitCaseCast drco)

-- | A representational-cast value cannot have an algebraic datatype type in a coercion-free context.
castRNotDataOpen ::
    forall (e :: Expr) ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) (rco :: RCo) (u1 :: Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (tConApp d2 ts2) ->
    LookupAlg sig d2 ks cs ->
    OpenStepProgress sig g e
castRNotDataOpen sig rt g ws lr nc v rco u1 d2 ts2 crv dv drco l = case crv of
    CRVLam LVLam -> case dv of
        TyLam{} -> case u1 of TArr _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr nc l (RCSym drco)
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHeadOpen sig g tm vis mp a body dv of
            OrdinaryArrow -> case u1 of TArr _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr nc l (RCSym drco)
            RetainedArrow -> case u1 of TPi _ _ _ a1 b1 -> rOpenDataNotPi sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr nc l (RCSym drco)
    CRVLam LVTLam -> case dv of
        TyTLam{} -> case u1 of TAll _ _ k1 b1 -> rOpenDataNotAll sig rt g (RCoSym rco) d2 ts2 k1 b1 ws lr nc l (RCSym drco)
    CRVLam LVCoLam -> case dv of
        TyCoLam{} -> case u1 of TCoArr t1' t2' b1 -> rOpenDataNotCoArr sig rt g (RCoSym rco) d2 ts2 t1' t2' b1 ws lr nc l (RCSym drco)
    CRVLam LVCoLamR -> case dv of
        TyCoLamR{} -> case u1 of TCoArrR t1' t2' b1 -> rOpenDataNotCoArrR sig rt g (RCoSym rco) d2 ts2 t1' t2' b1 ws lr nc l (RCSym drco)
    CRVLam LVSizeOrdLam -> case dv of TySizeOrdLam{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHSizeArr
    CRVLam LVSizeSubLam -> case dv of TySizeSubLam{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHSizeArr
    CRVSize0 -> case dv of TySize0 -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHSize
    CRVSizeUp -> case dv of TySizeUp{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHSize
    CRVSizeMax -> case dv of TySizeMax{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHSize
    CRVSizeFin -> case dv of TySizeFin{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHExtSize
    CRVSizeInfty -> case dv of TySizeInfty -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHExtSize
    CRVDelay -> case dv of TyDelay{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHDelayed
    CRVMatch -> case dv of TyMatch -> rOpenDataNotMatch sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco)
    CRVMultOne -> case dv of TyMultOne -> rOpenDataNotMult sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco)
    CRVMultMany -> case dv of TyMultMany -> rOpenDataNotMult sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco)
    CRVMultMul -> case dv of TyMultMul{} -> rOpenDataNotMult sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco)
    CRVLit -> case dv of TyLit -> rOpenDataNotPrim sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco)
    CRVSolo -> case dv of TySolo{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHSolo
    CRVPack _ -> case dv of
        TyPack{} -> case u1 of TExists _ k b -> rOpenDataNotExists sig rt g (RCoSym rco) d2 ts2 k b ws lr nc l (RCSym drco)
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> case u1 of TArr _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr nc l (RCSym drco)
            SMArr{} -> case u1 of TArr _ _ _ a1 b1 -> rOpenDataNotArr sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr nc l (RCSym drco)
            SMAll{} -> case u1 of TAll _ _ k1 b1 -> rOpenDataNotAll sig rt g (RCoSym rco) d2 ts2 k1 b1 ws lr nc l (RCSym drco)
            SMPi{} -> case u1 of TPi _ _ _ a1 b1 -> rOpenDataNotPi sig rt g (RCoSym rco) d2 ts2 a1 b1 ws lr nc l (RCSym drco)
    CRVCoerceSize eq _ -> case dv of
        TyCoerceSize _ dsc -> case dsc of
            SSubVarEv l0 -> noSizeSubLookup g nc l0
            SSubRefl _ -> case eq of {}
            SSubTrans _ _ -> case eq of {}
            SSubCast{} -> case eq of {}
            SSubFun{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHArr
            SSubDelay{} -> rOpenDataNotRigid sig rt g (RCoSym rco) d2 ts2 ws lr nc l (RCSym drco) RNHDelayed
    CRVNew _ neq drco1 eq1 -> case rcoUnique drco1 drco of
        Eq2 Refl Refl -> case dv of
            TyCon l0@(LookupAlg l0' _) _ ka0 _ -> case conPartsKArgs l0' (Is u1) ka0 of
                Is2 d0 ts0 -> case tConSpineConApp d2 ts2 of
                    Refl -> case eq1 of
                        Refl -> case rOpenDataEq sig rt g rco d0 ts0 d2 ts2 ws lr nc l0 l drco of
                            Refl -> neqIrrefl neq
    CRVCast _ drco1 eq1 -> case rcoUnique drco1 drco of
        Eq2 Refl Refl -> case tConSpineConApp d2 ts2 of
            Refl -> case eq1 of {}

-- | Ordinary match step on a value in a coercion-free context.
caseStepOpen ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (q :: Ty) (d :: Nat) (ts :: List Ty) (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    Value sig g e ->
    HasType sig g e (tConApp d ts) ->
    LookupAlg sig d ks cs ->
    AltsOk sig g q alts cs ts r ->
    OpenStepProgress sig g (ECase q e r alts)
caseStepOpen _ _ _ _ _ _ _ d ts e _ alts (VCon ready) (TyCon l' lc _ _) l ok = case e of
    ECon d' _ ts' ord xs kos es -> case tConSpineConApp d ts of
        Refl -> case tConSpineConApp d' ts' of
            Refl -> case lookupAlgUnique l l' of
                AlgEq Refl Refl -> case pickAlt alts ok lc of
                    Picked alt la -> OSNext (applyOrd ord alt xs kos es) (SCase ready la)
caseStepOpen sig rt g ws lr nc _ d ts e _ _ (VCastR crv) (TyCastR dv drco _) l _ = case e of
    ECastR v rco -> case rcoEnds sig g rco drco of
        Is2 u1 _ -> castRNotDataOpen sig rt g ws lr nc v rco u1 d ts crv dv drco l
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ (VPack _) TyPack{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VMatch TyMatch _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VMultOne TyMultOne _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VMultMany TyMultMany _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VMultMul TyMultMul{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VLit TyLit _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VSolo TySolo{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d ts)
    SMArr{} -> absurdConSpine (tConSpineConApp d ts)
    SMAll{} -> absurdConSpine (tConSpineConApp d ts)
    SMPi{} -> absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ (VCastR _) TyCastRPrim{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ (VCastR _) TyCastRSolo{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VLam TyLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen sig _ g _ _ _ _ d ts (ELamR tm vis mp a body) _ _ VLamR dt _ _ = case retainedLambdaHeadOpen sig g tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VTLam TyTLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VCoLam TyCoLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VCoLamR TyCoLamR{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VSize0 TySize0 _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VSizeUp TySizeUp{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VSizeMax TySizeMax{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VSizeFin TySizeFin{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VSizeInfty TySizeInfty _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VSizeOrdLam TySizeOrdLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VSizeSubLam TySizeSubLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ _ _ _ _ _ d ts _ _ _ VDelay TyDelay{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStepOpen _ _ g _ _ nc _ d ts _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ _ = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubFun{} -> absurdConSpine (tConSpineConApp d ts)
    SSubDelay{} -> absurdConSpine (tConSpineConApp d ts)

-- | Retained match step on a value in a coercion-free context.
caseRStepOpen ::
    forall ks cs j0.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (q :: Ty) (d :: Nat) (ts :: List Ty) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    Value sig g e ->
    HasType sig g e (tConApp d ts) ->
    LookupAlg sig d ks cs ->
    AltsROk sig g q alts cs ts i d j0 r ->
    OpenStepProgress sig g (ECaseR q i e co r alts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ e co _ alts (VCon ready) dty l ok = case e of
    ECon d' _ ts' ord [] [] es -> case dty of
        TyCon l' lc _ _ -> case tConSpineConApp d ts of
            Refl -> case tConSpineConApp d' ts' of
                Refl -> case lookupAlgUnique l l' of
                    AlgEq Refl Refl -> case pickAltR alts ok lc of
                        Picked alt la -> OSNext (ECoApp (applyOrd ord alt [] [] es) co) (SCaseR ready la)
    ECon d' _ ts' _ (_ : _) _ _ -> case dty of
        TyCon l' lc _ slotsOk -> case tConSpineConApp d ts of
            Refl -> case tConSpineConApp d' ts' of
                Refl -> case lookupAlgUnique l l' of
                    AlgEq Refl Refl -> case altsRVanilla ok lc of
                        IsVanilla fo -> slotsNoEx fo slotsOk
    ECon d' _ ts' _ [] (_ : _) _ -> case dty of
        TyCon l' lc _ slotsOk -> case tConSpineConApp d ts of
            Refl -> case tConSpineConApp d' ts' of
                Refl -> case lookupAlgUnique l l' of
                    AlgEq Refl Refl -> case altsRVanilla ok lc of
                        IsVanilla fo -> slotsNoEq fo slotsOk
caseRStepOpen sig rt g ws lr nc _ d ts _ e _ _ _ (VCastR crv) (TyCastR dv drco _) l _ = case e of
    ECastR v rco -> case rcoEnds sig g rco drco of
        Is2 u1 _ -> castRNotDataOpen sig rt g ws lr nc v rco u1 d ts crv dv drco l
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ (VPack _) TyPack{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VMatch TyMatch _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VMultOne TyMultOne _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VMultMany TyMultMany _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VMultMul TyMultMul{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VLit TyLit _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VSolo TySolo{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d ts)
    SMArr{} -> absurdConSpine (tConSpineConApp d ts)
    SMAll{} -> absurdConSpine (tConSpineConApp d ts)
    SMPi{} -> absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ (VCastR _) TyCastRPrim{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ (VCastR _) TyCastRSolo{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VLam TyLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen sig _ g _ _ _ _ d ts _ (ELamR tm vis mp a body) _ _ _ VLamR dt _ _ = case retainedLambdaHeadOpen sig g tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VTLam TyTLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VCoLam TyCoLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VCoLamR TyCoLamR{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VSize0 TySize0 _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VSizeUp TySizeUp{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VSizeMax TySizeMax{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VSizeFin TySizeFin{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VSizeInfty TySizeInfty _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VSizeOrdLam TySizeOrdLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VSizeSubLam TySizeSubLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ _ _ _ _ _ d ts _ _ _ _ _ VDelay TyDelay{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStepOpen _ _ g _ _ nc _ d ts _ _ _ _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ _ = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubFun{} -> absurdConSpine (tConSpineConApp d ts)
    SSubDelay{} -> absurdConSpine (tConSpineConApp d ts)

-- | Every coercion-free size-order evidence derivation witnesses a strict or weak size predicate.
sizeOrdHasPredOpen :: foreach (g :: List Entry) -> NoCoer g -> SizeOrdHas sig g ev p -> IsSizeOrdPred p
sizeOrdHasPredOpen g nc (SO_Var l) = noSizeOrdLookup g nc l
sizeOrdHasPredOpen _ _ SO_CastLt{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_CastLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_ReflLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_ZeroLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_UpLt{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_TransLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_TransLt{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_TransLtLe{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_TransLeLt{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_LtToLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_UpMonoLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_UpMonoLt{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_LtUp{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_UpLe{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_MaxL{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_MaxR{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_MaxLubLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_MaxLubLt{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_FinInf{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_LeInf{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_ExtZeroLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_FinMonoLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_FinUnpackLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_FinLt{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_FinUnpackLt{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_ExtLtToLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_ExtUpLe{} = ISOPLt
sizeOrdHasPredOpen _ _ SO_ExtLtToUpLe{} = ISOPLe
sizeOrdHasPredOpen _ _ SO_ExtMaxLubLe{} = ISOPLe

-- | Canonical forms at a size-order qualified function type in a coercion-free context.
sizeOrdAppStepOpen ::
    forall p r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (f :: Expr) (ev :: SizeOrdEv) ->
    Value sig g f ->
    HasType sig g f (TSizeArr p r) ->
    SizeOrdHas sig g ev p ->
    OpenStepProgress sig g (ESizeOrdApp f ev)
sizeOrdAppStepOpen _ _ _ _ _ _ (ESizeOrdLam _ b) ev VSizeOrdLam _ _ = OSNext (substE Zero (sizeOrdRepl ev) b) SSizeOrdBeta
sizeOrdAppStepOpen _ _ g _ _ nc _ _ VSizeSubLam TySizeSubLam{} dev = case sizeOrdHasPredOpen g nc dev of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VLam d _ = case d of {}
sizeOrdAppStepOpen sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d _ = case retainedLambdaHeadOpen sig g tm vis mp a body d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VTLam d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VCoLam d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VCoLamR d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VDelay d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VMatch d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VMultOne d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VMultMany d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VMultMul d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VSize0 d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VSizeUp d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VSizeMax d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VSizeFin d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VSizeInfty d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VLit d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ VSolo d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ (VPack _) d _ = case d of {}
sizeOrdAppStepOpen _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
sizeOrdAppStepOpen _ _ g _ _ nc _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) _ = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
sizeOrdAppStepOpen _ _ _ _ _ _ (ECon d _ ts _ _ _ _) _ (VCon _) TyCon{} _ = absurdConSpine (tConSpineConApp d ts)
sizeOrdAppStepOpen sig rt g ws lr nc (ECastR v rco) ev (VCastR crv) (TyCastR dv drco _) dev =
    sizeOrdAppCastRStepOpen sig rt g ws lr nc v rco ev crv dv drco (sizeOrdHasPredOpen g nc dev)

-- | Size-order application of a representational-cast value in a coercion-free context.
sizeOrdAppCastRStepOpen ::
    forall u1 p r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) (rco :: RCo) (ev :: SizeOrdEv) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (TSizeArr p r) ->
    IsSizeOrdPred p ->
    OpenStepProgress sig g (ESizeOrdApp (ECastR v rco) ev)
sizeOrdAppCastRStepOpen sig rt g ws lr nc v rco ev (CRVLam LVSizeOrdLam) (TySizeOrdLam sp _ _ _ _) drco tp = case sp of
    ISOPLt -> case tp of
        ISOPLt -> case rOpenSizeArrLtSortEq sig rt g rco ws lr nc drco of
            Refl ->
                OSNext
                    (ECastR (ESizeOrdApp v (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
                    (SPushRSizeOrdAppLt drco)
        ISOPLe -> rOpenSizeArrLtNotLe sig rt g rco ws lr nc drco
    ISOPLe -> case tp of
        ISOPLt -> rOpenSizeArrLtNotLe sig rt g (RCoSym rco) ws lr nc (RCSym drco)
        ISOPLe -> case rOpenSizeArrLeSortEq sig rt g rco ws lr nc drco of
            Refl ->
                OSNext
                    (ECastR (ESizeOrdApp v (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
                    (SPushRSizeOrdAppLe drco)
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVSizeSubLam) TySizeSubLam{} drco tp = case tp of
    ISOPLt -> rOpenSizeArrLtNotSub sig rt g (RCoSym rco) ws lr nc (RCSym drco)
    ISOPLe -> rOpenSizeArrLeNotSub sig rt g (RCoSym rco) ws lr nc (RCSym drco)
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVLam) TyLam{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco _ = case retainedLambdaHeadOpen sig g tm vis mp a body dt of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPi RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVTLam) TyTLam{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHAll RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVCoLam) TyCoLam{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHCoArr RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVCoLamR) TyCoLamR{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHCoArrR RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVMatch TyMatch drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMatch RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVMultOne TyMultOne drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVMultMany TyMultMany drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVMultMul TyMultMul{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSize0 TySize0 drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSizeUp TySizeUp{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSizeMax TySizeMax{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSizeFin TySizeFin{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSizeInfty TySizeInfty drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVDelay TyDelay{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVLit TyLit drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPrim RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSolo TySolo{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVPack _) TyPack{} drco _ = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExists RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVSubMult eq _) (TySubMult _ dsc) drco _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
    SMArr{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
    SMAll{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHAll RNHSizeArr Refl
    SMPi{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPi RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVCoerceSize eq _) (TyCoerceSize _ dsc) drco _ = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHSizeArr Refl
sizeOrdAppCastRStepOpen sig rt g ws lr nc (ECon d _ ts _ _ _ _) rco _ (CRVNew _ _ _ _) (TyCon l _ _ _) drco _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHSizeArr
sizeOrdAppCastRStepOpen sig rt g ws lr nc (ECon d _ ts _ _ _ _) rco _ (CRVCast _ _ _) (TyCon l _ _ _) drco _ =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHSizeArr

-- | Canonical forms at a size-subtyping qualified function type in a coercion-free context.
sizeSubAppStepOpen ::
    forall a b r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (f :: Expr) (sc :: SizeSubEv) ->
    Value sig g f ->
    HasType sig g f (TSizeArr (TSizeSub a b) r) ->
    OpenStepProgress sig g (ESizeSubApp f sc)
sizeSubAppStepOpen _ _ _ _ _ _ (ESizeSubLam _ _ body) sc VSizeSubLam _ = OSNext (substE Zero (sizeSubRepl sc) body) SSizeSubBeta
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VSizeOrdLam (TySizeOrdLam sp _ _ _ _) = case sp of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VLam d = case d of {}
sizeSubAppStepOpen sig _ g _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHeadOpen sig g tm vis mp a body d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VTLam d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VCoLam d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VCoLamR d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VDelay d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VMatch d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VMultOne d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VMultMany d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VMultMul d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VSize0 d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VLit d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ VSolo d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ (VPack _) d = case d of {}
sizeSubAppStepOpen _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
sizeSubAppStepOpen _ _ g _ _ nc _ _ (VCoerceSize eq _) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
sizeSubAppStepOpen _ _ _ _ _ _ (ECon d _ ts _ _ _ _) _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
sizeSubAppStepOpen sig rt g ws lr nc (ECastR v rco) sc (VCastR crv) (TyCastR dv drco _) =
    sizeSubAppCastRStepOpen sig rt g ws lr nc v rco sc crv dv drco

-- | Size-subtyping application of a representational-cast value in a coercion-free context.
sizeSubAppCastRStepOpen ::
    forall u1 a b r.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (v :: Expr) (rco :: RCo) (sc :: SizeSubEv) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (TSizeArr (TSizeSub a b) r) ->
    OpenStepProgress sig g (ESizeSubApp (ECastR v rco) sc)
sizeSubAppCastRStepOpen _ _ _ _ _ _ v rco sc (CRVLam LVSizeSubLam) TySizeSubLam{} drco =
    OSNext
        (ECastR (ESizeSubApp v (SubCast sc (CoSym (CoSizeArrDom rco)))) (RCoSizeArrCod rco))
        (SPushRSizeSubApp drco)
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVSizeOrdLam) (TySizeOrdLam sp _ _ _ _) drco = case sp of
    ISOPLt -> rOpenSizeArrLtNotSub sig rt g rco ws lr nc drco
    ISOPLe -> rOpenSizeArrLeNotSub sig rt g rco ws lr nc drco
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVLam) TyLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco = case retainedLambdaHeadOpen sig g tm vis mp a body dt of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPi RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVTLam) TyTLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHAll RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHCoArr RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVLam LVCoLamR) TyCoLamR{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHCoArrR RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVMatch TyMatch drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMatch RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVMultOne TyMultOne drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVMultMany TyMultMany drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVMultMul TyMultMul{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSize0 TySize0 drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSizeUp TySizeUp{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSizeMax TySizeMax{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSizeFin TySizeFin{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSizeInfty TySizeInfty drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVDelay TyDelay{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVLit TyLit drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPrim RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ CRVSolo TySolo{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVPack _) TyPack{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExists RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVSubMult eq _) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
    SMArr{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
    SMAll{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHAll RNHSizeArr Refl
    SMPi{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPi RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc _ rco _ (CRVCoerceSize eq _) (TyCoerceSize _ dsc) drco = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHSizeArr Refl
    SSubDelay{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHDelayed RNHSizeArr Refl
sizeSubAppCastRStepOpen sig rt g ws lr nc (ECon d _ ts _ _ _ _) rco _ (CRVNew _ _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHSizeArr
sizeSubAppCastRStepOpen sig rt g ws lr nc (ECon d _ ts _ _ _ _) rco _ (CRVCast _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHSizeArr

-- | Canonical forms at a delayed computation type in a coercion-free context.
forceStepOpen ::
    forall s i f.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (j :: Ty) (ev :: SizeOrdEv) (d0 :: Expr) ->
    Value sig g d0 ->
    HasType sig g d0 (TDelayed s i f) ->
    OpenStepProgress sig g (EForce j ev d0)
forceStepOpen _ _ _ _ _ _ j ev (EDelay _ _ _ body) VDelay _ = OSNext (ESizeOrdApp (ETApp body j) ev) SForceBeta
forceStepOpen _ _ g _ _ nc j ev (ECoerceSize v sc) (VCoerceSize eq vv) (TyCoerceSize _ dsc) = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubDelay{} -> case sc of
        SubDelay s _ _ _ _ le pw -> OSNext (ECoerceSize (EForce j (SOrdTransLtLe s ev le) v) (instSizeSubDelay pw j ev)) (SForceSubDelay vv)
forceStepOpen _ _ _ _ _ _ _ _ _ VLam d = case d of {}
forceStepOpen sig _ g _ _ _ _ _ (ELamR tm vis mp a body) VLamR d = case retainedLambdaHeadOpen sig g tm vis mp a body d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VTLam d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VCoLam d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VCoLamR d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VSizeOrdLam d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VSizeSubLam d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VMatch d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VMultOne d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VMultMany d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VMultMul d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VSize0 d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VSizeUp d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VSizeMax d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VSizeFin d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VSizeInfty d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VLit d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ VSolo d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ (VPack _) d = case d of {}
forceStepOpen _ _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
forceStepOpen _ _ _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
forceStepOpen sig rt g ws lr nc j ev (ECastR v rco) (VCastR crv) (TyCastR dv drco _) =
    forceCastRStepOpen sig rt g ws lr nc j ev v rco crv dv drco

-- | Forcing a representational-cast value at a delayed type in a coercion-free context.
forceCastRStepOpen ::
    forall u1 s i f.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (j :: Ty) (ev :: SizeOrdEv) (v :: Expr) (rco :: RCo) ->
    CastRValue sig g v rco ->
    HasType sig g v u1 ->
    RCoHas sig g rco u1 (TDelayed s i f) ->
    OpenStepProgress sig g (EForce j ev (ECastR v rco))
forceCastRStepOpen sig rt g ws lr nc j ev v rco CRVDelay TyDelay{} drco =
    case rOpenDelayedSortEq sig rt g rco ws lr nc drco of
        Refl ->
            OSNext
                (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (Syn.RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
                (SPushRForce DVDelay drco)
forceCastRStepOpen sig rt g ws lr nc j ev v rco (CRVCoerceSize eq vv) (TyCoerceSize _ dsc) drco = case dsc of
    SSubVarEv l -> noSizeSubLookup g nc l
    SSubRefl _ -> case eq of {}
    SSubTrans _ _ -> case eq of {}
    SSubCast{} -> case eq of {}
    SSubFun{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHDelayed Refl
    SSubDelay{} -> case rOpenDelayedSortEq sig rt g rco ws lr nc drco of
        Refl ->
            OSNext
                (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (Syn.RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
                (SPushRForce (DVCoerceDelay vv) drco)
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco (CRVLam LVLam) TyLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ (ELamR tm vis mp a body) rco (CRVLam LVLamR) dt drco = case retainedLambdaHeadOpen sig g tm vis mp a body dt of
    OrdinaryArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHDelayed Refl
    RetainedArrow -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPi RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco (CRVLam LVTLam) TyTLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHAll RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco (CRVLam LVCoLam) TyCoLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHCoArr RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco (CRVLam LVCoLamR) TyCoLamR{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHCoArrR RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco (CRVLam LVSizeOrdLam) TySizeOrdLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco (CRVLam LVSizeSubLam) TySizeSubLam{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSizeArr RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVMatch TyMatch drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMatch RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVMultOne TyMultOne drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVMultMany TyMultMany drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVMultMul TyMultMul{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHMult RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVSize0 TySize0 drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVSizeUp TySizeUp{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVSizeMax TySizeMax{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSize RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVSizeFin TySizeFin{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVSizeInfty TySizeInfty drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExtSize RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVLit TyLit drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPrim RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco CRVSolo TySolo{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHSolo RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco (CRVPack _) TyPack{} drco = rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHExists RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ _ rco (CRVSubMult eq _) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHDelayed Refl
    SMArr{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHArr RNHDelayed Refl
    SMAll{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHAll RNHDelayed Refl
    SMPi{} -> rOpenRigidDisjoint sig rt g rco ws lr nc drco RNHPi RNHDelayed Refl
forceCastRStepOpen sig rt g ws lr nc _ _ (ECon d _ ts _ _ _ _) rco (CRVNew _ _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHDelayed
forceCastRStepOpen sig rt g ws lr nc _ _ (ECon d _ ts _ _ _ _) rco (CRVCast _ _ _) (TyCon l _ _ _) drco =
    rOpenDataNotRigid sig rt g rco d ts ws lr nc l drco RNHDelayed

-- | Package case step on a value in a coercion-free context.
openPackageCaseOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) (r :: Ty) (arms :: List Expr) ->
    Value sig g p ->
    HasType sig g p (TExists h k2 b2) ->
    OpenStepProgress sig g (EUnpackCase (TExists h k2 b2) p r arms)
openPackageCaseOpen sig rt g ws lr nc h k2 b2 p r arms value d =
    case observePackageOpen sig rt g ws lr nc h k2 b2 p value d of
        VisiblePackageOpen (BareWitness v) -> case p of EPack _ w e -> OSNext (ECase TMultMany e r (substEs Zero (typeRepl w) arms)) (SOpenCasePack v)
        VisiblePackageOpen (CastWitness v tags) -> case p of
            ECastR (EPack source w e) gamma -> case d of
                TyCastR TyPack{} _ _ -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 w2 e2 -> OSNext (ECase TMultMany e2 r (substEs Zero (typeRepl w2) arms)) (SOpenCaseCast v tags)

-- | Nested package case step on a value in a coercion-free context.
openNestedPackageOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) (r :: Ty) (arms :: List Expr) ->
    Value sig g p ->
    HasType sig g p (TExists h k2 b2) ->
    OpenStepProgress sig g (EUnpackNested (TExists h k2 b2) p r arms)
openNestedPackageOpen sig rt g ws lr nc h k2 b2 p r arms value d =
    case observePackageOpen sig rt g ws lr nc h k2 b2 p value d of
        VisiblePackageOpen (BareWitness v) -> case p of EPack _ w e -> OSNext (EUnpackCase (instTy b2 w) e r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms)) (SNestedPack v)
        VisiblePackageOpen (CastWitness v tags) -> case p of
            ECastR (EPack source w e) gamma -> case d of
                TyCastR TyPack{} _ _ -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 w2 e2 -> OSNext (EUnpackCase (instTy b2 w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms)) (SNestedCast v tags)

-- | Step a constructor whose erased strict field takes an 'RStep'.
strictFieldRStepOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    FieldStep RLit RStep (slotOrder slots) (eraseTerms es) fs ->
    FieldProgress ELit (PrimFieldReduction sig g) (slotOrder slots) es
strictFieldRStepOpen _ _ _ _ _ _ [] [] SlotsNil fs = case fs of {}
strictFieldRStepOpen sig rt g ws lr nc (SEx k : slots) es (SlotsEx _ rest) fs = case k of
    KType -> skipErased EraseTy (strictFieldRStepOpen sig rt g ws lr nc slots es rest (pastErased EraseTy fs))
    KUnboxed _ -> skipErased EraseTy (strictFieldRStepOpen sig rt g ws lr nc slots es rest (pastErased EraseTy fs))
    KTy _ -> skipErased EraseTyK (strictFieldRStepOpen sig rt g ws lr nc slots es rest (pastErased EraseTyK fs))
    KFun _ _ _ -> skipErased EraseTyArr (strictFieldRStepOpen sig rt g ws lr nc slots es rest (pastErased EraseTyArr fs))
    KCoFun _ _ _ -> skipErased EraseTyArr (strictFieldRStepOpen sig rt g ws lr nc slots es rest (pastErased EraseTyArr fs))
strictFieldRStepOpen sig rt g ws lr nc (SEq _ : slots) es (SlotsEq _ rest) fs =
    skipErased EraseCo (strictFieldRStepOpen sig rt g ws lr nc slots es rest (pastErased EraseCo fs))
strictFieldRStepOpen sig rt g ws lr nc (SEqR _ : slots) es (SlotsEqR _ rest) fs =
    skipErased EraseCo (strictFieldRStepOpen sig rt g ws lr nc slots es rest (pastErased EraseCo fs))
strictFieldRStepOpen sig rt g ws lr nc (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd _ rest) fs =
    skipErased EraseCo (strictFieldRStepOpen sig rt g ws lr nc slots es rest (pastErased EraseCo fs))
strictFieldRStepOpen sig rt g ws lr nc (SField _ _ : slots) (e : es) (SlotsField _ rest) fs = case pastLazy LazyTm fs of
    LazyTail fs' -> skipLazy e LazyTm (strictFieldRStepOpen sig rt g ws lr nc slots es rest fs')
strictFieldRStepOpen sig rt g ws lr nc (SPrimField _ : slots) (e : es) (SlotsPrim de rest) fs = case fs of
    FieldHere rsE -> case progressRStepOpen sig rt g ws lr nc e de rsE of
        OSNext v st -> NextField (Is (v : es)) (FieldHere (FieldReduces st))
        OSDone val -> case rValueNoStep (eraseValue val) rsE of {}
    FieldPastPrim fs' -> case progressRValueOpen sig rt g ws lr nc e de RVLit of
        OSNext v st -> NextField (Is (v : es)) (FieldHere (FieldReduces st))
        OSDone val -> case primitiveObservationOpen sig rt g ws lr nc e val de of
            Observed (Is l) -> skipLiteral l e Refl (strictFieldRStepOpen sig rt g ws lr nc slots es rest fs')
            Reduces (Is v) st -> NextField (Is (v : es)) (FieldHere st)
    FieldPastLazy l _ -> case l of {}
    FieldPastErased er _ -> case er of {}

{- | Every open expression in a coercion-free context whose erasure takes an
'RStep' takes a typed 'Step' (never returns 'OSDone').
-}
progressRStepOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    RStep (eraseTerm e) next ->
    OpenStepProgress sig g e
progressRStepOpen _ _ _ _ _ _ (EVar _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (EMatch _) _ (RSConField fs) = case fs of {}
progressRStepOpen _ _ _ _ _ _ EMultOne _ (RSConField fs) = case fs of {}
progressRStepOpen _ _ _ _ _ _ EMultMany _ (RSConField fs) = case fs of {}
progressRStepOpen _ _ _ _ _ _ (EMultMul _ _) _ (RSConField fs) = case pastLazy LazyTm fs of
    LazyTail fs1 -> case pastLazy LazyTm fs1 of
        LazyTail fs2 -> case fs2 of {}
progressRStepOpen _ _ _ _ _ _ ESize0 _ (RSConField fs) = case fs of {}
progressRStepOpen _ _ _ _ _ _ (ESizeUp _) _ (RSConField fs) = case pastLazy LazyTm fs of
    LazyTail fs1 -> case fs1 of {}
progressRStepOpen _ _ _ _ _ _ (ESizeMax _ _) _ (RSConField fs) = case pastLazy LazyTm fs of
    LazyTail fs1 -> case pastLazy LazyTm fs1 of
        LazyTail fs2 -> case fs2 of {}
progressRStepOpen _ _ _ _ _ _ (ESizeFin _) _ (RSConField fs) = case pastLazy LazyTm fs of
    LazyTail fs1 -> case fs1 of {}
progressRStepOpen _ _ _ _ _ _ ESizeInfty _ (RSConField fs) = case fs of {}
progressRStepOpen _ _ _ _ _ _ (ELit _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ESolo _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ELam _ _ _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ELamR _ _ _ _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ETLam _ _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ECoLam _ _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ECoLamR _ _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ESizeOrdLam _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ESizeSubLam _ _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (EDelay _ _ _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (EAbsurd _ _) _ rs = case rs of {}
progressRStepOpen _ _ _ _ _ _ (ETy _) d _ = case d of {}
progressRStepOpen _ _ _ _ _ _ (ELet _ _ e b) _ _ = OSNext (substE Zero (termRepl e) b) SLet
progressRStepOpen _ _ _ _ _ _ (EFix a e) _ _ = OSNext (substE Zero (termRepl (EFix a e)) e) SFix
progressRStepOpen _ _ _ _ _ _ (EUnpack _ schema@(TExists _ _ _) p _ body) (TyUnpack _ trk _ _ _) _ =
    OSNext (openPackBody (THidden p) (EPrivateField schema p p) body) (SUnpack trk)
progressRStepOpen _ _ _ _ _ _ (EUnpackPack _ _ w payload body) _ _ =
    OSNext (openPackBody w payload body) SUnpackPack
progressRStepOpen sig rt g ws lr nc (EPack schema w e) (TyPack _ _ de) rs =
    case progressRStepOpen sig rt g ws lr nc e de rs of
        OSNext e' st -> OSNext (EPack schema w e') (SPackCong st)
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
progressRStepOpen sig rt g ws lr nc (ECast e co) (TyCast de _ _) rs =
    case castView e of
        NotCast eq -> case progressRStepOpen sig rt g ws lr nc e de rs of
            OSNext e' st -> OSNext (ECast e' co) (SCastCong eq st)
            OSDone v -> case rValueNoStep (eraseValue v) rs of {}
        IsNomCast v c1 -> OSNext (ECast v (CoTrans c1 co)) SCastTrans
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressRStepOpen sig rt g ws lr nc (ECast e co) (TyCastPrim de _) rs =
    case castView e of
        NotCast eq -> case progressRStepOpen sig rt g ws lr nc e de rs of
            OSNext e' st -> OSNext (ECast e' co) (SCastCong eq st)
            OSDone v -> case rValueNoStep (eraseValue v) rs of {}
        IsNomCast v c1 -> OSNext (ECast v (CoTrans c1 co)) SCastTrans
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressRStepOpen sig rt g ws lr nc (ECast e co) (TyCastSolo de _ _) rs =
    case castView e of
        NotCast eq -> case progressRStepOpen sig rt g ws lr nc e de rs of
            OSNext e' st -> OSNext (ECast e' co) (SCastCong eq st)
            OSDone v -> case rValueNoStep (eraseValue v) rs of {}
        IsNomCast v c1 -> OSNext (ECast v (CoTrans c1 co)) SCastTrans
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressRStepOpen sig rt g ws lr nc (ECastR e rco) (TyCastR de _ _) rs =
    case castView e of
        NotCast eq -> case progressRStepOpen sig rt g ws lr nc e de rs of
            OSNext e' st -> OSNext (ECastR e' rco) (SCastRCong eq st)
            OSDone v -> case rValueNoStep (eraseValue v) rs of {}
        IsNomCast v c1 -> OSNext (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressRStepOpen sig rt g ws lr nc (ECastR e rco) (TyCastRPrim de _) rs =
    case castView e of
        NotCast eq -> case progressRStepOpen sig rt g ws lr nc e de rs of
            OSNext e' st -> OSNext (ECastR e' rco) (SCastRCong eq st)
            OSDone v -> case rValueNoStep (eraseValue v) rs of {}
        IsNomCast v c1 -> OSNext (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressRStepOpen sig rt g ws lr nc (ECastR e rco) (TyCastRSolo de _ _) rs =
    case castView e of
        NotCast eq -> case progressRStepOpen sig rt g ws lr nc e de rs of
            OSNext e' st -> OSNext (ECastR e' rco) (SCastRCong eq st)
            OSDone v -> case rValueNoStep (eraseValue v) rs of {}
        IsNomCast v c1 -> OSNext (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
        IsRepCast v r1 -> OSNext (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressRStepOpen sig rt g ws lr nc (ESubMult e sc) (TySubMult de _) rs = case sc of
    SMCoRefl _ -> OSNext e SSubMultRefl
    SMCoTrans c1 c2 -> OSNext (ESubMult (ESubMult e c1) c2) SSubMultTrans
    SMCoOne _ _ _ _ _ -> case progressRStepOpen sig rt g ws lr nc e de rs of
        OSNext e' st -> OSNext (ESubMult e' sc) (SSubMultCong Refl st)
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
    SMCoArr _ _ _ _ _ -> case progressRStepOpen sig rt g ws lr nc e de rs of
        OSNext e' st -> OSNext (ESubMult e' sc) (SSubMultCong Refl st)
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
    SMCoAll _ _ _ _ -> case progressRStepOpen sig rt g ws lr nc e de rs of
        OSNext e' st -> OSNext (ESubMult e' sc) (SSubMultCong Refl st)
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
    SMCoPi _ _ _ _ _ -> case progressRStepOpen sig rt g ws lr nc e de rs of
        OSNext e' st -> OSNext (ESubMult e' sc) (SSubMultCong Refl st)
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
progressRStepOpen sig rt g ws lr nc (ECoerceSize e sc) (TyCoerceSize de dsc) rs = case sc of
    SSubVar _ -> case dsc of SSubVarEv l -> noSizeSubLookup g nc l
    SubRefl _ -> OSNext e SCoerceSizeRefl
    SubTrans s1 s2 -> OSNext (ECoerceSize (ECoerceSize e s1) s2) SCoerceSizeTrans
    SubCast sc0 co -> OSNext (ECast (ECoerceSize (ECast e (CoSym (CoSizeSubL co))) sc0) (CoSizeSubR co)) SCoerceSizeCast
    SubFun _ _ _ _ _ -> case progressRStepOpen sig rt g ws lr nc e de rs of
        OSNext e' st -> OSNext (ECoerceSize e' sc) (SCoerceSizeCong Refl st)
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
    SubDelay _ _ _ _ _ _ _ -> case progressRStepOpen sig rt g ws lr nc e de rs of
        OSNext e' st -> OSNext (ECoerceSize e' sc) (SCoerceSizeCong Refl st)
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
progressRStepOpen sig rt g ws lr nc (EPrivateField schema orig cur) (TyPrivateField _ _ _ dq _) rs =
    case progressRStepOpen sig rt g ws lr nc cur dq rs of
        OSNext q' st -> OSNext (EPrivateField schema orig q') (SSuspendScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
progressRStepOpen sig _ g _ _ _ (EObservedField schema@(TExists _ k2 b2) p end) (TyObservedField obs _ _ tr) _ =
    case tr of
        StarStep st _ -> case stepTarget sig g p st of Is q -> OSNext (EObservedField schema q end) (SObservedFieldScrut st)
        StarRefl -> case obs of
            BareWitness v -> case p of EPack _ _ e -> OSNext e (SObservedFieldPack v)
            CastWitness v tags -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 _ e2 -> OSNext e2 (SObservedFieldCast v tags)
progressRStepOpen sig rt g ws lr nc (EApp f e) (TyApp df _) rs = case rs of
    RSAppL rsF -> case progressRStepOpen sig rt g ws lr nc f df rsF of
        OSNext f' st -> OSNext (EApp f' e) (SAppL st)
        OSDone v -> case rValueNoStep (eraseValue v) rsF of {}
    RSBeta -> case progressRValueOpen sig rt g ws lr nc f df RVLam of
        OSNext f' st -> OSNext (EApp f' e) (SAppL st)
        OSDone v -> appStepOpen sig rt g ws lr nc f e OrdinaryArrow v df
progressRStepOpen sig rt g ws lr nc (EApp f e) (TyAppR df _) rs = case rs of
    RSAppL rsF -> case progressRStepOpen sig rt g ws lr nc f df rsF of
        OSNext f' st -> OSNext (EApp f' e) (SAppL st)
        OSDone v -> case rValueNoStep (eraseValue v) rsF of {}
    RSBeta -> case progressRValueOpen sig rt g ws lr nc f df RVLam of
        OSNext f' st -> OSNext (EApp f' e) (SAppL st)
        OSDone v -> appStepOpen sig rt g ws lr nc f e RetainedArrow v df
progressRStepOpen sig rt g ws lr nc (ETApp e t) (TyTApp de _) rs = case rs of
    RSUnboxCong rsE -> case progressRStepOpen sig rt g ws lr nc e de rsE of
        OSNext e' st -> OSNext (ETApp e' t) (STAppL st)
        OSDone v -> case rValueNoStep (eraseValue v) rsE of {}
    RSUnbox -> case progressRValueOpen sig rt g ws lr nc e de RVBox of
        OSNext e' st -> OSNext (ETApp e' t) (STAppL st)
        OSDone v -> tappStepOpen sig rt g ws lr nc e t v de
progressRStepOpen sig rt g ws lr nc (ECoApp f co) (TyCoApp df _) rs = case rs of
    RSCoAppCong rsF -> case progressRStepOpen sig rt g ws lr nc f df rsF of
        OSNext f' st -> OSNext (ECoApp f' co) (SCoAppL st)
        OSDone v -> case rValueNoStep (eraseValue v) rsF of {}
    RSCoBeta -> case progressRValueOpen sig rt g ws lr nc f df RVCoLam of
        OSNext f' st -> OSNext (ECoApp f' co) (SCoAppL st)
        OSDone v -> coappStepOpen sig rt g ws lr nc f co v df
progressRStepOpen sig rt g ws lr nc (ECoAppR f co) (TyCoAppR df _) rs = case rs of
    RSCoAppCong rsF -> case progressRStepOpen sig rt g ws lr nc f df rsF of
        OSNext f' st -> OSNext (ECoAppR f' co) (SCoAppLR st)
        OSDone v -> case rValueNoStep (eraseValue v) rsF of {}
    RSCoBeta -> case progressRValueOpen sig rt g ws lr nc f df RVCoLam of
        OSNext f' st -> OSNext (ECoAppR f' co) (SCoAppLR st)
        OSDone v -> rcoappStepOpen sig rt g ws lr nc f co v df
progressRStepOpen sig rt g ws lr nc (ESizeOrdApp f ev) (TySizeOrdApp df dev) rs = case rs of
    RSCoAppCong rsF -> case progressRStepOpen sig rt g ws lr nc f df rsF of
        OSNext f' st -> OSNext (ESizeOrdApp f' ev) (SSizeOrdAppL st)
        OSDone v -> case rValueNoStep (eraseValue v) rsF of {}
    RSCoBeta -> case progressRValueOpen sig rt g ws lr nc f df RVCoLam of
        OSNext f' st -> OSNext (ESizeOrdApp f' ev) (SSizeOrdAppL st)
        OSDone v -> sizeOrdAppStepOpen sig rt g ws lr nc f ev v df dev
progressRStepOpen sig rt g ws lr nc (ESizeSubApp f sc) (TySizeSubApp df _) rs = case rs of
    RSCoAppCong rsF -> case progressRStepOpen sig rt g ws lr nc f df rsF of
        OSNext f' st -> OSNext (ESizeSubApp f' sc) (SSizeSubAppL st)
        OSDone v -> case rValueNoStep (eraseValue v) rsF of {}
    RSCoBeta -> case progressRValueOpen sig rt g ws lr nc f df RVCoLam of
        OSNext f' st -> OSNext (ESizeSubApp f' sc) (SSizeSubAppL st)
        OSDone v -> sizeSubAppStepOpen sig rt g ws lr nc f sc v df
progressRStepOpen sig rt g ws lr nc (EForce j ev d0) (TyForce dd _ _) rs = case rs of
    RSCoAppCong (RSUnboxCong (RSUnboxCong rsD)) -> case progressRStepOpen sig rt g ws lr nc d0 dd rsD of
        OSNext d' st -> OSNext (EForce j ev d') (SForceCong st)
        OSDone v -> case rValueNoStep (eraseValue v) rsD of {}
    RSCoAppCong (RSUnboxCong RSUnbox) -> case progressRValueOpen sig rt g ws lr nc d0 dd RVBox of
        OSNext d' st -> OSNext (EForce j ev d') (SForceCong st)
        OSDone v -> forceStepOpen sig rt g ws lr nc j ev d0 v dd
progressRStepOpen sig rt g ws lr nc (ECaseMatch e r m u) (TyCaseMatch de _ _ _) rs = case rs of
    RSCaseScrut rsE -> case progressRStepOpen sig rt g ws lr nc e de rsE of
        OSNext e' st -> OSNext (ECaseMatch e' r m u) (SCaseMatchScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rsE of {}
    RSCase ready _ -> case progressRValueOpen sig rt g ws lr nc e de (RVCon ready) of
        OSNext e' st -> OSNext (ECaseMatch e' r m u) (SCaseMatchScrut st)
        OSDone v -> matchStepOpen sig rt g ws lr nc e m u v de
progressRStepOpen sig rt g ws lr nc (ECaseSolo e arm) (TyCaseSolo _ de _ _) rs = case rs of
    RSAppL rsE -> case progressRStepOpen sig rt g ws lr nc e de rsE of
        OSNext e' st -> OSNext (ECaseSolo e' arm) (SCaseSoloScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rsE of {}
    RSBeta -> case progressRValueOpen sig rt g ws lr nc e de RVLam of
        OSNext e' st -> OSNext (ECaseSolo e' arm) (SCaseSoloScrut st)
        OSDone v -> case selectSoloValue sig rt g ws lr nc e arm v de of
            SoloSelection selected step -> OSNext selected step
progressRStepOpen sig rt g ws lr nc (EIntAdd w a b) (TyIntAdd da db) rs = case rs of
    RSIntAddLeft sa -> case progressRStepOpen sig rt g ws lr nc a da sa of
        OSNext a' st -> OSNext (EIntAdd w a' b) (SIntAddLeft (FieldReduces st))
        OSDone v -> case rValueNoStep (eraseValue v) sa of {}
    RSIntAddRight sb -> case progressRValueOpen sig rt g ws lr nc a da RVLit of
        OSNext a' st -> OSNext (EIntAdd w a' b) (SIntAddLeft (FieldReduces st))
        OSDone v -> case observeIntOpen sig rt g ws lr nc a v da of
            IntMoves (Is a') s -> OSNext (EIntAdd w a' b) (SIntAddLeft s)
            IntReady _ -> case progressRStepOpen sig rt g ws lr nc b db sb of
                OSNext b' st -> OSNext (EIntAdd w a b') (SIntAddRight (FieldReduces st))
                OSDone vb -> case rValueNoStep (eraseValue vb) sb of {}
    RSIntAddValues -> case progressRValueOpen sig rt g ws lr nc a da RVLit of
        OSNext a' st -> OSNext (EIntAdd w a' b) (SIntAddLeft (FieldReduces st))
        OSDone v -> case observeIntOpen sig rt g ws lr nc a v da of
            IntMoves (Is a') s -> OSNext (EIntAdd w a' b) (SIntAddLeft s)
            IntReady (Is x) -> case progressRValueOpen sig rt g ws lr nc b db RVLit of
                OSNext b' st -> OSNext (EIntAdd w a b') (SIntAddRight (FieldReduces st))
                OSDone vb -> case observeIntOpen sig rt g ws lr nc b vb db of
                    IntMoves (Is b') s -> OSNext (EIntAdd w a b') (SIntAddRight s)
                    IntReady (Is y) -> OSNext (ELit (LInt (addMachineInt w x y))) SIntAddValues
progressRStepOpen sig rt g ws lr nc (ECaseLit e r ks arms def) (TyCaseLit de _ _ _ _) rs = case rs of
    RSCaseLitScrut rsE -> case progressRStepOpen sig rt g ws lr nc e de rsE of
        OSNext e' st -> OSNext (ECaseLit e' r ks arms def) (SCaseLitScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rsE of {}
    RSLitCase -> case progressRValueOpen sig rt g ws lr nc e de RVLit of
        OSNext e' st -> OSNext (ECaseLit e' r ks arms def) (SCaseLitScrut st)
        OSDone v -> literalStepOpen sig rt g ws lr nc e ks arms def v de
progressRStepOpen sig rt g ws lr nc (ECase q e r alts) (TyCase _ de l@(LookupAlg l' _) ka _ ok) rs = case rs of
    RSCaseScrut rsE -> case progressRStepOpen sig rt g ws lr nc e de rsE of
        OSNext e' st -> OSNext (ECase q e' r alts) (SCaseScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rsE of {}
    RSCase ready _ -> case progressRValueOpen sig rt g ws lr nc e de (RVCon ready) of
        OSNext e' st -> OSNext (ECase q e' r alts) (SCaseScrut st)
        OSDone v -> case conPartsKArgs l' (typeOfD sig g e de) ka of
            Is2 d ts -> caseStepOpen sig rt g ws lr nc q d ts e r alts v de l ok
progressRStepOpen sig rt g ws lr nc (ECaseR q i e co r alts) (TyCaseR _ de _ _ l@(LookupAlg l' _) ka _ ok) rs = case rs of
    RSCaseRScrut rsE -> case progressRStepOpen sig rt g ws lr nc e de rsE of
        OSNext e' st -> OSNext (ECaseR q i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rsE of {}
    RSCaseR ready _ -> case progressRValueOpen sig rt g ws lr nc e de (RVCon ready) of
        OSNext e' st -> OSNext (ECaseR q i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut st)
        OSDone v -> case conPartsKArgs l' (typeOfD sig g e de) ka of
            Is2 d ts -> caseRStepOpen sig rt g ws lr nc q d ts i e co r alts v de l ok
progressRStepOpen sig rt g ws lr nc (EUnpackCase schema@(TExists h k2 b2) p r arms) (TyUnpackCase _ _ _ dp _ _ _ _) rs = case rs of
    RSCaseScrut rsP -> case progressRStepOpen sig rt g ws lr nc p dp rsP of
        OSNext p' st -> OSNext (EUnpackCase schema p' r arms) (SOpenCaseScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rsP of {}
    RSCase ready _ -> case progressRValueOpen sig rt g ws lr nc p dp (RVCon ready) of
        OSNext p' st -> OSNext (EUnpackCase schema p' r arms) (SOpenCaseScrut st)
        OSDone v -> openPackageCaseOpen sig rt g ws lr nc h k2 b2 p r arms v dp
progressRStepOpen sig rt g ws lr nc (EUnpackNested schema@(TExists h k2 b2) p r arms) (TyUnpackNested _ _ _ dp _ _ _ _) rs = case rs of
    RSCaseScrut rsP -> case progressRStepOpen sig rt g ws lr nc p dp rsP of
        OSNext p' st -> OSNext (EUnpackNested schema p' r arms) (SNestedScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rsP of {}
    RSCase ready _ -> case progressRValueOpen sig rt g ws lr nc p dp (RVCon ready) of
        OSNext p' st -> OSNext (EUnpackNested schema p' r arms) (SNestedScrut st)
        OSDone v -> openNestedPackageOpen sig rt g ws lr nc h k2 b2 p r arms v dp
progressRStepOpen sig rt g ws lr nc (EObservedCase schema@(TExists h k2 b2) orig p r arms) (TyObservedCase _ _ _ _ dp _ _ _ _ _) rs = case rs of
    RSCaseScrut rsP -> case progressRStepOpen sig rt g ws lr nc p dp rsP of
        OSNext p' st -> OSNext (EObservedCase schema orig p' r arms) (SObservedScrut st)
        OSDone v -> case rValueNoStep (eraseValue v) rsP of {}
    RSCase ready _ -> case progressRValueOpen sig rt g ws lr nc p dp (RVCon ready) of
        OSNext p' st -> OSNext (EObservedCase schema orig p' r arms) (SObservedScrut st)
        OSDone val -> case observePackageOpen sig rt g ws lr nc h k2 b2 p val dp of
            VisiblePackageOpen (BareWitness v) -> case p of EPack _ w e -> OSNext (ECase TMultMany e r (openPackArms w (EObservedField schema orig p) arms)) (SObservedPack v)
            VisiblePackageOpen (CastWitness v tags) -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 w2 e2 -> OSNext (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig p) arms)) (SObservedCast v tags)
progressRStepOpen sig rt g ws lr nc (ECon d i ts ord xs kos es) (TyCon (LookupAlg ld alg) lc _ ok) (RSConField fstep) =
    case alg of
        AlgInd -> case lookupVal sig ld of
            Is (MkDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) -> case strictFieldRStepOpen sig rt g ws lr nc slots es ok fstep of
                    AllReady readyE -> case rValueNoStep (eraseValue (VCon readyE)) (RSConField fstep) of {}
                    NextField (Is fs) st -> OSNext (ECon d i ts ord xs kos fs) (SConField st)
        AlgCo -> case lookupVal sig ld of
            Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) -> case strictFieldRStepOpen sig rt g ws lr nc slots es ok fstep of
                    AllReady readyE -> case rValueNoStep (eraseValue (VCon readyE)) (RSConField fstep) of {}
                    NextField (Is fs) st -> OSNext (ECon d i ts ord xs kos fs) (SConField st)

-- | Authenticated terminal witness for a coercion-free open package whose erasure is a runtime value.
data OpenWitnessAt sig g p schema where
    OpenWitnessAt ::
        Is terminal ->
        StepsTo sig g p terminal ->
        HasType sig g terminal schema ->
        PackedWitness sig g terminal schema w ->
        eraseTerm p :~: eraseTerm terminal ->
        OpenWitnessAt sig g p schema

observeHeadBoundOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (n :: Nat) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (p :: Expr) ->
    LE (headCastWeight p) n ->
    HasType sig g p (TExists f k a) ->
    RValue (eraseTerm p) ->
    OpenWitnessAt sig g p (TExists f k a)
observeHeadBoundOpen sig rt g ws lr nc n f k a p le dp ready =
    case progressRValueOpen sig rt g ws lr nc p dp ready of
        OSDone v -> case observePackageOpen sig rt g ws lr nc f k a p v dp of
            VisiblePackageOpen obs -> OpenWitnessAt (Is p) StarRefl dp obs Refl
        OSNext p' st -> case eraseStepW sig p dp st of
            SimOneW rs -> case rValueNoStep ready rs of {}
            SimZeroW Refl lt -> case n of
                Zero -> case notLtZero (ltLeTrans lt le) of {}
                Succ n' ->
                    case observeHeadBoundOpen sig rt g ws lr nc n' f k a p' (ltSuccToLe (ltLeTrans lt le)) (preserveOpen sig g ws p dp st) ready of
                        OpenWitnessAt terminal steps dt obs eq -> OpenWitnessAt terminal (StarStep st steps) dt obs eq

-- | Every coercion-free open package whose erasure is a runtime value reaches a checked 'PackedWitness'.
observeHeadOpen ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (f :: ExistsFlag) (k :: Kind) (a :: Ty) (p :: Expr) ->
    HasType sig g p (TExists f k a) ->
    RValue (eraseTerm p) ->
    OpenWitnessAt sig g p (TExists f k a)
observeHeadOpen sig g ws nc f k a p = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> observeHeadBoundOpen sig rt g ws lr nc (headCastWeight p) f k a p (leRefl (headCastWeight p))

-- | Witness value and kind extracted from an open 'PackedWitness'.
data OpenWitnessKind sig g k w where
    OpenWitnessKind :: Is w -> HasKind sig g w k -> OpenWitnessKind sig g k w

-- | Extract the authenticated witness kind from an open 'PackedWitness'.
witnessKindOpen ::
    foreach (sig :: Sig) (g :: List Entry) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (t :: Expr) ->
    HasType sig g t (TExists f k a) ->
    PackedWitness sig g t (TExists f k a) w ->
    OpenWitnessKind sig g k w
witnessKindOpen _ _ _ _ _ (EPack _ w _) (TyPack _ kw _) (BareWitness _) = OpenWitnessKind (Is w) kw
witnessKindOpen sig g _ k a (ECastR (EPack (TExists f1 k1 b1) w x) co) (TyCastR dp@TyPack{} dc kt) (CastWitness v tags) =
    let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) (EPack (TExists f1 k1 b1) w x) co
     in case pushedPackageTypingOpen sig g f1 k1 b1 k a w x co v tags dp kt dc of
            (kw, _) -> OpenWitnessKind (Is (adjustPackWitness k w marker)) kw

-- | Open converse erasure reflection: zero or more silent steps plus one real step matching @r'@.
data ReflectOpen sig g e a r' where
    ReflectOpen ::
        Is e' ->
        StepsTo sig g e e' ->
        HasType sig g e' a ->
        eraseTerm e' :~: r' ->
        ReflectOpen sig g e a r'

reflectOpenBound ::
    forall a r'.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (n :: Nat) (e :: Expr) ->
    LE (headCastWeight e) n ->
    HasType sig g e a ->
    RStep (eraseTerm e) r' ->
    ReflectOpen sig g e a r'
reflectOpenBound sig rt g ws lr nc n e bound d rs =
    case progressRStepOpen sig rt g ws lr nc e d rs of
        OSDone v -> case rValueNoStep (eraseValue v) rs of {}
        OSNext e' st -> case eraseStepW sig e d st of
            SimOneW rs' -> case rStepUnique rs' rs of
                Refl -> ReflectOpen (Is e') (starSingle st) (preserveOpen sig g ws e d st) Refl
            SimZeroW eq lt -> case n of
                Zero -> case notLtZero (ltLeTrans lt bound) of {}
                Succ n' ->
                    let d' = preserveOpen sig g ws e d st
                        bound' = ltSuccToLe (ltLeTrans lt bound)
                     in case eq of
                            Refl -> case reflectOpenBound sig rt g ws lr nc n' e' bound' d' rs of
                                ReflectOpen target ss2 d2 eq2 -> ReflectOpen target (StarStep st ss2) d2 eq2

{- | General open converse erasure simulation: if an open expression in a
coercion-free context erases to a term taking an 'RStep', then it reduces in
finitely many typed steps to a well-typed expression in the same context
matching the erased reduct. See Note [Runtime-guided open reflection under
unresolved frames].
-}
reflectOpenStep ::
    forall a r'.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    RStep (eraseTerm e) r' ->
    ReflectOpen sig g e a r'
reflectOpenStep sig g ws nc e = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> reflectOpenBound sig rt g ws lr nc (headCastWeight e) e (leRefl (headCastWeight e))

-- | An open literal-erasing strict field reduced to a bare literal via 'PrimFieldReduction'.
data OpenStrippedLit sig g x l where
    OpenStrippedLit ::
        Star (PrimFieldReduction sig g) x (ELit l) ->
        OpenStrippedLit sig g x l

stripLitBoundOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (n :: Nat) (x :: Expr) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    LE (headCastWeight x) n ->
    HasType sig g x (TPrim p) ->
    eraseTerm x :~: RLit l ->
    OpenStrippedLit sig g x l
stripLitBoundOpen sig rt g n x ws lr nc bound dx eq = case eq of
    Refl -> case progressRValueOpen sig rt g ws lr nc x dx RVLit of
        OSDone v -> case primitiveObservationOpen sig rt g ws lr nc x v dx of
            Observed (Is _) -> OpenStrippedLit StarRefl
            Reduces _ (FieldReduces st) -> valueNoStep v st
            Reduces (Is (ELit _)) (FieldDropsCast drco) -> OpenStrippedLit (StarStep (FieldDropsCast drco) StarRefl)
        OSNext x' st -> case eraseStepW sig x dx st of
            SimOneW rs -> case rValueNoStep RVLit rs of {}
            SimZeroW eq' lt -> case n of
                Zero -> case notLtZero (ltLeTrans lt bound) of {}
                Succ n' -> case eq' of
                    Refl -> case stripLitBoundOpen sig rt g n' x' ws lr nc (ltSuccToLe (ltLeTrans lt bound)) (preserveOpen sig g ws x dx st) Refl of
                        OpenStrippedLit rest -> OpenStrippedLit (StarStep (FieldReduces st) rest)

-- | Every coercion-free open expression of primitive type erasing to @RLit l@ reduces to @ELit l@.
stripLitCastsOpen ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Expr) ->
    WfSig sig ->
    NoCoer g ->
    HasType sig g x (TPrim p) ->
    eraseTerm x :~: RLit l ->
    OpenStrippedLit sig g x l
stripLitCastsOpen sig g x ws nc = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> stripLitBoundOpen sig rt g (headCastWeight x) x ws lr nc (leRefl (headCastWeight x))

-- | Unconditional progress outcome in a coercion-free open context.
data OpenProgress sig g e a where
    OpenDone :: Value sig g e -> OpenProgress sig g e a
    OpenNext :: Is e' -> Step sig g e e' -> OpenProgress sig g e a
    OpenBlocked :: Is i -> Active sig g e a i -> OpenProgress sig g e a

-- | Lift 'OpenStepProgress' into 'OpenProgress'.
fromProgress :: OpenStepProgress sig g e -> OpenProgress sig g e a
fromProgress (OSDone v) = OpenDone v
fromProgress (OSNext e' st) = OpenNext (Is e') st

-- | Progress for the strict primitive fields of an open constructor application.
data OpenFieldProgress sig g ord es where
    OFReady :: FieldsReady ELit ord es -> OpenFieldProgress sig g ord es
    OFNext :: Is fs -> FieldStep ELit (PrimFieldReduction sig g) ord es fs -> OpenFieldProgress sig g ord es
    OFBlocked :: Is i -> Field sig g ord es sub -> Active sig g sub (TPrim p) i -> OpenFieldProgress sig g ord es

-- | Skip a checked literal field in 'OpenFieldProgress'.
ofSkipLit ::
    foreach (l :: PrimLit) (x :: Expr) ->
    HasType sig g x (TPrim p) ->
    eraseTerm x :~: RLit l ->
    x :~: ELit l ->
    OpenFieldProgress sig g ord es ->
    OpenFieldProgress sig g (TagPrim : ord) (x : es)
ofSkipLit _ _ _ _ Refl (OFReady r) = OFReady (ReadyPrim r)
ofSkipLit l _ _ _ Refl (OFNext (Is fs) st) = OFNext (Is (ELit l : fs)) (FieldPastPrim st)
ofSkipLit _ x dx eq _ (OFBlocked i fld act) = OFBlocked i (AfterLiteral (Is x) dx eq fld) act

-- | Skip a lazy field in 'OpenFieldProgress'.
ofSkipLazy ::
    foreach (x :: Expr) ->
    LazySlot tag ->
    OpenFieldProgress sig g ord es ->
    OpenFieldProgress sig g (tag : ord) (x : es)
ofSkipLazy _ tag (OFReady r) = OFReady (ReadyLazy tag r)
ofSkipLazy x tag (OFNext (Is fs) st) = OFNext (Is (x : fs)) (FieldPastLazy tag st)
ofSkipLazy _ tag (OFBlocked i fld act) = OFBlocked i (AfterLazy tag fld) act

-- | Skip an erased slot in 'OpenFieldProgress'.
ofSkipErased ::
    ErasedSlot tag ->
    OpenFieldProgress sig g ord es ->
    OpenFieldProgress sig g (tag : ord) es
ofSkipErased tag (OFReady r) = OFReady (ReadyErased tag r)
ofSkipErased tag (OFNext fs st) = OFNext fs (FieldPastErased tag st)
ofSkipErased tag (OFBlocked i fld act) = OFBlocked i (AfterErased tag fld) act

-- | Evaluate or locate the first blocked strict primitive field of an open constructor.
strictFieldProgressOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    OpenFieldProgress sig g (slotOrder slots) es
strictFieldProgressOpen _ _ _ _ _ _ [] [] SlotsNil = OFReady ReadyEnd
strictFieldProgressOpen sig rt g ws lr nc (SEx k : slots) es (SlotsEx _ rest) = case k of
    KType -> ofSkipErased EraseTy (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
    KUnboxed _ -> ofSkipErased EraseTy (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
    KTy _ -> ofSkipErased EraseTyK (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
    KFun _ _ _ -> ofSkipErased EraseTyArr (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
    KCoFun _ _ _ -> ofSkipErased EraseTyArr (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
strictFieldProgressOpen sig rt g ws lr nc (SEq _ : slots) es (SlotsEq _ rest) =
    ofSkipErased EraseCo (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
strictFieldProgressOpen sig rt g ws lr nc (SEqR _ : slots) es (SlotsEqR _ rest) =
    ofSkipErased EraseCo (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
strictFieldProgressOpen sig rt g ws lr nc (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd _ rest) =
    ofSkipErased EraseCo (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
strictFieldProgressOpen sig rt g ws lr nc (SField _ _ : slots) (e : es) (SlotsField _ rest) =
    ofSkipLazy e LazyTm (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
strictFieldProgressOpen sig rt g ws lr nc (SPrimField _ : slots) (e : es) (SlotsPrim de rest) =
    case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is v) st -> OFNext (Is (v : es)) (FieldHere (FieldReduces st))
        OpenBlocked i act -> OFBlocked i Selected act
        OpenDone val -> case primitiveObservationOpen sig rt g ws lr nc e val de of
            Observed (Is l) -> ofSkipLit l e de Refl Refl (strictFieldProgressOpen sig rt g ws lr nc slots es rest)
            Reduces (Is v) st -> OFNext (Is (v : es)) (FieldHere st)

-- | Unconditional open progress in any coercion-free context given inferred least roles.
progressOpenWith ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    OpenProgress sig g e a
progressOpenWith _ _ _ _ _ _ (EVar i) (TyVar l) = OpenBlocked (Is i) (At (Term l))
progressOpenWith _ _ _ _ _ _ (EVar i) (TyVarR l) = OpenBlocked (Is i) (At (Retained l))
progressOpenWith _ _ _ _ _ _ (EVar i) (TyVarTR l) = OpenBlocked (Is i) (At (RelevantType l))
progressOpenWith _ _ _ _ _ _ (EMatch _) TyMatch = OpenDone VMatch
progressOpenWith _ _ _ _ _ _ EMultOne TyMultOne = OpenDone VMultOne
progressOpenWith _ _ _ _ _ _ EMultMany TyMultMany = OpenDone VMultMany
progressOpenWith _ _ _ _ _ _ (EMultMul _ _) TyMultMul{} = OpenDone VMultMul
progressOpenWith _ _ _ _ _ _ ESize0 TySize0 = OpenDone VSize0
progressOpenWith _ _ _ _ _ _ (ESizeUp _) TySizeUp{} = OpenDone VSizeUp
progressOpenWith _ _ _ _ _ _ (ESizeMax _ _) TySizeMax{} = OpenDone VSizeMax
progressOpenWith _ _ _ _ _ _ (ESizeFin _) TySizeFin{} = OpenDone VSizeFin
progressOpenWith _ _ _ _ _ _ ESizeInfty TySizeInfty = OpenDone VSizeInfty
progressOpenWith _ _ _ _ _ _ (ELit _) TyLit = OpenDone VLit
progressOpenWith _ _ _ _ _ _ (ESolo _) TySolo{} = OpenDone VSolo
progressOpenWith _ _ _ _ _ _ (ELam _ _ _ _) _ = OpenDone VLam
progressOpenWith _ _ _ _ _ _ (ELamR _ _ _ _ _) _ = OpenDone VLamR
progressOpenWith _ _ _ _ _ _ (ETLam _ _ _) _ = OpenDone VTLam
progressOpenWith _ _ _ _ _ _ (ECoLam _ _ _) _ = OpenDone VCoLam
progressOpenWith _ _ _ _ _ _ (ECoLamR _ _ _) _ = OpenDone VCoLamR
progressOpenWith _ _ _ _ _ _ (ESizeOrdLam _ _) _ = OpenDone VSizeOrdLam
progressOpenWith _ _ _ _ _ _ (ESizeSubLam _ _ _) _ = OpenDone VSizeSubLam
progressOpenWith _ _ _ _ _ _ (EDelay _ _ _ _) _ = OpenDone VDelay
progressOpenWith sig rt g ws lr nc (EAbsurd _ co) (TyAbsurd dco ap _) = absurdOpenWith sig rt g ws lr nc co dco ap
progressOpenWith _ _ _ _ _ _ (ETy _) d = case d of {}
progressOpenWith _ _ _ _ _ _ (ELet _ _ e b) _ = OpenNext (Is (substE Zero (termRepl e) b)) SLet
progressOpenWith _ _ _ _ _ _ (EFix a e) _ = OpenNext (Is (substE Zero (termRepl (EFix a e)) e)) SFix
progressOpenWith _ _ _ _ _ _ (EUnpack _ schema@(TExists _ _ _) p _ body) (TyUnpack _ trk _ _ _) =
    OpenNext (Is (openPackBody (THidden p) (EPrivateField schema p p) body)) (SUnpack trk)
progressOpenWith _ _ _ _ _ _ (EUnpackPack _ _ w payload body) _ =
    OpenNext (Is (openPackBody w payload body)) SUnpackPack
progressOpenWith sig rt g ws lr nc (EPack schema w e) d@(TyPack _ _ de) =
    case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (EPack schema w e')) (SPackCong st)
        OpenBlocked i act -> OpenBlocked i (Through d Payload act)
        OpenDone v -> OpenDone (VPack v)
progressOpenWith sig rt g ws lr nc (ECast e co) d@(TyCast de dco kt) =
    case castView e of
        NotCast eq -> case progressOpenWith sig rt g ws lr nc e de of
            OpenNext (Is e') st -> OpenNext (Is (ECast e' co)) (SCastCong eq st)
            OpenBlocked i act -> OpenBlocked i (Through d NomCast act)
            OpenDone v -> fromProgress (castStepOpen sig rt g ws lr nc e co v de dco (LiftedResult kt))
        IsNomCast v c1 -> OpenNext (Is (ECast v (CoTrans c1 co))) SCastTrans
        IsRepCast v r1 -> OpenNext (Is (ECastR v (RCoTrans r1 (RCoSub co)))) SCastNomR
progressOpenWith sig rt g ws lr nc (ECast e co) d@(TyCastPrim de dco) =
    case castView e of
        NotCast eq -> case progressOpenWith sig rt g ws lr nc e de of
            OpenNext (Is e') st -> OpenNext (Is (ECast e' co)) (SCastCong eq st)
            OpenBlocked i act -> OpenBlocked i (Through d NomCast act)
            OpenDone v -> fromProgress (castStepOpen sig rt g ws lr nc e co v de dco PrimitiveResult)
        IsNomCast v c1 -> OpenNext (Is (ECast v (CoTrans c1 co))) SCastTrans
        IsRepCast v r1 -> OpenNext (Is (ECastR v (RCoTrans r1 (RCoSub co)))) SCastNomR
progressOpenWith sig rt g ws lr nc (ECast e co) d@(TyCastSolo de dco ka) =
    case castView e of
        NotCast eq -> case progressOpenWith sig rt g ws lr nc e de of
            OpenNext (Is e') st -> OpenNext (Is (ECast e' co)) (SCastCong eq st)
            OpenBlocked i act -> OpenBlocked i (Through d NomCast act)
            OpenDone v -> fromProgress (castStepOpen sig rt g ws lr nc e co v de dco (SoloResult ka))
        IsNomCast v c1 -> OpenNext (Is (ECast v (CoTrans c1 co))) SCastTrans
        IsRepCast v r1 -> OpenNext (Is (ECastR v (RCoTrans r1 (RCoSub co)))) SCastNomR
progressOpenWith sig rt g ws lr nc (ECastR e rco) d@(TyCastR de drco kt) =
    case castView e of
        NotCast eq -> case progressOpenWith sig rt g ws lr nc e de of
            OpenNext (Is e') st -> OpenNext (Is (ECastR e' rco)) (SCastRCong eq st)
            OpenBlocked i act -> OpenBlocked i (Through d RepCast act)
            OpenDone v -> fromProgress (castRStepOpen sig rt g ws lr nc e rco v de drco (LiftedResult kt))
        IsNomCast v c1 -> OpenNext (Is (ECastR v (RCoTrans (RCoSub c1) rco))) SCastRNom
        IsRepCast v r1 -> OpenNext (Is (ECastR v (RCoTrans r1 rco))) SCastRTrans
progressOpenWith sig rt g ws lr nc (ECastR e rco) d@(TyCastRPrim de drco) =
    case castView e of
        NotCast eq -> case progressOpenWith sig rt g ws lr nc e de of
            OpenNext (Is e') st -> OpenNext (Is (ECastR e' rco)) (SCastRCong eq st)
            OpenBlocked i act -> OpenBlocked i (Through d RepCast act)
            OpenDone v -> fromProgress (castRStepOpen sig rt g ws lr nc e rco v de drco PrimitiveResult)
        IsNomCast v c1 -> OpenNext (Is (ECastR v (RCoTrans (RCoSub c1) rco))) SCastRNom
        IsRepCast v r1 -> OpenNext (Is (ECastR v (RCoTrans r1 rco))) SCastRTrans
progressOpenWith sig rt g ws lr nc (ECastR e rco) d@(TyCastRSolo de drco ka) =
    case castView e of
        NotCast eq -> case progressOpenWith sig rt g ws lr nc e de of
            OpenNext (Is e') st -> OpenNext (Is (ECastR e' rco)) (SCastRCong eq st)
            OpenBlocked i act -> OpenBlocked i (Through d RepCast act)
            OpenDone v -> fromProgress (castRStepOpen sig rt g ws lr nc e rco v de drco (SoloResult ka))
        IsNomCast v c1 -> OpenNext (Is (ECastR v (RCoTrans (RCoSub c1) rco))) SCastRNom
        IsRepCast v r1 -> OpenNext (Is (ECastR v (RCoTrans r1 rco))) SCastRTrans
progressOpenWith sig rt g ws lr nc (ESubMult e sc) d@(TySubMult de _) = case sc of
    SMCoRefl _ -> OpenNext (Is e) SSubMultRefl
    SMCoTrans c1 c2 -> OpenNext (Is (ESubMult (ESubMult e c1) c2)) SSubMultTrans
    SMCoOne _ _ _ _ _ -> case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ESubMult e' sc)) (SSubMultCong Refl st)
        OpenBlocked i act -> OpenBlocked i (Through d SubMultCast act)
        OpenDone v -> OpenDone (VSubMult Refl v)
    SMCoArr _ _ _ _ _ -> case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ESubMult e' sc)) (SSubMultCong Refl st)
        OpenBlocked i act -> OpenBlocked i (Through d SubMultCast act)
        OpenDone v -> OpenDone (VSubMult Refl v)
    SMCoAll _ _ _ _ -> case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ESubMult e' sc)) (SSubMultCong Refl st)
        OpenBlocked i act -> OpenBlocked i (Through d SubMultCast act)
        OpenDone v -> OpenDone (VSubMult Refl v)
    SMCoPi _ _ _ _ _ -> case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ESubMult e' sc)) (SSubMultCong Refl st)
        OpenBlocked i act -> OpenBlocked i (Through d SubMultCast act)
        OpenDone v -> OpenDone (VSubMult Refl v)
progressOpenWith sig rt g ws lr nc (ECoerceSize e sc) d@(TyCoerceSize de dsc) = case sc of
    SSubVar _ -> case dsc of SSubVarEv l -> noSizeSubLookup g nc l
    SubRefl _ -> OpenNext (Is e) SCoerceSizeRefl
    SubTrans s1 s2 -> OpenNext (Is (ECoerceSize (ECoerceSize e s1) s2)) SCoerceSizeTrans
    SubCast sc0 co -> OpenNext (Is (ECast (ECoerceSize (ECast e (CoSym (CoSizeSubL co))) sc0) (CoSizeSubR co))) SCoerceSizeCast
    SubFun _ _ _ _ _ -> case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ECoerceSize e' sc)) (SCoerceSizeCong Refl st)
        OpenBlocked i act -> OpenBlocked i (Through d SizeSubCast act)
        OpenDone v -> OpenDone (VCoerceSize Refl v)
    SubDelay _ _ _ _ _ _ _ -> case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ECoerceSize e' sc)) (SCoerceSizeCong Refl st)
        OpenBlocked i act -> OpenBlocked i (Through d SizeSubCast act)
        OpenDone v -> OpenDone (VCoerceSize Refl v)
progressOpenWith sig rt g ws lr nc (EPrivateField schema@(TExists h k b) orig cur) d@(TyPrivateField trk _ _ dq _) =
    case progressOpenWith sig rt g ws lr nc cur dq of
        OpenNext (Is q') st -> OpenNext (Is (EPrivateField schema orig q')) (SSuspendScrut st)
        OpenBlocked i act -> OpenBlocked i (Through d PrivateCursor act)
        OpenDone v -> case observePackageOpen sig rt g ws lr nc h k b cur v dq of
            VisiblePackageOpen (BareWitness fieldValue) -> case cur of
                EPack _ w field -> OpenNext (Is (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur))) (SSuspendPack trk fieldValue)
            VisiblePackageOpen (CastWitness fieldValue tags) -> case cur of
                ECastR (EPack source w field) gamma -> case dq of
                    TyCastR TyPack{} _ _ -> case source of
                        TExists f k1 b1 -> case pushedParts f k1 b1 k b w field gamma of
                            Is2 w2 e2 -> OpenNext (Is (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur))) (SSuspendCast trk fieldValue tags)
progressOpenWith sig _ g _ _ _ (EObservedField schema@(TExists _ k2 b2) p end) (TyObservedField obs _ _ tr) =
    case tr of
        StarStep st _ -> case stepTarget sig g p st of Is q -> OpenNext (Is (EObservedField schema q end)) (SObservedFieldScrut st)
        StarRefl -> case obs of
            BareWitness v -> case p of EPack _ _ e -> OpenNext (Is e) (SObservedFieldPack v)
            CastWitness v tags -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 _ e2 -> OpenNext (Is e2) (SObservedFieldCast v tags)
progressOpenWith sig rt g ws lr nc (EApp f e) d@(TyApp df _) =
    case progressOpenWith sig rt g ws lr nc f df of
        OpenNext (Is f') st -> OpenNext (Is (EApp f' e)) (SAppL st)
        OpenBlocked i act -> OpenBlocked i (Through d Function act)
        OpenDone v -> fromProgress (appStepOpen sig rt g ws lr nc f e OrdinaryArrow v df)
progressOpenWith sig rt g ws lr nc (EApp f e) d@(TyAppR df _) =
    case progressOpenWith sig rt g ws lr nc f df of
        OpenNext (Is f') st -> OpenNext (Is (EApp f' e)) (SAppL st)
        OpenBlocked i act -> OpenBlocked i (Through d Function act)
        OpenDone v -> fromProgress (appStepOpen sig rt g ws lr nc f e RetainedArrow v df)
progressOpenWith sig rt g ws lr nc (ETApp e t) d@(TyTApp de _) =
    case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ETApp e' t)) (STAppL st)
        OpenBlocked i act -> OpenBlocked i (Through d TypeFunction act)
        OpenDone v -> fromProgress (tappStepOpen sig rt g ws lr nc e t v de)
progressOpenWith sig rt g ws lr nc (ECoApp f co) d@(TyCoApp df _) =
    case progressOpenWith sig rt g ws lr nc f df of
        OpenNext (Is f') st -> OpenNext (Is (ECoApp f' co)) (SCoAppL st)
        OpenBlocked i act -> OpenBlocked i (Through d CoFunction act)
        OpenDone v -> fromProgress (coappStepOpen sig rt g ws lr nc f co v df)
progressOpenWith sig rt g ws lr nc (ECoAppR f co) d@(TyCoAppR df _) =
    case progressOpenWith sig rt g ws lr nc f df of
        OpenNext (Is f') st -> OpenNext (Is (ECoAppR f' co)) (SCoAppLR st)
        OpenBlocked i act -> OpenBlocked i (Through d RepCoFunction act)
        OpenDone v -> fromProgress (rcoappStepOpen sig rt g ws lr nc f co v df)
progressOpenWith sig rt g ws lr nc (ESizeOrdApp f ev) d@(TySizeOrdApp df dev) =
    case progressOpenWith sig rt g ws lr nc f df of
        OpenNext (Is f') st -> OpenNext (Is (ESizeOrdApp f' ev)) (SSizeOrdAppL st)
        OpenBlocked i act -> OpenBlocked i (Through d SizeOrdFunction act)
        OpenDone v -> fromProgress (sizeOrdAppStepOpen sig rt g ws lr nc f ev v df dev)
progressOpenWith sig rt g ws lr nc (ESizeSubApp f sc) d@(TySizeSubApp df _) =
    case progressOpenWith sig rt g ws lr nc f df of
        OpenNext (Is f') st -> OpenNext (Is (ESizeSubApp f' sc)) (SSizeSubAppL st)
        OpenBlocked i act -> OpenBlocked i (Through d SizeSubFunction act)
        OpenDone v -> fromProgress (sizeSubAppStepOpen sig rt g ws lr nc f sc v df)
progressOpenWith sig rt g ws lr nc (EForce j ev d0) d@(TyForce dd _ _) =
    case progressOpenWith sig rt g ws lr nc d0 dd of
        OpenNext (Is d') st -> OpenNext (Is (EForce j ev d')) (SForceCong st)
        OpenBlocked i act -> OpenBlocked i (Through d ForceScrut act)
        OpenDone v -> fromProgress (forceStepOpen sig rt g ws lr nc j ev d0 v dd)
progressOpenWith sig rt g ws lr nc (ECaseMatch e r m u) d@(TyCaseMatch de _ _ _) =
    case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ECaseMatch e' r m u)) (SCaseMatchScrut st)
        OpenBlocked i act -> OpenBlocked i (Through d MatchScrut act)
        OpenDone v -> fromProgress (matchStepOpen sig rt g ws lr nc e m u v de)
progressOpenWith sig rt g ws lr nc (ECaseSolo e arm) d@(TyCaseSolo _ de _ _) =
    case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ECaseSolo e' arm)) (SCaseSoloScrut st)
        OpenBlocked i act -> OpenBlocked i (Through d SoloScrut act)
        OpenDone v -> case selectSoloValue sig rt g ws lr nc e arm v de of
            SoloSelection selected step -> OpenNext (Is selected) step
progressOpenWith sig rt g ws lr nc (EIntAdd w a b) d@(TyIntAdd da db) =
    case progressOpenWith sig rt g ws lr nc a da of
        OpenNext (Is a') st -> OpenNext (Is (EIntAdd w a' b)) (SIntAddLeft (FieldReduces st))
        OpenBlocked i act -> OpenBlocked i (Through d IntAddLeft act)
        OpenDone v -> case observeIntOpen sig rt g ws lr nc a v da of
            IntMoves (Is a') s -> OpenNext (Is (EIntAdd w a' b)) (SIntAddLeft s)
            IntReady (Is x) -> case progressOpenWith sig rt g ws lr nc b db of
                OpenNext (Is b') st -> OpenNext (Is (EIntAdd w a b')) (SIntAddRight (FieldReduces st))
                OpenBlocked i act -> OpenBlocked i (Through d (IntAddRight (Is x) Refl) act)
                OpenDone vb -> case observeIntOpen sig rt g ws lr nc b vb db of
                    IntMoves (Is b') s -> OpenNext (Is (EIntAdd w a b')) (SIntAddRight s)
                    IntReady (Is y) -> OpenNext (Is (ELit (LInt (addMachineInt w x y)))) SIntAddValues
progressOpenWith sig rt g ws lr nc (ECaseLit e r ks arms def) d@(TyCaseLit de _ _ _ _) =
    case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ECaseLit e' r ks arms def)) (SCaseLitScrut st)
        OpenBlocked i act -> OpenBlocked i (Through d LiteralScrut act)
        OpenDone v -> fromProgress (literalStepOpen sig rt g ws lr nc e ks arms def v de)
progressOpenWith sig rt g ws lr nc (ECase q e r alts) d@(TyCase _ de l@(LookupAlg l' _) ka _ ok) =
    case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ECase q e' r alts)) (SCaseScrut st)
        OpenBlocked i act -> OpenBlocked i (Through d CaseScrut act)
        OpenDone v -> case conPartsKArgs l' (typeOfD sig g e de) ka of
            Is2 d0 ts -> fromProgress (caseStepOpen sig rt g ws lr nc q d0 ts e r alts v de l ok)
progressOpenWith sig rt g ws lr nc (ECaseR q i e co r alts) d@(TyCaseR _ de _ _ l@(LookupAlg l' _) ka _ ok) =
    case progressOpenWith sig rt g ws lr nc e de of
        OpenNext (Is e') st -> OpenNext (Is (ECaseR q i e' (CoTrans co (CoStep e e')) r alts)) (SCaseRScrut st)
        OpenBlocked idx act -> OpenBlocked idx (Through d RetainedScrut act)
        OpenDone v -> case conPartsKArgs l' (typeOfD sig g e de) ka of
            Is2 d0 ts -> fromProgress (caseRStepOpen sig rt g ws lr nc q d0 ts i e co r alts v de l ok)
progressOpenWith sig rt g ws lr nc (EUnpackCase schema@(TExists h k2 b2) p r arms) d@(TyUnpackCase _ _ _ dp _ _ _ _) =
    case progressOpenWith sig rt g ws lr nc p dp of
        OpenNext (Is p') st -> OpenNext (Is (EUnpackCase schema p' r arms)) (SOpenCaseScrut st)
        OpenBlocked i act -> OpenBlocked i (Through d PackageScrut act)
        OpenDone v -> fromProgress (openPackageCaseOpen sig rt g ws lr nc h k2 b2 p r arms v dp)
progressOpenWith sig rt g ws lr nc (EUnpackNested schema@(TExists h k2 b2) p r arms) d@(TyUnpackNested _ _ _ dp _ _ _ _) =
    case progressOpenWith sig rt g ws lr nc p dp of
        OpenNext (Is p') st -> OpenNext (Is (EUnpackNested schema p' r arms)) (SNestedScrut st)
        OpenBlocked i act -> OpenBlocked i (Through d NestedScrut act)
        OpenDone v -> fromProgress (openNestedPackageOpen sig rt g ws lr nc h k2 b2 p r arms v dp)
progressOpenWith sig rt g ws lr nc (EObservedCase schema@(TExists h k2 b2) orig p r arms) d@(TyObservedCase _ _ _ _ dp _ _ _ _ _) =
    case progressOpenWith sig rt g ws lr nc p dp of
        OpenNext (Is p') st -> OpenNext (Is (EObservedCase schema orig p' r arms)) (SObservedScrut st)
        OpenBlocked i act -> OpenBlocked i (Through d ObservedScrut act)
        OpenDone val -> case observePackageOpen sig rt g ws lr nc h k2 b2 p val dp of
            VisiblePackageOpen (BareWitness v) -> case p of EPack _ w e -> OpenNext (Is (ECase TMultMany e r (openPackArms w (EObservedField schema orig p) arms))) (SObservedPack v)
            VisiblePackageOpen (CastWitness v tags) -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 w2 e2 -> OpenNext (Is (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig p) arms))) (SObservedCast v tags)
progressOpenWith sig rt g ws lr nc (ECon d i ts ord xs kos es) dty@(TyCon (LookupAlg ld alg) lc _ ok) =
    case alg of
        AlgInd -> case lookupVal sig ld of
            Is (MkDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) -> case strictFieldProgressOpen sig rt g ws lr nc slots es ok of
                    OFReady readyE -> OpenDone (VCon readyE)
                    OFNext (Is fs) st -> OpenNext (Is (ECon d i ts ord xs kos fs)) (SConField st)
                    OFBlocked idx fld act -> OpenBlocked idx (Through dty (PrimitiveField fld) act)
        AlgCo -> case lookupVal sig ld of
            Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) -> case strictFieldProgressOpen sig rt g ws lr nc slots es ok of
                    OFReady readyE -> OpenDone (VCon readyE)
                    OFNext (Is fs) st -> OpenNext (Is (ECon d i ts ord xs kos fs)) (SConField st)
                    OFBlocked idx fld act -> OpenBlocked idx (Through dty (PrimitiveField fld) act)

-- | Every open expression in a coercion-free context is a value, steps, or is blocked on an active free variable.
progressOpen ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    OpenProgress sig g e a
progressOpen sig g ws nc e de = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> progressOpenWith sig rt g ws lr nc e de
