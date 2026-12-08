{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Progress for the second kernel: a closed typed expression is a value or
takes a step. The step relation is in "DHCore.Dep.Step". The push of a cast
into a constructor needs consistency ("DHCore.Dep.Complete"): the right
type of the coercion is a datatype type, and its coercion derivation supplies
the target spine.
-}
module DHCore.Dep.Eval (
    Progress (..),
    VisiblePackage (..),
    observePackage (..),
    progress (..),
    IsVanilla (..),
    altsRVanilla,
    slotsNoEx,
    slotsNoEq,
    Picked (..),
    pickAlt,
    pickAltR,
) where

import DHCore.Dep.Complete (
    ClosedFunSpine (..),
    JoinCon (..),
    NonMatchHead (..),
    NonMultHead (..),
    NonPrimHead (..),
    absurdClosedWith,
    closedConWith,
    closedFunSpine,
    rClosedAllNotCoArr,
    rClosedAllNotCoArrR,
    rClosedAllNotPi,
    rClosedAllSameKind,
    rClosedArrNotAll,
    rClosedArrNotCoArr,
    rClosedArrNotCoArrR,
    rClosedCoArrRoles,
    rClosedDataEq,
    rClosedDataNotAll,
    rClosedDataNotArr,
    rClosedDataNotCoArr,
    rClosedDataNotCoArrR,
    rClosedDataNotExists,
    rClosedDataNotMatch,
    rClosedDataNotMult,
    rClosedDataNotPi,
    rClosedDataNotPrim,
    rClosedExistsNotAll,
    rClosedExistsNotArr,
    rClosedExistsNotCoArr,
    rClosedExistsNotCoArrR,
    rClosedExistsNotPi,
    rClosedMatchNotHead,
    rClosedMultNotHead,
    rClosedPiNotCoArr,
    rClosedPiNotCoArrR,
    rClosedPrimEq,
    rClosedPrimNotHead,
    tConSpineAccCast,
 )
import DHCore.Dep.Context
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.Preserve.Inversion (SplitAppKind (..), splitAppKind)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (retFunction)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles, inferLeastRoles)
import DHCore.Dep.Sig (FieldsOf (..), RoleTable, lookupUnique, slotOrder (..))
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (Tri (..), tri, triGtToLt)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A closed typed expression is a value or takes a step.
data Progress (sig :: Sig) (e :: Expr) where
    Done :: Value sig [] e -> Progress sig e
    Next :: foreach (e' :: Expr) -> Step sig [] e e' -> Progress sig e

-- | Progress for closed well-typed expressions.
progress ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Progress sig e
progress sig ws e d = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> progressWith sig ws rt lr e d

-- | Progress given the signature's inferred least sound role table.
progressWith ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Progress sig e
progressWith _ _ _ _ (EVar _) (TyVar l) = case l of {}
progressWith _ _ _ _ (EVar _) (TyVarR l) = case l of {}
progressWith _ _ _ _ (EVar _) (TyVarTR l) = case l of {}
progressWith _ _ _ _ (EMatch _) TyMatch = Done VMatch
progressWith _ _ _ _ EMultOne TyMultOne = Done VMultOne
progressWith _ _ _ _ EMultMany TyMultMany = Done VMultMany
progressWith _ _ _ _ (EMultMul _ _) (TyMultMul _ _) = Done VMultMul
progressWith _ _ _ _ (ELam _ _ _ _) _ = Done VLam
progressWith _ _ _ _ (ELit _) TyLit = Done VLit
progressWith _ _ _ _ (ELamR _ _ _ _ _) _ = Done VLamR
progressWith _ _ _ _ (ETLam _ _ _) _ = Done VTLam
progressWith _ _ _ _ (ECoLam _ _ _) _ = Done VCoLam
progressWith _ _ _ _ (ECoLamR _ _ _) _ = Done VCoLamR
progressWith sig ws rt lr (ECon d i ts ord xs kos es) (TyCon ld lc _ ok) = case lookupVal sig ld of
    Is (MkDecl _ cs) -> case lookupVal cs lc of
        Is (MkCon slots) -> case strictFieldProgress sig ws rt lr slots es ok of
            AllReady ready -> Done (VCon ready)
            NextField (Is fs) st -> Next (ECon d i ts ord xs kos fs) (SConField st)
progressWith _ _ _ _ (EUnpack _ schema@(TExists _ _ _) p _ body) (TyUnpack _ trk _ _ _) = Next (openPackBody (THidden p) (EPrivateField schema p p) body) (SUnpack trk)
progressWith sig ws rt lr (EPrivateField schema@(TExists h k b) orig cur) (TyPrivateField trk _ _ dq _) = case progressWith sig ws rt lr cur dq of
    Next q' st -> Next (EPrivateField schema orig q') (SSuspendScrut st)
    Done v -> case observePackage sig rt ws lr h k b cur v dq of
        VisiblePackage (BareWitness fieldValue) -> case cur of
            EPack _ w field -> Next (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur)) (SSuspendPack trk fieldValue)
        VisiblePackage (CastWitness fieldValue tags) -> case cur of
            ECastR (EPack source w field) gamma -> case dq of
                TyCastR TyPack{} _ _ -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k b w field gamma of
                        Is2 w2 e2 -> Next (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur)) (SSuspendCast trk fieldValue tags)
progressWith sig ws rt lr (EObservedCase schema@(TExists h k2 b2) orig p r arms) (TyObservedCase _ _ _ _ dp _ _ _ _ _) =
    case progressWith sig ws rt lr p dp of
        Next p2 st -> Next (EObservedCase schema orig p2 r arms) (SObservedScrut st)
        Done val -> case observePackage sig rt ws lr h k2 b2 p val dp of
            VisiblePackage (BareWitness v) -> case p of EPack _ w e -> Next (ECase TMultMany e r (openPackArms w (EObservedField schema orig p) arms)) (SObservedPack v)
            VisiblePackage (CastWitness v tags) -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 w2 e2 -> Next (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig p) arms)) (SObservedCast v tags)
progressWith sig _ _ _ (EObservedField schema@(TExists _ k2 b2) p end) (TyObservedField obs _ _ tr) =
    case tr of
        StarStep st _ -> case stepTarget sig [] p st of Is q -> Next (EObservedField schema q end) (SObservedFieldScrut st)
        StarRefl -> case obs of
            BareWitness v -> case p of EPack _ _ e -> Next e (SObservedFieldPack v)
            CastWitness v tags -> case p of
                ECastR (EPack (TExists f k1 b1) w e) co -> case pushedParts f k1 b1 k2 b2 w e co of
                    Is2 _ e2 -> Next e2 (SObservedFieldCast v tags)
progressWith sig ws rt lr (EUnpackNested schema@(TExists h k2 b2) p r arms) (TyUnpackNested _ _ _ dp _ _ _ _) =
    case progressWith sig ws rt lr p dp of
        Next p' st -> Next (EUnpackNested schema p' r arms) (SNestedScrut st)
        Done v -> openNestedPackage sig rt ws lr h k2 b2 p r arms v dp
progressWith sig ws rt lr (EUnpackCase schema@(TExists h k2 b2) p r arms) (TyUnpackCase _ _ _ dp _ _ _ _) =
    case progressWith sig ws rt lr p dp of
        Next p' st -> Next (EUnpackCase schema p' r arms) (SOpenCaseScrut st)
        Done v -> openPackageCase sig rt ws lr h k2 b2 p r arms v dp
progressWith _ _ _ _ (EUnpackPack _ _ w payload body) _ = Next (openPackBody w payload body) SUnpackPack
progressWith sig ws rt lr (EPack schema w e) (TyPack _ _ de) = case progressWith sig ws rt lr e de of
    Next e' st -> Next (EPack schema w e') (SPackCong st)
    Done v -> Done (VPack v)
progressWith sig ws rt lr (EApp f e) (TyApp df _) = case progressWith sig ws rt lr f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStep sig rt ws lr f e OrdinaryArrow v df
progressWith sig ws rt lr (EApp f e) (TyAppR df _) = case progressWith sig ws rt lr f df of
    Next f' s -> Next (EApp f' e) (SAppL s)
    Done v -> appStep sig rt ws lr f e RetainedArrow v df
progressWith sig ws rt lr (ETApp e t) (TyTApp de _) = case progressWith sig ws rt lr e de of
    Next e' s -> Next (ETApp e' t) (STAppL s)
    Done v -> tappStep sig rt ws lr e t v de
progressWith sig ws rt lr (ECoApp f co) (TyCoApp df _) = case progressWith sig ws rt lr f df of
    Next f' s -> Next (ECoApp f' co) (SCoAppL s)
    Done v -> coappStep sig rt ws lr f co v df
progressWith sig ws rt lr (ECoAppR f co) (TyCoAppR df _) = case progressWith sig ws rt lr f df of
    Next f' s -> Next (ECoAppR f' co) (SCoAppLR s)
    Done v -> rcoappStep sig rt ws lr f co v df
progressWith sig ws rt lr (ECast e co) (TyCast de dco kt) = case castView e of
    NotCast eq -> case progressWith sig ws rt lr e de of
        Next e' s -> Next (ECast e' co) (SCastCong eq s)
        Done v -> castStep sig rt ws lr e co v de dco (LiftedResult kt)
    IsNomCast v c1 -> Next (ECast v (CoTrans c1 co)) SCastTrans
    IsRepCast v r1 -> Next (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressWith sig ws rt lr (ECast e co) (TyCastPrim de dco) = case castView e of
    NotCast eq -> case progressWith sig ws rt lr e de of
        Next e' s -> Next (ECast e' co) (SCastCong eq s)
        Done v -> castStep sig rt ws lr e co v de dco PrimitiveResult
    IsNomCast v c1 -> Next (ECast v (CoTrans c1 co)) SCastTrans
    IsRepCast v r1 -> Next (ECastR v (RCoTrans r1 (RCoSub co))) SCastNomR
progressWith sig ws rt lr (ECastR e rco) (TyCastR de drco kt) = case castView e of
    NotCast eq -> case progressWith sig ws rt lr e de of
        Next e' s -> Next (ECastR e' rco) (SCastRCong eq s)
        Done v -> castRStep sig rt ws lr e rco v de drco (LiftedResult kt)
    IsNomCast v c1 -> Next (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
    IsRepCast v r1 -> Next (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressWith sig ws rt lr (ECastR e rco) (TyCastRPrim de drco) = case castView e of
    NotCast eq -> case progressWith sig ws rt lr e de of
        Next e' s -> Next (ECastR e' rco) (SCastRCong eq s)
        Done v -> castRStep sig rt ws lr e rco v de drco PrimitiveResult
    IsNomCast v c1 -> Next (ECastR v (RCoTrans (RCoSub c1) rco)) SCastRNom
    IsRepCast v r1 -> Next (ECastR v (RCoTrans r1 rco)) SCastRTrans
progressWith sig ws rt lr (ESubMult e sc) (TySubMult de _) = case sc of
    SMCoRefl _ -> Next e SSubMultRefl
    SMCoTrans c1 c2 -> Next (ESubMult (ESubMult e c1) c2) SSubMultTrans
    SMCoOne _ _ _ _ _ -> case progressWith sig ws rt lr e de of
        Next e' s -> Next (ESubMult e' sc) (SSubMultCong Refl s)
        Done v -> Done (VSubMult Refl v)
    SMCoArr _ _ _ _ _ -> case progressWith sig ws rt lr e de of
        Next e' s -> Next (ESubMult e' sc) (SSubMultCong Refl s)
        Done v -> Done (VSubMult Refl v)
    SMCoAll _ _ _ _ -> case progressWith sig ws rt lr e de of
        Next e' s -> Next (ESubMult e' sc) (SSubMultCong Refl s)
        Done v -> Done (VSubMult Refl v)
    SMCoPi _ _ _ _ _ -> case progressWith sig ws rt lr e de of
        Next e' s -> Next (ESubMult e' sc) (SSubMultCong Refl s)
        Done v -> Done (VSubMult Refl v)
progressWith sig ws rt lr (ECaseLit e r keys arms def) (TyCaseLit de _ _ _ _) = case progressWith sig ws rt lr e de of
    Next e' st -> Next (ECaseLit e' r keys arms def) (SCaseLitScrut st)
    Done v -> literalStep sig rt ws lr e keys arms def v de
progressWith sig ws rt lr (ECaseMatch e r m u) (TyCaseMatch de _ _ _) = case progressWith sig ws rt lr e de of
    Next e' st -> Next (ECaseMatch e' r m u) (SCaseMatchScrut st)
    Done v -> matchStep sig rt ws lr e m u v de
progressWith sig ws rt lr (ECase q e r alts) (TyCase _ de l ka _ ok) = case progressWith sig ws rt lr e de of
    Next e' s -> Next (ECase q e' r alts) (SCaseScrut s)
    Done v -> case conPartsKArgs l (typeOfD sig [] e de) ka of
        Is2 d ts -> caseStep sig rt ws lr q d ts e r alts v de l ok
progressWith sig ws rt lr (ECaseR q i e co r alts) (TyCaseR _ de _ _ l ka _ ok) = case progressWith sig ws rt lr e de of
    Next e' s -> Next (ECaseR q i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut s)
    Done v -> case conPartsKArgs l (typeOfD sig [] e de) ka of
        Is2 d ts -> caseRStep sig rt ws lr q d ts i e co r alts v de l ok
progressWith _ _ _ _ (ELet _ _ e b) _ = Next (substE Zero (termRepl e) b) SLet
progressWith _ _ _ _ (EFix a e) _ = Next (substE Zero (termRepl (EFix a e)) e) SFix
progressWith sig ws rt lr (EAbsurd _ co) (TyAbsurd dco ap _) = absurdClosedWith sig rt ws lr co dco ap
progressWith _ _ _ _ (ETy _) d = case d of {}

-- | Select the arm for a closed matchability value.
matchStep ::
    forall r.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (m :: Expr) (u :: Expr) ->
    Value sig [] e -> HasType sig [] e TMatchability -> Progress sig (ECaseMatch e r m u)
matchStep _ _ _ _ (EMatch Matchable) m _ VMatch TyMatch = Next m SCaseMatchM
matchStep _ _ _ _ (EMatch Unmatchable) _ u VMatch TyMatch = Next u SCaseMatchU
matchStep _ _ _ _ _ _ _ VMultOne d = case d of {}
matchStep _ _ _ _ _ _ _ VMultMany d = case d of {}
matchStep _ _ _ _ _ _ _ VMultMul d = case d of {}
matchStep _ _ _ _ _ _ _ VLit d = case d of {}
matchStep _ _ _ _ _ _ _ VLam d = case d of {}
matchStep sig _ _ _ (ELamR tm vis mp a body) _ _ VLamR d = case retainedLambdaHead sig tm vis mp a body d of {}
matchStep _ _ _ _ _ _ _ VTLam d = case d of {}
matchStep _ _ _ _ _ _ _ VCoLam d = case d of {}
matchStep _ _ _ _ _ _ _ VCoLamR d = case d of {}
matchStep _ _ _ _ _ _ _ (VPack _) d = case d of {}
matchStep _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
matchStep _ _ _ _ (ECon d _ ts _ _ _ _) _ _ (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
matchStep sig rt ws lr (ECastR v rco) m u (VCastR crv) (TyCastR dv d _) = case crv of
    CRVLit -> case dv of TyLit -> rClosedPrimNotHead sig rt rco ws lr d NPMatchability
    CRVMatch -> case v of
        EMatch Matchable -> Next m SCaseMatchCastM
        EMatch Unmatchable -> Next u SCaseMatchCastU
    CRVMultOne -> case dv of TyMultOne -> rClosedMultNotHead sig rt rco ws lr d NMuMatchability
    CRVMultMany -> case dv of TyMultMany -> rClosedMultNotHead sig rt rco ws lr d NMuMatchability
    CRVMultMul -> case dv of TyMultMul{} -> rClosedMultNotHead sig rt rco ws lr d NMuMatchability
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMArr
            SMArr{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMArr
            SMAll{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMAll
            SMPi{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMPi
    CRVLam LVLam -> case dv of TyLam{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHead sig tm vis mp a body dv of
            OrdinaryArrow -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMArr
            RetainedArrow -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMPi
    CRVLam LVTLam -> case dv of TyTLam{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMAll
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMCoArr
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMCoArrR
    CRVPack _ -> case dv of TyPack{} -> rClosedMatchNotHead sig rt (RCoSym rco) ws lr (RCSym d) NMExists
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rClosedDataNotMatch sig rt rco tc ts ws lr l d
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rClosedDataNotMatch sig rt rco tc ts ws lr l d

-- | A closed primitive value exposes its literal, including through a cast.
literalStep ::
    forall r p.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (keys :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    Value sig [] e -> HasType sig [] e (TPrim p) -> Progress sig (ECaseLit e r keys arms def)
literalStep sig rt ws lr e keys arms def v de = case primitiveObservation sig rt ws lr e v de of
    Observed (Is l) -> Next (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)) SLitCase
    Reduces _ (FieldReduces st) -> valueNoStep v st
    Reduces (Is (ELit l)) (FieldDropsCast drco) -> Next (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)) (SLitCaseCast drco)

-- | Closed primitive values have a literal observation.
primitiveObservation ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (e :: Expr) -> Value sig [] e -> HasType sig [] e (TPrim p) -> Observation ELit (PrimFieldReduction sig []) e
primitiveObservation _ _ _ _ (ELit l) VLit TyLit = Observed (Is l)
primitiveObservation _ _ _ _ _ VMatch d = case d of {}
primitiveObservation _ _ _ _ _ VMultOne d = case d of {}
primitiveObservation _ _ _ _ _ VMultMany d = case d of {}
primitiveObservation _ _ _ _ _ VMultMul d = case d of {}
primitiveObservation _ _ _ _ _ VLam d = case d of {}
primitiveObservation sig _ _ _ (ELamR tm vis mp a body) VLamR d = case retainedLambdaHead sig tm vis mp a body d of {}
primitiveObservation _ _ _ _ _ VTLam d = case d of {}
primitiveObservation _ _ _ _ _ VCoLam d = case d of {}
primitiveObservation _ _ _ _ _ VCoLamR d = case d of {}
primitiveObservation _ _ _ _ _ (VPack _) d = case d of {}
primitiveObservation _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
primitiveObservation _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
primitiveObservation _ _ _ _ _ (VCastR _) (TyCastR _ _ kt) = case kt of {}
primitiveObservation sig rt ws lr (ECastR v rco) (VCastR crv) (TyCastRPrim dv d) = case crv of
    CRVMatch -> case dv of TyMatch -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPMatchability
    CRVMultOne -> case dv of TyMultOne -> rClosedMultNotHead sig rt rco ws lr d NMuPrim
    CRVMultMany -> case dv of TyMultMany -> rClosedMultNotHead sig rt rco ws lr d NMuPrim
    CRVMultMul -> case dv of TyMultMul{} -> rClosedMultNotHead sig rt rco ws lr d NMuPrim
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPArr
            SMArr{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPArr
            SMAll{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPAll
            SMPi{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPPi
    CRVLit -> case v of
        ELit l -> case dv of
            TyLit -> case rClosedPrimEq sig rt rco ws lr d of
                Refl -> Reduces (Is (ELit l)) (FieldDropsCast d)
    CRVLam LVLam -> case dv of TyLam{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPArr
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHead sig tm vis mp a body dv of
            OrdinaryArrow -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPArr
            RetainedArrow -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPPi
    CRVLam LVTLam -> case dv of TyTLam{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPAll
    CRVLam LVCoLam -> case dv of TyCoLam{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPCoArr
    CRVLam LVCoLamR -> case dv of TyCoLamR{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPCoArrR
    CRVPack _ -> case dv of TyPack{} -> rClosedPrimNotHead sig rt (RCoSym rco) ws lr (RCSym d) NPExists
    CRVNew _ _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rClosedDataNotPrim sig rt rco tc ts ws lr l d
    CRVCast _ _ _ -> case v of
        ECon tc _ ts _ _ _ _ -> case dv of
            TyCon l _ _ _ -> rClosedDataNotPrim sig rt rco tc ts ws lr l d

-- | Evaluate the first strict primitive field before the constructor is observed.
strictFieldProgress ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (rt :: RoleTable) ->
    LeastRoles sig rt ->
    foreach (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig [] slots xs kos es env ->
    FieldProgress ELit (PrimFieldReduction sig []) (slotOrder slots) es
strictFieldProgress _ _ _ _ [] [] SlotsNil = AllReady ReadyEnd
strictFieldProgress sig ws rt lr (SEx k : slots) es (SlotsEx _ rest) = case k of
    KType -> skipErased EraseTy (strictFieldProgress sig ws rt lr slots es rest)
    KUnboxed _ -> skipErased EraseTy (strictFieldProgress sig ws rt lr slots es rest)
    KTy _ -> skipErased EraseTyK (strictFieldProgress sig ws rt lr slots es rest)
    KFun _ _ _ -> skipErased EraseTyArr (strictFieldProgress sig ws rt lr slots es rest)
    KCoFun _ _ _ -> skipErased EraseTyArr (strictFieldProgress sig ws rt lr slots es rest)
strictFieldProgress sig ws rt lr (SEq _ : slots) es (SlotsEq _ rest) = skipErased EraseCo (strictFieldProgress sig ws rt lr slots es rest)
strictFieldProgress sig ws rt lr (SEqR _ : slots) es (SlotsEqR _ rest) = skipErased EraseCo (strictFieldProgress sig ws rt lr slots es rest)
strictFieldProgress sig ws rt lr (SField _ _ : slots) (e : es) (SlotsField _ rest) = skipLazy e LazyTm (strictFieldProgress sig ws rt lr slots es rest)
strictFieldProgress sig ws rt lr (SPrimField _ : slots) (e : es) (SlotsPrim de rest) =
    case progressWith sig ws rt lr e de of
        Next v st -> NextField (Is (v : es)) (FieldHere (FieldReduces st))
        Done value -> case primitiveObservation sig rt ws lr e value de of
            Observed (Is l) -> skipLiteral l e Refl (strictFieldProgress sig ws rt lr slots es rest)
            Reduces (Is v) st -> NextField (Is (v : es)) (FieldHere st)

-- | 'NoConSpine' cannot equal 'IsConSpine'.
absurdConSpine :: NoConSpine :~: IsConSpine d ts -> a
absurdConSpine eq = case eq of {}

-- | The function types eliminated by a term application.
type FunctionHead :: Ty -> Type
data FunctionHead t where
    OrdinaryArrow :: FunctionHead (TArr tm mf mp a b)
    RetainedArrow :: FunctionHead (TPi tm vis mp a b)

-- | Recover the normalized function head of a closed retained lambda.
retainedLambdaHead ::
    foreach (sig :: Sig) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) ->
    HasType sig [] (ELamR tm vis mp a body) t ->
    FunctionHead t
retainedLambdaHead sig tm vis mp a body (TyLamR _ _ _ db) = case typeOfD sig [ERet a] body db of
    Is b -> case retFunction tm vis mp a b of
        OrdinaryFun -> OrdinaryArrow
        RetainedFun -> RetainedArrow

-- | Apply a function value. The runtime lambda determines its beta rule.
appStep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (f :: Expr) (e :: Expr) ->
    FunctionHead t ->
    Value sig [] f ->
    HasType sig [] f t ->
    Progress sig (EApp f e)
appStep _ _ _ _ (ELam _ _ _ body) e _ VLam _ = Next (substE Zero (termRepl e) body) SBeta
appStep _ _ _ _ (ELamR _ _ _ _ body) e _ VLamR _ = Next (substE Zero (termRepl e) body) SBetaR
appStep _ _ _ _ _ _ target VTLam TyTLam{} = case target of {}
appStep _ _ _ _ _ _ target VCoLam TyCoLam{} = case target of {}
appStep _ _ _ _ _ _ target VCoLamR TyCoLamR{} = case target of {}
appStep _ _ _ _ _ _ target (VPack _) TyPack{} = case target of {}
appStep _ _ _ _ _ _ target VMatch TyMatch = case target of {}
appStep _ _ _ _ _ _ target VMultOne TyMultOne = case target of {}
appStep _ _ _ _ _ _ target VMultMany TyMultMany = case target of {}
appStep _ _ _ _ _ _ target VMultMul TyMultMul{} = case target of {}
appStep _ _ _ _ _ _ target VLit TyLit = case target of {}
appStep _ _ _ _ (ESubMult v sc) e target (VSubMult eq vv) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> Next (EApp v e) (SSubMultAppOne vv)
    SMArr{} -> case sc of SMCoArr _ _ _ sc1 sc2 -> Next (ESubMult (EApp v (ESubMult e sc1)) sc2) (SSubMultAppArr vv)
    SMPi{} -> case sc of SMCoPi _ _ _ _ sc2 -> Next (ESubMult (EApp v e) (substSubMultCo Zero (termRepl e) sc2)) (SSubMultAppPi vv)
    SMAll{} -> case target of {}
appStep _ _ _ _ (ECon d _ ts _ _ _ _) _ target (VCon _) TyCon{} = case target of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
appStep _ _ _ _ _ _ target (VCastR _) TyCastRPrim{} = case target of {}
appStep sig rt ws lr (ECastR v rco) e target (VCastR crv) (TyCastR dv drco _) =
    appCastRStep sig rt ws lr v rco e target crv dv drco

{- | Push an application through a cast of a lambda. A cast of a different
value cannot have a function target in a closed, well-formed signature.
-}
appCastRStep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (e :: Expr) ->
    FunctionHead t2 ->
    CastRValue sig [] v rco ->
    HasType sig [] v t1 ->
    RCoHas sig [] rco t1 t2 ->
    Progress sig (EApp (ECastR v rco) e)
appCastRStep _ _ _ _ v rco e _ (CRVLam LVLam) _ _ =
    Next (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) SPushRApp
appCastRStep _ _ _ _ v rco e _ (CRVLam LVLamR) _ _ =
    Next (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) SPushRAppR
appCastRStep sig rt ws lr v rco e target (CRVSubMult eq vv) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> Next (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMOne vv)
    SMArr{} -> Next (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMArr vv)
    SMPi{} -> Next (ECastR (EApp v (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (SPushRAppSM FSMPi vv)
    SMAll{} -> case rcoEnds sig [] rco drco of
        Is2 (TAll _ _ k b1) t2 -> case target of
            OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rClosedArrNotAll sig rt (RCoSym rco) a b k b1 ws lr (RCSym drco)
            RetainedArrow -> case t2 of TPi _ _ _ a b -> rClosedAllNotPi sig rt rco k b1 a b ws lr drco
appCastRStep sig rt ws lr _ rco _ target (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig [] rco drco of
    Is2 (TAll _ _ k b1) t2 -> case target of
        OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rClosedArrNotAll sig rt (RCoSym rco) a b k b1 ws lr (RCSym drco)
        RetainedArrow -> case t2 of TPi _ _ _ a b -> rClosedAllNotPi sig rt rco k b1 a b ws lr drco
appCastRStep sig rt ws lr _ rco _ target (CRVLam LVCoLam) TyCoLam{} drco = case rcoEnds sig [] rco drco of
    Is2 (TCoArr x y b1) t2 -> case target of
        OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rClosedArrNotCoArr sig rt (RCoSym rco) a b x y b1 ws lr (RCSym drco)
        RetainedArrow -> case t2 of TPi _ _ _ a b -> rClosedPiNotCoArr sig rt (RCoSym rco) a b x y b1 ws lr (RCSym drco)
appCastRStep sig rt ws lr _ rco _ target (CRVLam LVCoLamR) TyCoLamR{} drco = case rcoEnds sig [] rco drco of
    Is2 (TCoArrR x y b1) t2 -> case target of
        OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rClosedArrNotCoArrR sig rt (RCoSym rco) a b x y b1 ws lr (RCSym drco)
        RetainedArrow -> case t2 of TPi _ _ _ a b -> rClosedPiNotCoArrR sig rt (RCoSym rco) a b x y b1 ws lr (RCSym drco)
appCastRStep sig rt ws lr _ rco _ target CRVMatch TyMatch drco = case target of
    OrdinaryArrow -> rClosedMatchNotHead sig rt rco ws lr drco NMArr
    RetainedArrow -> rClosedMatchNotHead sig rt rco ws lr drco NMPi
appCastRStep sig rt ws lr _ rco _ target CRVMultOne TyMultOne drco = case target of
    OrdinaryArrow -> rClosedMultNotHead sig rt rco ws lr drco NMuArr
    RetainedArrow -> rClosedMultNotHead sig rt rco ws lr drco NMuPi
appCastRStep sig rt ws lr _ rco _ target CRVMultMany TyMultMany drco = case target of
    OrdinaryArrow -> rClosedMultNotHead sig rt rco ws lr drco NMuArr
    RetainedArrow -> rClosedMultNotHead sig rt rco ws lr drco NMuPi
appCastRStep sig rt ws lr _ rco _ target CRVMultMul TyMultMul{} drco = case target of
    OrdinaryArrow -> rClosedMultNotHead sig rt rco ws lr drco NMuArr
    RetainedArrow -> rClosedMultNotHead sig rt rco ws lr drco NMuPi
appCastRStep sig rt ws lr _ rco _ target CRVLit TyLit drco = case target of
    OrdinaryArrow -> rClosedPrimNotHead sig rt rco ws lr drco NPArr
    RetainedArrow -> rClosedPrimNotHead sig rt rco ws lr drco NPPi
appCastRStep sig rt ws lr _ rco _ target (CRVPack _) TyPack{} drco = case target of
    OrdinaryArrow -> rClosedExistsNotArr sig rt rco ws lr drco
    RetainedArrow -> rClosedExistsNotPi sig rt rco ws lr drco
appCastRStep sig rt ws lr (ECon d _ ts _ _ _ _) rco _ target _ (TyCon l _ _ _) drco = case rcoEnds sig [] rco drco of
    Is2 _ t2 -> case target of
        OrdinaryArrow -> case t2 of TArr _ _ _ a b -> rClosedDataNotArr sig rt rco d ts a b ws lr l drco
        RetainedArrow -> case t2 of TPi _ _ _ a b -> rClosedDataNotPi sig rt rco d ts a b ws lr l drco

-- | Canonical forms at a universal type.
tappStep ::
    forall tm mf k b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (t :: Ty) ->
    Value sig [] e ->
    HasType sig [] e (TAll tm mf k b) ->
    Progress sig (ETApp e t)
tappStep _ _ _ _ e t VTLam _ = case e of
    ETLam _ _ body -> Next (substE Zero (typeRepl t) body) STBeta
tappStep _ _ _ _ _ _ VLam d = case d of {}
tappStep sig _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHead sig tm vis mp a body d of {}
tappStep _ _ _ _ _ _ VCoLam d = case d of {}
tappStep _ _ _ _ _ _ VCoLamR d = case d of {}
tappStep _ _ _ _ e _ (VCon _) TyCon{} = case e of
    ECon d _ ts _ _ _ _ -> absurdConSpine (tConSpineConApp d ts)
tappStep _ _ _ _ _ _ (VPack _) d = case d of {}
tappStep _ _ _ _ _ _ VMatch d = case d of {}
tappStep _ _ _ _ _ _ VMultOne d = case d of {}
tappStep _ _ _ _ _ _ VMultMany d = case d of {}
tappStep _ _ _ _ _ _ VMultMul d = case d of {}
tappStep _ _ _ _ _ _ VLit d = case d of {}
tappStep _ _ _ _ (ESubMult v sc) t (VSubMult eq vv) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMAll{} -> case sc of SMCoAll _ _ _ sc2 -> Next (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc2)) (SSubMultTApp vv)
tappStep sig rt ws lr e t (VCastR crv) (TyCastR dv drco _) = case e of
    ECastR v rco -> tappCastRStep sig rt ws lr v rco t crv dv drco

-- | Type application of a representational-cast value at a universal type.
tappCastRStep ::
    forall tm mf t1 k b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (t :: Ty) ->
    CastRValue sig [] v rco ->
    HasType sig [] v t1 ->
    RCoHas sig [] rco t1 (TAll tm mf k b) ->
    Progress sig (ETApp (ECastR v rco) t)
tappCastRStep sig rt ws lr v rco t (CRVLam LVTLam) (TyTLam wk _ _) drco = case v of
    ETLam _ (KUnboxed _) _ -> case wk of {}
    ETLam _ KType _ -> case rClosedAllSameKind sig rt rco ws lr drco of
        SKType -> Next (ECastR (ETApp v t) (RCoInst rco t)) (SPushRTApp drco)
    ETLam _ (KTy _) _ -> case rClosedAllSameKind sig rt rco ws lr drco of
        SKTy -> Next (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t)) (SPushRTAppK drco)
    ETLam _ (KFun _ _ _) _ -> case rClosedAllSameKind sig rt rco ws lr drco of
        SKFun -> Next (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArr SHKFun drco)
    ETLam _ (KCoFun _ _ _) _ -> case rClosedAllSameKind sig rt rco ws lr drco of
        SKCoFun -> Next (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArr SHKCoFun drco)
tappCastRStep sig rt ws lr v rco t (CRVSubMult eq vv) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> case rcoEnds sig [] rco drco of
        Is2 (TArr _ _ _ a1 b1) (TAll _ _ k2 b2) -> rClosedArrNotAll sig rt rco a1 b1 k2 b2 ws lr drco
    SMArr{} -> case rcoEnds sig [] rco drco of
        Is2 (TArr _ _ _ a1 b1) (TAll _ _ k2 b2) -> rClosedArrNotAll sig rt rco a1 b1 k2 b2 ws lr drco
    SMPi{} -> case rcoEnds sig [] rco drco of
        Is2 (TPi _ _ _ a1 b1) (TAll _ _ k2 b2) -> rClosedAllNotPi sig rt (RCoSym rco) k2 b2 a1 b1 ws lr (RCSym drco)
    SMAll _ wk _ _ _ -> case v of
        ESubMult _ (SMCoAll _ _ (KUnboxed _) _) -> case wk of {}
        ESubMult _ (SMCoAll _ _ KType _) -> case rClosedAllSameKind sig rt rco ws lr drco of
            SKType -> Next (ECastR (ETApp v t) (RCoInst rco t)) (SPushRTAppSM vv drco)
        ESubMult _ (SMCoAll _ _ (KTy _) _) -> case rClosedAllSameKind sig rt rco ws lr drco of
            SKTy -> Next (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t)) (SPushRTAppKSM vv drco)
        ESubMult _ (SMCoAll _ _ (KFun _ _ _) _) -> case rClosedAllSameKind sig rt rco ws lr drco of
            SKFun -> Next (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArrSM vv SHKFun drco)
        ESubMult _ (SMCoAll _ _ (KCoFun _ _ _) _) -> case rClosedAllSameKind sig rt rco ws lr drco of
            SKCoFun -> Next (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t)) (SPushRTAppArrSM vv SHKCoFun drco)
tappCastRStep sig rt ws lr _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts _ _ a1 b1 -> case allParts (Is u2) of
            AllParts _ k2 b2 -> rClosedArrNotAll sig rt rco a1 b1 k2 b2 ws lr drco
tappCastRStep sig rt ws lr (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco = case rcoEnds sig [] rco drco of
    Is2 u1 (TAll _ _ k2 b2) -> case retainedLambdaHead sig tm vis mp a body dt of
        OrdinaryArrow -> case u1 of
            TArr _ _ _ a1 b1 -> rClosedArrNotAll sig rt rco a1 b1 k2 b2 ws lr drco
        RetainedArrow -> case u1 of
            TPi _ _ _ a1 b1 -> rClosedAllNotPi sig rt (RCoSym rco) k2 b2 a1 b1 ws lr (RCSym drco)
tappCastRStep sig rt ws lr _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case coArrParts (Is u1) of
        CoArrParts t1' t2' b1 -> case allParts (Is u2) of
            AllParts _ k2 b2 -> rClosedAllNotCoArr sig rt (RCoSym rco) k2 b2 t1' t2' b1 ws lr (RCSym drco)
tappCastRStep sig rt ws lr _ rco _ (CRVLam LVCoLamR) TyCoLamR{} drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case rcoArrParts (Is u1) of
        RCoArrParts t1' t2' b1 -> case allParts (Is u2) of
            AllParts _ k2 b2 -> rClosedAllNotCoArrR sig rt (RCoSym rco) k2 b2 t1' t2' b1 ws lr (RCSym drco)
tappCastRStep sig rt ws lr _ rco _ CRVMatch TyMatch drco = rClosedMatchNotHead sig rt rco ws lr drco NMAll
tappCastRStep sig rt ws lr _ rco _ CRVMultOne TyMultOne drco = rClosedMultNotHead sig rt rco ws lr drco NMuAll
tappCastRStep sig rt ws lr _ rco _ CRVMultMany TyMultMany drco = rClosedMultNotHead sig rt rco ws lr drco NMuAll
tappCastRStep sig rt ws lr _ rco _ CRVMultMul TyMultMul{} drco = rClosedMultNotHead sig rt rco ws lr drco NMuAll
tappCastRStep sig rt ws lr _ rco _ CRVLit TyLit drco = rClosedPrimNotHead sig rt rco ws lr drco NPAll
tappCastRStep sig rt ws lr _ rco _ (CRVPack _) TyPack{} drco =
    rClosedExistsNotAll sig rt rco ws lr drco
tappCastRStep sig rt ws lr _ rco _ (CRVNew _ _ _ _) (TyCon l _ ka _) drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case conPartsKArgs l (Is u1) ka of
        Is2 d0 ts0 -> case allParts (Is u2) of
            AllParts _ k2 b2 -> rClosedDataNotAll sig rt rco d0 ts0 k2 b2 ws lr l drco
tappCastRStep sig rt ws lr _ rco _ (CRVCast _ _ _) (TyCon l _ ka _) drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case conPartsKArgs l (Is u1) ka of
        Is2 d0 ts0 -> case allParts (Is u2) of
            AllParts _ k2 b2 -> rClosedDataNotAll sig rt rco d0 ts0 k2 b2 ws lr l drco

-- | Canonical forms at a coercion function type.
coappStep ::
    forall t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (f :: Expr) (co :: Co) ->
    Value sig [] f ->
    HasType sig [] f (TCoArr t1 t2 b) ->
    Progress sig (ECoApp f co)
coappStep _ _ _ _ f co VCoLam _ = case f of
    ECoLam _ _ body -> Next (substE Zero (coerRepl co) body) SCoBeta
coappStep _ _ _ _ _ _ VLam d = case d of {}
coappStep sig _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHead sig tm vis mp a body d of {}
coappStep _ _ _ _ _ _ VTLam d = case d of {}
coappStep _ _ _ _ f _ (VCon _) TyCon{} = case f of
    ECon d _ ts _ _ _ _ -> absurdConSpine (tConSpineConApp d ts)
coappStep _ _ _ _ _ _ (VPack _) d = case d of {}
coappStep _ _ _ _ _ _ VMatch d = case d of {}
coappStep _ _ _ _ _ _ VMultOne d = case d of {}
coappStep _ _ _ _ _ _ VMultMany d = case d of {}
coappStep _ _ _ _ _ _ VMultMul d = case d of {}
coappStep _ _ _ _ _ _ VLit d = case d of {}
coappStep _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
coappStep sig rt ws lr f co (VCastR crv) (TyCastR dv drco _) = case f of
    ECastR v rco -> coappCastRStep sig rt ws lr v rco co crv dv drco
coappStep _ _ _ _ _ _ VCoLamR d = case d of {}

rcoappStep ::
    forall t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (f :: Expr) (co :: RCo) ->
    Value sig [] f ->
    HasType sig [] f (TCoArrR t1 t2 b) ->
    Progress sig (ECoAppR f co)
rcoappStep _ _ _ _ f co VCoLamR _ = case f of
    ECoLamR _ _ body -> Next (substE Zero (repRepl co) body) SCoBetaR
rcoappStep _ _ _ _ _ _ VLam d = case d of {}
rcoappStep sig _ _ _ (ELamR tm vis mp a body) _ VLamR d = case retainedLambdaHead sig tm vis mp a body d of {}
rcoappStep _ _ _ _ _ _ VTLam d = case d of {}
rcoappStep _ _ _ _ f _ (VCon _) TyCon{} = case f of
    ECon d _ ts _ _ _ _ -> absurdConSpine (tConSpineConApp d ts)
rcoappStep _ _ _ _ _ _ (VPack _) d = case d of {}
rcoappStep _ _ _ _ _ _ VMatch d = case d of {}
rcoappStep _ _ _ _ _ _ VMultOne d = case d of {}
rcoappStep _ _ _ _ _ _ VMultMany d = case d of {}
rcoappStep _ _ _ _ _ _ VMultMul d = case d of {}
rcoappStep _ _ _ _ _ _ VLit d = case d of {}
rcoappStep _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
rcoappStep sig rt ws lr f co (VCastR crv) (TyCastR dv drco _) = case f of
    ECastR v rco -> rcoappCastRStep sig rt ws lr v rco co crv dv drco
rcoappStep _ _ _ _ _ _ VCoLam d = case d of {}

-- | Coercion application of a representational-cast value at a coercion function type.
coappCastRStep ::
    forall u1 t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (co :: Co) ->
    CastRValue sig [] v rco ->
    HasType sig [] v u1 ->
    RCoHas sig [] rco u1 (TCoArr t1 t2 b) ->
    Progress sig (ECoApp (ECastR v rco) co)
coappCastRStep _ _ _ _ v rco co (CRVLam LVCoLam) _ _ =
    Next
        (ECastR (ECoApp v (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
        SPushRCoApp
coappCastRStep sig rt ws lr _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts _ _ a1 b1 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 -> rClosedArrNotCoArr sig rt rco a1 b1 v1 v2 b2 ws lr drco
coappCastRStep sig rt ws lr (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco = case rcoEnds sig [] rco drco of
    Is2 u1 (TCoArr v1 v2 b2) -> case retainedLambdaHead sig tm vis mp a body dt of
        OrdinaryArrow -> case u1 of
            TArr _ _ _ a1 b1 -> rClosedArrNotCoArr sig rt rco a1 b1 v1 v2 b2 ws lr drco
        RetainedArrow -> case u1 of
            TPi _ _ _ a1 b1 -> rClosedPiNotCoArr sig rt rco a1 b1 v1 v2 b2 ws lr drco
coappCastRStep sig rt ws lr _ rco _ (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts _ k1 b1 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 -> rClosedAllNotCoArr sig rt rco k1 b1 v1 v2 b2 ws lr drco
coappCastRStep sig rt ws lr _ rco _ (CRVSubMult eq _) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> case rcoEnds sig [] rco drco of
        Is2 (TArr _ _ _ a1 b1) (TCoArr v1 v2 b2) -> rClosedArrNotCoArr sig rt rco a1 b1 v1 v2 b2 ws lr drco
    SMArr{} -> case rcoEnds sig [] rco drco of
        Is2 (TArr _ _ _ a1 b1) (TCoArr v1 v2 b2) -> rClosedArrNotCoArr sig rt rco a1 b1 v1 v2 b2 ws lr drco
    SMAll{} -> case rcoEnds sig [] rco drco of
        Is2 (TAll _ _ k1 b1) (TCoArr v1 v2 b2) -> rClosedAllNotCoArr sig rt rco k1 b1 v1 v2 b2 ws lr drco
    SMPi{} -> case rcoEnds sig [] rco drco of
        Is2 (TPi _ _ _ a1 b1) (TCoArr v1 v2 b2) -> rClosedPiNotCoArr sig rt rco a1 b1 v1 v2 b2 ws lr drco
coappCastRStep sig rt ws lr _ rco _ CRVMatch TyMatch drco = rClosedMatchNotHead sig rt rco ws lr drco NMCoArr
coappCastRStep sig rt ws lr _ rco _ CRVMultOne TyMultOne drco = rClosedMultNotHead sig rt rco ws lr drco NMuCoArr
coappCastRStep sig rt ws lr _ rco _ CRVMultMany TyMultMany drco = rClosedMultNotHead sig rt rco ws lr drco NMuCoArr
coappCastRStep sig rt ws lr _ rco _ CRVMultMul TyMultMul{} drco = rClosedMultNotHead sig rt rco ws lr drco NMuCoArr
coappCastRStep sig rt ws lr _ rco _ CRVLit TyLit drco = rClosedPrimNotHead sig rt rco ws lr drco NPCoArr
coappCastRStep sig rt ws lr _ rco _ (CRVPack _) TyPack{} drco =
    rClosedExistsNotCoArr sig rt rco ws lr drco
coappCastRStep sig rt ws lr _ rco _ (CRVNew _ _ _ _) (TyCon l _ ka _) drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case conPartsKArgs l (Is u1) ka of
        Is2 d0 ts0 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 -> rClosedDataNotCoArr sig rt rco d0 ts0 v1 v2 b2 ws lr l drco
coappCastRStep sig rt ws lr _ rco _ (CRVCast _ _ _) (TyCon l _ ka _) drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case conPartsKArgs l (Is u1) ka of
        Is2 d0 ts0 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 -> rClosedDataNotCoArr sig rt rco d0 ts0 v1 v2 b2 ws lr l drco
coappCastRStep sig rt ws lr _ rco _ (CRVLam LVCoLamR) TyCoLamR{} drco = rClosedCoArrRoles sig rt (RCoSym rco) ws lr (RCSym drco)

rcoappCastRStep ::
    forall u1 t1 t2 b.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (co :: RCo) ->
    CastRValue sig [] v rco ->
    HasType sig [] v u1 ->
    RCoHas sig [] rco u1 (TCoArrR t1 t2 b) ->
    Progress sig (ECoAppR (ECastR v rco) co)
rcoappCastRStep _ _ _ _ v rco co (CRVLam LVCoLamR) _ _ =
    Next
        (ECastR (ECoAppR v (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
        SPushRCoAppR
rcoappCastRStep sig rt ws lr _ rco _ (CRVLam LVLam) TyLam{} drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts _ _ a1 b1 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 -> rClosedArrNotCoArrR sig rt rco a1 b1 v1 v2 b2 ws lr drco
rcoappCastRStep sig rt ws lr (ELamR tm vis mp a body) rco _ (CRVLam LVLamR) dt drco = case rcoEnds sig [] rco drco of
    Is2 u1 (TCoArrR v1 v2 b2) -> case retainedLambdaHead sig tm vis mp a body dt of
        OrdinaryArrow -> case u1 of
            TArr _ _ _ a1 b1 -> rClosedArrNotCoArrR sig rt rco a1 b1 v1 v2 b2 ws lr drco
        RetainedArrow -> case u1 of
            TPi _ _ _ a1 b1 -> rClosedPiNotCoArrR sig rt rco a1 b1 v1 v2 b2 ws lr drco
rcoappCastRStep sig rt ws lr _ rco _ (CRVLam LVTLam) TyTLam{} drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts _ k1 b1 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 -> rClosedAllNotCoArrR sig rt rco k1 b1 v1 v2 b2 ws lr drco
rcoappCastRStep sig rt ws lr _ rco _ (CRVSubMult eq _) (TySubMult _ dsc) drco = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> case rcoEnds sig [] rco drco of
        Is2 (TArr _ _ _ a1 b1) (TCoArrR v1 v2 b2) -> rClosedArrNotCoArrR sig rt rco a1 b1 v1 v2 b2 ws lr drco
    SMArr{} -> case rcoEnds sig [] rco drco of
        Is2 (TArr _ _ _ a1 b1) (TCoArrR v1 v2 b2) -> rClosedArrNotCoArrR sig rt rco a1 b1 v1 v2 b2 ws lr drco
    SMAll{} -> case rcoEnds sig [] rco drco of
        Is2 (TAll _ _ k1 b1) (TCoArrR v1 v2 b2) -> rClosedAllNotCoArrR sig rt rco k1 b1 v1 v2 b2 ws lr drco
    SMPi{} -> case rcoEnds sig [] rco drco of
        Is2 (TPi _ _ _ a1 b1) (TCoArrR v1 v2 b2) -> rClosedPiNotCoArrR sig rt rco a1 b1 v1 v2 b2 ws lr drco
rcoappCastRStep sig rt ws lr _ rco _ CRVMatch TyMatch drco = rClosedMatchNotHead sig rt rco ws lr drco NMCoArrR
rcoappCastRStep sig rt ws lr _ rco _ CRVMultOne TyMultOne drco = rClosedMultNotHead sig rt rco ws lr drco NMuCoArrR
rcoappCastRStep sig rt ws lr _ rco _ CRVMultMany TyMultMany drco = rClosedMultNotHead sig rt rco ws lr drco NMuCoArrR
rcoappCastRStep sig rt ws lr _ rco _ CRVMultMul TyMultMul{} drco = rClosedMultNotHead sig rt rco ws lr drco NMuCoArrR
rcoappCastRStep sig rt ws lr _ rco _ CRVLit TyLit drco = rClosedPrimNotHead sig rt rco ws lr drco NPCoArrR
rcoappCastRStep sig rt ws lr _ rco _ (CRVPack _) TyPack{} drco =
    rClosedExistsNotCoArrR sig rt rco ws lr drco
rcoappCastRStep sig rt ws lr _ rco _ (CRVNew _ _ _ _) (TyCon l _ ka _) drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case conPartsKArgs l (Is u1) ka of
        Is2 d0 ts0 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 -> rClosedDataNotCoArrR sig rt rco d0 ts0 v1 v2 b2 ws lr l drco
rcoappCastRStep sig rt ws lr _ rco _ (CRVCast _ _ _) (TyCon l _ ka _) drco = case rcoEnds sig [] rco drco of
    Is2 u1 u2 -> case conPartsKArgs l (Is u1) ka of
        Is2 d0 ts0 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 -> rClosedDataNotCoArrR sig rt rco d0 ts0 v1 v2 b2 ws lr l drco
rcoappCastRStep sig rt ws lr _ rco _ (CRVLam LVCoLam) TyCoLam{} drco = rClosedCoArrRoles sig rt rco ws lr drco

{- | A nominal cast of a value: a lambda or package downgrades to a representational
cast via 'RCoSub', a representational cast collapses, and a constructor
takes the cast into its fields (or downgrades when the target has a
'TCast' head).
-}
castStep ::
    forall t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (co :: Co) ->
    Value sig [] v ->
    HasType sig [] v t1 ->
    CoHas sig [] co t1 t2 ->
    RuntimeType sig [] t2 ->
    Progress sig (ECast v co)
castStep _ _ _ _ v co VMatch _ _ _ = Next (ECastR v (RCoSub co)) SCastMatch
castStep _ _ _ _ v co VMultOne _ _ _ = Next (ECastR v (RCoSub co)) SCastMultOne
castStep _ _ _ _ v co VMultMany _ _ _ = Next (ECastR v (RCoSub co)) SCastMultMany
castStep _ _ _ _ v co VMultMul _ _ _ = Next (ECastR v (RCoSub co)) SCastMultMul
castStep _ _ _ _ v co (VSubMult eq vv) _ _ _ = Next (ECastR v (RCoSub co)) (SCastSubMult eq vv)
castStep _ _ _ _ v co VLit _ _ _ = Next (ECastR v (RCoSub co)) SCastLit
castStep _ _ _ _ v co VLam _ _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVLam)
castStep _ _ _ _ v co VLamR _ _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVLamR)
castStep _ _ _ _ v co VTLam _ _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVTLam)
castStep _ _ _ _ v co VCoLam _ _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVCoLam)
castStep _ _ _ _ v co VCoLamR _ _ _ = Next (ECastR v (RCoSub co)) (SCastLam LVCoLamR)
castStep _ _ _ _ v co (VPack vp) _ _ _ = Next (ECastR v (RCoSub co)) (SCastPack vp)
castStep _ _ _ _ v co (VCastR _) _ _ _ = case v of
    ECastR v0 rco -> Next (ECastR v0 (RCoTrans rco (RCoSub co))) SCastNomR
castStep sig rt ws lr (ECon d _ ts _ _ _ _) co (VCon _) (TyCon l _ _ _) dco PrimitiveResult =
    rClosedDataNotPrim sig rt (RCoSub co) d ts ws lr l (RCSub dco)
castStep sig rt ws lr v co (VCon ready) (TyCon ld lc _ _) dco (LiftedResult kt) = case v of
    ECon d j ts ord xs kos es -> case closedConWith sig rt ws lr co d ts dco kt of
        JoinCon ts2 eqSp -> case lookupVal sig ld of
            Is (MkDecl ks cs) -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                     in Next
                            (ECon d j ts2 ord (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                            (SPush ld lc ready dco eqSp)
        JoinConCast eqCast ->
            Next (ECastR (ECon d j ts ord xs kos es) (RCoSub co)) (SCastCon ready dco eqCast)

-- | A representational cast of a value.
castRStep ::
    forall t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) ->
    Value sig [] v ->
    HasType sig [] v t1 ->
    RCoHas sig [] rco t1 t2 ->
    RuntimeType sig [] t2 ->
    Progress sig (ECastR v rco)
castRStep _ _ _ _ _ _ VMatch _ _ _ = Done (VCastR CRVMatch)
castRStep _ _ _ _ _ _ VMultOne _ _ _ = Done (VCastR CRVMultOne)
castRStep _ _ _ _ _ _ VMultMany _ _ _ = Done (VCastR CRVMultMany)
castRStep _ _ _ _ _ _ VMultMul _ _ _ = Done (VCastR CRVMultMul)
castRStep _ _ _ _ _ _ (VSubMult eq vv) _ _ _ = Done (VCastR (CRVSubMult eq vv))
castRStep _ _ _ _ _ _ VLit _ _ _ = Done (VCastR CRVLit)
castRStep _ _ _ _ _ _ VLam _ _ _ = Done (VCastR (CRVLam LVLam))
castRStep _ _ _ _ _ _ VLamR _ _ _ = Done (VCastR (CRVLam LVLamR))
castRStep _ _ _ _ _ _ VTLam _ _ _ = Done (VCastR (CRVLam LVTLam))
castRStep _ _ _ _ _ _ VCoLam _ _ _ = Done (VCastR (CRVLam LVCoLam))
castRStep _ _ _ _ _ _ VCoLamR _ _ _ = Done (VCastR (CRVLam LVCoLamR))
castRStep _ _ _ _ _ _ (VPack vp) _ _ _ = Done (VCastR (CRVPack vp))
castRStep _ _ _ _ v r2 (VCastR _) _ _ _ = case v of
    ECastR v0 r1 -> Next (ECastR v0 (RCoTrans r1 r2)) SCastRTrans
castRStep sig rt ws lr (ECon d _ ts _ _ _ _) rco (VCon _) (TyCon l _ _ _) drco PrimitiveResult =
    rClosedDataNotPrim sig rt rco d ts ws lr l drco
castRStep sig rt ws lr v rco (VCon ready) (TyCon l _ _ _) drco (LiftedResult kt) = case v of
    ECon d j ts ord xs kos es -> case rcoEnds sig [] rco drco of
        Is2 _ u2 -> castRConStep sig rt ws lr d j ts ord xs kos es rco u2 l drco kt ready

-- | Dispatch a representational cast of a constructor against a target type-constructor spine.
castRConTarget ::
    forall ks cs decl2.
    (rigidDecl decl2 ~ True) =>
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (d2 :: Nat) (ts2 :: List Ty) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup sig d2 decl2 ->
    RCoHas sig [] rco (tConApp d ts) (tConApp d2 ts2) ->
    FieldsReady ELit ord es ->
    Progress sig (ECastR (ECon d j ts ord xs kos es) rco)
castRConTarget sig rt ws lr d j ts ord xs kos es rco d2 ts2 l l2 drco ready = case lookupVal sig l2 of
    Is (MkDecl _ _) -> case rClosedDataEq sig rt rco d ts d2 ts2 ws lr l l2 drco of
        Refl ->
            Next
                (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon ready drco (tConSpineConApp d ts2))
    Is (MkNewDecl _ _) -> case tri d d2 of
        TriEq Refl -> case lookupUnique l l2 of {}
        TriLt lt -> Done (VCastR (CRVNew ready (NeqLt lt) drco (tConSpineConApp d2 ts2)))
        TriGt _ eqD le -> Done (VCastR (CRVNew ready (NeqGt (triGtToLt eqD le)) drco (tConSpineConApp d2 ts2)))

-- | Representational cast of a constructor: push into same datatype, or keep as a newtype/cast-head value.
castRConStep ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (u2 :: Ty) ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (tConApp d ts) u2 ->
    HasKind sig [] u2 KType ->
    FieldsReady ELit ord es ->
    Progress sig (ECastR (ECon d j ts ord xs kos es) rco)
castRConStep sig rt ws lr d _ ts _ _ _ _ rco TMatchability l drco KMatchability ready =
    rClosedDataNotMatch sig rt rco d ts ws lr l drco
castRConStep sig rt ws lr d _ ts _ _ _ _ rco TMultiplicity l drco KMultiplicity ready =
    rClosedDataNotMult sig rt rco d ts ws lr l drco
castRConStep _ _ _ _ _ _ _ _ _ _ _ _ (THidden _) _ drco (KHidden _ _) ready = Done (VCastR (CRVCast ready drco Refl))
castRConStep _ _ _ _ _ _ _ _ _ _ _ _ (TFam _ _) _ drco (KFamily _ _) ready = Done (VCastR (CRVCast ready drco Refl))
castRConStep sig rt ws lr d j ts ord xs kos es rco (TCon d2) l drco (KCon l2) ready =
    castRConTarget sig rt ws lr d j ts ord xs kos es rco d2 [] l l2 drco ready
castRConStep sig rt ws lr d j ts ord xs kos es rco (TApp f a) l drco kt@(KApp kf _ _) ready =
    case closedFunSpine f kf of
        CFSCon d2 ts2' Refl -> case applyTyArgsAppend (TCon d2) ts2' [a] of
            Refl -> case splitAppKind (TCon d2) (appendTys ts2' [a]) kt of
                SplitAppKind (KCon l2) _ ->
                    castRConTarget sig rt ws lr d j ts ord xs kos es rco d2 (appendTys ts2' [a]) l l2 drco ready
        CFSCast eqCast -> Done (VCastR (CRVCast ready drco (tConSpineAccCast f [] [a] eqCast)))
castRConStep sig rt ws lr d _ ts _ _ _ _ rco (TArr _ _ _ a b) l drco (KArrPrim _ _ _) ready =
    rClosedDataNotArr sig rt rco d ts a b ws lr l drco
castRConStep sig rt ws lr d _ ts _ _ _ _ rco (TArr _ _ _ a b) l drco (KArr _ _ _ _) ready =
    rClosedDataNotArr sig rt rco d ts a b ws lr l drco
castRConStep sig rt ws lr d _ ts _ _ _ _ rco (TAll _ _ k b) l drco (KAll _ _ _) ready =
    rClosedDataNotAll sig rt rco d ts k b ws lr l drco
castRConStep sig rt ws lr d _ ts _ _ _ _ rco (TExists _ k b) l drco (KExists _ _) ready =
    rClosedDataNotExists sig rt rco d ts k b ws lr l drco
castRConStep sig rt ws lr d _ ts _ _ _ _ rco (TPi _ _ _ a b) l drco (KPi _ _ _ _) ready =
    rClosedDataNotPi sig rt rco d ts a b ws lr l drco
castRConStep sig rt ws lr d _ ts _ _ _ _ rco (TCoArr t1 t2 b) l drco (KCoArr _ _ _) ready =
    rClosedDataNotCoArr sig rt rco d ts t1 t2 b ws lr l drco
castRConStep sig rt ws lr d _ ts _ _ _ _ rco (TCoArrR t1 t2 b) l drco (KCoArrR _ _ _) ready =
    rClosedDataNotCoArrR sig rt rco d ts t1 t2 b ws lr l drco
castRConStep _ _ _ _ _ _ _ _ _ _ _ _ (TVar _) _ _ (KVarT l) ready = case l of {}
castRConStep _ _ _ _ _ _ _ _ _ _ _ _ (TCast _ _) _ _ (KCast shk _ _) _ = case shk of {}
castRConStep _ _ _ _ _ _ _ _ _ _ _ _ (TCApp _ _) _ drco (KCApp _ _ _) ready = Done (VCastR (CRVCast ready drco Refl))
castRConStep _ _ _ _ _ _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ kt ready = case kt of {}
castRConStep _ _ _ _ _ _ _ _ _ _ _ _ (TTm _) _ _ kt ready = case kt of {}

-- | A representational-cast value cannot have an algebraic datatype type.
castRNotData ::
    forall (e :: Expr) ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (v :: Expr) (rco :: RCo) (u1 :: Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    CastRValue sig [] v rco ->
    HasType sig [] v u1 ->
    RCoHas sig [] rco u1 (tConApp d2 ts2) ->
    Lookup sig d2 (MkDecl ks cs) ->
    Progress sig e
castRNotData sig rt ws lr v rco u1 d2 ts2 crv dv drco l = case crv of
    CRVLam LVLam -> case dv of
        TyLam{} -> case u1 of
            TArr _ _ _ a1 b1 -> rClosedDataNotArr sig rt (RCoSym rco) d2 ts2 a1 b1 ws lr l (RCSym drco)
    CRVLam LVLamR -> case v of
        ELamR tm vis mp a body -> case retainedLambdaHead sig tm vis mp a body dv of
            OrdinaryArrow -> case u1 of
                TArr _ _ _ a1 b1 -> rClosedDataNotArr sig rt (RCoSym rco) d2 ts2 a1 b1 ws lr l (RCSym drco)
            RetainedArrow -> case u1 of
                TPi _ _ _ a1 b1 -> rClosedDataNotPi sig rt (RCoSym rco) d2 ts2 a1 b1 ws lr l (RCSym drco)
    CRVLam LVTLam -> case dv of
        TyTLam{} -> case u1 of
            TAll _ _ k1 b1 -> rClosedDataNotAll sig rt (RCoSym rco) d2 ts2 k1 b1 ws lr l (RCSym drco)
    CRVLam LVCoLam -> case dv of
        TyCoLam{} -> case u1 of
            TCoArr t1' t2' b1 -> rClosedDataNotCoArr sig rt (RCoSym rco) d2 ts2 t1' t2' b1 ws lr l (RCSym drco)
    CRVLam LVCoLamR -> case dv of
        TyCoLamR{} -> case u1 of
            TCoArrR t1' t2' b1 -> rClosedDataNotCoArrR sig rt (RCoSym rco) d2 ts2 t1' t2' b1 ws lr l (RCSym drco)
    CRVMatch -> case dv of
        TyMatch -> rClosedDataNotMatch sig rt (RCoSym rco) d2 ts2 ws lr l (RCSym drco)
    CRVMultOne -> case dv of
        TyMultOne -> rClosedDataNotMult sig rt (RCoSym rco) d2 ts2 ws lr l (RCSym drco)
    CRVMultMany -> case dv of
        TyMultMany -> rClosedDataNotMult sig rt (RCoSym rco) d2 ts2 ws lr l (RCSym drco)
    CRVMultMul -> case dv of
        TyMultMul{} -> rClosedDataNotMult sig rt (RCoSym rco) d2 ts2 ws lr l (RCSym drco)
    CRVSubMult eq _ -> case dv of
        TySubMult _ dsc -> case dsc of
            SMRefl -> case eq of {}
            SMTrans _ _ -> case eq of {}
            SMOne{} -> case u1 of
                TArr _ _ _ a1 b1 -> rClosedDataNotArr sig rt (RCoSym rco) d2 ts2 a1 b1 ws lr l (RCSym drco)
            SMArr{} -> case u1 of
                TArr _ _ _ a1 b1 -> rClosedDataNotArr sig rt (RCoSym rco) d2 ts2 a1 b1 ws lr l (RCSym drco)
            SMAll{} -> case u1 of
                TAll _ _ k1 b1 -> rClosedDataNotAll sig rt (RCoSym rco) d2 ts2 k1 b1 ws lr l (RCSym drco)
            SMPi{} -> case u1 of
                TPi _ _ _ a1 b1 -> rClosedDataNotPi sig rt (RCoSym rco) d2 ts2 a1 b1 ws lr l (RCSym drco)
    CRVLit -> case dv of
        TyLit -> rClosedDataNotPrim sig rt (RCoSym rco) d2 ts2 ws lr l (RCSym drco)
    CRVPack _ -> case dv of
        TyPack{} -> case u1 of
            TExists _ k b -> rClosedDataNotExists sig rt (RCoSym rco) d2 ts2 k b ws lr l (RCSym drco)
    CRVNew _ neq drco1 eq1 -> case rcoUnique drco1 drco of
        Eq2 Refl Refl -> case dv of
            TyCon l0 _ ka0 _ -> case conPartsKArgs l0 (Is u1) ka0 of
                Is2 d0 ts0 -> case tConSpineConApp d2 ts2 of
                    Refl -> case eq1 of
                        Refl -> case rClosedDataEq sig rt rco d0 ts0 d2 ts2 ws lr l0 l drco of
                            Refl -> neqIrrefl neq
    CRVCast _ drco1 eq1 -> case rcoUnique drco1 drco of
        Eq2 Refl Refl -> case tConSpineConApp d2 ts2 of
            Refl -> case eq1 of {}

{- | Canonical forms at a datatype: an ordinary match takes the alternative
of the constructor.
-}
caseStep ::
    forall ks cs.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (q :: Ty) (d :: Nat) (ts :: List Ty) (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    Value sig [] e ->
    HasType sig [] e (tConApp d ts) ->
    Lookup sig d (MkDecl ks cs) ->
    AltsOk sig [] q alts cs ts r ->
    Progress sig (ECase q e r alts)
caseStep _ _ _ _ _ d ts e _ alts (VCon ready) (TyCon l' lc _ _) l ok = case e of
    ECon d' _ ts' ord xs kos es -> case tConSpineConApp d ts of
        Refl -> case tConSpineConApp d' ts' of
            Refl -> case lookupUnique l l' of
                Refl -> case pickAlt alts ok lc of
                    Picked alt la -> Next (applyOrd ord alt xs kos es) (SCase ready la)
caseStep sig rt ws lr _ d ts e _ _ (VCastR crv) (TyCastR dv drco _) l _ = case e of
    ECastR v rco -> case rcoEnds sig [] rco drco of
        Is2 u1 _ -> castRNotData sig rt ws lr v rco u1 d ts crv dv drco l
caseStep _ _ _ _ _ d ts _ _ _ (VPack _) TyPack{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VMatch TyMatch _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VMultOne TyMultOne _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VMultMany TyMultMany _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VMultMul TyMultMul{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VLit TyLit _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d ts)
    SMArr{} -> absurdConSpine (tConSpineConApp d ts)
    SMAll{} -> absurdConSpine (tConSpineConApp d ts)
    SMPi{} -> absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ (VCastR _) TyCastRPrim{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VLam TyLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep sig _ _ _ _ d ts (ELamR tm vis mp a body) _ _ VLamR dt _ _ = case retainedLambdaHead sig tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VTLam TyTLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VCoLam TyCoLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseStep _ _ _ _ _ d ts _ _ _ VCoLamR TyCoLamR{} _ _ = absurdConSpine (tConSpineConApp d ts)

{- | Canonical forms at a datatype: a retained match takes the alternative
of the constructor.
-}
caseRStep ::
    forall ks cs j0.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (q :: Ty) (d :: Nat) (ts :: List Ty) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    Value sig [] e ->
    HasType sig [] e (tConApp d ts) ->
    Lookup sig d (MkDecl ks cs) ->
    AltsROk sig [] q alts cs ts i d j0 r ->
    Progress sig (ECaseR q i e co r alts)
caseRStep _ _ _ _ _ d ts _ e co _ alts (VCon ready) dty l ok = case e of
    ECon d' _ ts' ord [] [] es -> case dty of
        TyCon l' lc _ _ -> case tConSpineConApp d ts of
            Refl -> case tConSpineConApp d' ts' of
                Refl -> case lookupUnique l l' of
                    Refl -> case pickAltR alts ok lc of
                        Picked alt la -> Next (ECoApp (applyOrd ord alt [] [] es) co) (SCaseR ready la)
    ECon d' _ ts' _ (_ : _) _ _ -> case dty of
        TyCon l' lc _ slotsOk -> case tConSpineConApp d ts of
            Refl -> case tConSpineConApp d' ts' of
                Refl -> case lookupUnique l l' of
                    Refl -> case altsRVanilla ok lc of
                        IsVanilla fo -> slotsNoEx fo slotsOk
    ECon d' _ ts' _ [] (_ : _) _ -> case dty of
        TyCon l' lc _ slotsOk -> case tConSpineConApp d ts of
            Refl -> case tConSpineConApp d' ts' of
                Refl -> case lookupUnique l l' of
                    Refl -> case altsRVanilla ok lc of
                        IsVanilla fo -> slotsNoEq fo slotsOk
caseRStep sig rt ws lr _ d ts _ e _ _ _ (VCastR crv) (TyCastR dv drco _) l _ = case e of
    ECastR v rco -> case rcoEnds sig [] rco drco of
        Is2 u1 _ -> castRNotData sig rt ws lr v rco u1 d ts crv dv drco l
caseRStep _ _ _ _ _ d ts _ _ _ _ _ (VPack _) TyPack{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VMatch TyMatch _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VMultOne TyMultOne _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VMultMany TyMultMany _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VMultMul TyMultMul{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VLit TyLit _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) _ _ = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> absurdConSpine (tConSpineConApp d ts)
    SMArr{} -> absurdConSpine (tConSpineConApp d ts)
    SMAll{} -> absurdConSpine (tConSpineConApp d ts)
    SMPi{} -> absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ (VCastR _) TyCastRPrim{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VLam TyLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep sig _ _ _ _ d ts _ (ELamR tm vis mp a body) _ _ _ VLamR dt _ _ = case retainedLambdaHead sig tm vis mp a body dt of
    OrdinaryArrow -> absurdConSpine (tConSpineConApp d ts)
    RetainedArrow -> absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VTLam TyTLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VCoLam TyCoLam{} _ _ = absurdConSpine (tConSpineConApp d ts)
caseRStep _ _ _ _ _ d ts _ _ _ _ _ VCoLamR TyCoLamR{} _ _ = absurdConSpine (tConSpineConApp d ts)

-- | A vanilla constructor: no existentials and no equations.
type IsVanilla :: Con -> Type
data IsVanilla con where
    IsVanilla :: FieldsOf slots mpis fs -> IsVanilla (MkCon slots)

-- | Every constructor covered by 'AltsROk' is vanilla.
altsRVanilla :: AltsROk sig g q alts cs ts ix d j0 r -> Lookup cs j con -> IsVanilla con
altsRVanilla ok LHere = case ok of
    AltsRCons fo _ _ _ -> IsVanilla fo
altsRVanilla ok (LThere lc) = case ok of
    AltsRCons _ _ _ ok' -> altsRVanilla ok' lc

-- | A vanilla constructor takes no existential types.
slotsNoEx :: FieldsOf slots mpis fs -> SlotsOk sig g slots (x : xs) kos es env -> a
slotsNoEx (FieldsOfCons fo) (SlotsField _ rest) = slotsNoEx fo rest
slotsNoEx FieldsOfNil ok = case ok of {}

-- | A vanilla constructor takes no equation coercions.
slotsNoEq :: FieldsOf slots mpis fs -> SlotsOk sig g slots xs (k : kos) es env -> a
slotsNoEq (FieldsOfCons fo) (SlotsField _ rest) = slotsNoEq fo rest
slotsNoEq FieldsOfNil ok = case ok of {}

-- | An alternative at a known position.
data Picked (alts :: List Expr) (i :: Nat) where
    Picked :: foreach (alt :: Expr) -> Lookup alts i alt -> Picked alts i

-- | Find the alternative of constructor @i@ of an ordinary match.
pickAlt ::
    forall sig g q cs ts r i fs.
    foreach (alts :: List Expr) ->
    AltsOk sig g q alts cs ts r ->
    Lookup cs i fs ->
    Picked alts i
pickAlt [] AltsNil lc = case lc of {}
pickAlt (alt : _) (AltsCons _ _ _) LHere = Picked alt LHere
pickAlt (_ : alts) (AltsCons _ _ ok) (LThere lc) = case pickAlt alts ok lc of
    Picked a la -> Picked a (LThere la)

-- | Find the alternative of constructor @j@ of a retained match.
pickAltR ::
    forall sig g q cs ts ix d j0 r j con.
    foreach (alts :: List Expr) ->
    AltsROk sig g q alts cs ts ix d j0 r ->
    Lookup cs j con ->
    Picked alts j
pickAltR [] AltsRNil lc = case lc of {}
pickAltR (alt : _) (AltsRCons _ _ _ _) LHere = Picked alt LHere
pickAltR (_ : alts) (AltsRCons _ _ _ ok) (LThere lc) = case pickAltR alts ok lc of
    Picked a la -> Picked a (LThere la)

-- | A closed existential value has a visible package, possibly behind a cast.
openPackageCase ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) (r :: Ty) (arms :: List Expr) ->
    Value sig [] p -> HasType sig [] p (TExists h k2 b2) -> Progress sig (EUnpackCase (TExists h k2 b2) p r arms)
openPackageCase sig rt ws lr h k2 b2 p r arms value d =
    case observePackage sig rt ws lr h k2 b2 p value d of
        VisiblePackage (BareWitness v) -> case p of EPack _ w e -> Next (ECase TMultMany e r (substEs Zero (typeRepl w) arms)) (SOpenCasePack v)
        VisiblePackage (CastWitness v tags) -> case p of
            ECastR (EPack source w e) gamma -> case d of
                TyCastR TyPack{} _ _ -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 w2 e2 -> Next (ECase TMultMany e2 r (substEs Zero (typeRepl w2) arms)) (SOpenCaseCast v tags)

-- | Observe an outer package and preserve the inner witness binder.
openNestedPackage ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) (r :: Ty) (arms :: List Expr) ->
    Value sig [] p -> HasType sig [] p (TExists h k2 b2) -> Progress sig (EUnpackNested (TExists h k2 b2) p r arms)
openNestedPackage sig rt ws lr h k2 b2 p r arms value d =
    case observePackage sig rt ws lr h k2 b2 p value d of
        VisiblePackage (BareWitness v) -> case p of EPack _ w e -> Next (EUnpackCase (instTy b2 w) e r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms)) (SNestedPack v)
        VisiblePackage (CastWitness v tags) -> case p of
            ECastR (EPack source w e) gamma -> case d of
                TyCastR TyPack{} _ _ -> case source of
                    TExists f k1 b1 -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 w2 e2 -> Next (EUnpackCase (instTy b2 w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms)) (SNestedCast v tags)

-- | Hide the witness index until a package is observed.
data VisiblePackage sig p schema where
    VisiblePackage :: PackedWitness sig [] p schema w -> VisiblePackage sig p schema

-- | Closed consistency excludes all other values at an existential type.
observePackage ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (h :: ExistsFlag) (k2 :: Kind) (b2 :: Ty) (p :: Expr) ->
    Value sig [] p -> HasType sig [] p (TExists h k2 b2) -> VisiblePackage sig p (TExists h k2 b2)
observePackage _ _ _ _ _ _ _ _ (VPack v) TyPack{} = VisiblePackage (BareWitness v)
observePackage sig rt ws lr _ k2 _ (ECastR pkg co) (VCastR (CRVPack v)) (TyCastR dp@TyPack{} dc kt) = case pkg of
    EPack (TExists _ k1 _) _ _ ->
        let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
            tags = rClosedAllSameKind sig rt marker ws lr (RCPackKind v dp kt dc)
         in VisiblePackage (CastWitness v tags)
observePackage _ _ _ _ _ _ _ (ECon d _ ts _ _ _ _) (VCon _) TyCon{} = absurdConSpine (tConSpineConApp d ts)
observePackage sig _ _ _ _ _ _ (ELamR tm vis mp a body) VLamR dt = case retainedLambdaHead sig tm vis mp a body dt of {}
observePackage _ _ _ _ _ _ _ _ (VSubMult eq _) (TySubMult _ dsc) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
observePackage sig rt ws lr _ k b (ECastR (ECon d _ ts _ _ _ _) co) (VCastR _) (TyCastR (TyCon l _ _ _) dc _) = rClosedDataNotExists sig rt co d ts k b ws lr l dc
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR CRVMatch) (TyCastR TyMatch dc _) = rClosedMatchNotHead sig rt co ws lr dc NMExists
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR CRVMultOne) (TyCastR TyMultOne dc _) = rClosedMultNotHead sig rt co ws lr dc NMuExists
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR CRVMultMany) (TyCastR TyMultMany dc _) = rClosedMultNotHead sig rt co ws lr dc NMuExists
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR CRVMultMul) (TyCastR TyMultMul{} dc _) = rClosedMultNotHead sig rt co ws lr dc NMuExists
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR CRVLit) (TyCastR TyLit dc _) = rClosedPrimNotHead sig rt co ws lr dc NPExists
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR (CRVSubMult eq _)) (TyCastR (TySubMult _ dsc) dc _) = case dsc of
    SMRefl -> case eq of {}
    SMTrans _ _ -> case eq of {}
    SMOne{} -> rClosedExistsNotArr sig rt (RCoSym co) ws lr (RCSym dc)
    SMArr{} -> rClosedExistsNotArr sig rt (RCoSym co) ws lr (RCSym dc)
    SMAll{} -> rClosedExistsNotAll sig rt (RCoSym co) ws lr (RCSym dc)
    SMPi{} -> rClosedExistsNotPi sig rt (RCoSym co) ws lr (RCSym dc)
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR (CRVLam LVLam)) (TyCastR TyLam{} dc _) = rClosedExistsNotArr sig rt (RCoSym co) ws lr (RCSym dc)
observePackage sig rt ws lr _ _ _ (ECastR (ELamR tm vis mp a e) co) (VCastR (CRVLam LVLamR)) (TyCastR dt dc _) = case retainedLambdaHead sig tm vis mp a e dt of
    OrdinaryArrow -> rClosedExistsNotArr sig rt (RCoSym co) ws lr (RCSym dc)
    RetainedArrow -> rClosedExistsNotPi sig rt (RCoSym co) ws lr (RCSym dc)
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR (CRVLam LVTLam)) (TyCastR TyTLam{} dc _) = rClosedExistsNotAll sig rt (RCoSym co) ws lr (RCSym dc)
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR (CRVLam LVCoLam)) (TyCastR TyCoLam{} dc _) = rClosedExistsNotCoArr sig rt (RCoSym co) ws lr (RCSym dc)
observePackage sig rt ws lr _ _ _ (ECastR _ co) (VCastR (CRVLam LVCoLamR)) (TyCastR TyCoLamR{} dc _) = rClosedExistsNotCoArrR sig rt (RCoSym co) ws lr (RCSym dc)
