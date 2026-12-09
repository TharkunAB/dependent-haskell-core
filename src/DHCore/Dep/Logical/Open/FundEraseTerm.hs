{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The cases of the binary fundamental lemma for erasure (step 13b-5b)
for the leaves, the term, type and coercion abstractions and their
eliminators, and the casts. Each case is a lemma at one pair of related
substitutions. See Note [The binary fundamental lemma] in
"DHCore.Dep.Logical.Open.FundEraseBase".
-}
module DHCore.Dep.Logical.Open.FundEraseTerm (
    -- * Leaves
    fundVarE,
    fundVarRE,
    fundVarTRE,
    fundMatchE,
    fundMultOneE,
    fundMultManyE,
    fundMultMulE,
    fundLitE,
    fundAbsurdE,

    -- * Term abstractions
    fundLamE,
    fundLamRE,
    fundAppE,
    fundAppRE,

    -- * Type abstractions
    fundTLamIdxE,
    fundTAppIdxE,

    -- * Coercion abstractions
    fundCoLamE,
    fundCoLamRE,
    fundCoAppE,
    fundCoAppRE,

    -- * Casts
    fundCastE,
    fundCastRE,
) where

import DHCore.Dep.Complete (absurdOpenWith)
import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.EraseThm (RTerm (..), substRTerm (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstR (..), psubstRCons)
import DHCore.Dep.Fresh (FreshTy)
import DHCore.Dep.Lemmas (substShiftTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), logicalRegularity0 (..), tConAppAbsurd (..))
import DHCore.Dep.Logical.Open.EraseRel (RelArr (..), RelBox (..), RelCoArr (..), RelCoArrR (..), RelE0, RelE1 (..), RelMatch (..), RelMult (..), RelPrim (..), SrcVal (..), relCast, relE1ToRelE0, relExpandS)
import DHCore.Dep.Logical.Open.FundBase (logicalRuntimeSubstList)
import DHCore.Dep.Logical.Open.FundCoer (coSkelO, rcoSkelO)
import DHCore.Dep.Logical.Open.FundEraseBase
import DHCore.Dep.Logical.Open.FundTerm (freshInstLower)
import DHCore.Dep.Logical.Open.Regularity (appLamRArg)
import DHCore.Dep.Logical.Open.Relation (ArrValO (..), BoxValO (..), CoArrRValO (..), CoArrValO (..), World (..))
import DHCore.Dep.Logical.Open.Steps (OuterCast (..), ncsSingle)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (
    NoTypeVarCtx (..),
    SkelTy (..),
    lenSig (..),
    logicalKindToValidU,
    primFromTagTag (..),
    skel0 (..),
    skelSubstCo,
    skelSubstIdxTy,
    skelSubstIndex,
    skelSubstRCo,
    skelUEnvIndep,
    skelUWith (..),
    skelUWithDropShift,
 )
import DHCore.Dep.Logical.SubAction (actCoAt (..), actEAt (..), actRCoAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionAlt (actTyAtFreshZero)
import DHCore.Dep.Logical.SubActionCon (
    actEAtAbsurd,
    actEAtApp,
    actEAtCast,
    actEAtCastR,
    actEAtCoApp,
    actEAtCoAppR,
    actEAtCoLam,
    actEAtCoLamR,
    actEAtLam,
    actEAtLamR,
    actEAtLit,
    actEAtMatch,
    actEAtMultMany,
    actEAtMultMul,
    actEAtMultOne,
    actEAtTApp,
    actEAtTLam,
    actKindAtTy,
    actTyAtAll,
    actTyAtArr,
    actTyAtCoArr,
    actTyAtCoArrR,
    actTyAtMatch,
    actTyAtMultiplicity,
    actTyAtPi,
    actTyAtPrim,
 )
import DHCore.Dep.Logical.SubActionHelp (actTyAtInstCo, actTyAtInstRCo, actTyAtInstTm, actTyAtInstTy, actTyAtLower, actTyAtRetFun)
import DHCore.Dep.Logical.SubstCompose (actKindType, coHasSubstList, hasTypeSubstList, logicalKindSubstList, rcoHasSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKind (..), LogicalRuntimeType (..), LogicalWfCtx (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..))
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, mkRetFun (..), retFunView)
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax hiding (RCoApp, shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The identity world at the empty context.
world0 :: World sig WkId [] []
world0 = World ExtId LWCNil NTVNil NCNil

--------------------------------------------------------------------------------
-- Leaves
--------------------------------------------------------------------------------

-- | 'LTyVar' at Level 0: the related replacements of the variable, projected with 'relE1ToRelE0'.
fundVarE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (x :: Nat) (a :: Ty) ->
    RelSub sig rt g sl rl ->
    LookupEntry g x (ETerm a) ->
    LogicalRuntimeType sig g L0 a ->
    RelRes sig rt sl rl (EVar x) a (RVar x)
fundVarE sig rt rsig g sl x a rs l lrt = case relSubVar g sl x rs l of
    RPTerm rel ->
        relE1ToRelE0
            sig
            rt
            rsig
            (actTyAt Zero Zero sl a)
            (skel0 sig rt (actTyAt Zero Zero sl a))
            (actEAt Zero Zero sl (EVar x))
            Refl
            (logicalRuntimeSubstList sig [] g sl [] a (relSubToSubOk rs) lrt)
            rel

-- | 'LTyVarR': the related replacements of the retained variable.
fundVarRE ::
    foreach (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    RelSub sig rt g sl rl ->
    LookupEntry g x (ERet a) ->
    RelRes sig rt sl rl (EVar x) a (RVar x)
fundVarRE g sl x rs l = case relSubVar g sl x rs l of
    RPRet rel -> rel

-- | 'LTyVarTR': the related replacements of the relevant type variable.
fundVarTRE ::
    foreach (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    RelSub sig rt g sl rl ->
    LookupEntry g x (ETypeR a) ->
    RelRes sig rt sl rl (EVar x) a (RVar x)
fundVarTRE g sl x rs l = case relSubVar g sl x rs l of
    RPTypeR rel -> rel

-- | 'LTyMatch'.
fundMatchE ::
    foreach (sl :: SubList) (m :: MatchFlag) ->
    RelSub sig rt g sl rl ->
    RelRes sig rt sl rl (EMatch m) TMatchability (RCon Zero (matchFlagTag m) [] [])
fundMatchE sl m _ = case actEAtMatch Zero Zero sl m of
    Refl -> case actTyAtMatch Zero Zero sl of
        Refl -> RelMatch (Is m) (SVBare StarRefl) StarRefl

-- | 'LTyMultOne'.
fundMultOneE ::
    foreach (sl :: SubList) ->
    RelSub sig rt g sl rl ->
    RelRes sig rt sl rl EMultOne TMultiplicity (RCon Zero (Succ (Succ Zero)) [] [])
fundMultOneE sl _ = case actEAtMultOne Zero Zero sl of
    Refl -> case actTyAtMultiplicity Zero Zero sl of
        Refl -> RelMultOne (SVBare StarRefl) StarRefl

-- | 'LTyMultMany'.
fundMultManyE ::
    foreach (sl :: SubList) ->
    RelSub sig rt g sl rl ->
    RelRes sig rt sl rl EMultMany TMultiplicity (RCon Zero (Succ (Succ (Succ Zero))) [] [])
fundMultManyE sl _ = case actEAtMultMany Zero Zero sl of
    Refl -> case actTyAtMultiplicity Zero Zero sl of
        Refl -> RelMultMany (SVBare StarRefl) StarRefl

-- | 'LTyMultMul'. The relation at 'SKMult' does not relate the factors.
fundMultMulE ::
    foreach (sl :: SubList) (p :: Expr) (q :: Expr) (rp :: RTerm) (rq :: RTerm) ->
    RelSub sig rt g sl rl ->
    RelRes sig rt sl rl (EMultMul p q) TMultiplicity (RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [rp, rq])
fundMultMulE sl p q _ _ _ = case actEAtMultMul Zero Zero sl p q of
    Refl -> case actTyAtMultiplicity Zero Zero sl of
        Refl -> RelMultMul (Is (actEAt Zero Zero sl p)) (Is (actEAt Zero Zero sl q)) (SVBare StarRefl) StarRefl

-- | 'LTyLit'.
fundLitE ::
    foreach (sl :: SubList) (l :: PrimLit) ->
    RelSub sig rt g sl rl ->
    RelRes sig rt sl rl (ELit l) (TPrim (litType l)) (RLit l)
fundLitE sl l _ = case actEAtLit Zero Zero sl l of
    Refl -> case actTyAtPrim Zero Zero sl (litType l) of
        Refl -> case primFromTagTag (litType l) of
            Refl -> RelPrim (Is l) Refl (SVBare StarRefl) StarRefl

{- | 'LTyAbsurd' at each level: the empty context has no coercion
variables, so the coercion is consistent.
-}
fundAbsurdE ::
    forall lvl rl a res.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (r :: Ty) (co :: Co) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g lvl (EAbsurd r co) a ->
    res
fundAbsurdE sig rt ws lr g sl r co rs der =
    case actEAtAbsurd Zero Zero sl r co of
        Refl -> case hasTypeSubstList sig [] g sl [] (EAbsurd r co) (relSubToSubOk rs) (logicalToHasType sig der) of
            TyAbsurd hco' ap' _ -> absurdOpenWith sig rt [] ws lr NCNil (actCoAt Zero Zero sl co) hco' ap'

--------------------------------------------------------------------------------
-- Term abstractions
--------------------------------------------------------------------------------

-- | 'LTyLam' at Level 0: the body at the extended substitutions, expanded by one beta step on each side.
fundLamE ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalKind sig g L0 a KType ->
    FreshTy Zero b ->
    FundE sig rt (ETerm a : g) body b rb ->
    RelRes sig rt sl rl (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b)) (RLam rb)
fundLamE sig rt g sl rl tm mp a body b rb rs ka fr (FundE fe) =
    case actEAtLam Zero Zero sl tm mp a body of
        Refl -> case actTyAtArr Zero Zero sl tm (TTm (EMatch Unmatchable)) mp a (lowerTy b) of
            Refl -> case actTyAtLower Zero Zero sl b of
                Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (actTyAt Zero (Succ Zero) sl b))) of
                    Refl ->
                        RelArr
                            (AVBareLam (Is tm) (Is (actTyAt Zero Zero sl mp)) (Is (actTyAt Zero Zero sl a)) (Is (actEAt Zero (Succ Zero) sl body)) StarRefl)
                            StarRefl
                            ( \(Is u) (Is ru) dApp relU -> case dApp of
                                TyAppR dLam _ -> case dLam of {}
                                TyApp (TyLam _ _ _ _) du ->
                                    case lowerFresh (actTyAt Zero (Succ Zero) sl b) (actTyAtFreshZero Zero Zero sl b fr) of
                                        Refl -> case substShiftTy Zero (termRepl u) (lowerTy (actTyAt Zero (Succ Zero) sl b)) of
                                            Refl -> case psubstRCons Zero ru rl rb of
                                                Refl ->
                                                    relExpandS
                                                        sig
                                                        rt
                                                        (skel0 sig rt (lowerTy (actTyAt Zero (Succ Zero) sl b)))
                                                        (ncsSingle Refl SBeta)
                                                        (fe (SLCons (RANom (CoRefl unitBody)) u sl) (ru : rl) (RSubCons rs (HitTerm (Is u) du) LTHTerm (case actKindType Zero Zero sl of Refl -> RPTerm (RE1Base (LLiftedResult (logicalKindSubstList sig [] g sl [] a (relSubToSubOk rs) ka)) relU))))
                            )

{- | The field of 'fundLamRE': the body at the extended substitutions,
expanded by one beta step on each side.
-}
lamRKripkeE ::
    forall g res.
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) (u :: Expr) (ru :: RTerm) ->
    RelSub sig rt g sl rl ->
    FundE sig rt (ERet a : g) body b rb ->
    HasType sig [] (EApp (ELamR tm vis (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actEAt Zero (Succ Zero) sl body)) u) res ->
    RelE0 sig rt (skel0 sig rt (actTyAt Zero Zero sl a)) u ru ->
    RelE0
        sig
        rt
        (skel0 sig rt (instTm (actTyAt Zero (Succ Zero) sl b) u))
        (EApp (ELamR tm vis (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actEAt Zero (Succ Zero) sl body)) u)
        (substRTerm Zero ru (psubstR (Succ Zero) rl rb))
lamRKripkeE sig rt sl rl tm vis mp a body b rb u ru rs (FundE fe) dApp relU =
    case psubstRCons Zero ru rl rb of
        Refl ->
            relExpandS
                sig
                rt
                (skel0 sig rt (instTm (actTyAt Zero (Succ Zero) sl b) u))
                (ncsSingle Refl SBetaR)
                ( fe
                    (SLCons (RANom (CoRefl unitBody)) u sl)
                    (ru : rl)
                    ( RSubCons
                        rs
                        (HitRet (Is u) (appLamRArg sig [] tm vis (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actEAt Zero (Succ Zero) sl body) dApp))
                        LTHRet
                        (RPRet relU)
                    )
                )

-- | 'LTyLamR' at Level 0. An unused required binder gives an arrow type ('RequiredUnused').
fundLamRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalKind sig (ERet a : g) L0 b KType ->
    FundE sig rt (ERet a : g) body b rb ->
    RelRes sig rt sl rl (ELamR tm vis mp a body) (mkRetFun tm vis mp a b) (RLam rb)
fundLamRE sig rt rsig g sl rl tm vis mp a body b rb rs kb fe =
    case actEAtLamR Zero Zero sl tm vis mp a body of
        Refl -> case actTyAtRetFun Zero Zero sl tm vis mp a b of
            Refl -> case retFunView tm vis (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actTyAt Zero (Succ Zero) sl b) of
                RequiredUnused fr -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (actTyAt Zero (Succ Zero) sl b))) of
                    Refl ->
                        RelArr
                            (AVBareLamR (Is tm) (Is vis) (Is (actTyAt Zero Zero sl mp)) (Is (actTyAt Zero Zero sl a)) (Is (actEAt Zero (Succ Zero) sl body)) StarRefl)
                            StarRefl
                            ( \(Is u) (Is ru) dApp relU -> case freshInstLower WkId (actTyAt Zero (Succ Zero) sl b) u fr of
                                Refl -> lamRKripkeE sig rt sl rl tm vis mp a body b rb u ru rs fe dApp relU
                            )
                KeptRetained -> case actKindType Zero (Succ Zero) sl of
                    Refl -> case skelUEnvIndep
                        sig
                        rt
                        (lenSig sig)
                        [SKMatch]
                        []
                        (logicalKindToValidU sig rt rsig (actTyAt Zero (Succ Zero) sl b) (NTVRet NTVNil) (logicalKindSubstList sig [] g sl [ERet a] b (relSubToSubOk rs) kb)) of
                        Refl ->
                            RelArr
                                (AVBareLamR (Is tm) (Is vis) (Is (actTyAt Zero Zero sl mp)) (Is (actTyAt Zero Zero sl a)) (Is (actEAt Zero (Succ Zero) sl body)) StarRefl)
                                StarRefl
                                ( \(Is u) (Is ru) dApp relU -> case skelSubstIndex
                                    sig
                                    rt
                                    rsig
                                    u
                                    (actTyAt Zero (Succ Zero) sl b)
                                    (NTVRet NTVNil)
                                    (logicalKindSubstList sig [] g sl [ERet a] b (relSubToSubOk rs) kb) of
                                    Refl -> lamRKripkeE sig rt sl rl tm vis mp a body b rb u ru rs fe dApp relU
                                )

-- | 'LTyApp' at Level 0: eliminate the function result on the argument result.
fundAppE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (f :: Expr) (u :: Expr) (rf :: RTerm) (ru :: RTerm) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 (EApp f u) b ->
    RelRes sig rt sl rl f (TArr tm mf mp a b) rf ->
    RelRes sig rt sl rl u a ru ->
    RelRes sig rt sl rl (EApp f u) b (RApp rf ru)
fundAppE sig rt ws g sl rl f u _ ru tm mf mp a b rs der relF relU =
    case actEAtApp Zero Zero sl f u of
        Refl -> case actTyAtArr Zero Zero sl tm mf mp a b of
            Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (actTyAt Zero Zero sl b)) of
                Refl ->
                    elimRelArr
                        sig
                        rt
                        ws
                        (skel0 sig rt (actTyAt Zero Zero sl a))
                        (skel0 sig rt (actTyAt Zero Zero sl b))
                        (actEAt Zero Zero sl f)
                        (actEAt Zero Zero sl u)
                        (psubstR Zero rl ru)
                        (hasTypeSubstList sig [] g sl [] (EApp f u) (relSubToSubOk rs) (logicalToHasType sig der))
                        relF
                        relU

-- | 'LTyAppR' at Level 0: eliminate the function result on the argument result.
fundAppRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (f :: Expr) (u :: Expr) (rf :: RTerm) (ru :: RTerm) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 (EApp f u) (instTm b u) ->
    LogicalHasType sig g L0 f (TPi tm vis mp a b) ->
    RelRes sig rt sl rl f (TPi tm vis mp a b) rf ->
    RelRes sig rt sl rl u a ru ->
    RelRes sig rt sl rl (EApp f u) (instTm b u) (RApp rf ru)
fundAppRE sig rt ws rsig g sl rl f u _ ru tm vis mp a b rs der df relF relU =
    case actEAtApp Zero Zero sl f u of
        Refl -> case actTyAtPi Zero Zero sl tm vis mp a b of
            Refl -> case actTyAtInstTm Zero Zero sl b u of
                Refl -> case logicalRuntimeSubstList sig [] g sl [] (TPi tm vis mp a b) (relSubToSubOk rs) (logicalRegularity0 sig g f (TPi tm vis mp a b) df) of
                    LLiftedResult kFun -> case kFun of
                        LKPi _ _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt Zero (Succ Zero) sl b) (NTVRet NTVNil) kb') of
                            Refl -> case skelSubstIndex sig rt rsig (actEAt Zero Zero sl u) (actTyAt Zero (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                Refl ->
                                    elimRelArr
                                        sig
                                        rt
                                        ws
                                        (skel0 sig rt (actTyAt Zero Zero sl a))
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt Zero (Succ Zero) sl b)))
                                        (actEAt Zero Zero sl f)
                                        (actEAt Zero Zero sl u)
                                        (psubstR Zero rl ru)
                                        (hasTypeSubstList sig [] g sl [] (EApp f u) (relSubToSubOk rs) (logicalToHasType sig der))
                                        relF
                                        relU
                        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl

--------------------------------------------------------------------------------
-- Type abstractions
--------------------------------------------------------------------------------

-- | 'LTyTLamIdx' at Level 0. The runtime argument of the type is 'RAbsurd'.
fundTLamIdxE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (a :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalKind sig (EType (KTy a) : g) L0 b KType ->
    FundE sig rt (EType (KTy a) : g) body b rb ->
    RelRes sig rt sl rl (ETLam tm (KTy a) body) (TAll tm (TTm (EMatch Unmatchable)) (KTy a) b) (RBox rb)
fundTLamIdxE sig rt rsig g sl rl tm a body b rb rs kb (FundE fe) =
    case actEAtTLam Zero Zero sl tm (KTy a) body of
        Refl -> case actTyAtAll Zero Zero sl tm (TTm (EMatch Unmatchable)) (KTy a) b of
            Refl -> case actKindAtTy Zero Zero sl a of
                Refl -> case actKindType Zero (Succ Zero) sl of
                    Refl -> case skelUEnvIndep
                        sig
                        rt
                        (lenSig sig)
                        [SKMatch]
                        []
                        (logicalKindToValidU sig rt rsig (actTyAt Zero (Succ Zero) sl b) (NTVTypeIdx NTVNil) (logicalKindSubstList sig [] g sl [EType (KTy a)] b (relSubToSubOk rs) kb)) of
                        Refl ->
                            RelBox
                                (BVBare (Is tm) (Is (actTyAt Zero Zero sl a)) (Is (actEAt Zero (Succ Zero) sl body)) StarRefl)
                                StarRefl
                                ( \(Is t) dTApp -> case dTApp of
                                    TyTApp (TyTLam _ _ _) kt -> case skelSubstIdxTy
                                        sig
                                        rt
                                        rsig
                                        t
                                        (actTyAt Zero (Succ Zero) sl b)
                                        (NTVTypeIdx NTVNil)
                                        (logicalKindSubstList sig [] g sl [EType (KTy a)] b (relSubToSubOk rs) kb) of
                                        Refl -> case psubstRCons Zero RAbsurd rl rb of
                                            Refl ->
                                                relExpandS
                                                    sig
                                                    rt
                                                    (skel0 sig rt (instTy (actTyAt Zero (Succ Zero) sl b) t))
                                                    (ncsSingle Refl STBeta)
                                                    (fe (SLCons (RANom (CoRefl unitBody)) (unreflect t) sl) (RAbsurd : rl) (RSubCons rs (HitType (Is t) kt) LTHIdx RPType))
                                )

-- | 'LTyTAppIdx' at Level 0: eliminate the function result on the index type.
fundTAppIdxE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (f :: Expr) (rf :: RTerm) (t :: Ty) (tm :: TermMode) (mf :: Ty) (a :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 (ETApp f t) (instTy b t) ->
    LogicalHasType sig g L0 f (TAll tm mf (KTy a) b) ->
    RelRes sig rt sl rl f (TAll tm mf (KTy a) b) rf ->
    RelRes sig rt sl rl (ETApp f t) (instTy b t) (RUnbox rf)
fundTAppIdxE sig rt ws rsig g sl f _ t tm mf a b rs der df relF =
    case actEAtTApp Zero Zero sl f t of
        Refl -> case actTyAtAll Zero Zero sl tm mf (KTy a) b of
            Refl -> case actKindAtTy Zero Zero sl a of
                Refl -> case actTyAtInstTy sig [] g Zero sl b t (relSubToSubOk rs) of
                    Refl -> case logicalRuntimeSubstList sig [] g sl [] (TAll tm mf (KTy a) b) (relSubToSubOk rs) (logicalRegularity0 sig g f (TAll tm mf (KTy a) b) df) of
                        LLiftedResult kFun -> case kFun of
                            LKAllIdx _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt Zero (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb') of
                                Refl -> case skelSubstIdxTy sig rt rsig (actTyAt Zero Zero sl t) (actTyAt Zero (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb' of
                                    Refl ->
                                        elimRelBox
                                            sig
                                            rt
                                            ws
                                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt Zero (Succ Zero) sl b)))
                                            (actEAt Zero Zero sl f)
                                            (actTyAt Zero Zero sl t)
                                            (hasTypeSubstList sig [] g sl [] (ETApp f t) (relSubToSubOk rs) (logicalToHasType sig der))
                                            relF
                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl

--------------------------------------------------------------------------------
-- Coercion abstractions
--------------------------------------------------------------------------------

-- | 'LTyCoLam' at Level 0. The runtime argument of the coercion is 'RAbsurd'.
fundCoLamE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (t1 :: Ty) (t2 :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalKind sig (ECoer t1 t2 : g) L0 b KType ->
    FundE sig rt (ECoer t1 t2 : g) body b rb ->
    RelRes sig rt sl rl (ECoLam t1 t2 body) (TCoArr t1 t2 b) (RCoLam rb)
fundCoLamE sig rt rsig g sl rl t1 t2 body b rb rs kb (FundE fe) =
    case actEAtCoLam Zero Zero sl t1 t2 body of
        Refl -> case actTyAtCoArr Zero Zero sl t1 t2 b of
            Refl -> case actKindType Zero (Succ Zero) sl of
                Refl -> case skelUEnvIndep
                    sig
                    rt
                    (lenSig sig)
                    [SKMatch]
                    []
                    (logicalKindToValidU sig rt rsig (actTyAt Zero (Succ Zero) sl b) (NTVCoer NTVNil) (logicalKindSubstList sig [] g sl [ECoer t1 t2] b (relSubToSubOk rs) kb)) of
                    Refl ->
                        RelCoArr
                            (CAVBare (Is (actTyAt Zero Zero sl t1)) (Is (actTyAt Zero Zero sl t2)) (Is (actEAt Zero (Succ Zero) sl body)) StarRefl)
                            StarRefl
                            ( \(Is co) dCoApp -> case dCoApp of
                                TyCoApp (TyCoLam _ _ _ _) hco -> case skelSubstCo
                                    sig
                                    rt
                                    rsig
                                    co
                                    (actTyAt Zero (Succ Zero) sl b)
                                    (NTVCoer NTVNil)
                                    (logicalKindSubstList sig [] g sl [ECoer t1 t2] b (relSubToSubOk rs) kb) of
                                    Refl -> case psubstRCons Zero RAbsurd rl rb of
                                        Refl ->
                                            relExpandS
                                                sig
                                                rt
                                                (skel0 sig rt (instCo (actTyAt Zero (Succ Zero) sl b) co))
                                                (ncsSingle Refl SCoBeta)
                                                (fe (SLCons (RANom co) (ETy unitBody) sl) (RAbsurd : rl) (RSubCons rs (HitCoer (Is co) hco) LTHCoer RPCoer))
                            )

-- | 'LTyCoLamR' at Level 0. The runtime argument of the coercion is 'RAbsurd'.
fundCoLamRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (t1 :: Ty) (t2 :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalKind sig (ECoerR t1 t2 : g) L0 b KType ->
    FundE sig rt (ECoerR t1 t2 : g) body b rb ->
    RelRes sig rt sl rl (ECoLamR t1 t2 body) (TCoArrR t1 t2 b) (RCoLam rb)
fundCoLamRE sig rt rsig g sl rl t1 t2 body b rb rs kb (FundE fe) =
    case actEAtCoLamR Zero Zero sl t1 t2 body of
        Refl -> case actTyAtCoArrR Zero Zero sl t1 t2 b of
            Refl -> case actKindType Zero (Succ Zero) sl of
                Refl -> case skelUEnvIndep
                    sig
                    rt
                    (lenSig sig)
                    [SKMatch]
                    []
                    (logicalKindToValidU sig rt rsig (actTyAt Zero (Succ Zero) sl b) (NTVCoerR NTVNil) (logicalKindSubstList sig [] g sl [ECoerR t1 t2] b (relSubToSubOk rs) kb)) of
                    Refl ->
                        RelCoArrR
                            (CARBare (Is (actTyAt Zero Zero sl t1)) (Is (actTyAt Zero Zero sl t2)) (Is (actEAt Zero (Succ Zero) sl body)) StarRefl)
                            StarRefl
                            ( \(Is rco) dCoAppR -> case dCoAppR of
                                TyCoAppR (TyCoLamR _ _ _ _) hrco -> case skelSubstRCo
                                    sig
                                    rt
                                    rsig
                                    rco
                                    (actTyAt Zero (Succ Zero) sl b)
                                    (NTVCoerR NTVNil)
                                    (logicalKindSubstList sig [] g sl [ECoerR t1 t2] b (relSubToSubOk rs) kb) of
                                    Refl -> case psubstRCons Zero RAbsurd rl rb of
                                        Refl ->
                                            relExpandS
                                                sig
                                                rt
                                                (skel0 sig rt (instRCo (actTyAt Zero (Succ Zero) sl b) rco))
                                                (ncsSingle Refl SCoBetaR)
                                                (fe (SLCons (RARep rco) (ETy unitBody) sl) (RAbsurd : rl) (RSubCons rs (HitRep (Is rco) hrco) LTHCoerR RPCoerR))
                            )

-- | 'LTyCoApp' at Level 0: eliminate the function result on the coercion.
fundCoAppE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (f :: Expr) (rf :: RTerm) (co :: Co) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 (ECoApp f co) (instCo b co) ->
    LogicalHasType sig g L0 f (TCoArr t1 t2 b) ->
    RelRes sig rt sl rl f (TCoArr t1 t2 b) rf ->
    RelRes sig rt sl rl (ECoApp f co) (instCo b co) (RCoApp rf)
fundCoAppE sig rt ws rsig g sl f _ co t1 t2 b rs der df relF =
    case actEAtCoApp Zero Zero sl f co of
        Refl -> case actTyAtCoArr Zero Zero sl t1 t2 b of
            Refl -> case actTyAtInstCo Zero Zero sl b co of
                Refl -> case logicalRuntimeSubstList sig [] g sl [] (TCoArr t1 t2 b) (relSubToSubOk rs) (logicalRegularity0 sig g f (TCoArr t1 t2 b) df) of
                    LLiftedResult kFun -> case kFun of
                        LKCoArr _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt Zero (Succ Zero) sl b) (NTVCoer NTVNil) kb') of
                            Refl -> case skelSubstCo sig rt rsig (actCoAt Zero Zero sl co) (actTyAt Zero (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                Refl ->
                                    elimRelCoArr
                                        sig
                                        rt
                                        ws
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt Zero (Succ Zero) sl b)))
                                        (actEAt Zero Zero sl f)
                                        (actCoAt Zero Zero sl co)
                                        (hasTypeSubstList sig [] g sl [] (ECoApp f co) (relSubToSubOk rs) (logicalToHasType sig der))
                                        relF
                        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl

-- | 'LTyCoAppR' at Level 0: eliminate the function result on the coercion.
fundCoAppRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (f :: Expr) (rf :: RTerm) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 (ECoAppR f rco) (instRCo b rco) ->
    LogicalHasType sig g L0 f (TCoArrR t1 t2 b) ->
    RelRes sig rt sl rl f (TCoArrR t1 t2 b) rf ->
    RelRes sig rt sl rl (ECoAppR f rco) (instRCo b rco) (RCoApp rf)
fundCoAppRE sig rt ws rsig g sl f _ rco t1 t2 b rs der df relF =
    case actEAtCoAppR Zero Zero sl f rco of
        Refl -> case actTyAtCoArrR Zero Zero sl t1 t2 b of
            Refl -> case actTyAtInstRCo Zero Zero sl b rco of
                Refl -> case logicalRuntimeSubstList sig [] g sl [] (TCoArrR t1 t2 b) (relSubToSubOk rs) (logicalRegularity0 sig g f (TCoArrR t1 t2 b) df) of
                    LLiftedResult kFun -> case kFun of
                        LKCoArrR _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig (actTyAt Zero (Succ Zero) sl b) (NTVCoerR NTVNil) kb') of
                            Refl -> case skelSubstRCo sig rt rsig (actRCoAt Zero Zero sl rco) (actTyAt Zero (Succ Zero) sl b) (NTVCoerR NTVNil) kb' of
                                Refl ->
                                    elimRelCoArrR
                                        sig
                                        rt
                                        ws
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (actTyAt Zero (Succ Zero) sl b)))
                                        (actEAt Zero Zero sl f)
                                        (actRCoAt Zero Zero sl rco)
                                        (hasTypeSubstList sig [] g sl [] (ECoAppR f rco) (relSubToSubOk rs) (logicalToHasType sig der))
                                        relF
                        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl

--------------------------------------------------------------------------------
-- Casts
--------------------------------------------------------------------------------

{- | 'LTyCast' and 'LTyCastPrim'. The coercion keeps the skeleton, and the
runtime term does not change. The two rules differ only in the kinding of
the target type, which is an argument here.
-}
fundCastE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (e :: Expr) (r :: RTerm) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 e t1 ->
    CoHas sig g co t1 t2 ->
    LogicalKind sig g L0 t2 k2 ->
    RelRes sig rt sl rl e t1 r ->
    RelRes sig rt sl rl (ECast e co) t2 r
fundCastE sig rt ws ls lr g sl e _ co t1 t2 rs de hco kt2 relE =
    case actEAtCast Zero Zero sl e co of
        Refl -> case coSkelO
            sig
            rt
            ws
            ls
            lr
            []
            (actCoAt Zero Zero sl co)
            (actTyAt Zero Zero sl t1)
            (actTyAt Zero Zero sl t2)
            world0
            (logicalRuntimeSubstList sig [] g sl [] t1 (relSubToSubOk rs) (logicalRegularity0 sig g e t1 de))
            (logicalKindSubstList sig [] g sl [] t2 (relSubToSubOk rs) kt2)
            (coHasSubstList sig [] g sl [] co (relSubToSubOk rs) hco) of
            Refl -> relCast sig rt (skel0 sig rt (actTyAt Zero Zero sl t1)) (actEAt Zero Zero sl e) (OCNom (actCoAt Zero Zero sl co)) relE

-- | 'LTyCastR' and 'LTyCastRPrim'. See 'fundCastE'.
fundCastRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (e :: Expr) (r :: RTerm) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 e t1 ->
    RCoHas sig g rco t1 t2 ->
    LogicalKind sig g L0 t2 k2 ->
    RelRes sig rt sl rl e t1 r ->
    RelRes sig rt sl rl (ECastR e rco) t2 r
fundCastRE sig rt ws ls lr g sl e _ rco t1 t2 rs de hrco kt2 relE =
    case actEAtCastR Zero Zero sl e rco of
        Refl -> case rcoSkelO
            sig
            rt
            ws
            ls
            lr
            []
            (actRCoAt Zero Zero sl rco)
            (actTyAt Zero Zero sl t1)
            (actTyAt Zero Zero sl t2)
            world0
            (logicalRuntimeSubstList sig [] g sl [] t1 (relSubToSubOk rs) (logicalRegularity0 sig g e t1 de))
            (logicalKindSubstList sig [] g sl [] t2 (relSubToSubOk rs) kt2)
            (rcoHasSubstList sig [] g sl [] rco (relSubToSubOk rs) hrco) of
            Refl -> relCast sig rt (skel0 sig rt (actTyAt Zero Zero sl t1)) (actEAt Zero Zero sl e) (OCRep (actRCoAt Zero Zero sl rco)) relE
