{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The cases of the binary fundamental lemma for erasure at Level 1
(step 13b-5b'): the variable, the embedding of Level 0, and the term,
type and coercion abstractions and their eliminators. Each case is a
lemma at one pair of related substitutions, as in
"DHCore.Dep.Logical.Open.FundEraseTerm", with 'RelE1' as the result.
'LTyAbsurd' at Level 1 uses 'fundAbsurdE'. See Note [The erasure
relation at Level 1] in "DHCore.Dep.Logical.Open.EraseRel".

An eliminator matches 'RelE1' in a clause head, and its type parameters
are the parts of the function type. The 'RE1Base' clause eliminates the
Level 0 relation with the eliminator of
"DHCore.Dep.Logical.Open.FundEraseBase" and takes the runtime type of
the result from the kinding in 'RE1Base'. The other clause applies the
field of the abstraction and expands the result on both sides.
-}
module DHCore.Dep.Logical.Open.FundEraseL1 (
    -- * Eliminators
    elimRelE1Arr,
    elimRelE1Pi,
    elimRelE1AllIdx,
    elimRelE1All,
    elimRelE1CoArr,
    elimRelE1CoArrR,

    -- * Leaves
    fundVarE1,
    fund0To1E,

    -- * Term abstractions
    fundLamE1,
    fundLamRE1,
    fundAppE1,
    fundAppRE1,

    -- * Type abstractions
    fundTLamIdxE1,
    fundTLamTypeE1,
    fundTAppIdxE1,
    fundTAppTypeE1,

    -- * Coercion abstractions
    fundCoLamE1,
    fundCoLamRE1,
    fundCoAppE1,
    fundCoAppRE1,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.EraseThm (RStep (..), RTerm (..), substRTerm (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstR (..), psubstRCons)
import DHCore.Dep.Fresh (FreshTy)
import DHCore.Dep.Hilbert.SystemTCompileCore (rStepsAppL, rStepsCoApp, rStepsUnbox)
import DHCore.Dep.Lemmas (substShiftTy (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), logicalKindSubst (..), logicalRegularity0 (..), tConAppAbsurd (..))
import DHCore.Dep.Logical.Open.EraseRel (RelE0, RelE1 (..), relE1ExpandR, relE1ExpandS)
import DHCore.Dep.Logical.Open.FundBase (logicalRuntimeSubstList)
import DHCore.Dep.Logical.Open.FundEraseBase
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime, freshInstLower)
import DHCore.Dep.Logical.Open.Regularity (appLamRArg)
import DHCore.Dep.Logical.Open.Relation (BareArrValO (..))
import DHCore.Dep.Logical.Open.Steps (ncsSingle, preserveNcs, stepsAppL, stepsCoAppL, stepsCoAppRL, stepsTAppL)
import DHCore.Dep.Logical.Skeleton (
    NoTypeVarCtx (..),
    SkelTy (..),
    lenSig (..),
    logicalKindToValidU,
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
    actEAtApp,
    actEAtCoApp,
    actEAtCoAppR,
    actEAtCoLam,
    actEAtCoLamR,
    actEAtLam,
    actEAtLamR,
    actEAtTApp,
    actEAtTLam,
    actKindAtTy,
    actTyAtAll,
    actTyAtArr,
    actTyAtCoArr,
    actTyAtCoArrR,
    actTyAtPi,
 )
import DHCore.Dep.Logical.SubActionHelp (actTyAtInstCo, actTyAtInstRCo, actTyAtInstTm, actTyAtInstTy, actTyAtLower, actTyAtRetFun)
import DHCore.Dep.Logical.SubstCompose (actKindType, coHasSubstList, hasKindSubstList, hasTypeSubstList, logicalKindSubstList, rcoHasSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKind (..), LogicalRuntimeType (..), logicalToHasKind, logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, mkRetFun (..), retFunView)
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..), SubstAt (..))
import DHCore.Dep.Syntax hiding (RCoApp, shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

--------------------------------------------------------------------------------
-- Eliminators
--------------------------------------------------------------------------------

-- | The application of a bare function value steps to the application of its abstraction.
bareStepsAppL :: BareArrValO sig g f lam -> NonCastSteps sig g (EApp f u) (EApp lam u)
bareStepsAppL (BAVLam _ _ _ _ st) = stepsAppL st
bareStepsAppL (BAVLamR _ _ _ _ _ st) = stepsAppL st

-- | Eliminate 'RelE1' at a function type on an application.
elimRelE1Arr ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (a :: Ty) (b :: Ty) (f :: Expr) (u :: Expr) (ru :: RTerm) ->
    HasType sig [] (EApp f u) res ->
    RelE1 sig rt (TArr tm mf mp a b) f rf ->
    RelE0 sig rt (skel0 sig rt a) u ru ->
    RelE1 sig rt b (EApp f u) (RApp rf ru)
elimRelE1Arr sig rt ws a b f u ru dApp (RE1Base lrt rel0) relU =
    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy b) of
        Refl -> RE1Base (arrCodRuntime lrt) (elimRelArr sig rt ws (skel0 sig rt a) (skel0 sig rt b) f u ru dApp rel0 relU)
elimRelE1Arr sig rt ws _ b f u ru dApp (RE1Arr (Is lam) bav rst fn) relU =
    relE1ExpandS
        sig
        rt
        b
        (bareStepsAppL bav)
        ( relE1ExpandR
            sig
            rt
            b
            (starTrans (rStepsAppL ru rst) (starSingle RSBeta))
            (fn (Is u) (Is ru) (preserveNcs sig [] ws (EApp f u) (EApp lam u) dApp (bareStepsAppL bav)) relU)
        )

-- | Eliminate 'RelE1' at a dependent function type on an application.
elimRelE1Pi ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) (f :: Expr) (u :: Expr) (ru :: RTerm) ->
    HasType sig [] (EApp f u) res ->
    HasType sig [] u a ->
    RelE1 sig rt (TPi tm vis mp a b) f rf ->
    RelE0 sig rt (skel0 sig rt a) u ru ->
    RelE1 sig rt (instTm b u) (EApp f u) (RApp rf ru)
elimRelE1Pi sig rt ws rsig _ _ _ a b f u ru dApp du (RE1Base lrt rel0) relU = case lrt of
    LLiftedResult kFun -> case kFun of
        LKPi _ _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig b (NTVRet NTVNil) kb') of
            Refl -> case skelSubstIndex sig rt rsig u b (NTVRet NTVNil) kb' of
                Refl ->
                    RE1Base
                        (LLiftedResult (logicalKindSubst sig Zero [ERet a] [] (RANom (CoRefl unitBody)) u b (SZ (Is (ERet a)) (HitRet (Is u) du)) LTHRet kb'))
                        (elimRelArr sig rt ws (skel0 sig rt a) (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b)) f u ru dApp rel0 relU)
        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
elimRelE1Pi sig rt ws _ tm vis mp a b f u ru dApp _ (RE1Pi _ (Is body) st rst fn) relU =
    relE1ExpandS
        sig
        rt
        (instTm b u)
        (stepsAppL st)
        ( relE1ExpandR
            sig
            rt
            (instTm b u)
            (starTrans (rStepsAppL ru rst) (starSingle RSBeta))
            (fn (Is u) (Is ru) (preserveNcs sig [] ws (EApp f u) (EApp (ELamR tm vis mp a body) u) dApp (stepsAppL st)) relU)
        )

-- | Eliminate 'RelE1' at a type abstraction over an index kind on an index type.
elimRelE1AllIdx ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (a :: Ty) (b :: Ty) (f :: Expr) (t :: Ty) ->
    HasType sig [] (ETApp f t) res ->
    HasKind sig [] t (KTy a) ->
    RelE1 sig rt (TAll tm mf (KTy a) b) f rf ->
    RelE1 sig rt (instTy b t) (ETApp f t) (RUnbox rf)
elimRelE1AllIdx sig rt ws rsig a b f t dTApp kt (RE1Base lrt rel0) = case lrt of
    LLiftedResult kFun -> case kFun of
        LKAllIdx _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig b (NTVTypeIdx NTVNil) kb') of
            Refl -> case skelSubstIdxTy sig rt rsig t b (NTVTypeIdx NTVNil) kb' of
                Refl ->
                    RE1Base
                        (LLiftedResult (logicalKindSubst sig Zero [EType (KTy a)] [] (RANom (CoRefl unitBody)) (unreflect t) b (SZ (Is (EType (KTy a))) (HitType (Is t) kt)) LTHIdx kb'))
                        (elimRelBox sig rt ws (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b)) f t dTApp rel0)
        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
elimRelE1AllIdx sig rt ws _ a b f t dTApp kt (RE1AllIdx (Is tm) (Is body) st rst fn) =
    relE1ExpandS
        sig
        rt
        (instTy b t)
        (stepsTAppL st)
        ( relE1ExpandR
            sig
            rt
            (instTy b t)
            (starTrans (rStepsUnbox rst) (starSingle RSUnbox))
            (fn (Is t) kt (preserveNcs sig [] ws (ETApp f t) (ETApp (ETLam tm (KTy a) body) t) dTApp (stepsTAppL st)))
        )

{- | Eliminate 'RelE1' at a type abstraction over 'KType' on a type. A
type abstraction over 'KType' is not a runtime type of Level 0, so the
'RE1Base' clause is absurd.
-}
elimRelE1All ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (b :: Ty) (f :: Expr) (t :: Ty) ->
    HasType sig [] (ETApp f t) res ->
    LogicalKind sig [] L0 t KType ->
    RelE1 sig rt (TAll tm mf KType b) f rf ->
    RelE1 sig rt (instTy b t) (ETApp f t) (RUnbox rf)
elimRelE1All _ _ _ _ _ _ _ _ (RE1Base lrt _) = case lrt of
    LLiftedResult k -> case k of
        LKAllIdx _ wk _ -> case wk of {}
        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
elimRelE1All sig rt ws b f t dTApp kt (RE1AllType (Is tm) (Is body) st rst fn) =
    relE1ExpandS
        sig
        rt
        (instTy b t)
        (stepsTAppL st)
        ( relE1ExpandR
            sig
            rt
            (instTy b t)
            (starTrans (rStepsUnbox rst) (starSingle RSUnbox))
            (fn (Is t) kt (preserveNcs sig [] ws (ETApp f t) (ETApp (ETLam tm KType body) t) dTApp (stepsTAppL st)))
        )

-- | Eliminate 'RelE1' at a nominal coercion abstraction on a coercion.
elimRelE1CoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (t1 :: Ty) (t2 :: Ty) (b :: Ty) (f :: Expr) (co :: Co) ->
    HasType sig [] (ECoApp f co) res ->
    CoHas sig [] co t1 t2 ->
    RelE1 sig rt (TCoArr t1 t2 b) f rf ->
    RelE1 sig rt (instCo b co) (ECoApp f co) (RCoApp rf)
elimRelE1CoArr sig rt ws rsig t1 t2 b f co dCoApp hco (RE1Base lrt rel0) = case lrt of
    LLiftedResult kFun -> case kFun of
        LKCoArr _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig b (NTVCoer NTVNil) kb') of
            Refl -> case skelSubstCo sig rt rsig co b (NTVCoer NTVNil) kb' of
                Refl ->
                    RE1Base
                        (LLiftedResult (logicalKindSubst sig Zero [ECoer t1 t2] [] (RANom co) (ETy unitBody) b (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) hco)) LTHCoer kb'))
                        (elimRelCoArr sig rt ws (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b)) f co dCoApp rel0)
        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
elimRelE1CoArr sig rt ws _ t1 t2 b f co dCoApp hco (RE1CoArr (Is body) st rst fn) =
    relE1ExpandS
        sig
        rt
        (instCo b co)
        (stepsCoAppL st)
        ( relE1ExpandR
            sig
            rt
            (instCo b co)
            (starTrans (rStepsCoApp rst) (starSingle RSCoBeta))
            (fn (Is co) hco (preserveNcs sig [] ws (ECoApp f co) (ECoApp (ECoLam t1 t2 body) co) dCoApp (stepsCoAppL st)))
        )

-- | Eliminate 'RelE1' at a representational coercion abstraction on a coercion.
elimRelE1CoArrR ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (t1 :: Ty) (t2 :: Ty) (b :: Ty) (f :: Expr) (rco :: RCo) ->
    HasType sig [] (ECoAppR f rco) res ->
    RCoHas sig [] rco t1 t2 ->
    RelE1 sig rt (TCoArrR t1 t2 b) f rf ->
    RelE1 sig rt (instRCo b rco) (ECoAppR f rco) (RCoApp rf)
elimRelE1CoArrR sig rt ws rsig t1 t2 b f rco dCoApp hrco (RE1Base lrt rel0) = case lrt of
    LLiftedResult kFun -> case kFun of
        LKCoArrR _ _ kb' -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (logicalKindToValidU sig rt rsig b (NTVCoerR NTVNil) kb') of
            Refl -> case skelSubstRCo sig rt rsig rco b (NTVCoerR NTVNil) kb' of
                Refl ->
                    RE1Base
                        (LLiftedResult (logicalKindSubst sig Zero [ECoerR t1 t2] [] (RARep rco) (ETy unitBody) b (SZ (Is (ECoerR t1 t2)) (HitRep (Is rco) hrco)) LTHCoerR kb'))
                        (elimRelCoArrR sig rt ws (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b)) f rco dCoApp rel0)
        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
elimRelE1CoArrR sig rt ws _ t1 t2 b f rco dCoApp hrco (RE1CoArrR (Is body) st rst fn) =
    relE1ExpandS
        sig
        rt
        (instRCo b rco)
        (stepsCoAppRL st)
        ( relE1ExpandR
            sig
            rt
            (instRCo b rco)
            (starTrans (rStepsCoApp rst) (starSingle RSCoBeta))
            (fn (Is rco) hrco (preserveNcs sig [] ws (ECoAppR f rco) (ECoAppR (ECoLamR t1 t2 body) rco) dCoApp (stepsCoAppRL st)))
        )

--------------------------------------------------------------------------------
-- Leaves
--------------------------------------------------------------------------------

-- | 'LTyVar' at Level 1: the related replacements of the variable.
fundVarE1 ::
    foreach (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    RelSub sig rt g sl rl ->
    LookupEntry g x (ETerm a) ->
    RelRes1 sig rt sl rl (EVar x) a (RVar x)
fundVarE1 g sl x rs l = case relSubVar g sl x rs l of
    RPTerm rel -> rel

-- | 'LTy0To1': the Level 0 result of the premise, with the runtime type of its type.
fund0To1E ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (e :: Expr) (a :: Ty) (r :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L0 e a ->
    RelRes sig rt sl rl e a r ->
    RelRes1 sig rt sl rl e a r
fund0To1E sig _ g sl e a _ rs d0 rel =
    RE1Base (logicalRuntimeSubstList sig [] g sl [] a (relSubToSubOk rs) (logicalRegularity0 sig g e a d0)) rel

--------------------------------------------------------------------------------
-- Term abstractions
--------------------------------------------------------------------------------

-- | 'LTyLam' at Level 1: the body at the extended substitutions, expanded by one beta step on each side.
fundLamE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    LogicalKind sig g L0 a KType ->
    FreshTy Zero b ->
    FundE1 sig rt (ETerm a : g) body b rb ->
    RelRes1 sig rt sl rl (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b)) (RLam rb)
fundLamE1 sig rt g sl rl tm mp a body b rb rs ka fr (FundE1 fe) =
    case actEAtLam Zero Zero sl tm mp a body of
        Refl -> case actTyAtArr Zero Zero sl tm (TTm (EMatch Unmatchable)) mp a (lowerTy b) of
            Refl -> case actTyAtLower Zero Zero sl b of
                Refl ->
                    RE1Arr
                        (Is (ELam tm (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actEAt Zero (Succ Zero) sl body)))
                        (BAVLam (Is tm) (Is (actTyAt Zero Zero sl mp)) (Is (actTyAt Zero Zero sl a)) (Is (actEAt Zero (Succ Zero) sl body)) StarRefl)
                        StarRefl
                        ( \(Is u) (Is ru) dApp relU -> case dApp of
                            TyAppR dLam _ -> case dLam of {}
                            TyApp (TyLam _ _ _ _) du ->
                                case lowerFresh (actTyAt Zero (Succ Zero) sl b) (actTyAtFreshZero Zero Zero sl b fr) of
                                    Refl -> case substShiftTy Zero (termRepl u) (lowerTy (actTyAt Zero (Succ Zero) sl b)) of
                                        Refl -> case psubstRCons Zero ru rl rb of
                                            Refl ->
                                                relE1ExpandS
                                                    sig
                                                    rt
                                                    (lowerTy (actTyAt Zero (Succ Zero) sl b))
                                                    (ncsSingle Refl SBeta)
                                                    (fe (SLCons (RANom (CoRefl unitBody)) u sl) (ru : rl) (RSubCons rs (HitTerm (Is u) du) LTHTerm (case actKindType Zero Zero sl of Refl -> RPTerm (RE1Base (LLiftedResult (logicalKindSubstList sig [] g sl [] a (relSubToSubOk rs) ka)) relU))))
                        )

{- | The field of 'fundLamRE1': the body at the extended substitutions,
expanded by one beta step on each side.
-}
lamRKripkeE1 ::
    forall g res.
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) (u :: Expr) (ru :: RTerm) ->
    RelSub sig rt g sl rl ->
    FundE1 sig rt (ERet a : g) body b rb ->
    HasType sig [] (EApp (ELamR tm vis (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actEAt Zero (Succ Zero) sl body)) u) res ->
    RelE0 sig rt (skel0 sig rt (actTyAt Zero Zero sl a)) u ru ->
    RelE1
        sig
        rt
        (instTm (actTyAt Zero (Succ Zero) sl b) u)
        (EApp (ELamR tm vis (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actEAt Zero (Succ Zero) sl body)) u)
        (substRTerm Zero ru (psubstR (Succ Zero) rl rb))
lamRKripkeE1 sig rt sl rl tm vis mp a body b rb u ru rs (FundE1 fe) dApp relU =
    case psubstRCons Zero ru rl rb of
        Refl ->
            relE1ExpandS
                sig
                rt
                (instTm (actTyAt Zero (Succ Zero) sl b) u)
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

-- | 'LTyLamR' at Level 1. An unused required binder gives an arrow type ('RequiredUnused').
fundLamRE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    FundE1 sig rt (ERet a : g) body b rb ->
    RelRes1 sig rt sl rl (ELamR tm vis mp a body) (mkRetFun tm vis mp a b) (RLam rb)
fundLamRE1 sig rt sl rl tm vis mp a body b rb rs fe =
    case actEAtLamR Zero Zero sl tm vis mp a body of
        Refl -> case actTyAtRetFun Zero Zero sl tm vis mp a b of
            Refl -> case retFunView tm vis (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actTyAt Zero (Succ Zero) sl b) of
                RequiredUnused fr ->
                    RE1Arr
                        (Is (ELamR tm vis (actTyAt Zero Zero sl mp) (actTyAt Zero Zero sl a) (actEAt Zero (Succ Zero) sl body)))
                        (BAVLamR (Is tm) (Is vis) (Is (actTyAt Zero Zero sl mp)) (Is (actTyAt Zero Zero sl a)) (Is (actEAt Zero (Succ Zero) sl body)) StarRefl)
                        StarRefl
                        ( \(Is u) (Is ru) dApp relU -> case freshInstLower WkId (actTyAt Zero (Succ Zero) sl b) u fr of
                            Refl -> lamRKripkeE1 sig rt sl rl tm vis mp a body b rb u ru rs fe dApp relU
                        )
                KeptRetained ->
                    RE1Pi
                        (Is tm)
                        (Is (actEAt Zero (Succ Zero) sl body))
                        StarRefl
                        StarRefl
                        (\(Is u) (Is ru) dApp relU -> lamRKripkeE1 sig rt sl rl tm vis mp a body b rb u ru rs fe dApp relU)

-- | 'LTyApp' at Level 1: eliminate the function result on the argument result.
fundAppE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (f :: Expr) (u :: Expr) (rf :: RTerm) (ru :: RTerm) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L1 (EApp f u) b ->
    RelRes1 sig rt sl rl f (TArr tm mf mp a b) rf ->
    RelRes sig rt sl rl u a ru ->
    RelRes1 sig rt sl rl (EApp f u) b (RApp rf ru)
fundAppE1 sig rt ws g sl rl f u _ ru tm mf mp a b rs der relF relU =
    case actEAtApp Zero Zero sl f u of
        Refl -> case actTyAtArr Zero Zero sl tm mf mp a b of
            Refl ->
                elimRelE1Arr
                    sig
                    rt
                    ws
                    (actTyAt Zero Zero sl a)
                    (actTyAt Zero Zero sl b)
                    (actEAt Zero Zero sl f)
                    (actEAt Zero Zero sl u)
                    (psubstR Zero rl ru)
                    (hasTypeSubstList sig [] g sl [] (EApp f u) (relSubToSubOk rs) (logicalToHasType sig der))
                    relF
                    relU

-- | 'LTyAppR' at Level 1: eliminate the function result on the argument result.
fundAppRE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (f :: Expr) (u :: Expr) (rf :: RTerm) (ru :: RTerm) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L1 (EApp f u) (instTm b u) ->
    LogicalHasType sig g L0 u a ->
    RelRes1 sig rt sl rl f (TPi tm vis mp a b) rf ->
    RelRes sig rt sl rl u a ru ->
    RelRes1 sig rt sl rl (EApp f u) (instTm b u) (RApp rf ru)
fundAppRE1 sig rt ws rsig g sl rl f u _ ru tm vis mp a b rs der de relF relU =
    case actEAtApp Zero Zero sl f u of
        Refl -> case actTyAtPi Zero Zero sl tm vis mp a b of
            Refl -> case actTyAtInstTm Zero Zero sl b u of
                Refl ->
                    elimRelE1Pi
                        sig
                        rt
                        ws
                        rsig
                        tm
                        vis
                        (actTyAt Zero Zero sl mp)
                        (actTyAt Zero Zero sl a)
                        (actTyAt Zero (Succ Zero) sl b)
                        (actEAt Zero Zero sl f)
                        (actEAt Zero Zero sl u)
                        (psubstR Zero rl ru)
                        (hasTypeSubstList sig [] g sl [] (EApp f u) (relSubToSubOk rs) (logicalToHasType sig der))
                        (hasTypeSubstList sig [] g sl [] u (relSubToSubOk rs) (logicalToHasType sig de))
                        relF
                        relU

--------------------------------------------------------------------------------
-- Type abstractions
--------------------------------------------------------------------------------

-- | 'LTyTLamIdx' at Level 1. The runtime argument of the type is 'RAbsurd'.
fundTLamIdxE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (a :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    FundE1 sig rt (EType (KTy a) : g) body b rb ->
    RelRes1 sig rt sl rl (ETLam tm (KTy a) body) (TAll tm (TTm (EMatch Unmatchable)) (KTy a) b) (RBox rb)
fundTLamIdxE1 sig rt sl rl tm a body b rb rs (FundE1 fe) =
    case actEAtTLam Zero Zero sl tm (KTy a) body of
        Refl -> case actTyAtAll Zero Zero sl tm (TTm (EMatch Unmatchable)) (KTy a) b of
            Refl -> case actKindAtTy Zero Zero sl a of
                Refl ->
                    RE1AllIdx
                        (Is tm)
                        (Is (actEAt Zero (Succ Zero) sl body))
                        StarRefl
                        StarRefl
                        ( \(Is t) kt _ -> case psubstRCons Zero RAbsurd rl rb of
                            Refl ->
                                relE1ExpandS
                                    sig
                                    rt
                                    (instTy (actTyAt Zero (Succ Zero) sl b) t)
                                    (ncsSingle Refl STBeta)
                                    (fe (SLCons (RANom (CoRefl unitBody)) (unreflect t) sl) (RAbsurd : rl) (RSubCons rs (HitType (Is t) kt) LTHIdx RPType))
                        )

-- | 'LTyTLamType': a type abstraction over 'KType', at Level 1 only.
fundTLamTypeE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (tm :: TermMode) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    FundE1 sig rt (EType KType : g) body b rb ->
    RelRes1 sig rt sl rl (ETLam tm KType body) (TAll tm (TTm (EMatch Unmatchable)) KType b) (RBox rb)
fundTLamTypeE1 sig rt sl rl tm body b rb rs (FundE1 fe) =
    case actEAtTLam Zero Zero sl tm KType body of
        Refl -> case actTyAtAll Zero Zero sl tm (TTm (EMatch Unmatchable)) KType b of
            Refl -> case actKindType Zero Zero sl of
                Refl ->
                    RE1AllType
                        (Is tm)
                        (Is (actEAt Zero (Succ Zero) sl body))
                        StarRefl
                        StarRefl
                        ( \(Is u) ku _ -> case psubstRCons Zero RAbsurd rl rb of
                            Refl ->
                                relE1ExpandS
                                    sig
                                    rt
                                    (instTy (actTyAt Zero (Succ Zero) sl b) u)
                                    (ncsSingle Refl STBeta)
                                    ( fe
                                        (SLCons (RANom (CoRefl unitBody)) (unreflect u) sl)
                                        (RAbsurd : rl)
                                        (RSubCons rs (HitType (Is u) (logicalToHasKind sig ku)) (LTHType (Is u) (kindedCanon u (logicalToHasKind sig ku)) ku) RPType)
                                    )
                        )

-- | 'LTyTAppIdx' at Level 1: eliminate the function result on the index type.
fundTAppIdxE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (f :: Expr) (rf :: RTerm) (t :: Ty) (tm :: TermMode) (mf :: Ty) (a :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L1 (ETApp f t) (instTy b t) ->
    HasKind sig g t (KTy a) ->
    RelRes1 sig rt sl rl f (TAll tm mf (KTy a) b) rf ->
    RelRes1 sig rt sl rl (ETApp f t) (instTy b t) (RUnbox rf)
fundTAppIdxE1 sig rt ws rsig g sl f _ t tm mf a b rs der kt relF =
    case actEAtTApp Zero Zero sl f t of
        Refl -> case actTyAtAll Zero Zero sl tm mf (KTy a) b of
            Refl -> case actKindAtTy Zero Zero sl a of
                Refl -> case actTyAtInstTy sig [] g Zero sl b t (relSubToSubOk rs) of
                    Refl ->
                        elimRelE1AllIdx
                            sig
                            rt
                            ws
                            rsig
                            (actTyAt Zero Zero sl a)
                            (actTyAt Zero (Succ Zero) sl b)
                            (actEAt Zero Zero sl f)
                            (actTyAt Zero Zero sl t)
                            (hasTypeSubstList sig [] g sl [] (ETApp f t) (relSubToSubOk rs) (logicalToHasType sig der))
                            (hasKindSubstList sig [] g sl [] t (relSubToSubOk rs) kt)
                            relF

-- | 'LTyTAppType': eliminate the function result at Level 1 on a type of kind 'KType'.
fundTAppTypeE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) (sl :: SubList) (f :: Expr) (rf :: RTerm) (t :: Ty) (tm :: TermMode) (mf :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L1 (ETApp f t) (instTy b t) ->
    LogicalKind sig g L0 t KType ->
    RelRes1 sig rt sl rl f (TAll tm mf KType b) rf ->
    RelRes1 sig rt sl rl (ETApp f t) (instTy b t) (RUnbox rf)
fundTAppTypeE1 sig rt ws g sl f _ t tm mf b rs der kt relF =
    case actEAtTApp Zero Zero sl f t of
        Refl -> case actTyAtAll Zero Zero sl tm mf KType b of
            Refl -> case actKindType Zero Zero sl of
                Refl -> case actTyAtInstTy sig [] g Zero sl b t (relSubToSubOk rs) of
                    Refl ->
                        elimRelE1All
                            sig
                            rt
                            ws
                            (actTyAt Zero (Succ Zero) sl b)
                            (actEAt Zero Zero sl f)
                            (actTyAt Zero Zero sl t)
                            (hasTypeSubstList sig [] g sl [] (ETApp f t) (relSubToSubOk rs) (logicalToHasType sig der))
                            (logicalKindSubstList sig [] g sl [] t (relSubToSubOk rs) kt)
                            relF

--------------------------------------------------------------------------------
-- Coercion abstractions
--------------------------------------------------------------------------------

-- | 'LTyCoLam' at Level 1. The runtime argument of the coercion is 'RAbsurd'.
fundCoLamE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (t1 :: Ty) (t2 :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    FundE1 sig rt (ECoer t1 t2 : g) body b rb ->
    RelRes1 sig rt sl rl (ECoLam t1 t2 body) (TCoArr t1 t2 b) (RCoLam rb)
fundCoLamE1 sig rt sl rl t1 t2 body b rb rs (FundE1 fe) =
    case actEAtCoLam Zero Zero sl t1 t2 body of
        Refl -> case actTyAtCoArr Zero Zero sl t1 t2 b of
            Refl ->
                RE1CoArr
                    (Is (actEAt Zero (Succ Zero) sl body))
                    StarRefl
                    StarRefl
                    ( \(Is co) hco _ -> case psubstRCons Zero RAbsurd rl rb of
                        Refl ->
                            relE1ExpandS
                                sig
                                rt
                                (instCo (actTyAt Zero (Succ Zero) sl b) co)
                                (ncsSingle Refl SCoBeta)
                                (fe (SLCons (RANom co) (ETy unitBody) sl) (RAbsurd : rl) (RSubCons rs (HitCoer (Is co) hco) LTHCoer RPCoer))
                    )

-- | 'LTyCoLamR' at Level 1. The runtime argument of the coercion is 'RAbsurd'.
fundCoLamRE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (rl :: List RTerm) (t1 :: Ty) (t2 :: Ty) (body :: Expr) (b :: Ty) (rb :: RTerm) ->
    RelSub sig rt g sl rl ->
    FundE1 sig rt (ECoerR t1 t2 : g) body b rb ->
    RelRes1 sig rt sl rl (ECoLamR t1 t2 body) (TCoArrR t1 t2 b) (RCoLam rb)
fundCoLamRE1 sig rt sl rl t1 t2 body b rb rs (FundE1 fe) =
    case actEAtCoLamR Zero Zero sl t1 t2 body of
        Refl -> case actTyAtCoArrR Zero Zero sl t1 t2 b of
            Refl ->
                RE1CoArrR
                    (Is (actEAt Zero (Succ Zero) sl body))
                    StarRefl
                    StarRefl
                    ( \(Is rco) hrco _ -> case psubstRCons Zero RAbsurd rl rb of
                        Refl ->
                            relE1ExpandS
                                sig
                                rt
                                (instRCo (actTyAt Zero (Succ Zero) sl b) rco)
                                (ncsSingle Refl SCoBetaR)
                                (fe (SLCons (RARep rco) (ETy unitBody) sl) (RAbsurd : rl) (RSubCons rs (HitRep (Is rco) hrco) LTHCoerR RPCoerR))
                    )

-- | 'LTyCoApp' at Level 1: eliminate the function result on the coercion.
fundCoAppE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (f :: Expr) (rf :: RTerm) (co :: Co) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L1 (ECoApp f co) (instCo b co) ->
    CoHas sig g co t1 t2 ->
    RelRes1 sig rt sl rl f (TCoArr t1 t2 b) rf ->
    RelRes1 sig rt sl rl (ECoApp f co) (instCo b co) (RCoApp rf)
fundCoAppE1 sig rt ws rsig g sl f _ co t1 t2 b rs der hco relF =
    case actEAtCoApp Zero Zero sl f co of
        Refl -> case actTyAtCoArr Zero Zero sl t1 t2 b of
            Refl -> case actTyAtInstCo Zero Zero sl b co of
                Refl ->
                    elimRelE1CoArr
                        sig
                        rt
                        ws
                        rsig
                        (actTyAt Zero Zero sl t1)
                        (actTyAt Zero Zero sl t2)
                        (actTyAt Zero (Succ Zero) sl b)
                        (actEAt Zero Zero sl f)
                        (actCoAt Zero Zero sl co)
                        (hasTypeSubstList sig [] g sl [] (ECoApp f co) (relSubToSubOk rs) (logicalToHasType sig der))
                        (coHasSubstList sig [] g sl [] co (relSubToSubOk rs) hco)
                        relF

-- | 'LTyCoAppR' at Level 1: eliminate the function result on the coercion.
fundCoAppRE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (f :: Expr) (rf :: RTerm) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    RelSub sig rt g sl rl ->
    LogicalHasType sig g L1 (ECoAppR f rco) (instRCo b rco) ->
    RCoHas sig g rco t1 t2 ->
    RelRes1 sig rt sl rl f (TCoArrR t1 t2 b) rf ->
    RelRes1 sig rt sl rl (ECoAppR f rco) (instRCo b rco) (RCoApp rf)
fundCoAppRE1 sig rt ws rsig g sl f _ rco t1 t2 b rs der hrco relF =
    case actEAtCoAppR Zero Zero sl f rco of
        Refl -> case actTyAtCoArrR Zero Zero sl t1 t2 b of
            Refl -> case actTyAtInstRCo Zero Zero sl b rco of
                Refl ->
                    elimRelE1CoArrR
                        sig
                        rt
                        ws
                        rsig
                        (actTyAt Zero Zero sl t1)
                        (actTyAt Zero Zero sl t2)
                        (actTyAt Zero (Succ Zero) sl b)
                        (actEAt Zero Zero sl f)
                        (actRCoAt Zero Zero sl rco)
                        (hasTypeSubstList sig [] g sl [] (ECoAppR f rco) (relSubToSubOk rs) (logicalToHasType sig der))
                        (rcoHasSubstList sig [] g sl [] rco (relSubToSubOk rs) hrco)
                        relF
