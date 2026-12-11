{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -fmax-pmcheck-models=60 #-}

{- | Call-by-name standardization for parallel runtime reduction ('ParR')
and full call-by-need soundness to call-by-name 'RStep'.

Following Takahashi (1995, Information and Computation 118:120-127) and
de Vrijer (1985, JSL 50(2):339-343), every single 'ParR' step factors into
standard call-by-name steps ('RStepsTo') followed by internal non-head parallel
reduction ('ParRInt') using de Vrijer development weights on plain 'RMark'
trees. Internal parallel steps postpone after 'RStep' and preserve runtime
values and observable heads backward, yielding full standardization
('standardize', 'standardizeValue') and call-by-need soundness directly to
'RStep' ('needSoundRStepFlatten', 'needSoundRStep').
-}
module DHCore.Dep.EraseThm.CallByNeed.Standardize (
    NotLit (..),
    ParRInt (..),
    ParRIntFields (..),
    parRIntToParR,
    parRIntFieldsToParRs,
    parRIntTarget,
    parRIntLitBack,
    parRIntFieldsReadyBack,
    parRIntValueBack,
    parRIntSameHeadBack,
    starParRIntValueBack,
    starParRIntSameHeadBack,
    rValueSameHeadRefl,
    rStepTarget,
    fieldRStepTarget,
    ParRFactor (..),
    factorParR,
    PostponeResult (..),
    postponeInt,
    postponeIntStep,
    postponeIntSteps,
    pullParRSteps,
    StandardizeResult (..),
    standardize,
    StandardizeValueResult (..),
    standardizeValue,
    NeedSoundRStepResult (..),
    needSoundRStepFlatten,
    needSoundRStep,
) where

import DHCore.Arith (
    LE (..),
    LTNat,
    Tri (..),
    leToLtSucc,
    leTrans,
    ltLeTrans,
    shiftVarGe,
    shiftVarLt,
    thickEq,
    thickGt,
    thickLt,
    tri,
 )
import DHCore.Dep.EraseThm.CallByNeed (
    Answer,
    NeedStepsTo,
    ParR (..),
    ParRs (..),
    SameHead (..),
    answerSameHead,
    flatten (..),
    flattenAnswer,
    lookupAlt,
    lookupShift,
    lookupSubst,
    needSoundStar,
    parRSubst,
    parRTarget,
    parRsTarget,
    plusAssoc,
    shiftApplyOrd,
    shiftBranchAt,
    shiftFieldsReady,
    substApplyOrd,
    substBranchAt,
    substFieldsReady,
    toFlatten,
 )
import DHCore.Dep.EraseThm.CallByNeed.Confluence (
    LookupParRBack (..),
    ParRStar,
    lookupParRsBack,
    parRApplyOrd,
    parRBranchAt,
 )
import DHCore.Dep.EraseThm.CallByNeed.Mark (
    RMark (..),
    applyOrdMark (..),
    envAt (..),
    insEnv (..),
    markWeight (..),
    markWeights (..),
    shiftMark (..),
    shiftMarks (..),
    substMark (..),
    substMarks (..),
 )
import DHCore.Dep.EraseThm.Runtime (
    RIntSource (..),
    intOfR (..),
    intSourceR,
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
 )
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftInstRTerm, substSubstRTerm)
import DHCore.Dep.EraseThm.Step (RStep (..), RStepsTo, RValue (..), rApplyOrd (..), rValueNoStep)
import DHCore.Dep.Prim (PrimLit (..))
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.StrictFields (
    ErasedSlot (..),
    FieldStep (..),
    FieldsReady (..),
    LazySlot (..),
    disjointFields,
 )
import DHCore.Dep.Syntax (SlotTag (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (addLe, addLtL, addLtR, leAddR, leRefl, ltSuccToLe)
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Standardization via ParRInt and de Vrijer weights]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Call-by-name standardization for 'ParR' proceeds in three elementary,
100%-total stages:

  1. Internal parallel reduction ('ParRInt' / 'ParRIntFields') forbids every
     head contraction and forces the first non-literal strict 'TagPrim' field
     of a constructor to step internally ('PIFPrimHead' with 'NotLit'). It
     therefore preserves 'RValue' and 'SameHead' backward ('parRIntValueBack',
     'parRIntSameHeadBack') and postpones after a single 'RStep' into one
     'RStep' followed by 'ParR' ('postponeInt').
  2. Every 'ParR' derivation maps 1-to-1 to a mark-indexed derivation 'ParRM'
     carrying its plain 'RMark' skeleton. Splitting a 'ParRM' ('splitParRM')
     either yields 'ParRInt' directly or extracts the head 'RStep' while
     strictly lowering the de Vrijer weight @markWeight [] m@ (using
     'markWeightShift', 'markWeightSubst', and 'markWeightApplyOrd'). Bounded
     induction on @markWeight [] m@ factors any 'ParR' into @RStepsTo ; ParRInt@
     ('factorParR').
  3. Combining 'postponeInt' with 'factorParR' gives 'postponeIntStep'
     (@ParRInt ; RStep ==> RStepsTo ; ParRInt@), which lifts immediately over
     'RStepsTo' ('postponeIntSteps') and 'Star ParR' ('standardize').
-}

-- | Witness that a runtime term is not a primitive literal 'RLit'.
data NotLit (e :: RTerm) where
    NLVar :: NotLit (RVar x)
    NLLam :: NotLit (RLam b)
    NLApp :: NotLit (RApp f a)
    NLBox :: NotLit (RBox b)
    NLUnbox :: NotLit (RUnbox e)
    NLCoLam :: NotLit (RCoLam b)
    NLCoApp :: NotLit (RCoApp e)
    NLCon :: NotLit (RCon d i ord es)
    NLCase :: NotLit (RCase e alts)
    NLCaseR :: NotLit (RCaseR e alts)
    NLLet :: NotLit (RLet e b)
    NLFix :: NotLit (RFix e)
    NLIntAdd :: NotLit (RIntAdd w a b)
    NLCaseLit :: NotLit (RCaseLit e keys arms def)
    NLAbsurd :: NotLit RAbsurd

-- | Internal (non-head) parallel reduction on 'RTerm'.
type ParRInt :: RTerm -> RTerm -> Type
data ParRInt a b where
    PRIVar :: ParRInt (RVar x) (RVar x)
    PRILam :: ParR b b' -> ParRInt (RLam b) (RLam b')
    PRIApp :: ParRInt f f' -> ParR a a' -> ParRInt (RApp f a) (RApp f' a')
    PRIBox :: ParR b b' -> ParRInt (RBox b) (RBox b')
    PRIUnbox :: ParRInt e e' -> ParRInt (RUnbox e) (RUnbox e')
    PRICoLam :: ParR b b' -> ParRInt (RCoLam b) (RCoLam b')
    PRICoApp :: ParRInt e e' -> ParRInt (RCoApp e) (RCoApp e')
    PRICon :: ParRIntFields ord es es' -> ParRInt (RCon d i ord es) (RCon d i ord es')
    PRICase :: ParRInt e e' -> ParRs alts alts' -> ParRInt (RCase e alts) (RCase e' alts')
    PRICaseR :: ParRInt e e' -> ParRs alts alts' -> ParRInt (RCaseR e alts) (RCaseR e' alts')
    PRILet :: ParR e e' -> ParR b b' -> ParRInt (RLet e b) (RLet e' b')
    PRIFix :: ParR e e' -> ParRInt (RFix e) (RFix e')
    PRIIntAddLeft :: intOfR a :~: Nothing -> ParRInt a a' -> ParR b b' -> ParRInt (RIntAdd w a b) (RIntAdd w a' b')
    PRIIntAddRight :: ParRInt b b' -> ParRInt (RIntAdd w (RLit (LInt a)) b) (RIntAdd w (RLit (LInt a)) b')
    PRICaseLit ::
        ParRInt e e' ->
        ParRs arms arms' ->
        ParR def def' ->
        ParRInt (RCaseLit e keys arms def) (RCaseLit e' keys arms' def')
    PRILit :: ParRInt (RLit l) (RLit l)
    PRIAbsurd :: ParRInt RAbsurd RAbsurd

-- | Internal parallel reduction across constructor fields respecting strict left-to-right 'TagPrim' order.
type ParRIntFields :: List SlotTag -> List RTerm -> List RTerm -> Type
data ParRIntFields ord es es' where
    PIFEnd :: ParRs es es' -> ParRIntFields [] es es'
    PIFLazyShort :: LazySlot t -> ParRIntFields (t : ord) [] []
    PIFPrimShort :: ParRIntFields (TagPrim : ord) [] []
    PIFErased :: ErasedSlot t -> ParRIntFields ord es es' -> ParRIntFields (t : ord) es es'
    PIFLazy ::
        LazySlot t ->
        ParR x x' ->
        ParRIntFields ord xs xs' ->
        ParRIntFields (t : ord) (x : xs) (x' : xs')
    PIFPrimLit :: ParRIntFields ord xs xs' -> ParRIntFields (TagPrim : ord) (RLit l : xs) (RLit l : xs')
    PIFPrimHead ::
        NotLit x ->
        ParRInt x x' ->
        ParRs xs xs' ->
        ParRIntFields (TagPrim : ord) (x : xs) (x' : xs')

-- | Embed internal parallel reduction into full 'ParR'.
parRIntToParR :: ParRInt a b -> ParR a b
parRIntToParR PRIVar = PRVar
parRIntToParR (PRILam pb) = PRLam pb
parRIntToParR (PRIApp pf pa) = PRApp (parRIntToParR pf) pa
parRIntToParR (PRIBox pb) = PRBox pb
parRIntToParR (PRIUnbox pe) = PRUnbox (parRIntToParR pe)
parRIntToParR (PRICoLam pb) = PRCoLam pb
parRIntToParR (PRICoApp pe) = PRCoApp (parRIntToParR pe)
parRIntToParR (PRICon pif) = PRCon (parRIntFieldsToParRs pif)
parRIntToParR (PRICase pe palts) = PRCase (parRIntToParR pe) palts
parRIntToParR (PRICaseR pe palts) = PRCaseR (parRIntToParR pe) palts
parRIntToParR (PRILet pe pb) = PRLet pe pb
parRIntToParR (PRIFix pe) = PRFix pe
parRIntToParR (PRIIntAddLeft _ pa pb) = PRIntAdd (parRIntToParR pa) pb
parRIntToParR (PRIIntAddRight pb) = PRIntAdd PRLit (parRIntToParR pb)
parRIntToParR (PRICaseLit pe parms pdef) = PRCaseLit (parRIntToParR pe) parms pdef
parRIntToParR PRILit = PRLit
parRIntToParR PRIAbsurd = PRAbsurd

-- | Embed internal field parallel reduction into 'ParRs'.
parRIntFieldsToParRs :: ParRIntFields ord es es' -> ParRs es es'
parRIntFieldsToParRs (PIFEnd pes) = pes
parRIntFieldsToParRs (PIFLazyShort _) = PRsNil
parRIntFieldsToParRs PIFPrimShort = PRsNil
parRIntFieldsToParRs (PIFErased _ rest) = parRIntFieldsToParRs rest
parRIntFieldsToParRs (PIFLazy _ px rest) = PRsCons px (parRIntFieldsToParRs rest)
parRIntFieldsToParRs (PIFPrimLit rest) = PRsCons PRLit (parRIntFieldsToParRs rest)
parRIntFieldsToParRs (PIFPrimHead _ px pxs) = PRsCons (parRIntToParR px) pxs

-- | Recover the retained target of a 'ParRInt' step.
parRIntTarget :: foreach (a :: RTerm) -> ParRInt a b -> Is b
parRIntTarget a p = parRTarget a (parRIntToParR p)

-- | Only a literal steps internally to a literal.
parRIntLitBack :: ParRInt a (RLit l) -> a :~: RLit l
parRIntLitBack PRILit = Refl

-- | Internal parallel reduction preserves ready strict constructor fields backward.
parRIntFieldsReadyBack ::
    ParRIntFields ord es es' ->
    FieldsReady RLit ord es' ->
    FieldsReady RLit ord es
parRIntFieldsReadyBack (PIFEnd _) ReadyEnd = ReadyEnd
parRIntFieldsReadyBack (PIFLazyShort l) (ReadyErased e _) = disjointFields e l
parRIntFieldsReadyBack PIFPrimShort (ReadyErased e _) = case e of {}
parRIntFieldsReadyBack (PIFErased t rest) (ReadyErased _ r) = ReadyErased t (parRIntFieldsReadyBack rest r)
parRIntFieldsReadyBack (PIFErased e _) (ReadyLazy l _) = disjointFields e l
parRIntFieldsReadyBack (PIFErased e _) (ReadyPrim _) = case e of {}
parRIntFieldsReadyBack (PIFLazy t _ rest) (ReadyLazy _ r) = ReadyLazy t (parRIntFieldsReadyBack rest r)
parRIntFieldsReadyBack (PIFLazy l _ _) (ReadyErased e _) = disjointFields e l
parRIntFieldsReadyBack (PIFLazy l _ _) (ReadyPrim _) = case l of {}
parRIntFieldsReadyBack (PIFPrimLit rest) (ReadyPrim r) = ReadyPrim (parRIntFieldsReadyBack rest r)
parRIntFieldsReadyBack (PIFPrimLit _) (ReadyErased e _) = case e of {}
parRIntFieldsReadyBack (PIFPrimLit _) (ReadyLazy l _) = case l of {}
parRIntFieldsReadyBack (PIFPrimHead nl px _) (ReadyPrim _) = case parRIntLitBack px of
    Refl -> case nl of {}
parRIntFieldsReadyBack (PIFPrimHead _ _ _) (ReadyErased e _) = case e of {}
parRIntFieldsReadyBack (PIFPrimHead _ _ _) (ReadyLazy l _) = case l of {}

-- | Internal parallel reduction preserves runtime values backward.
parRIntValueBack :: ParRInt a v -> RValue v -> RValue a
parRIntValueBack (PRILam _) RVLam = RVLam
parRIntValueBack (PRIBox _) RVBox = RVBox
parRIntValueBack (PRICoLam _) RVCoLam = RVCoLam
parRIntValueBack PRILit RVLit = RVLit
parRIntValueBack (PRICon pif) (RVCon ready) = RVCon (parRIntFieldsReadyBack pif ready)
parRIntValueBack PRIVar rv = case rv of {}
parRIntValueBack (PRIApp _ _) rv = case rv of {}
parRIntValueBack (PRIUnbox _) rv = case rv of {}
parRIntValueBack (PRICoApp _) rv = case rv of {}
parRIntValueBack (PRICase _ _) rv = case rv of {}
parRIntValueBack (PRICaseR _ _) rv = case rv of {}
parRIntValueBack (PRILet _ _) rv = case rv of {}
parRIntValueBack (PRIFix _) rv = case rv of {}
parRIntValueBack (PRIIntAddLeft _ _ _) rv = case rv of {}
parRIntValueBack (PRIIntAddRight _) rv = case rv of {}
parRIntValueBack (PRICaseLit _ _ _) rv = case rv of {}
parRIntValueBack PRIAbsurd rv = case rv of {}

-- | Internal parallel reduction preserves observable heads backward.
parRIntSameHeadBack :: ParRInt v1 v2 -> SameHead a v2 -> SameHead a v1
parRIntSameHeadBack p (SHLet sh) = SHLet (parRIntSameHeadBack p sh)
parRIntSameHeadBack (PRILam _) SHLam = SHLam
parRIntSameHeadBack (PRIBox _) SHBox = SHBox
parRIntSameHeadBack (PRICoLam _) SHCoLam = SHCoLam
parRIntSameHeadBack PRILit SHLit = SHLit
parRIntSameHeadBack (PRICon _) SHCon = SHCon

-- | Multi-step internal parallel reduction preserves runtime values backward.
starParRIntValueBack :: Star ParRInt a v -> RValue v -> RValue a
starParRIntValueBack StarRefl rv = rv
starParRIntValueBack (StarStep p rest) rv = parRIntValueBack p (starParRIntValueBack rest rv)

-- | Multi-step internal parallel reduction preserves observable heads backward.
starParRIntSameHeadBack :: Star ParRInt v1 v2 -> SameHead a v2 -> SameHead a v1
starParRIntSameHeadBack StarRefl sh = sh
starParRIntSameHeadBack (StarStep p rest) sh = parRIntSameHeadBack p (starParRIntSameHeadBack rest sh)

-- | Every runtime value has the same head as itself.
rValueSameHeadRefl :: RValue v -> SameHead v v
rValueSameHeadRefl RVLam = SHLam
rValueSameHeadRefl RVBox = SHBox
rValueSameHeadRefl RVCoLam = SHCoLam
rValueSameHeadRefl RVLit = SHLit
rValueSameHeadRefl (RVCon _) = SHCon

--------------------------------------------------------------------------------
-- Part 1: De Vrijer weight lemmas on RMark
--------------------------------------------------------------------------------

-- | Pointwise order on weight environments.
data LEEnv (ws1 :: List Nat) (ws2 :: List Nat) where
    LEEnvRefl :: LEEnv ws ws
    LEEnvCons :: LE x y -> LEEnv xs ys -> LEEnv (x : xs) (y : ys)

envAtMono :: foreach (ws1 :: List Nat) (ws2 :: List Nat) (x :: Nat) -> LEEnv ws1 ws2 -> LE (envAt ws1 x) (envAt ws2 x)
envAtMono ws1 ws2 x le = case le of
    LEEnvRefl -> leRefl (envAt ws1 x)
    LEEnvCons h t -> case ws1 of
        _ : xs -> case ws2 of
            _ : ys -> case x of
                Zero -> h
                Succ n -> envAtMono xs ys n t

markWeightMono :: foreach (ws1 :: List Nat) (ws2 :: List Nat) (m :: RMark) -> LEEnv ws1 ws2 -> LE (markWeight ws1 m) (markWeight ws2 m)
markWeightMono ws1 ws2 (MLeaf x) le = envAtMono ws1 ws2 x le
markWeightMono _ _ MConst _ = LESucc LEZero
markWeightMono ws1 ws2 (MUnary m) le = markWeightMono ws1 ws2 m le
markWeightMono ws1 ws2 (MBind m) le = markWeightMono (Succ Zero : ws1) (Succ Zero : ws2) m (LEEnvCons (LESucc LEZero) le)
markWeightMono ws1 ws2 (MBin m1 m2) le =
    addLe (markWeight ws2 m1) (markWeightMono ws1 ws2 m1 le) (markWeightMono ws1 ws2 m2 le)
markWeightMono ws1 ws2 (MLet me mb) le =
    addLe
        (markWeight ws2 me)
        (markWeightMono ws1 ws2 me le)
        (markWeightMono (Succ Zero : ws1) (Succ Zero : ws2) mb (LEEnvCons (LESucc LEZero) le))
markWeightMono ws1 ws2 (MList ms) le = markWeightsMono ws1 ws2 ms le
markWeightMono ws1 ws2 (MCase m ms) le =
    addLe (markWeight ws2 m) (markWeightMono ws1 ws2 m le) (markWeightsMono ws1 ws2 ms le)
markWeightMono ws1 ws2 (MCaseLit m ms d) le =
    let le1 = LEEnvCons (LESucc LEZero) le
     in addLe
            (markWeight ws2 m)
            (markWeightMono ws1 ws2 m le)
            (addLe (markWeights (Succ Zero : ws2) ms) (markWeightsMono (Succ Zero : ws1) (Succ Zero : ws2) ms le1) (markWeightMono (Succ Zero : ws1) (Succ Zero : ws2) d le1))
markWeightMono ws1 ws2 (MRedBin mb ma) le =
    let leA = markWeightMono ws1 ws2 ma le
        leB = markWeightMono (markWeight ws1 ma : ws1) (markWeight ws2 ma : ws2) mb (LEEnvCons leA le)
     in LESucc (addLe (markWeight (markWeight ws2 ma : ws2) mb) leB leA)
markWeightMono ws1 ws2 (MRedConst mb) le =
    LESucc (markWeightMono (Succ Zero : ws1) (Succ Zero : ws2) mb (LEEnvCons (LESucc LEZero) le))
markWeightMono ws1 ws2 (MRedFix me) le =
    let le1 = markWeightMono (Succ Zero : ws1) (Succ Zero : ws2) me (LEEnvCons (LESucc LEZero) le)
     in LESucc (markWeightMono (markWeight (Succ Zero : ws1) me : ws1) (markWeight (Succ Zero : ws2) me : ws2) me (LEEnvCons le1 le))
markWeightMono ws1 ws2 (MRedCase ma ms) le =
    LESucc (addLe (markWeight ws2 ma) (markWeightMono ws1 ws2 ma le) (markWeightsMono ws1 ws2 ms le))

markWeightsMono :: foreach (ws1 :: List Nat) (ws2 :: List Nat) (ms :: List RMark) -> LEEnv ws1 ws2 -> LE (markWeights ws1 ms) (markWeights ws2 ms)
markWeightsMono _ _ [] _ = LEZero
markWeightsMono ws1 ws2 (m : ms) le =
    addLe (markWeight ws2 m) (markWeightMono ws1 ws2 m le) (markWeightsMono ws1 ws2 ms le)

envAtInsShift :: foreach (c :: Nat) (u :: Nat) (ws :: List Nat) (x :: Nat) -> envAt (insEnv c u ws) (shiftVar c x) :~: envAt ws x
envAtInsShift Zero _ _ _ = Refl
envAtInsShift (Succ _) _ [] Zero = Refl
envAtInsShift (Succ c) u [] (Succ x) = envAtInsShift c u [] x
envAtInsShift (Succ _) _ (_ : _) Zero = Refl
envAtInsShift (Succ c) u (_ : ws) (Succ x) = envAtInsShift c u ws x

envAtInsSame :: foreach (c :: Nat) (u :: Nat) (ws :: List Nat) -> envAt (insEnv c u ws) c :~: u
envAtInsSame Zero _ _ = Refl
envAtInsSame (Succ c) u [] = envAtInsSame c u []
envAtInsSame (Succ c) u (_ : ws) = envAtInsSame c u ws

markWeightShift :: foreach (c :: Nat) (u :: Nat) (ws :: List Nat) (m :: RMark) -> markWeight (insEnv c u ws) (shiftMark c m) :~: markWeight ws m
markWeightShift c u ws (MLeaf x) = envAtInsShift c u ws x
markWeightShift _ _ _ MConst = Refl
markWeightShift c u ws (MUnary m) = markWeightShift c u ws m
markWeightShift c u ws (MBind m) = markWeightShift (Succ c) u (Succ Zero : ws) m
markWeightShift c u ws (MBin m1 m2) = case markWeightShift c u ws m1 of
    Refl -> case markWeightShift c u ws m2 of Refl -> Refl
markWeightShift c u ws (MLet me mb) = case markWeightShift c u ws me of
    Refl -> case markWeightShift (Succ c) u (Succ Zero : ws) mb of Refl -> Refl
markWeightShift c u ws (MList ms) = markWeightsShift c u ws ms
markWeightShift c u ws (MCase m ms) = case markWeightShift c u ws m of
    Refl -> case markWeightsShift c u ws ms of Refl -> Refl
markWeightShift c u ws (MCaseLit m ms d) = case markWeightShift c u ws m of
    Refl -> case markWeightsShift (Succ c) u (Succ Zero : ws) ms of
        Refl -> case markWeightShift (Succ c) u (Succ Zero : ws) d of Refl -> Refl
markWeightShift c u ws (MRedBin mb ma) = case markWeightShift c u ws ma of
    Refl -> case markWeightShift (Succ c) u (markWeight ws ma : ws) mb of Refl -> Refl
markWeightShift c u ws (MRedConst mb) = case markWeightShift (Succ c) u (Succ Zero : ws) mb of Refl -> Refl
markWeightShift c u ws (MRedFix me) = case markWeightShift (Succ c) u (Succ Zero : ws) me of
    Refl -> case markWeightShift (Succ c) u (markWeight (Succ Zero : ws) me : ws) me of Refl -> Refl
markWeightShift c u ws (MRedCase ma ms) = case markWeightShift c u ws ma of
    Refl -> case markWeightsShift c u ws ms of Refl -> Refl

markWeightsShift :: foreach (c :: Nat) (u :: Nat) (ws :: List Nat) (ms :: List RMark) -> markWeights (insEnv c u ws) (shiftMarks c ms) :~: markWeights ws ms
markWeightsShift _ _ _ [] = Refl
markWeightsShift c u ws (m : ms) = case markWeightShift c u ws m of
    Refl -> case markWeightsShift c u ws ms of Refl -> Refl

markWeightSubst ::
    foreach (c :: Nat) (s :: RMark) (ws :: List Nat) (m :: RMark) ->
    LE (markWeight ws (substMark c s m)) (markWeight (insEnv c (markWeight ws s) ws) m)
markWeightSubst c s ws (MLeaf x) = case tri x c of
    TriLt xc -> case thickLt c x xc of
        Refl -> case shiftVarLt c x xc of
            Refl -> case envAtInsShift c (markWeight ws s) ws x of
                Refl -> leRefl (envAt ws x)
    TriEq Refl -> case thickEq c of
        Refl -> case envAtInsSame c (markWeight ws s) ws of
            Refl -> leRefl (markWeight ws s)
    TriGt y Refl cy -> case thickGt c y cy of
        Refl -> case shiftVarGe c y cy of
            Refl -> case envAtInsShift c (markWeight ws s) ws y of
                Refl -> leRefl (envAt ws y)
markWeightSubst _ _ _ MConst = LESucc LEZero
markWeightSubst c s ws (MUnary m) = markWeightSubst c s ws m
markWeightSubst c s ws (MBind m) = case markWeightShift Zero (Succ Zero) ws s of
    Refl -> markWeightSubst (Succ c) (shiftMark Zero s) (Succ Zero : ws) m
markWeightSubst c s ws (MBin m1 m2) =
    addLe (markWeight (insEnv c (markWeight ws s) ws) m1) (markWeightSubst c s ws m1) (markWeightSubst c s ws m2)
markWeightSubst c s ws (MLet me mb) = case markWeightShift Zero (Succ Zero) ws s of
    Refl ->
        addLe
            (markWeight (insEnv c (markWeight ws s) ws) me)
            (markWeightSubst c s ws me)
            (markWeightSubst (Succ c) (shiftMark Zero s) (Succ Zero : ws) mb)
markWeightSubst c s ws (MList ms) = markWeightsSubst c s ws ms
markWeightSubst c s ws (MCase m ms) =
    addLe (markWeight (insEnv c (markWeight ws s) ws) m) (markWeightSubst c s ws m) (markWeightsSubst c s ws ms)
markWeightSubst c s ws (MCaseLit m ms d) = case markWeightShift Zero (Succ Zero) ws s of
    Refl ->
        addLe
            (markWeight (insEnv c (markWeight ws s) ws) m)
            (markWeightSubst c s ws m)
            ( addLe
                (markWeights (Succ Zero : insEnv c (markWeight ws s) ws) ms)
                (markWeightsSubst (Succ c) (shiftMark Zero s) (Succ Zero : ws) ms)
                (markWeightSubst (Succ c) (shiftMark Zero s) (Succ Zero : ws) d)
            )
markWeightSubst c s ws (MRedBin mb ma) =
    let u = markWeight ws s
        v = markWeight (insEnv c u ws) ma
        leA = markWeightSubst c s ws ma
        leMono =
            markWeightMono
                (markWeight ws (substMark c s ma) : ws)
                (v : ws)
                (substMark (Succ c) (shiftMark Zero s) mb)
                (LEEnvCons leA LEEnvRefl)
     in case markWeightShift Zero v ws s of
            Refl ->
                let leB = leTrans leMono (markWeightSubst (Succ c) (shiftMark Zero s) (v : ws) mb)
                 in LESucc (addLe (markWeight (v : insEnv c u ws) mb) leB leA)
markWeightSubst c s ws (MRedConst mb) = case markWeightShift Zero (Succ Zero) ws s of
    Refl -> LESucc (markWeightSubst (Succ c) (shiftMark Zero s) (Succ Zero : ws) mb)
markWeightSubst c s ws (MRedFix me) =
    let u = markWeight ws s
        v = markWeight (Succ Zero : insEnv c u ws) me
     in case markWeightShift Zero (Succ Zero) ws s of
            Refl ->
                let le1 = markWeightSubst (Succ c) (shiftMark Zero s) (Succ Zero : ws) me
                    leMono =
                        markWeightMono
                            (markWeight (Succ Zero : ws) (substMark (Succ c) (shiftMark Zero s) me) : ws)
                            (v : ws)
                            (substMark (Succ c) (shiftMark Zero s) me)
                            (LEEnvCons le1 LEEnvRefl)
                 in case markWeightShift Zero v ws s of
                        Refl -> LESucc (leTrans leMono (markWeightSubst (Succ c) (shiftMark Zero s) (v : ws) me))
markWeightSubst c s ws (MRedCase ma ms) =
    LESucc (addLe (markWeight (insEnv c (markWeight ws s) ws) ma) (markWeightSubst c s ws ma) (markWeightsSubst c s ws ms))

markWeightsSubst ::
    foreach (c :: Nat) (s :: RMark) (ws :: List Nat) (ms :: List RMark) ->
    LE (markWeights ws (substMarks c s ms)) (markWeights (insEnv c (markWeight ws s) ws) ms)
markWeightsSubst _ _ _ [] = LEZero
markWeightsSubst c s ws (m : ms) =
    addLe (markWeight (insEnv c (markWeight ws s) ws) m) (markWeightSubst c s ws m) (markWeightsSubst c s ws ms)

markWeightApplyOrd ::
    foreach (ord :: List SlotTag) (ws :: List Nat) (ma :: RMark) (ms :: List RMark) ->
    LE (markWeight ws (applyOrdMark ord ma ms)) (plus (markWeight ws ma) (markWeights ws ms))
markWeightApplyOrd [] ws ma ms = leAddR @(markWeights ws ms) (markWeight ws ma)
markWeightApplyOrd (TagTy : ord) ws ma ms = markWeightApplyOrd ord ws (MUnary ma) ms
markWeightApplyOrd (TagTyK : ord) ws ma ms = markWeightApplyOrd ord ws (MUnary ma) ms
markWeightApplyOrd (TagTyArr : ord) ws ma ms = markWeightApplyOrd ord ws (MUnary ma) ms
markWeightApplyOrd (TagCo : ord) ws ma ms = markWeightApplyOrd ord ws (MUnary ma) ms
markWeightApplyOrd (TagPrim : _) ws ma [] = leAddR @Zero (markWeight ws ma)
markWeightApplyOrd (TagPrim : ord) ws ma (m : ms) =
    case markWeightShift Zero (Succ Zero) ws m of
        Refl -> case plusAssoc (markWeight ws ma) (markWeight ws m) (markWeights ws ms) of
            Refl -> markWeightApplyOrd ord ws (MBin ma (MBind (shiftMark Zero m))) ms
markWeightApplyOrd (TagTm : _) ws ma [] = leAddR @Zero (markWeight ws ma)
markWeightApplyOrd (TagTm : ord) ws ma (m : ms) =
    case plusAssoc (markWeight ws ma) (markWeight ws m) (markWeights ws ms) of
        Refl -> markWeightApplyOrd ord ws (MBin ma m) ms

--------------------------------------------------------------------------------
-- Part 2: Mark-indexed parallel reduction (ParRM) and factorization
--------------------------------------------------------------------------------

-- | Parallel runtime reduction indexed by its plain 'RMark' skeleton.
type ParRM :: RMark -> RTerm -> RTerm -> Type
data ParRM m a b where
    PRMVar :: ParRM (MLeaf x) (RVar x) (RVar x)
    PRMLam :: ParRM m b b' -> ParRM (MBind m) (RLam b) (RLam b')
    PRMIntAdd :: ParRM ml a a' -> ParRM mr b b' -> ParRM (MBin ml mr) (RIntAdd w a b) (RIntAdd w a' b')
    PRMIntAddValues :: ParRM (MRedConst MConst) (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) (RLit (LInt (addMachineInt w a b)))
    PRMApp :: ParRM mf f f' -> ParRM ma a a' -> ParRM (MBin mf ma) (RApp f a) (RApp f' a')
    PRMBox :: ParRM m b b' -> ParRM (MBind m) (RBox b) (RBox b')
    PRMUnbox :: ParRM m e e' -> ParRM (MUnary m) (RUnbox e) (RUnbox e')
    PRMCoLam :: ParRM m b b' -> ParRM (MBind m) (RCoLam b) (RCoLam b')
    PRMCoApp :: ParRM m e e' -> ParRM (MUnary m) (RCoApp e) (RCoApp e')
    PRMCon :: ParRMs ms es es' -> ParRM (MList ms) (RCon d i ord es) (RCon d i ord es')
    PRMCase :: ParRM me e e' -> ParRMs malts alts alts' -> ParRM (MCase me malts) (RCase e alts) (RCase e' alts')
    PRMCaseR :: ParRM me e e' -> ParRMs malts alts alts' -> ParRM (MCase me malts) (RCaseR e alts) (RCaseR e' alts')
    PRMLet :: ParRM me e e' -> ParRM mb b b' -> ParRM (MLet me mb) (RLet e b) (RLet e' b')
    PRMFix :: ParRM me e e' -> ParRM (MBind me) (RFix e) (RFix e')
    PRMCaseLit ::
        ParRM me e e' ->
        ParRMs marms arms arms' ->
        ParRM mdef def def' ->
        ParRM (MCaseLit me marms mdef) (RCaseLit e keys arms def) (RCaseLit e' keys arms' def')
    PRMLit :: ParRM MConst (RLit l) (RLit l)
    PRMAbsurd :: ParRM MConst RAbsurd RAbsurd
    PRMBeta :: ParRM mb b b' -> ParRM me e e' -> ParRM (MRedBin mb me) (RApp (RLam b) e) (substRTerm Zero e' b')
    PRMUnboxRed :: ParRM mb b b' -> ParRM (MRedConst mb) (RUnbox (RBox b)) (substRTerm Zero RAbsurd b')
    PRMCoBeta :: ParRM mb b b' -> ParRM (MRedConst mb) (RCoApp (RCoLam b)) (substRTerm Zero RAbsurd b')
    PRMCaseRed ::
        FieldsReady RLit ord es ->
        ParRMs mes es es' ->
        Lookup alts i alt ->
        ParRM malt alt alt' ->
        ParRM (MRedCase malt mes) (RCase (RCon d i ord es) alts) (rApplyOrd ord alt' es')
    PRMCaseRRed ::
        FieldsReady RLit ord es ->
        ParRMs mes es es' ->
        Lookup alts i alt ->
        ParRM malt alt alt' ->
        ParRM (MRedCase malt mes) (RCaseR (RCon d i ord es) alts) (RCoApp (rApplyOrd ord alt' es'))
    PRMCaseLitRed ::
        ParRM marm (branchAt (findLit l keys) arms def) arm' ->
        ParRM (MRedConst marm) (RCaseLit (RLit l) keys arms def) (substRTerm Zero (RLit l) arm')
    PRMLetRed :: ParRM me e e' -> ParRM mb b b' -> ParRM (MRedBin mb me) (RLet e b) (substRTerm Zero e' b')
    PRMFixRed :: ParRM me e e' -> ParRM (MRedFix me) (RFix e) (substRTerm Zero (RFix e') e')

-- | Pointwise mark-indexed parallel reduction on lists of runtime terms.
type ParRMs :: List RMark -> List RTerm -> List RTerm -> Type
data ParRMs ms xs ys where
    PRMsNil :: ParRMs [] [] []
    PRMsCons :: ParRM m x y -> ParRMs ms xs ys -> ParRMs (m : ms) (x : xs) (y : ys)

parRMToParR :: ParRM m a b -> ParR a b
parRMToParR PRMVar = PRVar
parRMToParR (PRMLam p) = PRLam (parRMToParR p)
parRMToParR (PRMIntAdd pa pb) = PRIntAdd (parRMToParR pa) (parRMToParR pb)
parRMToParR PRMIntAddValues = PRIntAddValues
parRMToParR (PRMApp pf pa) = PRApp (parRMToParR pf) (parRMToParR pa)
parRMToParR (PRMBox p) = PRBox (parRMToParR p)
parRMToParR (PRMUnbox p) = PRUnbox (parRMToParR p)
parRMToParR (PRMCoLam p) = PRCoLam (parRMToParR p)
parRMToParR (PRMCoApp p) = PRCoApp (parRMToParR p)
parRMToParR (PRMCon ps) = PRCon (parRMsToParRs ps)
parRMToParR (PRMCase pe pas) = PRCase (parRMToParR pe) (parRMsToParRs pas)
parRMToParR (PRMCaseR pe pas) = PRCaseR (parRMToParR pe) (parRMsToParRs pas)
parRMToParR (PRMLet pe pb) = PRLet (parRMToParR pe) (parRMToParR pb)
parRMToParR (PRMFix p) = PRFix (parRMToParR p)
parRMToParR (PRMCaseLit pe pas pd) = PRCaseLit (parRMToParR pe) (parRMsToParRs pas) (parRMToParR pd)
parRMToParR PRMLit = PRLit
parRMToParR PRMAbsurd = PRAbsurd
parRMToParR (PRMBeta pb pe) = PRBeta (parRMToParR pb) (parRMToParR pe)
parRMToParR (PRMUnboxRed pb) = PRUnboxRed (parRMToParR pb)
parRMToParR (PRMCoBeta pb) = PRCoBeta (parRMToParR pb)
parRMToParR (PRMCaseRed r pes hit palt) = PRCaseRed r (parRMsToParRs pes) hit (parRMToParR palt)
parRMToParR (PRMCaseRRed r pes hit palt) = PRCaseRRed r (parRMsToParRs pes) hit (parRMToParR palt)
parRMToParR (PRMCaseLitRed p) = PRCaseLitRed (parRMToParR p)
parRMToParR (PRMLetRed pe pb) = PRLetRed (parRMToParR pe) (parRMToParR pb)
parRMToParR (PRMFixRed p) = PRFixRed (parRMToParR p)

parRMsToParRs :: ParRMs ms xs ys -> ParRs xs ys
parRMsToParRs PRMsNil = PRsNil
parRMsToParRs (PRMsCons p ps) = PRsCons (parRMToParR p) (parRMsToParRs ps)

data MarkedParR (a :: RTerm) (b :: RTerm) where
    MarkedParR :: Is m -> ParRM m a b -> MarkedParR a b

data MarkedParRs (xs :: List RTerm) (ys :: List RTerm) where
    MarkedParRs :: Is ms -> ParRMs ms xs ys -> MarkedParRs xs ys

parRToMark :: foreach (a :: RTerm) -> ParR a b -> MarkedParR a b
parRToMark (RVar x) PRVar = MarkedParR (Is (MLeaf x)) PRMVar
parRToMark (RLam b) (PRLam p) = case parRToMark b p of
    MarkedParR (Is m) pm -> MarkedParR (Is (MBind m)) (PRMLam pm)
parRToMark (RIntAdd _ f a) (PRIntAdd pf pa) = case parRToMark f pf of
    MarkedParR (Is mf) pmf -> case parRToMark a pa of
        MarkedParR (Is ma) pma -> MarkedParR (Is (MBin mf ma)) (PRMIntAdd pmf pma)
parRToMark (RApp f a) (PRApp pf pa) = case parRToMark f pf of
    MarkedParR (Is mf) pmf -> case parRToMark a pa of
        MarkedParR (Is ma) pma -> MarkedParR (Is (MBin mf ma)) (PRMApp pmf pma)
parRToMark (RBox b) (PRBox p) = case parRToMark b p of
    MarkedParR (Is m) pm -> MarkedParR (Is (MBind m)) (PRMBox pm)
parRToMark (RUnbox e) (PRUnbox p) = case parRToMark e p of
    MarkedParR (Is m) pm -> MarkedParR (Is (MUnary m)) (PRMUnbox pm)
parRToMark (RCoLam b) (PRCoLam p) = case parRToMark b p of
    MarkedParR (Is m) pm -> MarkedParR (Is (MBind m)) (PRMCoLam pm)
parRToMark (RCoApp e) (PRCoApp p) = case parRToMark e p of
    MarkedParR (Is m) pm -> MarkedParR (Is (MUnary m)) (PRMCoApp pm)
parRToMark (RCon _ _ _ es) (PRCon ps) = case parRsToMarks es ps of
    MarkedParRs (Is ms) pms -> MarkedParR (Is (MList ms)) (PRMCon pms)
parRToMark (RCase e alts) (PRCase pe pas) = case parRToMark e pe of
    MarkedParR (Is me) pme -> case parRsToMarks alts pas of
        MarkedParRs (Is mas) pmas -> MarkedParR (Is (MCase me mas)) (PRMCase pme pmas)
parRToMark (RCaseR e alts) (PRCaseR pe pas) = case parRToMark e pe of
    MarkedParR (Is me) pme -> case parRsToMarks alts pas of
        MarkedParRs (Is mas) pmas -> MarkedParR (Is (MCase me mas)) (PRMCaseR pme pmas)
parRToMark (RLet e b) (PRLet pe pb) = case parRToMark e pe of
    MarkedParR (Is me) pme -> case parRToMark b pb of
        MarkedParR (Is mb) pmb -> MarkedParR (Is (MLet me mb)) (PRMLet pme pmb)
parRToMark (RFix e) (PRFix p) = case parRToMark e p of
    MarkedParR (Is me) pme -> MarkedParR (Is (MBind me)) (PRMFix pme)
parRToMark (RCaseLit e _ arms def) (PRCaseLit pe pas pd) = case parRToMark e pe of
    MarkedParR (Is me) pme -> case parRsToMarks arms pas of
        MarkedParRs (Is mas) pmas -> case parRToMark def pd of
            MarkedParR (Is md) pmd -> MarkedParR (Is (MCaseLit me mas md)) (PRMCaseLit pme pmas pmd)
parRToMark (RLit _) PRLit = MarkedParR (Is MConst) PRMLit
parRToMark RAbsurd PRAbsurd = MarkedParR (Is MConst) PRMAbsurd
parRToMark (RApp (RLam b) e) (PRBeta pb pe) = case parRToMark b pb of
    MarkedParR (Is mb) pmb -> case parRToMark e pe of
        MarkedParR (Is me) pme -> MarkedParR (Is (MRedBin mb me)) (PRMBeta pmb pme)
parRToMark (RUnbox (RBox b)) (PRUnboxRed pb) = case parRToMark b pb of
    MarkedParR (Is mb) pmb -> MarkedParR (Is (MRedConst mb)) (PRMUnboxRed pmb)
parRToMark (RCoApp (RCoLam b)) (PRCoBeta pb) = case parRToMark b pb of
    MarkedParR (Is mb) pmb -> MarkedParR (Is (MRedConst mb)) (PRMCoBeta pmb)
parRToMark (RCase (RCon _ _ _ es) alts) (PRCaseRed ready pes hit palt) =
    case lookupAlt alts hit of
        Is alt -> case parRsToMarks es pes of
            MarkedParRs (Is mes) pmes -> case parRToMark alt palt of
                MarkedParR (Is malt) pmalt -> MarkedParR (Is (MRedCase malt mes)) (PRMCaseRed ready pmes hit pmalt)
parRToMark (RCaseR (RCon _ _ _ es) alts) (PRCaseRRed ready pes hit palt) =
    case lookupAlt alts hit of
        Is alt -> case parRsToMarks es pes of
            MarkedParRs (Is mes) pmes -> case parRToMark alt palt of
                MarkedParR (Is malt) pmalt -> MarkedParR (Is (MRedCase malt mes)) (PRMCaseRRed ready pmes hit pmalt)
parRToMark (RIntAdd _ _ _) PRIntAddValues = MarkedParR (Is (MRedConst MConst)) PRMIntAddValues
parRToMark (RCaseLit (RLit l) keys arms def) (PRCaseLitRed parm) =
    case parRToMark (branchAt (findLit l keys) arms def) parm of
        MarkedParR (Is marm) pmarm -> MarkedParR (Is (MRedConst marm)) (PRMCaseLitRed pmarm)
parRToMark (RLet e b) (PRLetRed pe pb) = case parRToMark e pe of
    MarkedParR (Is me) pme -> case parRToMark b pb of
        MarkedParR (Is mb) pmb -> MarkedParR (Is (MRedBin mb me)) (PRMLetRed pme pmb)
parRToMark (RFix e) (PRFixRed pe) = case parRToMark e pe of
    MarkedParR (Is me) pme -> MarkedParR (Is (MRedFix me)) (PRMFixRed pme)

parRsToMarks :: foreach (xs :: List RTerm) -> ParRs xs ys -> MarkedParRs xs ys
parRsToMarks [] PRsNil = MarkedParRs (Is []) PRMsNil
parRsToMarks (x : xs) (PRsCons p ps) = case parRToMark x p of
    MarkedParR (Is m) pm -> case parRsToMarks xs ps of
        MarkedParRs (Is ms) pms -> MarkedParRs (Is (m : ms)) (PRMsCons pm pms)

parRMTarget :: foreach (a :: RTerm) -> ParRM m a b -> Is b
parRMTarget a p = parRTarget a (parRMToParR p)

parRMsTarget :: foreach (xs :: List RTerm) -> ParRMs ms xs ys -> Is ys
parRMsTarget xs ps = parRsTarget xs (parRMsToParRs ps)

parRMShift ::
    foreach (c :: Nat) (m :: RMark) (a :: RTerm) (b :: RTerm) ->
    ParRM m a b ->
    ParRM (shiftMark c m) (shiftRTerm c a) (shiftRTerm c b)
parRMShift c m a b p = case p of
    PRMVar -> PRMVar
    PRMLam pb -> case m of
        MBind mb -> case a of
            RLam b1 -> case b of
                RLam b2 -> PRMLam (parRMShift (Succ c) mb b1 b2 pb)
    PRMIntAdd pf pa -> case m of
        MBin mf ma -> case a of
            RIntAdd _ f1 a1 -> case b of
                RIntAdd _ f2 a2 -> PRMIntAdd (parRMShift c mf f1 f2 pf) (parRMShift c ma a1 a2 pa)
    PRMIntAddValues -> case a of RIntAdd _ (RLit (LInt _)) (RLit (LInt _)) -> PRMIntAddValues
    PRMApp pf pa -> case m of
        MBin mf ma -> case a of
            RApp f1 a1 -> case b of
                RApp f2 a2 -> PRMApp (parRMShift c mf f1 f2 pf) (parRMShift c ma a1 a2 pa)
    PRMBox pb -> case m of
        MBind mb -> case a of
            RBox b1 -> case b of
                RBox b2 -> PRMBox (parRMShift (Succ c) mb b1 b2 pb)
    PRMUnbox pe -> case m of
        MUnary me -> case a of
            RUnbox e1 -> case b of
                RUnbox e2 -> PRMUnbox (parRMShift c me e1 e2 pe)
    PRMCoLam pb -> case m of
        MBind mb -> case a of
            RCoLam b1 -> case b of
                RCoLam b2 -> PRMCoLam (parRMShift (Succ c) mb b1 b2 pb)
    PRMCoApp pe -> case m of
        MUnary me -> case a of
            RCoApp e1 -> case b of
                RCoApp e2 -> PRMCoApp (parRMShift c me e1 e2 pe)
    PRMCon ps -> case m of
        MList ms -> case a of
            RCon _ _ _ es1 -> case b of
                RCon _ _ _ es2 -> PRMCon (parRMsShift c ms es1 es2 ps)
    PRMCase pe pas -> case m of
        MCase me mas -> case a of
            RCase e1 as1 -> case b of
                RCase e2 as2 -> PRMCase (parRMShift c me e1 e2 pe) (parRMsShift c mas as1 as2 pas)
    PRMCaseR pe pas -> case m of
        MCase me mas -> case a of
            RCaseR e1 as1 -> case b of
                RCaseR e2 as2 -> PRMCaseR (parRMShift c me e1 e2 pe) (parRMsShift c mas as1 as2 pas)
    PRMLet pe pb -> case m of
        MLet me mb -> case a of
            RLet e1 b1 -> case b of
                RLet e2 b2 -> PRMLet (parRMShift c me e1 e2 pe) (parRMShift (Succ c) mb b1 b2 pb)
    PRMFix pe -> case m of
        MBind me -> case a of
            RFix e1 -> case b of
                RFix e2 -> PRMFix (parRMShift (Succ c) me e1 e2 pe)
    PRMCaseLit pe pas pd -> case m of
        MCaseLit me mas md -> case a of
            RCaseLit e1 _ as1 d1 -> case b of
                RCaseLit e2 _ as2 d2 -> PRMCaseLit (parRMShift c me e1 e2 pe) (parRMsShift (Succ c) mas as1 as2 pas) (parRMShift (Succ c) md d1 d2 pd)
    PRMLit -> PRMLit
    PRMAbsurd -> PRMAbsurd
    PRMBeta pb pe -> case m of
        MRedBin mb me -> case a of
            RApp (RLam b1) e1 -> case parRMTarget b1 pb of
                Is b2 -> case parRMTarget e1 pe of
                    Is e2 -> case shiftInstRTerm Zero c LEZero e2 b2 of
                        Refl -> PRMBeta (parRMShift (Succ c) mb b1 b2 pb) (parRMShift c me e1 e2 pe)
    PRMUnboxRed pb -> case m of
        MRedConst mb -> case a of
            RUnbox (RBox b1) -> case parRMTarget b1 pb of
                Is b2 -> case shiftInstRTerm Zero c LEZero RAbsurd b2 of
                    Refl -> PRMUnboxRed (parRMShift (Succ c) mb b1 b2 pb)
    PRMCoBeta pb -> case m of
        MRedConst mb -> case a of
            RCoApp (RCoLam b1) -> case parRMTarget b1 pb of
                Is b2 -> case shiftInstRTerm Zero c LEZero RAbsurd b2 of
                    Refl -> PRMCoBeta (parRMShift (Succ c) mb b1 b2 pb)
    PRMCaseRed ready pes hit palt -> case m of
        MRedCase malt mes -> case a of
            RCase (RCon _ _ ord es1) alts -> case parRMsTarget es1 pes of
                Is es2 -> case lookupAlt alts hit of
                    Is alt1 -> case parRMTarget alt1 palt of
                        Is alt2 -> case shiftApplyOrd c ord alt2 es2 of
                            Refl ->
                                PRMCaseRed
                                    (shiftFieldsReady c ord es1 ready)
                                    (parRMsShift c mes es1 es2 pes)
                                    (lookupShift c alts hit)
                                    (parRMShift c malt alt1 alt2 palt)
    PRMCaseRRed ready pes hit palt -> case m of
        MRedCase malt mes -> case a of
            RCaseR (RCon _ _ ord es1) alts -> case parRMsTarget es1 pes of
                Is es2 -> case lookupAlt alts hit of
                    Is alt1 -> case parRMTarget alt1 palt of
                        Is alt2 -> case shiftApplyOrd c ord alt2 es2 of
                            Refl ->
                                PRMCaseRRed
                                    (shiftFieldsReady c ord es1 ready)
                                    (parRMsShift c mes es1 es2 pes)
                                    (lookupShift c alts hit)
                                    (parRMShift c malt alt1 alt2 palt)
    PRMCaseLitRed parm -> case m of
        MRedConst marm -> case a of
            RCaseLit (RLit l) keys arms def -> case parRMTarget (branchAt (findLit l keys) arms def) parm of
                Is arm2 -> case shiftInstRTerm Zero c LEZero (RLit l) arm2 of
                    Refl -> case shiftBranchAt (Succ c) (findLit l keys) arms def of
                        Refl -> PRMCaseLitRed (parRMShift (Succ c) marm (branchAt (findLit l keys) arms def) arm2 parm)
    PRMLetRed pe pb -> case m of
        MRedBin mb me -> case a of
            RLet e1 b1 -> case parRMTarget e1 pe of
                Is e2 -> case parRMTarget b1 pb of
                    Is b2 -> case shiftInstRTerm Zero c LEZero e2 b2 of
                        Refl -> PRMLetRed (parRMShift c me e1 e2 pe) (parRMShift (Succ c) mb b1 b2 pb)
    PRMFixRed pe -> case m of
        MRedFix me -> case a of
            RFix e1 -> case parRMTarget e1 pe of
                Is e2 -> case shiftInstRTerm Zero c LEZero (RFix e2) e2 of
                    Refl -> PRMFixRed (parRMShift (Succ c) me e1 e2 pe)

parRMsShift ::
    foreach (c :: Nat) (ms :: List RMark) (xs :: List RTerm) (ys :: List RTerm) ->
    ParRMs ms xs ys ->
    ParRMs (shiftMarks c ms) (shiftRTerms c xs) (shiftRTerms c ys)
parRMsShift _ [] [] [] PRMsNil = PRMsNil
parRMsShift c (m : ms) (x : xs) (y : ys) (PRMsCons p ps) =
    PRMsCons (parRMShift c m x y p) (parRMsShift c ms xs ys ps)

parRMSubst ::
    foreach (c :: Nat) (ms :: RMark) (s1 :: RTerm) (s2 :: RTerm) (m :: RMark) (a :: RTerm) (b :: RTerm) ->
    ParRM ms s1 s2 ->
    ParRM m a b ->
    ParRM (substMark c ms m) (substRTerm c s1 a) (substRTerm c s2 b)
parRMSubst c ms s1 s2 m a b ps p = case p of
    PRMVar -> case m of
        MLeaf x -> case thick c x of
            Nothing -> ps
            Just _ -> PRMVar
    PRMLam pb -> case m of
        MBind mb -> case a of
            RLam b1 -> case b of
                RLam b2 -> PRMLam (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mb b1 b2 (parRMShift Zero ms s1 s2 ps) pb)
    PRMIntAdd pf pa -> case m of
        MBin mf ma -> case a of
            RIntAdd _ f1 a1 -> case b of
                RIntAdd _ f2 a2 -> PRMIntAdd (parRMSubst c ms s1 s2 mf f1 f2 ps pf) (parRMSubst c ms s1 s2 ma a1 a2 ps pa)
    PRMIntAddValues -> case a of RIntAdd _ (RLit (LInt _)) (RLit (LInt _)) -> PRMIntAddValues
    PRMApp pf pa -> case m of
        MBin mf ma -> case a of
            RApp f1 a1 -> case b of
                RApp f2 a2 -> PRMApp (parRMSubst c ms s1 s2 mf f1 f2 ps pf) (parRMSubst c ms s1 s2 ma a1 a2 ps pa)
    PRMBox pb -> case m of
        MBind mb -> case a of
            RBox b1 -> case b of
                RBox b2 -> PRMBox (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mb b1 b2 (parRMShift Zero ms s1 s2 ps) pb)
    PRMUnbox pe -> case m of
        MUnary me -> case a of
            RUnbox e1 -> case b of
                RUnbox e2 -> PRMUnbox (parRMSubst c ms s1 s2 me e1 e2 ps pe)
    PRMCoLam pb -> case m of
        MBind mb -> case a of
            RCoLam b1 -> case b of
                RCoLam b2 -> PRMCoLam (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mb b1 b2 (parRMShift Zero ms s1 s2 ps) pb)
    PRMCoApp pe -> case m of
        MUnary me -> case a of
            RCoApp e1 -> case b of
                RCoApp e2 -> PRMCoApp (parRMSubst c ms s1 s2 me e1 e2 ps pe)
    PRMCon pes -> case m of
        MList mes -> case a of
            RCon _ _ _ es1 -> case b of
                RCon _ _ _ es2 -> PRMCon (parRMsSubst c ms s1 s2 mes es1 es2 ps pes)
    PRMCase pe pas -> case m of
        MCase me mas -> case a of
            RCase e1 as1 -> case b of
                RCase e2 as2 -> PRMCase (parRMSubst c ms s1 s2 me e1 e2 ps pe) (parRMsSubst c ms s1 s2 mas as1 as2 ps pas)
    PRMCaseR pe pas -> case m of
        MCase me mas -> case a of
            RCaseR e1 as1 -> case b of
                RCaseR e2 as2 -> PRMCaseR (parRMSubst c ms s1 s2 me e1 e2 ps pe) (parRMsSubst c ms s1 s2 mas as1 as2 ps pas)
    PRMLet pe pb -> case m of
        MLet me mb -> case a of
            RLet e1 b1 -> case b of
                RLet e2 b2 ->
                    PRMLet
                        (parRMSubst c ms s1 s2 me e1 e2 ps pe)
                        (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mb b1 b2 (parRMShift Zero ms s1 s2 ps) pb)
    PRMFix pe -> case m of
        MBind me -> case a of
            RFix e1 -> case b of
                RFix e2 -> PRMFix (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) me e1 e2 (parRMShift Zero ms s1 s2 ps) pe)
    PRMCaseLit pe pas pd -> case m of
        MCaseLit me mas md -> case a of
            RCaseLit e1 _ as1 d1 -> case b of
                RCaseLit e2 _ as2 d2 ->
                    let ps' = parRMShift Zero ms s1 s2 ps
                     in PRMCaseLit
                            (parRMSubst c ms s1 s2 me e1 e2 ps pe)
                            (parRMsSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mas as1 as2 ps' pas)
                            (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) md d1 d2 ps' pd)
    PRMLit -> PRMLit
    PRMAbsurd -> PRMAbsurd
    PRMBeta pb pe -> case m of
        MRedBin mb me -> case a of
            RApp (RLam b1) e1 -> case parRMTarget b1 pb of
                Is b2 -> case parRMTarget e1 pe of
                    Is e2 -> case substSubstRTerm Zero c LEZero s2 e2 b2 of
                        Refl ->
                            PRMBeta
                                (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mb b1 b2 (parRMShift Zero ms s1 s2 ps) pb)
                                (parRMSubst c ms s1 s2 me e1 e2 ps pe)
    PRMUnboxRed pb -> case m of
        MRedConst mb -> case a of
            RUnbox (RBox b1) -> case parRMTarget b1 pb of
                Is b2 -> case substSubstRTerm Zero c LEZero s2 RAbsurd b2 of
                    Refl ->
                        PRMUnboxRed
                            (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mb b1 b2 (parRMShift Zero ms s1 s2 ps) pb)
    PRMCoBeta pb -> case m of
        MRedConst mb -> case a of
            RCoApp (RCoLam b1) -> case parRMTarget b1 pb of
                Is b2 -> case substSubstRTerm Zero c LEZero s2 RAbsurd b2 of
                    Refl ->
                        PRMCoBeta
                            (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mb b1 b2 (parRMShift Zero ms s1 s2 ps) pb)
    PRMCaseRed ready pes hit palt -> case m of
        MRedCase malt mes -> case a of
            RCase (RCon _ _ ord es1) alts -> case parRMsTarget es1 pes of
                Is es2 -> case lookupAlt alts hit of
                    Is alt1 -> case parRMTarget alt1 palt of
                        Is alt2 -> case substApplyOrd c s2 ord alt2 es2 of
                            Refl ->
                                PRMCaseRed
                                    (substFieldsReady c s1 ord es1 ready)
                                    (parRMsSubst c ms s1 s2 mes es1 es2 ps pes)
                                    (lookupSubst c s1 alts hit)
                                    (parRMSubst c ms s1 s2 malt alt1 alt2 ps palt)
    PRMCaseRRed ready pes hit palt -> case m of
        MRedCase malt mes -> case a of
            RCaseR (RCon _ _ ord es1) alts -> case parRMsTarget es1 pes of
                Is es2 -> case lookupAlt alts hit of
                    Is alt1 -> case parRMTarget alt1 palt of
                        Is alt2 -> case substApplyOrd c s2 ord alt2 es2 of
                            Refl ->
                                PRMCaseRRed
                                    (substFieldsReady c s1 ord es1 ready)
                                    (parRMsSubst c ms s1 s2 mes es1 es2 ps pes)
                                    (lookupSubst c s1 alts hit)
                                    (parRMSubst c ms s1 s2 malt alt1 alt2 ps palt)
    PRMCaseLitRed parm -> case m of
        MRedConst marm -> case a of
            RCaseLit (RLit l) keys arms def -> case parRMTarget (branchAt (findLit l keys) arms def) parm of
                Is arm2 -> case substSubstRTerm Zero c LEZero s2 (RLit l) arm2 of
                    Refl -> case substBranchAt (Succ c) (shiftRTerm Zero s1) (findLit l keys) arms def of
                        Refl ->
                            PRMCaseLitRed
                                ( parRMSubst
                                    (Succ c)
                                    (shiftMark Zero ms)
                                    (shiftRTerm Zero s1)
                                    (shiftRTerm Zero s2)
                                    marm
                                    (branchAt (findLit l keys) arms def)
                                    arm2
                                    (parRMShift Zero ms s1 s2 ps)
                                    parm
                                )
    PRMLetRed pe pb -> case m of
        MRedBin mb me -> case a of
            RLet e1 b1 -> case parRMTarget e1 pe of
                Is e2 -> case parRMTarget b1 pb of
                    Is b2 -> case substSubstRTerm Zero c LEZero s2 e2 b2 of
                        Refl ->
                            PRMLetRed
                                (parRMSubst c ms s1 s2 me e1 e2 ps pe)
                                (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) mb b1 b2 (parRMShift Zero ms s1 s2 ps) pb)
    PRMFixRed pe -> case m of
        MRedFix me -> case a of
            RFix e1 -> case parRMTarget e1 pe of
                Is e2 -> case substSubstRTerm Zero c LEZero s2 (RFix e2) e2 of
                    Refl ->
                        PRMFixRed
                            (parRMSubst (Succ c) (shiftMark Zero ms) (shiftRTerm Zero s1) (shiftRTerm Zero s2) me e1 e2 (parRMShift Zero ms s1 s2 ps) pe)

parRMsSubst ::
    foreach (c :: Nat) (ms :: RMark) (s1 :: RTerm) (s2 :: RTerm) (mxs :: List RMark) (xs :: List RTerm) (ys :: List RTerm) ->
    ParRM ms s1 s2 ->
    ParRMs mxs xs ys ->
    ParRMs (substMarks c ms mxs) (substRTerms c s1 xs) (substRTerms c s2 ys)
parRMsSubst _ _ _ _ [] [] [] _ PRMsNil = PRMsNil
parRMsSubst c ms s1 s2 (m : mxs) (x : xs) (y : ys) ps (PRMsCons p rest) =
    PRMsCons (parRMSubst c ms s1 s2 m x y ps p) (parRMsSubst c ms s1 s2 mxs xs ys ps rest)

parRMApplyOrd ::
    foreach (ord :: List SlotTag) (ma :: RMark) (alt1 :: RTerm) (alt2 :: RTerm) (ms :: List RMark) (es1 :: List RTerm) (es2 :: List RTerm) ->
    ParRM ma alt1 alt2 ->
    ParRMs ms es1 es2 ->
    ParRM (applyOrdMark ord ma ms) (rApplyOrd ord alt1 es1) (rApplyOrd ord alt2 es2)
parRMApplyOrd [] _ _ _ _ _ _ palt _ = palt
parRMApplyOrd (TagTy : ord) ma alt1 alt2 ms es1 es2 palt pes =
    parRMApplyOrd ord (MUnary ma) (RUnbox alt1) (RUnbox alt2) ms es1 es2 (PRMUnbox palt) pes
parRMApplyOrd (TagTyK : ord) ma alt1 alt2 ms es1 es2 palt pes =
    parRMApplyOrd ord (MUnary ma) (RUnbox alt1) (RUnbox alt2) ms es1 es2 (PRMUnbox palt) pes
parRMApplyOrd (TagTyArr : ord) ma alt1 alt2 ms es1 es2 palt pes =
    parRMApplyOrd ord (MUnary ma) (RUnbox alt1) (RUnbox alt2) ms es1 es2 (PRMUnbox palt) pes
parRMApplyOrd (TagCo : ord) ma alt1 alt2 ms es1 es2 palt pes =
    parRMApplyOrd ord (MUnary ma) (RCoApp alt1) (RCoApp alt2) ms es1 es2 (PRMCoApp palt) pes
parRMApplyOrd (TagPrim : _) _ _ _ [] [] [] palt PRMsNil = palt
parRMApplyOrd (TagPrim : ord) ma alt1 alt2 (m : ms) (x1 : xs1) (x2 : xs2) palt (PRMsCons px pxs) =
    parRMApplyOrd
        ord
        (MBin ma (MBind (shiftMark Zero m)))
        (RApp alt1 (RLam (shiftRTerm Zero x1)))
        (RApp alt2 (RLam (shiftRTerm Zero x2)))
        ms
        xs1
        xs2
        (PRMApp palt (PRMLam (parRMShift Zero m x1 x2 px)))
        pxs
parRMApplyOrd (TagTm : _) _ _ _ [] [] [] palt PRMsNil = palt
parRMApplyOrd (TagTm : ord) ma alt1 alt2 (m : ms) (x1 : xs1) (x2 : xs2) palt (PRMsCons px pxs) =
    parRMApplyOrd ord (MBin ma m) (RApp alt1 x1) (RApp alt2 x2) ms xs1 xs2 (PRMApp palt px) pxs

-- | Outcome of splitting a marked parallel step into either 'ParRInt' or a head 'RStep' with strictly smaller weight.
data ParRMSplit (m :: RMark) (a :: RTerm) (b :: RTerm) where
    PMSInt :: ParRInt a b -> ParRMSplit m a b
    PMSStep ::
        Is a1 ->
        Is m1 ->
        RStep a a1 ->
        ParRM m1 a1 b ->
        LTNat (markWeight [] m1) (markWeight [] m) ->
        ParRMSplit m a b

data ParRMFieldsSplit (ord :: List SlotTag) (ms :: List RMark) (es :: List RTerm) (es' :: List RTerm) where
    PMFSInt :: ParRIntFields ord es es' -> ParRMFieldsSplit ord ms es es'
    PMFSStep ::
        Is fs ->
        Is ms1 ->
        FieldStep RLit RStep ord es fs ->
        ParRMs ms1 fs es' ->
        LTNat (markWeights [] ms1) (markWeights [] ms) ->
        ParRMFieldsSplit ord ms es es'

splitPrimHead ::
    foreach (ord :: List SlotTag) (m :: RMark) (ms :: List RMark) (x :: RTerm) (xs :: List RTerm) (x' :: RTerm) (xs' :: List RTerm) ->
    NotLit x ->
    ParRM m x x' ->
    ParRMs ms xs xs' ->
    ParRMFieldsSplit (TagPrim : ord) (m : ms) (x : xs) (x' : xs')
splitPrimHead _ m ms x xs x' _ nl pm pms = case splitParRM m x x' pm of
    PMSInt pint -> PMFSInt (PIFPrimHead nl pint (parRMsToParRs pms))
    PMSStep (Is x1) (Is m1) st pm1 lt ->
        PMFSStep
            (Is (x1 : xs))
            (Is (m1 : ms))
            (FieldHere st)
            (PRMsCons pm1 pms)
            (addLtR (markWeight [] m) lt (markWeights [] ms))

splitParRMFields ::
    foreach (ord :: List SlotTag) (ms :: List RMark) (es :: List RTerm) (es' :: List RTerm) ->
    ParRMs ms es es' ->
    ParRMFieldsSplit ord ms es es'
splitParRMFields [] _ _ _ pms = PMFSInt (PIFEnd (parRMsToParRs pms))
splitParRMFields (TagTy : ord) ms es es' pms = liftErased EraseTy (splitParRMFields ord ms es es' pms)
splitParRMFields (TagTyK : ord) ms es es' pms = liftErased EraseTyK (splitParRMFields ord ms es es' pms)
splitParRMFields (TagTyArr : ord) ms es es' pms = liftErased EraseTyArr (splitParRMFields ord ms es es' pms)
splitParRMFields (TagCo : ord) ms es es' pms = liftErased EraseCo (splitParRMFields ord ms es es' pms)
splitParRMFields (TagTm : _) [] [] [] PRMsNil = PMFSInt (PIFLazyShort LazyTm)
splitParRMFields (TagTm : ord) (m : ms) (x : xs) (_ : xs') (PRMsCons pm pms) =
    liftLazy LazyTm m x pm (splitParRMFields ord ms xs xs' pms)
splitParRMFields (TagPrim : _) [] [] [] PRMsNil = PMFSInt PIFPrimShort
splitParRMFields (TagPrim : ord) (m : ms) (x : xs) (x' : xs') (PRMsCons pm pms) = case x of
    RLit l -> case pm of
        PRMLit -> case splitParRMFields ord ms xs xs' pms of
            PMFSInt pif -> PMFSInt (PIFPrimLit pif)
            PMFSStep (Is fs) (Is ms1) fstep pms1 lt ->
                PMFSStep (Is (RLit l : fs)) (Is (MConst : ms1)) (FieldPastPrim fstep) (PRMsCons PRMLit pms1) (addLtL (Succ Zero) lt)
    RVar _ -> splitPrimHead ord m ms x xs x' xs' NLVar pm pms
    RLam _ -> splitPrimHead ord m ms x xs x' xs' NLLam pm pms
    RApp _ _ -> splitPrimHead ord m ms x xs x' xs' NLApp pm pms
    RBox _ -> splitPrimHead ord m ms x xs x' xs' NLBox pm pms
    RUnbox _ -> splitPrimHead ord m ms x xs x' xs' NLUnbox pm pms
    RCoLam _ -> splitPrimHead ord m ms x xs x' xs' NLCoLam pm pms
    RCoApp _ -> splitPrimHead ord m ms x xs x' xs' NLCoApp pm pms
    RCon _ _ _ _ -> splitPrimHead ord m ms x xs x' xs' NLCon pm pms
    RCase _ _ -> splitPrimHead ord m ms x xs x' xs' NLCase pm pms
    RCaseR _ _ -> splitPrimHead ord m ms x xs x' xs' NLCaseR pm pms
    RLet _ _ -> splitPrimHead ord m ms x xs x' xs' NLLet pm pms
    RFix _ -> splitPrimHead ord m ms x xs x' xs' NLFix pm pms
    RIntAdd _ _ _ -> splitPrimHead ord m ms x xs x' xs' NLIntAdd pm pms
    RCaseLit _ _ _ _ -> splitPrimHead ord m ms x xs x' xs' NLCaseLit pm pms
    RAbsurd -> splitPrimHead ord m ms x xs x' xs' NLAbsurd pm pms

liftErased ::
    ErasedSlot t ->
    ParRMFieldsSplit ord ms es es' ->
    ParRMFieldsSplit (t : ord) ms es es'
liftErased t (PMFSInt pif) = PMFSInt (PIFErased t pif)
liftErased t (PMFSStep fs ms1 fstep pms1 lt) = PMFSStep fs ms1 (FieldPastErased t fstep) pms1 lt

liftLazy ::
    LazySlot t ->
    foreach (m :: RMark) (x :: RTerm) ->
    ParRM m x x' ->
    ParRMFieldsSplit ord ms xs xs' ->
    ParRMFieldsSplit (t : ord) (m : ms) (x : xs) (x' : xs')
liftLazy t _ _ pm (PMFSInt pif) = PMFSInt (PIFLazy t (parRMToParR pm) pif)
liftLazy t m x pm (PMFSStep (Is fs) (Is ms1) fstep pms1 lt) =
    PMFSStep (Is (x : fs)) (Is (m : ms1)) (FieldPastLazy t fstep) (PRMsCons pm pms1) (addLtL (markWeight [] m) lt)

-- | Split any marked parallel step into either 'ParRInt' or one head 'RStep' with strictly smaller weight.
splitParRM ::
    foreach (m :: RMark) (a :: RTerm) (b :: RTerm) ->
    ParRM m a b ->
    ParRMSplit m a b
splitParRM (MLeaf _) (RVar _) _ PRMVar = PMSInt PRIVar
splitParRM (MBind _) (RLam _) _ (PRMLam pb) = PMSInt (PRILam (parRMToParR pb))
splitParRM (MBin ml mr) (RIntAdd w a b) (RIntAdd _ a' b') (PRMIntAdd pa pb) =
    case intSourceR a of
        RSourceOther other -> case splitParRM ml a a' pa of
            PMSInt piA -> PMSInt (PRIIntAddLeft other piA (parRMToParR pb))
            PMSStep (Is a1) (Is ml1) st p1 lt ->
                PMSStep (Is (RIntAdd w a1 b)) (Is (MBin ml1 mr)) (RSIntAddLeft st) (PRMIntAdd p1 pb) (addLtR (markWeight [] ml) lt (markWeight [] mr))
        RSourceInt -> case pa of
            PRMLit -> case splitParRM mr b b' pb of
                PMSInt piB -> PMSInt (PRIIntAddRight piB)
                PMSStep (Is b1) (Is mr1) st p1 lt ->
                    PMSStep (Is (RIntAdd w a b1)) (Is (MBin MConst mr1)) (RSIntAddRight st) (PRMIntAdd PRMLit p1) (LESucc lt)
splitParRM (MRedConst MConst) (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) _ PRMIntAddValues =
    PMSStep (Is (RLit (LInt (addMachineInt w a b)))) (Is MConst) RSIntAddValues PRMLit (LESucc (LESucc LEZero))
splitParRM (MBin mf ma) (RApp f a) (RApp f' _) (PRMApp pf pa) = case splitParRM mf f f' pf of
    PMSInt pfInt -> PMSInt (PRIApp pfInt (parRMToParR pa))
    PMSStep (Is f1) (Is mf1) st pf1 lt ->
        PMSStep (Is (RApp f1 a)) (Is (MBin mf1 ma)) (RSAppL st) (PRMApp pf1 pa) (addLtR (markWeight [] mf) lt (markWeight [] ma))
splitParRM (MBind _) (RBox _) _ (PRMBox pb) = PMSInt (PRIBox (parRMToParR pb))
splitParRM (MUnary me) (RUnbox e) (RUnbox e') (PRMUnbox pe) = case splitParRM me e e' pe of
    PMSInt peInt -> PMSInt (PRIUnbox peInt)
    PMSStep (Is e1) (Is me1) st pe1 lt ->
        PMSStep (Is (RUnbox e1)) (Is (MUnary me1)) (RSUnboxCong st) (PRMUnbox pe1) lt
splitParRM (MBind _) (RCoLam _) _ (PRMCoLam pb) = PMSInt (PRICoLam (parRMToParR pb))
splitParRM (MUnary me) (RCoApp e) (RCoApp e') (PRMCoApp pe) = case splitParRM me e e' pe of
    PMSInt peInt -> PMSInt (PRICoApp peInt)
    PMSStep (Is e1) (Is me1) st pe1 lt ->
        PMSStep (Is (RCoApp e1)) (Is (MUnary me1)) (RSCoAppCong st) (PRMCoApp pe1) lt
splitParRM (MList ms) (RCon d i ord es) b (PRMCon pms) = case b of
    RCon _ _ _ es' -> case splitParRMFields ord ms es es' pms of
        PMFSInt pif -> PMSInt (PRICon pif)
        PMFSStep (Is fs) (Is ms1) fstep pms1 lt ->
            PMSStep (Is (RCon d i ord fs)) (Is (MList ms1)) (RSConField fstep) (PRMCon pms1) lt
splitParRM (MCase me mas) (RCase e alts) (RCase e' _) (PRMCase pe pas) = case splitParRM me e e' pe of
    PMSInt peInt -> PMSInt (PRICase peInt (parRMsToParRs pas))
    PMSStep (Is e1) (Is me1) st pe1 lt ->
        PMSStep (Is (RCase e1 alts)) (Is (MCase me1 mas)) (RSCaseScrut st) (PRMCase pe1 pas) (addLtR (markWeight [] me) lt (markWeights [] mas))
splitParRM (MCase me mas) (RCaseR e alts) (RCaseR e' _) (PRMCaseR pe pas) = case splitParRM me e e' pe of
    PMSInt peInt -> PMSInt (PRICaseR peInt (parRMsToParRs pas))
    PMSStep (Is e1) (Is me1) st pe1 lt ->
        PMSStep (Is (RCaseR e1 alts)) (Is (MCase me1 mas)) (RSCaseRScrut st) (PRMCaseR pe1 pas) (addLtR (markWeight [] me) lt (markWeights [] mas))
splitParRM (MLet _ _) (RLet _ _) _ (PRMLet pe pb) = PMSInt (PRILet (parRMToParR pe) (parRMToParR pb))
splitParRM (MBind _) (RFix _) _ (PRMFix pe) = PMSInt (PRIFix (parRMToParR pe))
splitParRM (MCaseLit me mas md) (RCaseLit e keys arms def) (RCaseLit e' _ _ _) (PRMCaseLit pe pas pd) =
    case splitParRM me e e' pe of
        PMSInt peInt -> PMSInt (PRICaseLit peInt (parRMsToParRs pas) (parRMToParR pd))
        PMSStep (Is e1) (Is me1) st pe1 lt ->
            PMSStep
                (Is (RCaseLit e1 keys arms def))
                (Is (MCaseLit me1 mas md))
                (RSCaseLitScrut st)
                (PRMCaseLit pe1 pas pd)
                (addLtR (markWeight [] me) lt (plus (markWeights (Succ Zero : []) mas) (markWeight (Succ Zero : []) md)))
splitParRM MConst (RLit _) _ PRMLit = PMSInt PRILit
splitParRM MConst RAbsurd _ PRMAbsurd = PMSInt PRIAbsurd
splitParRM (MRedBin mb me) (RApp (RLam b) e) _ (PRMBeta pb pe) =
    case parRMTarget b pb of
        Is b' -> case parRMTarget e pe of
            Is e' ->
                PMSStep
                    (Is (substRTerm Zero e b))
                    (Is (substMark Zero me mb))
                    RSBeta
                    (parRMSubst Zero me e e' mb b b' pe pb)
                    (leToLtSucc (leTrans (markWeightSubst Zero me [] mb) (leAddR @(markWeight [] me) (markWeight (markWeight [] me : []) mb))))
splitParRM (MRedConst mb) (RUnbox (RBox b)) _ (PRMUnboxRed pb) =
    case parRMTarget b pb of
        Is b' ->
            PMSStep
                (Is (substRTerm Zero RAbsurd b))
                (Is (substMark Zero MConst mb))
                RSUnbox
                (parRMSubst Zero MConst RAbsurd RAbsurd mb b b' PRMAbsurd pb)
                (leToLtSucc (markWeightSubst Zero MConst [] mb))
splitParRM (MRedConst mb) (RCoApp (RCoLam b)) _ (PRMCoBeta pb) =
    case parRMTarget b pb of
        Is b' ->
            PMSStep
                (Is (substRTerm Zero RAbsurd b))
                (Is (substMark Zero MConst mb))
                RSCoBeta
                (parRMSubst Zero MConst RAbsurd RAbsurd mb b b' PRMAbsurd pb)
                (leToLtSucc (markWeightSubst Zero MConst [] mb))
splitParRM (MRedCase malt mes) (RCase (RCon _ _ ord es) alts) _ (PRMCaseRed ready pes hit palt) =
    case lookupAlt alts hit of
        Is alt -> case parRMTarget alt palt of
            Is alt' -> case parRMsTarget es pes of
                Is es' ->
                    PMSStep
                        (Is (rApplyOrd ord alt es))
                        (Is (applyOrdMark ord malt mes))
                        (RSCase ready hit)
                        (parRMApplyOrd ord malt alt alt' mes es es' palt pes)
                        (leToLtSucc (markWeightApplyOrd ord [] malt mes))
splitParRM (MRedCase malt mes) (RCaseR (RCon _ _ ord es) alts) _ (PRMCaseRRed ready pes hit palt) =
    case lookupAlt alts hit of
        Is alt -> case parRMTarget alt palt of
            Is alt' -> case parRMsTarget es pes of
                Is es' ->
                    PMSStep
                        (Is (RCoApp (rApplyOrd ord alt es)))
                        (Is (MUnary (applyOrdMark ord malt mes)))
                        (RSCaseR ready hit)
                        (PRMCoApp (parRMApplyOrd ord malt alt alt' mes es es' palt pes))
                        (leToLtSucc (markWeightApplyOrd ord [] malt mes))
splitParRM (MRedConst marm) (RCaseLit (RLit l) keys arms def) _ (PRMCaseLitRed parm) =
    case parRMTarget (branchAt (findLit l keys) arms def) parm of
        Is arm' ->
            PMSStep
                (Is (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def)))
                (Is (substMark Zero MConst marm))
                RSLitCase
                (parRMSubst Zero MConst (RLit l) (RLit l) marm (branchAt (findLit l keys) arms def) arm' PRMLit parm)
                (leToLtSucc (markWeightSubst Zero MConst [] marm))
splitParRM (MRedBin mb me) (RLet e b) _ (PRMLetRed pe pb) =
    case parRMTarget e pe of
        Is e' -> case parRMTarget b pb of
            Is b' ->
                PMSStep
                    (Is (substRTerm Zero e b))
                    (Is (substMark Zero me mb))
                    RSLet
                    (parRMSubst Zero me e e' mb b b' pe pb)
                    (leToLtSucc (leTrans (markWeightSubst Zero me [] mb) (leAddR @(markWeight [] me) (markWeight (markWeight [] me : []) mb))))
splitParRM (MRedFix me) (RFix e) _ (PRMFixRed pe) =
    case parRMTarget e pe of
        Is e' ->
            PMSStep
                (Is (substRTerm Zero (RFix e) e))
                (Is (substMark Zero (MBind me) me))
                RSFix
                (parRMSubst Zero (MBind me) (RFix e) (RFix e') me e e' (PRMFix pe) pe)
                (leToLtSucc (markWeightSubst Zero (MBind me) [] me))

-- | Factorization of a parallel step into standard 'RStepsTo' followed by 'ParRInt'.
data ParRFactor (a :: RTerm) (b :: RTerm) where
    ParRFactor :: Is m -> RStepsTo a m -> ParRInt m b -> ParRFactor a b

factorParRMBound ::
    foreach (n :: Nat) (m :: RMark) (a :: RTerm) (b :: RTerm) ->
    LE (markWeight [] m) n ->
    ParRM m a b ->
    ParRFactor a b
factorParRMBound n m a b bound pm = case splitParRM m a b pm of
    PMSInt pint -> ParRFactor (Is a) StarRefl pint
    PMSStep (Is a1) (Is m1) st pm1 lt -> case n of
        Zero -> case ltLeTrans lt bound of {}
        Succ n' -> case factorParRMBound n' m1 a1 b (ltSuccToLe (ltLeTrans lt bound)) pm1 of
            ParRFactor mid rest pint -> ParRFactor mid (StarStep st rest) pint

-- | Factor any single 'ParR' step into call-by-name 'RStepsTo' followed by internal 'ParRInt'.
factorParR :: foreach (a :: RTerm) (b :: RTerm) -> ParR a b -> ParRFactor a b
factorParR a b p = case parRToMark a p of
    MarkedParR (Is m) pm -> factorParRMBound (markWeight [] m) m a b (leRefl (markWeight [] m)) pm

--------------------------------------------------------------------------------
-- Part 3: Postponement of ParRInt and call-by-name standardization
--------------------------------------------------------------------------------

-- | Recover the retained target of a field step.
fieldRStepTarget :: foreach (es :: List RTerm) -> FieldStep RLit RStep ord es fs -> Is fs
fieldRStepTarget (e : es) (FieldHere st) = case rStepTarget e st of
    Is e' -> Is (e' : es)
fieldRStepTarget (e : es) (FieldPastPrim st) = case fieldRStepTarget es st of
    Is fs -> Is (e : fs)
fieldRStepTarget (e : es) (FieldPastLazy _ st) = case fieldRStepTarget es st of
    Is fs -> Is (e : fs)
fieldRStepTarget es (FieldPastErased _ st) = fieldRStepTarget es st

-- | Recover the retained target of an 'RStep'.
rStepTarget :: foreach (a :: RTerm) -> RStep a b -> Is b
rStepTarget (RCon d i ord es) (RSConField st) = case fieldRStepTarget es st of
    Is fs -> Is (RCon d i ord fs)
rStepTarget (RApp (RLam b) e) RSBeta = Is (substRTerm Zero e b)
rStepTarget (RUnbox (RBox b)) RSUnbox = Is (substRTerm Zero RAbsurd b)
rStepTarget (RCoApp (RCoLam b)) RSCoBeta = Is (substRTerm Zero RAbsurd b)
rStepTarget (RApp f e) (RSAppL st) = case rStepTarget f st of Is f' -> Is (RApp f' e)
rStepTarget (RUnbox e) (RSUnboxCong st) = case rStepTarget e st of Is e' -> Is (RUnbox e')
rStepTarget (RCoApp f) (RSCoAppCong st) = case rStepTarget f st of Is f' -> Is (RCoApp f')
rStepTarget (RIntAdd w a b) (RSIntAddLeft s) = case rStepTarget a s of Is a' -> Is (RIntAdd w a' b)
rStepTarget (RIntAdd w a b) (RSIntAddRight s) = case rStepTarget b s of Is b' -> Is (RIntAdd w a b')
rStepTarget (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) RSIntAddValues = Is (RLit (LInt (addMachineInt w a b)))
rStepTarget (RCaseLit e keys arms def) (RSCaseLitScrut st) = case rStepTarget e st of
    Is e' -> Is (RCaseLit e' keys arms def)
rStepTarget (RCaseLit (RLit l) keys arms def) RSLitCase =
    Is (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def))
rStepTarget (RCase e alts) (RSCaseScrut st) = case rStepTarget e st of Is e' -> Is (RCase e' alts)
rStepTarget (RCase (RCon _ _ ord es) alts) (RSCase _ hit) = case lookupAlt alts hit of
    Is alt -> Is (rApplyOrd ord alt es)
rStepTarget (RCaseR e alts) (RSCaseRScrut st) = case rStepTarget e st of Is e' -> Is (RCaseR e' alts)
rStepTarget (RCaseR (RCon _ _ ord es) alts) (RSCaseR _ hit) = case lookupAlt alts hit of
    Is alt -> Is (RCoApp (rApplyOrd ord alt es))
rStepTarget (RLet e b) RSLet = Is (substRTerm Zero e b)
rStepTarget (RFix e) RSFix = Is (substRTerm Zero (RFix e) e)

-- | Result of postponing one internal parallel step after one 'RStep'.
data PostponeResult (a :: RTerm) (c :: RTerm) where
    PostponeResult :: Is m -> RStep a m -> ParR m c -> PostponeResult a c

data PostponeFieldsResult (ord :: List SlotTag) (es :: List RTerm) (fs' :: List RTerm) where
    PostponeFieldsResult :: Is ms -> FieldStep RLit RStep ord es ms -> ParRs ms fs' -> PostponeFieldsResult ord es fs'

postponeIntFields ::
    foreach (ord :: List SlotTag) (es :: List RTerm) (es' :: List RTerm) (fs' :: List RTerm) ->
    ParRIntFields ord es es' ->
    FieldStep RLit RStep ord es' fs' ->
    PostponeFieldsResult ord es fs'
postponeIntFields [] _ _ _ (PIFEnd _) st = case st of {}
postponeIntFields (_ : _) [] [] _ (PIFLazyShort l) (FieldPastErased e _) = disjointFields e l
postponeIntFields (_ : _) [] [] _ PIFPrimShort (FieldPastErased e _) = case e of {}
postponeIntFields (_ : ord) es es' fs' (PIFErased t rest) (FieldPastErased _ st) =
    case postponeIntFields ord es es' fs' rest st of
        PostponeFieldsResult ms fstep pms -> PostponeFieldsResult ms (FieldPastErased t fstep) pms
postponeIntFields (_ : _) _ _ _ (PIFErased e _) (FieldPastLazy l _) = disjointFields e l
postponeIntFields (_ : _) _ _ _ (PIFErased e _) (FieldHere _) = case e of {}
postponeIntFields (_ : _) _ _ _ (PIFErased e _) (FieldPastPrim _) = case e of {}
postponeIntFields (_ : ord) (x : xs) (_ : xs') (_ : ys') (PIFLazy t px rest) (FieldPastLazy _ st) =
    case postponeIntFields ord xs xs' ys' rest st of
        PostponeFieldsResult (Is ms) fstep pms -> PostponeFieldsResult (Is (x : ms)) (FieldPastLazy t fstep) (PRsCons px pms)
postponeIntFields (_ : _) (_ : _) (_ : _) _ (PIFLazy l _ _) (FieldPastErased e _) = disjointFields e l
postponeIntFields (_ : _) (_ : _) (_ : _) _ (PIFLazy l _ _) (FieldHere _) = case l of {}
postponeIntFields (_ : _) (_ : _) (_ : _) _ (PIFLazy l _ _) (FieldPastPrim _) = case l of {}
postponeIntFields (_ : _) (RLit _ : _) (RLit _ : _) _ (PIFPrimLit _) (FieldHere st) = case st of {}
postponeIntFields (_ : ord) (RLit l : xs) (RLit _ : xs') (_ : ys') (PIFPrimLit rest) (FieldPastPrim st) =
    case postponeIntFields ord xs xs' ys' rest st of
        PostponeFieldsResult (Is ms) fstep pms -> PostponeFieldsResult (Is (RLit l : ms)) (FieldPastPrim fstep) (PRsCons PRLit pms)
postponeIntFields (_ : _) (RLit _ : _) (RLit _ : _) _ (PIFPrimLit _) (FieldPastLazy l _) = case l of {}
postponeIntFields (_ : _) (RLit _ : _) (RLit _ : _) _ (PIFPrimLit _) (FieldPastErased e _) = case e of {}
postponeIntFields (_ : _) (x : xs) (x' : _) (y' : _) (PIFPrimHead _ px pxs) (FieldHere st) =
    case postponeInt x x' y' px st of
        PostponeResult (Is m) stm pm -> PostponeFieldsResult (Is (m : xs)) (FieldHere stm) (PRsCons pm pxs)
postponeIntFields (_ : _) (_ : _) (RLit _ : _) _ (PIFPrimHead nl px _) (FieldPastPrim _) =
    case parRIntLitBack px of Refl -> case nl of {}
postponeIntFields (_ : _) (_ : _) (_ : _) _ (PIFPrimHead _ _ _) (FieldPastLazy l _) = case l of {}
postponeIntFields (_ : _) (_ : _) (_ : _) _ (PIFPrimHead _ _ _) (FieldPastErased e _) = case e of {}

-- | Postpone one internal parallel step after a single call-by-name 'RStep'.
postponeInt ::
    foreach (a :: RTerm) (b :: RTerm) (c :: RTerm) ->
    ParRInt a b ->
    RStep b c ->
    PostponeResult a c
postponeInt (RVar _) _ _ PRIVar st = case st of {}
postponeInt (RLam _) _ _ (PRILam _) st = case st of {}
postponeInt (RBox _) _ _ (PRIBox _) st = case st of {}
postponeInt (RCoLam _) _ _ (PRICoLam _) st = case st of {}
postponeInt (RLit _) _ _ PRILit st = case st of {}
postponeInt RAbsurd _ _ PRIAbsurd st = case st of {}
postponeInt (RApp f x) (RApp f' _) _ (PRIApp pf pa) RSBeta = case pf of
    PRILam pb -> case f of
        RLam b -> case f' of
            RLam b' -> case parRTarget x pa of
                Is x' -> PostponeResult (Is (substRTerm Zero x b)) RSBeta (parRSubst Zero x x' b b' pa pb)
postponeInt (RApp f x) (RApp f' _) (RApp f'' _) (PRIApp pf pa) (RSAppL st) =
    case postponeInt f f' f'' pf st of
        PostponeResult (Is m) stm pm -> PostponeResult (Is (RApp m x)) (RSAppL stm) (PRApp pm pa)
postponeInt (RUnbox e) (RUnbox e') _ (PRIUnbox pe) RSUnbox = case pe of
    PRIBox pb -> case e of
        RBox b -> case e' of
            RBox b' -> PostponeResult (Is (substRTerm Zero RAbsurd b)) RSUnbox (parRSubst Zero RAbsurd RAbsurd b b' PRAbsurd pb)
postponeInt (RUnbox e) (RUnbox e') (RUnbox e'') (PRIUnbox pe) (RSUnboxCong st) =
    case postponeInt e e' e'' pe st of
        PostponeResult (Is m) stm pm -> PostponeResult (Is (RUnbox m)) (RSUnboxCong stm) (PRUnbox pm)
postponeInt (RCoApp e) (RCoApp e') _ (PRICoApp pe) RSCoBeta = case pe of
    PRICoLam pb -> case e of
        RCoLam b -> case e' of
            RCoLam b' -> PostponeResult (Is (substRTerm Zero RAbsurd b)) RSCoBeta (parRSubst Zero RAbsurd RAbsurd b b' PRAbsurd pb)
postponeInt (RCoApp e) (RCoApp e') (RCoApp e'') (PRICoApp pe) (RSCoAppCong st) =
    case postponeInt e e' e'' pe st of
        PostponeResult (Is m) stm pm -> PostponeResult (Is (RCoApp m)) (RSCoAppCong stm) (PRCoApp pm)
postponeInt (RCon d i ord es) (RCon _ _ _ es') (RCon _ _ _ fs') (PRICon pif) (RSConField fstep) =
    case postponeIntFields ord es es' fs' pif fstep of
        PostponeFieldsResult (Is ms) fm pms -> PostponeResult (Is (RCon d i ord ms)) (RSConField fm) (PRCon pms)
postponeInt (RCase e alts) (RCase e' _) (RCase e'' _) (PRICase pe palts) (RSCaseScrut st) =
    case postponeInt e e' e'' pe st of
        PostponeResult (Is m) stm pm -> PostponeResult (Is (RCase m alts)) (RSCaseScrut stm) (PRCase pm palts)
postponeInt (RCase e alts) (RCase e' alts') _ (PRICase pe palts) (RSCase ready' hit') = case pe of
    PRICon pif -> case e of
        RCon _ _ ord es -> case e' of
            RCon _ _ _ es' -> case lookupParRsBack alts alts' palts hit' of
                LookupParRBack (Is alt) hit palt -> case lookupAlt alts' hit' of
                    Is alt' ->
                        PostponeResult
                            (Is (rApplyOrd ord alt es))
                            (RSCase (parRIntFieldsReadyBack pif ready') hit)
                            (parRApplyOrd ord alt alt' es es' palt (parRIntFieldsToParRs pif))
postponeInt (RCaseR e alts) (RCaseR e' _) (RCaseR e'' _) (PRICaseR pe palts) (RSCaseRScrut st) =
    case postponeInt e e' e'' pe st of
        PostponeResult (Is m) stm pm -> PostponeResult (Is (RCaseR m alts)) (RSCaseRScrut stm) (PRCaseR pm palts)
postponeInt (RCaseR e alts) (RCaseR e' alts') _ (PRICaseR pe palts) (RSCaseR ready' hit') = case pe of
    PRICon pif -> case e of
        RCon _ _ ord es -> case e' of
            RCon _ _ _ es' -> case lookupParRsBack alts alts' palts hit' of
                LookupParRBack (Is alt) hit palt -> case lookupAlt alts' hit' of
                    Is alt' ->
                        PostponeResult
                            (Is (RCoApp (rApplyOrd ord alt es)))
                            (RSCaseR (parRIntFieldsReadyBack pif ready') hit)
                            (PRCoApp (parRApplyOrd ord alt alt' es es' palt (parRIntFieldsToParRs pif)))
postponeInt (RLet e b) (RLet e' b') _ (PRILet pe pb) RSLet =
    PostponeResult (Is (substRTerm Zero e b)) RSLet (parRSubst Zero e e' b b' pe pb)
postponeInt (RFix e) (RFix e') _ (PRIFix pe) RSFix =
    PostponeResult (Is (substRTerm Zero (RFix e) e)) RSFix (parRSubst Zero (RFix e) (RFix e') e e' (PRFix pe) pe)
postponeInt (RIntAdd w a b) middle target p st = case p of
    PRIIntAddLeft absent pa pb -> case middle of
        RIntAdd _ a' _ -> case st of
            RSIntAddLeft s -> case target of
                RIntAdd _ a'' _ -> case postponeInt a a' a'' pa s of
                    PostponeResult (Is m) sm pm -> PostponeResult (Is (RIntAdd w m b)) (RSIntAddLeft sm) (PRIntAdd pm pb)
            RSIntAddRight _ -> case parRIntLitBack pa of Refl -> case absent of {}
            RSIntAddValues -> case parRIntLitBack pa of Refl -> case absent of {}
    PRIIntAddRight pb -> case a of
        RLit (LInt n) -> case middle of
            RIntAdd _ _ b' -> case st of
                RSIntAddLeft s -> case rValueNoStep RVLit s of {}
                RSIntAddRight s -> case target of
                    RIntAdd _ _ b'' -> case postponeInt b b' b'' pb s of
                        PostponeResult (Is m) sm pm -> PostponeResult (Is (RIntAdd w (RLit (LInt n)) m)) (RSIntAddRight sm) (PRIntAdd PRLit pm)
                RSIntAddValues -> case parRIntLitBack pb of
                    Refl -> case b of
                        RLit (LInt m) -> PostponeResult (Is (RLit (LInt (addMachineInt w n m)))) RSIntAddValues PRLit
postponeInt (RCaseLit e keys arms def) (RCaseLit e' _ _ _) (RCaseLit e'' _ _ _) (PRICaseLit pe parms pdef) (RSCaseLitScrut st) =
    case postponeInt e e' e'' pe st of
        PostponeResult (Is m) stm pm -> PostponeResult (Is (RCaseLit m keys arms def)) (RSCaseLitScrut stm) (PRCaseLit pm parms pdef)
postponeInt (RCaseLit e keys arms def) (RCaseLit (RLit l) _ arms' def') _ (PRICaseLit pe parms pdef) RSLitCase =
    case parRIntLitBack pe of
        Refl ->
            PostponeResult
                (Is (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def)))
                RSLitCase
                ( parRSubst
                    Zero
                    (RLit l)
                    (RLit l)
                    (branchAt (findLit l keys) arms def)
                    (branchAt (findLit l keys) arms' def')
                    PRLit
                    (parRBranchAt (findLit l keys) arms arms' def def' parms pdef)
                )

-- | Postpone one internal parallel step after one 'RStep', yielding @RStepsTo ; ParRInt@.
postponeIntStep ::
    foreach (a :: RTerm) (b :: RTerm) (c :: RTerm) ->
    ParRInt a b ->
    RStep b c ->
    ParRFactor a c
postponeIntStep a b c pint st = case postponeInt a b c pint st of
    PostponeResult (Is m1) st1 pm1 -> case factorParR m1 c pm1 of
        ParRFactor m2 steps2 pint2 -> ParRFactor m2 (StarStep st1 steps2) pint2

-- | Postpone one internal parallel step after a sequence of call-by-name 'RStepsTo'.
postponeIntSteps ::
    foreach (a :: RTerm) (b :: RTerm) (c :: RTerm) ->
    ParRInt a b ->
    RStepsTo b c ->
    ParRFactor a c
postponeIntSteps a _ _ pint StarRefl = ParRFactor (Is a) StarRefl pint
postponeIntSteps a b c pint (StarStep st rest) = case rStepTarget b st of
    Is b1 -> case postponeIntStep a b b1 pint st of
        ParRFactor (Is a1) steps1 pint1 -> case postponeIntSteps a1 b1 c pint1 rest of
            ParRFactor m steps2 pint2 -> ParRFactor m (starTrans steps1 steps2) pint2

-- | Pull a sequence of call-by-name 'RStepsTo' before a single 'ParR' step.
pullParRSteps ::
    foreach (a :: RTerm) (b :: RTerm) (c :: RTerm) ->
    ParR a b ->
    RStepsTo b c ->
    ParRFactor a c
pullParRSteps a b c p steps = case factorParR a b p of
    ParRFactor (Is a1) steps1 pint1 -> case postponeIntSteps a1 b c pint1 steps of
        ParRFactor m steps2 pint2 -> ParRFactor m (starTrans steps1 steps2) pint2

-- | Result of standardizing a multi-step parallel reduction @Star ParR a c@.
data StandardizeResult (a :: RTerm) (c :: RTerm) where
    StandardizeResult :: Is m -> RStepsTo a m -> Star ParRInt m c -> StandardizeResult a c

-- | Standardization theorem: every @Star ParR a c@ factors as @RStepsTo a m@ followed by @Star ParRInt m c@.
standardize :: foreach (a :: RTerm) (c :: RTerm) -> ParRStar a c -> StandardizeResult a c
standardize a _ StarRefl = StandardizeResult (Is a) StarRefl StarRefl
standardize a c (StarStep p rest) = case parRTarget a p of
    Is b -> case standardize b c rest of
        StandardizeResult (Is m1) rsteps ints -> case pullParRSteps a b m1 p rsteps of
            ParRFactor m rsteps' pint -> StandardizeResult m rsteps' (StarStep pint ints)

-- | Result of standardizing a parallel reduction that reaches a runtime value.
data StandardizeValueResult (a :: RTerm) (v :: RTerm) where
    StandardizeValueResult ::
        Is v' ->
        RStepsTo a v' ->
        RValue v' ->
        Star ParRInt v' v ->
        SameHead v v' ->
        StandardizeValueResult a v

-- | Standardization to values: if @Star ParR a v@ and @RValue v@, then @a@ reduces under 'RStep' to a head-matching value.
standardizeValue ::
    foreach (a :: RTerm) (v :: RTerm) ->
    ParRStar a v ->
    RValue v ->
    StandardizeValueResult a v
standardizeValue a v steps rv = case standardize a v steps of
    StandardizeResult (Is v') rsteps ints ->
        let rv' = starParRIntValueBack ints rv
            sh = starParRIntSameHeadBack ints (rValueSameHeadRefl rv)
         in StandardizeValueResult (Is v') rsteps rv' ints sh

-- | Soundness certificate linking a call-by-need trace directly to call-by-name 'RStepsTo'.
data NeedSoundRStepResult (e :: RTerm) (ans :: RTerm) where
    NeedSoundRStepResult ::
        Is v ->
        RStepsTo e v ->
        RValue v ->
        Star ParRInt v (flatten ans) ->
        SameHead ans v ->
        NeedSoundRStepResult e ans

-- | Full call-by-need soundness to 'RStep' from @flatten e@.
needSoundRStepFlatten ::
    foreach (e :: RTerm) (ans :: RTerm) ->
    NeedStepsTo e ans ->
    Answer ans ->
    NeedSoundRStepResult (flatten e) ans
needSoundRStepFlatten e ans steps isAns =
    case standardizeValue (flatten e) (flatten ans) (needSoundStar e ans steps) (flattenAnswer ans isAns) of
        StandardizeValueResult (Is v) rsteps rv ints _ ->
            NeedSoundRStepResult (Is v) rsteps rv ints (starParRIntSameHeadBack ints (answerSameHead ans isAns))

-- | Full call-by-need soundness to 'RStep' directly from @e@.
needSoundRStep ::
    foreach (e :: RTerm) (ans :: RTerm) ->
    NeedStepsTo e ans ->
    Answer ans ->
    NeedSoundRStepResult e ans
needSoundRStep e ans steps isAns =
    let parSteps = starTrans (starSingle (toFlatten e)) (needSoundStar e ans steps)
     in case standardizeValue e (flatten ans) parSteps (flattenAnswer ans isAns) of
            StandardizeValueResult (Is v) rsteps rv ints _ ->
                NeedSoundRStepResult (Is v) rsteps rv ints (starParRIntSameHeadBack ints (answerSameHead ans isAns))
