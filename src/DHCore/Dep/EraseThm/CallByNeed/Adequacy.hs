{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Full call-by-need adequacy (soundness and completeness) between
call-by-need 'NeedStep' and call-by-name 'RStep' on erased runtime terms
('RTerm').

Combines:

  * Takahashi confluence of 'ParR' ("DHCore.Dep.EraseThm.CallByNeed.Confluence"),
  * Call-by-name standardization and full call-by-need soundness to 'RStep'
    ("DHCore.Dep.EraseThm.CallByNeed.Standardize"), and
  * Converse termination transfer ('needComplete', 'needCompleteDirect') via
    0-or-1-step semi-commutation of 'RStep' with 'ParR' ('rStepParRSemiComm',
    'parRPreservesRStepsN'), administrative weight decrease ('adminWeight'),
    and lexicographic bounded induction ('needCompleteBound').
-}
module DHCore.Dep.EraseThm.CallByNeed.Adequacy (
    -- * Re-exported confluence and standardization theorems
    ParRStar,
    ParRJoin,
    devR (..),
    devRs (..),
    parRTriangle,
    parRConfluent,
    parRJoinTrans,
    ParRInt (..),
    ParRIntFields (..),
    StandardizeResult (..),
    standardize,
    StandardizeValueResult (..),
    standardizeValue,
    NeedSoundRStepResult (..),
    needSoundRStepFlatten,
    needSoundRStep,

    -- * Length-indexed call-by-name reduction and ParR semi-commutation
    RStepsN (..),
    SomeRStepsN (..),
    toRStepsN,
    rStepSubst,
    RStepParR (..),
    rStepParRSemiComm,
    ParRStepsResult (..),
    parRPreservesRStepsN,

    -- * Call-by-need step classification and converse termination transfer
    NeedStepClass (..),
    classifyNeedStep,
    NeedCompleteResult (..),
    needComplete,
    needCompleteDirect,

    -- * Combined two-way call-by-need adequacy
    NeedAdequateFlatten (..),
    needAdequateFlatten,
    NeedAdequate (..),
    needAdequate,
) where

import DHCore.Dep.EraseThm.CallByNeed (
    Answer (..),
    LiftField (..),
    NeedCanStep (..),
    NeedCtx (..),
    NeedCtxReady (..),
    NeedField (..),
    NeedFieldReady (..),
    NeedStep (..),
    NeedStepsTo,
    NeedValProgress (..),
    ParR (..),
    ParRs (..),
    SameHead (..),
    answerSameHead,
    ctxDepth (..),
    derefCtxAt,
    fillNeedCtx (..),
    fillNeedField (..),
    flatten (..),
    flattenApplyOrd,
    flattenBranchAt,
    flattenFieldsReady,
    flattenList (..),
    flattenShift,
    flattenShiftList,
    flattenSubst,
    liftFieldFlatten,
    lookupAlt,
    lookupFlatten,
    lookupSubst,
    needProgress,
    needProgressValue,
    needSoundPar,
    parRRefl,
    parRSubst,
    parRTarget,
    parRsRefl,
    parRsShift,
    parRsTarget,
    plusAssoc,
    plusSuccR,
    plusZeroR,
    shiftN (..),
    substApplyOrd,
    substBranchAt,
    substFieldsReady,
    substShiftRTerm,
    toFlatten,
 )
import DHCore.Dep.EraseThm.CallByNeed.Admin (
    adminWeight (..),
    adminWeightFields (..),
    adminWeightPrim (..),
    applyTelAt (..),
    applyTelAtList (..),
 )
import DHCore.Dep.EraseThm.CallByNeed.Confluence (
    LookupParR (..),
    ParRJoin,
    ParRStar,
    devR (..),
    devRs (..),
    lookupParRs,
    parRApplyOrd,
    parRBranchAt,
    parRConfluent,
    parRJoinTrans,
    parRTriangle,
    parRValue,
    parRsFieldsReady,
    sameHeadParRBack,
 )
import DHCore.Dep.EraseThm.CallByNeed.Standardize (
    NeedSoundRStepResult (..),
    NotLit (..),
    ParRInt (..),
    ParRIntFields (..),
    StandardizeResult (..),
    StandardizeValueResult (..),
    needSoundRStep,
    needSoundRStepFlatten,
    rStepTarget,
    standardize,
    standardizeValue,
 )
import DHCore.Dep.EraseThm.Runtime (
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
 )
import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerms, substSubstRTerm)
import DHCore.Dep.EraseThm.Step (
    RStep (..),
    RStepsTo,
    RValue (..),
    doubleNat (..),
    rApplyOrd (..),
    rStepUnique,
    rValueNoStep,
 )
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.Prim (PrimLit (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Is (..), Lookup (..), lookupUnique)
import DHCore.Dep.StrictFields (
    ErasedSlot (..),
    FieldStep (..),
    FieldsReady (..),
    LazySlot (..),
 )
import DHCore.Dep.Syntax (SlotTag (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (
    LE (..),
    LTNat,
    addLeL,
    addLeR,
    addLtL,
    addLtR,
    leRefl,
    leSuccR,
    leToLtSucc,
    leTrans,
    ltLeTrans,
    ltSuccToLe,
    ltZeroSucc,
 )
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Converse termination transfer via semi-commutation and adminWeight]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To prove call-by-need completeness (@RStepsTo (flatten e) v -> NeedStepsTo e b@
for some @Answer b@ with @SameHead b v@) structurally inside GHC's totality
checker, we avoid higher-order logical relations and use a first-order
lexicographic measure @(n, adminWeight e)@ where @n@ bounds the call-by-name
evaluation length @RStepsN n (flatten e) v@:

  1. Semi-commutation ('rStepParRSemiComm'): if @RStep a a2@ and @ParR a a'@,
     then either @ParR a2 a'@ in zero steps (the redex was already contracted)
     or @RStep a' a2'@ and @ParR a2 a2'@ in one step. Consequently, parallel
     reduction never increases call-by-name evaluation length
     ('parRPreservesRStepsN').
  2. Step classification ('classifyNeedStep'): every 'NeedStep a b' is either
     * administrative ('NSAdmin'): @flatten b :~: flatten a@ and
       @adminWeight b < adminWeight a@ (holds for 'NDeref' and all eight
       'NLift*' rules, preserved by congruences and 'NForce'), or
     * productive ('NSProd'): @RStep (flatten a) m@ followed by
       @ParR m (flatten b)@ (holds for 'NBeta', 'NFix', 'NUnbox', 'NCoBeta',
       'NCase', 'NCaseR', 'NCaseLit', and preserved by congruences, 'NLetBody',
       and 'NForce' via 'forceCtxStep').
  3. Bounded lexicographic induction ('needCompleteBound'):
     * At @n = 0@ (@RValue (flatten e)@), 'needProgressValue' either returns
       an 'Answer' or takes an 'NSAdmin' step (a productive step is ruled out
       by 'rValueNoStep'), strictly decreasing @adminWeight@.
     * At @n = Succ n0@, 'needProgress' takes a step: an 'NSAdmin' step keeps
       @n@ fixed and decreases @adminWeight@, while an 'NSProd' step matches
       the unique head 'RStep' ('rStepUnique') and uses 'parRPreservesRStepsN'
       to strictly decrease the step bound from @Succ n0@ to @n' <= n0@.
-}

--------------------------------------------------------------------------------
-- Part 1: Length-indexed RStep, substitution, and ParR semi-commutation
--------------------------------------------------------------------------------

-- | Length-indexed call-by-name reduction sequence on 'RTerm'.
type RStepsN :: Nat -> RTerm -> RTerm -> Type
data RStepsN n a b where
    RNRefl :: RStepsN Zero a a
    RNStep :: RStep a b -> RStepsN n b c -> RStepsN (Succ n) a c

-- | Existential length witness for a call-by-name reduction sequence.
data SomeRStepsN (a :: RTerm) (b :: RTerm) where
    SomeRStepsN :: Is n -> RStepsN n a b -> SomeRStepsN a b

-- | Measure the exact length of a call-by-name 'RStepsTo' trace.
toRStepsN :: foreach (a :: RTerm) (b :: RTerm) -> RStepsTo a b -> SomeRStepsN a b
toRStepsN _ _ StarRefl = SomeRStepsN (Is Zero) RNRefl
toRStepsN a b (StarStep st rest) = case rStepTarget a st of
    Is mid -> case toRStepsN mid b rest of
        SomeRStepsN (Is n) restN -> SomeRStepsN (Is (Succ n)) (RNStep st restN)

-- | Substitution preserves strict constructor field steps.
fieldStepSubst ::
    foreach (c :: Nat) (s :: RTerm) (ord :: List SlotTag) (es :: List RTerm) (fs :: List RTerm) ->
    FieldStep RLit RStep ord es fs ->
    FieldStep RLit RStep ord (substRTerms c s es) (substRTerms c s fs)
fieldStepSubst c s ord es fs fstep = case fstep of
    FieldHere st -> case es of
        x : _ -> case fs of
            y : _ -> FieldHere (rStepSubst c s x y st)
    FieldPastPrim rest -> case ord of
        _ : ord' -> case es of
            RLit _ : xs -> case fs of
                _ : ys -> FieldPastPrim (fieldStepSubst c s ord' xs ys rest)
    FieldPastLazy t rest -> case ord of
        _ : ord' -> case es of
            _ : xs -> case fs of
                _ : ys -> FieldPastLazy t (fieldStepSubst c s ord' xs ys rest)
    FieldPastErased t rest -> case ord of
        _ : ord' -> FieldPastErased t (fieldStepSubst c s ord' es fs rest)

-- | Substitution preserves single-step call-by-name 'RStep'.
rStepSubst ::
    foreach (c :: Nat) (s :: RTerm) (a :: RTerm) (b :: RTerm) ->
    RStep a b ->
    RStep (substRTerm c s a) (substRTerm c s b)
rStepSubst c s a b st = case st of
    RSConField fstep -> case a of
        RCon _ _ ord es -> case b of
            RCon _ _ _ fs -> RSConField (fieldStepSubst c s ord es fs fstep)
    RSBeta -> case a of
        RApp (RLam body) arg -> case substSubstRTerm Zero c LEZero s arg body of
            Refl -> RSBeta
    RSUnbox -> case a of
        RUnbox (RBox body) -> case substSubstRTerm Zero c LEZero s RAbsurd body of
            Refl -> RSUnbox
    RSCoBeta -> case a of
        RCoApp (RCoLam body) -> case substSubstRTerm Zero c LEZero s RAbsurd body of
            Refl -> RSCoBeta
    RSAppL stF -> case a of
        RApp f _ -> case b of
            RApp f' _ -> RSAppL (rStepSubst c s f f' stF)
    RSUnboxCong stE -> case a of
        RUnbox e -> case b of
            RUnbox e' -> RSUnboxCong (rStepSubst c s e e' stE)
    RSCoAppCong stE -> case a of
        RCoApp e -> case b of
            RCoApp e' -> RSCoAppCong (rStepSubst c s e e' stE)
    RSIntAddLeft st -> case a of
        RIntAdd _ l _ -> case b of
            RIntAdd _ l' _ -> RSIntAddLeft (rStepSubst c s l l' st)
    RSIntAddRight st -> case a of
        RIntAdd _ _ r -> case b of
            RIntAdd _ _ r' -> RSIntAddRight (rStepSubst c s r r' st)
    RSIntAddValues -> case a of
        RIntAdd _ (RLit (LInt _)) (RLit (LInt _)) -> RSIntAddValues
    RSCaseLitScrut stE -> case a of
        RCaseLit e _ _ _ -> case b of
            RCaseLit e' _ _ _ -> RSCaseLitScrut (rStepSubst c s e e' stE)
    RSLitCase -> case a of
        RCaseLit (RLit l) keys arms def ->
            case substSubstRTerm Zero c LEZero s (RLit l) (branchAt (findLit l keys) arms def) of
                Refl -> case substBranchAt (Succ c) (shiftRTerm Zero s) (findLit l keys) arms def of
                    Refl -> RSLitCase
    RSCaseScrut stE -> case a of
        RCase e _ -> case b of
            RCase e' _ -> RSCaseScrut (rStepSubst c s e e' stE)
    RSCase ready hit -> case a of
        RCase (RCon _ _ ord es) alts -> case lookupAlt alts hit of
            Is alt -> case substApplyOrd c s ord alt es of
                Refl -> RSCase (substFieldsReady c s ord es ready) (lookupSubst c s alts hit)
    RSCaseRScrut stE -> case a of
        RCaseR e _ -> case b of
            RCaseR e' _ -> RSCaseRScrut (rStepSubst c s e e' stE)
    RSCaseR ready hit -> case a of
        RCaseR (RCon _ _ ord es) alts -> case lookupAlt alts hit of
            Is alt -> case substApplyOrd c s ord alt es of
                Refl -> RSCaseR (substFieldsReady c s ord es ready) (lookupSubst c s alts hit)
    RSLet -> case a of
        RLet e body -> case substSubstRTerm Zero c LEZero s e body of
            Refl -> RSLet
    RSFix -> case a of
        RFix body -> case substSubstRTerm Zero c LEZero s (RFix body) body of
            Refl -> RSFix

-- | Result of 0-or-1-step semi-commutation of 'RStep' with 'ParR'.
data RStepParR (a' :: RTerm) (a2 :: RTerm) where
    RSPRZero :: ParR a2 a' -> RStepParR a' a2
    RSPROne :: Is a2' -> RStep a' a2' -> ParR a2 a2' -> RStepParR a' a2

data FieldStepParR (ord :: List SlotTag) (es' :: List RTerm) (fs :: List RTerm) where
    FSPRZero :: ParRs fs es' -> FieldStepParR ord es' fs
    FSPROne :: Is fs' -> FieldStep RLit RStep ord es' fs' -> ParRs fs fs' -> FieldStepParR ord es' fs

fieldStepParRSemiComm ::
    foreach (ord :: List SlotTag) (es :: List RTerm) (fs :: List RTerm) (es' :: List RTerm) ->
    FieldStep RLit RStep ord es fs ->
    ParRs es es' ->
    FieldStepParR ord es' fs
fieldStepParRSemiComm ord es fs es' fstep pes = case fstep of
    FieldHere st -> case pes of
        PRsCons px pxs -> case es of
            x : _ -> case fs of
                x2 : _ -> case es' of
                    x' : xs' -> case rStepParRSemiComm x x2 x' st px of
                        RSPRZero p2 -> FSPRZero (PRsCons p2 pxs)
                        RSPROne (Is x2') st' p2' -> FSPROne (Is (x2' : xs')) (FieldHere st') (PRsCons p2' pxs)
    FieldPastPrim rest -> case pes of
        PRsCons px pxs -> case px of
            PRLit -> case ord of
                _ : ord' -> case es of
                    RLit l : xs -> case fs of
                        _ : ys -> case es' of
                            _ : xs' -> case fieldStepParRSemiComm ord' xs ys xs' rest pxs of
                                FSPRZero p2s -> FSPRZero (PRsCons PRLit p2s)
                                FSPROne (Is ys') fstep' p2s' -> FSPROne (Is (RLit l : ys')) (FieldPastPrim fstep') (PRsCons PRLit p2s')
    FieldPastLazy t rest -> case pes of
        PRsCons px pxs -> case ord of
            _ : ord' -> case es of
                _ : xs -> case fs of
                    _ : ys -> case es' of
                        x' : xs' -> case fieldStepParRSemiComm ord' xs ys xs' rest pxs of
                            FSPRZero p2s -> FSPRZero (PRsCons px p2s)
                            FSPROne (Is ys') fstep' p2s' -> FSPROne (Is (x' : ys')) (FieldPastLazy t fstep') (PRsCons px p2s')
    FieldPastErased t rest -> case ord of
        _ : ord' -> case fieldStepParRSemiComm ord' es fs es' rest pes of
            FSPRZero p2s -> FSPRZero p2s
            FSPROne ys' fstep' p2s' -> FSPROne ys' (FieldPastErased t fstep') p2s'

-- | Semi-commutation: if @RStep a a2@ and @ParR a a'@, then @a'@ joins @a2@ in at most one 'RStep'.
rStepParRSemiComm ::
    foreach (a :: RTerm) (a2 :: RTerm) (a' :: RTerm) ->
    RStep a a2 ->
    ParR a a' ->
    RStepParR a' a2
rStepParRSemiComm a a2 a' st p = case st of
    RSConField fstep -> case p of
        PRCon pes -> case a of
            RCon d i ord es -> case a2 of
                RCon _ _ _ fs -> case a' of
                    RCon _ _ _ es' -> case fieldStepParRSemiComm ord es fs es' fstep pes of
                        FSPRZero p2s -> RSPRZero (PRCon p2s)
                        FSPROne (Is fs') fstep' p2s' -> RSPROne (Is (RCon d i ord fs')) (RSConField fstep') (PRCon p2s')
    RSBeta -> case a of
        RApp (RLam b) e -> case p of
            PRApp pf pe -> case pf of
                PRLam pb -> case a' of
                    RApp (RLam b') e' ->
                        RSPROne (Is (substRTerm Zero e' b')) RSBeta (parRSubst Zero e e' b b' pe pb)
            PRBeta pb pe -> case parRTarget b pb of
                Is b' -> case parRTarget e pe of
                    Is e' -> RSPRZero (parRSubst Zero e e' b b' pe pb)
    RSUnbox -> case a of
        RUnbox (RBox b) -> case p of
            PRUnbox pe -> case pe of
                PRBox pb -> case a' of
                    RUnbox (RBox b') ->
                        RSPROne (Is (substRTerm Zero RAbsurd b')) RSUnbox (parRSubst Zero RAbsurd RAbsurd b b' PRAbsurd pb)
            PRUnboxRed pb -> case parRTarget b pb of
                Is b' -> RSPRZero (parRSubst Zero RAbsurd RAbsurd b b' PRAbsurd pb)
    RSCoBeta -> case a of
        RCoApp (RCoLam b) -> case p of
            PRCoApp pe -> case pe of
                PRCoLam pb -> case a' of
                    RCoApp (RCoLam b') ->
                        RSPROne (Is (substRTerm Zero RAbsurd b')) RSCoBeta (parRSubst Zero RAbsurd RAbsurd b b' PRAbsurd pb)
            PRCoBeta pb -> case parRTarget b pb of
                Is b' -> RSPRZero (parRSubst Zero RAbsurd RAbsurd b b' PRAbsurd pb)
    RSAppL stF -> case p of
        PRApp pf pa -> case a of
            RApp f _ -> case a2 of
                RApp f2 _ -> case a' of
                    RApp f' e' -> case rStepParRSemiComm f f2 f' stF pf of
                        RSPRZero p2 -> RSPRZero (PRApp p2 pa)
                        RSPROne (Is f2') st' p2' -> RSPROne (Is (RApp f2' e')) (RSAppL st') (PRApp p2' pa)
        PRBeta _ _ -> case rValueNoStep RVLam stF of {}
    RSUnboxCong stE -> case p of
        PRUnbox pe -> case a of
            RUnbox e -> case a2 of
                RUnbox e2 -> case a' of
                    RUnbox e' -> case rStepParRSemiComm e e2 e' stE pe of
                        RSPRZero p2 -> RSPRZero (PRUnbox p2)
                        RSPROne (Is e2') st' p2' -> RSPROne (Is (RUnbox e2')) (RSUnboxCong st') (PRUnbox p2')
        PRUnboxRed _ -> case rValueNoStep RVBox stE of {}
    RSCoAppCong stE -> case p of
        PRCoApp pe -> case a of
            RCoApp e -> case a2 of
                RCoApp e2 -> case a' of
                    RCoApp e' -> case rStepParRSemiComm e e2 e' stE pe of
                        RSPRZero p2 -> RSPRZero (PRCoApp p2)
                        RSPROne (Is e2') st' p2' -> RSPROne (Is (RCoApp e2')) (RSCoAppCong st') (PRCoApp p2')
        PRCoBeta _ -> case rValueNoStep RVCoLam stE of {}
    RSIntAddLeft st -> case p of
        PRIntAdd pl pr -> case a of
            RIntAdd _ l _ -> case a2 of
                RIntAdd _ l2 _ -> case a' of
                    RIntAdd w l' r' -> case rStepParRSemiComm l l2 l' st pl of
                        RSPRZero pl2 -> RSPRZero (PRIntAdd pl2 pr)
                        RSPROne (Is l2') st' pl2' -> RSPROne (Is (RIntAdd w l2' r')) (RSIntAddLeft st') (PRIntAdd pl2' pr)
        PRIntAddValues -> case rValueNoStep RVLit st of {}
    RSIntAddRight st -> case p of
        PRIntAdd PRLit pr -> case a of
            RIntAdd _ _ r -> case a2 of
                RIntAdd _ _ r2 -> case a' of
                    RIntAdd w x r' -> case rStepParRSemiComm r r2 r' st pr of
                        RSPRZero pr2 -> RSPRZero (PRIntAdd PRLit pr2)
                        RSPROne (Is r2') st' pr2' -> RSPROne (Is (RIntAdd w x r2')) (RSIntAddRight st') (PRIntAdd PRLit pr2')
        PRIntAddValues -> case rValueNoStep RVLit st of {}
    RSIntAddValues -> case p of
        PRIntAdd PRLit PRLit -> case a of
            RIntAdd w (RLit (LInt x)) (RLit (LInt y)) -> RSPROne (Is (RLit (LInt (addMachineInt w x y)))) RSIntAddValues PRLit
        PRIntAddValues -> RSPRZero PRLit
    RSCaseLitScrut stE -> case p of
        PRCaseLit pe parms pdef -> case a of
            RCaseLit e _ _ _ -> case a2 of
                RCaseLit e2 _ _ _ -> case a' of
                    RCaseLit e' keys arms' def' -> case rStepParRSemiComm e e2 e' stE pe of
                        RSPRZero p2 -> RSPRZero (PRCaseLit p2 parms pdef)
                        RSPROne (Is e2') st' p2' -> RSPROne (Is (RCaseLit e2' keys arms' def')) (RSCaseLitScrut st') (PRCaseLit p2' parms pdef)
        PRCaseLitRed _ -> case rValueNoStep RVLit stE of {}
    RSLitCase -> case a of
        RCaseLit (RLit l) keys arms def -> case p of
            PRCaseLit pe parms pdef -> case pe of
                PRLit -> case a' of
                    RCaseLit (RLit _) _ arms' def' ->
                        RSPROne
                            (Is (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms' def')))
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
            PRCaseLitRed parm -> case parRTarget (branchAt (findLit l keys) arms def) parm of
                Is arm' ->
                    RSPRZero
                        (parRSubst Zero (RLit l) (RLit l) (branchAt (findLit l keys) arms def) arm' PRLit parm)
    RSCaseScrut stE -> case p of
        PRCase pe palts -> case a of
            RCase e _ -> case a2 of
                RCase e2 _ -> case a' of
                    RCase e' alts' -> case rStepParRSemiComm e e2 e' stE pe of
                        RSPRZero p2 -> RSPRZero (PRCase p2 palts)
                        RSPROne (Is e2') st' p2' -> RSPROne (Is (RCase e2' alts')) (RSCaseScrut st') (PRCase p2' palts)
        PRCaseRed ready _ _ _ -> case rValueNoStep (RVCon ready) stE of {}
    RSCase ready hit -> case a of
        RCase (RCon _ _ ord es) alts -> case p of
            PRCase pe palts -> case pe of
                PRCon pes -> case a' of
                    RCase (RCon _ _ _ es') alts' -> case lookupAlt alts hit of
                        Is alt -> case lookupParRs alts alts' palts hit of
                            LookupParR (Is alt') hit' palt ->
                                RSPROne
                                    (Is (rApplyOrd ord alt' es'))
                                    (RSCase (parRsFieldsReady ord es es' ready pes) hit')
                                    (parRApplyOrd ord alt alt' es es' palt pes)
            PRCaseRed _ pes hit2 palt -> case lookupUnique hit hit2 of
                Refl -> case lookupAlt alts hit of
                    Is alt -> case parRTarget alt palt of
                        Is alt' -> case parRsTarget es pes of
                            Is es' -> RSPRZero (parRApplyOrd ord alt alt' es es' palt pes)
    RSCaseRScrut stE -> case p of
        PRCaseR pe palts -> case a of
            RCaseR e _ -> case a2 of
                RCaseR e2 _ -> case a' of
                    RCaseR e' alts' -> case rStepParRSemiComm e e2 e' stE pe of
                        RSPRZero p2 -> RSPRZero (PRCaseR p2 palts)
                        RSPROne (Is e2') st' p2' -> RSPROne (Is (RCaseR e2' alts')) (RSCaseRScrut st') (PRCaseR p2' palts)
        PRCaseRRed ready _ _ _ -> case rValueNoStep (RVCon ready) stE of {}
    RSCaseR ready hit -> case a of
        RCaseR (RCon _ _ ord es) alts -> case p of
            PRCaseR pe palts -> case pe of
                PRCon pes -> case a' of
                    RCaseR (RCon _ _ _ es') alts' -> case lookupAlt alts hit of
                        Is alt -> case lookupParRs alts alts' palts hit of
                            LookupParR (Is alt') hit' palt ->
                                RSPROne
                                    (Is (RCoApp (rApplyOrd ord alt' es')))
                                    (RSCaseR (parRsFieldsReady ord es es' ready pes) hit')
                                    (PRCoApp (parRApplyOrd ord alt alt' es es' palt pes))
            PRCaseRRed _ pes hit2 palt -> case lookupUnique hit hit2 of
                Refl -> case lookupAlt alts hit of
                    Is alt -> case parRTarget alt palt of
                        Is alt' -> case parRsTarget es pes of
                            Is es' -> RSPRZero (PRCoApp (parRApplyOrd ord alt alt' es es' palt pes))
    RSLet -> case a of
        RLet e b -> case p of
            PRLet pe pb -> case a' of
                RLet e' b' -> RSPROne (Is (substRTerm Zero e' b')) RSLet (parRSubst Zero e e' b b' pe pb)
            PRLetRed pe pb -> case parRTarget e pe of
                Is e' -> case parRTarget b pb of
                    Is b' -> RSPRZero (parRSubst Zero e e' b b' pe pb)
    RSFix -> case a of
        RFix e -> case p of
            PRFix pe -> case a' of
                RFix e' -> RSPROne (Is (substRTerm Zero (RFix e') e')) RSFix (parRSubst Zero (RFix e) (RFix e') e e' (PRFix pe) pe)
            PRFixRed pe -> case parRTarget e pe of
                Is e' -> RSPRZero (parRSubst Zero (RFix e) (RFix e') e e' (PRFix pe) pe)

-- | Result of transporting a bounded call-by-name evaluation across a 'ParR' step.
data ParRStepsResult (n :: Nat) (a' :: RTerm) (v :: RTerm) where
    ParRStepsResult ::
        Is n' ->
        Is v' ->
        LE n' n ->
        RStepsN n' a' v' ->
        RValue v' ->
        ParR v v' ->
        ParRStepsResult n a' v

-- | Parallel reduction never increases call-by-name evaluation length to a value.
parRPreservesRStepsN ::
    foreach (n :: Nat) (a :: RTerm) (a' :: RTerm) (v :: RTerm) ->
    RStepsN n a v ->
    RValue v ->
    ParR a a' ->
    ParRStepsResult n a' v
parRPreservesRStepsN Zero a a' _ RNRefl rv p =
    ParRStepsResult (Is Zero) (Is a') LEZero RNRefl (parRValue a a' rv p) p
parRPreservesRStepsN (Succ n0) a a' v (RNStep st rest) rv p =
    case rStepTarget a st of
        Is a2 -> case rStepParRSemiComm a a2 a' st p of
            RSPRZero p2 -> case parRPreservesRStepsN n0 a2 a' v rest rv p2 of
                ParRStepsResult n' v' le' steps' rv' pv ->
                    ParRStepsResult n' v' (leSuccR le') steps' rv' pv
            RSPROne (Is a2') st' p2' -> case parRPreservesRStepsN n0 a2 a2' v rest rv p2' of
                ParRStepsResult (Is n') v' le' steps' rv' pv ->
                    ParRStepsResult (Is (Succ n')) v' (LESucc le') (RNStep st' steps') rv' pv

--------------------------------------------------------------------------------
-- Part 2: Administrative weight decrease lemmas
--------------------------------------------------------------------------------

doublePlus :: foreach (a :: Nat) (b :: Nat) -> doubleNat (plus a b) :~: plus (doubleNat a) (doubleNat b)
doublePlus Zero _ = Refl
doublePlus (Succ a) b = case doublePlus a b of Refl -> Refl

doubleLt :: forall {a :: Nat} {b :: Nat}. LTNat a b -> LTNat (doubleNat a) (doubleNat b)
doubleLt (LESucc LEZero) = LESucc LEZero
doubleLt (LESucc sub@(LESucc _)) = LESucc (LESucc (doubleLt sub))

leDouble :: foreach (n :: Nat) -> LE n (doubleNat n)
leDouble Zero = LEZero
leDouble (Succ n) = LESucc (leSuccR (leDouble n))

liftFrameLt ::
    foreach (e :: Nat) (f :: Nat) ->
    LTNat (Succ (plus (doubleNat e) (Succ (doubleNat f)))) (Succ (doubleNat (Succ (plus (doubleNat e) f))))
liftFrameLt e f =
    case plusSuccR (doubleNat e) (doubleNat f) of
        Refl -> case doublePlus (doubleNat e) f of
            Refl ->
                LESucc
                    ( LESucc
                        ( leToLtSucc
                            (addLeR (doubleNat (doubleNat e)) (leDouble (doubleNat e)) (doubleNat f))
                        )
                    )

liftLetLt ::
    foreach (a :: Nat) (b :: Nat) (c :: Nat) ->
    LTNat
        (Succ (plus (doubleNat a) (Succ (plus (doubleNat b) c))))
        (Succ (plus (doubleNat (Succ (plus (doubleNat a) b))) c))
liftLetLt a b c =
    case plusSuccR (doubleNat a) (plus (doubleNat b) c) of
        Refl -> case plusAssoc (doubleNat a) (doubleNat b) c of
            Refl -> case doublePlus (doubleNat a) b of
                Refl ->
                    let le1 = addLeR (doubleNat (doubleNat a)) (leDouble (doubleNat a)) (doubleNat b)
                        le2 = addLeR (plus (doubleNat (doubleNat a)) (doubleNat b)) le1 c
                     in LESucc (LESucc (leToLtSucc le2))

adminWeightShift :: foreach (c :: Nat) (e :: RTerm) -> adminWeight (shiftRTerm c e) :~: adminWeight e
adminWeightShift _ (RVar _) = Refl
adminWeightShift _ (RLam _) = Refl
adminWeightShift c (RIntAdd _ a b) = case adminWeightShift c a of
    Refl -> case adminWeightShift c b of Refl -> Refl
adminWeightShift c (RApp f _) = case adminWeightShift c f of Refl -> Refl
adminWeightShift _ (RBox _) = Refl
adminWeightShift c (RUnbox e) = case adminWeightShift c e of Refl -> Refl
adminWeightShift _ (RCoLam _) = Refl
adminWeightShift c (RCoApp e) = case adminWeightShift c e of Refl -> Refl
adminWeightShift c (RCon _ _ ord es) = adminWeightFieldsShift c ord es
adminWeightShift c (RCase e _) = case adminWeightShift c e of Refl -> Refl
adminWeightShift c (RCaseR e _) = case adminWeightShift c e of Refl -> Refl
adminWeightShift c (RLet r b) = case adminWeightShift c r of
    Refl -> case adminWeightShift (Succ c) b of Refl -> Refl
adminWeightShift _ (RFix _) = Refl
adminWeightShift c (RCaseLit e _ _ _) = case adminWeightShift c e of Refl -> Refl
adminWeightShift _ (RLit _) = Refl
adminWeightShift _ RAbsurd = Refl

adminWeightPrimShift :: foreach (c :: Nat) (e :: RTerm) -> adminWeightPrim (shiftRTerm c e) :~: adminWeightPrim e
adminWeightPrimShift _ (RVar _) = Refl
adminWeightPrimShift _ (RLam _) = Refl
adminWeightPrimShift c (RIntAdd _ a b) = case adminWeightShift c a of
    Refl -> case adminWeightShift c b of Refl -> Refl
adminWeightPrimShift c (RApp f _) = case adminWeightShift c f of Refl -> Refl
adminWeightPrimShift _ (RBox _) = Refl
adminWeightPrimShift c (RUnbox e) = case adminWeightShift c e of Refl -> Refl
adminWeightPrimShift _ (RCoLam _) = Refl
adminWeightPrimShift c (RCoApp e) = case adminWeightShift c e of Refl -> Refl
adminWeightPrimShift c (RCon _ _ ord es) = case adminWeightFieldsShift c ord es of Refl -> Refl
adminWeightPrimShift c (RCase e _) = case adminWeightShift c e of Refl -> Refl
adminWeightPrimShift c (RCaseR e _) = case adminWeightShift c e of Refl -> Refl
adminWeightPrimShift c (RLet r b) = case adminWeightShift c r of
    Refl -> case adminWeightShift (Succ c) b of Refl -> Refl
adminWeightPrimShift _ (RFix _) = Refl
adminWeightPrimShift c (RCaseLit e _ _ _) = case adminWeightShift c e of Refl -> Refl
adminWeightPrimShift _ (RLit _) = Refl
adminWeightPrimShift _ RAbsurd = Refl

adminWeightFieldsShift ::
    foreach (c :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    adminWeightFields ord (shiftRTerms c es) :~: adminWeightFields ord es
adminWeightFieldsShift _ [] _ = Refl
adminWeightFieldsShift c (TagTy : ord) es = adminWeightFieldsShift c ord es
adminWeightFieldsShift c (TagTyK : ord) es = adminWeightFieldsShift c ord es
adminWeightFieldsShift c (TagTyArr : ord) es = adminWeightFieldsShift c ord es
adminWeightFieldsShift c (TagCo : ord) es = adminWeightFieldsShift c ord es
adminWeightFieldsShift _ (TagTm : _) [] = Refl
adminWeightFieldsShift c (TagTm : ord) (_ : es) = adminWeightFieldsShift c ord es
adminWeightFieldsShift _ (TagPrim : _) [] = Refl
adminWeightFieldsShift c (TagPrim : ord) (e : es) = case adminWeightPrimShift c e of
    Refl -> case adminWeightFieldsShift c ord es of Refl -> Refl

adminWeightShiftN :: foreach (k :: Nat) (e :: RTerm) -> adminWeight (shiftN k e) :~: adminWeight e
adminWeightShiftN Zero _ = Refl
adminWeightShiftN (Succ k) e = case adminWeightShift Zero (shiftN k e) of
    Refl -> adminWeightShiftN k e

adminWeightFieldsReady ::
    foreach (ord :: List SlotTag) (es :: List RTerm) ->
    FieldsReady RLit ord es ->
    adminWeightFields ord es :~: Zero
adminWeightFieldsReady [] _ ReadyEnd = Refl
adminWeightFieldsReady (_ : ord) es (ReadyErased EraseTy rest) = adminWeightFieldsReady ord es rest
adminWeightFieldsReady (_ : ord) es (ReadyErased EraseTyK rest) = adminWeightFieldsReady ord es rest
adminWeightFieldsReady (_ : ord) es (ReadyErased EraseTyArr rest) = adminWeightFieldsReady ord es rest
adminWeightFieldsReady (_ : ord) es (ReadyErased EraseCo rest) = adminWeightFieldsReady ord es rest
adminWeightFieldsReady (_ : ord) (_ : es) (ReadyLazy LazyTm rest) = adminWeightFieldsReady ord es rest
adminWeightFieldsReady (_ : ord) (RLit _ : es) (ReadyPrim rest) = adminWeightFieldsReady ord es rest

adminWeightValue :: foreach (v :: RTerm) -> RValue v -> adminWeight v :~: Zero
adminWeightValue (RLam _) RVLam = Refl
adminWeightValue (RBox _) RVBox = Refl
adminWeightValue (RCoLam _) RVCoLam = Refl
adminWeightValue (RLit _) RVLit = Refl
adminWeightValue (RCon _ _ ord es) (RVCon ready) = adminWeightFieldsReady ord es ready

adminWeightPrimBound :: foreach (x :: RTerm) -> LE (adminWeightPrim x) (Succ (doubleNat (adminWeight x)))
adminWeightPrimBound (RLit _) = LEZero
adminWeightPrimBound (RVar x) = leRefl (Succ (doubleNat (adminWeight (RVar x))))
adminWeightPrimBound (RLam b) = leRefl (Succ (doubleNat (adminWeight (RLam b))))
adminWeightPrimBound (RIntAdd w f a) = leRefl (Succ (doubleNat (adminWeight (RIntAdd w f a))))
adminWeightPrimBound (RApp f a) = leRefl (Succ (doubleNat (adminWeight (RApp f a))))
adminWeightPrimBound (RBox b) = leRefl (Succ (doubleNat (adminWeight (RBox b))))
adminWeightPrimBound (RUnbox e) = leRefl (Succ (doubleNat (adminWeight (RUnbox e))))
adminWeightPrimBound (RCoLam b) = leRefl (Succ (doubleNat (adminWeight (RCoLam b))))
adminWeightPrimBound (RCoApp e) = leRefl (Succ (doubleNat (adminWeight (RCoApp e))))
adminWeightPrimBound (RCon d i ord es) = leRefl (Succ (doubleNat (adminWeight (RCon d i ord es))))
adminWeightPrimBound (RCase e alts) = leRefl (Succ (doubleNat (adminWeight (RCase e alts))))
adminWeightPrimBound (RCaseR e alts) = leRefl (Succ (doubleNat (adminWeight (RCaseR e alts))))
adminWeightPrimBound (RLet r b) = leRefl (Succ (doubleNat (adminWeight (RLet r b))))
adminWeightPrimBound (RFix e) = leRefl (Succ (doubleNat (adminWeight (RFix e))))
adminWeightPrimBound (RCaseLit e ks arms def) = leRefl (Succ (doubleNat (adminWeight (RCaseLit e ks arms def))))
adminWeightPrimBound RAbsurd = leRefl (Succ (doubleNat (adminWeight RAbsurd)))

adminWeightPrimLtStep ::
    foreach (x :: RTerm) ->
    LTNat (adminWeight x) n ->
    LTNat (adminWeightPrim x) (Succ (doubleNat n))
adminWeightPrimLtStep (RLit _) _ = ltZeroSucc
adminWeightPrimLtStep (RVar _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RLam _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RIntAdd _ _ _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RApp _ _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RBox _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RUnbox _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RCoLam _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RCoApp _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RCon _ _ _ _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RCase _ _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RCaseR _ _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RLet _ _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RFix _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep (RCaseLit _ _ _ _) lt = LESucc (doubleLt lt)
adminWeightPrimLtStep RAbsurd lt = LESucc (doubleLt lt)

adminWeightPrimLt ::
    foreach (x :: RTerm) (y :: RTerm) ->
    NotLit y ->
    LTNat (adminWeight x) (adminWeight y) ->
    LTNat (adminWeightPrim x) (adminWeightPrim y)
adminWeightPrimLt x _ nl lt = case nl of
    NLVar -> adminWeightPrimLtStep x lt
    NLLam -> adminWeightPrimLtStep x lt
    NLApp -> adminWeightPrimLtStep x lt
    NLBox -> adminWeightPrimLtStep x lt
    NLUnbox -> adminWeightPrimLtStep x lt
    NLCoLam -> adminWeightPrimLtStep x lt
    NLCoApp -> adminWeightPrimLtStep x lt
    NLCon -> adminWeightPrimLtStep x lt
    NLCase -> adminWeightPrimLtStep x lt
    NLCaseR -> adminWeightPrimLtStep x lt
    NLLet -> adminWeightPrimLtStep x lt
    NLFix -> adminWeightPrimLtStep x lt
    NLIntAdd -> adminWeightPrimLtStep x lt
    NLCaseLit -> adminWeightPrimLtStep x lt
    NLAbsurd -> adminWeightPrimLtStep x lt

fillNeedCtxNotLit :: foreach (q :: NeedCtx) (y :: RTerm) -> NotLit y -> NotLit (fillNeedCtx q y)
fillNeedCtxNotLit NCHole _ nly = nly
fillNeedCtxNotLit (NCApp _ _) _ _ = NLApp
fillNeedCtxNotLit (NCUnbox _) _ _ = NLUnbox
fillNeedCtxNotLit (NCCoApp _) _ _ = NLCoApp
fillNeedCtxNotLit (NCCase _ _) _ _ = NLCase
fillNeedCtxNotLit (NCCaseR _ _) _ _ = NLCaseR
fillNeedCtxNotLit (NCIntAddLeft _ _ _) _ _ = NLIntAdd
fillNeedCtxNotLit (NCIntAddRight _ _ _) _ _ = NLIntAdd
fillNeedCtxNotLit (NCCaseLit _ _ _ _) _ _ = NLCaseLit
fillNeedCtxNotLit (NCCon _ _ _ _ _) _ _ = NLCon
fillNeedCtxNotLit (NCLet _ _) _ _ = NLLet
fillNeedCtxNotLit (NCLetRhs _ _) _ _ = NLLet

adminWeightFillFieldLt ::
    foreach (ord :: List SlotTag) (nf :: NeedField) (a :: RTerm) (b :: RTerm) ->
    NeedFieldReady ord nf ->
    LTNat (adminWeightPrim a) (adminWeightPrim b) ->
    LTNat (adminWeightFields ord (fillNeedField nf a)) (adminWeightFields ord (fillNeedField nf b))
adminWeightFillFieldLt ord nf a b rnf lt = case rnf of
    NFRHere -> case ord of
        _ : ord' -> case nf of
            NFHere rest -> addLtR (adminWeightPrim b) lt (adminWeightFields ord' rest)
    NFRAfterPrim rnf' -> case ord of
        _ : ord' -> case nf of
            NFAfterPrim _ nf' -> adminWeightFillFieldLt ord' nf' a b rnf' lt
    NFRAfterLazy t rnf' -> case ord of
        _ : ord' -> case nf of
            NFAfterLazy _ nf' -> case t of
                LazyTm -> adminWeightFillFieldLt ord' nf' a b rnf' lt
    NFRAfterErased t rnf' -> case ord of
        _ : ord' -> case nf of
            NFAfterErased nf' -> case t of
                EraseTy -> adminWeightFillFieldLt ord' nf' a b rnf' lt
                EraseTyK -> adminWeightFillFieldLt ord' nf' a b rnf' lt
                EraseTyArr -> adminWeightFillFieldLt ord' nf' a b rnf' lt
                EraseCo -> adminWeightFillFieldLt ord' nf' a b rnf' lt

adminWeightFillCtxLt ::
    foreach (q :: NeedCtx) (a :: RTerm) (b :: RTerm) ->
    NeedCtxReady q ->
    NotLit b ->
    LTNat (adminWeight a) (adminWeight b) ->
    LTNat (adminWeight (fillNeedCtx q a)) (adminWeight (fillNeedCtx q b))
adminWeightFillCtxLt q a b rq nlb lt = case rq of
    NCRHole -> lt
    NCRApp rq' -> case q of
        NCApp q' _ -> LESucc (doubleLt (adminWeightFillCtxLt q' a b rq' nlb lt))
    NCRUnbox rq' -> case q of
        NCUnbox q' -> LESucc (doubleLt (adminWeightFillCtxLt q' a b rq' nlb lt))
    NCRCoApp rq' -> case q of
        NCCoApp q' -> LESucc (doubleLt (adminWeightFillCtxLt q' a b rq' nlb lt))
    NCRCase rq' -> case q of
        NCCase q' _ -> LESucc (doubleLt (adminWeightFillCtxLt q' a b rq' nlb lt))
    NCRCaseR rq' -> case q of
        NCCaseR q' _ -> LESucc (doubleLt (adminWeightFillCtxLt q' a b rq' nlb lt))
    NCRIntAddLeft rq' -> case q of
        NCIntAddLeft _ q' r ->
            LESucc (doubleLt (addLtR (adminWeight (fillNeedCtx q' b)) (adminWeightFillCtxLt q' a b rq' nlb lt) (adminWeight r)))
    NCRIntAddRight rq' -> case q of
        NCIntAddRight _ _ q' -> LESucc (doubleLt (adminWeightFillCtxLt q' a b rq' nlb lt))
    NCRCaseLit rq' -> case q of
        NCCaseLit q' _ _ _ -> LESucc (doubleLt (adminWeightFillCtxLt q' a b rq' nlb lt))
    NCRCon rnf rq' -> case q of
        NCCon _ _ ord nf q' ->
            adminWeightFillFieldLt
                ord
                nf
                (fillNeedCtx q' a)
                (fillNeedCtx q' b)
                rnf
                ( adminWeightPrimLt
                    (fillNeedCtx q' a)
                    (fillNeedCtx q' b)
                    (fillNeedCtxNotLit q' b nlb)
                    (adminWeightFillCtxLt q' a b rq' nlb lt)
                )
    NCRLet rq' -> case q of
        NCLet rhs q' -> LESucc (addLtL (doubleNat (adminWeight rhs)) (adminWeightFillCtxLt q' a b rq' nlb lt))
    NCRLetRhs rqRhs _ -> case q of
        NCLetRhs qRhs qBody ->
            LESucc
                ( addLtR
                    (doubleNat (adminWeight (fillNeedCtx qRhs b)))
                    (doubleLt (adminWeightFillCtxLt qRhs a b rqRhs nlb lt))
                    (adminWeight (fillNeedCtx qBody (RVar (ctxDepth qBody))))
                )

adminWeightLiftField ::
    foreach (ord :: List SlotTag) (es :: List RTerm) (rhs :: RTerm) (fs :: List RTerm) ->
    LiftField ord es rhs fs ->
    LTNat (Succ (plus (doubleNat (adminWeight rhs)) (adminWeightFields ord fs))) (adminWeightFields ord es)
adminWeightLiftField ord es rhs fs lf = case lf of
    LFHere -> case ord of
        _ : ord' -> case es of
            RLet _ body : rest ->
                case adminWeightFieldsShift Zero ord' rest of
                    Refl ->
                        let r = adminWeight rhs
                            b = adminWeight body
                            t = adminWeightFields ord' rest
                            le1 = addLeL (doubleNat r) (addLeR (Succ (doubleNat b)) (adminWeightPrimBound body) t)
                         in case plusSuccR (doubleNat r) (plus (doubleNat b) t) of
                                Refl -> case plusAssoc (doubleNat r) (doubleNat b) t of
                                    Refl -> case doublePlus (doubleNat r) b of
                                        Refl ->
                                            let le2 = addLeR (doubleNat (doubleNat r)) (leDouble (doubleNat r)) (doubleNat b)
                                                le3 = addLeR (plus (doubleNat (doubleNat r)) (doubleNat b)) le2 t
                                             in LESucc (leToLtSucc (leTrans le1 (LESucc le3)))
    LFAfterPrim rest -> case ord of
        _ : ord' -> case es of
            RLit _ : es' -> case fs of
                _ : fs' -> adminWeightLiftField ord' es' rhs fs' rest
    LFAfterLazy LazyTm rest -> case ord of
        _ : ord' -> case es of
            _ : es' -> case fs of
                _ : fs' -> adminWeightLiftField ord' es' rhs fs' rest
    LFAfterErased EraseTy rest -> case ord of
        _ : ord' -> adminWeightLiftField ord' es rhs fs rest
    LFAfterErased EraseTyK rest -> case ord of
        _ : ord' -> adminWeightLiftField ord' es rhs fs rest
    LFAfterErased EraseTyArr rest -> case ord of
        _ : ord' -> adminWeightLiftField ord' es rhs fs rest
    LFAfterErased EraseCo rest -> case ord of
        _ : ord' -> adminWeightLiftField ord' es rhs fs rest

needStepNotLit :: foreach (x :: RTerm) -> NeedStep x y -> NotLit x
needStepNotLit (RLit _) st = case st of {}
needStepNotLit (RVar _) _ = NLVar
needStepNotLit (RLam _) _ = NLLam
needStepNotLit (RApp _ _) _ = NLApp
needStepNotLit (RBox _) _ = NLBox
needStepNotLit (RUnbox _) _ = NLUnbox
needStepNotLit (RCoLam _) _ = NLCoLam
needStepNotLit (RCoApp _) _ = NLCoApp
needStepNotLit (RCon _ _ _ _) _ = NLCon
needStepNotLit (RCase _ _) _ = NLCase
needStepNotLit (RCaseR _ _) _ = NLCaseR
needStepNotLit (RLet _ _) _ = NLLet
needStepNotLit (RFix _) _ = NLFix
needStepNotLit (RIntAdd _ _ _) _ = NLIntAdd
needStepNotLit (RCaseLit _ _ _ _) _ = NLCaseLit
needStepNotLit RAbsurd _ = NLAbsurd

--------------------------------------------------------------------------------
-- Part 3: Substitution telescopes and productive NForce lifting
--------------------------------------------------------------------------------

-- | Closing the runtime environment preserves both addends.
applyTelAtIntAdd ::
    foreach (c :: Nat) (ts :: List RTerm) (w :: IntWidth) (a :: RTerm) (b :: RTerm) ->
    applyTelAt c ts (RIntAdd w a b) :~: RIntAdd w (applyTelAt c ts a) (applyTelAt c ts b)
applyTelAtIntAdd _ [] _ _ _ = Refl
applyTelAtIntAdd c (r : rs) w a b = applyTelAtIntAdd c rs w (substRTerm c r a) (substRTerm c r b)

applyTelAtApp ::
    foreach (c :: Nat) (ts :: List RTerm) (f :: RTerm) (a :: RTerm) ->
    applyTelAt c ts (RApp f a) :~: RApp (applyTelAt c ts f) (applyTelAt c ts a)
applyTelAtApp _ [] _ _ = Refl
applyTelAtApp c (r : rs) f a = applyTelAtApp c rs (substRTerm c r f) (substRTerm c r a)

applyTelAtUnbox ::
    foreach (c :: Nat) (ts :: List RTerm) (e :: RTerm) ->
    applyTelAt c ts (RUnbox e) :~: RUnbox (applyTelAt c ts e)
applyTelAtUnbox _ [] _ = Refl
applyTelAtUnbox c (r : rs) e = applyTelAtUnbox c rs (substRTerm c r e)

applyTelAtCoApp ::
    foreach (c :: Nat) (ts :: List RTerm) (e :: RTerm) ->
    applyTelAt c ts (RCoApp e) :~: RCoApp (applyTelAt c ts e)
applyTelAtCoApp _ [] _ = Refl
applyTelAtCoApp c (r : rs) e = applyTelAtCoApp c rs (substRTerm c r e)

applyTelAtCase ::
    foreach (c :: Nat) (ts :: List RTerm) (e :: RTerm) (alts :: List RTerm) ->
    applyTelAt c ts (RCase e alts) :~: RCase (applyTelAt c ts e) (applyTelAtList c ts alts)
applyTelAtCase _ [] _ _ = Refl
applyTelAtCase c (r : rs) e alts = applyTelAtCase c rs (substRTerm c r e) (substRTerms c r alts)

applyTelAtCaseR ::
    foreach (c :: Nat) (ts :: List RTerm) (e :: RTerm) (alts :: List RTerm) ->
    applyTelAt c ts (RCaseR e alts) :~: RCaseR (applyTelAt c ts e) (applyTelAtList c ts alts)
applyTelAtCaseR _ [] _ _ = Refl
applyTelAtCaseR c (r : rs) e alts = applyTelAtCaseR c rs (substRTerm c r e) (substRTerms c r alts)

applyTelAtCaseLit ::
    foreach (c :: Nat) (ts :: List RTerm) (e :: RTerm) (keys :: List PrimLit) (arms :: List RTerm) (def :: RTerm) ->
    applyTelAt c ts (RCaseLit e keys arms def)
        :~: RCaseLit
                (applyTelAt c ts e)
                keys
                (applyTelAtList (Succ c) (shiftRTerms Zero ts) arms)
                (applyTelAt (Succ c) (shiftRTerms Zero ts) def)
applyTelAtCaseLit _ [] _ _ _ _ = Refl
applyTelAtCaseLit c (r : rs) e keys arms def =
    applyTelAtCaseLit c rs (substRTerm c r e) keys (substRTerms (Succ c) (shiftRTerm Zero r) arms) (substRTerm (Succ c) (shiftRTerm Zero r) def)

applyTelAtCon ::
    foreach (c :: Nat) (ts :: List RTerm) (d :: Nat) (i :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    applyTelAt c ts (RCon d i ord es) :~: RCon d i ord (applyTelAtList c ts es)
applyTelAtCon _ [] _ _ _ _ = Refl
applyTelAtCon c (r : rs) d i ord es = applyTelAtCon c rs d i ord (substRTerms c r es)

applyTelAtLit ::
    foreach (c :: Nat) (ts :: List RTerm) (l :: PrimLit) ->
    applyTelAt c ts (RLit l) :~: RLit l
applyTelAtLit _ [] _ = Refl
applyTelAtLit c (_ : rs) l = applyTelAtLit c rs l

applyTelAtCons ::
    foreach (c :: Nat) (ts :: List RTerm) (x :: RTerm) (xs :: List RTerm) ->
    applyTelAtList c ts (x : xs) :~: (applyTelAt c ts x : applyTelAtList c ts xs)
applyTelAtCons _ [] _ _ = Refl
applyTelAtCons c (r : rs) x xs = applyTelAtCons c rs (substRTerm c r x) (substRTerms c r xs)

parRApplyTelAt ::
    foreach (c :: Nat) (ts1 :: List RTerm) (ts2 :: List RTerm) (a :: RTerm) (b :: RTerm) ->
    ParRs ts1 ts2 ->
    ParR a b ->
    ParR (applyTelAt c ts1 a) (applyTelAt c ts2 b)
parRApplyTelAt _ [] [] _ _ PRsNil p = p
parRApplyTelAt c (r1 : rs1) (r2 : rs2) a b (PRsCons pr prs) p =
    parRApplyTelAt c rs1 rs2 (substRTerm c r1 a) (substRTerm c r2 b) prs (parRSubst c r1 r2 a b pr p)

parRsApplyTelAt ::
    foreach (c :: Nat) (ts1 :: List RTerm) (ts2 :: List RTerm) (xs :: List RTerm) (ys :: List RTerm) ->
    ParRs ts1 ts2 ->
    ParRs xs ys ->
    ParRs (applyTelAtList c ts1 xs) (applyTelAtList c ts2 ys)
parRsApplyTelAt _ [] [] _ _ PRsNil ps = ps
parRsApplyTelAt c (r1 : rs1) (r2 : rs2) xs ys (PRsCons pr prs) ps =
    parRsApplyTelAt c rs1 rs2 (substRTerms c r1 xs) (substRTerms c r2 ys) prs (parRsSubstList c r1 r2 xs ys pr ps)
  where
    parRsSubstList ::
        foreach (k :: Nat) (s1 :: RTerm) (s2 :: RTerm) (as :: List RTerm) (bs :: List RTerm) ->
        ParR s1 s2 ->
        ParRs as bs ->
        ParRs (substRTerms k s1 as) (substRTerms k s2 bs)
    parRsSubstList _ _ _ [] [] _ PRsNil = PRsNil
    parRsSubstList k s1 s2 (x : as) (y : bs) pS (PRsCons px pxs) =
        PRsCons (parRSubst k s1 s2 x y pS px) (parRsSubstList k s1 s2 as bs pS pxs)

data ForceCtxResult (a :: RTerm) (b :: RTerm) where
    ForceCtxResult :: Is m -> RStep a m -> ParR m b -> ForceCtxResult a b

data ForceFieldResult (ord :: List SlotTag) (es1 :: List RTerm) (es2 :: List RTerm) where
    ForceFieldResult :: Is ms -> FieldStep RLit RStep ord es1 ms -> ParRs ms es2 -> ForceFieldResult ord es1 es2

forceFieldStep ::
    foreach (ord :: List SlotTag) (nf :: NeedField) (env1 :: List RTerm) (env2 :: List RTerm) (h :: RTerm) ->
    NeedFieldReady ord nf ->
    ParRs env1 env2 ->
    ForceCtxResult (applyTelAt Zero env1 (flatten h)) (applyTelAt Zero env2 (flatten h)) ->
    ForceFieldResult ord (applyTelAtList Zero env1 (flattenList (fillNeedField nf h))) (applyTelAtList Zero env2 (flattenList (fillNeedField nf h)))
forceFieldStep (_ : _) (NFHere rest) env1 env2 h NFRHere pEnv (ForceCtxResult (Is m) rs pm) =
    case applyTelAtCons Zero env1 (flatten h) (flattenList rest) of
        Refl -> case applyTelAtCons Zero env2 (flatten h) (flattenList rest) of
            Refl ->
                ForceFieldResult
                    (Is (m : applyTelAtList Zero env1 (flattenList rest)))
                    (FieldHere rs)
                    (PRsCons pm (parRsApplyTelAt Zero env1 env2 (flattenList rest) (flattenList rest) pEnv (parRsRefl (flattenList rest))))
forceFieldStep (_ : ord) (NFAfterPrim l nf) env1 env2 h (NFRAfterPrim rnf) pEnv hyp =
    case applyTelAtCons Zero env1 (RLit l) (flattenList (fillNeedField nf h)) of
        Refl -> case applyTelAtCons Zero env2 (RLit l) (flattenList (fillNeedField nf h)) of
            Refl -> case applyTelAtLit Zero env1 l of
                Refl -> case applyTelAtLit Zero env2 l of
                    Refl -> case forceFieldStep ord nf env1 env2 h rnf pEnv hyp of
                        ForceFieldResult (Is ms) fstep pms ->
                            ForceFieldResult (Is (RLit l : ms)) (FieldPastPrim fstep) (PRsCons PRLit pms)
forceFieldStep (_ : ord) (NFAfterLazy x nf) env1 env2 h (NFRAfterLazy t rnf) pEnv hyp =
    case applyTelAtCons Zero env1 (flatten x) (flattenList (fillNeedField nf h)) of
        Refl -> case applyTelAtCons Zero env2 (flatten x) (flattenList (fillNeedField nf h)) of
            Refl -> case forceFieldStep ord nf env1 env2 h rnf pEnv hyp of
                ForceFieldResult (Is ms) fstep pms ->
                    ForceFieldResult
                        (Is (applyTelAt Zero env1 (flatten x) : ms))
                        (FieldPastLazy t fstep)
                        (PRsCons (parRApplyTelAt Zero env1 env2 (flatten x) (flatten x) pEnv (parRRefl (flatten x))) pms)
forceFieldStep (_ : ord) (NFAfterErased nf) env1 env2 h (NFRAfterErased t rnf) pEnv hyp =
    case forceFieldStep ord nf env1 env2 h rnf pEnv hyp of
        ForceFieldResult ms fstep pms -> ForceFieldResult ms (FieldPastErased t fstep) pms

-- | Lift a productive head step on the demanded binding through any 'NeedCtx'.
forceCtxStep ::
    foreach (q :: NeedCtx) ->
    NeedCtxReady q ->
    foreach (k :: Nat) (env1 :: List RTerm) (env2 :: List RTerm) ->
    ParRs env1 env2 ->
    ForceCtxResult (applyTelAt Zero env1 (RVar k)) (applyTelAt Zero env2 (RVar k)) ->
    ForceCtxResult
        (applyTelAt Zero env1 (flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))))
        (applyTelAt Zero env2 (flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))))
forceCtxStep NCHole NCRHole k _ _ _ hyp =
    case plusZeroR k of
        Refl -> hyp
forceCtxStep (NCApp q a) (NCRApp rq) k env1 env2 pEnv hyp =
    let f = flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))
        fa = flatten a
     in case applyTelAtApp Zero env1 f fa of
            Refl -> case applyTelAtApp Zero env2 f fa of
                Refl -> case forceCtxStep q rq k env1 env2 pEnv hyp of
                    ForceCtxResult (Is m) rs pm ->
                        ForceCtxResult
                            (Is (RApp m (applyTelAt Zero env1 fa)))
                            (RSAppL rs)
                            (PRApp pm (parRApplyTelAt Zero env1 env2 fa fa pEnv (parRRefl fa)))
forceCtxStep (NCUnbox q) (NCRUnbox rq) k env1 env2 pEnv hyp =
    let e = flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))
     in case applyTelAtUnbox Zero env1 e of
            Refl -> case applyTelAtUnbox Zero env2 e of
                Refl -> case forceCtxStep q rq k env1 env2 pEnv hyp of
                    ForceCtxResult (Is m) rs pm ->
                        ForceCtxResult (Is (RUnbox m)) (RSUnboxCong rs) (PRUnbox pm)
forceCtxStep (NCCoApp q) (NCRCoApp rq) k env1 env2 pEnv hyp =
    let e = flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))
     in case applyTelAtCoApp Zero env1 e of
            Refl -> case applyTelAtCoApp Zero env2 e of
                Refl -> case forceCtxStep q rq k env1 env2 pEnv hyp of
                    ForceCtxResult (Is m) rs pm ->
                        ForceCtxResult (Is (RCoApp m)) (RSCoAppCong rs) (PRCoApp pm)
forceCtxStep (NCCase q alts) (NCRCase rq) k env1 env2 pEnv hyp =
    let e = flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))
        falts = flattenList alts
     in case applyTelAtCase Zero env1 e falts of
            Refl -> case applyTelAtCase Zero env2 e falts of
                Refl -> case forceCtxStep q rq k env1 env2 pEnv hyp of
                    ForceCtxResult (Is m) rs pm ->
                        ForceCtxResult
                            (Is (RCase m (applyTelAtList Zero env1 falts)))
                            (RSCaseScrut rs)
                            (PRCase pm (parRsApplyTelAt Zero env1 env2 falts falts pEnv (parRsRefl falts)))
forceCtxStep (NCCaseR q alts) (NCRCaseR rq) k env1 env2 pEnv hyp =
    let e = flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))
        falts = flattenList alts
     in case applyTelAtCaseR Zero env1 e falts of
            Refl -> case applyTelAtCaseR Zero env2 e falts of
                Refl -> case forceCtxStep q rq k env1 env2 pEnv hyp of
                    ForceCtxResult (Is m) rs pm ->
                        ForceCtxResult
                            (Is (RCaseR m (applyTelAtList Zero env1 falts)))
                            (RSCaseRScrut rs)
                            (PRCaseR pm (parRsApplyTelAt Zero env1 env2 falts falts pEnv (parRsRefl falts)))
forceCtxStep (NCIntAddLeft w q b) (NCRIntAddLeft rq) k env1 env2 pEnv hyp =
    let a = flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))
        r = flatten b
     in case applyTelAtIntAdd Zero env1 w a r of
            Refl -> case applyTelAtIntAdd Zero env2 w a r of
                Refl -> case forceCtxStep q rq k env1 env2 pEnv hyp of
                    ForceCtxResult (Is m) rs pm ->
                        ForceCtxResult
                            (Is (RIntAdd w m (applyTelAt Zero env1 r)))
                            (RSIntAddLeft rs)
                            (PRIntAdd pm (parRApplyTelAt Zero env1 env2 r r pEnv (parRRefl r)))
forceCtxStep (NCIntAddRight w a q) (NCRIntAddRight rq) k env1 env2 pEnv hyp =
    let l = RLit (LInt a)
        b = flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))
     in case applyTelAtIntAdd Zero env1 w l b of
            Refl -> case applyTelAtIntAdd Zero env2 w l b of
                Refl -> case applyTelAtLit Zero env1 (LInt a) of
                    Refl -> case applyTelAtLit Zero env2 (LInt a) of
                        Refl -> case forceCtxStep q rq k env1 env2 pEnv hyp of
                            ForceCtxResult (Is m) rs pm -> ForceCtxResult (Is (RIntAdd w l m)) (RSIntAddRight rs) (PRIntAdd PRLit pm)
forceCtxStep (NCCaseLit q keys arms def) (NCRCaseLit rq) k env1 env2 pEnv hyp =
    let e = flatten (fillNeedCtx q (RVar (plus k (ctxDepth q))))
        farms = flattenList arms
        fdef = flatten def
        pEnvS = parRsShift Zero env1 env2 pEnv
     in case applyTelAtCaseLit Zero env1 e keys farms fdef of
            Refl -> case applyTelAtCaseLit Zero env2 e keys farms fdef of
                Refl -> case forceCtxStep q rq k env1 env2 pEnv hyp of
                    ForceCtxResult (Is m) rs pm ->
                        ForceCtxResult
                            (Is (RCaseLit m keys (applyTelAtList (Succ Zero) (shiftRTerms Zero env1) farms) (applyTelAt (Succ Zero) (shiftRTerms Zero env1) fdef)))
                            (RSCaseLitScrut rs)
                            ( PRCaseLit
                                pm
                                (parRsApplyTelAt (Succ Zero) (shiftRTerms Zero env1) (shiftRTerms Zero env2) farms farms pEnvS (parRsRefl farms))
                                (parRApplyTelAt (Succ Zero) (shiftRTerms Zero env1) (shiftRTerms Zero env2) fdef fdef pEnvS (parRRefl fdef))
                            )
forceCtxStep (NCCon d i ord nf q) (NCRCon rnf rq) k env1 env2 pEnv hyp =
    let h = fillNeedCtx q (RVar (plus k (ctxDepth q)))
        fes = flattenList (fillNeedField nf h)
     in case applyTelAtCon Zero env1 d i ord fes of
            Refl -> case applyTelAtCon Zero env2 d i ord fes of
                Refl -> case forceFieldStep ord nf env1 env2 h rnf pEnv (forceCtxStep q rq k env1 env2 pEnv hyp) of
                    ForceFieldResult (Is ms) fstep pms ->
                        ForceCtxResult (Is (RCon d i ord ms)) (RSConField fstep) (PRCon pms)
forceCtxStep (NCLet rhs q1) (NCRLet rq1) k env1 env2 pEnv hyp =
    case plusSuccR k (ctxDepth q1) of
        Refl ->
            forceCtxStep
                q1
                rq1
                (Succ k)
                (flatten rhs : env1)
                (flatten rhs : env2)
                (PRsCons (parRRefl (flatten rhs)) pEnv)
                hyp
forceCtxStep (NCLetRhs qRhs qBody) (NCRLetRhs rqRhs rqBody) k env1 env2 pEnv hyp =
    let r = flatten (fillNeedCtx qRhs (RVar (plus k (ctxDepth qRhs))))
        hypR = forceCtxStep qRhs rqRhs k env1 env2 pEnv hyp
     in forceCtxStep qBody rqBody Zero (r : env1) (r : env2) (PRsCons (parRRefl r) pEnv) hypR

--------------------------------------------------------------------------------
-- Part 4: Step classification and converse termination transfer
--------------------------------------------------------------------------------

-- | Classification of any 'NeedStep' as either administrative or productive.
data NeedStepClass (a :: RTerm) (b :: RTerm) where
    NSAdmin ::
        flatten b :~: flatten a ->
        LTNat (adminWeight b) (adminWeight a) ->
        NeedStepClass a b
    NSProd ::
        Is m ->
        RStep (flatten a) m ->
        ParR m (flatten b) ->
        NeedStepClass a b

data NeedFieldClass (ord :: List SlotTag) (es :: List RTerm) (fs :: List RTerm) where
    NFCAdmin ::
        flattenList fs :~: flattenList es ->
        LTNat (adminWeightFields ord fs) (adminWeightFields ord es) ->
        NeedFieldClass ord es fs
    NFCProd ::
        Is ms ->
        FieldStep RLit RStep ord (flattenList es) ms ->
        ParRs ms (flattenList fs) ->
        NeedFieldClass ord es fs

classifyFieldStep ::
    foreach (ord :: List SlotTag) (es :: List RTerm) (fs :: List RTerm) ->
    FieldStep RLit NeedStep ord es fs ->
    NeedFieldClass ord es fs
classifyFieldStep ord es fs fstep = case fstep of
    FieldHere st -> case ord of
        _ : ord' -> case es of
            x : xs -> case fs of
                y : _ -> case classifyNeedStep x y st of
                    NSAdmin eq lt -> case eq of
                        Refl ->
                            NFCAdmin
                                Refl
                                ( addLtR
                                    (adminWeightPrim x)
                                    (adminWeightPrimLt y x (needStepNotLit x st) lt)
                                    (adminWeightFields ord' xs)
                                )
                    NSProd (Is m) rs pm ->
                        NFCProd (Is (m : flattenList xs)) (FieldHere rs) (PRsCons pm (parRsRefl (flattenList xs)))
    FieldPastPrim rest -> case ord of
        _ : ord' -> case es of
            RLit l : xs -> case fs of
                _ : ys -> case classifyFieldStep ord' xs ys rest of
                    NFCAdmin eq lt -> case eq of Refl -> NFCAdmin Refl lt
                    NFCProd (Is ms) fstep' pms -> NFCProd (Is (RLit l : ms)) (FieldPastPrim fstep') (PRsCons PRLit pms)
    FieldPastLazy t rest -> case ord of
        _ : ord' -> case es of
            x : xs -> case fs of
                _ : ys -> case classifyFieldStep ord' xs ys rest of
                    NFCAdmin eq lt -> case eq of
                        Refl -> case t of
                            LazyTm -> NFCAdmin Refl lt
                    NFCProd (Is ms) fstep' pms ->
                        NFCProd (Is (flatten x : ms)) (FieldPastLazy t fstep') (PRsCons (parRRefl (flatten x)) pms)
    FieldPastErased t rest -> case ord of
        _ : ord' -> case classifyFieldStep ord' es fs rest of
            NFCAdmin eq lt -> case t of
                EraseTy -> NFCAdmin eq lt
                EraseTyK -> NFCAdmin eq lt
                EraseTyArr -> NFCAdmin eq lt
                EraseCo -> NFCAdmin eq lt
            NFCProd ms fstep' pms -> NFCProd ms (FieldPastErased t fstep') pms

-- | Classify every single 'NeedStep' as either administrative (decreasing 'adminWeight') or productive (advancing 'RStep').
classifyNeedStep :: foreach (a :: RTerm) (b :: RTerm) -> NeedStep a b -> NeedStepClass a b
classifyNeedStep a b st = case st of
    NBeta -> case a of
        RApp (RLam body) arg ->
            NSProd (Is (substRTerm Zero (flatten arg) (flatten body))) RSBeta (parRRefl (substRTerm Zero (flatten arg) (flatten body)))
    NFix -> case a of
        RFix body ->
            NSProd
                (Is (substRTerm Zero (RFix (flatten body)) (flatten body)))
                RSFix
                (parRRefl (substRTerm Zero (RFix (flatten body)) (flatten body)))
    NUnbox -> case a of
        RUnbox (RBox body) -> case flattenSubst Zero RAbsurd body of
            Refl -> NSProd (Is (substRTerm Zero RAbsurd (flatten body))) RSUnbox (parRRefl (substRTerm Zero RAbsurd (flatten body)))
    NCoBeta -> case a of
        RCoApp (RCoLam body) -> case flattenSubst Zero RAbsurd body of
            Refl -> NSProd (Is (substRTerm Zero RAbsurd (flatten body))) RSCoBeta (parRRefl (substRTerm Zero RAbsurd (flatten body)))
    NCase ready hit -> case a of
        RCase (RCon _ _ ord es) alts -> case lookupAlt alts hit of
            Is alt -> case flattenApplyOrd ord alt es of
                Refl ->
                    NSProd
                        (Is (rApplyOrd ord (flatten alt) (flattenList es)))
                        (RSCase (flattenFieldsReady ord es ready) (lookupFlatten alts hit))
                        (parRRefl (rApplyOrd ord (flatten alt) (flattenList es)))
    NCaseR ready hit -> case a of
        RCaseR (RCon _ _ ord es) alts -> case lookupAlt alts hit of
            Is alt -> case flattenApplyOrd ord alt es of
                Refl ->
                    NSProd
                        (Is (RCoApp (rApplyOrd ord (flatten alt) (flattenList es))))
                        (RSCaseR (flattenFieldsReady ord es ready) (lookupFlatten alts hit))
                        (parRRefl (RCoApp (rApplyOrd ord (flatten alt) (flattenList es))))
    NCaseLit -> case a of
        RCaseLit (RLit l) keys arms def ->
            case flattenSubst Zero (RLit l) (branchAt (findLit l keys) arms def) of
                Refl -> case flattenBranchAt (findLit l keys) arms def of
                    Refl ->
                        NSProd
                            (Is (substRTerm Zero (RLit l) (branchAt (findLit l keys) (flattenList arms) (flatten def))))
                            RSLitCase
                            (parRRefl (substRTerm Zero (RLit l) (branchAt (findLit l keys) (flattenList arms) (flatten def))))
    NConField fstep -> case a of
        RCon d i ord es -> case b of
            RCon _ _ _ fs -> case classifyFieldStep ord es fs fstep of
                NFCAdmin eq lt -> case eq of Refl -> NSAdmin Refl lt
                NFCProd (Is ms) fstep' pms -> NSProd (Is (RCon d i ord ms)) (RSConField fstep') (PRCon pms)
    NAppL stF -> case a of
        RApp f arg -> case b of
            RApp f' _ -> case classifyNeedStep f f' stF of
                NSAdmin eq lt -> case eq of Refl -> NSAdmin Refl (LESucc (doubleLt lt))
                NSProd (Is m) rs pm -> NSProd (Is (RApp m (flatten arg))) (RSAppL rs) (PRApp pm (parRRefl (flatten arg)))
    NUnboxCong stE -> case a of
        RUnbox e -> case b of
            RUnbox e' -> case classifyNeedStep e e' stE of
                NSAdmin eq lt -> case eq of Refl -> NSAdmin Refl (LESucc (doubleLt lt))
                NSProd (Is m) rs pm -> NSProd (Is (RUnbox m)) (RSUnboxCong rs) (PRUnbox pm)
    NCoAppCong stE -> case a of
        RCoApp e -> case b of
            RCoApp e' -> case classifyNeedStep e e' stE of
                NSAdmin eq lt -> case eq of Refl -> NSAdmin Refl (LESucc (doubleLt lt))
                NSProd (Is m) rs pm -> NSProd (Is (RCoApp m)) (RSCoAppCong rs) (PRCoApp pm)
    NCaseScrut stE -> case a of
        RCase e alts -> case b of
            RCase e' _ -> case classifyNeedStep e e' stE of
                NSAdmin eq lt -> case eq of Refl -> NSAdmin Refl (LESucc (doubleLt lt))
                NSProd (Is m) rs pm ->
                    NSProd (Is (RCase m (flattenList alts))) (RSCaseScrut rs) (PRCase pm (parRsRefl (flattenList alts)))
    NCaseRScrut stE -> case a of
        RCaseR e alts -> case b of
            RCaseR e' _ -> case classifyNeedStep e e' stE of
                NSAdmin eq lt -> case eq of Refl -> NSAdmin Refl (LESucc (doubleLt lt))
                NSProd (Is m) rs pm ->
                    NSProd (Is (RCaseR m (flattenList alts))) (RSCaseRScrut rs) (PRCaseR pm (parRsRefl (flattenList alts)))
    NIntAddLeft st -> case a of
        RIntAdd w l r -> case b of
            RIntAdd _ l' _ -> case classifyNeedStep l l' st of
                NSAdmin eq lt -> case eq of
                    Refl -> NSAdmin Refl (LESucc (doubleLt (addLtR (adminWeight l) lt (adminWeight r))))
                NSProd (Is m) rs pm -> NSProd (Is (RIntAdd w m (flatten r))) (RSIntAddLeft rs) (PRIntAdd pm (parRRefl (flatten r)))
    NIntAddRight st -> case a of
        RIntAdd w l@(RLit (LInt _)) r -> case b of
            RIntAdd _ _ r' -> case classifyNeedStep r r' st of
                NSAdmin eq lt -> case eq of Refl -> NSAdmin Refl (LESucc (doubleLt lt))
                NSProd (Is m) rs pm -> NSProd (Is (RIntAdd w l m)) (RSIntAddRight rs) (PRIntAdd PRLit pm)
    NIntAddValues -> case a of
        RIntAdd w (RLit (LInt l)) (RLit (LInt r)) -> NSProd (Is (RLit (LInt (addMachineInt w l r)))) RSIntAddValues PRLit
    NCaseLitScrut stE -> case a of
        RCaseLit e keys arms def -> case b of
            RCaseLit e' _ _ _ -> case classifyNeedStep e e' stE of
                NSAdmin eq lt -> case eq of Refl -> NSAdmin Refl (LESucc (doubleLt lt))
                NSProd (Is m) rs pm ->
                    NSProd
                        (Is (RCaseLit m keys (flattenList arms) (flatten def)))
                        (RSCaseLitScrut rs)
                        (PRCaseLit pm (parRsRefl (flattenList arms)) (parRRefl (flatten def)))
    NLetBody stB -> case a of
        RLet e body -> case b of
            RLet _ body' -> case classifyNeedStep body body' stB of
                NSAdmin eq lt -> case eq of
                    Refl -> NSAdmin Refl (LESucc (addLtL (doubleNat (adminWeight e)) lt))
                NSProd (Is m) rs pm ->
                    NSProd
                        (Is (substRTerm Zero (flatten e) m))
                        (rStepSubst Zero (flatten e) (flatten body) m rs)
                        (parRSubst Zero (flatten e) (flatten e) m (flatten body') (parRRefl (flatten e)) pm)
    NDeref (Is q) rv rq -> case a of
        RLet v _ -> case derefCtxAt Zero v q of
            Refl -> case adminWeightShiftN (Succ (ctxDepth q)) v of
                Refl -> case adminWeightValue v rv of
                    Refl ->
                        NSAdmin
                            Refl
                            ( LESucc
                                ( addLtL
                                    (doubleNat (adminWeight v))
                                    (adminWeightFillCtxLt q (shiftN (Succ (ctxDepth q)) v) (RVar (ctxDepth q)) rq NLVar ltZeroSucc)
                                )
                            )
    NForce (Is q) rq stE -> case a of
        RLet e _ -> case b of
            RLet e' _ -> case classifyNeedStep e e' stE of
                NSAdmin eq lt -> case eq of
                    Refl ->
                        NSAdmin
                            Refl
                            ( LESucc
                                ( addLtR
                                    (doubleNat (adminWeight e))
                                    (doubleLt lt)
                                    (adminWeight (fillNeedCtx q (RVar (ctxDepth q))))
                                )
                            )
                NSProd (Is m) rs pm ->
                    case forceCtxStep
                        q
                        rq
                        Zero
                        [flatten e]
                        [flatten e']
                        (PRsCons (needSoundPar e e' stE) PRsNil)
                        (ForceCtxResult (Is m) rs pm) of
                        ForceCtxResult m' rs' pm' -> NSProd m' rs' pm'
    NLiftLet -> case a of
        RLet (RLet e1 e2) body ->
            case flattenShift (Succ Zero) body of
                Refl -> case substSubstRTerm Zero Zero LEZero (flatten e1) (flatten e2) (shiftRTerm (Succ Zero) (flatten body)) of
                    Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero (flatten e1)) (flatten body) of
                        Refl -> case adminWeightShift (Succ Zero) body of
                            Refl -> NSAdmin Refl (liftLetLt (adminWeight e1) (adminWeight e2) (adminWeight body))
    NLiftApp -> case a of
        RApp (RLet e f) arg ->
            case flattenShift Zero arg of
                Refl -> case substShiftRTerm Zero (flatten e) (flatten arg) of
                    Refl -> NSAdmin Refl (liftFrameLt (adminWeight e) (adminWeight f))
    NLiftUnbox -> case a of
        RUnbox (RLet e f) -> NSAdmin Refl (liftFrameLt (adminWeight e) (adminWeight f))
    NLiftCoApp -> case a of
        RCoApp (RLet e f) -> NSAdmin Refl (liftFrameLt (adminWeight e) (adminWeight f))
    NLiftCase -> case a of
        RCase (RLet e f) alts ->
            case flattenShiftList Zero alts of
                Refl -> case substShiftRTerms Zero (flatten e) (flattenList alts) of
                    Refl -> NSAdmin Refl (liftFrameLt (adminWeight e) (adminWeight f))
    NLiftCaseR -> case a of
        RCaseR (RLet e f) alts ->
            case flattenShiftList Zero alts of
                Refl -> case substShiftRTerms Zero (flatten e) (flattenList alts) of
                    Refl -> NSAdmin Refl (liftFrameLt (adminWeight e) (adminWeight f))
    NLiftIntAddLeft -> case a of
        RIntAdd _ (RLet e l) r -> case flattenShift Zero r of
            Refl -> case substShiftRTerm Zero (flatten e) (flatten r) of
                Refl -> case adminWeightShift Zero r of
                    Refl -> case plusAssoc (doubleNat (adminWeight e)) (adminWeight l) (adminWeight r) of
                        Refl -> NSAdmin Refl (liftFrameLt (adminWeight e) (plus (adminWeight l) (adminWeight r)))
    NLiftIntAddRight -> case a of
        RIntAdd _ (RLit (LInt _)) (RLet e r) ->
            NSAdmin Refl (liftFrameLt (adminWeight e) (adminWeight r))
    NLiftCaseLit -> case a of
        RCaseLit (RLet e f) _ arms def ->
            case flattenShiftList (Succ Zero) arms of
                Refl -> case flattenShift (Succ Zero) def of
                    Refl -> case substShiftRTerms (Succ Zero) (shiftRTerm Zero (flatten e)) (flattenList arms) of
                        Refl -> case substShiftRTerm (Succ Zero) (shiftRTerm Zero (flatten e)) (flatten def) of
                            Refl -> NSAdmin Refl (liftFrameLt (adminWeight e) (adminWeight f))
    NLiftConField lf -> case a of
        RCon _ _ ord es -> case b of
            RLet rhs (RCon _ _ _ fs) -> case liftFieldFlatten ord es rhs fs lf of
                Refl -> NSAdmin Refl (adminWeightLiftField ord es rhs fs lf)

-- | Witness of call-by-need completeness: termination to a head-matching 'Answer'.
data NeedCompleteResult (e :: RTerm) (v :: RTerm) where
    NeedCompleteResult ::
        Is b ->
        NeedStepsTo e b ->
        Answer b ->
        SameHead b v ->
        NeedCompleteResult e v

-- | Lexicographically bounded converse termination transfer on @(k, w)@.
needCompleteBound ::
    foreach (k :: Nat) (w :: Nat) (n :: Nat) (e :: RTerm) (v :: RTerm) ->
    LE n k ->
    LE (adminWeight e) w ->
    RStepsN n (flatten e) v ->
    RValue v ->
    NeedCompleteResult e v
needCompleteBound k w n e v leK leW steps rv = case steps of
    RNRefl -> case needProgressValue e rv of
        NVPVal ans -> NeedCompleteResult (Is e) StarRefl ans (answerSameHead e ans)
        NVPStep (NeedCanStep (Is e') st) -> case classifyNeedStep e e' st of
            NSProd _ rs' _ -> case rValueNoStep rv rs' of {}
            NSAdmin eq ltW -> case eq of
                Refl -> case w of
                    Zero -> case ltLeTrans ltW leW of {}
                    Succ w' ->
                        case needCompleteBound k w' Zero e' v leK (ltSuccToLe (ltLeTrans ltW leW)) RNRefl rv of
                            NeedCompleteResult b nsteps ans sh -> NeedCompleteResult b (StarStep st nsteps) ans sh
    RNStep rs rest -> case n of
        Succ n0 -> case needProgress e rs of
            NeedCanStep (Is e') st -> case classifyNeedStep e e' st of
                NSAdmin eq ltW -> case eq of
                    Refl -> case w of
                        Zero -> case ltLeTrans ltW leW of {}
                        Succ w' ->
                            case needCompleteBound k w' (Succ n0) e' v leK (ltSuccToLe (ltLeTrans ltW leW)) (RNStep rs rest) rv of
                                NeedCompleteResult b nsteps ans sh -> NeedCompleteResult b (StarStep st nsteps) ans sh
                NSProd (Is m) rs' pm -> case rStepUnique rs' rs of
                    Refl -> case k of
                        Zero -> case leK of {}
                        Succ k' -> case leK of
                            LESucc leK0 ->
                                case parRPreservesRStepsN n0 m (flatten e') v rest rv pm of
                                    ParRStepsResult (Is n') (Is v') leN' steps' rv' pv ->
                                        case needCompleteBound
                                            k'
                                            (adminWeight e')
                                            n'
                                            e'
                                            v'
                                            (leTrans leN' leK0)
                                            (leRefl (adminWeight e'))
                                            steps'
                                            rv' of
                                            NeedCompleteResult b nsteps ans sh ->
                                                NeedCompleteResult b (StarStep st nsteps) ans (sameHeadParRBack rv pv sh)

-- | Converse termination transfer: if @RStepsTo (flatten e) v@ with @RValue v@, then @e@ reaches a head-matching 'Answer'.
needComplete ::
    foreach (e :: RTerm) (v :: RTerm) ->
    RStepsTo (flatten e) v ->
    RValue v ->
    NeedCompleteResult e v
needComplete e v steps rv = case toRStepsN (flatten e) v steps of
    SomeRStepsN (Is n) stepsN ->
        needCompleteBound n (adminWeight e) n e v (leRefl n) (leRefl (adminWeight e)) stepsN rv

-- | Direct converse termination transfer: if @RStepsTo e v@ with @RValue v@, then @e@ reaches a head-matching 'Answer'.
needCompleteDirect ::
    foreach (e :: RTerm) (v :: RTerm) ->
    RStepsTo e v ->
    RValue v ->
    NeedCompleteResult e v
needCompleteDirect e v steps rv = case toRStepsN e v steps of
    SomeRStepsN (Is n) stepsN ->
        case parRPreservesRStepsN n e (flatten e) v stepsN rv (toFlatten e) of
            ParRStepsResult (Is n') (Is v') _ steps' rv' pv ->
                case needCompleteBound n' (adminWeight e) n' e v' (leRefl n') (leRefl (adminWeight e)) steps' rv' of
                    NeedCompleteResult b nsteps ans sh ->
                        NeedCompleteResult b nsteps ans (sameHeadParRBack rv pv sh)

--------------------------------------------------------------------------------
-- Part 5: Combined two-way call-by-need adequacy
--------------------------------------------------------------------------------

-- | Two-way adequacy pack relating @NeedStepsTo e@ and @RStepsTo (flatten e)@.
data NeedAdequateFlatten (e :: RTerm) where
    NeedAdequateFlatten ::
        (foreach (ans :: RTerm) -> NeedStepsTo e ans -> Answer ans -> NeedSoundRStepResult (flatten e) ans) ->
        (foreach (v :: RTerm) -> RStepsTo (flatten e) v -> RValue v -> NeedCompleteResult e v) ->
        NeedAdequateFlatten e

-- | Full call-by-need adequacy against @flatten e@: call-by-need and call-by-name terminate with matching observable heads.
needAdequateFlatten :: foreach (e :: RTerm) -> NeedAdequateFlatten e
needAdequateFlatten e = NeedAdequateFlatten (needSoundRStepFlatten e) (needComplete e)

-- | Two-way adequacy pack relating @NeedStepsTo e@ and @RStepsTo e@ directly.
data NeedAdequate (e :: RTerm) where
    NeedAdequate ::
        (foreach (ans :: RTerm) -> NeedStepsTo e ans -> Answer ans -> NeedSoundRStepResult e ans) ->
        (foreach (v :: RTerm) -> RStepsTo e v -> RValue v -> NeedCompleteResult e v) ->
        NeedAdequate e

-- | Full call-by-need adequacy on @e@: call-by-need and call-by-name terminate with matching observable heads.
needAdequate :: foreach (e :: RTerm) -> NeedAdequate e
needAdequate e = NeedAdequate (needSoundRStep e) (needCompleteDirect e)
