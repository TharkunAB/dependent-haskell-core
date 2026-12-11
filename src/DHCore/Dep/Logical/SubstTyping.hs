{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Substituting in the logical judgments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module proves single-variable substitution for 'LogicalHasType' and its
helper judgments, at a general cutoff @c@ with a 'SubstAt'. It follows
'DHCore.Dep.Subst.tySubst' case by case, as "DHCore.Dep.Logical.Weaken"
follows 'DHCore.Dep.Weaken.tyWk'.

The 'Hit' of the substitution gives the kernel premises (kinding and
coercions). A 'LogicalSubHit' adds the logical data of the replacement:

  * a 'LogicalTypeHit' (the 'LogicalKind' of a replaced type variable), and
  * a 'LogicalTermHit': a 'LogicalHasType' at level 'L0' of the replacement
    of a term, return or relevant type variable.

The kernel 'HasType' of a replacement does not give the logical derivation,
because no map goes from 'HasType' to 'LogicalHasType'.

A replacement has level 'L0'. A variable can occur at level 'L0' or 'L1', and
'LTy0To1' maps only upward. So the theorem takes the level @lvl@ as a
retained argument, and the variable case lifts the replacement with
'liftLevel'. Every sub-derivation at level 'L0' is substituted with @lvl = L0@.

'LTyLet' has an existential level @lvl1@ for the bound term and its type.
No value for @lvl1@ is available, so the lift would fail. The rebuilt 'LTyLet'
may use any level for them. So the proof raises both derivations to level 'L1'
('logicalHasTypeTo1', 'logicalKindTo1') and substitutes at @L1@. A derivation
whose type is a primitive type has no 'L1' form, but it is an 'L0' derivation,
and 'LTy0To1' raises it as a whole.
-}
module DHCore.Dep.Logical.SubstTyping (
    LogicalTermHit (..),
    LogicalSubHit (..),
    lshWk (..),
    telUnder (..),
    telLsh (..),
    logicalKindTo1 (..),
    logicalHasTypeTo1 (..),
    logicalLitBranchesTo1 (..),
    logicalHasTypeSubst (..),
    logicalLitBranchesSubst (..),
    logicalSlotsOkSubst (..),
    logicalAltsOkSubst (..),
    logicalAltsROkSubst (..),
) where

import DHCore.Arith (
    LE (..),
    ltZeroSucc,
    plusAssoc,
    thickEq,
 )
import DHCore.Dep.AlmostDevoid (
    devoidEmpty,
    devoidKSubst,
    devoidREmpty,
    devoidRShiftWith,
    devoidShiftWith,
    devoidSubst,
    replCoShift,
    replRCoShift,
 )
import DHCore.Dep.Context
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.Erase (eraseE (..), eraseSubstTys (..), eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..))
import DHCore.Dep.Fresh (FreshTy, freshShiftedRepl, freshSubstTy, letIndexSubst)
import DHCore.Dep.Lemmas
import DHCore.Dep.Logical.FixDataAct (actDataFix, actStructuralAlts (..))
import DHCore.Dep.Logical.FixDataShape (actFixAltsShapeAt, actShiftedTy, fixAltScope)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), DataPremises (..), dataFix (..), ihContext (..), positionCount (..))
import DHCore.Dep.Logical.FixDataTransport (BaseSub (..), actSubLamBs, branchCutoffTransport, ihUnder, shiftEntryN (..), substBase, telBaseE, telBaseK)
import DHCore.Dep.Logical.FixNat (
    arrsTy (..),
    arrsTySubst,
    lamsLenPlus,
    lamsLenSubst,
    lamsLenSubstCbs,
    lamsLenSucc,
    lamsLenTelLift,
    natFixN (..),
    shiftReplNSucc,
    substCbs (..),
    substNatFixN,
    substTyNComm,
    telCoh,
    telLift (..),
    telLiftSubst,
 )
import DHCore.Dep.Logical.FixNatAct (actLamBs (..))
import DHCore.Dep.Logical.FixNatRTransport (substNatFixR, substRetIhTy)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), RetIhTy, lamsLen (..), natFixR (..), retSuccCtx (..), retZeroCtx (..), substLamBs (..), telCtx (..), telE (..), telH (..), telK (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), isLevelHT, logicalKArgsSubst (..), logicalKindSubst (..), logicalRuntimeSubst (..), logicalWfIdxSubst (..), lthWk (..), shiftRArgN (..))
import qualified DHCore.Dep.Logical.NbE as Closed
import DHCore.Dep.Logical.SubAction (actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actTyAtConApp)
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Logical.Typing (FieldKinds (..), LogicalBranch (..))
import DHCore.Dep.Logical.Weaken (logicalHasTypeWk (..))
import DHCore.Dep.Meta (kindedCanon, reflectKind, substAltTy, substGAltTy, substSizeOrdPred, substSizeSortKind, typedCanon, unreflectTyping)
import DHCore.Dep.Par (substSelected (..))
import DHCore.Dep.Params (substParamsDUK, substParamsDUTy, substTyArgs)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Rel (relWk, relWkCo, relWkKCo, relWkKind, relWkRCo, relWkSizeOrd, relWkSizeSub, relWkWfKind)
import DHCore.Dep.Retained
import DHCore.Dep.Sig (LookupAlg (..), slotOrder (..))
import DHCore.Dep.Step (stepTarget, witnessOfPack)
import DHCore.Dep.StepLemmas (funSubMultSubst, lamSubst, lookupSubstE, readySubst, shiftCohEvidence, shiftCohRepl, shiftUnreflect, substAllDRight, substApplyOrd, substApplyTyArgs, substBranchAt, substCall, substCanonTm, substCoArrRight, substCoLamBody, substCohRepl, substFieldMultsOk, substFixBody, substInstSizeSubDelay, substInstSlotAt, substKCoFunRight, substKFunRight, substKPushEs, substKPushKos, substKPushParams, substKPushXs, substLamBody, substNestedArms, substNestedPackArms, substObservedArms, substPackArms, substPackInst, substPackWitness, substParamsKindU, substParamsListU, substParamsU, substPiDRight, substPiDRightR, substPushEsOrdR, substPushKosOrdR, substPushXsOrdR, substReflect, substRevTys, substSlotMultsOk, substTConSpine, substTConSpineCast, substTLamBody, substUnreflect, substUnreflects, substWitnessArms, substWitnessInst)
import DHCore.Dep.StrictFields (FieldStep (..))
import DHCore.Dep.Subst (Hit (..), LookupSub (..), SubstAt (..), apartSubst (..), coSubst (..), hitOf (..), kargsSubst (..), kindSubst (..), lookupSubst (..), rcoSubst (..), thickOf (..), tySubst (..), under (..), wfKindSubst (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The logical derivation of the replacement of a term-like entry, at level 'L0'.
type LogicalTermHit :: Sig -> List Entry -> Expr -> Entry -> Type
data LogicalTermHit sig g e0 h where
    LTMTerm :: LogicalHasType sig g L0 e0 a -> LogicalTermHit sig g e0 (ETerm a)
    LTMRet :: LogicalHasType sig g L0 e0 a -> LogicalTermHit sig g e0 (ERet a)
    LTMTypeR :: LogicalHasType sig g L0 e0 a -> LogicalTermHit sig g e0 (ETypeR a)
    LTMType :: LogicalTermHit sig g e0 (EType k)
    LTMCoer :: LogicalTermHit sig g e0 (ECoer t1 t2)
    LTMCoerR :: LogicalTermHit sig g e0 (ECoerR t1 t2)

-- | The logical data of the replacement for the substituted entry.
type LogicalSubHit :: Sig -> List Entry -> Expr -> Entry -> Type
data LogicalSubHit sig g e0 h where
    LSH :: LogicalTypeHit sig g e0 h -> LogicalTermHit sig g e0 h -> LogicalSubHit sig g e0 h

-- | Weaken a 'LogicalTermHit' across one newly pushed binder.
ltmWk ::
    forall b h.
    foreach (sig :: Sig) (g :: List Entry) (e0 :: Expr) ->
    LogicalTermHit sig g e0 h ->
    LogicalTermHit sig (b : g) (shiftE Zero e0) (shiftEntry Zero h)
ltmWk sig g e0 (LTMTerm d) = LTMTerm (logicalHasTypeWk sig Zero g e0 InsZ d)
ltmWk sig g e0 (LTMRet d) = LTMRet (logicalHasTypeWk sig Zero g e0 InsZ d)
ltmWk sig g e0 (LTMTypeR d) = LTMTypeR (logicalHasTypeWk sig Zero g e0 InsZ d)
ltmWk _ _ _ LTMType = LTMType
ltmWk _ _ _ LTMCoer = LTMCoer
ltmWk _ _ _ LTMCoerR = LTMCoerR

-- | Weaken a 'LogicalSubHit' across one newly pushed binder.
lshWk ::
    forall b h.
    foreach (sig :: Sig) (g :: List Entry) (e0 :: Expr) ->
    LogicalSubHit sig g e0 h ->
    LogicalSubHit sig (b : g) (shiftE Zero e0) (shiftEntry Zero h)
lshWk sig g e0 (LSH lth ltm) = LSH (lthWk sig g e0 lth) (ltmWk sig g e0 ltm)

{- | Lift a substitution through the binders of a telescope. See Note [Syntax
operations on recursor-shaped fixed points] in "DHCore.Dep.Logical.FixNat".
-}
telUnder ::
    forall g h.
    foreach (sig :: Sig) (c :: Nat) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (bs :: List LamB) ->
    SubstAt sig c g g' k0 e0 h ->
    SubstAt sig (lamsLen c bs) (telCtx bs g) (telCtx (substLamBs c (cohEvidence k0 e0) bs) g') (telK bs k0) (telE bs e0) (telH bs h)
telUnder _ _ _ _ _ [] sub = sub
telUnder sig c g' k0 e0 (MkLamB _ _ a : bs) sub =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> telUnder sig (Succ c) (ETerm (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) bs (under @(ETerm a) sig c g' sub)

-- | Lift the logical hit of a substitution through the substituted binders of a telescope.
telLsh ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (s :: Repl) (g :: List Entry) (e0 :: Expr) (bs :: List LamB) ->
    LogicalSubHit sig g e0 h ->
    LogicalSubHit sig (telCtx (substLamBs c s bs) g) (telE bs e0) (telH bs h)
telLsh _ _ _ _ _ [] lsh = lsh
telLsh sig c s g e0 (MkLamB _ _ a : bs) lsh =
    telLsh sig (Succ c) (shiftRepl Zero s) (ETerm (substTy c s a) : g) (shiftE Zero e0) bs (lshWk @(ETerm (substTy c s a)) sig g e0 lsh)

-- | The 'LogicalTypeHit' of a 'LogicalSubHit'.
lshTy :: LogicalSubHit sig g e0 h -> LogicalTypeHit sig g e0 h
lshTy (LSH lth _) = lth

-- | An 'L0' derivation holds at every level.
liftLevel :: foreach (lvl :: Level) -> LogicalHasType sig g L0 e a -> LogicalHasType sig g lvl e a
liftLevel L0 d = d
liftLevel L1 d = LTy0To1 d

-- | A kind derivation at any level holds at level 'L1'.
logicalKindTo1 :: LogicalKind sig g lvl t KType -> LogicalKind sig g L1 t KType
logicalKindTo1 d@(LKVarT _) = LK0To1 d
logicalKindTo1 d@LKMatchability = LK0To1 d
logicalKindTo1 d@LKMultiplicity = LK0To1 d
logicalKindTo1 d@(LKArrPrim _ _ _) = LK0To1 d
logicalKindTo1 (LKArr km kmp ka kb) = LKArr km kmp ka (logicalKindTo1 kb)
logicalKindTo1 (LKPi eq kmp ka kb) = LKPi eq kmp ka (logicalKindTo1 kb)
logicalKindTo1 (LKAllIdx km wk kb) = LKAllIdx km wk (logicalKindTo1 kb)
logicalKindTo1 d@(LKAllType _ _) = d
logicalKindTo1 (LKCoArr k1 k2 kb) = LKCoArr k1 k2 (logicalKindTo1 kb)
logicalKindTo1 (LKCoArrR k1 k2 kb) = LKCoArrR k1 k2 (logicalKindTo1 kb)
logicalKindTo1 d@(LKConApp _ _ _ _) = LK0To1 d
logicalKindTo1 d@(LK0To1 _) = d

-- | A typing derivation at any level holds at level 'L1'.
logicalHasTypeTo1 :: LogicalHasType sig g lvl e a -> LogicalHasType sig g L1 e a
logicalHasTypeTo1 (LTyVar l (LLiftedResult kt)) = LTyVar l (LLiftedResult (logicalKindTo1 kt))
logicalHasTypeTo1 d@(LTyVar _ LPrimitiveResult) = LTy0To1 d
logicalHasTypeTo1 d@(LTyVarR _ _) = LTy0To1 d
logicalHasTypeTo1 d@(LTyVarTR _ _) = LTy0To1 d
logicalHasTypeTo1 d@LTyMatch = LTy0To1 d
logicalHasTypeTo1 d@LTyMultOne = LTy0To1 d
logicalHasTypeTo1 d@LTyMultMany = LTy0To1 d
logicalHasTypeTo1 d@(LTyMultMul _ _) = LTy0To1 d
logicalHasTypeTo1 d@LTyLit = LTy0To1 d
logicalHasTypeTo1 (LTyLam kpi ka db fr) = LTyLam kpi ka (logicalHasTypeTo1 db) fr
logicalHasTypeTo1 (LTyLamR kpi ka kb db) = LTyLamR kpi ka (logicalKindTo1 kb) (logicalHasTypeTo1 db)
logicalHasTypeTo1 (LTyApp df de) = LTyApp (logicalHasTypeTo1 df) de
logicalHasTypeTo1 (LTyAppR df de) = LTyAppR (logicalHasTypeTo1 df) de
logicalHasTypeTo1 (LTyTLamIdx wk kb db) = LTyTLamIdx wk (logicalKindTo1 kb) (logicalHasTypeTo1 db)
logicalHasTypeTo1 (LTyTAppIdx de kt) = LTyTAppIdx (logicalHasTypeTo1 de) kt
logicalHasTypeTo1 d@(LTyTLamType _ _) = d
logicalHasTypeTo1 d@(LTyTAppType _ _) = d
logicalHasTypeTo1 (LTyCoLam k1 k2 kb db) = LTyCoLam k1 k2 (logicalKindTo1 kb) (logicalHasTypeTo1 db)
logicalHasTypeTo1 (LTyCoLamR k1 k2 kb db) = LTyCoLamR k1 k2 (logicalKindTo1 kb) (logicalHasTypeTo1 db)
logicalHasTypeTo1 (LTyCoApp df dco) = LTyCoApp (logicalHasTypeTo1 df) dco
logicalHasTypeTo1 (LTyCoAppR df dco) = LTyCoAppR (logicalHasTypeTo1 df) dco
logicalHasTypeTo1 d@(LTyCastPrim _ _) = LTy0To1 d
logicalHasTypeTo1 d@(LTyCast _ _ _) = LTy0To1 d
logicalHasTypeTo1 d@(LTyCastRPrim _ _) = LTy0To1 d
logicalHasTypeTo1 d@(LTyCastR _ _ _) = LTy0To1 d
logicalHasTypeTo1 d@(LTyCon _ _ _ _) = LTy0To1 d
logicalHasTypeTo1 (LTyCaseMatch de (LLiftedResult kr) dm du) = LTyCaseMatch de (LLiftedResult (logicalKindTo1 kr)) (logicalHasTypeTo1 dm) (logicalHasTypeTo1 du)
logicalHasTypeTo1 d@(LTyCaseMatch _ LPrimitiveResult _ _) = LTy0To1 d
logicalHasTypeTo1 (LTyCaseLit de (LLiftedResult kr) valid ds df) = LTyCaseLit de (LLiftedResult (logicalKindTo1 kr)) valid (logicalLitBranchesTo1 ds) (logicalHasTypeTo1 df)
logicalHasTypeTo1 d@(LTyCaseLit _ LPrimitiveResult _ _ _) = LTy0To1 d
logicalHasTypeTo1 d@(LTyCase _ _ _ _ _ _) = LTy0To1 d
logicalHasTypeTo1 d@(LTyCaseR _ _ _ _ _ _ _ _) = LTy0To1 d
logicalHasTypeTo1 (LTyLet kpi ka de db fr li) = LTyLet kpi ka de (logicalHasTypeTo1 db) fr li
logicalHasTypeTo1 (LTyAbsurd dco ap kr) = LTyAbsurd dco ap (logicalKindTo1 kr)
logicalHasTypeTo1 d@(LTyFixNat{}) = LTy0To1 d
logicalHasTypeTo1 d@(LTyFixNatR{}) = LTy0To1 d
logicalHasTypeTo1 d@(LTyFixData{}) = LTy0To1 d
logicalHasTypeTo1 d@(LTy0To1 _) = d

-- | 'logicalHasTypeTo1' on literal branches.
logicalLitBranchesTo1 :: LogicalLitBranches sig g lvl ks es t -> LogicalLitBranches sig g L1 ks es t
logicalLitBranchesTo1 LLBNil = LLBNil
logicalLitBranchesTo1 (LLBCons de ds) = LLBCons (logicalHasTypeTo1 de) (logicalLitBranchesTo1 ds)

-- | The canonical form of the replacement of a 'Hit'.
hitCanonL :: foreach (sig :: Sig) -> Hit sig g k0 e0 en -> unreflect (reflect e0) :~: e0
hitCanonL _ (HitType (Is t) k) = case kindedCanon t k of Refl -> Refl
hitCanonL sig (HitTerm (Is e) d) = typedCanon sig e d
hitCanonL sig (HitRet (Is e) d) = typedCanon sig e d
hitCanonL _ (HitRep _ _) = Refl
hitCanonL _ (HitCoer _ _) = Refl
hitCanonL _ (HitSizeOrd _ _) = Refl
hitCanonL _ (HitSizeSub _ _) = Refl
hitCanonL _ (HitTypeR (Is t) k _) = case kindedCanon t k of Refl -> Refl

-- | The type of a logical derivation, read through the kernel derivation.
tyOf :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> LogicalHasType sig g lvl e a -> Is a
tyOf sig g e d = typeOfD sig g e (logicalToHasType sig d)

-- | Substitution for logical typing.
logicalHasTypeSubst ::
    forall h r.
    foreach (sig :: Sig) (lvl :: Level) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalSubHit sig g' e0 h ->
    LogicalHasType sig g lvl e r ->
    LogicalHasType sig g' lvl (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) r)
logicalHasTypeSubst _ _ _ _ _ _ _ (EMatch _) _ _ LTyMatch = LTyMatch
logicalHasTypeSubst _ _ _ _ _ _ _ EMultOne _ _ LTyMultOne = LTyMultOne
logicalHasTypeSubst _ _ _ _ _ _ _ EMultMany _ _ LTyMultMany = LTyMultMany
logicalHasTypeSubst sig _ c g g' k0 e0 (EMultMul p q) sub lsh (LTyMultMul dp dq) =
    LTyMultMul (logicalHasTypeSubst sig L0 c g g' k0 e0 p sub lsh dp) (logicalHasTypeSubst sig L0 c g g' k0 e0 q sub lsh dq)
logicalHasTypeSubst sig lvl c g g' k0 e0 (EVar x) sub lsh d@(LTyVar l rt) = case tyOf sig g (EVar x) d of
    Is a -> case lookupSubst g sub l of
        LSMiss th l' -> case thickOf th of
            Refl -> LTyVar l' (logicalRuntimeSubst sig c g g' k0 e0 a sub (lshTy lsh) rt)
        LSHit Refl -> case thickEq c of
            Refl -> case lsh of
                LSH _ (LTMTerm dl) -> liftLevel lvl dl
logicalHasTypeSubst sig _ c g g' k0 e0 (EVar x) sub lsh d@(LTyVarR l kt) = case tyOf sig g (EVar x) d of
    Is a -> case lookupSubst g sub l of
        LSMiss th l' -> case thickOf th of
            Refl -> LTyVarR l' (logicalKindSubst sig c g g' k0 e0 a sub (lshTy lsh) kt)
        LSHit Refl -> case thickEq c of
            Refl -> case lsh of
                LSH _ (LTMRet dl) -> dl
logicalHasTypeSubst sig _ c g g' k0 e0 (EVar x) sub lsh d@(LTyVarTR l kt) = case tyOf sig g (EVar x) d of
    Is a -> case lookupSubst g sub l of
        LSMiss th l' -> case thickOf th of
            Refl -> LTyVarTR l' (logicalKindSubst sig c g g' k0 e0 a sub (lshTy lsh) kt)
        LSHit Refl -> case thickEq c of
            Refl -> case lsh of
                LSH _ (LTMTypeR dl) -> dl
logicalHasTypeSubst _ _ _ _ _ _ _ (ELit _) _ _ LTyLit = LTyLit
logicalHasTypeSubst sig lvl c g g' k0 e0 (ELam _ mp a body) sub lsh (LTyLam kpi ka db fr) = case tyOf sig (ETerm a : g) body db of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) b of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                LTyLam
                    (kindSubst sig c g g' k0 e0 mp sub kpi)
                    (logicalKindSubst sig c g g' k0 e0 a sub (lshTy lsh) ka)
                    ( logicalHasTypeSubst
                        sig
                        lvl
                        (Succ c)
                        (ETerm a : g)
                        (ETerm (substTy c (cohEvidence k0 e0) a) : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        body
                        (under sig c g' sub)
                        (lshWk sig g' e0 lsh)
                        db
                    )
                    (freshSubstTy (Succ c) b ltZeroSucc (freshShiftedRepl (cohEvidence k0 e0)) fr)
logicalHasTypeSubst sig lvl c g g' k0 e0 (ELamR tm vis mp a body) sub lsh (LTyLamR kpi ka kb db) = case tyOf sig (ERet a : g) body db of
    Is b -> case substRetFun c (cohEvidence k0 e0) tm vis mp a b of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                LTyLamR
                    (kindSubst sig c g g' k0 e0 mp sub kpi)
                    (logicalKindSubst sig c g g' k0 e0 a sub (lshTy lsh) ka)
                    ( logicalKindSubst
                        sig
                        (Succ c)
                        (ERet a : g)
                        (ERet (substTy c (cohEvidence k0 e0) a) : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        b
                        (under sig c g' sub)
                        (lthWk sig g' e0 (lshTy lsh))
                        kb
                    )
                    ( logicalHasTypeSubst
                        sig
                        lvl
                        (Succ c)
                        (ERet a : g)
                        (ERet (substTy c (cohEvidence k0 e0) a) : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        body
                        (under sig c g' sub)
                        (lshWk sig g' e0 lsh)
                        db
                    )
logicalHasTypeSubst sig lvl c g g' k0 e0 (EApp f e) sub lsh (LTyApp df de) =
    LTyApp (logicalHasTypeSubst sig lvl c g g' k0 e0 f sub lsh df) (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de)
logicalHasTypeSubst sig lvl c g g' k0 e0 (EApp f e) sub lsh (LTyAppR df de) = case piBody (tyOf sig g f df) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl e) b of
        Refl -> case substReflect c k0 e0 e of
            Refl -> LTyAppR (logicalHasTypeSubst sig lvl c g g' k0 e0 f sub lsh df) (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de)
logicalHasTypeSubst sig lvl c g g' k0 e0 (ETLam _ k body) sub lsh (LTyTLamIdx wk kb db) = case tyOf sig (EType k : g) body db of
    Is b -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            LTyTLamIdx
                (logicalWfIdxSubst sig c g g' k0 e0 k sub (lshTy lsh) wk)
                ( logicalKindSubst
                    sig
                    (Succ c)
                    (EType k : g)
                    (EType (substKind c (cohEvidence k0 e0) k) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    (lthWk sig g' e0 (lshTy lsh))
                    kb
                )
                ( logicalHasTypeSubst
                    sig
                    lvl
                    (Succ c)
                    (EType k : g)
                    (EType (substKind c (cohEvidence k0 e0) k) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    body
                    (under sig c g' sub)
                    (lshWk sig g' e0 lsh)
                    db
                )
logicalHasTypeSubst sig _ c g g' k0 e0 (ETLam _ _ body) sub lsh (LTyTLamType kb db) = case tyOf sig (EType KType : g) body db of
    Is b -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            LTyTLamType
                ( logicalKindSubst
                    sig
                    (Succ c)
                    (EType KType : g)
                    (EType KType : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    (lthWk sig g' e0 (lshTy lsh))
                    kb
                )
                ( logicalHasTypeSubst
                    sig
                    L1
                    (Succ c)
                    (EType KType : g)
                    (EType KType : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    body
                    (under sig c g' sub)
                    (lshWk sig g' e0 lsh)
                    db
                )
logicalHasTypeSubst sig lvl c g g' k0 e0 (ETApp e t) sub lsh (LTyTAppIdx de kt) = case allBody (tyOf sig g e de) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b of
        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
            Refl -> case substUnreflect c k0 e0 t (hitCanonL sig (hitOf sub)) of
                Refl -> LTyTAppIdx (logicalHasTypeSubst sig lvl c g g' k0 e0 e sub lsh de) (kindSubst sig c g g' k0 e0 t sub kt)
logicalHasTypeSubst sig _ c g g' k0 e0 (ETApp e t) sub lsh (LTyTAppType de kt) = case allBody (tyOf sig g e de) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b of
        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
            Refl -> case substUnreflect c k0 e0 t (hitCanonL sig (hitOf sub)) of
                Refl -> LTyTAppType (logicalHasTypeSubst sig L1 c g g' k0 e0 e sub lsh de) (logicalKindSubst sig c g g' k0 e0 t sub (lshTy lsh) kt)
logicalHasTypeSubst sig lvl c g g' k0 e0 (ECoLam t1 t2 body) sub lsh (LTyCoLam k1 k2 kb db) = case tyOf sig (ECoer t1 t2 : g) body db of
    Is b -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            LTyCoLam
                (kindSubst sig c g g' k0 e0 t1 sub k1)
                (kindSubst sig c g g' k0 e0 t2 sub k2)
                ( logicalKindSubst
                    sig
                    (Succ c)
                    (ECoer t1 t2 : g)
                    (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    (lthWk sig g' e0 (lshTy lsh))
                    kb
                )
                ( logicalHasTypeSubst
                    sig
                    lvl
                    (Succ c)
                    (ECoer t1 t2 : g)
                    (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    body
                    (under sig c g' sub)
                    (lshWk sig g' e0 lsh)
                    db
                )
logicalHasTypeSubst sig lvl c g g' k0 e0 (ECoLamR t1 t2 body) sub lsh (LTyCoLamR k1 k2 kb db) = case tyOf sig (ECoerR t1 t2 : g) body db of
    Is b -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            LTyCoLamR
                (kindSubst sig c g g' k0 e0 t1 sub k1)
                (kindSubst sig c g g' k0 e0 t2 sub k2)
                ( logicalKindSubst
                    sig
                    (Succ c)
                    (ECoerR t1 t2 : g)
                    (ECoerR (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    (lthWk sig g' e0 (lshTy lsh))
                    kb
                )
                ( logicalHasTypeSubst
                    sig
                    lvl
                    (Succ c)
                    (ECoerR t1 t2 : g)
                    (ECoerR (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    body
                    (under sig c g' sub)
                    (lshWk sig g' e0 lsh)
                    db
                )
logicalHasTypeSubst sig lvl c g g' k0 e0 (ECoApp f co) sub lsh (LTyCoApp df dco) = case coArrBody (tyOf sig g f df) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b of
        Refl -> LTyCoApp (logicalHasTypeSubst sig lvl c g g' k0 e0 f sub lsh df) (coSubst sig c g g' k0 e0 co sub dco)
logicalHasTypeSubst sig lvl c g g' k0 e0 (ECoAppR f co) sub lsh (LTyCoAppR df dco) = case rcoArrBody (tyOf sig g f df) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl co) b of
        Refl -> LTyCoAppR (logicalHasTypeSubst sig lvl c g g' k0 e0 f sub lsh df) (rcoSubst sig c g g' k0 e0 co sub dco)
logicalHasTypeSubst sig _ c g g' k0 e0 (ECast e co) sub lsh (LTyCastPrim de d) = LTyCastPrim (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de) (coSubst sig c g g' k0 e0 co sub d)
logicalHasTypeSubst sig _ c g g' k0 e0 (ECast e co) sub lsh (LTyCast de dco kt) = case coEnds sig g co dco of
    Is2 _ t2 ->
        LTyCast
            (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de)
            (coSubst sig c g g' k0 e0 co sub dco)
            (logicalKindSubst sig c g g' k0 e0 t2 sub (lshTy lsh) kt)
logicalHasTypeSubst sig _ c g g' k0 e0 (ECastR e rco) sub lsh (LTyCastRPrim de d) = LTyCastRPrim (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de) (rcoSubst sig c g g' k0 e0 rco sub d)
logicalHasTypeSubst sig _ c g g' k0 e0 (ECastR e rco) sub lsh (LTyCastR de drco kt) = case rcoEnds sig g rco drco of
    Is2 _ t2 ->
        LTyCastR
            (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de)
            (rcoSubst sig c g g' k0 e0 rco sub drco)
            (logicalKindSubst sig c g g' k0 e0 t2 sub (lshTy lsh) kt)
logicalHasTypeSubst sig _ c g g' k0 e0 (ECon d _ ts _ xs kos es) sub lsh (LTyCon ld lc lka lsok) = case lookupVal sig ld of
    Is (MkDecl ks cs) -> case lookupVal cs lc of
        Is (MkCon slots) -> case substRevTys c (cohEvidence k0 e0) ts of
            Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
                Refl ->
                    LTyCon
                        ld
                        lc
                        (logicalKArgsSubst sig c g g' k0 e0 ts ks [] sub (lshTy lsh) lka)
                        (logicalSlotsOkSubst sig c g g' k0 e0 slots xs kos es (revTys ts) sub lsh lsok)
logicalHasTypeSubst sig lvl c g g' k0 e0 (ECaseMatch e r m u) sub lsh (LTyCaseMatch de kr dm du) =
    LTyCaseMatch
        (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de)
        (logicalRuntimeSubst sig c g g' k0 e0 r sub (lshTy lsh) kr)
        (logicalHasTypeSubst sig lvl c g g' k0 e0 m sub lsh dm)
        (logicalHasTypeSubst sig lvl c g g' k0 e0 u sub lsh du)
logicalHasTypeSubst sig lvl c g g' k0 e0 (ECaseLit e r _ arms def) sub lsh (LTyCaseLit de result valid ds df) = case tyOf sig g e de of
    Is (TPrim p) -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                LTyCaseLit
                    (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de)
                    (logicalRuntimeSubst sig c g g' k0 e0 r sub (lshTy lsh) result)
                    valid
                    (logicalLitBranchesSubst sig lvl (Succ c) (ETerm (TPrim p) : g) (ETerm (TPrim p) : g') (shiftRArg Zero k0) (shiftE Zero e0) arms (under sig c g' sub) (lshWk sig g' e0 lsh) ds)
                    (logicalHasTypeSubst sig lvl (Succ c) (ETerm (TPrim p) : g) (ETerm (TPrim p) : g') (shiftRArg Zero k0) (shiftE Zero e0) def (under sig c g' sub) (lshWk sig g' e0 lsh) df)
logicalHasTypeSubst sig _ c g g' k0 e0 (ECase q e r alts) sub lsh (LTyCase kq de ld lka kr ok) = case conPartsKArgs ld (tyOf sig g e de) (logicalKArgsToKArgs sig lka) of
    Is2 d ts -> case lookupVal sig ld of
        Is (MkDecl ks cs) -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
            Refl ->
                LTyCase
                    (kindSubst sig c g g' k0 e0 q sub kq)
                    (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de)
                    ld
                    (logicalKArgsSubst sig c g g' k0 e0 ts ks [] sub (lshTy lsh) lka)
                    (logicalRuntimeSubst sig c g g' k0 e0 r sub (lshTy lsh) kr)
                    (logicalAltsOkSubst sig c g g' k0 e0 q alts cs ts r sub lsh ok)
logicalHasTypeSubst sig _ c g g' k0 e0 (ECaseR q i e co r alts) sub lsh (LTyCaseR kq de ki dco ld lka kr ok) = case substReflect c k0 e0 e of
    Refl -> case conPartsKArgs ld (tyOf sig g e de) (logicalKArgsToKArgs sig lka) of
        Is2 d ts -> case lookupVal sig ld of
            Is (MkDecl ks cs) -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
                Refl ->
                    LTyCaseR
                        (kindSubst sig c g g' k0 e0 q sub kq)
                        (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de)
                        (kindSubst sig c g g' k0 e0 i sub ki)
                        (coSubst sig c g g' k0 e0 co sub dco)
                        ld
                        (logicalKArgsSubst sig c g g' k0 e0 ts ks [] sub (lshTy lsh) lka)
                        (logicalKindSubst sig c g g' k0 e0 r sub (lshTy lsh) kr)
                        (logicalAltsROkSubst sig c g g' k0 e0 q alts cs ts i r sub lsh ok)
-- Substitute in 'de' at its own level, then lift it to 'L1'. Each recursive
-- call then takes a part of the derivation, so the size-change test of the
-- compiler finds one decreasing argument for the whole group.
logicalHasTypeSubst sig lvl c g g' k0 e0 (ELet mp a e b) sub lsh (LTyLet kpi ka de db fr li) = case isLevelHT de of
    Is lvl1 -> case tyOf sig (ETerm a : g) b db of
        Is r -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) r of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    LTyLet
                        (kindSubst sig c g g' k0 e0 mp sub kpi)
                        (logicalKindSubst sig c g g' k0 e0 a sub (lshTy lsh) (logicalKindTo1 ka))
                        (logicalHasTypeTo1 (logicalHasTypeSubst sig lvl1 c g g' k0 e0 e sub lsh de))
                        ( logicalHasTypeSubst
                            sig
                            lvl
                            (Succ c)
                            (ETerm a : g)
                            (ETerm (substTy c (cohEvidence k0 e0) a) : g')
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            b
                            (under sig c g' sub)
                            (lshWk sig g' e0 lsh)
                            db
                        )
                        (freshSubstTy (Succ c) r ltZeroSucc (freshShiftedRepl (cohEvidence k0 e0)) fr)
                        (letIndexSubst c (cohEvidence k0 e0) mp b li)
logicalHasTypeSubst sig _ c g g' k0 e0 (EAbsurd r co) sub lsh (LTyAbsurd dco ap kr) =
    LTyAbsurd (coSubst sig c g g' k0 e0 co sub dco) (apartSubst @c @(cohEvidence k0 e0) ap) (logicalKindSubst sig c g g' k0 e0 r sub (lshTy lsh) kr)
logicalHasTypeSubst sig _ c g g' k0 e0 _ sub lsh (LTyFixNat (Is d) (Is m) (Is a) (Is tm) (Is mp) (Is cbs) (Is rB) (Is q) (Is res) (Is z) (Is tm2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is mfA) (Is mpA) lNat dF kF dz ds) =
    case substNatFixN c (cohEvidence k0 e0) d a tm mp (telLift (Succ Zero) cbs) q res z tm2 mp2 a2 s of
        Refl -> case telLiftSubst (Succ Zero) c (cohEvidence k0 e0) cbs of
            Refl -> case arrsTySubst c (cohEvidence k0 e0) cbs rB of
                Refl -> case lamsLenTelLift (Succ c) (Succ Zero) cbs of
                    Refl -> case lamsLenTelLift (Succ (Succ c)) (Succ Zero) cbs of
                        Refl -> case lamsLenTelLift (Succ (Succ (Succ c))) (Succ Zero) cbs of
                            Refl -> case lamsLenTelLift Zero (Succ Zero) cbs of
                                Refl -> case lamsLenTelLift (Succ Zero) (Succ Zero) cbs of
                                    Refl -> case lamsLenTelLift (Succ (Succ Zero)) (Succ Zero) cbs of
                                        Refl -> case lamsLenTelLift (Succ (Succ (Succ Zero))) (Succ Zero) cbs of
                                            Refl -> case lamsLenSubstCbs Zero c (cohEvidence k0 e0) cbs of
                                                Refl -> case lamsLenSucc Zero cbs of
                                                    Refl -> case lamsLenSucc (Succ Zero) cbs of
                                                        Refl -> case lamsLenSucc (Succ (Succ Zero)) cbs of
                                                            Refl -> case lamsLenPlus (Succ Zero) c cbs of
                                                                Refl -> case lamsLenSucc (Succ c) cbs of
                                                                    Refl -> case lamsLenSucc (Succ (Succ c)) cbs of
                                                                        Refl -> case shiftCohEvidence Zero k0 e0 of
                                                                            Refl -> case telCoh (telLift (Succ Zero) cbs) (shiftRArg Zero k0) (shiftE Zero e0) of
                                                                                Refl -> case shiftReplNSucc (lamsLen Zero cbs) (cohEvidence k0 e0) of
                                                                                    Refl -> case shiftCohEvidence Zero (telK (telLift (Succ Zero) cbs) (shiftRArg Zero k0)) (telE (telLift (Succ Zero) cbs) (shiftE Zero e0)) of
                                                                                        Refl -> case shiftCohEvidence Zero (shiftRArg Zero (telK (telLift (Succ Zero) cbs) (shiftRArg Zero k0))) (shiftE Zero (telE (telLift (Succ Zero) cbs) (shiftE Zero e0))) of
                                                                                            Refl -> case substTyNComm (Succ (lamsLen Zero cbs)) c (cohEvidence k0 e0) rB of
                                                                                                Refl -> case substTyNComm (Succ (Succ (lamsLen Zero cbs))) c (cohEvidence k0 e0) (arrsTy cbs rB) of
                                                                                                    Refl -> case substTyNComm (Succ (Succ (Succ (lamsLen Zero cbs)))) c (cohEvidence k0 e0) rB of
                                                                                                        Refl ->
                                                                                                            let sub1 = telUnder sig (Succ c) (ETerm (TCon d) : g') (shiftRArg Zero k0) (shiftE Zero e0) (telLift (Succ Zero) cbs) (under @(ETerm (TCon d)) sig c g' sub)
                                                                                                                lsh1 = telLsh sig (Succ c) (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) (ETerm (TCon d) : g') (shiftE Zero e0) (telLift (Succ Zero) cbs) (lshWk @(ETerm (TCon d)) sig g' e0 lsh)
                                                                                                             in LTyFixNat
                                                                                                                    (Is d)
                                                                                                                    (Is m)
                                                                                                                    (Is (substTy c (cohEvidence k0 e0) a))
                                                                                                                    (Is tm)
                                                                                                                    (Is (substTy (Succ c) (shiftReplN (Succ Zero) (cohEvidence k0 e0)) mp))
                                                                                                                    (Is (substCbs c (cohEvidence k0 e0) cbs))
                                                                                                                    (Is (substTy c (cohEvidence k0 e0) rB))
                                                                                                                    (Is (substTy (lamsLen (Succ (Succ c)) cbs) (shiftReplN (lamsLen (Succ (Succ Zero)) cbs) (cohEvidence k0 e0)) q))
                                                                                                                    (Is (substTy (lamsLen (Succ (Succ c)) cbs) (shiftReplN (lamsLen (Succ (Succ Zero)) cbs) (cohEvidence k0 e0)) res))
                                                                                                                    (Is (substE (lamsLen (Succ c) cbs) (shiftReplN (lamsLen (Succ Zero) cbs) (cohEvidence k0 e0)) z))
                                                                                                                    (Is tm2)
                                                                                                                    (Is (substTy (lamsLen (Succ (Succ c)) cbs) (shiftReplN (lamsLen (Succ (Succ Zero)) cbs) (cohEvidence k0 e0)) mp2))
                                                                                                                    (Is (substTy (lamsLen (Succ (Succ c)) cbs) (shiftReplN (lamsLen (Succ (Succ Zero)) cbs) (cohEvidence k0 e0)) a2))
                                                                                                                    (Is (substE (lamsLen (Succ (Succ (Succ c))) cbs) (shiftReplN (lamsLen (Succ (Succ (Succ Zero))) cbs) (cohEvidence k0 e0)) s))
                                                                                                                    (Is tmA)
                                                                                                                    (Is (substTy c (cohEvidence k0 e0) mfA))
                                                                                                                    (Is (substTy c (cohEvidence k0 e0) mpA))
                                                                                                                    lNat
                                                                                                                    (tySubst sig c g g' k0 e0 (natFixN d a tm mp (telLift (Succ Zero) cbs) q res z tm2 mp2 a2 s) sub dF)
                                                                                                                    (logicalKindSubst sig c g g' k0 e0 (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) sub (lshTy lsh) kF)
                                                                                                                    (logicalHasTypeSubst sig L0 (lamsLen (Succ c) cbs) (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) (telCtx (telLift (Succ Zero) (substCbs c (cohEvidence k0 e0) cbs)) (ETerm (TCon d) : g')) (telK (telLift (Succ Zero) cbs) (shiftRArg Zero k0)) (telE (telLift (Succ Zero) cbs) (shiftE Zero e0)) z sub1 lsh1 dz)
                                                                                                                    ( logicalHasTypeSubst
                                                                                                                        sig
                                                                                                                        L0
                                                                                                                        (Succ (Succ (lamsLen (Succ c) cbs)))
                                                                                                                        (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
                                                                                                                        (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy (substCbs c (cohEvidence k0 e0) cbs) (substTy c (cohEvidence k0 e0) rB))) : ETerm (TCon d) : (telCtx (telLift (Succ Zero) (substCbs c (cohEvidence k0 e0) cbs)) (ETerm (TCon d) : g')))
                                                                                                                        (shiftRArg Zero (shiftRArg Zero (telK (telLift (Succ Zero) cbs) (shiftRArg Zero k0))))
                                                                                                                        (shiftE Zero (shiftE Zero (telE (telLift (Succ Zero) cbs) (shiftE Zero e0))))
                                                                                                                        s
                                                                                                                        (under @(ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB))) sig (Succ (lamsLen (Succ c) cbs)) (ETerm (TCon d) : (telCtx (telLift (Succ Zero) (substCbs c (cohEvidence k0 e0) cbs)) (ETerm (TCon d) : g'))) (under @(ETerm (TCon d)) sig (lamsLen (Succ c) cbs) (telCtx (telLift (Succ Zero) (substCbs c (cohEvidence k0 e0) cbs)) (ETerm (TCon d) : g')) sub1))
                                                                                                                        (lshWk @(ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy (substCbs c (cohEvidence k0 e0) cbs) (substTy c (cohEvidence k0 e0) rB)))) sig (ETerm (TCon d) : (telCtx (telLift (Succ Zero) (substCbs c (cohEvidence k0 e0) cbs)) (ETerm (TCon d) : g'))) (shiftE Zero (telE (telLift (Succ Zero) cbs) (shiftE Zero e0))) (lshWk @(ETerm (TCon d)) sig (telCtx (telLift (Succ Zero) (substCbs c (cohEvidence k0 e0) cbs)) (ETerm (TCon d) : g')) (telE (telLift (Succ Zero) cbs) (shiftE Zero e0)) lsh1))
                                                                                                                        ds
                                                                                                                    )
logicalHasTypeSubst sig _ c g g' k0 e0 _ sub lsh (LTyFixData (Is d) (Is ks) (Is ts) (Is cbs) (Is b) (Is a) (Is dom) (Is tm) (Is mp) (Is q) (Is r) (Is alts) (Is tmA) (Is mfA) (Is mpA) ld df kf lka shape branches) =
    case substBase sig g sub of
        BaseSub (Is bk) (Is be) ->
            let sl = SLCons bk be SLNil
                repl = cohEvidence k0 e0
                bs = telLift (Succ Zero) cbs
                cbs' = substCbs c repl cbs
                width = lamsLen Zero cbs
                base = lamsLen (Succ Zero) cbs
                cutoff = plus base c
                src = tConApp d ts
                src' = actTyAt Zero c sl src
                rec = arrsTy cbs b
             in case lamsLenTelLift Zero (Succ Zero) cbs of
                    Refl -> case actDataFix Zero c sl a dom tm mp bs q r alts (fixAltScope width alts shape) of
                        Refl -> case actTyAtConApp Zero c sl d ts of
                            Refl -> case actSubLamBs (Succ c) bk be bs of
                                Refl -> case shiftCohEvidence Zero k0 e0 of
                                    Refl -> case telLiftSubst (Succ Zero) c repl cbs of
                                        Refl -> case arrsTySubst c repl cbs b of
                                            Refl -> case lamsLenSubstCbs Zero c repl cbs of
                                                Refl -> case lamsLenSubstCbs (Succ Zero) c repl cbs of
                                                    Refl -> case lamsLenTelLift (Succ c) (Succ Zero) cbs of
                                                        Refl -> case lamsLenPlus (Succ Zero) c cbs of
                                                            Refl -> case lamsLenSucc Zero cbs of
                                                                Refl -> case telBaseK (Succ c) bk bs of
                                                                    Refl -> case telBaseE (Succ c) be bs of
                                                                        Refl ->
                                                                            let sub0 = under @(ETerm src) sig c g' sub
                                                                                lsh0 = lshWk @(ETerm src') sig g' e0 lsh
                                                                                subBs = telUnder sig (Succ c) (ETerm src' : g') (shiftRArg Zero k0) (shiftE Zero e0) bs sub0
                                                                                hitBs = telLsh sig (Succ c) (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) (ETerm src' : g') (shiftE Zero e0) bs lsh0
                                                                             in LTyFixData
                                                                                    (Is d)
                                                                                    (Is ks)
                                                                                    (Is (substTys c repl ts))
                                                                                    (Is cbs')
                                                                                    (Is (substTy c repl b))
                                                                                    (Is (substTy c repl a))
                                                                                    (Is (actTyAt Zero (Succ c) sl dom))
                                                                                    (Is tm)
                                                                                    (Is (actTyAt Zero (Succ c) sl mp))
                                                                                    (Is (actTyAt Zero (Succ cutoff) sl q))
                                                                                    (Is (actTyAt Zero (Succ cutoff) sl r))
                                                                                    (Is (actStructuralAlts Zero cutoff sl alts))
                                                                                    (Is tmA)
                                                                                    (Is (substTy c repl mfA))
                                                                                    (Is (substTy c repl mpA))
                                                                                    ld
                                                                                    (tySubst sig c g g' k0 e0 (dataFix a dom tm mp bs q r alts) sub df)
                                                                                    (logicalKindSubst sig c g g' k0 e0 (TArr tmA mfA mpA src rec) sub (lshTy lsh) kf)
                                                                                    (logicalKArgsSubst sig c g g' k0 e0 ts ks [] sub (lshTy lsh) lka)
                                                                                    (actFixAltsShapeAt Zero c width sl src alts shape)
                                                                                    (substStructuralPremises sig c base (telCtx bs (ETerm src : g)) (telCtx (telLift (Succ Zero) cbs') (ETerm src' : g')) bk be rec b alts subBs hitBs branches)
logicalHasTypeSubst sig _ c g g' k0 e0 _ sub lsh (LTyFixNatR (Is d) (Is m) (Is a) (Is tm) (Is vis) (Is mp) (Is cbs) (Is rB) (Is q) (Is i) (Is co) (Is r) (Is z) (Is tm2) (Is vis2) (Is mp2) (Is a2) (Is s) (Is tmA) (Is visA) (Is mpA) lNat dF kF dz ds) =
    case substNatFixR c (cohEvidence k0 e0) d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s of
        Refl -> case telLiftSubst Zero (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs of
            Refl -> case arrsTySubst (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs rB of
                Refl -> case lamsLenTelLift (Succ c) Zero cbs of
                    Refl -> case lamsLenTelLift (Succ (Succ c)) Zero cbs of
                        Refl -> case lamsLenTelLift (Succ (Succ (Succ (Succ c)))) Zero cbs of
                            Refl -> case lamsLenTelLift Zero Zero cbs of
                                Refl -> case lamsLenTelLift (Succ Zero) Zero cbs of
                                    Refl -> case lamsLenTelLift (Succ (Succ Zero)) Zero cbs of
                                        Refl -> case lamsLenTelLift (Succ (Succ (Succ (Succ Zero)))) Zero cbs of
                                            Refl -> case lamsLenSubstCbs Zero (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs of
                                                Refl -> case lamsLenSucc Zero cbs of
                                                    Refl -> case lamsLenSucc (Succ Zero) cbs of
                                                        Refl -> case lamsLenSucc (Succ (Succ Zero)) cbs of
                                                            Refl -> case lamsLenSucc (Succ (Succ (Succ Zero))) cbs of
                                                                Refl -> case lamsLenSucc (Succ c) cbs of
                                                                    Refl -> case lamsLenSucc (Succ (Succ c)) cbs of
                                                                        Refl -> case lamsLenSucc (Succ (Succ (Succ c))) cbs of
                                                                            Refl -> case lamsLenPlus Zero (Succ c) cbs of
                                                                                Refl -> case shiftCohEvidence Zero k0 e0 of
                                                                                    Refl -> case telCoh (telLift Zero cbs) (shiftRArg Zero k0) (shiftE Zero e0) of
                                                                                        Refl -> case shiftReplNSucc (lamsLen Zero cbs) (cohEvidence k0 e0) of
                                                                                            Refl -> case shiftCohEvidence Zero (telK (telLift Zero cbs) (shiftRArg Zero k0)) (telE (telLift Zero cbs) (shiftE Zero e0)) of
                                                                                                Refl -> case shiftCohEvidence Zero (shiftRArg Zero (telK (telLift Zero cbs) (shiftRArg Zero k0))) (shiftE Zero (telE (telLift Zero cbs) (shiftE Zero e0))) of
                                                                                                    Refl -> case shiftCohEvidence Zero (shiftRArg Zero (shiftRArg Zero (telK (telLift Zero cbs) (shiftRArg Zero k0)))) (shiftE Zero (shiftE Zero (telE (telLift Zero cbs) (shiftE Zero e0)))) of
                                                                                                        Refl -> case shiftReplNSucc (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0) of
                                                                                                            Refl -> case shiftReplNSucc (Succ (Succ (Succ (lamsLen Zero cbs)))) (cohEvidence k0 e0) of
                                                                                                                Refl -> case substTyNComm (Succ (lamsLen Zero cbs)) (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) rB of
                                                                                                                    Refl -> case substTyNComm (Succ (Succ (Succ (lamsLen Zero cbs)))) (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) rB of
                                                                                                                        Refl -> case shiftSubstTy Zero (lamsLen (Succ c) cbs) LEZero (shiftReplN (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0)) i of
                                                                                                                            Refl -> case substRetIhTy (lamsLen Zero cbs) c (cohEvidence k0 e0) (arrsTy cbs rB) of
                                                                                                                                Refl ->
                                                                                                                                    let sub1 = telUnder sig (Succ c) (ERet (TCon d) : g') (shiftRArg Zero k0) (shiftE Zero e0) (telLift Zero cbs) (under @(ERet (TCon d)) sig c g' sub)
                                                                                                                                        lsh1 = telLsh sig (Succ c) (cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)) (ERet (TCon d) : g') (shiftE Zero e0) (telLift Zero cbs) (lshWk @(ERet (TCon d)) sig g' e0 lsh)
                                                                                                                                     in LTyFixNatR
                                                                                                                                            (Is d)
                                                                                                                                            (Is m)
                                                                                                                                            (Is (substTy c (cohEvidence k0 e0) a))
                                                                                                                                            (Is tm)
                                                                                                                                            (Is vis)
                                                                                                                                            (Is (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) mp))
                                                                                                                                            (Is (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs))
                                                                                                                                            (Is (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) rB))
                                                                                                                                            (Is (substTy (Succ (lamsLen (Succ c) cbs)) (shiftReplN (Succ (Succ (lamsLen Zero cbs))) (cohEvidence k0 e0)) q))
                                                                                                                                            (Is (substTy (lamsLen (Succ c) cbs) (shiftReplN (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0)) i))
                                                                                                                                            (Is (substCo (Succ (lamsLen (Succ c) cbs)) (shiftReplN (Succ (Succ (lamsLen Zero cbs))) (cohEvidence k0 e0)) co))
                                                                                                                                            (Is (substTy (Succ (lamsLen (Succ c) cbs)) (shiftReplN (Succ (Succ (lamsLen Zero cbs))) (cohEvidence k0 e0)) r))
                                                                                                                                            (Is (substE (Succ (lamsLen (Succ c) cbs)) (shiftReplN (Succ (Succ (lamsLen Zero cbs))) (cohEvidence k0 e0)) z))
                                                                                                                                            (Is tm2)
                                                                                                                                            (Is vis2)
                                                                                                                                            (Is (substTy (Succ (lamsLen (Succ c) cbs)) (shiftReplN (Succ (Succ (lamsLen Zero cbs))) (cohEvidence k0 e0)) mp2))
                                                                                                                                            (Is (substTy (Succ (lamsLen (Succ c) cbs)) (shiftReplN (Succ (Succ (lamsLen Zero cbs))) (cohEvidence k0 e0)) a2))
                                                                                                                                            (Is (substE (Succ (Succ (Succ (lamsLen (Succ c) cbs)))) (shiftReplN (Succ (Succ (Succ (Succ (lamsLen Zero cbs))))) (cohEvidence k0 e0)) s))
                                                                                                                                            (Is tmA)
                                                                                                                                            (Is visA)
                                                                                                                                            (Is (substTy c (cohEvidence k0 e0) mpA))
                                                                                                                                            lNat
                                                                                                                                            (tySubst sig c g g' k0 e0 (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) sub dF)
                                                                                                                                            (logicalKindSubst sig c g g' k0 e0 (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) sub (lshTy lsh) kF)
                                                                                                                                            ( logicalHasTypeSubst
                                                                                                                                                sig
                                                                                                                                                L0
                                                                                                                                                (Succ (lamsLen (Succ c) cbs))
                                                                                                                                                (retZeroCtx d cbs i g)
                                                                                                                                                (retZeroCtx d (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs) (substTy (lamsLen (Succ c) cbs) (shiftReplN (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0)) i) g')
                                                                                                                                                (shiftRArg Zero (telK (telLift Zero cbs) (shiftRArg Zero k0)))
                                                                                                                                                (shiftE Zero (telE (telLift Zero cbs) (shiftE Zero e0)))
                                                                                                                                                z
                                                                                                                                                (under @(ECoer i (TPro d Zero [] [])) sig (lamsLen (Succ c) cbs) (telCtx (telLift Zero (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs)) (ERet (TCon d) : g')) sub1)
                                                                                                                                                (lshWk @(ECoer (substTy (lamsLen (Succ c) cbs) (shiftReplN (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0)) i) (TPro d Zero [] [])) sig (telCtx (telLift Zero (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs)) (ERet (TCon d) : g')) (telE (telLift Zero cbs) (shiftE Zero e0)) lsh1)
                                                                                                                                                dz
                                                                                                                                            )
                                                                                                                                            ( logicalHasTypeSubst
                                                                                                                                                sig
                                                                                                                                                L0
                                                                                                                                                (Succ (Succ (Succ (lamsLen (Succ c) cbs))))
                                                                                                                                                (retSuccCtx d cbs i rB g)
                                                                                                                                                (retSuccCtx d (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs) (substTy (lamsLen (Succ c) cbs) (shiftReplN (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0)) i) (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) rB) g')
                                                                                                                                                (shiftRArg Zero (shiftRArg Zero (shiftRArg Zero (telK (telLift Zero cbs) (shiftRArg Zero k0)))))
                                                                                                                                                (shiftE Zero (shiftE Zero (shiftE Zero (telE (telLift Zero cbs) (shiftE Zero e0)))))
                                                                                                                                                s
                                                                                                                                                ( under @(ETerm (RetIhTy (lamsLen Zero cbs) (arrsTy cbs rB)))
                                                                                                                                                    sig
                                                                                                                                                    (Succ (Succ (lamsLen (Succ c) cbs)))
                                                                                                                                                    (ECoer (shiftTy Zero (substTy (lamsLen (Succ c) cbs) (shiftReplN (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0)) i)) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : (telCtx (telLift Zero (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs)) (ERet (TCon d) : g')))
                                                                                                                                                    ( under @(ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]))
                                                                                                                                                        sig
                                                                                                                                                        (Succ (lamsLen (Succ c) cbs))
                                                                                                                                                        (ERet (TCon d) : (telCtx (telLift Zero (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs)) (ERet (TCon d) : g')))
                                                                                                                                                        (under @(ERet (TCon d)) sig (lamsLen (Succ c) cbs) (telCtx (telLift Zero (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs)) (ERet (TCon d) : g')) sub1)
                                                                                                                                                    )
                                                                                                                                                )
                                                                                                                                                ( lshWk @(ETerm (RetIhTy (lamsLen Zero cbs) (arrsTy (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs) (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) rB))))
                                                                                                                                                    sig
                                                                                                                                                    (ECoer (shiftTy Zero (substTy (lamsLen (Succ c) cbs) (shiftReplN (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0)) i)) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : (telCtx (telLift Zero (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs)) (ERet (TCon d) : g')))
                                                                                                                                                    (shiftE Zero (shiftE Zero (telE (telLift Zero cbs) (shiftE Zero e0))))
                                                                                                                                                    ( lshWk @(ECoer (shiftTy Zero (substTy (lamsLen (Succ c) cbs) (shiftReplN (Succ (lamsLen Zero cbs)) (cohEvidence k0 e0)) i)) (TPro d (Succ Zero) [] [TVar Zero]))
                                                                                                                                                        sig
                                                                                                                                                        (ERet (TCon d) : (telCtx (telLift Zero (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs)) (ERet (TCon d) : g')))
                                                                                                                                                        (shiftE Zero (telE (telLift Zero cbs) (shiftE Zero e0)))
                                                                                                                                                        (lshWk @(ERet (TCon d)) sig (telCtx (telLift Zero (substCbs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) cbs)) (ERet (TCon d) : g')) (telE (telLift Zero cbs) (shiftE Zero e0)) lsh1)
                                                                                                                                                    )
                                                                                                                                                )
                                                                                                                                                ds
                                                                                                                                            )
logicalHasTypeSubst sig _ c g g' k0 e0 e sub lsh (LTy0To1 d) = LTy0To1 (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh d)

-- | 'logicalHasTypeSubst' on literal branches.
logicalLitBranchesSubst ::
    forall h ks t.
    foreach (sig :: Sig) (lvl :: Level) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (es :: List Expr) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalSubHit sig g' e0 h ->
    LogicalLitBranches sig g lvl ks es t ->
    LogicalLitBranches sig g' lvl ks (substEs c (cohEvidence k0 e0) es) (substTy c (cohEvidence k0 e0) t)
logicalLitBranchesSubst _ _ _ _ _ _ _ [] _ _ LLBNil = LLBNil
logicalLitBranchesSubst sig lvl c g g' k0 e0 (e : es) sub lsh (LLBCons de ds) =
    LLBCons (logicalHasTypeSubst sig lvl c g g' k0 e0 e sub lsh de) (logicalLitBranchesSubst sig lvl c g g' k0 e0 es sub lsh ds)

-- | 'logicalHasTypeSubst' on the alternatives of an ordinary match.
logicalAltsOkSubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    foreach (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalSubHit sig g' e0 h ->
    LogicalAltsOk sig g q alts cs ts r ->
    LogicalAltsOk sig g' (substTy c (cohEvidence k0 e0) q) (substEs c (cohEvidence k0 e0) alts) cs (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) r)
logicalAltsOkSubst _ _ _ _ _ _ _ [] _ _ _ _ _ LAltsNil = LAltsNil
logicalAltsOkSubst sig c g g' k0 e0 q (alt : alts) (MkCon slots : cs) ts r sub lsh (LAltsCons sm d ds) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case substRevTys c (cohEvidence k0 e0) ts of
            Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                Refl -> case substGAltTy c k0 e0 (hitCanonL sig (hitOf sub)) slots pis (revTys ts) r of
                    Refl -> LAltsCons (substSlotMultsOk c k0 e0 (hitCanonL sig (hitOf sub)) q slots (tyArgs (revTys ts)) sm) (logicalHasTypeSubst sig L0 c g g' k0 e0 alt sub lsh d) (logicalAltsOkSubst sig c g g' k0 e0 q alts cs ts r sub lsh ds)
logicalAltsOkSubst _ _ _ _ _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}

-- | 'logicalHasTypeSubst' on the alternatives of a retained match.
logicalAltsROkSubst ::
    forall h d j.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    foreach (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (r :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalSubHit sig g' e0 h ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    LogicalAltsROk sig g' (substTy c (cohEvidence k0 e0) q) (substEs c (cohEvidence k0 e0) alts) cs (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) i) d j (substTy c (cohEvidence k0 e0) r)
logicalAltsROkSubst _ _ _ _ _ _ _ [] [] _ _ _ _ _ LAltsRNil = LAltsRNil
logicalAltsROkSubst sig c g g' k0 e0 q (alt : alts) (MkCon slots : cs) ts i r sub lsh (LAltsRCons fo fm d ds) =
    case fieldsMultsVal slots fo of
        Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
            Is pis -> case substRevTys c (cohEvidence k0 e0) ts of
                Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                    Refl -> case substAltTy @d @j c k0 e0 (hitCanonL sig (hitOf sub)) pis fs (tyArgs (revTys ts)) i ts r [] of
                        Refl -> LAltsRCons fo (substFieldMultsOk c k0 e0 (hitCanonL sig (hitOf sub)) q mpis (tyArgs (revTys ts)) fm) (logicalHasTypeSubst sig L0 c g g' k0 e0 alt sub lsh d) (logicalAltsROkSubst sig c g g' k0 e0 q alts cs ts i r sub lsh ds)
logicalAltsROkSubst _ _ _ _ _ _ _ (_ : _) [] _ _ _ _ _ ok = case ok of {}
logicalAltsROkSubst _ _ _ _ _ _ _ [] (_ : _) _ _ _ _ _ ok = case ok of {}

-- | Substitution on the arguments of a logical construction.
logicalSlotsOkSubst ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalSubHit sig g' e0 h ->
    LogicalSlotsOk sig g slots xs kos es (tyArgs env) ->
    LogicalSlotsOk sig g' slots (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (tyArgs (substTys c (cohEvidence k0 e0) env))
logicalSlotsOkSubst sig c g g' k0 e0 slots xs kos es env sub lsh ok = case substTyArgs c (cohEvidence k0 e0) env of
    Refl -> logicalSlotsOkSubstEnv sig c g g' k0 e0 slots xs kos es (tyArgs env) sub lsh ok

-- | 'logicalSlotsOkSubst' at a general environment.
logicalSlotsOkSubstEnv ::
    forall h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalSubHit sig g' e0 h ->
    LogicalSlotsOk sig g slots xs kos es env ->
    LogicalSlotsOk sig g' slots (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (substArgs c (cohEvidence k0 e0) env)
logicalSlotsOkSubstEnv _ _ _ _ _ _ [] [] [] [] _ _ _ LSlotsNil = LSlotsNil
logicalSlotsOkSubstEnv sig c g g' k0 e0 (SEx k : slots) (x : xs) kos es env sub lsh (LSlotsExIdx kx rest) =
    case substParamsDUK Zero c k0 e0 (hitCanonL sig (hitOf sub)) env k of
        Refl -> LSlotsExIdx (kindSubst sig c g g' k0 e0 x sub kx) (logicalSlotsOkSubstEnv sig c g g' k0 e0 slots xs kos es (ArgTy x : env) sub lsh rest)
logicalSlotsOkSubstEnv sig c g g' k0 e0 (SEq (MkEqn l rt) : slots) xs (RANom k : kos) es env sub lsh (LSlotsEq dk rest) =
    case substParamsDUTy Zero c k0 e0 (hitCanonL sig (hitOf sub)) env l of
        Refl -> case substParamsDUTy Zero c k0 e0 (hitCanonL sig (hitOf sub)) env rt of
            Refl -> LSlotsEq (coSubst sig c g g' k0 e0 k sub dk) (logicalSlotsOkSubstEnv sig c g g' k0 e0 slots xs kos es (ArgCo k : env) sub lsh rest)
logicalSlotsOkSubstEnv sig c g g' k0 e0 (SEqR (MkEqn l rt) : slots) xs (RARep k : kos) es env sub lsh (LSlotsEqR dk rest) =
    case substParamsDUTy Zero c k0 e0 (hitCanonL sig (hitOf sub)) env l of
        Refl -> case substParamsDUTy Zero c k0 e0 (hitCanonL sig (hitOf sub)) env rt of
            Refl -> LSlotsEqR (rcoSubst sig c g g' k0 e0 k sub dk) (logicalSlotsOkSubstEnv sig c g g' k0 e0 slots xs kos es env sub lsh rest)
logicalSlotsOkSubstEnv sig c g g' k0 e0 (SField _ f : slots) xs kos (e : es) env sub lsh (LSlotsField de rest) =
    case substParamsDUTy Zero c k0 e0 (hitCanonL sig (hitOf sub)) env f of
        Refl -> case substReflect c k0 e0 e of
            Refl -> LSlotsField (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de) (logicalSlotsOkSubstEnv sig c g g' k0 e0 slots xs kos es (ArgTy (reflect e) : env) sub lsh rest)
logicalSlotsOkSubstEnv sig c g g' k0 e0 (SPrimField _ : slots) xs kos (e : es) env sub lsh (LSlotsPrim de rest) =
    LSlotsPrim (logicalHasTypeSubst sig L0 c g g' k0 e0 e sub lsh de) (logicalSlotsOkSubstEnv sig c g g' k0 e0 slots xs kos es env sub lsh rest)
logicalSlotsOkSubstEnv _ _ _ _ _ _ [] (_ : _) _ _ _ _ _ ok = case ok of {}
logicalSlotsOkSubstEnv _ _ _ _ _ _ [] [] (_ : _) _ _ _ _ ok = case ok of {}
logicalSlotsOkSubstEnv _ _ _ _ _ _ [] [] [] (_ : _) _ _ _ ok = case ok of {}

-- | Substitute the kind of each field annotation in its own scope.
substStructuralFields ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (bs :: List LamB) ->
    SubstAt sig c g g' k0 e0 h ->
    LogicalSubHit sig g' e0 h ->
    FieldKinds sig g bs ->
    FieldKinds sig g' (substLamBs c (cohEvidence k0 e0) bs)
substStructuralFields _ _ _ _ _ _ [] _ _ FieldKindsEnd = FieldKindsEnd
substStructuralFields sig c g g' k0 e0 (MkLamB _ _ a : bs) sub lsh (FieldKindsCons k rest) =
    let a' = substTy c (cohEvidence k0 e0) a
     in case shiftCohEvidence Zero k0 e0 of
            Refl ->
                FieldKindsCons
                    (logicalRuntimeSubst sig c g g' k0 e0 a sub (lshTy lsh) k)
                    ( substStructuralFields
                        sig
                        (Succ c)
                        (ETerm a : g)
                        (ETerm a' : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        bs
                        (under @(ETerm a) sig c g' sub)
                        (lshWk @(ETerm a') sig g' e0 lsh)
                        rest
                    )

-- | Lift the logical hit through the substituted hypothesis context.
ihLogicalHit ::
    foreach (sig :: Sig) (c :: Nat) (depth :: Nat) (h :: Nat) (b :: Ty) (g :: List Entry) (e :: Expr) ->
    LogicalSubHit sig g (Closed.shiftEN (plus depth c) e) en ->
    LogicalSubHit sig (ihContext depth b h g) (Closed.shiftEN (plus h (plus depth c)) e) (shiftEntryN h en)
ihLogicalHit _ _ _ Zero _ _ _ lsh = lsh
ihLogicalHit sig c depth (Succ h) b g e lsh =
    lshWk @(ETerm (shiftTyN (plus h depth) b))
        sig
        (ihContext depth b h g)
        (Closed.shiftEN (plus h (plus depth c)) e)
        (ihLogicalHit sig c depth h b g e lsh)

-- | Substitute into each branch below the scrutinee, fields and hypotheses.
substStructuralPremises ::
    foreach (sig :: Sig) (c :: Nat) (base :: Nat) (g :: List Entry) (g' :: List Entry) (bk :: RArg) (be :: Expr) (rec :: Ty) (result :: Ty) (alts :: List DataFixAlt) ->
    SubstAt sig (plus base c) g g' (shiftRArgN (plus base c) bk) (Closed.shiftEN (plus base c) be) h ->
    LogicalSubHit sig g' (Closed.shiftEN (plus base c) be) h ->
    DataPremises (FieldKinds sig) (LogicalBranch sig) base rec result g alts ->
    DataPremises
        (FieldKinds sig)
        (LogicalBranch sig)
        base
        (actTyAt Zero c (SLCons bk be SLNil) rec)
        (actTyAt Zero c (SLCons bk be SLNil) result)
        g'
        (actStructuralAlts Zero (plus base c) (SLCons bk be SLNil) alts)
substStructuralPremises _ _ _ _ _ _ _ _ _ [] _ _ PremisesEnd = PremisesEnd
substStructuralPremises sig c base g g' bk be rec result (MkDataFixAlt bs ps e : as) sub lsh (PremiseCons kinds (LogicalBranch de) rest) =
    let sl = SLCons bk be SLNil
        cut = plus base c
        k0 = shiftRArgN cut bk
        e0 = Closed.shiftEN cut be
        rec' = actTyAt Zero c sl rec
        depth = lamsLen base bs
        ihs = positionCount ps
        total = plus ihs depth
        fieldCtx = telCtx bs g
        rep = cohEvidence k0 e0
        fieldCtx' = telCtx (actLamBs Zero cut sl bs) g'
     in case actSubLamBs cut bk be bs of
            Refl -> case lamsLenSubst base cut rep bs of
                Refl -> case branchCutoffTransport base c bs ps of
                    Refl -> case lamsLenPlus base c bs of
                        Refl -> case telBaseK cut bk bs of
                            Refl -> case telBaseE cut be bs of
                                Refl -> case actShiftedTy Zero c total sl result of
                                    Refl -> case plusAssoc ihs depth c of
                                        Refl ->
                                            let fieldSub = telUnder sig cut g' k0 e0 bs sub
                                                fieldHit = telLsh sig cut rep g' e0 bs lsh
                                                ihSub = ihUnder sig c depth rec ihs fieldCtx' bk be fieldSub
                                                ihHit = ihLogicalHit sig c depth ihs rec' fieldCtx' be fieldHit
                                             in PremiseCons
                                                    (substStructuralFields sig cut g g' k0 e0 bs sub lsh kinds)
                                                    ( LogicalBranch
                                                        ( logicalHasTypeSubst
                                                            sig
                                                            L0
                                                            (plus total c)
                                                            (ihContext depth rec ihs fieldCtx)
                                                            (ihContext depth rec' ihs fieldCtx')
                                                            (shiftRArgN (plus total c) bk)
                                                            (Closed.shiftEN (plus total c) be)
                                                            e
                                                            ihSub
                                                            ihHit
                                                            de
                                                        )
                                                    )
                                                    (substStructuralPremises sig c base g g' bk be rec result as sub lsh rest)
