{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The step relation of the second kernel is stable under shift and under
coherent substitution (Note [Coherent replacements] in
"DHCore.Dep.Syntax"). The coercion of a retained match contains 'CoStep',
and the alternative that gets it moves it under binders, so the typing
lemmas need this stability.
-}
module DHCore.Dep.StepLemmas (
    shiftReflect (..),
    substReflect (..),
    allTagTmLenShift (..),
    allTagTmLenSubst (..),
    shiftCohRepl (..),
    shiftCohEvidence (..),
    substCohRepl (..),
    shiftUnreflect (..),
    shiftUnreflects (..),
    substUnreflect (..),
    substUnreflects (..),
    shiftCanonTm (..),
    shiftCall (..),
    shiftCallE (..),
    substCall (..),
    substCallE (..),
    substCanonTm (..),
    shiftApplyArgs (..),
    substApplyArgs (..),
    shiftApplyTyArgs (..),
    substApplyTyArgs (..),
    shiftTConSpineAcc (..),
    substTConSpineAcc (..),
    shiftTConSpine (..),
    substTConSpine (..),
    shiftTConSpineCast (..),
    substTConSpineCast (..),
    shiftApplyOrd (..),
    substApplyOrd (..),
    shiftKPushParams (..),
    substKPushParams (..),
    shiftKPushXs (..),
    substKPushXs (..),
    shiftKPushKos (..),
    substKPushKos (..),
    shiftKPushEs (..),
    substKPushEs (..),
    shiftPushXsOrdR (..),
    substPushXsOrdR (..),
    shiftPushEsOrdR (..),
    substPushEsOrdR (..),
    shiftPushKosOrdR (..),
    substPushKosOrdR (..),
    applyOrdSlotOrder (..),
    applySlotsFields (..),
    pushXsOrdRSlotOrder (..),
    pushKosOrdRSlotOrder (..),
    pushEsOrdRSlotOrder (..),
    shiftRevAppendTys (..),
    shiftRevTys (..),
    substRevAppendTys (..),
    substRevTys (..),
    shiftInstSlotAt (..),
    substInstSlotAt (..),
    shiftAllDRight (..),
    substAllDRight (..),
    shiftKFunRight (..),
    substKFunRight (..),
    shiftKCoFunRight (..),
    substKCoFunRight (..),
    shiftPiDRight (..),
    shiftPiDRightR (..),
    shiftCoArrRight (..),
    substPiDRight (..),
    substPiDRightR (..),
    substCoArrRight (..),
    shiftLamBody (..),
    substLamBody (..),
    shiftTLamBody (..),
    substTLamBody (..),
    shiftCoLamBody (..),
    substCoLamBody (..),
    shiftFixBody (..),
    substFixBody (..),
    lookupShiftE (..),
    lookupSubstE (..),
    shiftParamsKindU (..),
    shiftParamsU (..),
    shiftParamsListU (..),
    substParamsKindU (..),
    substParamsU (..),
    substParamsListU (..),
    lamShift (..),
    lamSubst (..),
    funSubMultShift (..),
    funSubMultSubst (..),
    shiftSlotMultsOk (..),
    substSlotMultsOk (..),
    shiftFieldMultsOk (..),
    substFieldMultsOk (..),
    readyShift (..),
    readySubst (..),
    shiftBranchAt (..),
    substBranchAt (..),
    shiftPackWitness (..),
    substPackWitness (..),
    shiftWitnessInst (..),
    substWitnessInst (..),
    shiftPackInst (..),
    substPackInst (..),
    shiftWitnessArms (..),
    substWitnessArms (..),
    shiftPackArms (..),
    substPackArms (..),
    shiftNestedArms (..),
    substNestedArms (..),
    shiftNestedPackArms (..),
    substNestedPackArms (..),
    shiftObservedArms (..),
    substObservedArms (..),
    shiftInstSizeSubDelay (..),
    substInstSizeSubDelay (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Ends
import DHCore.Dep.Lemmas
import DHCore.Dep.Params (
    shiftParamsDK (..),
    shiftParamsDTy (..),
    shiftParamsKindU (..),
    shiftParamsListU (..),
    shiftParamsU (..),
    shiftShiftArgs (..),
    shiftSubstArgs (..),
    shiftTyArgs (..),
    shiftUR (..),
    shiftUnreflect (..),
    shiftUnreflects (..),
    substParamsDUK (..),
    substParamsDUTy (..),
    substParamsKindU (..),
    substParamsListU (..),
    substParamsU (..),
    substTyArgs (..),
    substUnreflect (..),
    substUnreflects (..),
 )
import DHCore.Dep.PrimCase (branchAt (..))
import DHCore.Dep.Reflect (allTagTmLenShift (..), shiftCohEvidence (..), shiftCohRepl (..), shiftReflect (..))
import DHCore.Dep.Sig
import DHCore.Dep.Step (FunSubMult (..), LamValue (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (FieldMultsOk (..), SlotMultsOk (..), SlotsOk (..))
import DHCore.Type (thick)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | A coherent substitution moves into the type form of an expression.
See Note [Coherent replacements] in "DHCore.Dep.Syntax".
-}
substReflect ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    substTy c (cohEvidence k0 e0) (reflect e) :~: reflect (substE c (cohEvidence k0 e0) e)
substReflect _ _ _ (EMatch _) = Refl
substReflect _ _ _ EMultOne = Refl
substReflect _ _ _ EMultMany = Refl
substReflect c k0 e0 (EMultMul p q) = case substReflect c k0 e0 p of
    Refl -> case substReflect c k0 e0 q of
        Refl -> Refl
substReflect _ _ _ ESize0 = Refl
substReflect c k0 e0 (ESizeUp i) = case substReflect c k0 e0 i of
    Refl -> Refl
substReflect c k0 e0 (ESizeMax i j) = case substReflect c k0 e0 i of
    Refl -> case substReflect c k0 e0 j of
        Refl -> Refl
substReflect c k0 e0 (ESizeFin i) = case substReflect c k0 e0 i of
    Refl -> Refl
substReflect _ _ _ ESizeInfty = Refl
substReflect c k0 e0 (EVar x) = reflectVar k0 e0 (thick c x)
substReflect c k0 e0 (ECon d i ts ord xs kos es) = substReflectCon c k0 e0 d i ts ord xs kos es
substReflect _ _ _ (ELam _ _ _ _) = Refl
substReflect _ _ _ (ELit _) = Refl
substReflect _ _ _ (ESolo _) = Refl
substReflect _ _ _ (ECaseSolo _ _) = Refl
substReflect _ _ _ (ELamR _ _ _ _ _) = Refl
substReflect _ _ _ (EApp _ _) = Refl
substReflect _ _ _ (ETLam _ _ _) = Refl
substReflect _ _ _ (ETApp _ _) = Refl
substReflect _ _ _ (ECoLam _ _ _) = Refl
substReflect _ _ _ (ECoLamR _ _ _) = Refl
substReflect _ _ _ (ECoApp _ _) = Refl
substReflect _ _ _ (ECoAppR _ _) = Refl
substReflect _ _ _ (EPack _ _ _) = Refl
substReflect _ _ _ (EUnpack _ _ _ _ _) = Refl
substReflect _ _ _ (EPrivateField _ _ _) = Refl
substReflect _ _ _ (EObservedCase _ _ _ _ _) = Refl
substReflect _ _ _ (EObservedField _ _ _) = Refl
substReflect _ _ _ (EUnpackNested _ _ _ _) = Refl
substReflect _ _ _ (EUnpackCase _ _ _ _) = Refl
substReflect _ _ _ (EUnpackPack _ _ _ _ _) = Refl
substReflect _ _ _ (ECast _ _) = Refl
substReflect _ _ _ (ECastR _ _) = Refl
substReflect _ _ _ (ESubMult _ _) = Refl
substReflect _ _ _ (ESizeOrdLam _ _) = Refl
substReflect _ _ _ (ESizeSubLam _ _ _) = Refl
substReflect _ _ _ (ESizeOrdApp _ _) = Refl
substReflect _ _ _ (ESizeSubApp _ _) = Refl
substReflect _ _ _ (EDelay _ _ _ _) = Refl
substReflect _ _ _ (EForce _ _ _) = Refl
substReflect _ _ _ (ECoerceSize _ _) = Refl
substReflect _ _ _ (ECaseMatch _ _ _ _) = Refl
substReflect _ _ _ (EIntAdd _ _ _) = Refl
substReflect _ _ _ (ECaseLit _ _ _ _ _) = Refl
substReflect _ _ _ (ECase _ _ _ _) = Refl
substReflect _ _ _ (ECaseR _ _ _ _ _ _) = Refl
substReflect _ _ _ (ELet _ _ _ _) = Refl
substReflect _ _ _ (EFix _ _) = Refl
substReflect _ _ _ (ETy _) = Refl
substReflect _ _ _ (EAbsurd _ _) = Refl

-- | The variable case of 'substReflect'.
reflectVar ::
    foreach (k0 :: RArg) (e0 :: Expr) (m :: Maybe Nat) ->
    substVar (cohEvidence k0 e0) m :~: reflect (substEVar (cohEvidence k0 e0) m)
reflectVar _ _ Nothing = Refl
reflectVar _ _ (Just _) = Refl

-- | A substitution keeps the tag check for vanilla constructors.
allTagTmLenSubst ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (es :: List Expr) ->
    allTagTmLen ord (substEs c s es) :~: allTagTmLen ord es
allTagTmLenSubst _ _ [] [] = Refl
allTagTmLenSubst _ _ [] (_ : _) = Refl
allTagTmLenSubst _ _ (TagTy : _) _ = Refl
allTagTmLenSubst _ _ (TagTyK : _) _ = Refl
allTagTmLenSubst _ _ (TagTyArr : _) _ = Refl
allTagTmLenSubst _ _ (TagCo : _) _ = Refl
allTagTmLenSubst _ _ (TagPrim : _) _ = Refl
allTagTmLenSubst _ _ (TagTm : _) [] = Refl
allTagTmLenSubst c s (TagTm : ord) (_ : es) = allTagTmLenSubst c s ord es

-- | 'substReflect' on a list of expressions.
substReflects ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (es :: List Expr) ->
    substTys c (cohEvidence k0 e0) (reflects es) :~: reflects (substEs c (cohEvidence k0 e0) es)
substReflects _ _ _ [] = Refl
substReflects c k0 e0 (e : es) = case substReflect c k0 e0 e of
    Refl -> case substReflects c k0 e0 es of
        Refl -> Refl

-- | 'substReflect' on the dispatch of 'reflectCon'.
substReflectConFlag ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (b :: Bool) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (es :: List Expr) ->
    substTy c (cohEvidence k0 e0) (reflectConFlag b d i ts ord es)
        :~: reflectConFlag b d i (substTys c (cohEvidence k0 e0) ts) ord (substEs c (cohEvidence k0 e0) es)
substReflectConFlag c k0 e0 True _ _ _ _ es = case substReflects c k0 e0 es of
    Refl -> Refl
substReflectConFlag _ _ _ False _ _ _ _ _ = Refl

-- | 'substReflect' for a constructor.
substReflectCon ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substTy c (cohEvidence k0 e0) (reflectCon d i ts ord xs kos es)
        :~: reflectCon
                d
                i
                (substTys c (cohEvidence k0 e0) ts)
                ord
                (substTys c (cohEvidence k0 e0) xs)
                (substRArgs c (cohEvidence k0 e0) kos)
                (substEs c (cohEvidence k0 e0) es)
substReflectCon c k0 e0 d i ts ord [] [] es = case allTagTmLenSubst c (cohEvidence k0 e0) ord es of
    Refl -> substReflectConFlag c k0 e0 (allTagTmLen ord es) d i ts ord es
substReflectCon _ _ _ _ _ _ _ (_ : _) _ _ = Refl
substReflectCon _ _ _ _ _ _ _ [] (_ : _) _ = Refl

-- | A coherent substitution keeps coherent replacements coherent.
substCohRepl ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Co) (e :: Expr) ->
    substRepl c (cohEvidence k0 e0) (cohRepl k e)
        :~: cohRepl (substCo c (cohEvidence k0 e0) k) (substE c (cohEvidence k0 e0) e)
substCohRepl c k0 e0 _ e = case substReflect c k0 e0 e of
    Refl -> Refl

-- | A shift keeps the canonical form of a 'TTm'.
shiftCanonTm :: foreach (c :: Nat) (e :: Expr) -> reflect e :~: TTm e -> reflect (shiftE c e) :~: TTm (shiftE c e)
shiftCanonTm c e eq = case shiftReflect c e of
    Refl -> case eq of
        Refl -> Refl

-- | A coherent substitution keeps the canonical form of a 'TTm'.
substCanonTm ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    reflect e :~: TTm e ->
    reflect (substE c (cohEvidence k0 e0) e) :~: TTm (substE c (cohEvidence k0 e0) e)
substCanonTm c k0 e0 e eq = case substReflect c k0 e0 e of
    Refl -> case eq of
        Refl -> Refl

-- | A shift moves into an application to many arguments.
shiftApplyArgs ::
    foreach (c :: Nat) (f :: Expr) (es :: List Expr) ->
    shiftE c (applyArgs f es) :~: applyArgs (shiftE c f) (shiftEs c es)
shiftApplyArgs _ _ [] = Refl
shiftApplyArgs c f (e : es) = case shiftApplyArgs c (EApp f e) es of
    Refl -> Refl

-- | A substitution moves into an application to many arguments.
substApplyArgs ::
    foreach (c :: Nat) (s :: Repl) (f :: Expr) (es :: List Expr) ->
    substE c s (applyArgs f es) :~: applyArgs (substE c s f) (substEs c s es)
substApplyArgs _ _ _ [] = Refl
substApplyArgs c s f (e : es) = case substApplyArgs c s (EApp f e) es of
    Refl -> Refl

-- | A shift moves into a curried type application to many arguments.
shiftApplyTyArgs ::
    foreach (c :: Nat) (f :: Ty) (ts :: List Ty) ->
    shiftTy c (applyTyArgs f ts) :~: applyTyArgs (shiftTy c f) (shiftTys c ts)
shiftApplyTyArgs _ _ [] = Refl
shiftApplyTyArgs c f (t : ts) = shiftApplyTyArgs c (TApp f t) ts

-- | A substitution moves into a curried type application to many arguments.
substApplyTyArgs ::
    foreach (c :: Nat) (s :: Repl) (f :: Ty) (ts :: List Ty) ->
    substTy c s (applyTyArgs f ts) :~: applyTyArgs (substTy c s f) (substTys c s ts)
substApplyTyArgs _ _ _ [] = Refl
substApplyTyArgs c s f (t : ts) = substApplyTyArgs c s (TApp f t) ts

-- | A shift moves into 'tConSpineAcc' when it finds a constructor spine.
shiftTConSpineAcc ::
    foreach (c :: Nat) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsConSpine d ts ->
    tConSpineAcc (shiftTy c u) (shiftTys c acc) :~: IsConSpine d (shiftTys c ts)
shiftTConSpineAcc _ (TCon _) _ Refl = Refl
shiftTConSpineAcc c (TApp f a) acc eq = shiftTConSpineAcc c f (a : acc) eq
shiftTConSpineAcc _ (TVar _) _ eq = case eq of {}
shiftTConSpineAcc _ TMatchability _ eq = case eq of {}
shiftTConSpineAcc _ TMultiplicity _ eq = case eq of {}
shiftTConSpineAcc _ TMultOne _ eq = case eq of {}
shiftTConSpineAcc _ TMultMany _ eq = case eq of {}
shiftTConSpineAcc _ (TMultMul _ _) _ eq = case eq of {}
shiftTConSpineAcc _ TSize _ eq = case eq of {}
shiftTConSpineAcc _ TExtSize _ eq = case eq of {}
shiftTConSpineAcc _ TSize0 _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeUp _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeMax _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeFin _) _ eq = case eq of {}
shiftTConSpineAcc _ TSizeInfty _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeLt _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeLe _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeSub _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TDelayed _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSizeArr _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TPrim _) _ eq = case eq of {}
shiftTConSpineAcc _ (TSolo _) _ eq = case eq of {}
shiftTConSpineAcc _ (THidden _) _ eq = case eq of {}
shiftTConSpineAcc _ (TFam _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TExists _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TArr _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TAll _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TPi _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCoArr _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCoArrR _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCast _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCApp _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TPro _ _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TTm _) _ eq = case eq of {}

-- | A substitution moves into 'tConSpineAcc' when it finds a constructor spine.
substTConSpineAcc ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsConSpine d ts ->
    tConSpineAcc (substTy c s u) (substTys c s acc) :~: IsConSpine d (substTys c s ts)
substTConSpineAcc _ _ (TCon _) _ Refl = Refl
substTConSpineAcc c s (TApp f a) acc eq = substTConSpineAcc c s f (a : acc) eq
substTConSpineAcc _ _ (TVar _) _ eq = case eq of {}
substTConSpineAcc _ _ TMatchability _ eq = case eq of {}
substTConSpineAcc _ _ TMultiplicity _ eq = case eq of {}
substTConSpineAcc _ _ TMultOne _ eq = case eq of {}
substTConSpineAcc _ _ TMultMany _ eq = case eq of {}
substTConSpineAcc _ _ (TMultMul _ _) _ eq = case eq of {}
substTConSpineAcc _ _ TSize _ eq = case eq of {}
substTConSpineAcc _ _ TExtSize _ eq = case eq of {}
substTConSpineAcc _ _ TSize0 _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeUp _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeMax _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeFin _) _ eq = case eq of {}
substTConSpineAcc _ _ TSizeInfty _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeLt _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeLe _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeSub _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TDelayed _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSizeArr _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TPrim _) _ eq = case eq of {}
substTConSpineAcc _ _ (TSolo _) _ eq = case eq of {}
substTConSpineAcc _ _ (THidden _) _ eq = case eq of {}
substTConSpineAcc _ _ (TFam _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TExists _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TArr _ _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TAll _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TPi _ _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCoArr _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCoArrR _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCast _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCApp _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TPro _ _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TTm _) _ eq = case eq of {}

-- | A shift moves into 'tConSpine' when it finds a constructor spine.
shiftTConSpine ::
    foreach (c :: Nat) (u :: Ty) ->
    tConSpine u :~: IsConSpine d ts ->
    tConSpine (shiftTy c u) :~: IsConSpine d (shiftTys c ts)
shiftTConSpine c u eq = shiftTConSpineAcc c u [] eq

-- | A substitution moves into 'tConSpine' when it finds a constructor spine.
substTConSpine ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) ->
    tConSpine u :~: IsConSpine d ts ->
    tConSpine (substTy c s u) :~: IsConSpine d (substTys c s ts)
substTConSpine c s u eq = substTConSpineAcc c s u [] eq

-- | A shift keeps 'IsCastSpine'.
shiftTConSpineCastAcc ::
    foreach (c :: Nat) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsCastSpine ->
    tConSpineAcc (shiftTy c u) (shiftTys c acc) :~: IsCastSpine
shiftTConSpineCastAcc _ (TCast _ _) _ Refl = Refl
shiftTConSpineCastAcc _ (TCApp _ _) _ Refl = Refl
shiftTConSpineCastAcc _ (THidden _) _ Refl = Refl
shiftTConSpineCastAcc _ (TFam _ _) _ Refl = Refl
shiftTConSpineCastAcc c (TApp f a) acc eq = shiftTConSpineCastAcc c f (a : acc) eq
shiftTConSpineCastAcc _ (TCon _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TVar _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TMatchability _ eq = case eq of {}
shiftTConSpineCastAcc _ TMultiplicity _ eq = case eq of {}
shiftTConSpineCastAcc _ TMultOne _ eq = case eq of {}
shiftTConSpineCastAcc _ TMultMany _ eq = case eq of {}
shiftTConSpineCastAcc _ (TMultMul _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TSize _ eq = case eq of {}
shiftTConSpineCastAcc _ TExtSize _ eq = case eq of {}
shiftTConSpineCastAcc _ TSize0 _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeUp _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeMax _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeFin _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TSizeInfty _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeLt _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeLe _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeSub _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TDelayed _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSizeArr _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPrim _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TSolo _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TExists _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TArr _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TAll _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPi _ _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TCoArr _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TCoArrR _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPro _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TTm _) _ eq = case eq of {}

-- | A substitution keeps 'IsCastSpine'.
substTConSpineCastAcc ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsCastSpine ->
    tConSpineAcc (substTy c s u) (substTys c s acc) :~: IsCastSpine
substTConSpineCastAcc _ _ (TCast _ _) _ Refl = Refl
substTConSpineCastAcc _ _ (TCApp _ _) _ Refl = Refl
substTConSpineCastAcc _ _ (THidden _) _ Refl = Refl
substTConSpineCastAcc _ _ (TFam _ _) _ Refl = Refl
substTConSpineCastAcc c s (TApp f a) acc eq = substTConSpineCastAcc c s f (a : acc) eq
substTConSpineCastAcc _ _ (TCon _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TVar _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TMatchability _ eq = case eq of {}
substTConSpineCastAcc _ _ TMultiplicity _ eq = case eq of {}
substTConSpineCastAcc _ _ TMultOne _ eq = case eq of {}
substTConSpineCastAcc _ _ TMultMany _ eq = case eq of {}
substTConSpineCastAcc _ _ (TMultMul _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TSize _ eq = case eq of {}
substTConSpineCastAcc _ _ TExtSize _ eq = case eq of {}
substTConSpineCastAcc _ _ TSize0 _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeUp _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeMax _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeFin _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TSizeInfty _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeLt _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeLe _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeSub _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TDelayed _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSizeArr _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPrim _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TSolo _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TExists _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TArr _ _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TAll _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPi _ _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TCoArr _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TCoArrR _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPro _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TTm _) _ eq = case eq of {}

-- | A shift keeps 'IsCastSpine' on 'tConSpine'.
shiftTConSpineCast ::
    foreach (c :: Nat) (u :: Ty) ->
    tConSpine u :~: IsCastSpine ->
    tConSpine (shiftTy c u) :~: IsCastSpine
shiftTConSpineCast c u eq = shiftTConSpineCastAcc c u [] eq

-- | A substitution keeps 'IsCastSpine' on 'tConSpine'.
substTConSpineCast ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) ->
    tConSpine u :~: IsCastSpine ->
    tConSpine (substTy c s u) :~: IsCastSpine
substTConSpineCast c s u eq = substTConSpineCastAcc c s u [] eq

-- | A shift moves into the tagged application of an alternative.
shiftApplyOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftE c (applyOrd ord f xs kos es)
        :~: applyOrd ord (shiftE c f) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftApplyOrd _ [] _ _ _ _ = Refl
shiftApplyOrd c (TagTy : ord) f (x : xs) kos es = case shiftApplyOrd c ord (ETApp f x) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTy : _) _ [] _ _ = Refl
shiftApplyOrd c (TagTyK : ord) f (x : xs) kos es = case shiftApplyOrd c ord (ETApp f x) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTyK : _) _ [] _ _ = Refl
shiftApplyOrd c (TagTyArr : ord) f (x : xs) kos es = case shiftApplyOrd c ord (ETApp f x) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTyArr : _) _ [] _ _ = Refl
shiftApplyOrd c (TagCo : ord) f xs (RANom k : kos) es = case shiftApplyOrd c ord (ECoApp f k) xs kos es of
    Refl -> Refl
shiftApplyOrd c (TagCo : ord) f xs (RARep k : kos) es = case shiftApplyOrd c ord (ECoAppR f k) xs kos es of
    Refl -> Refl
shiftApplyOrd c (TagCo : ord) f xs (RAPhant t _ : kos) es = case shiftApplyOrd c ord (ECoAppR f (RCoRefl t)) xs kos es of
    Refl -> Refl
shiftApplyOrd c (TagCo : ord) f xs (RASizeOrd ev : kos) es = case shiftApplyOrd c ord (ESizeOrdApp f ev) xs kos es of
    Refl -> Refl
shiftApplyOrd c (TagCo : ord) f xs (RASizeSub ev : kos) es = case shiftApplyOrd c ord (ESizeSubApp f ev) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagCo : _) _ _ [] _ = Refl
shiftApplyOrd c (TagPrim : ord) f xs kos (e : es) = case shiftApplyOrd c ord (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es of
    Refl -> case shiftShiftE (LEZero :: LE Zero c) e of Refl -> Refl
shiftApplyOrd _ (TagPrim : _) _ _ _ [] = Refl
shiftApplyOrd c (TagTm : ord) f xs kos (e : es) = case shiftApplyOrd c ord (EApp f e) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTm : _) _ _ _ [] = Refl

-- | A substitution moves into the tagged application of an alternative.
substApplyOrd ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substE c s (applyOrd ord f xs kos es)
        :~: applyOrd ord (substE c s f) (substTys c s xs) (substRArgs c s kos) (substEs c s es)
substApplyOrd _ _ [] _ _ _ _ = Refl
substApplyOrd c s (TagTy : ord) f (x : xs) kos es = case substApplyOrd c s ord (ETApp f x) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTy : _) _ [] _ _ = Refl
substApplyOrd c s (TagTyK : ord) f (x : xs) kos es = case substApplyOrd c s ord (ETApp f x) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTyK : _) _ [] _ _ = Refl
substApplyOrd c s (TagTyArr : ord) f (x : xs) kos es = case substApplyOrd c s ord (ETApp f x) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTyArr : _) _ [] _ _ = Refl
substApplyOrd c s (TagCo : ord) f xs (RANom k : kos) es = case substApplyOrd c s ord (ECoApp f k) xs kos es of
    Refl -> Refl
substApplyOrd c s (TagCo : ord) f xs (RARep k : kos) es = case substApplyOrd c s ord (ECoAppR f k) xs kos es of
    Refl -> Refl
substApplyOrd c s (TagCo : ord) f xs (RAPhant t _ : kos) es = case substApplyOrd c s ord (ECoAppR f (RCoRefl t)) xs kos es of
    Refl -> Refl
substApplyOrd c s (TagCo : ord) f xs (RASizeOrd ev : kos) es = case substApplyOrd c s ord (ESizeOrdApp f ev) xs kos es of
    Refl -> Refl
substApplyOrd c s (TagCo : ord) f xs (RASizeSub ev : kos) es = case substApplyOrd c s ord (ESizeSubApp f ev) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagCo : _) _ _ [] _ = Refl
substApplyOrd c s (TagPrim : ord) f xs kos (e : es) = case substApplyOrd c s ord (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es of
    Refl -> case shiftSubstE Zero c LEZero s e of Refl -> Refl
substApplyOrd _ _ (TagPrim : _) _ _ _ [] = Refl
substApplyOrd c s (TagTm : ord) f xs kos (e : es) = case substApplyOrd c s ord (EApp f e) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTm : _) _ _ _ [] = Refl

-- | A shift moves into 'kpushParams'.
shiftKPushParams ::
    foreach (c :: Nat) (ks :: List Kind) (co :: Co) (acc :: Co) (i :: Nat) ->
    shiftCo c (kpushParams ks co acc i) :~: kpushParams ks (shiftCo c co) (shiftCo c acc) i
shiftKPushParams _ [] _ _ _ = Refl
shiftKPushParams c (_ : ks) co acc i = shiftKPushParams c ks co (CoInst acc (CoNth i co)) (Succ i)

-- | A substitution moves into 'kpushParams'.
substKPushParams ::
    foreach (c :: Nat) (s :: Repl) (ks :: List Kind) (co :: Co) (acc :: Co) (i :: Nat) ->
    substCo c s (kpushParams ks co acc i) :~: kpushParams ks (substCo c s co) (substCo c s acc) i
substKPushParams _ _ [] _ _ _ = Refl
substKPushParams c s (_ : ks) co acc i = substKPushParams c s ks co (CoInst acc (CoNth i co)) (Succ i)

-- | A shift moves into 'kpushCoNom'.
shiftKPushCoNom :: foreach (c :: Nat) (acc :: Co) (ko :: RArg) -> shiftRArg c (kpushCoNom acc ko) :~: kpushCoNom (shiftCo c acc) (shiftRArg c ko)
shiftKPushCoNom _ _ (RANom _) = Refl
shiftKPushCoNom _ _ (RARep _) = Refl
shiftKPushCoNom _ _ (RAPhant _ _) = Refl
shiftKPushCoNom _ _ (RASizeOrd _) = Refl
shiftKPushCoNom _ _ (RASizeSub _) = Refl

-- | A substitution moves into 'kpushCoNom'.
substKPushCoNom :: foreach (c :: Nat) (s :: Repl) (acc :: Co) (ko :: RArg) -> substRArg c s (kpushCoNom acc ko) :~: kpushCoNom (substCo c s acc) (substRArg c s ko)
substKPushCoNom _ _ _ (RANom _) = Refl
substKPushCoNom _ _ _ (RARep _) = Refl
substKPushCoNom _ _ _ (RAPhant _ _) = Refl
substKPushCoNom _ _ _ (RASizeOrd _) = Refl
substKPushCoNom _ _ _ (RASizeSub _) = Refl

-- | A shift moves into 'kpushCoRep'.
shiftKPushCoRep :: foreach (c :: Nat) (acc :: Co) (ko :: RArg) -> shiftRArg c (kpushCoRep acc ko) :~: kpushCoRep (shiftCo c acc) (shiftRArg c ko)
shiftKPushCoRep _ _ (RANom _) = Refl
shiftKPushCoRep _ _ (RARep _) = Refl
shiftKPushCoRep _ _ (RAPhant _ _) = Refl
shiftKPushCoRep _ _ (RASizeOrd _) = Refl
shiftKPushCoRep _ _ (RASizeSub _) = Refl

-- | A substitution moves into 'kpushCoRep'.
substKPushCoRep :: foreach (c :: Nat) (s :: Repl) (acc :: Co) (ko :: RArg) -> substRArg c s (kpushCoRep acc ko) :~: kpushCoRep (substCo c s acc) (substRArg c s ko)
substKPushCoRep _ _ _ (RANom _) = Refl
substKPushCoRep _ _ _ (RARep _) = Refl
substKPushCoRep _ _ _ (RAPhant _ _) = Refl
substKPushCoRep _ _ _ (RASizeOrd _) = Refl
substKPushCoRep _ _ _ (RASizeSub _) = Refl

-- | A shift moves into 'kpushCoSizeOrd'.
shiftKPushCoSizeOrd :: foreach (c :: Nat) (acc :: Co) (ko :: RArg) -> shiftRArg c (kpushCoSizeOrd acc ko) :~: kpushCoSizeOrd (shiftCo c acc) (shiftRArg c ko)
shiftKPushCoSizeOrd _ _ (RANom _) = Refl
shiftKPushCoSizeOrd _ _ (RARep _) = Refl
shiftKPushCoSizeOrd _ _ (RAPhant _ _) = Refl
shiftKPushCoSizeOrd _ _ (RASizeOrd _) = Refl
shiftKPushCoSizeOrd _ _ (RASizeSub _) = Refl

-- | A substitution moves into 'kpushCoSizeOrd'.
substKPushCoSizeOrd :: foreach (c :: Nat) (s :: Repl) (acc :: Co) (ko :: RArg) -> substRArg c s (kpushCoSizeOrd acc ko) :~: kpushCoSizeOrd (substCo c s acc) (substRArg c s ko)
substKPushCoSizeOrd _ _ _ (RANom _) = Refl
substKPushCoSizeOrd _ _ _ (RARep _) = Refl
substKPushCoSizeOrd _ _ _ (RAPhant _ _) = Refl
substKPushCoSizeOrd _ _ _ (RASizeOrd _) = Refl
substKPushCoSizeOrd _ _ _ (RASizeSub _) = Refl

-- | A shift moves into 'kpushNextEq'.
shiftKPushNextEq :: foreach (c :: Nat) (acc :: Co) (ko :: RArg) -> shiftCo c (kpushNextEq acc ko) :~: kpushNextEq (shiftCo c acc) (shiftRArg c ko)
shiftKPushNextEq _ _ (RANom _) = Refl
shiftKPushNextEq _ _ (RARep _) = Refl
shiftKPushNextEq _ _ (RAPhant _ _) = Refl
shiftKPushNextEq _ _ (RASizeOrd _) = Refl
shiftKPushNextEq _ _ (RASizeSub _) = Refl

-- | A substitution moves into 'kpushNextEq'.
substKPushNextEq :: foreach (c :: Nat) (s :: Repl) (acc :: Co) (ko :: RArg) -> substCo c s (kpushNextEq acc ko) :~: kpushNextEq (substCo c s acc) (substRArg c s ko)
substKPushNextEq _ _ _ (RANom _) = Refl
substKPushNextEq _ _ _ (RARep _) = Refl
substKPushNextEq _ _ _ (RAPhant _ _) = Refl
substKPushNextEq _ _ _ (RASizeOrd _) = Refl
substKPushNextEq _ _ _ (RASizeSub _) = Refl

-- | A shift moves into 'kpushXs'.
shiftKPushXs ::
    foreach (c :: Nat) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftTys c (kpushXs slots acc xs kos es) :~: kpushXs slots (shiftCo c acc) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftKPushXs _ [] _ _ _ _ = Refl
shiftKPushXs c (SEx KType : slots) acc (x : xs) kos es = case shiftKPushXs c slots (CoInst acc (CoRefl x)) xs kos es of Refl -> Refl
shiftKPushXs c (SEx (KUnboxed _) : slots) acc (x : xs) kos es = case shiftKPushXs c slots (CoInst acc (CoRefl x)) xs kos es of Refl -> Refl
shiftKPushXs _ (SEx KType : _) _ [] _ _ = Refl
shiftKPushXs _ (SEx (KUnboxed _) : _) _ [] _ _ = Refl
shiftKPushXs c (SEx (KTy _) : slots) acc (x : xs) kos es = case shiftUnreflect c x of
    Refl -> case shiftKPushXs c slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es of Refl -> Refl
shiftKPushXs _ (SEx (KTy _) : _) _ [] _ _ = Refl
shiftKPushXs c (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = case shiftKPushXs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
shiftKPushXs _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushXs c (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = case shiftKPushXs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
shiftKPushXs _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushXs c (SEq _ : slots) acc xs (ko : kos) es = case shiftKPushNextEq c acc ko of
    Refl -> shiftKPushXs c slots (kpushNextEq acc ko) xs kos es
shiftKPushXs _ (SEq _ : _) _ _ [] _ = Refl
shiftKPushXs c (SEqR _ : slots) acc xs (_ : kos) es = shiftKPushXs c slots (CoCod (CoCod acc)) xs kos es
shiftKPushXs _ (SEqR _ : _) _ _ [] _ = Refl
shiftKPushXs c (SPrimField _ : slots) acc xs kos (_ : es) = shiftKPushXs c slots acc xs kos es
shiftKPushXs _ (SPrimField _ : _) _ _ _ [] = Refl
shiftKPushXs c (SSizeOrd _ _ _ _ : slots) acc xs (_ : kos) es = shiftKPushXs c slots (CoSizeArrCod acc) xs kos es
shiftKPushXs _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
shiftKPushXs c (SField _ _ : slots) acc xs kos (e : es) = case shiftReflect c e of
    Refl -> shiftKPushXs c slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es
shiftKPushXs _ (SField _ _ : _) _ _ _ [] = Refl

-- | A coherent substitution moves into 'kpushXs'.
substKPushXs ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substTys c (cohEvidence k0 e0) (kpushXs slots acc xs kos es)
        :~: kpushXs slots (substCo c (cohEvidence k0 e0) acc) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
substKPushXs _ _ _ _ [] _ _ _ _ = Refl
substKPushXs c k0 e0 ur (SEx KType : slots) acc (x : xs) kos es = case substKPushXs c k0 e0 ur slots (CoInst acc (CoRefl x)) xs kos es of Refl -> Refl
substKPushXs c k0 e0 ur (SEx (KUnboxed _) : slots) acc (x : xs) kos es = case substKPushXs c k0 e0 ur slots (CoInst acc (CoRefl x)) xs kos es of Refl -> Refl
substKPushXs _ _ _ _ (SEx KType : _) _ [] _ _ = Refl
substKPushXs _ _ _ _ (SEx (KUnboxed _) : _) _ [] _ _ = Refl
substKPushXs c k0 e0 ur (SEx (KTy _) : slots) acc (x : xs) kos es = case substUnreflect c k0 e0 x ur of
    Refl -> case substKPushXs c k0 e0 ur slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es of Refl -> Refl
substKPushXs _ _ _ _ (SEx (KTy _) : _) _ [] _ _ = Refl
substKPushXs c k0 e0 ur (SEx (KFun _ _ _) : slots) acc (x : xs) kos es =
    case substKPushXs c k0 e0 ur slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
substKPushXs _ _ _ _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
substKPushXs c k0 e0 ur (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es =
    case substKPushXs c k0 e0 ur slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es of Refl -> Refl
substKPushXs _ _ _ _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
substKPushXs c k0 e0 ur (SEq _ : slots) acc xs (ko : kos) es = case substKPushNextEq c (cohEvidence k0 e0) acc ko of
    Refl -> substKPushXs c k0 e0 ur slots (kpushNextEq acc ko) xs kos es
substKPushXs _ _ _ _ (SEq _ : _) _ _ [] _ = Refl
substKPushXs c k0 e0 ur (SEqR _ : slots) acc xs (_ : kos) es = substKPushXs c k0 e0 ur slots (CoCod (CoCod acc)) xs kos es
substKPushXs _ _ _ _ (SEqR _ : _) _ _ [] _ = Refl
substKPushXs c k0 e0 ur (SPrimField _ : slots) acc xs kos (_ : es) = substKPushXs c k0 e0 ur slots acc xs kos es
substKPushXs _ _ _ _ (SPrimField _ : _) _ _ _ [] = Refl
substKPushXs c k0 e0 ur (SSizeOrd _ _ _ _ : slots) acc xs (_ : kos) es = substKPushXs c k0 e0 ur slots (CoSizeArrCod acc) xs kos es
substKPushXs _ _ _ _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
substKPushXs c k0 e0 ur (SField _ _ : slots) acc xs kos (e : es) = case substReflect c k0 e0 e of
    Refl -> substKPushXs c k0 e0 ur slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es
substKPushXs _ _ _ _ (SField _ _ : _) _ _ _ [] = Refl

-- | A shift moves into 'kpushKos'.
shiftKPushKos ::
    foreach (c :: Nat) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftRArgs c (kpushKos slots acc xs kos es) :~: kpushKos slots (shiftCo c acc) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftKPushKos _ [] _ _ _ _ = Refl
shiftKPushKos c (SEx KType : slots) acc (x : xs) kos es = shiftKPushKos c slots (CoInst acc (CoRefl x)) xs kos es
shiftKPushKos c (SEx (KUnboxed _) : slots) acc (x : xs) kos es = shiftKPushKos c slots (CoInst acc (CoRefl x)) xs kos es
shiftKPushKos _ (SEx KType : _) _ [] _ _ = Refl
shiftKPushKos _ (SEx (KUnboxed _) : _) _ [] _ _ = Refl
shiftKPushKos c (SEx (KTy _) : slots) acc (x : xs) kos es = shiftKPushKos c slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es
shiftKPushKos _ (SEx (KTy _) : _) _ [] _ _ = Refl
shiftKPushKos c (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = shiftKPushKos c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushKos _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushKos c (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = shiftKPushKos c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushKos _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushKos c (SEq _ : slots) acc xs (ko : kos) es = case shiftKPushCoNom c acc ko of
    Refl -> case shiftKPushNextEq c acc ko of
        Refl -> case shiftKPushKos c slots (kpushNextEq acc ko) xs kos es of Refl -> Refl
shiftKPushKos _ (SEq _ : _) _ _ [] _ = Refl
shiftKPushKos c (SEqR _ : slots) acc xs (ko : kos) es = case shiftKPushCoRep c acc ko of
    Refl -> case shiftKPushKos c slots (CoCod (CoCod acc)) xs kos es of Refl -> Refl
shiftKPushKos _ (SEqR _ : _) _ _ [] _ = Refl
shiftKPushKos c (SPrimField _ : slots) acc xs kos (_ : es) = shiftKPushKos c slots acc xs kos es
shiftKPushKos _ (SPrimField _ : _) _ _ _ [] = Refl
shiftKPushKos c (SSizeOrd _ _ _ _ : slots) acc xs (ko : kos) es = case shiftKPushCoSizeOrd c acc ko of
    Refl -> case shiftKPushKos c slots (CoSizeArrCod acc) xs kos es of Refl -> Refl
shiftKPushKos _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
shiftKPushKos c (SField _ _ : slots) acc xs kos (e : es) = case shiftReflect c e of
    Refl -> shiftKPushKos c slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es
shiftKPushKos _ (SField _ _ : _) _ _ _ [] = Refl

-- | A coherent substitution moves into 'kpushKos'.
substKPushKos ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substRArgs c (cohEvidence k0 e0) (kpushKos slots acc xs kos es)
        :~: kpushKos slots (substCo c (cohEvidence k0 e0) acc) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
substKPushKos _ _ _ [] _ _ _ _ = Refl
substKPushKos c k0 e0 (SEx KType : slots) acc (x : xs) kos es = substKPushKos c k0 e0 slots (CoInst acc (CoRefl x)) xs kos es
substKPushKos c k0 e0 (SEx (KUnboxed _) : slots) acc (x : xs) kos es = substKPushKos c k0 e0 slots (CoInst acc (CoRefl x)) xs kos es
substKPushKos _ _ _ (SEx KType : _) _ [] _ _ = Refl
substKPushKos _ _ _ (SEx (KUnboxed _) : _) _ [] _ _ = Refl
substKPushKos c k0 e0 (SEx (KTy _) : slots) acc (x : xs) kos es = substKPushKos c k0 e0 slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es
substKPushKos _ _ _ (SEx (KTy _) : _) _ [] _ _ = Refl
substKPushKos c k0 e0 (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = substKPushKos c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushKos _ _ _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
substKPushKos c k0 e0 (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = substKPushKos c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushKos _ _ _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
substKPushKos c k0 e0 (SEq _ : slots) acc xs (ko : kos) es = case substKPushCoNom c (cohEvidence k0 e0) acc ko of
    Refl -> case substKPushNextEq c (cohEvidence k0 e0) acc ko of
        Refl -> case substKPushKos c k0 e0 slots (kpushNextEq acc ko) xs kos es of Refl -> Refl
substKPushKos _ _ _ (SEq _ : _) _ _ [] _ = Refl
substKPushKos c k0 e0 (SEqR _ : slots) acc xs (ko : kos) es = case substKPushCoRep c (cohEvidence k0 e0) acc ko of
    Refl -> case substKPushKos c k0 e0 slots (CoCod (CoCod acc)) xs kos es of Refl -> Refl
substKPushKos _ _ _ (SEqR _ : _) _ _ [] _ = Refl
substKPushKos c k0 e0 (SPrimField _ : slots) acc xs kos (_ : es) = substKPushKos c k0 e0 slots acc xs kos es
substKPushKos _ _ _ (SPrimField _ : _) _ _ _ [] = Refl
substKPushKos c k0 e0 (SSizeOrd _ _ _ _ : slots) acc xs (ko : kos) es = case substKPushCoSizeOrd c (cohEvidence k0 e0) acc ko of
    Refl -> case substKPushKos c k0 e0 slots (CoSizeArrCod acc) xs kos es of Refl -> Refl
substKPushKos _ _ _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
substKPushKos c k0 e0 (SField _ _ : slots) acc xs kos (e : es) = case substReflect c k0 e0 e of
    Refl -> substKPushKos c k0 e0 slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es
substKPushKos _ _ _ (SField _ _ : _) _ _ _ [] = Refl

-- | A shift moves into 'kpushEs'.
shiftKPushEs ::
    foreach (c :: Nat) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftEs c (kpushEs slots acc xs kos es) :~: kpushEs slots (shiftCo c acc) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftKPushEs _ [] _ _ _ _ = Refl
shiftKPushEs c (SEx KType : slots) acc (x : xs) kos es = shiftKPushEs c slots (CoInst acc (CoRefl x)) xs kos es
shiftKPushEs c (SEx (KUnboxed _) : slots) acc (x : xs) kos es = shiftKPushEs c slots (CoInst acc (CoRefl x)) xs kos es
shiftKPushEs _ (SEx KType : _) _ [] _ _ = Refl
shiftKPushEs _ (SEx (KUnboxed _) : _) _ [] _ _ = Refl
shiftKPushEs c (SEx (KTy _) : slots) acc (x : xs) kos es = shiftKPushEs c slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es
shiftKPushEs _ (SEx (KTy _) : _) _ [] _ _ = Refl
shiftKPushEs c (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = shiftKPushEs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushEs _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushEs c (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = shiftKPushEs c slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
shiftKPushEs _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
shiftKPushEs c (SEq _ : slots) acc xs (ko : kos) es = case shiftKPushNextEq c acc ko of
    Refl -> shiftKPushEs c slots (kpushNextEq acc ko) xs kos es
shiftKPushEs _ (SEq _ : _) _ _ [] _ = Refl
shiftKPushEs c (SEqR _ : slots) acc xs (_ : kos) es = shiftKPushEs c slots (CoCod (CoCod acc)) xs kos es
shiftKPushEs _ (SEqR _ : _) _ _ [] _ = Refl
shiftKPushEs c (SPrimField _ : slots) acc xs kos (_ : es) = case shiftKPushEs c slots acc xs kos es of Refl -> Refl
shiftKPushEs _ (SPrimField _ : _) _ _ _ [] = Refl
shiftKPushEs c (SSizeOrd _ _ _ _ : slots) acc xs (_ : kos) es = shiftKPushEs c slots (CoSizeArrCod acc) xs kos es
shiftKPushEs _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
shiftKPushEs c (SField _ _ : slots) acc xs kos (e : es) = case shiftReflect c e of
    Refl -> case shiftKPushEs c slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es of Refl -> Refl
shiftKPushEs _ (SField _ _ : _) _ _ _ [] = Refl

-- | A coherent substitution moves into 'kpushEs'.
substKPushEs ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (slots :: List Slot) (acc :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    substEs c (cohEvidence k0 e0) (kpushEs slots acc xs kos es)
        :~: kpushEs slots (substCo c (cohEvidence k0 e0) acc) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
substKPushEs _ _ _ [] _ _ _ _ = Refl
substKPushEs c k0 e0 (SEx KType : slots) acc (x : xs) kos es = substKPushEs c k0 e0 slots (CoInst acc (CoRefl x)) xs kos es
substKPushEs c k0 e0 (SEx (KUnboxed _) : slots) acc (x : xs) kos es = substKPushEs c k0 e0 slots (CoInst acc (CoRefl x)) xs kos es
substKPushEs _ _ _ (SEx KType : _) _ [] _ _ = Refl
substKPushEs _ _ _ (SEx (KUnboxed _) : _) _ [] _ _ = Refl
substKPushEs c k0 e0 (SEx (KTy _) : slots) acc (x : xs) kos es = substKPushEs c k0 e0 slots (CoInst acc (CoGRefl x (CoKindDom (KCoAllDom (RCoSub acc))))) xs kos es
substKPushEs _ _ _ (SEx (KTy _) : _) _ [] _ _ = Refl
substKPushEs c k0 e0 (SEx (KFun _ _ _) : slots) acc (x : xs) kos es = substKPushEs c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushEs _ _ _ (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
substKPushEs c k0 e0 (SEx (KCoFun _ _ _) : slots) acc (x : xs) kos es = substKPushEs c k0 e0 slots (CoInst acc (CoGReflFun x (KCoAllDom (RCoSub acc)))) xs kos es
substKPushEs _ _ _ (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
substKPushEs c k0 e0 (SEq _ : slots) acc xs (ko : kos) es = case substKPushNextEq c (cohEvidence k0 e0) acc ko of
    Refl -> substKPushEs c k0 e0 slots (kpushNextEq acc ko) xs kos es
substKPushEs _ _ _ (SEq _ : _) _ _ [] _ = Refl
substKPushEs c k0 e0 (SEqR _ : slots) acc xs (_ : kos) es = substKPushEs c k0 e0 slots (CoCod (CoCod acc)) xs kos es
substKPushEs _ _ _ (SEqR _ : _) _ _ [] _ = Refl
substKPushEs c k0 e0 (SPrimField _ : slots) acc xs kos (_ : es) = case substKPushEs c k0 e0 slots acc xs kos es of Refl -> Refl
substKPushEs _ _ _ (SPrimField _ : _) _ _ _ [] = Refl
substKPushEs c k0 e0 (SSizeOrd _ _ _ _ : slots) acc xs (_ : kos) es = substKPushEs c k0 e0 slots (CoSizeArrCod acc) xs kos es
substKPushEs _ _ _ (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
substKPushEs c k0 e0 (SField _ _ : slots) acc xs kos (e : es) = case substReflect c k0 e0 e of
    Refl -> case substKPushEs c k0 e0 slots (CoInstR acc (CoGRefl (reflect e) (CoPiDom acc))) xs kos es of Refl -> Refl
substKPushEs _ _ _ (SField _ _ : _) _ _ _ [] = Refl

-- | A shift moves into the tagged existentials of a representationally pushed constructor.
shiftPushXsOrdR ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftTys c (pushXsOrdR ord j rco xs k xs0 kos0 es0)
        :~: pushXsOrdR ord j (shiftRCo c rco) (shiftTys c xs) k (shiftTys c xs0) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushXsOrdR _ [] _ _ _ _ _ _ _ = Refl
shiftPushXsOrdR c (TagTy : ord) j rco (_ : xs) k xs0 kos0 es0 = case shiftPushXsOrdR c ord j rco xs k xs0 kos0 es0 of
    Refl -> Refl
shiftPushXsOrdR c (TagTy : ord) j rco [] k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco [] k xs0 kos0 es0
shiftPushXsOrdR c (TagTyK : ord) j rco (x : xs) k xs0 kos0 es0 = case shiftUnreflect c x of
    Refl -> case shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0 of
        Refl -> Refl
shiftPushXsOrdR c (TagTyK : ord) j rco [] k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco [] (Succ k) xs0 kos0 es0
shiftPushXsOrdR c (TagTyArr : ord) j rco (_ : xs) k xs0 kos0 es0 = case shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
shiftPushXsOrdR c (TagTyArr : ord) j rco [] k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco [] (Succ k) xs0 kos0 es0
shiftPushXsOrdR c (TagCo : ord) j rco xs k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco xs (Succ (Succ k)) xs0 kos0 es0
shiftPushXsOrdR c (TagTm : ord) j rco xs k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0
shiftPushXsOrdR c (TagPrim : ord) j rco xs k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0

-- | A coherent substitution moves into the tagged existentials of a representationally pushed constructor.
substPushXsOrdR ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    substTys c (cohEvidence k0 e0) (pushXsOrdR ord j rco xs k xs0 kos0 es0)
        :~: pushXsOrdR
                ord
                j
                (substRCo c (cohEvidence k0 e0) rco)
                (substTys c (cohEvidence k0 e0) xs)
                k
                (substTys c (cohEvidence k0 e0) xs0)
                (substRArgs c (cohEvidence k0 e0) kos0)
                (substEs c (cohEvidence k0 e0) es0)
substPushXsOrdR _ _ _ _ [] _ _ _ _ _ _ _ = Refl
substPushXsOrdR c k0 e0 ur (TagTy : ord) j rco (_ : xs) k xs0 kos0 es0 = case substPushXsOrdR c k0 e0 ur ord j rco xs k xs0 kos0 es0 of
    Refl -> Refl
substPushXsOrdR c k0 e0 ur (TagTy : ord) j rco [] k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco [] k xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagTyK : ord) j rco (x : xs) k xs0 kos0 es0 = case substUnreflect c k0 e0 x ur of
    Refl -> case substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0 of
        Refl -> Refl
substPushXsOrdR c k0 e0 ur (TagTyK : ord) j rco [] k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco [] (Succ k) xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagTyArr : ord) j rco (_ : xs) k xs0 kos0 es0 = case substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
substPushXsOrdR c k0 e0 ur (TagTyArr : ord) j rco [] k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco [] (Succ k) xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagCo : ord) j rco xs k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco xs (Succ (Succ k)) xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagTm : ord) j rco xs k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0
substPushXsOrdR c k0 e0 ur (TagPrim : ord) j rco xs k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0

-- | A shift moves into the tagged fields of a representationally pushed constructor.
shiftPushEsOrdR ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftEs c (pushEsOrdR ord j rco xs k kos es kos0 es0) :~: pushEsOrdR ord j (shiftRCo c rco) (shiftTys c xs) k (shiftRArgs c kos) (shiftEs c es) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushEsOrdR _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushEsOrdR c (TagTy : ord) j rco xs k kos es kos0 es0 = case shiftPushEsOrdR c ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTyK : ord) j rco xs k kos es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTyArr : ord) j rco xs k kos es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagCo : ord) j rco xs k [] es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTm : ord) j rco xs k kos [] kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagPrim : ord) j rco xs k kos [] kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged fields of a representationally pushed constructor.
substPushEsOrdR ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    substEs c s (pushEsOrdR ord j rco xs k kos es kos0 es0) :~: pushEsOrdR ord j (substRCo c s rco) (substTys c s xs) k (substRArgs c s kos) (substEs c s es) (substRArgs c s kos0) (substEs c s es0)
substPushEsOrdR _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushEsOrdR c s (TagTy : ord) j rco xs k kos es kos0 es0 = case substPushEsOrdR c s ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTyK : ord) j rco xs k kos es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTyArr : ord) j rco xs k kos es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagCo : ord) j rco xs k [] es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTm : ord) j rco xs k kos [] kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagPrim : ord) j rco xs k kos [] kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into the tagged equation coercions of a representationally pushed constructor.
shiftPushKosOrdR ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftRArgs c (pushKosOrdR ord j rco xs k kos es kos0 es0) :~: pushKosOrdR ord j (shiftRCo c rco) (shiftTys c xs) k (shiftRArgs c kos) (shiftEs c es) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushKosOrdR _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushKosOrdR c (TagTy : ord) j rco xs k kos es kos0 es0 = case shiftPushKosOrdR c ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTyK : ord) j rco xs k kos es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTyArr : ord) j rco xs k kos es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RANom _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RARep _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RAPhant _ _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RASizeOrd _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (RASizeSub _ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k [] es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTm : ord) j rco xs k kos [] kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagPrim : ord) j rco xs k kos [] kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged equation coercions of a representationally pushed constructor.
substPushKosOrdR ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    substRArgs c s (pushKosOrdR ord j rco xs k kos es kos0 es0) :~: pushKosOrdR ord j (substRCo c s rco) (substTys c s xs) k (substRArgs c s kos) (substEs c s es) (substRArgs c s kos0) (substEs c s es0)
substPushKosOrdR _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushKosOrdR c s (TagTy : ord) j rco xs k kos es kos0 es0 = case substPushKosOrdR c s ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTyK : ord) j rco xs k kos es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTyArr : ord) j rco xs k kos es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RANom _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RARep _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RAPhant _ _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RASizeOrd _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (RASizeSub _ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k [] es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTm : ord) j rco xs k kos [] kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagPrim : ord) j rco xs k kos [] kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged application at the tags of a telescope is its application.
applyOrdSlotOrder ::
    foreach (slots :: List Slot) (f :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    applyOrd (slotOrder slots) f xs kos es :~: applySlots slots f xs kos es
applyOrdSlotOrder [] _ _ _ _ = Refl
applyOrdSlotOrder (SEx KType : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KUnboxed _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx KType : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KUnboxed _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KTy _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KTy _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KFun _ _ _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KFun _ _ _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEx (KCoFun _ _ _) : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx (KCoFun _ _ _) : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEq _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (applyEvidence f k) xs kos es
applyOrdSlotOrder (SEqR _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (applyEvidence f k) xs kos es
applyOrdSlotOrder (SSizeOrd _ _ _ _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (applyEvidence f k) xs kos es
applyOrdSlotOrder (SEq _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SEqR _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SSizeOrd _ _ _ _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SField _ _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f e) xs kos es
applyOrdSlotOrder (SPrimField _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es
applyOrdSlotOrder (SField _ _ : _) _ _ _ [] = Refl
applyOrdSlotOrder (SPrimField _ : _) _ _ _ [] = Refl

-- | The application at an all-fields telescope is the application to its fields.
applySlotsFields ::
    foreach (slots :: List Slot) (f :: Expr) (es :: List Expr) ->
    FieldsOf slots mpis fs ->
    SlotsOk sig g slots [] [] es env ->
    applySlots slots f [] [] es :~: applyArgs f es
applySlotsFields [] _ [] FieldsOfNil SlotsNil = Refl
applySlotsFields (SField _ _ : slots) f (e : es) (FieldsOfCons fs) (SlotsField _ rest) = applySlotsFields slots (EApp f e) es fs rest

-- | The tagged representationally pushed existentials at the tags of a telescope are its pushed existentials.
pushXsOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushXsOrdR (slotOrder slots) j rco xs k xs0 kos0 es0 :~: pushXsR slots j rco xs k xs0 kos0 es0
pushXsOrdRSlotOrder [] _ _ _ _ _ _ _ = Refl
pushXsOrdRSlotOrder (SEx KType : slots) j rco (_ : xs) k xs0 kos0 es0 = case pushXsOrdRSlotOrder slots j rco xs k xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdRSlotOrder (SEx (KUnboxed _) : slots) j rco (_ : xs) k xs0 kos0 es0 = case pushXsOrdRSlotOrder slots j rco xs k xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdRSlotOrder (SEx KType : slots) j rco [] k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco [] k xs0 kos0 es0
pushXsOrdRSlotOrder (SEx (KUnboxed _) : slots) j rco [] k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco [] k xs0 kos0 es0
pushXsOrdRSlotOrder (SEx (KTy _) : slots) j rco (_ : xs) k xs0 kos0 es0 = case pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdRSlotOrder (SEx (KTy _) : slots) j rco [] k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco [] (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco (_ : xs) k xs0 kos0 es0 = case pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco [] (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SEx (KCoFun _ _ _) : slots) j rco (_ : xs) k xs0 kos0 es0 = case pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdRSlotOrder (SEx (KCoFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco [] (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SEq _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRSlotOrder (SEqR _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRSlotOrder (SField _ _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SPrimField _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0

-- | The tagged representationally pushed coercions at the tags of a telescope are its pushed coercions.
pushKosOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushKosOrdR (slotOrder slots) j rco xs k kos es kos0 es0 :~: pushKosR slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushKosOrdRSlotOrder (SEx KType : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KUnboxed _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KTy _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KCoFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEq _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEq _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEqR _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SField _ _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SField _ _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged representationally pushed fields at the tags of a telescope are its pushed fields.
pushEsOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushEsOrdR (slotOrder slots) j rco xs k kos es kos0 es0 :~: pushEsR slots j rco xs k kos es kos0 es0
pushEsOrdRSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushEsOrdRSlotOrder (SEx KType : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs k kos es kos0 es0
pushEsOrdRSlotOrder (SEx (KUnboxed _) : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs k kos es kos0 es0
pushEsOrdRSlotOrder (SEx (KTy _) : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushEsOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushEsOrdRSlotOrder (SEx (KCoFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushEsOrdRSlotOrder (SEq _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEq _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEqR _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SSizeOrd _ _ _ _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SField _ _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SField _ _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into 'revAppendTys'.
shiftRevAppendTys ::
    foreach (c :: Nat) (us :: List Ty) (acc :: List Ty) ->
    shiftTys c (revAppendTys us acc) :~: revAppendTys (shiftTys c us) (shiftTys c acc)
shiftRevAppendTys _ [] _ = Refl
shiftRevAppendTys c (u : us) acc = shiftRevAppendTys c us (u : acc)

-- | A shift moves into 'revTys'.
shiftRevTys :: foreach (c :: Nat) (ts :: List Ty) -> shiftTys c (revTys ts) :~: revTys (shiftTys c ts)
shiftRevTys c ts = shiftRevAppendTys c ts []

-- | A substitution moves into 'revAppendTys'.
substRevAppendTys ::
    foreach (c :: Nat) (s :: Repl) (us :: List Ty) (acc :: List Ty) ->
    substTys c s (revAppendTys us acc) :~: revAppendTys (substTys c s us) (substTys c s acc)
substRevAppendTys _ _ [] _ = Refl
substRevAppendTys c s (u : us) acc = substRevAppendTys c s us (u : acc)

-- | A substitution moves into 'revTys'.
substRevTys :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> substTys c s (revTys ts) :~: revTys (substTys c s ts)
substRevTys c s ts = substRevAppendTys c s ts []

-- | A lookup moves into a shifted list.
lookupShiftE :: foreach (c :: Nat) -> Lookup xs i x -> Lookup (shiftEs c xs) i (shiftE c x)
lookupShiftE _ LHere = LHere
lookupShiftE c (LThere l) = LThere (lookupShiftE c l)

-- | A lookup moves into a substituted list.
lookupSubstE :: foreach (c :: Nat) (s :: Repl) -> Lookup xs i x -> Lookup (substEs c s xs) i (substE c s x)
lookupSubstE _ _ LHere = LHere
lookupSubstE c s (LThere l) = LThere (lookupSubstE c s l)

-- | Shifting commutes with the right-hand body cast of 'CoAllD' and 'RCoAllD'.
shiftAllDRightStep ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (b2 :: Ty) ->
    shiftTy (Succ c) (instTy (shiftTy (Succ Zero) b2) (castKindVar k1 kco))
        :~: instTy (shiftTy (Succ Zero) (shiftTy (Succ c) b2)) (castKindVar (shiftKind c k1) (shiftKCo c kco))
shiftAllDRightStep c k1 kco b2 =
    case shiftInstTy Zero (Succ c) LEZero (typeRepl (castKindVar k1 kco)) (shiftTy (Succ Zero) b2) of
        Refl -> case shiftCastKindVarRepl c k1 kco of
            Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
                Refl -> Refl

-- | Shifting commutes with the right-hand body adjustment of 'CoAllD' and 'RCoAllD'.
shiftAllDRight ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (b2 :: Ty) ->
    shiftTy (Succ c) (adjustAllBody k1 kco b2)
        :~: adjustAllBody (shiftKind c k1) (shiftKCo c kco) (shiftTy (Succ c) b2)
shiftAllDRight _ _ (KCoRefl _) _ = Refl
shiftAllDRight c k1 kco@(KCoSym _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoTrans _ _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoTy _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoFunK _ _ _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoCoFun _ _ _) b2 = shiftAllDRightStep c k1 kco b2
shiftAllDRight c k1 kco@(KCoAllDom _) b2 = shiftAllDRightStep c k1 kco b2

substAllDRightStep ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero s) (instTy (shiftTy (Succ Zero) b2) (castKindVar k1 kco))
        :~: instTy (shiftTy (Succ Zero) (substTy (Succ c) (shiftRepl Zero s) b2)) (castKindVar (substKind c s k1) (substKCo c s kco))
substAllDRightStep c s k1 kco b2 =
    case substSubstTy Zero (Succ c) LEZero (shiftRepl Zero s) (typeRepl (castKindVar k1 kco)) (shiftTy (Succ Zero) b2) of
        Refl -> case substCastKindVarRepl c s k1 kco of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) b2 of
                    Refl -> Refl

-- | Substitution commutes with the right-hand body adjustment of 'CoAllD' and 'RCoAllD'.
substAllDRight ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero s) (adjustAllBody k1 kco b2)
        :~: adjustAllBody (substKind c s k1) (substKCo c s kco) (substTy (Succ c) (shiftRepl Zero s) b2)
substAllDRight _ _ _ (KCoRefl _) _ = Refl
substAllDRight c s k1 kco@(KCoSym _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoTrans _ _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoTy _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoFunK _ _ _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoCoFun _ _ _) b2 = substAllDRightStep c s k1 kco b2
substAllDRight c s k1 kco@(KCoAllDom _) b2 = substAllDRightStep c s k1 kco b2

shiftKFunRightStep ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (k2b :: Kind) ->
    shiftKind (Succ c) (instKind (shiftKind (Succ Zero) k2b) (castKindVar k1 kco))
        :~: instKind (shiftKind (Succ Zero) (shiftKind (Succ c) k2b)) (castKindVar (shiftKind c k1) (shiftKCo c kco))
shiftKFunRightStep c k1 kco k2b =
    case shiftInstK Zero (Succ c) LEZero (typeRepl (castKindVar k1 kco)) (shiftKind (Succ Zero) k2b) of
        Refl -> case shiftCastKindVarRepl c k1 kco of
            Refl -> case shiftShiftK (LESucc LEZero :: LE (Succ Zero) (Succ c)) k2b of
                Refl -> Refl

-- | Shifting commutes with the right-hand codomain kind adjustment of 'KCoFun'.
shiftKFunRight ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (k2b :: Kind) ->
    shiftKind (Succ c) (adjustFunBody k1 kco k2b)
        :~: adjustFunBody (shiftKind c k1) (shiftKCo c kco) (shiftKind (Succ c) k2b)
shiftKFunRight _ _ (KCoRefl _) _ = Refl
shiftKFunRight c k1 kco@(KCoSym _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoTrans _ _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoTy _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoFunK _ _ _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoCoFun _ _ _) k2b = shiftKFunRightStep c k1 kco k2b
shiftKFunRight c k1 kco@(KCoAllDom _) k2b = shiftKFunRightStep c k1 kco k2b

substKFunRightStep ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (k2b :: Kind) ->
    substKind (Succ c) (shiftRepl Zero s) (instKind (shiftKind (Succ Zero) k2b) (castKindVar k1 kco))
        :~: instKind (shiftKind (Succ Zero) (substKind (Succ c) (shiftRepl Zero s) k2b)) (castKindVar (substKind c s k1) (substKCo c s kco))
substKFunRightStep c s k1 kco k2b =
    case substSubstK Zero (Succ c) LEZero (shiftRepl Zero s) (typeRepl (castKindVar k1 kco)) (shiftKind (Succ Zero) k2b) of
        Refl -> case substCastKindVarRepl c s k1 kco of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                Refl -> case shiftSubstK (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) k2b of
                    Refl -> Refl

-- | Substitution commutes with the right-hand codomain kind adjustment of 'KCoFun'.
substKFunRight ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (k2b :: Kind) ->
    substKind (Succ c) (shiftRepl Zero s) (adjustFunBody k1 kco k2b)
        :~: adjustFunBody (substKind c s k1) (substKCo c s kco) (substKind (Succ c) (shiftRepl Zero s) k2b)
substKFunRight _ _ _ (KCoRefl _) _ = Refl
substKFunRight c s k1 kco@(KCoSym _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoTrans _ _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoTy _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoFunK _ _ _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoCoFun _ _ _) k2b = substKFunRightStep c s k1 kco k2b
substKFunRight c s k1 kco@(KCoAllDom _) k2b = substKFunRightStep c s k1 kco k2b

-- | Shifting commutes with the right-hand codomain kind coercion substitution of 'KCoCoFun'.
shiftKCoFunRight ::
    foreach (c :: Nat) (e1 :: Co) (e2 :: Co) (kb2 :: Kind) ->
    shiftKind (Succ c) (instKindCo (shiftKind (Succ Zero) kb2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instKindCo
                (shiftKind (Succ Zero) (shiftKind (Succ c) kb2))
                (CoTrans (CoTrans (shiftCo Zero (shiftCo c e1)) (CoVar Zero)) (CoSym (shiftCo Zero (shiftCo c e2))))
shiftKCoFunRight c e1 e2 kb2 =
    case shiftInstK Zero (Succ c) LEZero (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))) (shiftKind (Succ Zero) kb2) of
        Refl -> case shiftShiftCo (LEZero :: LE Zero c) e1 of
            Refl -> case shiftShiftCo (LEZero :: LE Zero c) e2 of
                Refl -> case shiftShiftK (LESucc LEZero :: LE (Succ Zero) (Succ c)) kb2 of
                    Refl -> Refl

-- | Substitution commutes with the right-hand codomain kind coercion substitution of 'KCoCoFun'.
substKCoFunRight ::
    foreach (c :: Nat) (s :: Repl) (e1 :: Co) (e2 :: Co) (kb2 :: Kind) ->
    substKind (Succ c) (shiftRepl Zero s) (instKindCo (shiftKind (Succ Zero) kb2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instKindCo
                (shiftKind (Succ Zero) (substKind (Succ c) (shiftRepl Zero s) kb2))
                (CoTrans (CoTrans (shiftCo Zero (substCo c s e1)) (CoVar Zero)) (CoSym (shiftCo Zero (substCo c s e2))))
substKCoFunRight c s e1 e2 kb2 =
    case substSubstK
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero s)
        (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        (shiftKind (Succ Zero) kb2) of
        Refl -> case shiftSubstCo Zero c LEZero s e1 of
            Refl -> case shiftSubstCo Zero c LEZero s e2 of
                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                    Refl -> case shiftSubstK (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) kb2 of
                        Refl -> Refl

-- | Shifting commutes with the right-hand body cast of 'CoPiD'.
shiftPiDRight ::
    foreach (c :: Nat) (c1 :: Co) (b2 :: Ty) ->
    shiftTy (Succ c) (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))
        :~: instTm (shiftTy (Succ Zero) (shiftTy (Succ c) b2)) (ECast (EVar Zero) (CoSym (shiftCo Zero (shiftCo c c1))))
shiftPiDRight c c1 b2 =
    case shiftInstTy Zero (Succ c) LEZero (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) (shiftTy (Succ Zero) b2) of
        Refl ->
            case shiftCohRepl (Succ c) (CoRefl unitBody) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))) of
                Refl -> case shiftShiftCo (LEZero :: LE Zero c) c1 of
                    Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
                        Refl -> Refl

-- | Shifting commutes with the right-hand body cast of 'RCoPiD'.
shiftPiDRightR ::
    foreach (c :: Nat) (r1 :: RCo) (b2 :: Ty) ->
    shiftTy (Succ c) (instTm (shiftTy (Succ Zero) b2) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))))
        :~: instTm (shiftTy (Succ Zero) (shiftTy (Succ c) b2)) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero (shiftRCo c r1))))
shiftPiDRightR c r1 b2 =
    case shiftInstTy Zero (Succ c) LEZero (termRepl (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1)))) (shiftTy (Succ Zero) b2) of
        Refl ->
            case shiftCohRepl (Succ c) (CoRefl unitBody) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))) of
                Refl -> case shiftShiftRCo (LEZero :: LE Zero c) r1 of
                    Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
                        Refl -> Refl

-- | Shifting commutes with the right-hand body coercion substitution of 'CoCoArr'.
shiftCoArrRight ::
    foreach (c :: Nat) (e1 :: Co) (e2 :: Co) (b2 :: Ty) ->
    shiftTy (Succ c) (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instCo
                (shiftTy (Succ Zero) (shiftTy (Succ c) b2))
                (CoTrans (CoTrans (shiftCo Zero (shiftCo c e1)) (CoVar Zero)) (CoSym (shiftCo Zero (shiftCo c e2))))
shiftCoArrRight c e1 e2 b2 =
    case shiftInstTy Zero (Succ c) LEZero (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))) (shiftTy (Succ Zero) b2) of
        Refl -> case shiftShiftCo (LEZero :: LE Zero c) e1 of
            Refl -> case shiftShiftCo (LEZero :: LE Zero c) e2 of
                Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
                    Refl -> Refl

-- | Coherent substitution commutes with the right-hand body coercion substitution of 'CoCoArr'.
substCoArrRight ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e1 :: Co) (e2 :: Co) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        :~: instCo
                (shiftTy (Succ Zero) (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b2))
                (CoTrans (CoTrans (shiftCo Zero (substCo c (cohEvidence k0 e0) e1)) (CoVar Zero)) (CoSym (shiftCo Zero (substCo c (cohEvidence k0 e0) e2))))
substCoArrRight c k0 e0 e1 e2 b2 =
    case substSubstTy
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        (shiftTy (Succ Zero) b2) of
        Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) e1 of
            Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) e2 of
                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                    Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) b2 of
                        Refl -> Refl

-- | Coherent substitution commutes with the right-hand body cast of 'CoPiD'.
substPiDRight ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (c1 :: Co) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))
        :~: instTm
                (shiftTy (Succ Zero) (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b2))
                (ECast (EVar Zero) (CoSym (shiftCo Zero (substCo c (cohEvidence k0 e0) c1))))
substPiDRight c k0 e0 c1 b2 =
    case substSubstTy
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))
        (shiftTy (Succ Zero) b2) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                case substCohRepl
                    (Succ c)
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    (CoRefl unitBody)
                    (ECast (EVar Zero) (CoSym (shiftCo Zero c1))) of
                    Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) c1 of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                            Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) b2 of
                                Refl -> Refl

-- | Shifting commutes with 'adjustLamBody'.
shiftLamBody ::
    foreach (c :: Nat) (ca :: Co) (e :: Expr) ->
    shiftE (Succ c) (adjustLamBody ca e)
        :~: adjustLamBody (shiftCo c ca) (shiftE (Succ c) e)
shiftLamBody c ca e =
    case shiftInstE Zero (Succ c) LEZero (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero ca)))) (shiftE (Succ Zero) e) of
        Refl ->
            case shiftCohRepl (Succ c) (CoRefl unitBody) (ECast (EVar Zero) (CoSym (shiftCo Zero ca))) of
                Refl -> case shiftShiftCo (LEZero :: LE Zero c) ca of
                    Refl -> case shiftShiftE (LESucc LEZero :: LE (Succ Zero) (Succ c)) e of
                        Refl -> Refl

-- | Coherent substitution commutes with 'adjustLamBody'.
substLamBody ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ca :: Co) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (adjustLamBody ca e)
        :~: adjustLamBody (substCo c (cohEvidence k0 e0) ca) (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) e)
substLamBody c k0 e0 ca e =
    case substSubstE
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero ca))))
        (shiftE (Succ Zero) e) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                case substCohRepl
                    (Succ c)
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    (CoRefl unitBody)
                    (ECast (EVar Zero) (CoSym (shiftCo Zero ca))) of
                    Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) ca of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                            Refl -> case shiftSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) e of
                                Refl -> Refl

shiftTLamBodyStep ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (e :: Expr) ->
    shiftE (Succ c) (instTyE (shiftE (Succ Zero) e) (castKindVar k1 kco))
        :~: instTyE (shiftE (Succ Zero) (shiftE (Succ c) e)) (castKindVar (shiftKind c k1) (shiftKCo c kco))
shiftTLamBodyStep c k1 kco e =
    case shiftInstE Zero (Succ c) LEZero (typeRepl (castKindVar k1 kco)) (shiftE (Succ Zero) e) of
        Refl -> case shiftCastKindVarRepl c k1 kco of
            Refl -> case shiftShiftE (LESucc LEZero :: LE (Succ Zero) (Succ c)) e of
                Refl -> Refl

-- | Shifting commutes with 'adjustTLamBody'.
shiftTLamBody ::
    foreach (c :: Nat) (k1 :: Kind) (kco :: KCo) (e :: Expr) ->
    shiftE (Succ c) (adjustTLamBody k1 kco e)
        :~: adjustTLamBody (shiftKind c k1) (shiftKCo c kco) (shiftE (Succ c) e)
shiftTLamBody _ _ (KCoRefl _) _ = Refl
shiftTLamBody c k1 kco@(KCoSym _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoTrans _ _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoTy _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoFunK _ _ _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoCoFun _ _ _) e = shiftTLamBodyStep c k1 kco e
shiftTLamBody c k1 kco@(KCoAllDom _) e = shiftTLamBodyStep c k1 kco e

substTLamBodyStep ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero s) (instTyE (shiftE (Succ Zero) e) (castKindVar k1 kco))
        :~: instTyE (shiftE (Succ Zero) (substE (Succ c) (shiftRepl Zero s) e)) (castKindVar (substKind c s k1) (substKCo c s kco))
substTLamBodyStep c s k1 kco e =
    case substSubstE Zero (Succ c) LEZero (shiftRepl Zero s) (typeRepl (castKindVar k1 kco)) (shiftE (Succ Zero) e) of
        Refl -> case substCastKindVarRepl c s k1 kco of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                Refl -> case shiftSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) e of
                    Refl -> Refl

-- | Substitution commutes with 'adjustTLamBody'.
substTLamBody ::
    foreach (c :: Nat) (s :: Repl) (k1 :: Kind) (kco :: KCo) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero s) (adjustTLamBody k1 kco e)
        :~: adjustTLamBody (substKind c s k1) (substKCo c s kco) (substE (Succ c) (shiftRepl Zero s) e)
substTLamBody _ _ _ (KCoRefl _) _ = Refl
substTLamBody c s k1 kco@(KCoSym _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoTrans _ _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoTy _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoFunK _ _ _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoCoFun _ _ _) e = substTLamBodyStep c s k1 kco e
substTLamBody c s k1 kco@(KCoAllDom _) e = substTLamBodyStep c s k1 kco e

-- | Shifting commutes with 'adjustCoLamBody'.
shiftCoLamBody ::
    foreach (c :: Nat) (e1 :: Co) (e2 :: Co) (e :: Expr) ->
    shiftE (Succ c) (adjustCoLamBody e1 e2 e)
        :~: adjustCoLamBody (shiftCo c e1) (shiftCo c e2) (shiftE (Succ c) e)
shiftCoLamBody c e1 e2 e =
    case shiftInstE Zero (Succ c) LEZero (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))) (shiftE (Succ Zero) e) of
        Refl -> case shiftShiftCo (LEZero :: LE Zero c) e1 of
            Refl -> case shiftShiftCo (LEZero :: LE Zero c) e2 of
                Refl -> case shiftShiftE (LESucc LEZero :: LE (Succ Zero) (Succ c)) e of
                    Refl -> Refl

-- | Coherent substitution commutes with 'adjustCoLamBody'.
substCoLamBody ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e1 :: Co) (e2 :: Co) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (adjustCoLamBody e1 e2 e)
        :~: adjustCoLamBody (substCo c (cohEvidence k0 e0) e1) (substCo c (cohEvidence k0 e0) e2) (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) e)
substCoLamBody c k0 e0 e1 e2 e =
    case substSubstE
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (coerRepl (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
        (shiftE (Succ Zero) e) of
        Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) e1 of
            Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) e2 of
                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                    Refl -> case shiftSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) e of
                        Refl -> Refl

-- | Shifting commutes with 'adjustFixBody'.
shiftFixBody ::
    foreach (c :: Nat) (ca :: Co) (e :: Expr) ->
    shiftE (Succ c) (adjustFixBody ca e)
        :~: adjustFixBody (shiftCo c ca) (shiftE (Succ c) e)
shiftFixBody c ca e =
    case shiftLamBody c ca e of
        Refl -> case shiftShiftCo (LEZero :: LE Zero c) ca of
            Refl -> Refl

-- | Coherent substitution commutes with 'adjustFixBody'.
substFixBody ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ca :: Co) (e :: Expr) ->
    substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (adjustFixBody ca e)
        :~: adjustFixBody (substCo c (cohEvidence k0 e0) ca) (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) e)
substFixBody c k0 e0 ca e =
    case substLamBody c k0 e0 ca e of
        Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) ca of
            Refl -> Refl

-- | Coherent substitution commutes with the right-hand body cast of 'RCoPiD'.
substPiDRightR ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (r1 :: RCo) (b2 :: Ty) ->
    substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (instTm (shiftTy (Succ Zero) b2) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))))
        :~: instTm
                (shiftTy (Succ Zero) (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b2))
                (ECastR (EVar Zero) (RCoSym (shiftRCo Zero (substRCo c (cohEvidence k0 e0) r1))))
substPiDRightR c k0 e0 r1 b2 =
    case substSubstTy
        Zero
        (Succ c)
        LEZero
        (shiftRepl Zero (cohEvidence k0 e0))
        (termRepl (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))))
        (shiftTy (Succ Zero) b2) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                case substCohRepl
                    (Succ c)
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    (CoRefl unitBody)
                    (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))) of
                    Refl -> case shiftSubstRCo Zero c LEZero (cohEvidence k0 e0) r1 of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                            Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) b2 of
                                Refl -> Refl

-- | A shift moves into the type of a call at the canonical expressions of types.
shiftCall ::
    foreach (c :: Nat) (f :: Expr) (ts :: List Ty) ->
    shiftTy c (reflect (applyArgs f (unreflects ts))) :~: reflect (applyArgs (shiftE c f) (unreflects (shiftTys c ts)))
shiftCall c f ts = case shiftReflect c (applyArgs f (unreflects ts)) of
    Refl -> case shiftApplyArgs c f (unreflects ts) of
        Refl -> case shiftUnreflects c ts of
            Refl -> Refl

-- | A shift moves into a call expression at the canonical expressions of types.
shiftCallE ::
    foreach (c :: Nat) (f :: Expr) (ts :: List Ty) ->
    shiftE c (applyArgs f (unreflects ts)) :~: applyArgs (shiftE c f) (unreflects (shiftTys c ts))
shiftCallE c f ts = case shiftApplyArgs c f (unreflects ts) of
    Refl -> case shiftUnreflects c ts of
        Refl -> Refl

-- | A coherent substitution moves into a call expression (see 'substUnreflect').
substCallE ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (f :: Expr) (ts :: List Ty) ->
    substE c (cohEvidence k0 e0) (applyArgs f (unreflects ts))
        :~: applyArgs (substE c (cohEvidence k0 e0) f) (unreflects (substTys c (cohEvidence k0 e0) ts))
substCallE c k0 e0 ur f ts = case substApplyArgs c (cohEvidence k0 e0) f (unreflects ts) of
    Refl -> case substUnreflects c k0 e0 ts ur of
        Refl -> Refl

-- | A coherent substitution moves into the type of a call (see 'substUnreflect').
substCall ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (f :: Expr) (ts :: List Ty) ->
    substTy c (cohEvidence k0 e0) (reflect (applyArgs f (unreflects ts)))
        :~: reflect (applyArgs (substE c (cohEvidence k0 e0) f) (unreflects (substTys c (cohEvidence k0 e0) ts)))
substCall c k0 e0 ur f ts = case substReflect c k0 e0 (applyArgs f (unreflects ts)) of
    Refl -> case substApplyArgs c (cohEvidence k0 e0) f (unreflects ts) of
        Refl -> case substUnreflects c k0 e0 ts ur of
            Refl -> Refl

-- | A shift moves into slot instantiation 'instSlotAt'.
shiftInstSlotAtEnv ::
    forall t.
    foreach (c :: Nat) (slots :: List Slot) (k :: Nat) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k env xs kos es :~: Just t ->
    instSlotAt slots k (shiftArgs c env) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotAtEnv _ [] _ _ _ _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEx KType : slots) k env (x : xs) kos es eq = shiftInstSlotAtEnv c slots k (ArgTy x : env) xs kos es eq
shiftInstSlotAtEnv c (SEx (KUnboxed _) : slots) k env (x : xs) kos es eq = shiftInstSlotAtEnv c slots k (ArgTy x : env) xs kos es eq
shiftInstSlotAtEnv _ (SEx KType : _) _ _ [] _ _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEx (KUnboxed _) : _) _ _ [] _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEx (KTy f) : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env f of
    Refl -> Refl
shiftInstSlotAtEnv c (SEx (KTy _) : slots) (Succ k) env (x : xs) kos es eq = shiftInstSlotAtEnv c slots k (ArgTy x : env) xs kos es eq
shiftInstSlotAtEnv _ (SEx (KTy _) : _) (Succ _) _ [] _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEx (KFun m k1 k2) : _) Zero env _ _ _ Refl = case shiftParamsDK Zero c env (KFun m k1 k2) of
    Refl -> Refl
shiftInstSlotAtEnv c (SEx (KFun _ _ _) : slots) (Succ k) env (x : xs) kos es eq = shiftInstSlotAtEnv c slots k (ArgTy x : env) xs kos es eq
shiftInstSlotAtEnv _ (SEx (KFun _ _ _) : _) (Succ _) _ [] _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEx (KCoFun t1 t2 k) : _) Zero env _ _ _ Refl = case shiftParamsDK Zero c env (KCoFun t1 t2 k) of
    Refl -> Refl
shiftInstSlotAtEnv c (SEx (KCoFun _ _ _) : slots) (Succ k) env (x : xs) kos es eq = shiftInstSlotAtEnv c slots k (ArgTy x : env) xs kos es eq
shiftInstSlotAtEnv _ (SEx (KCoFun _ _ _) : _) (Succ _) _ [] _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SEq (MkEqn l _) : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env l of
    Refl -> Refl
shiftInstSlotAtEnv c (SEqR (MkEqn l _) : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env l of
    Refl -> Refl
shiftInstSlotAtEnv c (SEq (MkEqn _ r) : _) (Succ Zero) env _ _ _ Refl = case shiftParamsDTy Zero c env r of
    Refl -> Refl
shiftInstSlotAtEnv c (SEqR (MkEqn _ r) : _) (Succ Zero) env _ _ _ Refl = case shiftParamsDTy Zero c env r of
    Refl -> Refl
shiftInstSlotAtEnv c (SEq (MkEqn _ _) : slots) (Succ (Succ k)) env xs (RANom ko : kos) es eq =
    shiftInstSlotAtEnv c slots k (ArgCo ko : env) xs kos es eq
shiftInstSlotAtEnv _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RARep _ : _) _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RAPhant _ _ : _) _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RASizeOrd _ : _) _ eq = case eq of {}
shiftInstSlotAtEnv _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RASizeSub _ : _) _ eq = case eq of {}
shiftInstSlotAtEnv c (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv _ (SEqR (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
shiftInstSlotAtEnv c (SSizeOrd _ _ l _ : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env l of
    Refl -> Refl
shiftInstSlotAtEnv c (SSizeOrd _ _ _ r : _) (Succ Zero) env _ _ _ Refl = case shiftParamsDTy Zero c env r of
    Refl -> Refl
shiftInstSlotAtEnv c (SSizeOrd _ _ _ _ : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv _ (SSizeOrd _ _ _ _ : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
shiftInstSlotAtEnv c (SField _ f : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env f of
    Refl -> Refl
shiftInstSlotAtEnv c (SPrimField _ : _) Zero env _ _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SField _ _ : slots) (Succ k) env xs kos (e : es) eq = case shiftReflect c e of
    Refl -> shiftInstSlotAtEnv c slots k (ArgTy (reflect e) : env) xs kos es eq
shiftInstSlotAtEnv c (SPrimField _ : slots) (Succ k) env xs kos (_ : es) eq = shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv _ (SField _ _ : _) (Succ _) _ _ _ [] eq = case eq of {}
shiftInstSlotAtEnv _ (SPrimField _ : _) (Succ _) _ _ _ [] eq = case eq of {}

-- | 'shiftInstSlotAtEnv' at an environment of type entries.
shiftInstSlotAt ::
    forall t.
    foreach (c :: Nat) (slots :: List Slot) (k :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k (tyArgs env) xs kos es :~: Just t ->
    instSlotAt slots k (tyArgs (shiftTys c env)) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotAt c slots k env xs kos es eq = case shiftTyArgs c env of
    Refl -> shiftInstSlotAtEnv c slots k (tyArgs env) xs kos es eq

-- | A coherent substitution moves into slot instantiation 'instSlotAt'.
substInstSlotAtEnv ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (k :: Nat) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k env xs kos es :~: Just t ->
    instSlotAt slots k (substArgs c (cohEvidence k0 e0) env) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotAtEnv _ _ _ _ [] _ _ _ _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEx KType : slots) k env (x : xs) kos es eq = substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs kos es eq
substInstSlotAtEnv c k0 e0 ur (SEx (KUnboxed _) : slots) k env (x : xs) kos es eq = substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEx KType : _) _ _ [] _ _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEx (KUnboxed _) : _) _ _ [] _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEx (KTy f) : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env f of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEx (KTy _) : slots) (Succ k) env (x : xs) kos es eq = substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEx (KTy _) : _) (Succ _) _ [] _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEx (KFun m k1 k2) : _) Zero env _ _ _ Refl = case substParamsDUK Zero c k0 e0 ur env (KFun m k1 k2) of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEx (KFun _ _ _) : slots) (Succ k) env (x : xs) kos es eq = substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEx (KFun _ _ _) : _) (Succ _) _ [] _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEx (KCoFun t1 t2 k) : _) Zero env _ _ _ Refl = case substParamsDUK Zero c k0 e0 ur env (KCoFun t1 t2 k) of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEx (KCoFun _ _ _) : slots) (Succ k) env (x : xs) kos es eq = substInstSlotAtEnv c k0 e0 ur slots k (ArgTy x : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEx (KCoFun _ _ _) : _) (Succ _) _ [] _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEq (MkEqn l _) : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env l of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEqR (MkEqn l _) : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env l of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEq (MkEqn _ r) : _) (Succ Zero) env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env r of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEqR (MkEqn _ r) : _) (Succ Zero) env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env r of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SEq (MkEqn _ _) : slots) (Succ (Succ k)) env xs (RANom ko : kos) es eq =
    substInstSlotAtEnv c k0 e0 ur slots k (ArgCo ko : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RARep _ : _) _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RAPhant _ _ : _) _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RASizeOrd _ : _) _ eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SEq (MkEqn _ _) : _) (Succ (Succ _)) _ _ (RASizeSub _ : _) _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEqR (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SSizeOrd _ _ l _ : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env l of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SSizeOrd _ _ _ r : _) (Succ Zero) env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env r of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SSizeOrd _ _ _ _ : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv _ _ _ _ (SSizeOrd _ _ _ _ : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SField _ f : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env f of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SPrimField _ : _) Zero env _ _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SField _ _ : slots) (Succ k) env xs kos (e : es) eq = case substReflect c k0 e0 e of
    Refl -> substInstSlotAtEnv c k0 e0 ur slots k (ArgTy (reflect e) : env) xs kos es eq
substInstSlotAtEnv c k0 e0 ur (SPrimField _ : slots) (Succ k) env xs kos (_ : es) eq = substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv _ _ _ _ (SField _ _ : _) (Succ _) _ _ _ [] eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SPrimField _ : _) (Succ _) _ _ _ [] eq = case eq of {}

-- | 'substInstSlotAtEnv' at an environment of type entries.
substInstSlotAt ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (slots :: List Slot) (k :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotAt slots k (tyArgs env) xs kos es :~: Just t ->
    instSlotAt slots k (tyArgs (substTys c (cohEvidence k0 e0) env)) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotAt c k0 e0 ur slots k env xs kos es eq = case substTyArgs c (cohEvidence k0 e0) env of
    Refl -> substInstSlotAtEnv c k0 e0 ur slots k (tyArgs env) xs kos es eq

-- | A shift keeps a lambda value.
lamShift :: foreach (c :: Nat) -> LamValue v -> LamValue (shiftE c v)
lamShift _ LVLam = LVLam
lamShift _ LVLamR = LVLamR
lamShift _ LVTLam = LVTLam
lamShift _ LVCoLam = LVCoLam
lamShift _ LVCoLamR = LVCoLamR
lamShift _ LVSizeOrdLam = LVSizeOrdLam
lamShift _ LVSizeSubLam = LVSizeSubLam

-- | A substitution keeps a lambda value.
lamSubst :: foreach (c :: Nat) (s :: Repl) -> LamValue v -> LamValue (substE c s v)
lamSubst _ _ LVLam = LVLam
lamSubst _ _ LVLamR = LVLamR
lamSubst _ _ LVTLam = LVTLam
lamSubst _ _ LVCoLam = LVCoLam
lamSubst _ _ LVCoLamR = LVCoLamR
lamSubst _ _ LVSizeOrdLam = LVSizeOrdLam
lamSubst _ _ LVSizeSubLam = LVSizeSubLam

-- | A shift keeps a function sub-multiplicity coercion.
funSubMultShift :: foreach (c :: Nat) -> FunSubMult sc -> FunSubMult (shiftSubMultCo c sc)
funSubMultShift _ FSMOne = FSMOne
funSubMultShift _ FSMArr = FSMArr
funSubMultShift _ FSMPi = FSMPi

-- | A substitution keeps a function sub-multiplicity coercion.
funSubMultSubst :: foreach (c :: Nat) (s :: Repl) -> FunSubMult sc -> FunSubMult (substSubMultCo c s sc)
funSubMultSubst _ _ FSMOne = FSMOne
funSubMultSubst _ _ FSMArr = FSMArr
funSubMultSubst _ _ FSMPi = FSMPi

-- | Shifting preserves 'SlotMultsOk'.
shiftSlotMultsOk ::
    forall pis.
    foreach (c :: Nat) (q :: Ty) (slots :: List Slot) (env :: List Arg) ->
    SlotMultsOk q slots env pis ->
    SlotMultsOk (shiftTy c q) slots (shiftArgs c env) (shiftSlotPis c slots pis)
shiftSlotMultsOk _ _ [] _ SlotMultsNil = SlotMultsNil
shiftSlotMultsOk c q (SEx _ : slots) env (SlotMultsEx rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> SlotMultsEx (shiftSlotMultsOk (Succ c) (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) rest)
shiftSlotMultsOk c q (SEq (MkEqn _ _) : slots) env (SlotMultsEq rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> SlotMultsEq (shiftSlotMultsOk (Succ c) (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) rest)
shiftSlotMultsOk c q (SEqR (MkEqn _ _) : slots) env (SlotMultsEqR rest) =
    case shiftShiftTy (LEZero :: LE Zero c) q of
        Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
            Refl -> SlotMultsEqR (shiftSlotMultsOk (Succ c) (shiftTy Zero q) slots (shiftArgs Zero env) rest)
shiftSlotMultsOk c q (SPrimField _ : slots) env (SlotMultsPrim rest) =
    SlotMultsPrim (shiftSlotMultsOk c q slots env rest)
shiftSlotMultsOk c q (SSizeOrd _ _ _ _ : slots) env (SlotMultsSizeOrd rest) =
    SlotMultsSizeOrd (shiftSlotMultsOk c q slots env rest)
shiftSlotMultsOk c q (SField fieldPi _ : slots) env (SlotMultsField mp rest) =
    case shiftParamsDTy Zero c env fieldPi of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) q of
            Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                Refl ->
                    SlotMultsField
                        (shiftMultProd @c mp)
                        (shiftSlotMultsOk (Succ c) (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) rest)

-- | Coherent substitution preserves 'SlotMultsOk'.
substSlotMultsOk ::
    forall pis.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) ->
    SlotMultsOk q slots env pis ->
    SlotMultsOk (substTy c (cohEvidence k0 e0) q) slots (substArgs c (cohEvidence k0 e0) env) (substSlotPis c (cohEvidence k0 e0) slots pis)
substSlotMultsOk _ _ _ _ _ [] _ SlotMultsNil = SlotMultsNil
substSlotMultsOk c k0 e0 ur q (SEx _ : slots) env (SlotMultsEx rest) =
    case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    SlotMultsEx
                        ( substSlotMultsOk
                            (Succ c)
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            (shiftUR Zero e0 ur)
                            (shiftTy Zero q)
                            slots
                            (ArgTy (TVar Zero) : shiftArgs Zero env)
                            rest
                        )
substSlotMultsOk c k0 e0 ur q (SEq (MkEqn _ _) : slots) env (SlotMultsEq rest) =
    case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    SlotMultsEq
                        ( substSlotMultsOk
                            (Succ c)
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            (shiftUR Zero e0 ur)
                            (shiftTy Zero q)
                            slots
                            (ArgCo (CoVar Zero) : shiftArgs Zero env)
                            rest
                        )
substSlotMultsOk c k0 e0 ur q (SEqR (MkEqn _ _) : slots) env (SlotMultsEqR rest) =
    case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    SlotMultsEqR
                        ( substSlotMultsOk
                            (Succ c)
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            (shiftUR Zero e0 ur)
                            (shiftTy Zero q)
                            slots
                            (shiftArgs Zero env)
                            rest
                        )
substSlotMultsOk c k0 e0 ur q (SPrimField _ : slots) env (SlotMultsPrim rest) =
    SlotMultsPrim (substSlotMultsOk c k0 e0 ur q slots env rest)
substSlotMultsOk c k0 e0 ur q (SSizeOrd _ _ _ _ : slots) env (SlotMultsSizeOrd rest) =
    SlotMultsSizeOrd (substSlotMultsOk c k0 e0 ur q slots env rest)
substSlotMultsOk c k0 e0 ur q (SField fieldPi _ : slots) env (SlotMultsField mp rest) =
    case substParamsDUTy Zero c k0 e0 ur env fieldPi of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        SlotMultsField
                            (substMultProd @c @(cohEvidence k0 e0) mp)
                            ( substSlotMultsOk
                                (Succ c)
                                (shiftRArg Zero k0)
                                (shiftE Zero e0)
                                (shiftUR Zero e0 ur)
                                (shiftTy Zero q)
                                slots
                                (ArgTy (TVar Zero) : shiftArgs Zero env)
                                rest
                            )

-- | Shifting preserves 'FieldMultsOk'.
shiftFieldMultsOk ::
    forall pis.
    foreach (c :: Nat) (q :: Ty) (mpis :: List Ty) (env :: List Arg) ->
    FieldMultsOk q mpis env pis ->
    FieldMultsOk (shiftTy c q) mpis (shiftArgs c env) (shiftFieldPis c pis)
shiftFieldMultsOk _ _ [] _ FieldMultsNil = FieldMultsNil
shiftFieldMultsOk c q (fieldPi : mpis) env (FieldMultsCons mp rest) =
    case shiftParamsDTy Zero c env fieldPi of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) q of
            Refl -> case shiftShiftArgs (LEZero :: LE Zero c) env of
                Refl ->
                    FieldMultsCons
                        (shiftMultProd @c mp)
                        (shiftFieldMultsOk (Succ c) (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) rest)

-- | Coherent substitution preserves 'FieldMultsOk'.
substFieldMultsOk ::
    forall pis.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (q :: Ty) (mpis :: List Ty) (env :: List Arg) ->
    FieldMultsOk q mpis env pis ->
    FieldMultsOk (substTy c (cohEvidence k0 e0) q) mpis (substArgs c (cohEvidence k0 e0) env) (substFieldPis c (cohEvidence k0 e0) pis)
substFieldMultsOk _ _ _ _ _ [] _ FieldMultsNil = FieldMultsNil
substFieldMultsOk c k0 e0 ur q (fieldPi : mpis) env (FieldMultsCons mp rest) =
    case substParamsDUTy Zero c k0 e0 ur env fieldPi of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) q of
            Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
                Refl -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        FieldMultsCons
                            (substMultProd @c @(cohEvidence k0 e0) mp)
                            ( substFieldMultsOk
                                (Succ c)
                                (shiftRArg Zero k0)
                                (shiftE Zero e0)
                                (shiftUR Zero e0 ur)
                                (shiftTy Zero q)
                                mpis
                                (ArgTy (TVar Zero) : shiftArgs Zero env)
                                rest
                            )

-- | Shift preserves the literals in all demanded fields.
readyShift :: foreach (c :: Nat) (xs :: List Expr) -> FieldsReady ELit ord xs -> FieldsReady ELit ord (shiftEs c xs)
readyShift c _ ReadyEnd = ReadyEnd
readyShift c xs (ReadyErased t ok) = ReadyErased t (readyShift c xs ok)
readyShift c (_ : xs) (ReadyLazy t ok) = ReadyLazy t (readyShift c xs ok)
readyShift c (ELit _ : xs) (ReadyPrim ok) = ReadyPrim (readyShift c xs ok)

-- | Subst preserves the literals in all demanded fields.
readySubst :: foreach (c :: Nat) (s :: Repl) (xs :: List Expr) -> FieldsReady ELit ord xs -> FieldsReady ELit ord (substEs c s xs)
readySubst c s _ ReadyEnd = ReadyEnd
readySubst c s xs (ReadyErased t ok) = ReadyErased t (readySubst c s xs ok)
readySubst c s (_ : xs) (ReadyLazy t ok) = ReadyLazy t (readySubst c s xs ok)
readySubst c s (ELit _ : xs) (ReadyPrim ok) = ReadyPrim (readySubst c s xs ok)

-- | Shift the selected branch and its enclosing context together.
shiftBranchAt :: foreach (c :: Nat) (i :: Maybe Nat) (es :: List Expr) (def :: Expr) -> shiftE c (branchAt i es def) :~: branchAt i (shiftEs c es) (shiftE c def)
shiftBranchAt _ Nothing _ _ = Refl
shiftBranchAt _ (Just _) [] _ = Refl
shiftBranchAt _ (Just Zero) (_ : _) _ = Refl
shiftBranchAt c (Just (Succ i)) (_ : es) def = shiftBranchAt c (Just i) es def

-- | Substitute in the selected branch and its enclosing context together.
substBranchAt :: foreach (c :: Nat) (s :: Repl) (i :: Maybe Nat) (es :: List Expr) (def :: Expr) -> substE c s (branchAt i es def) :~: branchAt i (substEs c s es) (substE c s def)
substBranchAt _ _ Nothing _ _ = Refl
substBranchAt _ _ (Just _) [] _ = Refl
substBranchAt _ _ (Just Zero) (_ : _) _ = Refl
substBranchAt c s (Just (Succ i)) (_ : es) def = substBranchAt c s (Just i) es def

-- | Weakening commutes with instantiation at a type witness.
shiftWitnessInst :: foreach (c :: Nat) (w :: Ty) (b :: Ty) -> shiftTy c (instTy b w) :~: instTy (shiftTy (Succ c) b) (shiftTy c w)
shiftWitnessInst c w b = case shiftInstTy Zero c LEZero (typeRepl w) b of
    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
        Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Coherent substitution commutes with instantiation at a type witness.
substWitnessInst :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (b :: Ty) -> unreflect (reflect e0) :~: e0 -> substTy c (cohEvidence k0 e0) (instTy b w) :~: instTy (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (substTy c (cohEvidence k0 e0) w)
substWitnessInst c k0 e0 w b ur = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl w) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
        Refl -> case substUnreflect c k0 e0 w ur of Refl -> Refl

-- | Weakening preserves the cast selected by the outer kind tag.
shiftPackWitness :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) -> shiftTy c (adjustPackWitness k w co) :~: adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co)
shiftPackWitness _ KType _ _ = Refl
shiftPackWitness _ (KUnboxed _) _ _ = Refl
shiftPackWitness c (KTy _) w _ = case shiftUnreflect c w of Refl -> Refl
shiftPackWitness _ (KFun _ _ _) _ _ = Refl
shiftPackWitness _ (KCoFun _ _ _) _ _ = Refl

-- | Coherent substitution preserves the cast selected by the outer kind tag.
substPackWitness :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) -> unreflect (reflect e0) :~: e0 -> substTy c (cohEvidence k0 e0) (adjustPackWitness k w co) :~: adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co)
substPackWitness _ _ _ KType _ _ _ = Refl
substPackWitness _ _ _ (KUnboxed _) _ _ _ = Refl
substPackWitness c k0 e0 (KTy _) w _ ur = case substUnreflect c k0 e0 w ur of Refl -> Refl
substPackWitness _ _ _ (KFun _ _ _) _ _ _ = Refl
substPackWitness _ _ _ (KCoFun _ _ _) _ _ _ = Refl

-- | Weaken a body instantiated at an adapted package witness.
shiftPackInst :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) (b :: Ty) -> shiftTy c (instTy b (adjustPackWitness k w co)) :~: instTy (shiftTy (Succ c) b) (adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co))
shiftPackInst c k w co b = case shiftPackWitness c k w co of
    Refl -> shiftWitnessInst c (adjustPackWitness k w co) b

-- | Substitute in a body instantiated at an adapted package witness.
substPackInst :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) (b :: Ty) -> unreflect (reflect e0) :~: e0 -> substTy c (cohEvidence k0 e0) (instTy b (adjustPackWitness k w co)) :~: instTy (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co))
substPackInst c k0 e0 k w co b ur = case substPackWitness c k0 e0 k w co ur of
    Refl -> substWitnessInst c k0 e0 (adjustPackWitness k w co) b ur

-- | Instantiate a list of case arms at a weakened witness.
shiftWitnessArms :: foreach (c :: Nat) (w :: Ty) (arms :: List Expr) -> shiftEs c (substEs Zero (typeRepl w) arms) :~: substEs Zero (typeRepl (shiftTy c w)) (shiftEs (Succ c) arms)
shiftWitnessArms c w arms = case shiftInstEs Zero c LEZero (typeRepl w) arms of
    Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
        Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Instantiate a list of case arms after coherent substitution.
substWitnessArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs c (cohEvidence k0 e0) (substEs Zero (typeRepl w) arms) :~: substEs Zero (typeRepl (substTy c (cohEvidence k0 e0) w)) (substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) arms)
substWitnessArms c k0 e0 w arms ur = case substSubstEs Zero c LEZero (cohEvidence k0 e0) (typeRepl w) arms of
    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
        Refl -> case substUnreflect c k0 e0 w ur of Refl -> Refl

-- | Weaken case arms at a representationally adjusted witness.
shiftPackArms :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) (arms :: List Expr) -> shiftEs c (substEs Zero (typeRepl (adjustPackWitness k w co)) arms) :~: substEs Zero (typeRepl (adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co))) (shiftEs (Succ c) arms)
shiftPackArms c k w co arms = case shiftPackWitness c k w co of
    Refl -> shiftWitnessArms c (adjustPackWitness k w co) arms

-- | Substitute in case arms at a representationally adjusted witness.
substPackArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs c (cohEvidence k0 e0) (substEs Zero (typeRepl (adjustPackWitness k w co)) arms) :~: substEs Zero (typeRepl (adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co))) (substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) arms)
substPackArms c k0 e0 k w co arms ur = case substPackWitness c k0 e0 k w co ur of
    Refl -> substWitnessArms c k0 e0 (adjustPackWitness k w co) arms ur

-- | Transport alternatives below the inner existential witness.
shiftNestedArms :: foreach (c :: Nat) (w :: Ty) (arms :: List Expr) -> shiftEs (Succ c) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (shiftTy c w))) (shiftEs (Succ (Succ c)) arms)
shiftNestedArms c w arms = case shiftInstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) arms of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
            Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Transport alternatives below the inner existential witness.
substNestedArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (substTy c (cohEvidence k0 e0) w))) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) arms)
substNestedArms c k0 e0 w arms ur = case substSubstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) (shiftRepl Zero (typeRepl w)) arms of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
        Refl -> case shiftSubstRepl Zero c LEZero (cohEvidence k0 e0) (typeRepl w) of
            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
                Refl -> case substUnreflect c k0 e0 w ur of Refl -> Refl

-- | Transport alternatives below the inner existential witness.
shiftNestedPackArms :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) (arms :: List Expr) -> shiftEs (Succ c) (substEs (Succ Zero) (shiftRepl Zero (typeRepl (adjustPackWitness k w co))) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co)))) (shiftEs (Succ (Succ c)) arms)
shiftNestedPackArms c k w co arms = case shiftPackWitness c k w co of
    Refl -> shiftNestedArms c (adjustPackWitness k w co) arms

-- | Transport alternatives below the inner existential witness.
substNestedPackArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (substEs (Succ Zero) (shiftRepl Zero (typeRepl (adjustPackWitness k w co))) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co)))) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) arms)
substNestedPackArms c k0 e0 k w co arms ur = case substPackWitness c k0 e0 k w co ur of
    Refl -> substNestedArms c k0 e0 (adjustPackWitness k w co) arms ur

-- | Commute the two arm substitutions with insertion.
shiftObservedArms :: foreach (c :: Nat) (w :: Ty) (p :: Expr) (arms :: List Expr) -> shiftEs c (openPackArms w p arms) :~: openPackArms (shiftTy c w) (shiftE c p) (shiftEs (Succ (Succ c)) arms)
shiftObservedArms c w p arms = case shiftInstEs Zero c LEZero (termRepl p) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) of
    Refl -> case shiftCohRepl c (CoRefl unitBody) p of
        Refl -> case shiftInstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) arms of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                    Refl -> case shiftUnreflect c w of
                        Refl -> Refl

-- | Commute the two arm substitutions with coherent substitution.
substObservedArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (p :: Expr) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs c (cohEvidence k0 e0) (openPackArms w p arms) :~: openPackArms (substTy c (cohEvidence k0 e0) w) (substE c (cohEvidence k0 e0) p) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) arms)
substObservedArms c k0 e0 w p arms ur =
    let s = cohEvidence k0 e0
     in case substSubstEs Zero c LEZero s (termRepl p) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) of
            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) p of
                Refl -> case substSubstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) (shiftRepl Zero (typeRepl w)) arms of
                    Refl -> case shiftSubstRepl Zero c LEZero s (typeRepl w) of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
                                Refl -> case substUnreflect c k0 e0 w ur of
                                    Refl -> Refl

-- | Shifting commutes with instantiating a 'SubDelay' pointwise witness.
shiftInstSizeSubDelay ::
    foreach (c :: Nat) (pw :: SizeSubEv) (j :: Ty) (ev :: SizeOrdEv) ->
    shiftSizeSub c (instSizeSubDelay pw j ev)
        :~: instSizeSubDelay (shiftSizeSub (Succ (Succ c)) pw) (shiftTy c j) (shiftSizeOrd c ev)
shiftInstSizeSubDelay c pw j ev =
    case shiftInstSizeSub Zero c LEZero (sizeOrdRepl ev) (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl j)) pw) of
        Refl -> case shiftInstSizeSub (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl j)) pw of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl j) of
                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect j) of
                    Refl -> case shiftUnreflect c j of
                        Refl -> Refl

-- | Coherent substitution commutes with instantiating a 'SubDelay' pointwise witness.
substInstSizeSubDelay ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (pw :: SizeSubEv) (j :: Ty) (ev :: SizeOrdEv) ->
    unreflect (reflect e0) :~: e0 ->
    substSizeSub c (cohEvidence k0 e0) (instSizeSubDelay pw j ev)
        :~: instSizeSubDelay
                (substSizeSub (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) pw)
                (substTy c (cohEvidence k0 e0) j)
                (substSizeOrd c (cohEvidence k0 e0) ev)
substInstSizeSubDelay c k0 e0 pw j ev ur =
    let s = cohEvidence k0 e0
     in case substSubstSizeSub Zero c LEZero s (sizeOrdRepl ev) (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl j)) pw) of
            Refl -> case substSubstSizeSub (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) (shiftRepl Zero (typeRepl j)) pw of
                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                    Refl -> case shiftSubstRepl Zero c LEZero s (typeRepl j) of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect j) of
                            Refl -> case substUnreflect c k0 e0 j ur of
                                Refl -> Refl
