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
    substCall (..),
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
    shiftPushXsOrd (..),
    substPushXsOrd (..),
    shiftPushEsOrd (..),
    substPushEsOrd (..),
    shiftPushKosOrd (..),
    substPushKosOrd (..),
    shiftPushXsOrdR (..),
    substPushXsOrdR (..),
    shiftPushEsOrdR (..),
    substPushEsOrdR (..),
    shiftPushKosOrdR (..),
    substPushKosOrdR (..),
    applyOrdSlotOrder (..),
    applySlotsFields (..),
    pushXsOrdSlotOrder (..),
    pushKosOrdSlotOrder (..),
    pushEsOrdSlotOrder (..),
    pushXsOrdRSlotOrder (..),
    pushKosOrdRSlotOrder (..),
    pushEsOrdRSlotOrder (..),
    shiftRevAppendTys (..),
    shiftRevTys (..),
    substRevAppendTys (..),
    substRevTys (..),
    shiftInstSlotAt (..),
    substInstSlotAt (..),
    shiftAdjusted (..),
    substAdjusted (..),
    shiftPiDRight (..),
    shiftPiDRightR (..),
    substPiDRight (..),
    substPiDRightR (..),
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
import DHCore.Dep.Step (LamValue (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (SlotsOk (..))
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
substReflect c k0 e0 (EVar x) = reflectVar k0 e0 (thick c x)
substReflect c k0 e0 (ECon d i ts ord xs kos es) = substReflectCon c k0 e0 d i ts ord xs kos es
substReflect _ _ _ (ELam _ _) = Refl
substReflect _ _ _ (ELit _) = Refl
substReflect _ _ _ (ELamR vis _ _) = Refl
substReflect _ _ _ (EApp _ _) = Refl
substReflect _ _ _ (ETLam _ _) = Refl
substReflect _ _ _ (ETApp _ _) = Refl
substReflect _ _ _ (ECoLam _ _ _) = Refl
substReflect _ _ _ (ECoLamR _ _ _) = Refl
substReflect _ _ _ (ECoApp _ _) = Refl
substReflect _ _ _ (ECoAppR _ _) = Refl
substReflect _ _ _ (EPack _ _ _) = Refl
substReflect _ _ _ (EUnpack _ _ _ _) = Refl
substReflect _ _ _ (EPrivateField _ _ _) = Refl
substReflect _ _ _ (EObservedCase _ _ _ _ _) = Refl
substReflect _ _ _ (EObservedField _ _ _) = Refl
substReflect _ _ _ (EUnpackNested _ _ _ _) = Refl
substReflect _ _ _ (EUnpackCase _ _ _ _) = Refl
substReflect _ _ _ (EUnpackPack _ _ _ _) = Refl
substReflect _ _ _ (ECast _ _) = Refl
substReflect _ _ _ (ECastR _ _) = Refl
substReflect _ _ _ (ECaseMatch _ _ _ _) = Refl
substReflect _ _ _ (ECaseLit _ _ _ _ _) = Refl
substReflect _ _ _ (ECase _ _ _) = Refl
substReflect _ _ _ (ECaseR _ _ _ _ _) = Refl
substReflect _ _ _ (ELet _ _ _) = Refl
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
allTagTmLenSubst _ _ (TagRet : _) _ = Refl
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
shiftTConSpineAcc _ (TPrim _) _ eq = case eq of {}
shiftTConSpineAcc _ (THidden _) _ eq = case eq of {}
shiftTConSpineAcc _ (TFam _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TExists _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TArr _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TAll _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TPi _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCoArr _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCoArrR _ _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCast _ _) _ eq = case eq of {}
shiftTConSpineAcc _ (TCo _) _ eq = case eq of {}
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
substTConSpineAcc _ _ (TPrim _) _ eq = case eq of {}
substTConSpineAcc _ _ (THidden _) _ eq = case eq of {}
substTConSpineAcc _ _ (TFam _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TExists _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TArr _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TAll _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TPi _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCoArr _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCoArrR _ _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCast _ _) _ eq = case eq of {}
substTConSpineAcc _ _ (TCo _) _ eq = case eq of {}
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
shiftTConSpineCastAcc _ (THidden _) _ Refl = Refl
shiftTConSpineCastAcc _ (TFam _ _) _ Refl = Refl
shiftTConSpineCastAcc c (TApp f a) acc eq = shiftTConSpineCastAcc c f (a : acc) eq
shiftTConSpineCastAcc _ (TCon _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TVar _) _ eq = case eq of {}
shiftTConSpineCastAcc _ TMatchability _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPrim _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TExists _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TArr _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TAll _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPi _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TCoArr _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TCoArrR _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TPro _ _ _ _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TTm _) _ eq = case eq of {}
shiftTConSpineCastAcc _ (TCo _) _ eq = case eq of {}

-- | A substitution keeps 'IsCastSpine'.
substTConSpineCastAcc ::
    foreach (c :: Nat) (s :: Repl) (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsCastSpine ->
    tConSpineAcc (substTy c s u) (substTys c s acc) :~: IsCastSpine
substTConSpineCastAcc _ _ (TCast _ _) _ Refl = Refl
substTConSpineCastAcc _ _ (THidden _) _ Refl = Refl
substTConSpineCastAcc _ _ (TFam _ _) _ Refl = Refl
substTConSpineCastAcc c s (TApp f a) acc eq = substTConSpineCastAcc c s f (a : acc) eq
substTConSpineCastAcc _ _ (TCon _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TVar _) _ eq = case eq of {}
substTConSpineCastAcc _ _ TMatchability _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPrim _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TExists _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TArr _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TAll _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPi _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TCoArr _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TCoArrR _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TPro _ _ _ _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TTm _) _ eq = case eq of {}
substTConSpineCastAcc _ _ (TCo _) _ eq = case eq of {}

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
shiftApplyOrd _ (TagCo : _) _ _ [] _ = Refl
shiftApplyOrd c (TagPrim : ord) f xs kos (e : es) = case shiftApplyOrd c ord (EApp f (ELam TMatchability (shiftE Zero e))) xs kos es of
    Refl -> case shiftShiftE (LEZero :: LE Zero c) e of Refl -> Refl
shiftApplyOrd _ (TagPrim : _) _ _ _ [] = Refl
shiftApplyOrd c (TagTm : ord) f xs kos (e : es) = case shiftApplyOrd c ord (EApp f e) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTm : _) _ _ _ [] = Refl
shiftApplyOrd c (TagRet : ord) f xs kos (e : es) = case shiftApplyOrd c ord (EApp f e) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagRet : _) _ _ _ [] = Refl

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
substApplyOrd _ _ (TagCo : _) _ _ [] _ = Refl
substApplyOrd c s (TagPrim : ord) f xs kos (e : es) = case substApplyOrd c s ord (EApp f (ELam TMatchability (shiftE Zero e))) xs kos es of
    Refl -> case shiftSubstE Zero c LEZero s e of Refl -> Refl
substApplyOrd _ _ (TagPrim : _) _ _ _ [] = Refl
substApplyOrd c s (TagTm : ord) f xs kos (e : es) = case substApplyOrd c s ord (EApp f e) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTm : _) _ _ _ [] = Refl
substApplyOrd c s (TagRet : ord) f xs kos (e : es) = case substApplyOrd c s ord (EApp f e) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagRet : _) _ _ _ [] = Refl

-- | A shift moves into the tagged existentials of a pushed constructor.
shiftPushXsOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftTys c (pushXsOrd ord j co xs k xs0 kos0 es0)
        :~: pushXsOrd ord j (shiftCo c co) (shiftTys c xs) k (shiftTys c xs0) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushXsOrd _ [] _ _ _ _ _ _ _ = Refl
shiftPushXsOrd c (TagTy : ord) j co (_ : xs) k xs0 kos0 es0 = case shiftPushXsOrd c ord j co xs k xs0 kos0 es0 of
    Refl -> Refl
shiftPushXsOrd c (TagTy : ord) j co [] k xs0 kos0 es0 = shiftPushXsOrd c ord j co [] k xs0 kos0 es0
shiftPushXsOrd c (TagTyK : ord) j co (x : xs) k xs0 kos0 es0 = case shiftUnreflect c x of
    Refl -> case shiftPushXsOrd c ord j co xs (Succ k) xs0 kos0 es0 of
        Refl -> Refl
shiftPushXsOrd c (TagTyK : ord) j co [] k xs0 kos0 es0 = shiftPushXsOrd c ord j co [] (Succ k) xs0 kos0 es0
shiftPushXsOrd c (TagTyArr : ord) j co (_ : xs) k xs0 kos0 es0 = case shiftPushXsOrd c ord j co xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
shiftPushXsOrd c (TagTyArr : ord) j co [] k xs0 kos0 es0 = shiftPushXsOrd c ord j co [] (Succ k) xs0 kos0 es0
shiftPushXsOrd c (TagCo : ord) j co xs k xs0 kos0 es0 = shiftPushXsOrd c ord j co xs (Succ (Succ k)) xs0 kos0 es0
shiftPushXsOrd c (TagTm : ord) j co xs k xs0 kos0 es0 = shiftPushXsOrd c ord j co xs (Succ k) xs0 kos0 es0
shiftPushXsOrd c (TagPrim : ord) j co xs k xs0 kos0 es0 = shiftPushXsOrd c ord j co xs (Succ k) xs0 kos0 es0
shiftPushXsOrd c (TagRet : ord) j co xs k xs0 kos0 es0 = shiftPushXsOrd c ord j co xs (Succ k) xs0 kos0 es0

-- | A coherent substitution moves into the tagged existentials of a pushed constructor.
substPushXsOrd ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    substTys c (cohEvidence k0 e0) (pushXsOrd ord j co xs k xs0 kos0 es0)
        :~: pushXsOrd
                ord
                j
                (substCo c (cohEvidence k0 e0) co)
                (substTys c (cohEvidence k0 e0) xs)
                k
                (substTys c (cohEvidence k0 e0) xs0)
                (substRArgs c (cohEvidence k0 e0) kos0)
                (substEs c (cohEvidence k0 e0) es0)
substPushXsOrd _ _ _ _ [] _ _ _ _ _ _ _ = Refl
substPushXsOrd c k0 e0 ur (TagTy : ord) j co (_ : xs) k xs0 kos0 es0 = case substPushXsOrd c k0 e0 ur ord j co xs k xs0 kos0 es0 of
    Refl -> Refl
substPushXsOrd c k0 e0 ur (TagTy : ord) j co [] k xs0 kos0 es0 = substPushXsOrd c k0 e0 ur ord j co [] k xs0 kos0 es0
substPushXsOrd c k0 e0 ur (TagTyK : ord) j co (x : xs) k xs0 kos0 es0 = case substUnreflect c k0 e0 x ur of
    Refl -> case substPushXsOrd c k0 e0 ur ord j co xs (Succ k) xs0 kos0 es0 of
        Refl -> Refl
substPushXsOrd c k0 e0 ur (TagTyK : ord) j co [] k xs0 kos0 es0 = substPushXsOrd c k0 e0 ur ord j co [] (Succ k) xs0 kos0 es0
substPushXsOrd c k0 e0 ur (TagTyArr : ord) j co (_ : xs) k xs0 kos0 es0 = case substPushXsOrd c k0 e0 ur ord j co xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
substPushXsOrd c k0 e0 ur (TagTyArr : ord) j co [] k xs0 kos0 es0 = substPushXsOrd c k0 e0 ur ord j co [] (Succ k) xs0 kos0 es0
substPushXsOrd c k0 e0 ur (TagCo : ord) j co xs k xs0 kos0 es0 = substPushXsOrd c k0 e0 ur ord j co xs (Succ (Succ k)) xs0 kos0 es0
substPushXsOrd c k0 e0 ur (TagTm : ord) j co xs k xs0 kos0 es0 = substPushXsOrd c k0 e0 ur ord j co xs (Succ k) xs0 kos0 es0
substPushXsOrd c k0 e0 ur (TagPrim : ord) j co xs k xs0 kos0 es0 = substPushXsOrd c k0 e0 ur ord j co xs (Succ k) xs0 kos0 es0
substPushXsOrd c k0 e0 ur (TagRet : ord) j co xs k xs0 kos0 es0 = substPushXsOrd c k0 e0 ur ord j co xs (Succ k) xs0 kos0 es0

-- | A shift moves into the tagged fields of a pushed constructor.
shiftPushEsOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftEs c (pushEsOrd ord j co xs k kos es kos0 es0) :~: pushEsOrd ord j (shiftCo c co) (shiftTys c xs) k (shiftRArgs c kos) (shiftEs c es) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushEsOrd _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushEsOrd c (TagTy : ord) j co xs k kos es kos0 es0 = case shiftPushEsOrd c ord j co xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagTyK : ord) j co xs k kos es kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagTyArr : ord) j co xs k kos es kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagCo : ord) j co xs k [] es kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagPrim : ord) j co xs k kos (_ : es) kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagTm : ord) j co xs k kos [] kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagPrim : ord) j co xs k kos [] kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagRet : ord) j co xs k kos (_ : es) kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagRet : ord) j co xs k kos [] kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged fields of a pushed constructor.
substPushEsOrd ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    substEs c s (pushEsOrd ord j co xs k kos es kos0 es0) :~: pushEsOrd ord j (substCo c s co) (substTys c s xs) k (substRArgs c s kos) (substEs c s es) (substRArgs c s kos0) (substEs c s es0)
substPushEsOrd _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushEsOrd c s (TagTy : ord) j co xs k kos es kos0 es0 = case substPushEsOrd c s ord j co xs k kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagTyK : ord) j co xs k kos es kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagTyArr : ord) j co xs k kos es kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = case substPushEsOrd c s ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagCo : ord) j co xs k [] es kos0 es0 = case substPushEsOrd c s ord j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagPrim : ord) j co xs k kos (_ : es) kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagTm : ord) j co xs k kos [] kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagPrim : ord) j co xs k kos [] kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagRet : ord) j co xs k kos (_ : es) kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagRet : ord) j co xs k kos [] kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into the tagged equation coercions of a pushed constructor.
shiftPushKosOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    shiftRArgs c (pushKosOrd ord j co xs k kos es kos0 es0) :~: pushKosOrd ord j (shiftCo c co) (shiftTys c xs) k (shiftRArgs c kos) (shiftEs c es) (shiftRArgs c kos0) (shiftEs c es0)
shiftPushKosOrd _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushKosOrd c (TagTy : ord) j co xs k kos es kos0 es0 = case shiftPushKosOrd c ord j co xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagTyK : ord) j co xs k kos es kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagTyArr : ord) j co xs k kos es kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagCo : ord) j co xs k (RANom _ : kos) es kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagCo : ord) j co xs k (RARep _ : kos) es kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagCo : ord) j co xs k (RAPhant _ _ : kos) es kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagCo : ord) j co xs k [] es kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagPrim : ord) j co xs k kos (_ : es) kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagTm : ord) j co xs k kos [] kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagPrim : ord) j co xs k kos [] kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagRet : ord) j co xs k kos (_ : es) kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagRet : ord) j co xs k kos [] kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged equation coercions of a pushed constructor.
substPushKosOrd ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    substRArgs c s (pushKosOrd ord j co xs k kos es kos0 es0) :~: pushKosOrd ord j (substCo c s co) (substTys c s xs) k (substRArgs c s kos) (substEs c s es) (substRArgs c s kos0) (substEs c s es0)
substPushKosOrd _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushKosOrd c s (TagTy : ord) j co xs k kos es kos0 es0 = case substPushKosOrd c s ord j co xs k kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagTyK : ord) j co xs k kos es kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagTyArr : ord) j co xs k kos es kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagCo : ord) j co xs k (RANom _ : kos) es kos0 es0 = case substPushKosOrd c s ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagCo : ord) j co xs k (RARep _ : kos) es kos0 es0 = case substPushKosOrd c s ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagCo : ord) j co xs k (RAPhant _ _ : kos) es kos0 es0 = case substPushKosOrd c s ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagCo : ord) j co xs k [] es kos0 es0 = case substPushKosOrd c s ord j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagPrim : ord) j co xs k kos (_ : es) kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagTm : ord) j co xs k kos [] kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagPrim : ord) j co xs k kos [] kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagRet : ord) j co xs k kos (_ : es) kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagRet : ord) j co xs k kos [] kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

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
shiftPushXsOrdR c (TagRet : ord) j rco xs k xs0 kos0 es0 = shiftPushXsOrdR c ord j rco xs (Succ k) xs0 kos0 es0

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
substPushXsOrdR c k0 e0 ur (TagRet : ord) j rco xs k xs0 kos0 es0 = substPushXsOrdR c k0 e0 ur ord j rco xs (Succ k) xs0 kos0 es0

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
shiftPushEsOrdR c (TagRet : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagRet : ord) j rco xs k kos [] kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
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
substPushEsOrdR c s (TagRet : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagRet : ord) j rco xs k kos [] kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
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
shiftPushKosOrdR c (TagRet : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagRet : ord) j rco xs k kos [] kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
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
substPushKosOrdR c s (TagRet : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagRet : ord) j rco xs k kos [] kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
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
applyOrdSlotOrder (SEq _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (applyEvidence f k) xs kos es
applyOrdSlotOrder (SEqR _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (applyEvidence f k) xs kos es
applyOrdSlotOrder (SEq _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SEqR _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SField _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f e) xs kos es
applyOrdSlotOrder (SPrimField _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f (ELam TMatchability (shiftE Zero e))) xs kos es
applyOrdSlotOrder (SField _ : _) _ _ _ [] = Refl
applyOrdSlotOrder (SPrimField _ : _) _ _ _ [] = Refl
applyOrdSlotOrder (SRField _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f e) xs kos es
applyOrdSlotOrder (SRField _ : _) _ _ _ [] = Refl

-- | The application at an all-fields telescope is the application to its fields.
applySlotsFields ::
    foreach (slots :: List Slot) (f :: Expr) (es :: List Expr) ->
    FieldsOf slots fs ->
    SlotsOk sig g slots [] [] es env ->
    applySlots slots f [] [] es :~: applyArgs f es
applySlotsFields [] _ [] FieldsOfNil SlotsNil = Refl
applySlotsFields (SField _ : slots) f (e : es) (FieldsOfCons fs) (SlotsField _ rest) = applySlotsFields slots (EApp f e) es fs rest

-- | The tagged pushed existentials at the tags of a telescope are its pushed existentials.
pushXsOrdSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushXsOrd (slotOrder slots) j co xs k xs0 kos0 es0 :~: pushXs slots j co xs k xs0 kos0 es0
pushXsOrdSlotOrder [] _ _ _ _ _ _ _ = Refl
pushXsOrdSlotOrder (SEx KType : slots) j co (_ : xs) k xs0 kos0 es0 = case pushXsOrdSlotOrder slots j co xs k xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdSlotOrder (SEx (KUnboxed _) : slots) j co (_ : xs) k xs0 kos0 es0 = case pushXsOrdSlotOrder slots j co xs k xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdSlotOrder (SEx KType : slots) j co [] k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co [] k xs0 kos0 es0
pushXsOrdSlotOrder (SEx (KUnboxed _) : slots) j co [] k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co [] k xs0 kos0 es0
pushXsOrdSlotOrder (SEx (KTy _) : slots) j co (_ : xs) k xs0 kos0 es0 = case pushXsOrdSlotOrder slots j co xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdSlotOrder (SEx (KTy _) : slots) j co [] k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co [] (Succ k) xs0 kos0 es0
pushXsOrdSlotOrder (SEx (KFun _ _ _) : slots) j co (_ : xs) k xs0 kos0 es0 = case pushXsOrdSlotOrder slots j co xs (Succ k) xs0 kos0 es0 of
    Refl -> Refl
pushXsOrdSlotOrder (SEx (KFun _ _ _) : slots) j co [] k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co [] (Succ k) xs0 kos0 es0
pushXsOrdSlotOrder (SEq _ : slots) j co xs k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdSlotOrder (SEqR _ : slots) j co xs k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdSlotOrder (SField _ : slots) j co xs k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co xs (Succ k) xs0 kos0 es0
pushXsOrdSlotOrder (SPrimField _ : slots) j co xs k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co xs (Succ k) xs0 kos0 es0
pushXsOrdSlotOrder (SRField _ : slots) j co xs k xs0 kos0 es0 = pushXsOrdSlotOrder slots j co xs (Succ k) xs0 kos0 es0

-- | The tagged pushed coercions at the tags of a telescope are its pushed coercions.
pushKosOrdSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushKosOrd (slotOrder slots) j co xs k kos es kos0 es0 :~: pushKos slots j co xs k kos es kos0 es0
pushKosOrdSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushKosOrdSlotOrder (SEx KType : slots) j co xs k kos es kos0 es0 = pushKosOrdSlotOrder slots j co xs k kos es kos0 es0
pushKosOrdSlotOrder (SEx (KUnboxed _) : slots) j co xs k kos es kos0 es0 = pushKosOrdSlotOrder slots j co xs k kos es kos0 es0
pushKosOrdSlotOrder (SEx (KTy _) : slots) j co xs k kos es kos0 es0 = pushKosOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0
pushKosOrdSlotOrder (SEx (KFun _ _ _) : slots) j co xs k kos es kos0 es0 = pushKosOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0
pushKosOrdSlotOrder (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SEqR _ : slots) j co xs k (_ : kos) es kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SEq _ : slots) j co xs k [] es kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SEqR _ : slots) j co xs k [] es kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SPrimField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SField _ : slots) j co xs k kos [] kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SPrimField _ : slots) j co xs k kos [] kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SRField _ : slots) j co xs k kos [] kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged pushed fields at the tags of a telescope are its pushed fields.
pushEsOrdSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushEsOrd (slotOrder slots) j co xs k kos es kos0 es0 :~: pushEs slots j co xs k kos es kos0 es0
pushEsOrdSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushEsOrdSlotOrder (SEx KType : slots) j co xs k kos es kos0 es0 = pushEsOrdSlotOrder slots j co xs k kos es kos0 es0
pushEsOrdSlotOrder (SEx (KUnboxed _) : slots) j co xs k kos es kos0 es0 = pushEsOrdSlotOrder slots j co xs k kos es kos0 es0
pushEsOrdSlotOrder (SEx (KTy _) : slots) j co xs k kos es kos0 es0 = pushEsOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0
pushEsOrdSlotOrder (SEx (KFun _ _ _) : slots) j co xs k kos es kos0 es0 = pushEsOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0
pushEsOrdSlotOrder (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SEqR _ : slots) j co xs k (_ : kos) es kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SEq _ : slots) j co xs k [] es kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SEqR _ : slots) j co xs k [] es kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SPrimField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SField _ : slots) j co xs k kos [] kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SPrimField _ : slots) j co xs k kos [] kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SRField _ : slots) j co xs k kos [] kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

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
pushXsOrdRSlotOrder (SEq _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRSlotOrder (SEqR _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdRSlotOrder (SField _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SPrimField _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0
pushXsOrdRSlotOrder (SRField _ : slots) j rco xs k xs0 kos0 es0 = pushXsOrdRSlotOrder slots j rco xs (Succ k) xs0 kos0 es0

-- | The tagged representationally pushed coercions at the tags of a telescope are its pushed coercions.
pushKosOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    pushKosOrdR (slotOrder slots) j rco xs k kos es kos0 es0 :~: pushKosR slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushKosOrdRSlotOrder (SEx KType : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KUnboxed _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KTy _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0
pushKosOrdRSlotOrder (SEq _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEq _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEqR _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SField _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SRField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SRField _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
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
pushEsOrdRSlotOrder (SEq _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEq _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEqR _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SField _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SRField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SRField _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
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

-- | Inserting an outer variable also moves under the forall binder.
shiftAdjusted ::
    foreach (c :: Nat) (gamma :: RCo) (b :: Ty) ->
    shiftTy (Succ c) (AdjustedBody gamma b) :~: AdjustedBody (shiftRCo c gamma) (shiftTy (Succ c) b)
shiftAdjusted c gamma b =
    case shiftInstTy Zero (Succ c) LEZero (typeRepl (TCast (TVar Zero) (shiftRCo Zero gamma))) (shiftTy (Succ Zero) b) of
        Refl -> case shiftShiftRCo (LEZero :: LE Zero c) gamma of
            Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b of
                Refl -> Refl

-- | The binder keeps both depth spaces under substitution of role-indexed evidence.
substAdjusted ::
    foreach (c :: Nat) (k :: RArg) (e :: Expr) (gamma :: RCo) (b :: Ty) ->
    substTy (Succ c) (shiftRepl Zero (cohEvidence k e)) (AdjustedBody gamma b)
        :~: AdjustedBody (substRCo c (cohEvidence k e) gamma) (substTy (Succ c) (shiftRepl Zero (cohEvidence k e)) b)
substAdjusted c k e gamma b =
    case substSubstTy Zero (Succ c) LEZero (shiftRepl Zero (cohEvidence k e)) (typeRepl (TCast (TVar Zero) (shiftRCo Zero gamma))) (shiftTy (Succ Zero) b) of
        Refl -> case shiftSubstRCo Zero c LEZero (cohEvidence k e) gamma of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k e) of
                Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k e)) b of
                    Refl -> Refl

-- | Shifting commutes with the right-hand body cast of 'CoPiD'.
shiftPiDRight ::
    foreach (c :: Nat) (c1 :: Co) (b2 :: Ty) ->
    shiftTy (Succ c) (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))))
        :~: instTm (shiftTy (Succ Zero) (shiftTy (Succ c) b2)) (ECast (EVar Zero) (CoSym (shiftCo Zero (shiftCo c c1))))
shiftPiDRight c c1 b2 =
    case shiftInstTy Zero (Succ c) LEZero (termRepl (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) (shiftTy (Succ Zero) b2) of
        Refl ->
            case shiftCohRepl (Succ c) (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))) of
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
            case shiftCohRepl (Succ c) (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))) of
                Refl -> case shiftShiftRCo (LEZero :: LE Zero c) r1 of
                    Refl -> case shiftShiftTy (LESucc LEZero :: LE (Succ Zero) (Succ c)) b2 of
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
                    (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
                    (ECast (EVar Zero) (CoSym (shiftCo Zero c1))) of
                    Refl -> case shiftSubstCo Zero c LEZero (cohEvidence k0 e0) c1 of
                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
                            Refl -> case shiftSubstTy (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) b2 of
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
                    (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))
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
shiftInstSlotAtEnv c (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv _ (SEqR (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
shiftInstSlotAtEnv c (SField f : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env f of
    Refl -> Refl
shiftInstSlotAtEnv c (SPrimField _ : _) Zero env _ _ _ eq = case eq of {}
shiftInstSlotAtEnv c (SField _ : slots) (Succ k) env xs kos (_ : es) eq = shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv c (SPrimField _ : slots) (Succ k) env xs kos (_ : es) eq = shiftInstSlotAtEnv c slots k env xs kos es eq
shiftInstSlotAtEnv _ (SField _ : _) (Succ _) _ _ _ [] eq = case eq of {}
shiftInstSlotAtEnv _ (SPrimField _ : _) (Succ _) _ _ _ [] eq = case eq of {}
shiftInstSlotAtEnv c (SRField f : _) Zero env _ _ _ Refl = case shiftParamsDTy Zero c env f of
    Refl -> Refl
shiftInstSlotAtEnv c (SRField _ : slots) (Succ k) env xs kos (e : es) eq = case shiftReflect c e of
    Refl -> shiftInstSlotAtEnv c slots k (ArgTy (reflect e) : env) xs kos es eq
shiftInstSlotAtEnv _ (SRField _ : _) (Succ _) _ _ _ [] eq = case eq of {}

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
substInstSlotAtEnv c k0 e0 ur (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) env xs (_ : kos) es eq =
    substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv _ _ _ _ (SEqR (MkEqn _ _) : _) (Succ (Succ _)) _ _ [] _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SField f : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env f of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SPrimField _ : _) Zero env _ _ _ eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SField _ : slots) (Succ k) env xs kos (_ : es) eq = substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv c k0 e0 ur (SPrimField _ : slots) (Succ k) env xs kos (_ : es) eq = substInstSlotAtEnv c k0 e0 ur slots k env xs kos es eq
substInstSlotAtEnv _ _ _ _ (SField _ : _) (Succ _) _ _ _ [] eq = case eq of {}
substInstSlotAtEnv _ _ _ _ (SPrimField _ : _) (Succ _) _ _ _ [] eq = case eq of {}
substInstSlotAtEnv c k0 e0 ur (SRField f : _) Zero env _ _ _ Refl = case substParamsDUTy Zero c k0 e0 ur env f of
    Refl -> Refl
substInstSlotAtEnv c k0 e0 ur (SRField _ : slots) (Succ k) env xs kos (e : es) eq = case substReflect c k0 e0 e of
    Refl -> substInstSlotAtEnv c k0 e0 ur slots k (ArgTy (reflect e) : env) xs kos es eq
substInstSlotAtEnv _ _ _ _ (SRField _ : _) (Succ _) _ _ _ [] eq = case eq of {}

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

-- | A substitution keeps a lambda value.
lamSubst :: foreach (c :: Nat) (s :: Repl) -> LamValue v -> LamValue (substE c s v)
lamSubst _ _ LVLam = LVLam
lamSubst _ _ LVLamR = LVLamR
lamSubst _ _ LVTLam = LVTLam
lamSubst _ _ LVCoLam = LVCoLam
lamSubst _ _ LVCoLamR = LVCoLamR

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
    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect w) of
        Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Coherent substitution commutes with instantiation at a type witness.
substWitnessInst :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (b :: Ty) -> unreflect (reflect e0) :~: e0 -> substTy c (cohEvidence k0 e0) (instTy b w) :~: instTy (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (substTy c (cohEvidence k0 e0) w)
substWitnessInst c k0 e0 w b ur = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl w) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect w) of
        Refl -> case substUnreflect c k0 e0 w ur of Refl -> Refl

-- | Weakening preserves the cast selected by the outer kind tag.
shiftPackWitness :: foreach (c :: Nat) (k :: Kind) (w :: Ty) (co :: RCo) -> shiftTy c (adjustPackWitness k w co) :~: adjustPackWitness (shiftKind c k) (shiftTy c w) (shiftRCo c co)
shiftPackWitness _ KType _ _ = Refl
shiftPackWitness _ (KUnboxed _) _ _ = Refl
shiftPackWitness c (KTy _) w _ = case shiftUnreflect c w of Refl -> Refl
shiftPackWitness _ (KFun _ _ _) _ _ = Refl

-- | Coherent substitution preserves the cast selected by the outer kind tag.
substPackWitness :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Kind) (w :: Ty) (co :: RCo) -> unreflect (reflect e0) :~: e0 -> substTy c (cohEvidence k0 e0) (adjustPackWitness k w co) :~: adjustPackWitness (substKind c (cohEvidence k0 e0) k) (substTy c (cohEvidence k0 e0) w) (substRCo c (cohEvidence k0 e0) co)
substPackWitness _ _ _ KType _ _ _ = Refl
substPackWitness _ _ _ (KUnboxed _) _ _ _ = Refl
substPackWitness c k0 e0 (KTy _) w _ ur = case substUnreflect c k0 e0 w ur of Refl -> Refl
substPackWitness _ _ _ (KFun _ _ _) _ _ _ = Refl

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
    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect w) of
        Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Instantiate a list of case arms after coherent substitution.
substWitnessArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs c (cohEvidence k0 e0) (substEs Zero (typeRepl w) arms) :~: substEs Zero (typeRepl (substTy c (cohEvidence k0 e0) w)) (substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) arms)
substWitnessArms c k0 e0 w arms ur = case substSubstEs Zero c LEZero (cohEvidence k0 e0) (typeRepl w) arms of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect w) of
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
        Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect w) of
            Refl -> case shiftUnreflect c w of Refl -> Refl

-- | Transport alternatives below the inner existential witness.
substNestedArms :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (w :: Ty) (arms :: List Expr) -> unreflect (reflect e0) :~: e0 -> substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms) :~: substEs (Succ Zero) (shiftRepl Zero (typeRepl (substTy c (cohEvidence k0 e0) w))) (substEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) arms)
substNestedArms c k0 e0 w arms ur = case substSubstEs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (cohEvidence k0 e0)) (shiftRepl Zero (typeRepl w)) arms of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) (cohEvidence k0 e0) of
        Refl -> case shiftSubstRepl Zero c LEZero (cohEvidence k0 e0) (typeRepl w) of
            Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect w) of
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
