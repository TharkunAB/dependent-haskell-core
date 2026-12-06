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
    shiftCoLeft (..),
    shiftCoRight (..),
    shiftRCoLeft (..),
    shiftRCoRight (..),
    substCoLeft (..),
    substCoRight (..),
    substRCoLeft (..),
    substRCoRight (..),
    valueShift (..),
    valueSubst (..),
    shiftPackWitness (..),
    substPackWitness (..),
    shiftWitnessInst (..),
    substWitnessInst (..),
    shiftPackInst (..),
    substPackInst (..),
    stepShift (..),
    stepSubst (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Ends
import DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..))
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
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Reflect (allTagTmLenShift (..), shiftCohEvidence (..), shiftCohRepl (..), shiftReflect (..))
import DHCore.Dep.Retained (shiftRetFun, substRetFun)
import DHCore.Dep.Sig
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (SlotsOk (..))
import DHCore.Type (thick)
import Data.Kind (Type)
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

-- | A shift moves into a list position that exists.
shiftNthMay ::
    forall t.
    foreach (c :: Nat) (ts :: List Ty) (k :: Nat) ->
    nthMay ts k :~: Just t ->
    nthMay (shiftTys c ts) k :~: Just (shiftTy c t)
shiftNthMay _ [] _ eq = case eq of {}
shiftNthMay _ (_ : _) Zero Refl = Refl
shiftNthMay c (_ : ts) (Succ k) eq = shiftNthMay c ts k eq

-- | A substitution moves into a list position that exists.
substNthMay ::
    forall t.
    foreach (c :: Nat) (s :: Repl) (ts :: List Ty) (k :: Nat) ->
    nthMay ts k :~: Just t ->
    nthMay (substTys c s ts) k :~: Just (substTy c s t)
substNthMay _ _ [] _ eq = case eq of {}
substNthMay _ _ (_ : _) Zero Refl = Refl
substNthMay c s (_ : ts) (Succ k) eq = substNthMay c s ts k eq

-- | Witness that a 'Maybe' value is 'Just', carrying its retained payload.
type IsJust :: forall a. Maybe a -> Type
data IsJust m where
    IsJust :: foreach (x :: a) -> IsJust (Just x)

-- | Witness that two 'Maybe' values are both 'Just', carrying both retained payloads.
type IsJust2 :: forall a b. Maybe a -> Maybe b -> Type
data IsJust2 m1 m2 where
    IsJust2 :: foreach (x :: a) (y :: b) -> IsJust2 (Just x) (Just y)

-- | The three components of a computable case endpoint.
type CaseParts :: Maybe Ty -> Maybe Ty -> Maybe (List Ty) -> Type
data CaseParts r s as where
    CaseParts :: foreach (r :: Ty) (s :: Ty) (as :: List Ty) -> CaseParts (Just r) (Just s) (Just as)

-- | Recover the index and the ordinary components of a retained case endpoint.
data RetainedCaseParts i r s as where
    RetainedCaseParts :: IsJust i -> CaseParts r s as -> RetainedCaseParts i r s as

-- | Invert a successful retained case endpoint computation.
retainedCaseParts ::
    foreach (i :: Maybe Ty) (k :: Co) (r :: Maybe Ty) (s :: Maybe Ty) (as :: Maybe (List Ty)) ->
    retainedCaseEnd i k r s as :~: Just t -> RetainedCaseParts i r s as
retainedCaseParts Nothing _ _ _ _ eq = case eq of {}
retainedCaseParts (Just _) _ Nothing _ _ eq = case eq of {}
retainedCaseParts (Just _) _ (Just _) Nothing _ eq = case eq of {}
retainedCaseParts (Just _) _ (Just _) (Just _) Nothing eq = case eq of {}
retainedCaseParts (Just i) _ (Just r) (Just s) (Just as) _ = RetainedCaseParts (IsJust i) (CaseParts r s as)

-- | Invert a successful computation of a case endpoint.
caseEndJust ::
    foreach (r :: Maybe Ty) (s :: Maybe Ty) (as :: Maybe (List Ty)) ->
    caseEnd r s as :~: Just t -> CaseParts r s as
caseEndJust Nothing _ _ eq = case eq of {}
caseEndJust (Just _) Nothing _ eq = case eq of {}
caseEndJust (Just _) (Just _) Nothing eq = case eq of {}
caseEndJust (Just r) (Just s) (Just as) _ = CaseParts r s as

-- | Extract the 'Just' inputs of 'arrEnd'.
arrEndJust :: forall t. foreach (mf :: Ty) (m1 :: Maybe Ty) (m2 :: Maybe Ty) -> arrEnd mf m1 m2 :~: Just t -> IsJust2 m1 m2
arrEndJust _ Nothing _ eq = case eq of {}
arrEndJust _ (Just _) Nothing eq = case eq of {}
arrEndJust _ (Just u) (Just v) _ = IsJust2 u v

-- | Extract the 'Just' inputs of 'appEnd'.
appEndJust :: forall t. foreach (m1 :: Maybe Ty) (m2 :: Maybe Ty) -> appEnd m1 m2 :~: Just t -> IsJust2 m1 m2
appEndJust Nothing _ eq = case eq of {}
appEndJust (Just _) Nothing eq = case eq of {}
appEndJust (Just u) (Just v) _ = IsJust2 u v

-- | Extract the 'Just' input of 'appLEnd'.
appLEndJust :: forall t. foreach (m :: Maybe Ty) -> appLEnd m :~: Just t -> IsJust m
appLEndJust Nothing eq = case eq of {}
appLEndJust (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'appREnd'.
appREndJust :: forall t. foreach (m :: Maybe Ty) -> appREnd m :~: Just t -> IsJust m
appREndJust Nothing eq = case eq of {}
appREndJust (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'conEndOf'.
conEndOfJust :: forall d ts. foreach (m :: Maybe Ty) -> conEndOf m :~: IsConSpine d ts -> IsJust m
conEndOfJust Nothing eq = case eq of {}
conEndOfJust (Just u) _ = IsJust u

-- | Extract a retained payload when 'conEndOf' finds 'IsCastSpine'.
conEndOfJustCast :: foreach (m :: Maybe Ty) -> conEndOf m :~: IsCastSpine -> IsJust m
conEndOfJustCast Nothing eq = case eq of {}
conEndOfJustCast (Just u) _ = IsJust u

-- | Extract the 'Just' inputs of 'consEnd'.
consEndJust :: forall ts. foreach (m1 :: Maybe Ty) (m2 :: Maybe (List Ty)) -> consEnd m1 m2 :~: Just ts -> IsJust2 m1 m2
consEndJust Nothing _ eq = case eq of {}
consEndJust (Just _) Nothing eq = case eq of {}
consEndJust (Just u) (Just us) _ = IsJust2 u us

-- | A successful function-kind forall endpoint retains its flag.
allFunBodyJust :: forall t. foreach (mf :: Ty) (a :: Kind) (b :: Kind) (r :: Ty) (m :: Maybe Ty) -> allFunBodyEnd mf a b r m :~: Just t -> IsJust m
allFunBodyJust _ _ _ _ Nothing eq = case eq of {}
allFunBodyJust _ _ _ _ (Just m) _ = IsJust m

-- | A successful constant forall over an index function retains its domain.
allIndexDomJust :: forall t. foreach (mf :: Ty) (m :: Ty) (r :: Ty) (d :: Maybe Ty) -> allIndexDomEnd mf m r d :~: Just t -> IsJust d
allIndexDomJust _ _ _ Nothing eq = case eq of {}
allIndexDomJust _ _ _ (Just a) _ = IsJust a

-- | A successful constant-body forall endpoint retained its flag.
allFunFlagJust :: forall t. foreach (mf :: Ty) (a :: Kind) (b :: Kind) (r :: Ty) (m :: Maybe Ty) -> allFunFlagEnd mf a b r m :~: Just t -> IsJust m
allFunFlagJust _ _ _ _ Nothing eq = case eq of {}
allFunFlagJust _ _ _ _ (Just m) _ = IsJust m

-- | Extract the 'Just' input of 'allEnd'.
allEndJust :: forall t. foreach (mf :: Ty) (k :: Kind) (m :: Maybe Ty) -> allEnd mf k m :~: Just t -> IsJust m
allEndJust _ _ Nothing eq = case eq of {}
allEndJust _ _ (Just u) _ = IsJust u

-- | A successful existential endpoint identifies the original universal binder.
type ExistsEndpoint :: ExistsFlag -> Maybe Ty -> Ty -> Type
data ExistsEndpoint flag m t where
    ExistsEndpoint :: ExistsEndpoint flag (Just (TAll (TTm (EMatch Unmatchable)) k b)) (TExists flag k b)

-- | Invert 'existsEnd' for the shift and substitution proofs.
existsEndView :: foreach (flag :: ExistsFlag) (m :: Maybe Ty) -> existsEnd flag m :~: Just t -> ExistsEndpoint flag m t
existsEndView _ Nothing eq = case eq of {}
existsEndView _ (Just (TAll mf _ _)) eq = case mf of
    TTm e -> case e of
        EMatch Unmatchable -> case eq of Refl -> ExistsEndpoint
        ELit _ -> case eq of {}
        ECaseLit _ _ _ _ _ -> case eq of {}
        EMatch Matchable -> case eq of {}
        (EVar _) -> case eq of {}
        (ELam _ _) -> case eq of {}
        (ELamR vis _ _) -> case eq of {}
        (EApp _ _) -> case eq of {}
        (ETLam _ _) -> case eq of {}
        (ETApp _ _) -> case eq of {}
        (ECoLam _ _ _) -> case eq of {}
        (ECoLamR _ _ _) -> case eq of {}
        (EPack _ _ _) -> case eq of {}
        (EUnpack _ _ _ _) -> case eq of {}
        (EPrivateField _ _ _) -> case eq of {}
        (EObservedCase _ _ _ _ _) -> case eq of {}
        (EObservedField _ _ _) -> case eq of {}
        (EUnpackNested _ _ _ _) -> case eq of {}
        (EUnpackCase _ _ _ _) -> case eq of {}
        (EUnpackPack _ _ _ _) -> case eq of {}
        (ECoApp _ _) -> case eq of {}
        (ECoAppR _ _) -> case eq of {}
        (ECast _ _) -> case eq of {}
        (ECastR _ _) -> case eq of {}
        (ECon _ _ _ _ _ _ _) -> case eq of {}
        ECaseMatch _ _ _ _ -> case eq of {}
        (ECase _ _ _) -> case eq of {}
        (ECaseR _ _ _ _ _) -> case eq of {}
        (ELet _ _ _) -> case eq of {}
        (EFix _ _) -> case eq of {}
        (ETy _) -> case eq of {}
        (EAbsurd _ _) -> case eq of {}
    (TVar _) -> case eq of {}
    TPrim _ -> case eq of {}
    THidden _ -> case eq of {}
    TFam _ _ -> case eq of {}
    TMatchability -> case eq of {}
    (TArr _ _ _) -> case eq of {}
    (TAll _ _ _) -> case eq of {}
    (TExists _ _ _) -> case eq of {}
    (TPi _ _ _) -> case eq of {}
    (TCoArr _ _ _) -> case eq of {}
    (TCoArrR _ _ _) -> case eq of {}
    (TCon _) -> case eq of {}
    (TApp _ _) -> case eq of {}
    (TCast _ _) -> case eq of {}
    (TCo _) -> case eq of {}
    (TPro _ _ _ _) -> case eq of {}
existsEndView _ (Just (TVar _)) eq = case eq of {}
existsEndView _ (Just TMatchability) eq = case eq of {}
existsEndView _ (Just (TPrim _)) eq = case eq of {}
existsEndView _ (Just (THidden _)) eq = case eq of {}
existsEndView _ (Just (TFam _ _)) eq = case eq of {}
existsEndView _ (Just (TArr _ _ _)) eq = case eq of {}
existsEndView _ (Just (TExists _ _ _)) eq = case eq of {}
existsEndView _ (Just (TPi _ _ _)) eq = case eq of {}
existsEndView _ (Just (TCoArr _ _ _)) eq = case eq of {}
existsEndView _ (Just (TCoArrR _ _ _)) eq = case eq of {}
existsEndView _ (Just (TCon _)) eq = case eq of {}
existsEndView _ (Just (TApp _ _)) eq = case eq of {}
existsEndView _ (Just (TCast _ _)) eq = case eq of {}
existsEndView _ (Just (TCo _)) eq = case eq of {}
existsEndView _ (Just (TPro _ _ _ _)) eq = case eq of {}
existsEndView _ (Just (TTm _)) eq = case eq of {}

-- | Extract the 'Just' input of 'piEnd'.
piEndJust :: forall t. foreach (vis :: RetVis) (a :: Ty) (m :: Maybe Ty) -> piEnd vis a m :~: Just t -> IsJust m
piEndJust _ _ Nothing eq = case eq of {}
piEndJust _ _ (Just u) _ = IsJust u

-- | Extract the 'Just' inputs of 'piDEndLeft'.
piDEndLeftJustIs :: forall t. foreach (vis :: RetVis) (m1 :: Maybe Ty) (m2 :: Maybe Ty) -> piDEndLeft vis m1 m2 :~: Just t -> IsJust2 m1 m2
piDEndLeftJustIs _ Nothing _ eq = case eq of {}
piDEndLeftJustIs _ (Just _) Nothing eq = case eq of {}
piDEndLeftJustIs _ (Just u) (Just v) _ = IsJust2 u v

-- | Extract the 'Just' inputs of 'piDEndRight'.
piDEndRightJustIs :: forall t. foreach (vis :: RetVis) (c1 :: Co) (m1 :: Maybe Ty) (m2 :: Maybe Ty) -> piDEndRight vis c1 m1 m2 :~: Just t -> IsJust2 m1 m2
piDEndRightJustIs _ _ Nothing _ eq = case eq of {}
piDEndRightJustIs _ _ (Just _) Nothing eq = case eq of {}
piDEndRightJustIs _ _ (Just u) (Just v) _ = IsJust2 u v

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

-- | Recover the family argument vector of a successful congruence endpoint.
familyEndJust :: foreach (f :: Nat) (m :: Maybe (List Ty)) -> familyEnd f m :~: Just t -> IsJust m
familyEndJust _ Nothing p = case p of {}
familyEndJust _ (Just ts) _ = IsJust ts

-- | Extract the 'Just' input of 'conEnd'.
conEndJust :: forall t. foreach (d :: Nat) (m :: Maybe (List Ty)) -> conEnd d m :~: Just t -> IsJust m
conEndJust _ Nothing eq = case eq of {}
conEndJust _ (Just us) _ = IsJust us

-- | Extract the 'Just' input of 'proEnd'.
proEndJust :: forall t. foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (m :: Maybe (List Ty)) -> proEnd d i ts m :~: Just t -> IsJust m
proEndJust _ _ _ Nothing eq = case eq of {}
proEndJust _ _ _ (Just fs) _ = IsJust fs

-- | Extract the 'Just' input of 'callEnd'.
callEndJust :: forall t. foreach (f :: Expr) (m :: Maybe (List Ty)) -> callEnd f m :~: Just t -> IsJust m
callEndJust _ Nothing eq = case eq of {}
callEndJust _ (Just us) _ = IsJust us

-- | Extract the 'Just' input of 'domEnd'.
domEndJust :: forall t. foreach (m :: Maybe Ty) -> domEnd m :~: Just t -> IsJust m
domEndJust Nothing eq = case eq of {}
domEndJust (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'codEnd'.
codEndJust :: forall t. foreach (m :: Maybe Ty) -> codEnd m :~: Just t -> IsJust m
codEndJust Nothing eq = case eq of {}
codEndJust (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'instEnd'.
instEndJust :: forall t. foreach (arg :: Ty) (m :: Maybe Ty) -> instEnd arg m :~: Just t -> IsJust m
instEndJust _ Nothing eq = case eq of {}
instEndJust _ (Just u) _ = IsJust u

-- | Extract the 'Just' argument of 'instEndM'.
instEndMJust :: forall t. foreach (ma :: Maybe Ty) (m :: Maybe Ty) -> instEndM ma m :~: Just t -> IsJust ma
instEndMJust Nothing _ eq = case eq of {}
instEndMJust (Just a) _ _ = IsJust a

-- | Extract the 'Just' input of 'instREnd'.
instREndJust :: forall t. foreach (arg :: Ty) (m :: Maybe Ty) -> instREnd arg m :~: Just t -> IsJust m
instREndJust _ Nothing eq = case eq of {}
instREndJust _ (Just u) _ = IsJust u

-- | Extract the 'Just' argument of 'instREndM'.
instREndMJust :: forall t. foreach (ma :: Maybe Ty) (m :: Maybe Ty) -> instREndM ma m :~: Just t -> IsJust ma
instREndMJust Nothing _ eq = case eq of {}
instREndMJust (Just a) _ _ = IsJust a

-- | Extract the 'Just' input of 'piDomEnd'.
piDomEndJust :: forall t. foreach (m :: Maybe Ty) -> piDomEnd m :~: Just t -> IsJust m
piDomEndJust Nothing eq = case eq of {}
piDomEndJust (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'instRLeftEnd'.
instRLeftEndJust :: forall t. foreach (r :: RCo) (e :: Expr) (m :: Maybe Ty) -> instRLeftEnd r e m :~: Just t -> IsJust m
instRLeftEndJust _ _ Nothing eq = case eq of {}
instRLeftEndJust _ _ (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'instRRightEnd'.
instRRightEndJust :: forall t. foreach (e :: Expr) (m :: Maybe Ty) -> instRRightEnd e m :~: Just t -> IsJust m
instRRightEndJust _ Nothing eq = case eq of {}
instRRightEndJust _ (Just u) _ = IsJust u

-- | Extract the function type at a successful mixed-function instantiation.
funInstEndJust :: forall t. foreach (e :: Expr) (m :: Maybe Ty) -> funInstEnd e m :~: Just t -> IsJust m
funInstEndJust _ Nothing eq = case eq of {}
funInstEndJust _ (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'coInstLeftEnd'.
coInstLeftEndJust :: forall t. foreach (r :: RCo) (co :: Co) (m :: Maybe Ty) -> coInstLeftEnd r co m :~: Just t -> IsJust m
coInstLeftEndJust _ _ Nothing eq = case eq of {}
coInstLeftEndJust _ _ (Just u) _ = IsJust u

rcoInstLeftEndJust :: forall t. foreach (r :: RCo) (co :: RCo) (m :: Maybe Ty) -> rcoInstLeftEnd r co m :~: Just t -> IsJust m
rcoInstLeftEndJust _ _ Nothing eq = case eq of {}
rcoInstLeftEndJust _ _ (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'coInstRightEnd'.
coInstRightEndJust :: forall t. foreach (co :: Co) (m :: Maybe Ty) -> coInstRightEnd co m :~: Just t -> IsJust m
coInstRightEndJust _ Nothing eq = case eq of {}
coInstRightEndJust _ (Just u) _ = IsJust u

rcoInstRightEndJust :: forall t. foreach (co :: RCo) (m :: Maybe Ty) -> rcoInstRightEnd co m :~: Just t -> IsJust m
rcoInstRightEndJust _ Nothing eq = case eq of {}
rcoInstRightEndJust _ (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'coArrEndL'.
coArrEndLJust :: forall t. foreach (m :: Maybe Ty) -> coArrEndL m :~: Just t -> IsJust m
coArrEndLJust Nothing eq = case eq of {}
coArrEndLJust (Just u) _ = IsJust u

rcoArrEndLJust :: forall t. foreach (m :: Maybe Ty) -> rcoArrEndL m :~: Just t -> IsJust m
rcoArrEndLJust Nothing eq = case eq of {}
rcoArrEndLJust (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'coArrEndR'.
coArrEndRJust :: forall t. foreach (m :: Maybe Ty) -> coArrEndR m :~: Just t -> IsJust m
coArrEndRJust Nothing eq = case eq of {}
coArrEndRJust (Just u) _ = IsJust u

rcoArrEndRJust :: forall t. foreach (m :: Maybe Ty) -> rcoArrEndR m :~: Just t -> IsJust m
rcoArrEndRJust Nothing eq = case eq of {}
rcoArrEndRJust (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'allDomEnd'.
allDomEndJust :: forall t. foreach (m :: Maybe Ty) -> allDomEnd m :~: Just t -> IsJust m
allDomEndJust Nothing eq = case eq of {}
allDomEndJust (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'nthEnd'.
nthEndJust :: forall t. foreach (k :: Nat) (m :: Maybe Ty) -> nthEnd k m :~: Just t -> IsJust m
nthEndJust _ Nothing eq = case eq of {}
nthEndJust _ (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'fieldEnd'.
fieldEndJust ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (m :: Maybe Ty) ->
    fieldEnd sig j k xs kos es m :~: Just t ->
    IsJust m
fieldEndJust _ _ _ _ _ _ Nothing eq = case eq of {}
fieldEndJust _ _ _ _ _ _ (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'fieldEndR'.
fieldEndRJust ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (m :: Maybe Ty) ->
    fieldEndR sig j k co xs kos es m :~: Just t ->
    IsJust m
fieldEndRJust _ _ _ _ _ _ _ Nothing eq = case eq of {}
fieldEndRJust _ _ _ _ _ _ _ (Just u) _ = IsJust u

-- | Extract the 'Just' input of 'fieldEndRR'.
fieldEndRRJust ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (m :: Maybe Ty) ->
    fieldEndRR sig j k rco xs kos es m :~: Just t ->
    IsJust m
fieldEndRRJust _ _ _ _ _ _ _ Nothing eq = case eq of {}
fieldEndRRJust _ _ _ _ _ _ _ (Just u) _ = IsJust u

{- | A shift moves into the left type of a coercion, when it exists. The
lemmas on 'coLeft' and 'coRight' use first-order 'IsJust' extractors so
that every recursive call is direct and structurally decreasing.
-}
shiftCoLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (co :: Co) ->
    coLeft sig co :~: Just t ->
    coLeft sig (shiftCo c co) :~: Just (shiftTy c t)
shiftCoLeft _ _ (CoVar _) eq = case eq of {}
shiftCoLeft _ _ (CoRefl _) Refl = Refl
shiftCoLeft sig c (CoSym co) eq = shiftCoRight sig c co eq
shiftCoLeft sig c (CoTrans c1 _) eq = shiftCoLeft sig c c1 eq
shiftCoLeft _ _ (CoFamily _ _ _ _) Refl = Refl
shiftCoLeft sig c (CoFamilyCong f cs) eq = case familyEndJust f (coLefts sig cs) eq of
    IsJust _ -> case shiftCoLefts sig c cs Refl of
        Refl -> case eq of Refl -> Refl
shiftCoLeft sig c (CoCon d kos) eq = case conEndJust d (coLefts sig kos) eq of
    IsJust us -> case shiftCoLefts sig c kos Refl of
        Refl -> case shiftApplyTyArgs c (TCon d) us of
            Refl -> case eq of
                Refl -> Refl
shiftCoLeft sig c (CoApp c1 c2) eq = case appEndJust (coLeft sig c1) (coLeft sig c2) eq of
    IsJust2 _ _ -> case shiftCoLeft sig c c1 Refl of
        Refl -> case shiftCoLeft sig c c2 Refl of
            Refl -> case eq of
                Refl -> Refl
shiftCoLeft sig c (CoAppL co) eq = case appLEndJust (coLeft sig co) eq of
    IsJust u -> case shiftCoLeft sig c co Refl of
        Refl -> shiftAppLArg c u eq
shiftCoLeft sig c (CoAppR co) eq = case appREndJust (coLeft sig co) eq of
    IsJust u -> case shiftCoLeft sig c co Refl of
        Refl -> shiftAppRArg c u eq
shiftCoLeft sig c (CoPro d i ts kos) eq = case proEndJust d i ts (coLefts sig kos) eq of
    IsJust _ -> case shiftCoLefts sig c kos Refl of
        Refl -> case eq of
            Refl -> Refl
shiftCoLeft _ _ (CoStep _ _) Refl = Refl
shiftCoLeft sig c (CoNth k co) eq = case nthEndJust k (coLeft sig co) eq of
    IsJust u -> case shiftCoLeft sig c co Refl of
        Refl -> shiftNthArg c k u eq
shiftCoLeft sig c (CoField j k xs kos es co) eq = case fieldEndJust sig j k xs kos es (coLeft sig co) eq of
    IsJust u -> case shiftCoLeft sig c co Refl of
        Refl -> shiftFieldArg sig j k xs kos es c u eq
shiftCoLeft sig c (CoCaseR i k1 _ r s ks) eq = case retainedCaseParts (coLeft sig i) k1 (coLeft sig r) (coLeft sig s) (coLefts sig ks) eq of
    RetainedCaseParts (IsJust _) (CaseParts _ scrut alts) -> case shiftCoLeft sig c i Refl of
        Refl -> case shiftCoLeft sig c r Refl of
            Refl -> case shiftCoLeft sig c s Refl of
                Refl -> case shiftCoLefts sig c ks Refl of
                    Refl -> case eq of
                        Refl -> case shiftUnreflect c scrut of
                            Refl -> case shiftUnreflects c alts of
                                Refl -> Refl
shiftCoLeft sig c (CoCase r s ks) eq = case caseEndJust (coLeft sig r) (coLeft sig s) (coLefts sig ks) eq of
    CaseParts _ scrut alts -> case shiftCoLeft sig c r Refl of
        Refl -> case shiftCoLeft sig c s Refl of
            Refl -> case shiftCoLefts sig c ks Refl of
                Refl -> case eq of
                    Refl -> case shiftUnreflect c scrut of
                        Refl -> case shiftUnreflects c alts of
                            Refl -> Refl
shiftCoLeft sig c (CoCall f kos) eq = case callEndJust f (coLefts sig kos) eq of
    IsJust us -> case shiftCoLefts sig c kos Refl of
        Refl -> case eq of
            Refl -> case shiftCall c f us of
                Refl -> Refl
shiftCoLeft sig c (CoArr mf c1 c2) eq = case arrEndJust mf (coLeft sig c1) (coLeft sig c2) eq of
    IsJust2 _ _ -> case shiftCoLeft sig c c1 Refl of
        Refl -> case shiftCoLeft sig c c2 Refl of
            Refl -> case eq of
                Refl -> Refl
shiftCoLeft sig c (CoAllFunBody mf fc a b r) eq = case allFunBodyJust mf a b r (coLeft sig fc) eq of
    IsJust _ -> case shiftCoLeft sig c fc Refl of Refl -> case eq of Refl -> Refl
shiftCoLeft sig c (CoAllIndexDom mf m dc r) eq = case allIndexDomJust mf m r (coLeft sig dc) eq of
    IsJust _ -> case shiftCoLeft sig c dc Refl of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of Refl -> case eq of Refl -> Refl
shiftCoLeft sig c (CoAllFunFlag mf fc a b r) eq = case allFunFlagJust mf a b r (coLeft sig fc) eq of
    IsJust _ -> case shiftCoLeft sig c fc Refl of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl -> case eq of Refl -> Refl
shiftCoLeft sig c (CoAll mf k co) eq = case allEndJust mf k (coLeft sig co) eq of
    IsJust _ -> case shiftCoLeft sig (Succ c) co Refl of
        Refl -> case eq of
            Refl -> Refl
shiftCoLeft sig c (CoExists flag scoped) eq = case existsEndView flag (coLeft sig scoped) eq of
    ExistsEndpoint -> case shiftCoLeft sig c scoped Refl of
        Refl -> Refl
shiftCoLeft sig c (CoPi v _ a co) eq = case piEndJust v a (coLeft sig co) eq of
    IsJust body -> case shiftCoLeft sig (Succ c) co Refl of
        Refl -> case eq of
            Refl -> case shiftRetFun c v a body of
                Refl -> Refl
shiftCoLeft sig c (CoPiD v _ c1 c2) eq = case piDEndLeftJustIs v (coLeft sig c1) (coLeft sig c2) eq of
    IsJust2 dom body -> case shiftCoLeft sig c c1 Refl of
        Refl -> case shiftCoLeft sig (Succ c) c2 Refl of
            Refl -> case eq of
                Refl -> case shiftRetFun c v dom body of
                    Refl -> Refl
shiftCoLeft sig c (CoPiDom co) eq = case piDomEndJust (coLeft sig co) eq of
    IsJust u -> case shiftCoLeft sig c co Refl of
        Refl -> shiftPiDomArg c u eq
shiftCoLeft sig c (CoDom co) eq = case domEndJust (coLeft sig co) eq of
    IsJust u -> case shiftCoLeft sig c co Refl of
        Refl -> shiftDomArg c u eq
shiftCoLeft sig c (CoCod co) eq = case codEndJust (coLeft sig co) eq of
    IsJust u -> case shiftCoLeft sig c co Refl of
        Refl -> shiftCodArg c u eq
shiftCoLeft sig c (CoInst co arg) eq = case instEndMJust (coLeft sig arg) (coLeft sig co) eq of
    IsJust a -> case shiftCoLeft sig c arg Refl of
        Refl -> case instEndJust a (coLeft sig co) eq of
            IsJust u -> case shiftCoLeft sig c co Refl of
                Refl -> shiftInstArg c a u eq
shiftCoLeft sig c (CoInstR co arg) eq = case instREndMJust (coLeft sig arg) (coLeft sig co) eq of
    IsJust a -> case shiftCoLeft sig c arg Refl of
        Refl -> case instREndJust a (coLeft sig co) eq of
            IsJust u -> case shiftCoLeft sig c co Refl of
                Refl -> shiftInstRetArg c a u eq
shiftCoLeft sig c (CoCoInst co c1 _) eq = case coInstRightEndJust c1 (coLeft sig co) eq of
    IsJust u -> case shiftCoLeft sig c co Refl of
        Refl -> shiftCoInstRightArg c c1 u eq
shiftCoLeft _ _ (CoGReflFun _ _) Refl = Refl
shiftCoLeft _ _ (CoGRefl _ _) Refl = Refl
shiftCoLeft sig c (CoFieldR j k xs kos es rco) eq = case fieldEndJust sig j k xs kos es (rcoLeft sig rco) eq of
    IsJust u -> case shiftRCoLeft sig c rco Refl of
        Refl -> shiftFieldArg sig j k xs kos es c u eq
shiftCoLeft sig c (CoCoArrL rco) eq = case coArrEndLJust (rcoLeft sig rco) eq of
    IsJust u -> case shiftRCoLeft sig c rco Refl of
        Refl -> shiftCoArrArgL c u eq
shiftCoLeft sig c (CoCoArrR rco) eq = case coArrEndRJust (rcoLeft sig rco) eq of
    IsJust u -> case shiftRCoLeft sig c rco Refl of
        Refl -> shiftCoArrArgR c u eq
shiftCoLeft sig c (CoAllDom rco) eq = case allDomEndJust (rcoLeft sig rco) eq of
    IsJust u -> case shiftRCoLeft sig c rco Refl of
        Refl -> shiftAllDomArg c u eq

-- | See 'shiftCoLeft'.
shiftCoRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (co :: Co) ->
    coRight sig co :~: Just t ->
    coRight sig (shiftCo c co) :~: Just (shiftTy c t)
shiftCoRight _ _ (CoVar _) eq = case eq of {}
shiftCoRight _ _ (CoRefl _) Refl = Refl
shiftCoRight sig c (CoSym co) eq = shiftCoLeft sig c co eq
shiftCoRight sig c (CoTrans _ c2) eq = shiftCoRight sig c c2 eq
shiftCoRight sig c (CoFamily f i ts _) eq = shiftFamilyRight c ts (ruleAt sig f i) eq
shiftCoRight sig c (CoFamilyCong f cs) eq = case familyEndJust f (coRights sig cs) eq of
    IsJust _ -> case shiftCoRights sig c cs Refl of
        Refl -> case eq of Refl -> Refl
shiftCoRight sig c (CoCon d kos) eq = case conEndJust d (coRights sig kos) eq of
    IsJust us -> case shiftCoRights sig c kos Refl of
        Refl -> case shiftApplyTyArgs c (TCon d) us of
            Refl -> case eq of
                Refl -> Refl
shiftCoRight sig c (CoApp c1 c2) eq = case appEndJust (coRight sig c1) (coRight sig c2) eq of
    IsJust2 _ _ -> case shiftCoRight sig c c1 Refl of
        Refl -> case shiftCoRight sig c c2 Refl of
            Refl -> case eq of
                Refl -> Refl
shiftCoRight sig c (CoAppL co) eq = case appLEndJust (coRight sig co) eq of
    IsJust u -> case shiftCoRight sig c co Refl of
        Refl -> shiftAppLArg c u eq
shiftCoRight sig c (CoAppR co) eq = case appREndJust (coRight sig co) eq of
    IsJust u -> case shiftCoRight sig c co Refl of
        Refl -> shiftAppRArg c u eq
shiftCoRight sig c (CoPro d i ts kos) eq = case proEndJust d i ts (coRights sig kos) eq of
    IsJust _ -> case shiftCoRights sig c kos Refl of
        Refl -> case eq of
            Refl -> Refl
shiftCoRight _ c (CoStep _ e') Refl = case shiftReflect c e' of
    Refl -> Refl
shiftCoRight sig c (CoNth k co) eq = case nthEndJust k (coRight sig co) eq of
    IsJust u -> case shiftCoRight sig c co Refl of
        Refl -> shiftNthArg c k u eq
shiftCoRight sig c (CoField j k xs kos es co) eq = case fieldEndRJust sig j k co xs kos es (coRight sig co) eq of
    IsJust u -> case shiftCoRight sig c co Refl of
        Refl -> shiftFieldArgR sig j k co xs kos es c u eq
shiftCoRight sig c (CoCaseR i _ k2 r s ks) eq = case retainedCaseParts (coRight sig i) k2 (coRight sig r) (coRight sig s) (coRights sig ks) eq of
    RetainedCaseParts (IsJust _) (CaseParts _ scrut alts) -> case shiftCoRight sig c i Refl of
        Refl -> case shiftCoRight sig c r Refl of
            Refl -> case shiftCoRight sig c s Refl of
                Refl -> case shiftCoRights sig c ks Refl of
                    Refl -> case eq of
                        Refl -> case shiftUnreflect c scrut of
                            Refl -> case shiftUnreflects c alts of
                                Refl -> Refl
shiftCoRight sig c (CoCase r s ks) eq = case caseEndJust (coRight sig r) (coRight sig s) (coRights sig ks) eq of
    CaseParts _ scrut alts -> case shiftCoRight sig c r Refl of
        Refl -> case shiftCoRight sig c s Refl of
            Refl -> case shiftCoRights sig c ks Refl of
                Refl -> case eq of
                    Refl -> case shiftUnreflect c scrut of
                        Refl -> case shiftUnreflects c alts of
                            Refl -> Refl
shiftCoRight sig c (CoCall f kos) eq = case callEndJust f (coRights sig kos) eq of
    IsJust us -> case shiftCoRights sig c kos Refl of
        Refl -> case eq of
            Refl -> case shiftCall c f us of
                Refl -> Refl
shiftCoRight sig c (CoArr mf c1 c2) eq = case arrEndJust mf (coRight sig c1) (coRight sig c2) eq of
    IsJust2 _ _ -> case shiftCoRight sig c c1 Refl of
        Refl -> case shiftCoRight sig c c2 Refl of
            Refl -> case eq of
                Refl -> Refl
shiftCoRight sig c (CoAllFunBody mf fc a b r) eq = case allFunBodyJust mf a b (instTy (shiftTy (Succ Zero) r) (TCast (TVar Zero) (shiftRCo Zero (RCoSub (CoAllFunFlag mf fc a b TMatchability))))) (coRight sig fc) eq of
    IsJust _ -> case shiftCoRight sig c fc Refl of Refl -> case shiftAdjusted c (RCoSub (CoAllFunFlag mf fc a b TMatchability)) r of Refl -> case eq of Refl -> Refl
shiftCoRight sig c (CoAllIndexDom mf m dc r) eq = case allIndexDomJust mf m r (coRight sig dc) eq of
    IsJust _ -> case shiftCoRight sig c dc Refl of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of Refl -> case eq of Refl -> Refl
shiftCoRight sig c (CoAllFunFlag mf fc a b r) eq = case allFunFlagJust mf a b r (coRight sig fc) eq of
    IsJust _ -> case shiftCoRight sig c fc Refl of
        Refl -> case shiftShiftTy (LEZero :: LE Zero c) r of
            Refl -> case eq of Refl -> Refl
shiftCoRight sig c (CoAll mf k co) eq = case allEndJust mf k (coRight sig co) eq of
    IsJust _ -> case shiftCoRight sig (Succ c) co Refl of
        Refl -> case eq of
            Refl -> Refl
shiftCoRight sig c (CoExists flag scoped) eq = case existsEndView flag (coRight sig scoped) eq of
    ExistsEndpoint -> case shiftCoRight sig c scoped Refl of
        Refl -> Refl
shiftCoRight sig c (CoPi _ v a co) eq = case piEndJust v a (coRight sig co) eq of
    IsJust body -> case shiftCoRight sig (Succ c) co Refl of
        Refl -> case eq of
            Refl -> case shiftRetFun c v a body of
                Refl -> Refl
shiftCoRight sig c (CoPiD _ v c1 c2) eq = case piDEndRightJustIs v c1 (coRight sig c1) (coRight sig c2) eq of
    IsJust2 dom b2 -> case shiftCoRight sig c c1 Refl of
        Refl -> case shiftCoRight sig (Succ c) c2 Refl of
            Refl -> case shiftPiDRight c c1 b2 of
                Refl -> case eq of
                    Refl -> case shiftRetFun c v dom (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                        Refl -> Refl
shiftCoRight sig c (CoPiDom co) eq = case piDomEndJust (coRight sig co) eq of
    IsJust u -> case shiftCoRight sig c co Refl of
        Refl -> shiftPiDomArg c u eq
shiftCoRight sig c (CoDom co) eq = case domEndJust (coRight sig co) eq of
    IsJust u -> case shiftCoRight sig c co Refl of
        Refl -> shiftDomArg c u eq
shiftCoRight sig c (CoCod co) eq = case codEndJust (coRight sig co) eq of
    IsJust u -> case shiftCoRight sig c co Refl of
        Refl -> shiftCodArg c u eq
shiftCoRight sig c (CoInst co arg) eq = case instEndMJust (coRight sig arg) (coRight sig co) eq of
    IsJust a -> case shiftCoRight sig c arg Refl of
        Refl -> case instEndJust a (coRight sig co) eq of
            IsJust u -> case shiftCoRight sig c co Refl of
                Refl -> shiftInstArg c a u eq
shiftCoRight sig c (CoInstR co arg) eq = case instREndMJust (coRight sig arg) (coRight sig co) eq of
    IsJust a -> case shiftCoRight sig c arg Refl of
        Refl -> case instREndJust a (coRight sig co) eq of
            IsJust u -> case shiftCoRight sig c co Refl of
                Refl -> shiftInstRetArg c a u eq
shiftCoRight sig c (CoCoInst co _ c2) eq = case coInstRightEndJust c2 (coRight sig co) eq of
    IsJust u -> case shiftCoRight sig c co Refl of
        Refl -> shiftCoInstRightArg c c2 u eq
shiftCoRight _ _ (CoGReflFun _ _) Refl = Refl
shiftCoRight _ c (CoGRefl t _) Refl = case shiftUnreflect c t of
    Refl -> Refl
shiftCoRight sig c (CoFieldR j k xs kos es rco) eq = case fieldEndRRJust sig j k rco xs kos es (rcoRight sig rco) eq of
    IsJust u -> case shiftRCoRight sig c rco Refl of
        Refl -> shiftFieldArgRR sig j k rco xs kos es c u eq
shiftCoRight sig c (CoCoArrL rco) eq = case coArrEndLJust (rcoRight sig rco) eq of
    IsJust u -> case shiftRCoRight sig c rco Refl of
        Refl -> shiftCoArrArgL c u eq
shiftCoRight sig c (CoCoArrR rco) eq = case coArrEndRJust (rcoRight sig rco) eq of
    IsJust u -> case shiftRCoRight sig c rco Refl of
        Refl -> shiftCoArrArgR c u eq
shiftCoRight sig c (CoAllDom rco) eq = case allDomEndJust (rcoRight sig rco) eq of
    IsJust u -> case shiftRCoRight sig c rco Refl of
        Refl -> shiftAllDomArg c u eq

-- | A shift moves into the left type of a representational coercion.
shiftRCoLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (rco :: RCo) ->
    rcoLeft sig rco :~: Just t ->
    rcoLeft sig (shiftRCo c rco) :~: Just (shiftTy c t)
shiftRCoLeft _ _ (RCoPackPush _ _ _ _) Refl = Refl
shiftRCoLeft _ _ (RCoReplay _ _ _ _) Refl = Refl
shiftRCoLeft _ _ (RCoRefl _) Refl = Refl
shiftRCoLeft _ _ (RCoVar _) eq = case eq of {}
shiftRCoLeft sig c (RCoRCoArrL rco) eq = case rcoArrEndLJust (rcoLeft sig rco) eq of
    IsJust u -> case shiftRCoLeft sig c rco Refl of
        Refl -> shiftRCoArrArgL c u eq
shiftRCoLeft sig c (RCoRCoArrR rco) eq = case rcoArrEndRJust (rcoLeft sig rco) eq of
    IsJust u -> case shiftRCoLeft sig c rco Refl of
        Refl -> shiftRCoArrArgR c u eq
shiftRCoLeft sig c (RCoSym r) eq = shiftRCoRight sig c r eq
shiftRCoLeft sig c (RCoTrans r1 _) eq = shiftRCoLeft sig c r1 eq
shiftRCoLeft sig c (RCoSub co) eq = shiftCoLeft sig c co eq
shiftRCoLeft _ c (RCoNew d ts) Refl = case shiftApplyTyArgs c (TCon d) ts of
    Refl -> Refl
shiftRCoLeft sig c (RCoArr mf r1 r2) eq = case arrEndJust mf (rcoLeft sig r1) (rcoLeft sig r2) eq of
    IsJust2 _ _ -> case shiftRCoLeft sig c r1 Refl of
        Refl -> case shiftRCoLeft sig c r2 Refl of
            Refl -> case eq of
                Refl -> Refl
shiftRCoLeft sig c (RCoAll mf k r) eq = case allEndJust mf k (rcoLeft sig r) eq of
    IsJust _ -> case shiftRCoLeft sig (Succ c) r Refl of
        Refl -> case eq of
            Refl -> Refl
shiftRCoLeft sig c (RCoExists flag scoped) eq = case existsEndView flag (rcoLeft sig scoped) eq of
    ExistsEndpoint -> case shiftRCoLeft sig c scoped Refl of
        Refl -> Refl
shiftRCoLeft sig c (RCoPi v _ a r) eq = case piEndJust v a (rcoLeft sig r) eq of
    IsJust body -> case shiftRCoLeft sig (Succ c) r Refl of
        Refl -> case eq of
            Refl -> case shiftRetFun c v a body of
                Refl -> Refl
shiftRCoLeft sig c (RCoPiD v _ r1 r2) eq = case piDEndLeftJustIs v (coLeft sig r1) (rcoLeft sig r2) eq of
    IsJust2 dom body -> case shiftCoLeft sig c r1 Refl of
        Refl -> case shiftRCoLeft sig (Succ c) r2 Refl of
            Refl -> case eq of
                Refl -> case shiftRetFun c v dom body of
                    Refl -> Refl
shiftRCoLeft sig c (RCoCon d rargs) eq = case conEndJust d (rcoArgLefts sig rargs) eq of
    IsJust us -> case shiftRCoArgLefts sig c rargs Refl of
        Refl -> case shiftApplyTyArgs c (TCon d) us of
            Refl -> case eq of
                Refl -> Refl
shiftRCoLeft sig c (RCoApp r co) eq = case appEndJust (rcoLeft sig r) (coLeft sig co) eq of
    IsJust2 _ _ -> case shiftRCoLeft sig c r Refl of
        Refl -> case shiftCoLeft sig c co Refl of
            Refl -> case eq of
                Refl -> Refl
shiftRCoLeft sig c (RCoFunDom r) eq = case domEndJust (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftDomArg c u eq
shiftRCoLeft sig c (RCoFunInst r e) eq = case funInstEndJust (ECastR e (RCoSym (RCoFunDom r))) (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftFunInstArg c (ECastR e (RCoSym (RCoFunDom r))) u eq
shiftRCoLeft sig c (RCoDom r) eq = case domEndJust (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftDomArg c u eq
shiftRCoLeft sig c (RCoCod r) eq = case codEndJust (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftCodArg c u eq
shiftRCoLeft sig c (RCoInst r t) eq = case instEndJust t (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftInstArg c t u eq
shiftRCoLeft sig c (RCoInstK r t) eq = case shiftUnreflect c t of
    Refl -> case instEndJust (TTm (ECast (unreflect t) (CoSym (CoAllDom r)))) (rcoLeft sig r) eq of
        IsJust u -> case shiftRCoLeft sig c r Refl of
            Refl -> shiftInstArg c (TTm (ECast (unreflect t) (CoSym (CoAllDom r)))) u eq
shiftRCoLeft sig c (RCoInstArr r t) eq = case instEndJust (TCast t r) (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftInstArg c (TCast t r) u eq
shiftRCoLeft sig c (RCoPiDom r) eq = case piDomEndJust (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftPiDomArg c u eq
shiftRCoLeft sig c (RCoInstR r e) eq = case instRLeftEndJust r e (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftInstRLeftArg c r e u eq
shiftRCoLeft sig c (RCoCoInst r co) eq = case coInstLeftEndJust r co (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftCoInstLeftArg c r co u eq
shiftRCoLeft sig c (RCoRCoInst r co) eq = case rcoInstLeftEndJust r co (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftRCoInstLeftArg c r co u eq
shiftRCoLeft sig c (RCoField j k xs kos es r) eq = case fieldEndJust sig j k xs kos es (rcoLeft sig r) eq of
    IsJust u -> case shiftRCoLeft sig c r Refl of
        Refl -> shiftFieldArg sig j k xs kos es c u eq

-- | A shift moves into the right type of a representational coercion.
shiftRCoRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (rco :: RCo) ->
    rcoRight sig rco :~: Just t ->
    rcoRight sig (shiftRCo c rco) :~: Just (shiftTy c t)
shiftRCoRight _ _ (RCoPackPush _ _ _ _) Refl = Refl
shiftRCoRight _ _ (RCoReplay _ _ _ _) Refl = Refl
shiftRCoRight _ _ (RCoRefl _) Refl = Refl
shiftRCoRight _ _ (RCoVar _) eq = case eq of {}
shiftRCoRight sig c (RCoRCoArrL rco) eq = case rcoArrEndLJust (rcoRight sig rco) eq of
    IsJust u -> case shiftRCoRight sig c rco Refl of
        Refl -> shiftRCoArrArgL c u eq
shiftRCoRight sig c (RCoRCoArrR rco) eq = case rcoArrEndRJust (rcoRight sig rco) eq of
    IsJust u -> case shiftRCoRight sig c rco Refl of
        Refl -> shiftRCoArrArgR c u eq
shiftRCoRight sig c (RCoSym r) eq = shiftRCoLeft sig c r eq
shiftRCoRight sig c (RCoTrans _ r2) eq = shiftRCoRight sig c r2 eq
shiftRCoRight sig c (RCoSub co) eq = shiftCoRight sig c co eq
shiftRCoRight sig c (RCoNew d ts) eq = shiftNewRepDecl c ts (nthMay sig d) eq
shiftRCoRight sig c (RCoArr mf r1 r2) eq = case arrEndJust mf (rcoRight sig r1) (rcoRight sig r2) eq of
    IsJust2 _ _ -> case shiftRCoRight sig c r1 Refl of
        Refl -> case shiftRCoRight sig c r2 Refl of
            Refl -> case eq of
                Refl -> Refl
shiftRCoRight sig c (RCoAll mf k r) eq = case allEndJust mf k (rcoRight sig r) eq of
    IsJust _ -> case shiftRCoRight sig (Succ c) r Refl of
        Refl -> case eq of
            Refl -> Refl
shiftRCoRight sig c (RCoExists flag scoped) eq = case existsEndView flag (rcoRight sig scoped) eq of
    ExistsEndpoint -> case shiftRCoRight sig c scoped Refl of
        Refl -> Refl
shiftRCoRight sig c (RCoPi _ v a r) eq = case piEndJust v a (rcoRight sig r) eq of
    IsJust body -> case shiftRCoRight sig (Succ c) r Refl of
        Refl -> case eq of
            Refl -> case shiftRetFun c v a body of
                Refl -> Refl
shiftRCoRight sig c (RCoPiD _ v r1 r2) eq = case piDEndRightJustIs v r1 (coRight sig r1) (rcoRight sig r2) eq of
    IsJust2 dom b2 -> case shiftCoRight sig c r1 Refl of
        Refl -> case shiftRCoRight sig (Succ c) r2 Refl of
            Refl -> case shiftPiDRight c r1 b2 of
                Refl -> case eq of
                    Refl -> case shiftRetFun c v dom (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero r1)))) of
                        Refl -> Refl
shiftRCoRight sig c (RCoCon d rargs) eq = case conEndJust d (rcoArgRights sig rargs) eq of
    IsJust us -> case shiftRCoArgRights sig c rargs Refl of
        Refl -> case shiftApplyTyArgs c (TCon d) us of
            Refl -> case eq of
                Refl -> Refl
shiftRCoRight sig c (RCoApp r co) eq = case appEndJust (rcoRight sig r) (coRight sig co) eq of
    IsJust2 _ _ -> case shiftRCoRight sig c r Refl of
        Refl -> case shiftCoRight sig c co Refl of
            Refl -> case eq of
                Refl -> Refl
shiftRCoRight sig c (RCoFunDom r) eq = case domEndJust (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftDomArg c u eq
shiftRCoRight sig c (RCoFunInst r e) eq = case funInstEndJust e (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftFunInstArg c e u eq
shiftRCoRight sig c (RCoDom r) eq = case domEndJust (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftDomArg c u eq
shiftRCoRight sig c (RCoCod r) eq = case codEndJust (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftCodArg c u eq
shiftRCoRight sig c (RCoInst r t) eq = case instEndJust t (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftInstArg c t u eq
shiftRCoRight sig c (RCoInstK r t) eq = case instEndJust t (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftInstArg c t u eq
shiftRCoRight sig c (RCoInstArr r t) eq = case instEndJust t (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftInstArg c t u eq
shiftRCoRight sig c (RCoPiDom r) eq = case piDomEndJust (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftPiDomArg c u eq
shiftRCoRight sig c (RCoInstR r e) eq = case instRRightEndJust e (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftInstRRightArg c e u eq
shiftRCoRight sig c (RCoCoInst r co) eq = case coInstRightEndJust co (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftCoInstRightArg c co u eq
shiftRCoRight sig c (RCoRCoInst r co) eq = case rcoInstRightEndJust co (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftRCoInstRightArg c co u eq
shiftRCoRight sig c (RCoField j k xs kos es r) eq = case fieldEndRRJust sig j k r xs kos es (rcoRight sig r) eq of
    IsJust u -> case shiftRCoRight sig c r Refl of
        Refl -> shiftFieldArgRR sig j k r xs kos es c u eq

-- | 'shiftRCoLeft' on one 'RArg'.
shiftRCoArgLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (a :: RArg) ->
    rcoArgLeft sig a :~: Just t ->
    rcoArgLeft sig (shiftRArg c a) :~: Just (shiftTy c t)
shiftRCoArgLeft sig c (RANom co) eq = shiftCoLeft sig c co eq
shiftRCoArgLeft sig c (RARep r) eq = shiftRCoLeft sig c r eq
shiftRCoArgLeft _ _ (RAPhant _ _) Refl = Refl

-- | 'shiftRCoRight' on one 'RArg'.
shiftRCoArgRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (a :: RArg) ->
    rcoArgRight sig a :~: Just t ->
    rcoArgRight sig (shiftRArg c a) :~: Just (shiftTy c t)
shiftRCoArgRight sig c (RANom co) eq = shiftCoRight sig c co eq
shiftRCoArgRight sig c (RARep r) eq = shiftRCoRight sig c r eq
shiftRCoArgRight _ _ (RAPhant _ _) Refl = Refl

-- | 'shiftRCoArgLeft' on a list.
shiftRCoArgLefts ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (as :: List RArg) ->
    rcoArgLefts sig as :~: Just ts ->
    rcoArgLefts sig (shiftRArgs c as) :~: Just (shiftTys c ts)
shiftRCoArgLefts _ _ [] Refl = Refl
shiftRCoArgLefts sig c (a : as) eq = case consEndJust (rcoArgLeft sig a) (rcoArgLefts sig as) eq of
    IsJust2 _ _ -> case shiftRCoArgLeft sig c a Refl of
        Refl -> case shiftRCoArgLefts sig c as Refl of
            Refl -> case eq of
                Refl -> Refl

-- | 'shiftRCoArgRight' on a list.
shiftRCoArgRights ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (as :: List RArg) ->
    rcoArgRights sig as :~: Just ts ->
    rcoArgRights sig (shiftRArgs c as) :~: Just (shiftTys c ts)
shiftRCoArgRights _ _ [] Refl = Refl
shiftRCoArgRights sig c (a : as) eq = case consEndJust (rcoArgRight sig a) (rcoArgRights sig as) eq of
    IsJust2 _ _ -> case shiftRCoArgRight sig c a Refl of
        Refl -> case shiftRCoArgRights sig c as Refl of
            Refl -> case eq of
                Refl -> Refl

-- | Newtype representation case of 'shiftRCoRight'.
shiftNewRepDecl ::
    forall t.
    foreach (c :: Nat) (ts :: List Ty) (m :: Maybe Decl) ->
    newRepDecl m ts :~: Just t ->
    newRepDecl m (shiftTys c ts) :~: Just (shiftTy c t)
shiftNewRepDecl _ _ Nothing eq = case eq of {}
shiftNewRepDecl _ _ (Just (MkDecl _ _)) eq = case eq of {}
shiftNewRepDecl _ _ (Just (MkFamilyDecl _ _ _)) eq = case eq of {}
shiftNewRepDecl c ts (Just (MkNewDecl _ rep)) Refl = case shiftRevTys c ts of
    Refl -> case shiftParamsU c (revTys ts) rep of
        Refl -> Refl

-- | Left type-application case of the shift lemmas.
shiftAppLArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    appLArg u :~: Just t ->
    appLArg (shiftTy c u) :~: Just (shiftTy c t)
shiftAppLArg _ (TApp _ _) Refl = Refl
shiftAppLArg _ (TVar _) eq = case eq of {}
shiftAppLArg _ TMatchability eq = case eq of {}
shiftAppLArg _ (TPrim _) eq = case eq of {}
shiftAppLArg _ (THidden _) eq = case eq of {}
shiftAppLArg _ (TFam _ _) eq = case eq of {}
shiftAppLArg _ (TExists _ _ _) eq = case eq of {}
shiftAppLArg _ (TArr _ _ _) eq = case eq of {}
shiftAppLArg _ (TAll _ _ _) eq = case eq of {}
shiftAppLArg _ (TPi _ _ _) eq = case eq of {}
shiftAppLArg _ (TCoArr _ _ _) eq = case eq of {}
shiftAppLArg _ (TCoArrR _ _ _) eq = case eq of {}
shiftAppLArg _ (TCon _) eq = case eq of {}
shiftAppLArg _ (TCast _ _) eq = case eq of {}
shiftAppLArg _ (TCo _) eq = case eq of {}
shiftAppLArg _ (TPro _ _ _ _) eq = case eq of {}
shiftAppLArg _ (TTm _) eq = case eq of {}

-- | Right type-application case of the shift lemmas.
shiftAppRArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    appRArg u :~: Just t ->
    appRArg (shiftTy c u) :~: Just (shiftTy c t)
shiftAppRArg _ (TApp _ _) Refl = Refl
shiftAppRArg _ (TVar _) eq = case eq of {}
shiftAppRArg _ TMatchability eq = case eq of {}
shiftAppRArg _ (TPrim _) eq = case eq of {}
shiftAppRArg _ (THidden _) eq = case eq of {}
shiftAppRArg _ (TFam _ _) eq = case eq of {}
shiftAppRArg _ (TExists _ _ _) eq = case eq of {}
shiftAppRArg _ (TArr _ _ _) eq = case eq of {}
shiftAppRArg _ (TAll _ _ _) eq = case eq of {}
shiftAppRArg _ (TPi _ _ _) eq = case eq of {}
shiftAppRArg _ (TCoArr _ _ _) eq = case eq of {}
shiftAppRArg _ (TCoArrR _ _ _) eq = case eq of {}
shiftAppRArg _ (TCon _) eq = case eq of {}
shiftAppRArg _ (TCast _ _) eq = case eq of {}
shiftAppRArg _ (TCo _) eq = case eq of {}
shiftAppRArg _ (TPro _ _ _ _) eq = case eq of {}
shiftAppRArg _ (TTm _) eq = case eq of {}

-- | Domain case of the shift lemmas.
shiftDomArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    domArg u :~: Just t ->
    domArg (shiftTy c u) :~: Just (shiftTy c t)
shiftDomArg _ (TArr _ _ _) Refl = Refl
shiftDomArg _ (TVar _) eq = case eq of {}
shiftDomArg _ TMatchability eq = case eq of {}
shiftDomArg _ (TPrim _) eq = case eq of {}
shiftDomArg _ (THidden _) eq = case eq of {}
shiftDomArg _ (TFam _ _) eq = case eq of {}
shiftDomArg _ (TExists _ _ _) eq = case eq of {}
shiftDomArg _ (TAll _ _ _) eq = case eq of {}
shiftDomArg _ (TPi _ _ _) Refl = Refl
shiftDomArg _ (TCoArr _ _ _) eq = case eq of {}
shiftDomArg _ (TCoArrR _ _ _) eq = case eq of {}
shiftDomArg _ (TCon _) eq = case eq of {}
shiftDomArg _ (TApp _ _) eq = case eq of {}
shiftDomArg _ (TCast _ _) eq = case eq of {}
shiftDomArg _ (TCo _) eq = case eq of {}
shiftDomArg _ (TPro _ _ _ _) eq = case eq of {}
shiftDomArg _ (TTm _) eq = case eq of {}

-- | Codomain case of the shift lemmas.
shiftCodArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    codArg u :~: Just t ->
    codArg (shiftTy c u) :~: Just (shiftTy c t)
shiftCodArg _ (TArr _ _ _) Refl = Refl
shiftCodArg _ (TVar _) eq = case eq of {}
shiftCodArg _ TMatchability eq = case eq of {}
shiftCodArg _ (TPrim _) eq = case eq of {}
shiftCodArg _ (THidden _) eq = case eq of {}
shiftCodArg _ (TFam _ _) eq = case eq of {}
shiftCodArg _ (TExists _ _ _) eq = case eq of {}
shiftCodArg _ (TAll _ _ _) eq = case eq of {}
shiftCodArg _ (TPi _ _ _) eq = case eq of {}
shiftCodArg _ (TCoArr _ _ _) eq = case eq of {}
shiftCodArg _ (TCoArrR _ _ _) eq = case eq of {}
shiftCodArg _ (TCon _) eq = case eq of {}
shiftCodArg _ (TApp _ _) eq = case eq of {}
shiftCodArg _ (TCast _ _) eq = case eq of {}
shiftCodArg _ (TCo _) eq = case eq of {}
shiftCodArg _ (TPro _ _ _ _) eq = case eq of {}
shiftCodArg _ (TTm _) eq = case eq of {}

-- | Instantiation case of the shift lemmas.
shiftInstArg ::
    forall t.
    foreach (c :: Nat) (arg :: Ty) (u :: Ty) ->
    instArg arg u :~: Just t ->
    instArg (shiftTy c arg) (shiftTy c u) :~: Just (shiftTy c t)
shiftInstArg c arg (TAll _ _ b) Refl = case shiftInstTy Zero c LEZero (typeRepl arg) b of
    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect arg) of
        Refl -> case shiftUnreflect c arg of
            Refl -> Refl
shiftInstArg _ _ (TVar _) eq = case eq of {}
shiftInstArg _ _ TMatchability eq = case eq of {}
shiftInstArg _ _ (TPrim _) eq = case eq of {}
shiftInstArg _ _ (THidden _) eq = case eq of {}
shiftInstArg _ _ (TFam _ _) eq = case eq of {}
shiftInstArg _ _ (TExists _ _ _) eq = case eq of {}
shiftInstArg _ _ (TArr _ _ _) eq = case eq of {}
shiftInstArg _ _ (TPi _ _ _) eq = case eq of {}
shiftInstArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftInstArg _ _ (TCoArrR _ _ _) eq = case eq of {}
shiftInstArg _ _ (TCon _) eq = case eq of {}
shiftInstArg _ _ (TApp _ _) eq = case eq of {}
shiftInstArg _ _ (TCast _ _) eq = case eq of {}
shiftInstArg _ _ (TCo _) eq = case eq of {}
shiftInstArg _ _ (TPro _ _ _ _) eq = case eq of {}
shiftInstArg _ _ (TTm _) eq = case eq of {}

-- | Retained function instantiation case of the shift lemmas.
shiftInstRetArg ::
    forall t.
    foreach (c :: Nat) (arg :: Ty) (u :: Ty) ->
    instRArg arg u :~: Just t ->
    instRArg (shiftTy c arg) (shiftTy c u) :~: Just (shiftTy c t)
shiftInstRetArg c arg (TPi _ _ b) Refl = case shiftInstTy Zero c LEZero (typeRepl arg) b of
    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect arg) of
        Refl -> case shiftUnreflect c arg of
            Refl -> Refl
shiftInstRetArg _ _ (TVar _) eq = case eq of {}
shiftInstRetArg _ _ TMatchability eq = case eq of {}
shiftInstRetArg _ _ (TPrim _) eq = case eq of {}
shiftInstRetArg _ _ (THidden _) eq = case eq of {}
shiftInstRetArg _ _ (TFam _ _) eq = case eq of {}
shiftInstRetArg _ _ (TExists _ _ _) eq = case eq of {}
shiftInstRetArg _ _ (TArr _ _ _) eq = case eq of {}
shiftInstRetArg _ _ (TAll _ _ _) eq = case eq of {}
shiftInstRetArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftInstRetArg _ _ (TCoArrR _ _ _) eq = case eq of {}
shiftInstRetArg _ _ (TCon _) eq = case eq of {}
shiftInstRetArg _ _ (TApp _ _) eq = case eq of {}
shiftInstRetArg _ _ (TCast _ _) eq = case eq of {}
shiftInstRetArg _ _ (TCo _) eq = case eq of {}
shiftInstRetArg _ _ (TPro _ _ _ _) eq = case eq of {}
shiftInstRetArg _ _ (TTm _) eq = case eq of {}

-- | Dependent function domain case of the shift lemmas.
shiftPiDomArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    piDomArg u :~: Just t ->
    piDomArg (shiftTy c u) :~: Just (shiftTy c t)
shiftPiDomArg _ (TPi _ _ _) Refl = Refl
shiftPiDomArg _ (TVar _) eq = case eq of {}
shiftPiDomArg _ TMatchability eq = case eq of {}
shiftPiDomArg _ (TPrim _) eq = case eq of {}
shiftPiDomArg _ (THidden _) eq = case eq of {}
shiftPiDomArg _ (TFam _ _) eq = case eq of {}
shiftPiDomArg _ (TExists _ _ _) eq = case eq of {}
shiftPiDomArg _ (TArr _ _ _) eq = case eq of {}
shiftPiDomArg _ (TAll _ _ _) eq = case eq of {}
shiftPiDomArg _ (TCoArr _ _ _) eq = case eq of {}
shiftPiDomArg _ (TCoArrR _ _ _) eq = case eq of {}
shiftPiDomArg _ (TCon _) eq = case eq of {}
shiftPiDomArg _ (TApp _ _) eq = case eq of {}
shiftPiDomArg _ (TCast _ _) eq = case eq of {}
shiftPiDomArg _ (TCo _) eq = case eq of {}
shiftPiDomArg _ (TPro _ _ _ _) eq = case eq of {}
shiftPiDomArg _ (TTm _) eq = case eq of {}

-- | Left dependent instantiation case of the shift lemmas.
shiftInstRLeftArg ::
    forall t.
    foreach (c :: Nat) (r :: RCo) (e :: Expr) (u :: Ty) ->
    instRLeftArg r e u :~: Just t ->
    instRLeftArg (shiftRCo c r) (shiftE c e) (shiftTy c u) :~: Just (shiftTy c t)
shiftInstRLeftArg c r e (TPi _ _ b) Refl =
    case shiftInstTy Zero c LEZero (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b of
        Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (ECastR e (RCoSym (RCoPiDom r))) of
            Refl -> Refl
shiftInstRLeftArg _ _ _ (TVar _) eq = case eq of {}
shiftInstRLeftArg _ _ _ TMatchability eq = case eq of {}
shiftInstRLeftArg _ _ _ (TPrim _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (THidden _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TFam _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TExists _ _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TArr _ _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TAll _ _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TCoArrR _ _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TCon _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TApp _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TCast _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TCo _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TTm _) eq = case eq of {}

-- | Right dependent instantiation case of the shift lemmas.
shiftInstRRightArg ::
    forall t.
    foreach (c :: Nat) (e :: Expr) (u :: Ty) ->
    instRRightArg e u :~: Just t ->
    instRRightArg (shiftE c e) (shiftTy c u) :~: Just (shiftTy c t)
shiftInstRRightArg c e (TPi _ _ b) Refl = case shiftInstTy Zero c LEZero (termRepl e) b of
    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e of
        Refl -> Refl
shiftInstRRightArg _ _ (TVar _) eq = case eq of {}
shiftInstRRightArg _ _ TMatchability eq = case eq of {}
shiftInstRRightArg _ _ (TPrim _) eq = case eq of {}
shiftInstRRightArg _ _ (THidden _) eq = case eq of {}
shiftInstRRightArg _ _ (TFam _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TExists _ _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TArr _ _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TAll _ _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TCoArrR _ _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TCon _) eq = case eq of {}
shiftInstRRightArg _ _ (TApp _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TCast _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TCo _) eq = case eq of {}
shiftInstRRightArg _ _ (TPro _ _ _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TTm _) eq = case eq of {}

-- | Shift distributes over instantiation of either function form.
shiftFunInstArg ::
    forall t.
    foreach (c :: Nat) (e :: Expr) (u :: Ty) ->
    funInstArg e u :~: Just t ->
    funInstArg (shiftE c e) (shiftTy c u) :~: Just (shiftTy c t)
shiftFunInstArg c e (TPi _ _ b) Refl = case shiftInstTy Zero c LEZero (termRepl e) b of
    Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e of
        Refl -> Refl
shiftFunInstArg _ _ (TVar _) eq = case eq of {}
shiftFunInstArg _ _ TMatchability eq = case eq of {}
shiftFunInstArg _ _ (TPrim _) eq = case eq of {}
shiftFunInstArg _ _ (THidden _) eq = case eq of {}
shiftFunInstArg _ _ (TFam _ _) eq = case eq of {}
shiftFunInstArg _ _ (TExists _ _ _) eq = case eq of {}
shiftFunInstArg c e (TArr _ _ b) Refl = case substShiftTy Zero (termRepl e) b of
    Refl -> case substShiftTy Zero (termRepl (shiftE c e)) (shiftTy c b) of
        Refl -> Refl
shiftFunInstArg _ _ (TAll _ _ _) eq = case eq of {}
shiftFunInstArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftFunInstArg _ _ (TCoArrR _ _ _) eq = case eq of {}
shiftFunInstArg _ _ (TCon _) eq = case eq of {}
shiftFunInstArg _ _ (TApp _ _) eq = case eq of {}
shiftFunInstArg _ _ (TCast _ _) eq = case eq of {}
shiftFunInstArg _ _ (TCo _) eq = case eq of {}
shiftFunInstArg _ _ (TPro _ _ _ _) eq = case eq of {}
shiftFunInstArg _ _ (TTm _) eq = case eq of {}

-- | Left coercion instantiation case of the shift lemmas.
shiftCoInstLeftArg ::
    forall t.
    foreach (c :: Nat) (r :: RCo) (co :: Co) (u :: Ty) ->
    coInstLeftArg r co u :~: Just t ->
    coInstLeftArg (shiftRCo c r) (shiftCo c co) (shiftTy c u) :~: Just (shiftTy c t)
shiftCoInstLeftArg c r co (TCoArr _ _ b) Refl =
    case shiftInstTy Zero c LEZero (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b of
        Refl -> Refl
shiftCoInstLeftArg _ _ _ (TVar _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TCoArrR _ _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ TMatchability eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TPrim _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (THidden _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TFam _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TExists _ _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TArr _ _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TAll _ _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TPi _ _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TCon _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TApp _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TCast _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TCo _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TTm _) eq = case eq of {}

shiftRCoInstLeftArg ::
    forall t.
    foreach (c :: Nat) (r :: RCo) (co :: RCo) (u :: Ty) ->
    rcoInstLeftArg r co u :~: Just t ->
    rcoInstLeftArg (shiftRCo c r) (shiftRCo c co) (shiftTy c u) :~: Just (shiftTy c t)
shiftRCoInstLeftArg c r co (TCoArrR _ _ b) Refl =
    case shiftInstTy Zero c LEZero (repRepl (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))) b of
        Refl -> Refl
shiftRCoInstLeftArg _ _ _ (TVar _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ TMatchability eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TPrim _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TExists _ _ _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TArr _ _ _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TAll _ _ _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TPi _ _ _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TCon _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TApp _ _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TCast _ _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TCo _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
shiftRCoInstLeftArg _ _ _ (TTm _) eq = case eq of {}

-- | Right coercion instantiation case of the shift lemmas.
shiftCoInstRightArg ::
    forall t.
    foreach (c :: Nat) (co :: Co) (u :: Ty) ->
    coInstRightArg co u :~: Just t ->
    coInstRightArg (shiftCo c co) (shiftTy c u) :~: Just (shiftTy c t)
shiftCoInstRightArg c co (TCoArr _ _ b) Refl = case shiftInstTy Zero c LEZero (coerRepl co) b of
    Refl -> Refl
shiftCoInstRightArg _ _ (TVar _) eq = case eq of {}
shiftCoInstRightArg _ _ (TCoArrR _ _ _) eq = case eq of {}
shiftCoInstRightArg _ _ TMatchability eq = case eq of {}
shiftCoInstRightArg _ _ (TPrim _) eq = case eq of {}
shiftCoInstRightArg _ _ (THidden _) eq = case eq of {}
shiftCoInstRightArg _ _ (TFam _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TExists _ _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TArr _ _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TAll _ _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TPi _ _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TCon _) eq = case eq of {}
shiftCoInstRightArg _ _ (TApp _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TCast _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TCo _) eq = case eq of {}
shiftCoInstRightArg _ _ (TPro _ _ _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TTm _) eq = case eq of {}

shiftRCoInstRightArg ::
    forall t.
    foreach (c :: Nat) (co :: RCo) (u :: Ty) ->
    rcoInstRightArg co u :~: Just t ->
    rcoInstRightArg (shiftRCo c co) (shiftTy c u) :~: Just (shiftTy c t)
shiftRCoInstRightArg c co (TCoArrR _ _ b) Refl = case shiftInstTy Zero c LEZero (repRepl co) b of
    Refl -> Refl
shiftRCoInstRightArg _ _ (TVar _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftRCoInstRightArg _ _ TMatchability eq = case eq of {}
shiftRCoInstRightArg _ _ (TPrim _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TExists _ _ _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TArr _ _ _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TAll _ _ _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TPi _ _ _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TCon _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TApp _ _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TCast _ _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TCo _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TPro _ _ _ _) eq = case eq of {}
shiftRCoInstRightArg _ _ (TTm _) eq = case eq of {}

-- | Left coercion-arrow endpoint case of the shift lemmas.
shiftCoArrArgL ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    coArrArgL u :~: Just t ->
    coArrArgL (shiftTy c u) :~: Just (shiftTy c t)
shiftCoArrArgL _ (TCoArr _ _ _) Refl = Refl
shiftCoArrArgL _ (TVar _) eq = case eq of {}
shiftCoArrArgL _ (TCoArrR _ _ _) eq = case eq of {}
shiftCoArrArgL _ TMatchability eq = case eq of {}
shiftCoArrArgL _ (TPrim _) eq = case eq of {}
shiftCoArrArgL _ (THidden _) eq = case eq of {}
shiftCoArrArgL _ (TFam _ _) eq = case eq of {}
shiftCoArrArgL _ (TExists _ _ _) eq = case eq of {}
shiftCoArrArgL _ (TArr _ _ _) eq = case eq of {}
shiftCoArrArgL _ (TAll _ _ _) eq = case eq of {}
shiftCoArrArgL _ (TPi _ _ _) eq = case eq of {}
shiftCoArrArgL _ (TCon _) eq = case eq of {}
shiftCoArrArgL _ (TApp _ _) eq = case eq of {}
shiftCoArrArgL _ (TCast _ _) eq = case eq of {}
shiftCoArrArgL _ (TCo _) eq = case eq of {}
shiftCoArrArgL _ (TPro _ _ _ _) eq = case eq of {}
shiftCoArrArgL _ (TTm _) eq = case eq of {}

shiftRCoArrArgL ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    rcoArrArgL u :~: Just t ->
    rcoArrArgL (shiftTy c u) :~: Just (shiftTy c t)
shiftRCoArrArgL _ (TCoArrR _ _ _) Refl = Refl
shiftRCoArrArgL _ (TVar _) eq = case eq of {}
shiftRCoArrArgL _ (TCoArr _ _ _) eq = case eq of {}
shiftRCoArrArgL _ TMatchability eq = case eq of {}
shiftRCoArrArgL _ (TPrim _) eq = case eq of {}
shiftRCoArrArgL _ (TExists _ _ _) eq = case eq of {}
shiftRCoArrArgL _ (TArr _ _ _) eq = case eq of {}
shiftRCoArrArgL _ (TAll _ _ _) eq = case eq of {}
shiftRCoArrArgL _ (TPi _ _ _) eq = case eq of {}
shiftRCoArrArgL _ (TCon _) eq = case eq of {}
shiftRCoArrArgL _ (TApp _ _) eq = case eq of {}
shiftRCoArrArgL _ (TCast _ _) eq = case eq of {}
shiftRCoArrArgL _ (TCo _) eq = case eq of {}
shiftRCoArrArgL _ (TPro _ _ _ _) eq = case eq of {}
shiftRCoArrArgL _ (TTm _) eq = case eq of {}

-- | Right coercion-arrow endpoint case of the shift lemmas.
shiftCoArrArgR ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    coArrArgR u :~: Just t ->
    coArrArgR (shiftTy c u) :~: Just (shiftTy c t)
shiftCoArrArgR _ (TCoArr _ _ _) Refl = Refl
shiftCoArrArgR _ (TVar _) eq = case eq of {}
shiftCoArrArgR _ (TCoArrR _ _ _) eq = case eq of {}
shiftCoArrArgR _ TMatchability eq = case eq of {}
shiftCoArrArgR _ (TPrim _) eq = case eq of {}
shiftCoArrArgR _ (THidden _) eq = case eq of {}
shiftCoArrArgR _ (TFam _ _) eq = case eq of {}
shiftCoArrArgR _ (TExists _ _ _) eq = case eq of {}
shiftCoArrArgR _ (TArr _ _ _) eq = case eq of {}
shiftCoArrArgR _ (TAll _ _ _) eq = case eq of {}
shiftCoArrArgR _ (TPi _ _ _) eq = case eq of {}
shiftCoArrArgR _ (TCon _) eq = case eq of {}
shiftCoArrArgR _ (TApp _ _) eq = case eq of {}
shiftCoArrArgR _ (TCast _ _) eq = case eq of {}
shiftCoArrArgR _ (TCo _) eq = case eq of {}
shiftCoArrArgR _ (TPro _ _ _ _) eq = case eq of {}
shiftCoArrArgR _ (TTm _) eq = case eq of {}

shiftRCoArrArgR ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    rcoArrArgR u :~: Just t ->
    rcoArrArgR (shiftTy c u) :~: Just (shiftTy c t)
shiftRCoArrArgR _ (TCoArrR _ _ _) Refl = Refl
shiftRCoArrArgR _ (TVar _) eq = case eq of {}
shiftRCoArrArgR _ (TCoArr _ _ _) eq = case eq of {}
shiftRCoArrArgR _ TMatchability eq = case eq of {}
shiftRCoArrArgR _ (TPrim _) eq = case eq of {}
shiftRCoArrArgR _ (TExists _ _ _) eq = case eq of {}
shiftRCoArrArgR _ (TArr _ _ _) eq = case eq of {}
shiftRCoArrArgR _ (TAll _ _ _) eq = case eq of {}
shiftRCoArrArgR _ (TPi _ _ _) eq = case eq of {}
shiftRCoArrArgR _ (TCon _) eq = case eq of {}
shiftRCoArrArgR _ (TApp _ _) eq = case eq of {}
shiftRCoArrArgR _ (TCast _ _) eq = case eq of {}
shiftRCoArrArgR _ (TCo _) eq = case eq of {}
shiftRCoArrArgR _ (TPro _ _ _ _) eq = case eq of {}
shiftRCoArrArgR _ (TTm _) eq = case eq of {}

-- | Universal 'KTy' domain endpoint case of the shift lemmas.
shiftAllDomArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    allDomArg u :~: Just t ->
    allDomArg (shiftTy c u) :~: Just (shiftTy c t)
shiftAllDomArg _ (TAll _ (KTy _) _) Refl = Refl
shiftAllDomArg _ (TAll _ KType _) eq = case eq of {}
shiftAllDomArg _ (TAll _ (KUnboxed _) _) eq = case eq of {}
shiftAllDomArg _ (TAll _ (KFun _ _ _) _) eq = case eq of {}
shiftAllDomArg _ (TVar _) eq = case eq of {}
shiftAllDomArg _ TMatchability eq = case eq of {}
shiftAllDomArg _ (TPrim _) eq = case eq of {}
shiftAllDomArg _ (THidden _) eq = case eq of {}
shiftAllDomArg _ (TFam _ _) eq = case eq of {}
shiftAllDomArg _ (TExists _ _ _) eq = case eq of {}
shiftAllDomArg _ (TArr _ _ _) eq = case eq of {}
shiftAllDomArg _ (TPi _ _ _) eq = case eq of {}
shiftAllDomArg _ (TCoArr _ _ _) eq = case eq of {}
shiftAllDomArg _ (TCoArrR _ _ _) eq = case eq of {}
shiftAllDomArg _ (TCon _) eq = case eq of {}
shiftAllDomArg _ (TApp _ _) eq = case eq of {}
shiftAllDomArg _ (TCast _ _) eq = case eq of {}
shiftAllDomArg _ (TCo _) eq = case eq of {}
shiftAllDomArg _ (TPro _ _ _ _) eq = case eq of {}
shiftAllDomArg _ (TTm _) eq = case eq of {}

-- | 'shiftCoLeft' on each coercion of a list.
shiftCoLefts ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (kos :: List Co) ->
    coLefts sig kos :~: Just ts ->
    coLefts sig (shiftCos c kos) :~: Just (shiftTys c ts)
shiftCoLefts _ _ [] Refl = Refl
shiftCoLefts sig c (co : kos) eq = case consEndJust (coLeft sig co) (coLefts sig kos) eq of
    IsJust2 _ _ -> case shiftCoLeft sig c co Refl of
        Refl -> case shiftCoLefts sig c kos Refl of
            Refl -> case eq of
                Refl -> Refl

-- | 'shiftCoRight' on each coercion of a list.
shiftCoRights ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (kos :: List Co) ->
    coRights sig kos :~: Just ts ->
    coRights sig (shiftCos c kos) :~: Just (shiftTys c ts)
shiftCoRights _ _ [] Refl = Refl
shiftCoRights sig c (co : kos) eq = case consEndJust (coRight sig co) (coRights sig kos) eq of
    IsJust2 _ _ -> case shiftCoRight sig c co Refl of
        Refl -> case shiftCoRights sig c kos Refl of
            Refl -> case eq of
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

-- | Helper for 'shiftNthArg' on a constructor spine.
shiftNthConSpine ::
    forall t.
    foreach (c :: Nat) (k :: Nat) (u :: Ty) (sp :: ConSpine) ->
    tConSpine u :~: sp ->
    nthConSpine k sp :~: Just t ->
    nthConSpine k (tConSpine (shiftTy c u)) :~: Just (shiftTy c t)
shiftNthConSpine _ _ _ NoConSpine _ eq = case eq of {}
shiftNthConSpine _ _ _ IsCastSpine _ eq = case eq of {}
shiftNthConSpine c k u (IsConSpine _ us) eqSp eq = case shiftTConSpine c u eqSp of
    Refl -> shiftNthMay c us k eq

-- | The decomposition case of the shift lemmas.
shiftNthArg ::
    forall t.
    foreach (c :: Nat) (k :: Nat) (u :: Ty) ->
    nthArg k u :~: Just t ->
    nthArg k (shiftTy c u) :~: Just (shiftTy c t)
shiftNthArg c k (TPro _ _ _ fs) eq = shiftNthMay c fs k eq
shiftNthArg c k (TCon d) eq = shiftNthConSpine c k (TCon d) (tConSpine (TCon d)) Refl eq
shiftNthArg c k (TApp f a) eq = shiftNthConSpine c k (TApp f a) (tConSpine (TApp f a)) Refl eq
shiftNthArg _ _ (TVar _) eq = case eq of {}
shiftNthArg _ _ TMatchability eq = case eq of {}
shiftNthArg _ _ (TPrim _) eq = case eq of {}
shiftNthArg _ _ (THidden _) eq = case eq of {}
shiftNthArg _ _ (TFam _ _) eq = case eq of {}
shiftNthArg _ _ (TExists _ _ _) eq = case eq of {}
shiftNthArg _ _ (TArr _ _ _) eq = case eq of {}
shiftNthArg _ _ (TAll _ _ _) eq = case eq of {}
shiftNthArg _ _ (TPi _ _ _) eq = case eq of {}
shiftNthArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftNthArg _ _ (TCoArrR _ _ _) eq = case eq of {}
shiftNthArg _ _ (TCast _ _) eq = case eq of {}
shiftNthArg _ _ (TCo _) eq = case eq of {}
shiftNthArg _ _ (TTm _) eq = case eq of {}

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

-- | A shift moves into 'instSlotOf'.
shiftInstSlotOf ::
    forall t.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (k :: Nat) (c :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotOf sig d j k env xs kos es :~: Just t ->
    instSlotOf sig d j k (shiftTys c env) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotOf [] _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotOf (MkDecl _ cs : _) Zero j k c env xs kos es eq = shiftInstSlotCons cs j k c env xs kos es eq
shiftInstSlotOf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotOf (MkFamilyDecl _ _ _ : _) Zero _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotOf (_ : sig) (Succ d) j k c env xs kos es eq = shiftInstSlotOf sig d j k c env xs kos es eq

-- | See 'shiftInstSlotOf'.
shiftInstSlotCons ::
    forall t.
    foreach (cs :: List Con) (j :: Nat) (k :: Nat) (c :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotCons cs j k env xs kos es :~: Just t ->
    instSlotCons cs j k (shiftTys c env) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotCons [] _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotCons (MkCon slots : _) Zero k c env xs kos es eq = shiftInstSlotAt c slots k env xs kos es eq
shiftInstSlotCons (MkCon _ : cs) (Succ j) k c env xs kos es eq = shiftInstSlotCons cs j k c env xs kos es eq

-- | A shift moves into 'instSlotROf'.
shiftInstSlotROf ::
    forall t.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (k :: Nat) (c :: Nat) (env :: List Ty) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotROf sig d j k env co xs kos es :~: Just t ->
    instSlotROf sig d j k (shiftTys c env) (shiftCo c co) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotROf [] _ _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotROf (MkDecl _ cs : _) Zero j k c env co xs kos es eq = shiftInstSlotRCons cs Zero j k c env co xs kos es eq
shiftInstSlotROf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotROf (MkFamilyDecl _ _ _ : _) Zero _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotROf (_ : sig) (Succ d) j k c env co xs kos es eq = shiftInstSlotROf sig d j k c env co xs kos es eq

-- | See 'shiftInstSlotROf'.
shiftInstSlotRCons ::
    forall t.
    foreach (cs :: List Con) (j :: Nat) (i :: Nat) (k :: Nat) (c :: Nat) (env :: List Ty) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotRCons cs j i k env co xs kos es :~: Just t ->
    instSlotRCons cs j i k (shiftTys c env) (shiftCo c co) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotRCons [] _ _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotRCons (MkCon slots : _) j Zero k c env co xs kos es eq =
    case shiftPushXsOrd c (slotOrder slots) j co xs Zero xs kos es of
        Refl -> case shiftPushKosOrd c (slotOrder slots) j co xs Zero kos es kos es of
            Refl -> case shiftPushEsOrd c (slotOrder slots) j co xs Zero kos es kos es of
                Refl ->
                    shiftInstSlotAt
                        c
                        slots
                        k
                        env
                        (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
                        (pushKosOrd (slotOrder slots) j co xs Zero kos es kos es)
                        (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
                        eq
shiftInstSlotRCons (MkCon _ : cs) j (Succ i) k c env co xs kos es eq = shiftInstSlotRCons cs (Succ j) i k c env co xs kos es eq

-- | Helper for 'shiftFieldArg' on a constructor spine.
shiftFieldSpine ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (u :: Ty) (sp :: ConSpine) ->
    tConSpine u :~: sp ->
    fieldSpine sig j k xs kos es sp :~: Just t ->
    fieldSpine sig j k (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (tConSpine (shiftTy c u)) :~: Just (shiftTy c t)
shiftFieldSpine _ _ _ _ _ _ _ _ NoConSpine _ eq = case eq of {}
shiftFieldSpine _ _ _ _ _ _ _ _ IsCastSpine _ eq = case eq of {}
shiftFieldSpine sig j k xs kos es c u (IsConSpine d ts) eqSp eq = case shiftTConSpine c u eqSp of
    Refl -> case shiftRevTys c ts of
        Refl -> shiftInstSlotOf sig d j k c (revTys ts) xs kos es eq

-- | The field case of the shift lemmas.
shiftFieldArg ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (u :: Ty) ->
    fieldArg sig j k xs kos es u :~: Just t ->
    fieldArg sig j k (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftTy c u) :~: Just (shiftTy c t)
shiftFieldArg sig j k xs kos es c u eq = shiftFieldSpine sig j k xs kos es c u (tConSpine u) Refl eq

-- | Helper for 'shiftFieldArgR' on a constructor spine.
shiftFieldSpineR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (u :: Ty) (sp :: ConSpine) ->
    tConSpine u :~: sp ->
    fieldSpineR sig j k co xs kos es sp :~: Just t ->
    fieldSpineR sig j k (shiftCo c co) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (tConSpine (shiftTy c u)) :~: Just (shiftTy c t)
shiftFieldSpineR _ _ _ _ _ _ _ _ _ NoConSpine _ eq = case eq of {}
shiftFieldSpineR _ _ _ _ _ _ _ _ _ IsCastSpine _ eq = case eq of {}
shiftFieldSpineR sig j k co xs kos es c u (IsConSpine d ts) eqSp eq = case shiftTConSpine c u eqSp of
    Refl -> case shiftRevTys c ts of
        Refl -> shiftInstSlotROf sig d j k c (revTys ts) co xs kos es eq

-- | The right field case of the shift lemmas.
shiftFieldArgR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (u :: Ty) ->
    fieldArgR sig j k co xs kos es u :~: Just t ->
    fieldArgR sig j k (shiftCo c co) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftTy c u) :~: Just (shiftTy c t)
shiftFieldArgR sig j k co xs kos es c u eq = shiftFieldSpineR sig j k co xs kos es c u (tConSpine u) Refl eq

-- | A shift moves into 'instSlotRROf'.
shiftInstSlotRROf ::
    forall t.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (k :: Nat) (c :: Nat) (env :: List Ty) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotRROf sig d j k env rco xs kos es :~: Just t ->
    instSlotRROf sig d j k (shiftTys c env) (shiftRCo c rco) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotRROf [] _ _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotRROf (MkDecl _ cs : _) Zero j k c env rco xs kos es eq = shiftInstSlotRRCons cs Zero j k c env rco xs kos es eq
shiftInstSlotRROf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotRROf (MkFamilyDecl _ _ _ : _) Zero _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotRROf (_ : sig) (Succ d) j k c env rco xs kos es eq = shiftInstSlotRROf sig d j k c env rco xs kos es eq

-- | See 'shiftInstSlotRROf'.
shiftInstSlotRRCons ::
    forall t.
    foreach (cs :: List Con) (j :: Nat) (i :: Nat) (k :: Nat) (c :: Nat) (env :: List Ty) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotRRCons cs j i k env rco xs kos es :~: Just t ->
    instSlotRRCons cs j i k (shiftTys c env) (shiftRCo c rco) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) :~: Just (shiftTy c t)
shiftInstSlotRRCons [] _ _ _ _ _ _ _ _ _ eq = case eq of {}
shiftInstSlotRRCons (MkCon slots : _) j Zero k c env rco xs kos es eq =
    case shiftPushXsOrdR c (slotOrder slots) j rco xs Zero xs kos es of
        Refl -> case shiftPushKosOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
            Refl -> case shiftPushEsOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
                Refl ->
                    shiftInstSlotAt
                        c
                        slots
                        k
                        env
                        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                        (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                        eq
shiftInstSlotRRCons (MkCon _ : cs) j (Succ i) k c env rco xs kos es eq = shiftInstSlotRRCons cs (Succ j) i k c env rco xs kos es eq

-- | Helper for 'shiftFieldArgRR' on a constructor spine.
shiftFieldSpineRR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (u :: Ty) (sp :: ConSpine) ->
    tConSpine u :~: sp ->
    fieldSpineRR sig j k rco xs kos es sp :~: Just t ->
    fieldSpineRR sig j k (shiftRCo c rco) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (tConSpine (shiftTy c u)) :~: Just (shiftTy c t)
shiftFieldSpineRR _ _ _ _ _ _ _ _ _ NoConSpine _ eq = case eq of {}
shiftFieldSpineRR _ _ _ _ _ _ _ _ _ IsCastSpine _ eq = case eq of {}
shiftFieldSpineRR sig j k rco xs kos es c u (IsConSpine d ts) eqSp eq = case shiftTConSpine c u eqSp of
    Refl -> case shiftRevTys c ts of
        Refl -> shiftInstSlotRROf sig d j k c (revTys ts) rco xs kos es eq

-- | The representational right field case of the shift lemmas.
shiftFieldArgRR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (u :: Ty) ->
    fieldArgRR sig j k rco xs kos es u :~: Just t ->
    fieldArgRR sig j k (shiftRCo c rco) (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftTy c u) :~: Just (shiftTy c t)
shiftFieldArgRR sig j k rco xs kos es c u eq = shiftFieldSpineRR sig j k rco xs kos es c u (tConSpine u) Refl eq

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

{- | A coherent substitution moves into the left type of a coercion, when it exists. The
lemmas on 'coLeft' and 'coRight' use first-order 'IsJust' extractors so
that every recursive call is direct and structurally decreasing.
-}
substCoLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (co :: Co) ->
    coLeft sig co :~: Just t ->
    coLeft sig (substCo c (cohEvidence k0 e0) co) :~: Just (substTy c (cohEvidence k0 e0) t)
substCoLeft _ _ _ _ _ (CoVar _) eq = case eq of {}
substCoLeft _ _ _ _ _ (CoRefl _) Refl = Refl
substCoLeft sig c k0 e0 ur (CoSym co) eq = substCoRight sig c k0 e0 ur co eq
substCoLeft sig c k0 e0 ur (CoTrans c1 _) eq = substCoLeft sig c k0 e0 ur c1 eq
substCoLeft _ _ _ _ _ (CoFamily _ _ _ _) Refl = Refl
substCoLeft sig c k0 e0 ur (CoFamilyCong f cs) eq = case familyEndJust f (coLefts sig cs) eq of
    IsJust _ -> case substCoLefts sig c k0 e0 ur cs Refl of
        Refl -> case eq of Refl -> Refl
substCoLeft sig c k0 e0 ur (CoCon d kos) eq = case conEndJust d (coLefts sig kos) eq of
    IsJust us -> case substCoLefts sig c k0 e0 ur kos Refl of
        Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) us of
            Refl -> case eq of
                Refl -> Refl
substCoLeft sig c k0 e0 ur (CoApp c1 c2) eq = case appEndJust (coLeft sig c1) (coLeft sig c2) eq of
    IsJust2 _ _ -> case substCoLeft sig c k0 e0 ur c1 Refl of
        Refl -> case substCoLeft sig c k0 e0 ur c2 Refl of
            Refl -> case eq of
                Refl -> Refl
substCoLeft sig c k0 e0 ur (CoAppL co) eq = case appLEndJust (coLeft sig co) eq of
    IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> substAppLArg c k0 e0 u eq
substCoLeft sig c k0 e0 ur (CoAppR co) eq = case appREndJust (coLeft sig co) eq of
    IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> substAppRArg c k0 e0 u eq
substCoLeft sig c k0 e0 ur (CoPro d i ts kos) eq = case proEndJust d i ts (coLefts sig kos) eq of
    IsJust _ -> case substCoLefts sig c k0 e0 ur kos Refl of
        Refl -> case eq of
            Refl -> Refl
substCoLeft _ _ _ _ _ (CoStep _ _) Refl = Refl
substCoLeft sig c k0 e0 ur (CoNth k co) eq = case nthEndJust k (coLeft sig co) eq of
    IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> substNthArg c k0 e0 k u eq
substCoLeft sig c k0 e0 ur (CoField j k xs kos es co) eq = case fieldEndJust sig j k xs kos es (coLeft sig co) eq of
    IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> substFieldArg sig j k xs kos es c k0 e0 ur u eq
substCoLeft sig c k0 e0 ur (CoCaseR i k1 _ r s ks) eq = case retainedCaseParts (coLeft sig i) k1 (coLeft sig r) (coLeft sig s) (coLefts sig ks) eq of
    RetainedCaseParts (IsJust _) (CaseParts _ scrut alts) -> case substCoLeft sig c k0 e0 ur i Refl of
        Refl -> case substCoLeft sig c k0 e0 ur r Refl of
            Refl -> case substCoLeft sig c k0 e0 ur s Refl of
                Refl -> case substCoLefts sig c k0 e0 ur ks Refl of
                    Refl -> case eq of
                        Refl -> case substUnreflect c k0 e0 scrut ur of
                            Refl -> case substUnreflects c k0 e0 alts ur of
                                Refl -> Refl
substCoLeft sig c k0 e0 ur (CoCase r s ks) eq = case caseEndJust (coLeft sig r) (coLeft sig s) (coLefts sig ks) eq of
    CaseParts _ scrut alts -> case substCoLeft sig c k0 e0 ur r Refl of
        Refl -> case substCoLeft sig c k0 e0 ur s Refl of
            Refl -> case substCoLefts sig c k0 e0 ur ks Refl of
                Refl -> case eq of
                    Refl -> case substUnreflect c k0 e0 scrut ur of
                        Refl -> case substUnreflects c k0 e0 alts ur of
                            Refl -> Refl
substCoLeft sig c k0 e0 ur (CoCall f kos) eq = case callEndJust f (coLefts sig kos) eq of
    IsJust us -> case substCoLefts sig c k0 e0 ur kos Refl of
        Refl -> case eq of
            Refl -> case substCall c k0 e0 ur f us of
                Refl -> Refl
substCoLeft sig c k0 e0 ur (CoArr mf c1 c2) eq = case arrEndJust mf (coLeft sig c1) (coLeft sig c2) eq of
    IsJust2 _ _ -> case substCoLeft sig c k0 e0 ur c1 Refl of
        Refl -> case substCoLeft sig c k0 e0 ur c2 Refl of
            Refl -> case eq of
                Refl -> Refl
substCoLeft sig c k0 e0 ur (CoAllFunBody mf fc a b r) eq = case allFunBodyJust mf a b r (coLeft sig fc) eq of
    IsJust _ -> case substCoLeft sig c k0 e0 ur fc Refl of Refl -> case eq of Refl -> Refl
substCoLeft sig c k0 e0 ur (CoAllIndexDom mf m dc r) eq = case allIndexDomJust mf m r (coLeft sig dc) eq of
    IsJust _ -> case substCoLeft sig c k0 e0 ur dc Refl of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of Refl -> case eq of Refl -> Refl
substCoLeft sig c k0 e0 ur (CoAllFunFlag mf fc a b r) eq = case allFunFlagJust mf a b r (coLeft sig fc) eq of
    IsJust _ -> case substCoLeft sig c k0 e0 ur fc Refl of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
            Refl -> case eq of Refl -> Refl
substCoLeft sig c k0 e0 ur (CoAll mf k co) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case allEndJust mf k (coLeft sig co) eq of
        IsJust _ -> case substCoLeft sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) co Refl of
            Refl -> case eq of
                Refl -> Refl
substCoLeft sig c k0 e0 ur (CoExists flag scoped) eq = case existsEndView flag (coLeft sig scoped) eq of
    ExistsEndpoint -> case substCoLeft sig c k0 e0 ur scoped Refl of
        Refl -> Refl
substCoLeft sig c k0 e0 ur (CoPi v _ a co) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case piEndJust v a (coLeft sig co) eq of
        IsJust body -> case substCoLeft sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) co Refl of
            Refl -> case eq of
                Refl -> case substRetFun c (cohEvidence k0 e0) v a body of
                    Refl -> Refl
substCoLeft sig c k0 e0 ur (CoPiD v _ c1 c2) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case piDEndLeftJustIs v (coLeft sig c1) (coLeft sig c2) eq of
        IsJust2 dom body -> case substCoLeft sig c k0 e0 ur c1 Refl of
            Refl -> case substCoLeft sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) c2 Refl of
                Refl -> case eq of
                    Refl -> case substRetFun c (cohEvidence k0 e0) v dom body of
                        Refl -> Refl
substCoLeft sig c k0 e0 ur (CoPiDom co) eq = case piDomEndJust (coLeft sig co) eq of
    IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> substPiDomArg c k0 e0 u eq
substCoLeft sig c k0 e0 ur (CoDom co) eq = case domEndJust (coLeft sig co) eq of
    IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> substDomArg c k0 e0 u eq
substCoLeft sig c k0 e0 ur (CoCod co) eq = case codEndJust (coLeft sig co) eq of
    IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> substCodArg c k0 e0 u eq
substCoLeft sig c k0 e0 ur (CoInst co arg) eq = case instEndMJust (coLeft sig arg) (coLeft sig co) eq of
    IsJust a -> case substCoLeft sig c k0 e0 ur arg Refl of
        Refl -> case instEndJust a (coLeft sig co) eq of
            IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
                Refl -> substInstArg c k0 e0 ur a u eq
substCoLeft sig c k0 e0 ur (CoInstR co arg) eq = case instREndMJust (coLeft sig arg) (coLeft sig co) eq of
    IsJust a -> case substCoLeft sig c k0 e0 ur arg Refl of
        Refl -> case instREndJust a (coLeft sig co) eq of
            IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
                Refl -> substInstRetArg c k0 e0 ur a u eq
substCoLeft sig c k0 e0 ur (CoCoInst co c1 _) eq = case coInstRightEndJust c1 (coLeft sig co) eq of
    IsJust u -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> substCoInstRightArg c k0 e0 c1 u eq
substCoLeft _ _ _ _ _ (CoGReflFun _ _) Refl = Refl
substCoLeft _ _ _ _ _ (CoGRefl _ _) Refl = Refl
substCoLeft sig c k0 e0 ur (CoFieldR j k xs kos es rco) eq = case fieldEndJust sig j k xs kos es (rcoLeft sig rco) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur rco Refl of
        Refl -> substFieldArg sig j k xs kos es c k0 e0 ur u eq
substCoLeft sig c k0 e0 ur (CoCoArrL rco) eq = case coArrEndLJust (rcoLeft sig rco) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur rco Refl of
        Refl -> substCoArrArgL c k0 e0 u eq
substCoLeft sig c k0 e0 ur (CoCoArrR rco) eq = case coArrEndRJust (rcoLeft sig rco) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur rco Refl of
        Refl -> substCoArrArgR c k0 e0 u eq
substCoLeft sig c k0 e0 ur (CoAllDom rco) eq = case allDomEndJust (rcoLeft sig rco) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur rco Refl of
        Refl -> substAllDomArg c k0 e0 u eq

-- | See 'substCoLeft'.
substCoRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (co :: Co) ->
    coRight sig co :~: Just t ->
    coRight sig (substCo c (cohEvidence k0 e0) co) :~: Just (substTy c (cohEvidence k0 e0) t)
substCoRight _ _ _ _ _ (CoVar _) eq = case eq of {}
substCoRight _ _ _ _ _ (CoRefl _) Refl = Refl
substCoRight sig c k0 e0 ur (CoSym co) eq = substCoLeft sig c k0 e0 ur co eq
substCoRight sig c k0 e0 ur (CoTrans _ c2) eq = substCoRight sig c k0 e0 ur c2 eq
substCoRight sig c k0 e0 ur (CoFamily f i ts _) eq = substFamilyRight c k0 e0 ur ts (ruleAt sig f i) eq
substCoRight sig c k0 e0 ur (CoFamilyCong f cs) eq = case familyEndJust f (coRights sig cs) eq of
    IsJust _ -> case substCoRights sig c k0 e0 ur cs Refl of
        Refl -> case eq of Refl -> Refl
substCoRight sig c k0 e0 ur (CoCon d kos) eq = case conEndJust d (coRights sig kos) eq of
    IsJust us -> case substCoRights sig c k0 e0 ur kos Refl of
        Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) us of
            Refl -> case eq of
                Refl -> Refl
substCoRight sig c k0 e0 ur (CoApp c1 c2) eq = case appEndJust (coRight sig c1) (coRight sig c2) eq of
    IsJust2 _ _ -> case substCoRight sig c k0 e0 ur c1 Refl of
        Refl -> case substCoRight sig c k0 e0 ur c2 Refl of
            Refl -> case eq of
                Refl -> Refl
substCoRight sig c k0 e0 ur (CoAppL co) eq = case appLEndJust (coRight sig co) eq of
    IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> substAppLArg c k0 e0 u eq
substCoRight sig c k0 e0 ur (CoAppR co) eq = case appREndJust (coRight sig co) eq of
    IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> substAppRArg c k0 e0 u eq
substCoRight sig c k0 e0 ur (CoPro d i ts kos) eq = case proEndJust d i ts (coRights sig kos) eq of
    IsJust _ -> case substCoRights sig c k0 e0 ur kos Refl of
        Refl -> case eq of
            Refl -> Refl
substCoRight _ c k0 e0 ur (CoStep _ e') Refl = case substReflect c k0 e0 e' of
    Refl -> Refl
substCoRight sig c k0 e0 ur (CoNth k co) eq = case nthEndJust k (coRight sig co) eq of
    IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> substNthArg c k0 e0 k u eq
substCoRight sig c k0 e0 ur (CoField j k xs kos es co) eq = case fieldEndRJust sig j k co xs kos es (coRight sig co) eq of
    IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> substFieldArgR sig j k co xs kos es c k0 e0 ur u eq
substCoRight sig c k0 e0 ur (CoCaseR i _ k2 r s ks) eq = case retainedCaseParts (coRight sig i) k2 (coRight sig r) (coRight sig s) (coRights sig ks) eq of
    RetainedCaseParts (IsJust _) (CaseParts _ scrut alts) -> case substCoRight sig c k0 e0 ur i Refl of
        Refl -> case substCoRight sig c k0 e0 ur r Refl of
            Refl -> case substCoRight sig c k0 e0 ur s Refl of
                Refl -> case substCoRights sig c k0 e0 ur ks Refl of
                    Refl -> case eq of
                        Refl -> case substUnreflect c k0 e0 scrut ur of
                            Refl -> case substUnreflects c k0 e0 alts ur of
                                Refl -> Refl
substCoRight sig c k0 e0 ur (CoCase r s ks) eq = case caseEndJust (coRight sig r) (coRight sig s) (coRights sig ks) eq of
    CaseParts _ scrut alts -> case substCoRight sig c k0 e0 ur r Refl of
        Refl -> case substCoRight sig c k0 e0 ur s Refl of
            Refl -> case substCoRights sig c k0 e0 ur ks Refl of
                Refl -> case eq of
                    Refl -> case substUnreflect c k0 e0 scrut ur of
                        Refl -> case substUnreflects c k0 e0 alts ur of
                            Refl -> Refl
substCoRight sig c k0 e0 ur (CoCall f kos) eq = case callEndJust f (coRights sig kos) eq of
    IsJust us -> case substCoRights sig c k0 e0 ur kos Refl of
        Refl -> case eq of
            Refl -> case substCall c k0 e0 ur f us of
                Refl -> Refl
substCoRight sig c k0 e0 ur (CoArr mf c1 c2) eq = case arrEndJust mf (coRight sig c1) (coRight sig c2) eq of
    IsJust2 _ _ -> case substCoRight sig c k0 e0 ur c1 Refl of
        Refl -> case substCoRight sig c k0 e0 ur c2 Refl of
            Refl -> case eq of
                Refl -> Refl
substCoRight sig c k0 e0 ur (CoAllFunBody mf fc a b r) eq = case allFunBodyJust mf a b (instTy (shiftTy (Succ Zero) r) (TCast (TVar Zero) (shiftRCo Zero (RCoSub (CoAllFunFlag mf fc a b TMatchability))))) (coRight sig fc) eq of
    IsJust _ -> case substCoRight sig c k0 e0 ur fc Refl of Refl -> case substAdjusted c k0 e0 (RCoSub (CoAllFunFlag mf fc a b TMatchability)) r of Refl -> case eq of Refl -> Refl
substCoRight sig c k0 e0 ur (CoAllIndexDom mf m dc r) eq = case allIndexDomJust mf m r (coRight sig dc) eq of
    IsJust _ -> case substCoRight sig c k0 e0 ur dc Refl of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of Refl -> case eq of Refl -> Refl
substCoRight sig c k0 e0 ur (CoAllFunFlag mf fc a b r) eq = case allFunFlagJust mf a b r (coRight sig fc) eq of
    IsJust _ -> case substCoRight sig c k0 e0 ur fc Refl of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
            Refl -> case eq of Refl -> Refl
substCoRight sig c k0 e0 ur (CoAll mf k co) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case allEndJust mf k (coRight sig co) eq of
        IsJust _ -> case substCoRight sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) co Refl of
            Refl -> case eq of
                Refl -> Refl
substCoRight sig c k0 e0 ur (CoExists flag scoped) eq = case existsEndView flag (coRight sig scoped) eq of
    ExistsEndpoint -> case substCoRight sig c k0 e0 ur scoped Refl of
        Refl -> Refl
substCoRight sig c k0 e0 ur (CoPi _ v a co) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case piEndJust v a (coRight sig co) eq of
        IsJust body -> case substCoRight sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) co Refl of
            Refl -> case eq of
                Refl -> case substRetFun c (cohEvidence k0 e0) v a body of
                    Refl -> Refl
substCoRight sig c k0 e0 ur (CoPiD _ v c1 c2) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case piDEndRightJustIs v c1 (coRight sig c1) (coRight sig c2) eq of
        IsJust2 dom b2 -> case substCoRight sig c k0 e0 ur c1 Refl of
            Refl -> case substCoRight sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) c2 Refl of
                Refl -> case substPiDRight c k0 e0 c1 b2 of
                    Refl -> case eq of
                        Refl -> case substRetFun c (cohEvidence k0 e0) v dom (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                            Refl -> Refl
substCoRight sig c k0 e0 ur (CoPiDom co) eq = case piDomEndJust (coRight sig co) eq of
    IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> substPiDomArg c k0 e0 u eq
substCoRight sig c k0 e0 ur (CoDom co) eq = case domEndJust (coRight sig co) eq of
    IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> substDomArg c k0 e0 u eq
substCoRight sig c k0 e0 ur (CoCod co) eq = case codEndJust (coRight sig co) eq of
    IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> substCodArg c k0 e0 u eq
substCoRight sig c k0 e0 ur (CoInst co arg) eq = case instEndMJust (coRight sig arg) (coRight sig co) eq of
    IsJust a -> case substCoRight sig c k0 e0 ur arg Refl of
        Refl -> case instEndJust a (coRight sig co) eq of
            IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
                Refl -> substInstArg c k0 e0 ur a u eq
substCoRight sig c k0 e0 ur (CoInstR co arg) eq = case instREndMJust (coRight sig arg) (coRight sig co) eq of
    IsJust a -> case substCoRight sig c k0 e0 ur arg Refl of
        Refl -> case instREndJust a (coRight sig co) eq of
            IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
                Refl -> substInstRetArg c k0 e0 ur a u eq
substCoRight sig c k0 e0 ur (CoCoInst co _ c2) eq = case coInstRightEndJust c2 (coRight sig co) eq of
    IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> substCoInstRightArg c k0 e0 c2 u eq
substCoRight _ _ _ _ _ (CoGReflFun _ _) Refl = Refl
substCoRight _ c k0 e0 ur (CoGRefl t _) Refl = case substUnreflect c k0 e0 t ur of
    Refl -> Refl
substCoRight sig c k0 e0 ur (CoFieldR j k xs kos es rco) eq = case fieldEndRRJust sig j k rco xs kos es (rcoRight sig rco) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
        Refl -> substFieldArgRR sig j k rco xs kos es c k0 e0 ur u eq
substCoRight sig c k0 e0 ur (CoCoArrL rco) eq = case coArrEndLJust (rcoRight sig rco) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
        Refl -> substCoArrArgL c k0 e0 u eq
substCoRight sig c k0 e0 ur (CoCoArrR rco) eq = case coArrEndRJust (rcoRight sig rco) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
        Refl -> substCoArrArgR c k0 e0 u eq
substCoRight sig c k0 e0 ur (CoAllDom rco) eq = case allDomEndJust (rcoRight sig rco) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
        Refl -> substAllDomArg c k0 e0 u eq

-- | A coherent substitution moves into the left type of a representational coercion.
substRCoLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (rco :: RCo) ->
    rcoLeft sig rco :~: Just t ->
    rcoLeft sig (substRCo c (cohEvidence k0 e0) rco) :~: Just (substTy c (cohEvidence k0 e0) t)
substRCoLeft _ _ _ _ _ (RCoPackPush _ _ _ _) Refl = Refl
substRCoLeft _ _ _ _ _ (RCoReplay _ _ _ _) Refl = Refl
substRCoLeft _ _ _ _ _ (RCoRefl _) Refl = Refl
substRCoLeft _ _ _ _ _ (RCoVar _) eq = case eq of {}
substRCoLeft sig c k0 e0 ur (RCoRCoArrL rco) eq = case rcoArrEndLJust (rcoLeft sig rco) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur rco Refl of
        Refl -> substRCoArrArgL c k0 e0 u eq
substRCoLeft sig c k0 e0 ur (RCoRCoArrR rco) eq = case rcoArrEndRJust (rcoLeft sig rco) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur rco Refl of
        Refl -> substRCoArrArgR c k0 e0 u eq
substRCoLeft sig c k0 e0 ur (RCoSym r) eq = substRCoRight sig c k0 e0 ur r eq
substRCoLeft sig c k0 e0 ur (RCoTrans r1 _) eq = substRCoLeft sig c k0 e0 ur r1 eq
substRCoLeft sig c k0 e0 ur (RCoSub co) eq = substCoLeft sig c k0 e0 ur co eq
substRCoLeft _ c k0 e0 _ (RCoNew d ts) Refl = case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
    Refl -> Refl
substRCoLeft sig c k0 e0 ur (RCoArr mf r1 r2) eq = case arrEndJust mf (rcoLeft sig r1) (rcoLeft sig r2) eq of
    IsJust2 _ _ -> case substRCoLeft sig c k0 e0 ur r1 Refl of
        Refl -> case substRCoLeft sig c k0 e0 ur r2 Refl of
            Refl -> case eq of
                Refl -> Refl
substRCoLeft sig c k0 e0 ur (RCoAll mf k r) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case allEndJust mf k (rcoLeft sig r) eq of
        IsJust _ -> case substRCoLeft sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r Refl of
            Refl -> case eq of
                Refl -> Refl
substRCoLeft sig c k0 e0 ur (RCoExists flag scoped) eq = case existsEndView flag (rcoLeft sig scoped) eq of
    ExistsEndpoint -> case substRCoLeft sig c k0 e0 ur scoped Refl of
        Refl -> Refl
substRCoLeft sig c k0 e0 ur (RCoPi v _ a r) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case piEndJust v a (rcoLeft sig r) eq of
        IsJust body -> case substRCoLeft sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r Refl of
            Refl -> case eq of
                Refl -> case substRetFun c (cohEvidence k0 e0) v a body of
                    Refl -> Refl
substRCoLeft sig c k0 e0 ur (RCoPiD v _ r1 r2) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case piDEndLeftJustIs v (coLeft sig r1) (rcoLeft sig r2) eq of
        IsJust2 dom body -> case substCoLeft sig c k0 e0 ur r1 Refl of
            Refl -> case substRCoLeft sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r2 Refl of
                Refl -> case eq of
                    Refl -> case substRetFun c (cohEvidence k0 e0) v dom body of
                        Refl -> Refl
substRCoLeft sig c k0 e0 ur (RCoCon d rargs) eq = case conEndJust d (rcoArgLefts sig rargs) eq of
    IsJust us -> case substRCoArgLefts sig c k0 e0 ur rargs Refl of
        Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) us of
            Refl -> case eq of
                Refl -> Refl
substRCoLeft sig c k0 e0 ur (RCoApp r co) eq = case appEndJust (rcoLeft sig r) (coLeft sig co) eq of
    IsJust2 _ _ -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> case substCoLeft sig c k0 e0 ur co Refl of
            Refl -> case eq of
                Refl -> Refl
substRCoLeft sig c k0 e0 ur (RCoFunDom r) eq = case domEndJust (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substDomArg c k0 e0 u eq
substRCoLeft sig c k0 e0 ur (RCoFunInst r e) eq = case funInstEndJust (ECastR e (RCoSym (RCoFunDom r))) (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substFunInstArg c k0 e0 (ECastR e (RCoSym (RCoFunDom r))) u eq
substRCoLeft sig c k0 e0 ur (RCoDom r) eq = case domEndJust (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substDomArg c k0 e0 u eq
substRCoLeft sig c k0 e0 ur (RCoCod r) eq = case codEndJust (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substCodArg c k0 e0 u eq
substRCoLeft sig c k0 e0 ur (RCoInst r t) eq = case instEndJust t (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substInstArg c k0 e0 ur t u eq
substRCoLeft sig c k0 e0 ur (RCoInstK r t) eq = case substUnreflect c k0 e0 t ur of
    Refl -> case instEndJust (TTm (ECast (unreflect t) (CoSym (CoAllDom r)))) (rcoLeft sig r) eq of
        IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
            Refl -> substInstArg c k0 e0 ur (TTm (ECast (unreflect t) (CoSym (CoAllDom r)))) u eq
substRCoLeft sig c k0 e0 ur (RCoInstArr r t) eq = case instEndJust (TCast t r) (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substInstArg c k0 e0 ur (TCast t r) u eq
substRCoLeft sig c k0 e0 ur (RCoPiDom r) eq = case piDomEndJust (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substPiDomArg c k0 e0 u eq
substRCoLeft sig c k0 e0 ur (RCoInstR r e) eq = case instRLeftEndJust r e (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substInstRLeftArg c k0 e0 r e u eq
substRCoLeft sig c k0 e0 ur (RCoCoInst r co) eq = case coInstLeftEndJust r co (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substCoInstLeftArg c k0 e0 r co u eq
substRCoLeft sig c k0 e0 ur (RCoRCoInst r co) eq = case rcoInstLeftEndJust r co (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substRCoInstLeftArg c k0 e0 r co u eq
substRCoLeft sig c k0 e0 ur (RCoField j k xs kos es r) eq = case fieldEndJust sig j k xs kos es (rcoLeft sig r) eq of
    IsJust u -> case substRCoLeft sig c k0 e0 ur r Refl of
        Refl -> substFieldArg sig j k xs kos es c k0 e0 ur u eq

-- | A coherent substitution moves into the right type of a representational coercion.
substRCoRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (rco :: RCo) ->
    rcoRight sig rco :~: Just t ->
    rcoRight sig (substRCo c (cohEvidence k0 e0) rco) :~: Just (substTy c (cohEvidence k0 e0) t)
substRCoRight _ _ _ _ _ (RCoPackPush _ _ _ _) Refl = Refl
substRCoRight _ _ _ _ _ (RCoReplay _ _ _ _) Refl = Refl
substRCoRight _ _ _ _ _ (RCoRefl _) Refl = Refl
substRCoRight _ _ _ _ _ (RCoVar _) eq = case eq of {}
substRCoRight sig c k0 e0 ur (RCoRCoArrL rco) eq = case rcoArrEndLJust (rcoRight sig rco) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
        Refl -> substRCoArrArgL c k0 e0 u eq
substRCoRight sig c k0 e0 ur (RCoRCoArrR rco) eq = case rcoArrEndRJust (rcoRight sig rco) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
        Refl -> substRCoArrArgR c k0 e0 u eq
substRCoRight sig c k0 e0 ur (RCoSym r) eq = substRCoLeft sig c k0 e0 ur r eq
substRCoRight sig c k0 e0 ur (RCoTrans _ r2) eq = substRCoRight sig c k0 e0 ur r2 eq
substRCoRight sig c k0 e0 ur (RCoSub co) eq = substCoRight sig c k0 e0 ur co eq
substRCoRight sig c k0 e0 ur (RCoNew d ts) eq = substNewRepDecl c k0 e0 ur ts (nthMay sig d) eq
substRCoRight sig c k0 e0 ur (RCoArr mf r1 r2) eq = case arrEndJust mf (rcoRight sig r1) (rcoRight sig r2) eq of
    IsJust2 _ _ -> case substRCoRight sig c k0 e0 ur r1 Refl of
        Refl -> case substRCoRight sig c k0 e0 ur r2 Refl of
            Refl -> case eq of
                Refl -> Refl
substRCoRight sig c k0 e0 ur (RCoAll mf k r) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case allEndJust mf k (rcoRight sig r) eq of
        IsJust _ -> case substRCoRight sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r Refl of
            Refl -> case eq of
                Refl -> Refl
substRCoRight sig c k0 e0 ur (RCoExists flag scoped) eq = case existsEndView flag (rcoRight sig scoped) eq of
    ExistsEndpoint -> case substRCoRight sig c k0 e0 ur scoped Refl of
        Refl -> Refl
substRCoRight sig c k0 e0 ur (RCoPi _ v a r) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case piEndJust v a (rcoRight sig r) eq of
        IsJust body -> case substRCoRight sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r Refl of
            Refl -> case eq of
                Refl -> case substRetFun c (cohEvidence k0 e0) v a body of
                    Refl -> Refl
substRCoRight sig c k0 e0 ur (RCoPiD _ v r1 r2) eq = case shiftCohEvidence Zero k0 e0 of
    Refl -> case piDEndRightJustIs v r1 (coRight sig r1) (rcoRight sig r2) eq of
        IsJust2 dom b2 -> case substCoRight sig c k0 e0 ur r1 Refl of
            Refl -> case substRCoRight sig (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r2 Refl of
                Refl -> case substPiDRight c k0 e0 r1 b2 of
                    Refl -> case eq of
                        Refl -> case substRetFun c (cohEvidence k0 e0) v dom (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero r1)))) of
                            Refl -> Refl
substRCoRight sig c k0 e0 ur (RCoCon d rargs) eq = case conEndJust d (rcoArgRights sig rargs) eq of
    IsJust us -> case substRCoArgRights sig c k0 e0 ur rargs Refl of
        Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) us of
            Refl -> case eq of
                Refl -> Refl
substRCoRight sig c k0 e0 ur (RCoApp r co) eq = case appEndJust (rcoRight sig r) (coRight sig co) eq of
    IsJust2 _ _ -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> case substCoRight sig c k0 e0 ur co Refl of
            Refl -> case eq of
                Refl -> Refl
substRCoRight sig c k0 e0 ur (RCoFunDom r) eq = case domEndJust (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substDomArg c k0 e0 u eq
substRCoRight sig c k0 e0 ur (RCoFunInst r e) eq = case funInstEndJust e (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substFunInstArg c k0 e0 e u eq
substRCoRight sig c k0 e0 ur (RCoDom r) eq = case domEndJust (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substDomArg c k0 e0 u eq
substRCoRight sig c k0 e0 ur (RCoCod r) eq = case codEndJust (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substCodArg c k0 e0 u eq
substRCoRight sig c k0 e0 ur (RCoInst r t) eq = case instEndJust t (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substInstArg c k0 e0 ur t u eq
substRCoRight sig c k0 e0 ur (RCoInstK r t) eq = case instEndJust t (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substInstArg c k0 e0 ur t u eq
substRCoRight sig c k0 e0 ur (RCoInstArr r t) eq = case instEndJust t (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substInstArg c k0 e0 ur t u eq
substRCoRight sig c k0 e0 ur (RCoPiDom r) eq = case piDomEndJust (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substPiDomArg c k0 e0 u eq
substRCoRight sig c k0 e0 ur (RCoInstR r e) eq = case instRRightEndJust e (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substInstRRightArg c k0 e0 e u eq
substRCoRight sig c k0 e0 ur (RCoCoInst r co) eq = case coInstRightEndJust co (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substCoInstRightArg c k0 e0 co u eq
substRCoRight sig c k0 e0 ur (RCoRCoInst r co) eq = case rcoInstRightEndJust co (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substRCoInstRightArg c k0 e0 co u eq
substRCoRight sig c k0 e0 ur (RCoField j k xs kos es r) eq = case fieldEndRRJust sig j k r xs kos es (rcoRight sig r) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur r Refl of
        Refl -> substFieldArgRR sig j k r xs kos es c k0 e0 ur u eq

-- | 'substRCoLeft' on one 'RArg'.
substRCoArgLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (a :: RArg) ->
    rcoArgLeft sig a :~: Just t ->
    rcoArgLeft sig (substRArg c (cohEvidence k0 e0) a) :~: Just (substTy c (cohEvidence k0 e0) t)
substRCoArgLeft sig c k0 e0 ur (RANom co) eq = substCoLeft sig c k0 e0 ur co eq
substRCoArgLeft sig c k0 e0 ur (RARep r) eq = substRCoLeft sig c k0 e0 ur r eq
substRCoArgLeft _ _ _ _ _ (RAPhant _ _) Refl = Refl

-- | 'substRCoRight' on one 'RArg'.
substRCoArgRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (a :: RArg) ->
    rcoArgRight sig a :~: Just t ->
    rcoArgRight sig (substRArg c (cohEvidence k0 e0) a) :~: Just (substTy c (cohEvidence k0 e0) t)
substRCoArgRight sig c k0 e0 ur (RANom co) eq = substCoRight sig c k0 e0 ur co eq
substRCoArgRight sig c k0 e0 ur (RARep r) eq = substRCoRight sig c k0 e0 ur r eq
substRCoArgRight _ _ _ _ _ (RAPhant _ _) Refl = Refl

-- | 'substRCoArgLeft' on a list.
substRCoArgLefts ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (as :: List RArg) ->
    rcoArgLefts sig as :~: Just ts ->
    rcoArgLefts sig (substRArgs c (cohEvidence k0 e0) as) :~: Just (substTys c (cohEvidence k0 e0) ts)
substRCoArgLefts _ _ _ _ _ [] Refl = Refl
substRCoArgLefts sig c k0 e0 ur (a : as) eq = case consEndJust (rcoArgLeft sig a) (rcoArgLefts sig as) eq of
    IsJust2 _ _ -> case substRCoArgLeft sig c k0 e0 ur a Refl of
        Refl -> case substRCoArgLefts sig c k0 e0 ur as Refl of
            Refl -> case eq of
                Refl -> Refl

-- | 'substRCoArgRight' on a list.
substRCoArgRights ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (as :: List RArg) ->
    rcoArgRights sig as :~: Just ts ->
    rcoArgRights sig (substRArgs c (cohEvidence k0 e0) as) :~: Just (substTys c (cohEvidence k0 e0) ts)
substRCoArgRights _ _ _ _ _ [] Refl = Refl
substRCoArgRights sig c k0 e0 ur (a : as) eq = case consEndJust (rcoArgRight sig a) (rcoArgRights sig as) eq of
    IsJust2 _ _ -> case substRCoArgRight sig c k0 e0 ur a Refl of
        Refl -> case substRCoArgRights sig c k0 e0 ur as Refl of
            Refl -> case eq of
                Refl -> Refl

-- | Newtype representation case of 'substRCoRight'.
substNewRepDecl ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Ty) (m :: Maybe Decl) ->
    newRepDecl m ts :~: Just t ->
    newRepDecl m (substTys c (cohEvidence k0 e0) ts) :~: Just (substTy c (cohEvidence k0 e0) t)
substNewRepDecl _ _ _ _ _ Nothing eq = case eq of {}
substNewRepDecl _ _ _ _ _ (Just (MkDecl _ _)) eq = case eq of {}
substNewRepDecl _ _ _ _ _ (Just (MkFamilyDecl _ _ _)) eq = case eq of {}
substNewRepDecl c k0 e0 ur ts (Just (MkNewDecl _ rep)) Refl = case substRevTys c (cohEvidence k0 e0) ts of
    Refl -> case substParamsU c k0 e0 ur (revTys ts) rep of
        Refl -> Refl

-- | Left type-application case of the substitution lemmas.
substAppLArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    appLArg u :~: Just t ->
    appLArg (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substAppLArg _ _ _ (TApp _ _) Refl = Refl
substAppLArg _ _ _ (TVar _) eq = case eq of {}
substAppLArg _ _ _ TMatchability eq = case eq of {}
substAppLArg _ _ _ (TPrim _) eq = case eq of {}
substAppLArg _ _ _ (THidden _) eq = case eq of {}
substAppLArg _ _ _ (TFam _ _) eq = case eq of {}
substAppLArg _ _ _ (TExists _ _ _) eq = case eq of {}
substAppLArg _ _ _ (TArr _ _ _) eq = case eq of {}
substAppLArg _ _ _ (TAll _ _ _) eq = case eq of {}
substAppLArg _ _ _ (TPi _ _ _) eq = case eq of {}
substAppLArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substAppLArg _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substAppLArg _ _ _ (TCon _) eq = case eq of {}
substAppLArg _ _ _ (TCast _ _) eq = case eq of {}
substAppLArg _ _ _ (TCo _) eq = case eq of {}
substAppLArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
substAppLArg _ _ _ (TTm _) eq = case eq of {}

-- | Right type-application case of the substitution lemmas.
substAppRArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    appRArg u :~: Just t ->
    appRArg (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substAppRArg _ _ _ (TApp _ _) Refl = Refl
substAppRArg _ _ _ (TVar _) eq = case eq of {}
substAppRArg _ _ _ TMatchability eq = case eq of {}
substAppRArg _ _ _ (TPrim _) eq = case eq of {}
substAppRArg _ _ _ (THidden _) eq = case eq of {}
substAppRArg _ _ _ (TFam _ _) eq = case eq of {}
substAppRArg _ _ _ (TExists _ _ _) eq = case eq of {}
substAppRArg _ _ _ (TArr _ _ _) eq = case eq of {}
substAppRArg _ _ _ (TAll _ _ _) eq = case eq of {}
substAppRArg _ _ _ (TPi _ _ _) eq = case eq of {}
substAppRArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substAppRArg _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substAppRArg _ _ _ (TCon _) eq = case eq of {}
substAppRArg _ _ _ (TCast _ _) eq = case eq of {}
substAppRArg _ _ _ (TCo _) eq = case eq of {}
substAppRArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
substAppRArg _ _ _ (TTm _) eq = case eq of {}

-- | Domain case of the substitution lemmas.
substDomArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    domArg u :~: Just t ->
    domArg (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substDomArg _ _ _ (TArr _ _ _) Refl = Refl
substDomArg _ _ _ (TVar _) eq = case eq of {}
substDomArg _ _ _ TMatchability eq = case eq of {}
substDomArg _ _ _ (TPrim _) eq = case eq of {}
substDomArg _ _ _ (THidden _) eq = case eq of {}
substDomArg _ _ _ (TFam _ _) eq = case eq of {}
substDomArg _ _ _ (TExists _ _ _) eq = case eq of {}
substDomArg _ _ _ (TAll _ _ _) eq = case eq of {}
substDomArg _ _ _ (TPi _ _ _) Refl = Refl
substDomArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substDomArg _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substDomArg _ _ _ (TCon _) eq = case eq of {}
substDomArg _ _ _ (TApp _ _) eq = case eq of {}
substDomArg _ _ _ (TCast _ _) eq = case eq of {}
substDomArg _ _ _ (TCo _) eq = case eq of {}
substDomArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
substDomArg _ _ _ (TTm _) eq = case eq of {}

-- | Codomain case of the substitution lemmas.
substCodArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    codArg u :~: Just t ->
    codArg (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substCodArg _ _ _ (TArr _ _ _) Refl = Refl
substCodArg _ _ _ (TVar _) eq = case eq of {}
substCodArg _ _ _ TMatchability eq = case eq of {}
substCodArg _ _ _ (TPrim _) eq = case eq of {}
substCodArg _ _ _ (THidden _) eq = case eq of {}
substCodArg _ _ _ (TFam _ _) eq = case eq of {}
substCodArg _ _ _ (TExists _ _ _) eq = case eq of {}
substCodArg _ _ _ (TAll _ _ _) eq = case eq of {}
substCodArg _ _ _ (TPi _ _ _) eq = case eq of {}
substCodArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substCodArg _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substCodArg _ _ _ (TCon _) eq = case eq of {}
substCodArg _ _ _ (TApp _ _) eq = case eq of {}
substCodArg _ _ _ (TCast _ _) eq = case eq of {}
substCodArg _ _ _ (TCo _) eq = case eq of {}
substCodArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
substCodArg _ _ _ (TTm _) eq = case eq of {}

-- | Instantiation case of the substitution lemmas.
substInstArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (arg :: Ty) (u :: Ty) ->
    instArg arg u :~: Just t ->
    instArg (substTy c (cohEvidence k0 e0) arg) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstArg c k0 e0 ur arg (TAll _ _ b) Refl = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl arg) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect arg) of
        Refl -> case substUnreflect c k0 e0 arg ur of
            Refl -> Refl
substInstArg _ _ _ _ _ (TVar _) eq = case eq of {}
substInstArg _ _ _ _ _ TMatchability eq = case eq of {}
substInstArg _ _ _ _ _ (TPrim _) eq = case eq of {}
substInstArg _ _ _ _ _ (THidden _) eq = case eq of {}
substInstArg _ _ _ _ _ (TFam _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TExists _ _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TArr _ _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TPi _ _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TCon _) eq = case eq of {}
substInstArg _ _ _ _ _ (TApp _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TCast _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TCo _) eq = case eq of {}
substInstArg _ _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TTm _) eq = case eq of {}

-- | Retained function instantiation case of the substitution lemmas.
substInstRetArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (arg :: Ty) (u :: Ty) ->
    instRArg arg u :~: Just t ->
    instRArg (substTy c (cohEvidence k0 e0) arg) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstRetArg c k0 e0 ur arg (TPi _ _ b) Refl = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl arg) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect arg) of
        Refl -> case substUnreflect c k0 e0 arg ur of
            Refl -> Refl
substInstRetArg _ _ _ _ _ (TVar _) eq = case eq of {}
substInstRetArg _ _ _ _ _ TMatchability eq = case eq of {}
substInstRetArg _ _ _ _ _ (TPrim _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (THidden _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TFam _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TExists _ _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TArr _ _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TAll _ _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TCon _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TApp _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TCast _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TCo _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substInstRetArg _ _ _ _ _ (TTm _) eq = case eq of {}

-- | Dependent function domain case of the substitution lemmas.
substPiDomArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    piDomArg u :~: Just t ->
    piDomArg (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substPiDomArg _ _ _ (TPi _ _ _) Refl = Refl
substPiDomArg _ _ _ (TVar _) eq = case eq of {}
substPiDomArg _ _ _ TMatchability eq = case eq of {}
substPiDomArg _ _ _ (TPrim _) eq = case eq of {}
substPiDomArg _ _ _ (THidden _) eq = case eq of {}
substPiDomArg _ _ _ (TFam _ _) eq = case eq of {}
substPiDomArg _ _ _ (TExists _ _ _) eq = case eq of {}
substPiDomArg _ _ _ (TArr _ _ _) eq = case eq of {}
substPiDomArg _ _ _ (TAll _ _ _) eq = case eq of {}
substPiDomArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substPiDomArg _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substPiDomArg _ _ _ (TCon _) eq = case eq of {}
substPiDomArg _ _ _ (TApp _ _) eq = case eq of {}
substPiDomArg _ _ _ (TCast _ _) eq = case eq of {}
substPiDomArg _ _ _ (TCo _) eq = case eq of {}
substPiDomArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
substPiDomArg _ _ _ (TTm _) eq = case eq of {}

-- | Left dependent instantiation case of the substitution lemmas.
substInstRLeftArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (r :: RCo) (e :: Expr) (u :: Ty) ->
    instRLeftArg r e u :~: Just t ->
    instRLeftArg (substRCo c (cohEvidence k0 e0) r) (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstRLeftArg c k0 e0 r e (TPi _ _ b) Refl =
    case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b of
        Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (ECastR e (RCoSym (RCoPiDom r))) of
            Refl -> Refl
substInstRLeftArg _ _ _ _ _ (TVar _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ TMatchability eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TPrim _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (THidden _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TFam _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TExists _ _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TArr _ _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TAll _ _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TCon _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TApp _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TCast _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TCo _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TTm _) eq = case eq of {}

-- | Right dependent instantiation case of the substitution lemmas.
substInstRRightArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e :: Expr) (u :: Ty) ->
    instRRightArg e u :~: Just t ->
    instRRightArg (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstRRightArg c k0 e0 e (TPi _ _ b) Refl = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl e) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e of
        Refl -> Refl
substInstRRightArg _ _ _ _ (TVar _) eq = case eq of {}
substInstRRightArg _ _ _ _ TMatchability eq = case eq of {}
substInstRRightArg _ _ _ _ (TPrim _) eq = case eq of {}
substInstRRightArg _ _ _ _ (THidden _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TFam _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TExists _ _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TArr _ _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TAll _ _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TCon _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TApp _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TCast _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TCo _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TTm _) eq = case eq of {}

-- | Subst distributes over instantiation of either function form.
substFunInstArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (e :: Expr) (u :: Ty) ->
    funInstArg e u :~: Just t ->
    funInstArg (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substFunInstArg c k0 e0 e (TPi _ _ b) Refl = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl e) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e of
        Refl -> Refl
substFunInstArg _ _ _ _ (TVar _) eq = case eq of {}
substFunInstArg _ _ _ _ TMatchability eq = case eq of {}
substFunInstArg _ _ _ _ (TPrim _) eq = case eq of {}
substFunInstArg _ _ _ _ (THidden _) eq = case eq of {}
substFunInstArg _ _ _ _ (TFam _ _) eq = case eq of {}
substFunInstArg _ _ _ _ (TExists _ _ _) eq = case eq of {}
substFunInstArg c k0 e0 e (TArr _ _ b) Refl = case substShiftTy Zero (termRepl e) b of
    Refl -> case substShiftTy Zero (termRepl (substE c (cohEvidence k0 e0) e)) (substTy c (cohEvidence k0 e0) b) of
        Refl -> Refl
substFunInstArg _ _ _ _ (TAll _ _ _) eq = case eq of {}
substFunInstArg _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substFunInstArg _ _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substFunInstArg _ _ _ _ (TCon _) eq = case eq of {}
substFunInstArg _ _ _ _ (TApp _ _) eq = case eq of {}
substFunInstArg _ _ _ _ (TCast _ _) eq = case eq of {}
substFunInstArg _ _ _ _ (TCo _) eq = case eq of {}
substFunInstArg _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substFunInstArg _ _ _ _ (TTm _) eq = case eq of {}

-- | Left coercion instantiation case of the substitution lemmas.
substCoInstLeftArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (r :: RCo) (co :: Co) (u :: Ty) ->
    coInstLeftArg r co u :~: Just t ->
    coInstLeftArg (substRCo c (cohEvidence k0 e0) r) (substCo c (cohEvidence k0 e0) co) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substCoInstLeftArg c k0 e0 r co (TCoArr _ _ b) Refl =
    case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b of
        Refl -> Refl
substCoInstLeftArg _ _ _ _ _ (TVar _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ TMatchability eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TPrim _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (THidden _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TFam _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TExists _ _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TArr _ _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TAll _ _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TPi _ _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TCon _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TApp _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TCast _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TCo _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TTm _) eq = case eq of {}

substRCoInstLeftArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (r :: RCo) (co :: RCo) (u :: Ty) ->
    rcoInstLeftArg r co u :~: Just t ->
    rcoInstLeftArg (substRCo c (cohEvidence k0 e0) r) (substRCo c (cohEvidence k0 e0) co) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substRCoInstLeftArg c k0 e0 r co (TCoArrR _ _ b) Refl =
    case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))) b of
        Refl -> Refl
substRCoInstLeftArg _ _ _ _ _ (TVar _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ TMatchability eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TPrim _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TExists _ _ _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TArr _ _ _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TAll _ _ _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TPi _ _ _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TCon _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TApp _ _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TCast _ _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TCo _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substRCoInstLeftArg _ _ _ _ _ (TTm _) eq = case eq of {}

-- | Right coercion instantiation case of the substitution lemmas.
substCoInstRightArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (co :: Co) (u :: Ty) ->
    coInstRightArg co u :~: Just t ->
    coInstRightArg (substCo c (cohEvidence k0 e0) co) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substCoInstRightArg c k0 e0 co (TCoArr _ _ b) Refl = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b of
    Refl -> Refl
substCoInstRightArg _ _ _ _ (TVar _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ TMatchability eq = case eq of {}
substCoInstRightArg _ _ _ _ (TPrim _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (THidden _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TFam _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TExists _ _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TArr _ _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TAll _ _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TPi _ _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TCon _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TApp _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TCast _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TCo _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TTm _) eq = case eq of {}

substRCoInstRightArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (co :: RCo) (u :: Ty) ->
    rcoInstRightArg co u :~: Just t ->
    rcoInstRightArg (substRCo c (cohEvidence k0 e0) co) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substRCoInstRightArg c k0 e0 co (TCoArrR _ _ b) Refl = case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl co) b of
    Refl -> Refl
substRCoInstRightArg _ _ _ _ (TVar _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ TMatchability eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TPrim _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TExists _ _ _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TArr _ _ _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TAll _ _ _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TPi _ _ _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TCon _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TApp _ _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TCast _ _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TCo _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TPro _ _ _ _) eq = case eq of {}
substRCoInstRightArg _ _ _ _ (TTm _) eq = case eq of {}

-- | Left coercion-arrow endpoint case of the substitution lemmas.
substCoArrArgL ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    coArrArgL u :~: Just t ->
    coArrArgL (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substCoArrArgL _ _ _ (TCoArr _ _ _) Refl = Refl
substCoArrArgL _ _ _ (TVar _) eq = case eq of {}
substCoArrArgL _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substCoArrArgL _ _ _ TMatchability eq = case eq of {}
substCoArrArgL _ _ _ (TPrim _) eq = case eq of {}
substCoArrArgL _ _ _ (THidden _) eq = case eq of {}
substCoArrArgL _ _ _ (TFam _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TExists _ _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TArr _ _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TAll _ _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TPi _ _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TCon _) eq = case eq of {}
substCoArrArgL _ _ _ (TApp _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TCast _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TCo _) eq = case eq of {}
substCoArrArgL _ _ _ (TPro _ _ _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TTm _) eq = case eq of {}

substRCoArrArgL ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    rcoArrArgL u :~: Just t ->
    rcoArrArgL (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substRCoArrArgL _ _ _ (TCoArrR _ _ _) Refl = Refl
substRCoArrArgL _ _ _ (TVar _) eq = case eq of {}
substRCoArrArgL _ _ _ (TCoArr _ _ _) eq = case eq of {}
substRCoArrArgL _ _ _ TMatchability eq = case eq of {}
substRCoArrArgL _ _ _ (TPrim _) eq = case eq of {}
substRCoArrArgL _ _ _ (TExists _ _ _) eq = case eq of {}
substRCoArrArgL _ _ _ (TArr _ _ _) eq = case eq of {}
substRCoArrArgL _ _ _ (TAll _ _ _) eq = case eq of {}
substRCoArrArgL _ _ _ (TPi _ _ _) eq = case eq of {}
substRCoArrArgL _ _ _ (TCon _) eq = case eq of {}
substRCoArrArgL _ _ _ (TApp _ _) eq = case eq of {}
substRCoArrArgL _ _ _ (TCast _ _) eq = case eq of {}
substRCoArrArgL _ _ _ (TCo _) eq = case eq of {}
substRCoArrArgL _ _ _ (TPro _ _ _ _) eq = case eq of {}
substRCoArrArgL _ _ _ (TTm _) eq = case eq of {}

-- | Right coercion-arrow endpoint case of the substitution lemmas.
substCoArrArgR ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    coArrArgR u :~: Just t ->
    coArrArgR (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substCoArrArgR _ _ _ (TCoArr _ _ _) Refl = Refl
substCoArrArgR _ _ _ (TVar _) eq = case eq of {}
substCoArrArgR _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substCoArrArgR _ _ _ TMatchability eq = case eq of {}
substCoArrArgR _ _ _ (TPrim _) eq = case eq of {}
substCoArrArgR _ _ _ (THidden _) eq = case eq of {}
substCoArrArgR _ _ _ (TFam _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TExists _ _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TArr _ _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TAll _ _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TPi _ _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TCon _) eq = case eq of {}
substCoArrArgR _ _ _ (TApp _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TCast _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TCo _) eq = case eq of {}
substCoArrArgR _ _ _ (TPro _ _ _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TTm _) eq = case eq of {}

substRCoArrArgR ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    rcoArrArgR u :~: Just t ->
    rcoArrArgR (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substRCoArrArgR _ _ _ (TCoArrR _ _ _) Refl = Refl
substRCoArrArgR _ _ _ (TVar _) eq = case eq of {}
substRCoArrArgR _ _ _ (TCoArr _ _ _) eq = case eq of {}
substRCoArrArgR _ _ _ TMatchability eq = case eq of {}
substRCoArrArgR _ _ _ (TPrim _) eq = case eq of {}
substRCoArrArgR _ _ _ (TExists _ _ _) eq = case eq of {}
substRCoArrArgR _ _ _ (TArr _ _ _) eq = case eq of {}
substRCoArrArgR _ _ _ (TAll _ _ _) eq = case eq of {}
substRCoArrArgR _ _ _ (TPi _ _ _) eq = case eq of {}
substRCoArrArgR _ _ _ (TCon _) eq = case eq of {}
substRCoArrArgR _ _ _ (TApp _ _) eq = case eq of {}
substRCoArrArgR _ _ _ (TCast _ _) eq = case eq of {}
substRCoArrArgR _ _ _ (TCo _) eq = case eq of {}
substRCoArrArgR _ _ _ (TPro _ _ _ _) eq = case eq of {}
substRCoArrArgR _ _ _ (TTm _) eq = case eq of {}

-- | Universal 'KTy' domain endpoint case of the substitution lemmas.
substAllDomArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (u :: Ty) ->
    allDomArg u :~: Just t ->
    allDomArg (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substAllDomArg _ _ _ (TAll _ (KTy _) _) Refl = Refl
substAllDomArg _ _ _ (TAll _ KType _) eq = case eq of {}
substAllDomArg _ _ _ (TAll _ (KUnboxed _) _) eq = case eq of {}
substAllDomArg _ _ _ (TAll _ (KFun _ _ _) _) eq = case eq of {}
substAllDomArg _ _ _ (TVar _) eq = case eq of {}
substAllDomArg _ _ _ TMatchability eq = case eq of {}
substAllDomArg _ _ _ (TPrim _) eq = case eq of {}
substAllDomArg _ _ _ (THidden _) eq = case eq of {}
substAllDomArg _ _ _ (TFam _ _) eq = case eq of {}
substAllDomArg _ _ _ (TExists _ _ _) eq = case eq of {}
substAllDomArg _ _ _ (TArr _ _ _) eq = case eq of {}
substAllDomArg _ _ _ (TPi _ _ _) eq = case eq of {}
substAllDomArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substAllDomArg _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substAllDomArg _ _ _ (TCon _) eq = case eq of {}
substAllDomArg _ _ _ (TApp _ _) eq = case eq of {}
substAllDomArg _ _ _ (TCast _ _) eq = case eq of {}
substAllDomArg _ _ _ (TCo _) eq = case eq of {}
substAllDomArg _ _ _ (TPro _ _ _ _) eq = case eq of {}
substAllDomArg _ _ _ (TTm _) eq = case eq of {}

-- | 'substCoLeft' on each coercion of a list.
substCoLefts ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (kos :: List Co) ->
    coLefts sig kos :~: Just ts ->
    coLefts sig (substCos c (cohEvidence k0 e0) kos) :~: Just (substTys c (cohEvidence k0 e0) ts)
substCoLefts _ _ _ _ _ [] Refl = Refl
substCoLefts sig c k0 e0 ur (co : kos) eq = case consEndJust (coLeft sig co) (coLefts sig kos) eq of
    IsJust2 _ _ -> case substCoLeft sig c k0 e0 ur co Refl of
        Refl -> case substCoLefts sig c k0 e0 ur kos Refl of
            Refl -> case eq of
                Refl -> Refl

-- | 'substCoRight' on each coercion of a list.
substCoRights ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (kos :: List Co) ->
    coRights sig kos :~: Just ts ->
    coRights sig (substCos c (cohEvidence k0 e0) kos) :~: Just (substTys c (cohEvidence k0 e0) ts)
substCoRights _ _ _ _ _ [] Refl = Refl
substCoRights sig c k0 e0 ur (co : kos) eq = case consEndJust (coRight sig co) (coRights sig kos) eq of
    IsJust2 _ _ -> case substCoRight sig c k0 e0 ur co Refl of
        Refl -> case substCoRights sig c k0 e0 ur kos Refl of
            Refl -> case eq of
                Refl -> Refl

-- | Helper for 'substNthArg' on a constructor spine.
substNthConSpine ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Nat) (u :: Ty) (sp :: ConSpine) ->
    tConSpine u :~: sp ->
    nthConSpine k sp :~: Just t ->
    nthConSpine k (tConSpine (substTy c (cohEvidence k0 e0) u)) :~: Just (substTy c (cohEvidence k0 e0) t)
substNthConSpine _ _ _ _ _ NoConSpine _ eq = case eq of {}
substNthConSpine _ _ _ _ _ IsCastSpine _ eq = case eq of {}
substNthConSpine c k0 e0 k u (IsConSpine _ us) eqSp eq = case substTConSpine c (cohEvidence k0 e0) u eqSp of
    Refl -> substNthMay c (cohEvidence k0 e0) us k eq

-- | The decomposition case of the substitution lemmas.
substNthArg ::
    forall t.
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (k :: Nat) (u :: Ty) ->
    nthArg k u :~: Just t ->
    nthArg k (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substNthArg c k0 e0 k (TPro _ _ _ fs) eq = substNthMay c (cohEvidence k0 e0) fs k eq
substNthArg c k0 e0 k (TCon d) eq = substNthConSpine c k0 e0 k (TCon d) (tConSpine (TCon d)) Refl eq
substNthArg c k0 e0 k (TApp f a) eq = substNthConSpine c k0 e0 k (TApp f a) (tConSpine (TApp f a)) Refl eq
substNthArg _ _ _ _ (TVar _) eq = case eq of {}
substNthArg _ _ _ _ TMatchability eq = case eq of {}
substNthArg _ _ _ _ (TPrim _) eq = case eq of {}
substNthArg _ _ _ _ (THidden _) eq = case eq of {}
substNthArg _ _ _ _ (TFam _ _) eq = case eq of {}
substNthArg _ _ _ _ (TExists _ _ _) eq = case eq of {}
substNthArg _ _ _ _ (TArr _ _ _) eq = case eq of {}
substNthArg _ _ _ _ (TAll _ _ _) eq = case eq of {}
substNthArg _ _ _ _ (TPi _ _ _) eq = case eq of {}
substNthArg _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substNthArg _ _ _ _ (TCoArrR _ _ _) eq = case eq of {}
substNthArg _ _ _ _ (TCast _ _) eq = case eq of {}
substNthArg _ _ _ _ (TCo _) eq = case eq of {}
substNthArg _ _ _ _ (TTm _) eq = case eq of {}

-- | A coherent substitution moves into 'instSlotOf'.
substInstSlotOf ::
    forall t.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (k :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotOf sig d j k env xs kos es :~: Just t ->
    instSlotOf sig d j k (substTys c (cohEvidence k0 e0) env) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotOf [] _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotOf (MkDecl _ cs : _) Zero j k c k0 e0 ur env xs kos es eq = substInstSlotCons cs j k c k0 e0 ur env xs kos es eq
substInstSlotOf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotOf (MkFamilyDecl _ _ _ : _) Zero _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotOf (_ : sig) (Succ d) j k c k0 e0 ur env xs kos es eq = substInstSlotOf sig d j k c k0 e0 ur env xs kos es eq

-- | See 'substInstSlotOf'.
substInstSlotCons ::
    forall t.
    foreach (cs :: List Con) (j :: Nat) (k :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotCons cs j k env xs kos es :~: Just t ->
    instSlotCons cs j k (substTys c (cohEvidence k0 e0) env) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotCons [] _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotCons (MkCon slots : _) Zero k c k0 e0 ur env xs kos es eq = substInstSlotAt c k0 e0 ur slots k env xs kos es eq
substInstSlotCons (MkCon _ : cs) (Succ j) k c k0 e0 ur env xs kos es eq = substInstSlotCons cs j k c k0 e0 ur env xs kos es eq

-- | A coherent substitution moves into 'instSlotROf'.
substInstSlotROf ::
    forall t.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (k :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (env :: List Ty) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotROf sig d j k env co xs kos es :~: Just t ->
    instSlotROf sig d j k (substTys c (cohEvidence k0 e0) env) (substCo c (cohEvidence k0 e0) co) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
        :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotROf [] _ _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotROf (MkDecl _ cs : _) Zero j k c k0 e0 ur env co xs kos es eq = substInstSlotRCons cs Zero j k c k0 e0 ur env co xs kos es eq
substInstSlotROf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotROf (MkFamilyDecl _ _ _ : _) Zero _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotROf (_ : sig) (Succ d) j k c k0 e0 ur env co xs kos es eq = substInstSlotROf sig d j k c k0 e0 ur env co xs kos es eq

-- | See 'substInstSlotROf'.
substInstSlotRCons ::
    forall t.
    foreach (cs :: List Con) (j :: Nat) (i :: Nat) (k :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (env :: List Ty) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotRCons cs j i k env co xs kos es :~: Just t ->
    instSlotRCons cs j i k (substTys c (cohEvidence k0 e0) env) (substCo c (cohEvidence k0 e0) co) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
        :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotRCons [] _ _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotRCons (MkCon slots : _) j Zero k c k0 e0 ur env co xs kos es eq =
    case substPushXsOrd c k0 e0 ur (slotOrder slots) j co xs Zero xs kos es of
        Refl -> case substPushKosOrd c (cohEvidence k0 e0) (slotOrder slots) j co xs Zero kos es kos es of
            Refl -> case substPushEsOrd c (cohEvidence k0 e0) (slotOrder slots) j co xs Zero kos es kos es of
                Refl ->
                    substInstSlotAt
                        c
                        k0
                        e0
                        ur
                        slots
                        k
                        env
                        (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
                        (pushKosOrd (slotOrder slots) j co xs Zero kos es kos es)
                        (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
                        eq
substInstSlotRCons (MkCon _ : cs) j (Succ i) k c k0 e0 ur env co xs kos es eq = substInstSlotRCons cs (Succ j) i k c k0 e0 ur env co xs kos es eq

-- | Helper for 'substFieldArg' on a constructor spine.
substFieldSpine ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (u :: Ty) (sp :: ConSpine) ->
    tConSpine u :~: sp ->
    fieldSpine sig j k xs kos es sp :~: Just t ->
    fieldSpine sig j k (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (tConSpine (substTy c (cohEvidence k0 e0) u)) :~: Just (substTy c (cohEvidence k0 e0) t)
substFieldSpine _ _ _ _ _ _ _ _ _ _ _ NoConSpine _ eq = case eq of {}
substFieldSpine _ _ _ _ _ _ _ _ _ _ _ IsCastSpine _ eq = case eq of {}
substFieldSpine sig j k xs kos es c k0 e0 ur u (IsConSpine d ts) eqSp eq = case substTConSpine c (cohEvidence k0 e0) u eqSp of
    Refl -> case substRevTys c (cohEvidence k0 e0) ts of
        Refl -> substInstSlotOf sig d j k c k0 e0 ur (revTys ts) xs kos es eq

-- | The field case of the substitution lemmas.
substFieldArg ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (u :: Ty) ->
    fieldArg sig j k xs kos es u :~: Just t ->
    fieldArg sig j k (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substFieldArg sig j k xs kos es c k0 e0 ur u eq = substFieldSpine sig j k xs kos es c k0 e0 ur u (tConSpine u) Refl eq

-- | Helper for 'substFieldArgR' on a constructor spine.
substFieldSpineR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (u :: Ty) (sp :: ConSpine) ->
    tConSpine u :~: sp ->
    fieldSpineR sig j k co xs kos es sp :~: Just t ->
    fieldSpineR sig j k (substCo c (cohEvidence k0 e0) co) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (tConSpine (substTy c (cohEvidence k0 e0) u)) :~: Just (substTy c (cohEvidence k0 e0) t)
substFieldSpineR _ _ _ _ _ _ _ _ _ _ _ _ NoConSpine _ eq = case eq of {}
substFieldSpineR _ _ _ _ _ _ _ _ _ _ _ _ IsCastSpine _ eq = case eq of {}
substFieldSpineR sig j k co xs kos es c k0 e0 ur u (IsConSpine d ts) eqSp eq = case substTConSpine c (cohEvidence k0 e0) u eqSp of
    Refl -> case substRevTys c (cohEvidence k0 e0) ts of
        Refl -> substInstSlotROf sig d j k c k0 e0 ur (revTys ts) co xs kos es eq

-- | The right field case of the substitution lemmas.
substFieldArgR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (u :: Ty) ->
    fieldArgR sig j k co xs kos es u :~: Just t ->
    fieldArgR sig j k (substCo c (cohEvidence k0 e0) co) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substFieldArgR sig j k co xs kos es c k0 e0 ur u eq = substFieldSpineR sig j k co xs kos es c k0 e0 ur u (tConSpine u) Refl eq

-- | A coherent substitution moves into 'instSlotRROf'.
substInstSlotRROf ::
    forall t.
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (k :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (env :: List Ty) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotRROf sig d j k env rco xs kos es :~: Just t ->
    instSlotRROf sig d j k (substTys c (cohEvidence k0 e0) env) (substRCo c (cohEvidence k0 e0) rco) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
        :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotRROf [] _ _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotRROf (MkDecl _ cs : _) Zero j k c k0 e0 ur env rco xs kos es eq = substInstSlotRRCons cs Zero j k c k0 e0 ur env rco xs kos es eq
substInstSlotRROf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotRROf (MkFamilyDecl _ _ _ : _) Zero _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotRROf (_ : sig) (Succ d) j k c k0 e0 ur env rco xs kos es eq = substInstSlotRROf sig d j k c k0 e0 ur env rco xs kos es eq

-- | See 'substInstSlotRROf'.
substInstSlotRRCons ::
    forall t.
    foreach (cs :: List Con) (j :: Nat) (i :: Nat) (k :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (env :: List Ty) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    instSlotRRCons cs j i k env rco xs kos es :~: Just t ->
    instSlotRRCons cs j i k (substTys c (cohEvidence k0 e0) env) (substRCo c (cohEvidence k0 e0) rco) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es)
        :~: Just (substTy c (cohEvidence k0 e0) t)
substInstSlotRRCons [] _ _ _ _ _ _ _ _ _ _ _ _ eq = case eq of {}
substInstSlotRRCons (MkCon slots : _) j Zero k c k0 e0 ur env rco xs kos es eq =
    case substPushXsOrdR c k0 e0 ur (slotOrder slots) j rco xs Zero xs kos es of
        Refl -> case substPushKosOrdR c (cohEvidence k0 e0) (slotOrder slots) j rco xs Zero kos es kos es of
            Refl -> case substPushEsOrdR c (cohEvidence k0 e0) (slotOrder slots) j rco xs Zero kos es kos es of
                Refl ->
                    substInstSlotAt
                        c
                        k0
                        e0
                        ur
                        slots
                        k
                        env
                        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                        (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                        eq
substInstSlotRRCons (MkCon _ : cs) j (Succ i) k c k0 e0 ur env rco xs kos es eq = substInstSlotRRCons cs (Succ j) i k c k0 e0 ur env rco xs kos es eq

-- | Helper for 'substFieldArgRR' on a constructor spine.
substFieldSpineRR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (u :: Ty) (sp :: ConSpine) ->
    tConSpine u :~: sp ->
    fieldSpineRR sig j k rco xs kos es sp :~: Just t ->
    fieldSpineRR sig j k (substRCo c (cohEvidence k0 e0) rco) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (tConSpine (substTy c (cohEvidence k0 e0) u)) :~: Just (substTy c (cohEvidence k0 e0) t)
substFieldSpineRR _ _ _ _ _ _ _ _ _ _ _ _ NoConSpine _ eq = case eq of {}
substFieldSpineRR _ _ _ _ _ _ _ _ _ _ _ _ IsCastSpine _ eq = case eq of {}
substFieldSpineRR sig j k rco xs kos es c k0 e0 ur u (IsConSpine d ts) eqSp eq = case substTConSpine c (cohEvidence k0 e0) u eqSp of
    Refl -> case substRevTys c (cohEvidence k0 e0) ts of
        Refl -> substInstSlotRROf sig d j k c k0 e0 ur (revTys ts) rco xs kos es eq

-- | The representational right field case of the substitution lemmas.
substFieldArgRR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (u :: Ty) ->
    fieldArgRR sig j k rco xs kos es u :~: Just t ->
    fieldArgRR sig j k (substRCo c (cohEvidence k0 e0) rco) (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (substTy c (cohEvidence k0 e0) u) :~: Just (substTy c (cohEvidence k0 e0) t)
substFieldArgRR sig j k rco xs kos es c k0 e0 ur u eq = substFieldSpineRR sig j k rco xs kos es c k0 e0 ur u (tConSpine u) Refl eq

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

-- | Shift preserves the first strict field reduction in source order.
fieldShift ::
    foreach (sig :: Sig) (c :: Nat) (xs :: List Expr) ->
    FieldStep ELit (PrimFieldReduction sig) ord xs ys ->
    FieldStep ELit (PrimFieldReduction sig) ord (shiftEs c xs) (shiftEs c ys)
fieldShift sig c (e : _) (FieldHere (FieldReduces st)) = FieldHere (FieldReduces (stepShift sig c e st))
fieldShift sig c (ECastR (ELit _) _ : _) (FieldHere FieldDropsCast) = FieldHere FieldDropsCast
fieldShift sig c (ELit _ : xs) (FieldPastPrim st) = FieldPastPrim (fieldShift sig c xs st)
fieldShift sig c (_ : xs) (FieldPastLazy t st) = FieldPastLazy t (fieldShift sig c xs st)
fieldShift sig c xs (FieldPastErased t st) = FieldPastErased t (fieldShift sig c xs st)

-- | Subst preserves the literals in all demanded fields.
readySubst :: foreach (c :: Nat) (s :: Repl) (xs :: List Expr) -> FieldsReady ELit ord xs -> FieldsReady ELit ord (substEs c s xs)
readySubst c s _ ReadyEnd = ReadyEnd
readySubst c s xs (ReadyErased t ok) = ReadyErased t (readySubst c s xs ok)
readySubst c s (_ : xs) (ReadyLazy t ok) = ReadyLazy t (readySubst c s xs ok)
readySubst c s (ELit _ : xs) (ReadyPrim ok) = ReadyPrim (readySubst c s xs ok)

-- | Subst preserves the first strict field reduction in source order.
fieldSubst ::
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (xs :: List Expr) ->
    FieldStep ELit (PrimFieldReduction sig) ord xs ys ->
    FieldStep ELit (PrimFieldReduction sig) ord (substEs c (cohEvidence k0 e0) xs) (substEs c (cohEvidence k0 e0) ys)
fieldSubst sig c k0 e0 ur (e : _) (FieldHere (FieldReduces st)) = FieldHere (FieldReduces (stepSubst sig c k0 e0 ur e st))
fieldSubst sig c k0 e0 ur (ECastR (ELit _) _ : _) (FieldHere FieldDropsCast) = FieldHere FieldDropsCast
fieldSubst sig c k0 e0 ur (ELit _ : xs) (FieldPastPrim st) = FieldPastPrim (fieldSubst sig c k0 e0 ur xs st)
fieldSubst sig c k0 e0 ur (_ : xs) (FieldPastLazy t st) = FieldPastLazy t (fieldSubst sig c k0 e0 ur xs st)
fieldSubst sig c k0 e0 ur xs (FieldPastErased t st) = FieldPastErased t (fieldSubst sig c k0 e0 ur xs st)

-- | A shift keeps a value.
valueShift ::
    foreach (sig :: Sig) (c :: Nat) (v :: Expr) ->
    Value sig v ->
    Value sig (shiftE c v)
valueShift sig c v val = case val of
    VMatch -> VMatch
    VLam -> VLam
    VLamR -> VLamR
    VTLam -> VTLam
    VCoLam -> VCoLam
    VCoLamR -> VCoLamR
    VCon ready -> case v of ECon _ _ _ _ _ _ es -> VCon (readyShift c es ready)
    VLit -> VLit
    VPack vp -> case v of
        EPack _ _ payload -> VPack (valueShift sig c payload vp)
    VCastR crv -> case v of
        ECastR body rco -> VCastR (castRValShift sig c body rco crv)

-- | A shift keeps a representational-cast value.
castRValShift ::
    foreach (sig :: Sig) (c :: Nat) (v :: Expr) (rco :: RCo) ->
    CastRValue sig v rco ->
    CastRValue sig (shiftE c v) (shiftRCo c rco)
castRValShift _ _ _ _ CRVMatch = CRVMatch
castRValShift _ _ _ _ CRVLit = CRVLit
castRValShift _ c _ _ (CRVLam lv) = CRVLam (lamShift c lv)
castRValShift sig c v _ (CRVPack vp) = case v of
    EPack _ _ payload -> CRVPack (valueShift sig c payload vp)
castRValShift sig c (ECon _ _ _ _ _ _ es) rco (CRVNew ready neq eq) = case conEndOfJust (rcoRight sig rco) eq of
    IsJust u -> case shiftRCoRight sig c rco Refl of
        Refl -> case shiftTConSpine c u eq of
            Refl -> CRVNew (readyShift c es ready) neq Refl
castRValShift sig c (ECon _ _ _ _ _ _ es) rco (CRVCast ready eq) = case conEndOfJustCast (rcoRight sig rco) eq of
    IsJust u -> case shiftRCoRight sig c rco Refl of
        Refl -> case shiftTConSpineCast c u eq of
            Refl -> CRVCast (readyShift c es ready) Refl

-- | A coherent substitution keeps a value.
valueSubst ::
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (v :: Expr) ->
    Value sig v ->
    Value sig (substE c (cohEvidence k0 e0) v)
valueSubst sig c k0 e0 ur v val = case val of
    VMatch -> VMatch
    VLam -> VLam
    VLamR -> VLamR
    VTLam -> VTLam
    VCoLam -> VCoLam
    VCoLamR -> VCoLamR
    VCon ready -> case v of ECon _ _ _ _ _ _ es -> VCon (readySubst c (cohEvidence k0 e0) es ready)
    VLit -> VLit
    VPack vp -> case v of
        EPack _ _ payload -> VPack (valueSubst sig c k0 e0 ur payload vp)
    VCastR crv -> case v of
        ECastR body rco -> VCastR (castRValSubst sig c k0 e0 ur body rco crv)

-- | A coherent substitution keeps a representational-cast value.
castRValSubst ::
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (v :: Expr) (rco :: RCo) ->
    CastRValue sig v rco ->
    CastRValue sig (substE c (cohEvidence k0 e0) v) (substRCo c (cohEvidence k0 e0) rco)
castRValSubst _ _ _ _ _ _ _ CRVMatch = CRVMatch
castRValSubst _ _ _ _ _ _ _ CRVLit = CRVLit
castRValSubst _ c k0 e0 _ _ _ (CRVLam lv) = CRVLam (lamSubst c (cohEvidence k0 e0) lv)
castRValSubst sig c k0 e0 ur v _ (CRVPack vp) = case v of
    EPack _ _ payload -> CRVPack (valueSubst sig c k0 e0 ur payload vp)
castRValSubst sig c k0 e0 ur (ECon _ _ _ _ _ _ es) rco (CRVNew ready neq eq) = case conEndOfJust (rcoRight sig rco) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
        Refl -> case substTConSpine c (cohEvidence k0 e0) u eq of
            Refl -> CRVNew (readySubst c (cohEvidence k0 e0) es ready) neq Refl
castRValSubst sig c k0 e0 ur (ECon _ _ _ _ _ _ es) rco (CRVCast ready eq) = case conEndOfJustCast (rcoRight sig rco) eq of
    IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
        Refl -> case substTConSpineCast c (cohEvidence k0 e0) u eq of
            Refl -> CRVCast (readySubst c (cohEvidence k0 e0) es ready) Refl

-- | A shift keeps a step.
stepShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) ->
    Step sig e e' ->
    Step sig (shiftE c e) (shiftE c e')
stepShift sig c e st = case st of
    SConField st -> case e of ECon _ _ _ _ _ _ es -> SConField (fieldShift sig c es st)
    SBeta -> case e of
        EApp (ELam _ b) a -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) a of
                Refl -> SBeta
    SBetaR -> case e of
        EApp (ELamR vis _ b) a -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) a of
                Refl -> SBetaR
    STBeta -> case e of
        ETApp (ETLam _ b) t -> case shiftInstE Zero c LEZero (typeRepl t) b of
            Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t) of
                Refl -> case shiftUnreflect c t of
                    Refl -> STBeta
    SCoBeta -> case e of
        ECoApp (ECoLam _ _ b) co -> case shiftInstE Zero c LEZero (coerRepl co) b of
            Refl -> SCoBeta
    SCoBetaR -> case e of
        ECoAppR (ECoLamR _ _ b) co -> case shiftInstE Zero c LEZero (repRepl co) b of
            Refl -> SCoBetaR
    SAppL st' -> case e of
        EApp f _ -> SAppL (stepShift sig c f st')
    STAppL st' -> case e of
        ETApp e0 _ -> STAppL (stepShift sig c e0 st')
    SCoAppL st' -> case e of
        ECoApp f _ -> SCoAppL (stepShift sig c f st')
    SCoAppLR st' -> case e of
        ECoAppR f _ -> SCoAppLR (stepShift sig c f st')
    SObservedScrut st -> case e of EObservedCase _ _ q _ _ -> SObservedScrut (stepShift sig c q st)
    SObservedFieldScrut st -> case e of EObservedField _ q _ -> SObservedFieldScrut (stepShift sig c q st)
    SObservedPack v -> case e of
        EObservedCase schema orig cur@(EPack _ w field) _ arms -> case shiftObservedArms c w (EObservedField schema orig cur) arms of
            Refl -> SObservedPack (valueShift sig c field v)
    SObservedFieldPack v -> case e of EObservedField _ (EPack _ _ field) _ -> SObservedFieldPack (valueShift sig c field v)
    SObservedCast v -> case e of
        EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
                w2 = adjustPackWitness k2 w marker
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftPackWitness c k2 w marker of
                            Refl -> case shiftObservedArms c w2 (EObservedField schema orig cur) arms of Refl -> SObservedCast (valueShift sig c field v)
    SObservedFieldCast v -> case e of
        EObservedField (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of Refl -> SObservedFieldCast (valueShift sig c field v)
    SNestedScrut sp -> case e of EUnpackNested _ p _ _ -> SNestedScrut (stepShift sig c p sp)
    SNestedPack v -> case e of
        EUnpackNested (TExists _ _ inner) (EPack _ w field) _ arms -> case shiftWitnessInst c w inner of Refl -> case shiftNestedArms c w arms of Refl -> SNestedPack (valueShift sig c field v)
    SNestedCast v -> case e of
        EUnpackNested (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftNestedPackArms c k2 w marker arms of
                            Refl -> SNestedCast (valueShift sig c field v)
    SOpenCaseScrut sp -> case e of EUnpackCase _ p _ _ -> SOpenCaseScrut (stepShift sig c p sp)
    SOpenCasePack v -> case e of
        EUnpackCase _ (EPack _ w field) _ arms -> case shiftWitnessArms c w arms of Refl -> SOpenCasePack (valueShift sig c field v)
    SOpenCaseCast v -> case e of
        EUnpackCase (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k2 w marker b2 of
                        Refl -> case shiftPackArms c k2 w marker arms of
                            Refl -> SOpenCaseCast (valueShift sig c field v)
    SUnpack trk -> case e of
        EUnpack t@(TExists _ k _) original _ b ->
            let w = THidden original; p = EPrivateField t original original
             in case shiftInstE Zero c LEZero (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
                    Refl -> case shiftCohRepl c (CoRefl unitBody) p of
                        Refl -> case shiftInstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) b of
                            Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
                                Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                                    Refl -> case shiftUnreflect c w of
                                        Refl -> SUnpack (shiftKindTRK @c trk)
    SSuspendScrut sp -> case e of EPrivateField _ _ cur -> SSuspendScrut (stepShift sig c cur sp)
    SSuspendPack trk v -> case e of
        EPrivateField (TExists _ k b) orig (EPack _ w field) -> case shiftWitnessInst c w b of
            Refl -> case shiftWitnessInst c (THidden orig) b of
                Refl -> SSuspendPack (shiftKindTRK @c trk) (valueShift sig c field v)
    SSuspendCast trk v -> case e of
        EPrivateField (TExists _ k b) orig (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k TMatchability) pkg co
             in case shiftWitnessInst c w b1 of
                    Refl -> case shiftPackInst c k w marker b of
                        Refl -> case shiftWitnessInst c (THidden orig) b of
                            Refl -> SSuspendCast (shiftKindTRK @c trk) (valueShift sig c field v)
    SUnpackPack -> case e of
        EUnpackPack _ w p b -> case shiftInstE Zero c LEZero (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
            Refl -> case shiftCohRepl c (CoRefl unitBody) p of
                Refl -> case shiftInstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero (typeRepl w)) b of
                    Refl -> case shiftShiftRepl (LEZero :: LE Zero c) (typeRepl w) of
                        Refl -> case shiftCohRepl c (CoRefl unitBody) (unreflect w) of
                            Refl -> case shiftUnreflect c w of
                                Refl -> SUnpackPack
    SPackCong st' -> case e of
        EPack _ _ payload -> SPackCong (stepShift sig c payload st')
    SCastMatch -> SCastMatch
    SCastLit -> SCastLit
    SCastPack vp -> case e of
        ECast (EPack _ _ payload) _ -> SCastPack (valueShift sig c payload vp)
    SCastCong st' -> case e of
        ECast e0 _ -> SCastCong (stepShift sig c e0 st')
    SCastLam lv -> case e of
        ECast _ _ -> SCastLam (lamShift c lv)
    SCastCon ready eq -> case e of
        ECast (ECon _ _ _ _ _ _ es) co -> case conEndOfJustCast (coRight sig co) eq of
            IsJust u -> case shiftCoRight sig c co Refl of
                Refl -> case shiftTConSpineCast c u eq of
                    Refl -> SCastCon (readyShift c es ready) Refl
    SCastNomR crv -> case e of
        ECast (ECastR v rco) _ -> SCastNomR (castRValShift sig c v rco crv)
    SPush ready eq -> case e of
        ECast (ECon _ j _ ord xs kos es) co -> case conEndOfJust (coRight sig co) eq of
            IsJust u -> case shiftCoRight sig c co Refl of
                Refl -> case shiftTConSpine c u eq of
                    Refl -> case shiftPushXsOrd c ord j co xs Zero xs kos es of
                        Refl -> case shiftPushEsOrd c ord j co xs Zero kos es kos es of
                            Refl -> case shiftPushKosOrd c ord j co xs Zero kos es kos es of
                                Refl -> SPush (readyShift c es ready) Refl
    SCastRCong st' -> case e of
        ECastR e0 _ -> SCastRCong (stepShift sig c e0 st')
    SCastRTrans crv -> case e of
        ECastR (ECastR v r1) _ -> SCastRTrans (castRValShift sig c v r1 crv)
    SPushRCon ready eq -> case e of
        ECastR (ECon _ j _ ord xs kos es) rco -> case conEndOfJust (rcoRight sig rco) eq of
            IsJust u -> case shiftRCoRight sig c rco Refl of
                Refl -> case shiftTConSpine c u eq of
                    Refl -> case shiftPushXsOrdR c ord j rco xs Zero xs kos es of
                        Refl -> case shiftPushEsOrdR c ord j rco xs Zero kos es kos es of
                            Refl -> case shiftPushKosOrdR c ord j rco xs Zero kos es kos es of
                                Refl -> SPushRCon (readyShift c es ready) Refl
    SPushRApp -> case e of
        EApp (ECastR (ELam _ _) _) _ -> SPushRApp
    SPushRAppR -> case e of
        EApp (ECastR (ELamR vis _ _) _) _ -> SPushRAppR
    SPushRTApp -> case e of
        ETApp (ECastR (ETLam KType _) _) _ -> SPushRTApp
    SPushRTAppK -> case e of
        ETApp (ECastR (ETLam (KTy _) _) _) t -> case shiftUnreflect c t of
            Refl -> SPushRTAppK
    SPushRTAppArr -> case e of
        ETApp (ECastR (ETLam (KFun _ _ _) _) _) _ -> SPushRTAppArr
    SPushRCoApp -> case e of
        ECoApp (ECastR (ECoLam _ _ _) _) _ -> SPushRCoApp
    SPushRCoAppR -> case e of
        ECoAppR (ECastR (ECoLamR _ _ _) _) _ -> SPushRCoAppR
    SCaseMatchScrut st' -> case e of
        ECaseMatch scrut _ _ _ -> SCaseMatchScrut (stepShift sig c scrut st')
    SCaseMatchM -> SCaseMatchM
    SCaseMatchU -> SCaseMatchU
    SCaseMatchCastM -> SCaseMatchCastM
    SCaseMatchCastU -> SCaseMatchCastU
    SCaseLitScrut st' -> case e of
        ECaseLit a _ _ _ _ -> SCaseLitScrut (stepShift sig c a st')
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> case shiftInstE Zero c LEZero (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
            Refl -> case shiftBranchAt (Succ c) (findLit l keys) arms def of
                Refl -> SLitCase
    SLitCaseCast -> case e of
        ECaseLit (ECastR (ELit l) _) _ keys arms def -> case shiftInstE Zero c LEZero (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
            Refl -> case shiftBranchAt (Succ c) (findLit l keys) arms def of
                Refl -> SLitCaseCast
    SCaseScrut st' -> case e of
        ECase e0 _ _ -> SCaseScrut (stepShift sig c e0 st')
    SCase ready l -> case e of
        ECase (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts l of
            Is alt -> case shiftApplyOrd c ord alt xs kos es of
                Refl -> SCase (readyShift c es ready) (lookupShiftE c l)
    SCaseRScrut st' -> case e of
        ECaseR _ e0 _ _ _ -> SCaseRScrut (stepShift sig c e0 st')
    SCaseR ready l -> case e of
        ECaseR _ (ECon _ _ _ ord [] [] es) _ _ alts -> case lookupVal alts l of
            Is alt -> case shiftApplyOrd c ord alt [] [] es of
                Refl -> SCaseR (readyShift c es ready) (lookupShiftE c l)
    SLet -> case e of
        ELet _ a b -> case shiftInstE Zero c LEZero (termRepl a) b of
            Refl -> case shiftCohRepl c (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) a of
                Refl -> SLet
    SFix -> case e of
        EFix t e0 -> case shiftInstE Zero c LEZero (termRepl (EFix t e0)) e0 of
            Refl -> SFix

{- | A coherent substitution keeps a step, when the substituted expression
is the canonical expression of its type form (for the step of a type
application).
-}
stepSubst ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (e :: Expr) ->
    Step sig e e' ->
    Step sig (substE c (cohEvidence k0 e0) e) (substE c (cohEvidence k0 e0) e')
stepSubst sig c k0 e0 ur e st = case st of
    SConField st -> case e of ECon _ _ _ _ _ _ es -> SConField (fieldSubst sig c k0 e0 ur es st)
    SBeta -> case e of
        EApp (ELam _ b) a -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl a) b of
            Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) a of
                Refl -> SBeta
    SBetaR -> case e of
        EApp (ELamR vis _ b) a -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl a) b of
            Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) a of
                Refl -> SBetaR
    STBeta -> case e of
        ETApp (ETLam _ b) t -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b of
            Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) (unreflect t) of
                Refl -> case substUnreflect c k0 e0 t ur of
                    Refl -> STBeta
    SCoBeta -> case e of
        ECoApp (ECoLam _ _ b) co -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b of
            Refl -> SCoBeta
    SCoBetaR -> case e of
        ECoAppR (ECoLamR _ _ b) co -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (repRepl co) b of
            Refl -> SCoBetaR
    SAppL st' -> case e of
        EApp f _ -> SAppL (stepSubst sig c k0 e0 ur f st')
    STAppL st' -> case e of
        ETApp e1 _ -> STAppL (stepSubst sig c k0 e0 ur e1 st')
    SCoAppL st' -> case e of
        ECoApp f _ -> SCoAppL (stepSubst sig c k0 e0 ur f st')
    SCoAppLR st' -> case e of
        ECoAppR f _ -> SCoAppLR (stepSubst sig c k0 e0 ur f st')
    SObservedScrut st -> case e of EObservedCase _ _ q _ _ -> SObservedScrut (stepSubst sig c k0 e0 ur q st)
    SObservedFieldScrut st -> case e of EObservedField _ q _ -> SObservedFieldScrut (stepSubst sig c k0 e0 ur q st)
    SObservedPack v -> case e of
        EObservedCase schema orig cur@(EPack _ w field) _ arms -> case substObservedArms c k0 e0 w (EObservedField schema orig cur) arms ur of
            Refl -> SObservedPack (valueSubst sig c k0 e0 ur field v)
    SObservedFieldPack v -> case e of EObservedField _ (EPack _ _ field) _ -> SObservedFieldPack (valueSubst sig c k0 e0 ur field v)
    SObservedCast v -> case e of
        EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
                w2 = adjustPackWitness k2 w marker
             in case substWitnessInst c k0 e0 w b1 ur of
                    Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of
                        Refl -> case substPackWitness c k0 e0 k2 w marker ur of
                            Refl -> case substObservedArms c k0 e0 w2 (EObservedField schema orig cur) arms ur of Refl -> SObservedCast (valueSubst sig c k0 e0 ur field v)
    SObservedFieldCast v -> case e of
        EObservedField (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case substWitnessInst c k0 e0 w b1 ur of
                    Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of Refl -> SObservedFieldCast (valueSubst sig c k0 e0 ur field v)
    SNestedScrut sp -> case e of EUnpackNested _ p _ _ -> SNestedScrut (stepSubst sig c k0 e0 ur p sp)
    SNestedPack v -> case e of
        EUnpackNested (TExists _ _ inner) (EPack _ w field) _ arms -> case substWitnessInst c k0 e0 w inner ur of Refl -> case substNestedArms c k0 e0 w arms ur of Refl -> SNestedPack (valueSubst sig c k0 e0 ur field v)
    SNestedCast v -> case e of
        EUnpackNested (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case substWitnessInst c k0 e0 w b1 ur of
                    Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of
                        Refl -> case substNestedPackArms c k0 e0 k2 w marker arms ur of
                            Refl -> SNestedCast (valueSubst sig c k0 e0 ur field v)
    SOpenCaseScrut sp -> case e of EUnpackCase _ p _ _ -> SOpenCaseScrut (stepSubst sig c k0 e0 ur p sp)
    SOpenCasePack v -> case e of
        EUnpackCase _ (EPack _ w field) _ arms -> case substWitnessArms c k0 e0 w arms ur of Refl -> SOpenCasePack (valueSubst sig c k0 e0 ur field v)
    SOpenCaseCast v -> case e of
        EUnpackCase (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
             in case substWitnessInst c k0 e0 w b1 ur of
                    Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of
                        Refl -> case substPackArms c k0 e0 k2 w marker arms ur of
                            Refl -> SOpenCaseCast (valueSubst sig c k0 e0 ur field v)
    SUnpack trk -> case e of
        EUnpack t@(TExists _ k _) original _ b ->
            let w = THidden original; p = EPrivateField t original original
             in let s = cohEvidence k0 e0
                 in case substSubstE Zero c LEZero s (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) p of
                            Refl -> case substSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) (shiftRepl Zero (typeRepl w)) b of
                                Refl -> case shiftSubstRepl Zero c LEZero s (typeRepl w) of
                                    Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
                                            Refl -> case substUnreflect c k0 e0 w ur of
                                                Refl -> SUnpack (substKindTRK @c @(cohEvidence k0 e0) trk)
    SSuspendScrut sp -> case e of EPrivateField _ _ cur -> SSuspendScrut (stepSubst sig c k0 e0 ur cur sp)
    SSuspendPack trk v -> case e of
        EPrivateField (TExists _ k b) orig (EPack _ w field) -> case substWitnessInst c k0 e0 w b ur of
            Refl -> case substWitnessInst c k0 e0 (THidden orig) b ur of
                Refl -> SSuspendPack (substKindTRK @c @(cohEvidence k0 e0) trk) (valueSubst sig c k0 e0 ur field v)
    SSuspendCast trk v -> case e of
        EPrivateField (TExists _ k b) orig (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) ->
            let marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k TMatchability) pkg co
             in case substWitnessInst c k0 e0 w b1 ur of
                    Refl -> case substPackInst c k0 e0 k w marker b ur of
                        Refl -> case substWitnessInst c k0 e0 (THidden orig) b ur of
                            Refl -> SSuspendCast (substKindTRK @c @(cohEvidence k0 e0) trk) (valueSubst sig c k0 e0 ur field v)
    SUnpackPack -> case e of
        EUnpackPack _ w p b ->
            let s = cohEvidence k0 e0
             in case substSubstE Zero c LEZero s (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) p of
                        Refl -> case substSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) (shiftRepl Zero (typeRepl w)) b of
                            Refl -> case shiftSubstRepl Zero c LEZero s (typeRepl w) of
                                Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
                                        Refl -> case substUnreflect c k0 e0 w ur of
                                            Refl -> SUnpackPack
    SPackCong st' -> case e of
        EPack _ _ payload -> SPackCong (stepSubst sig c k0 e0 ur payload st')
    SCastMatch -> SCastMatch
    SCastLit -> SCastLit
    SCastPack vp -> case e of
        ECast (EPack _ _ payload) _ -> SCastPack (valueSubst sig c k0 e0 ur payload vp)
    SCastCong st' -> case e of
        ECast e1 _ -> SCastCong (stepSubst sig c k0 e0 ur e1 st')
    SCastLam lv -> case e of
        ECast _ _ -> SCastLam (lamSubst c (cohEvidence k0 e0) lv)
    SCastCon ready eq -> case e of
        ECast (ECon _ _ _ _ _ _ es) co -> case conEndOfJustCast (coRight sig co) eq of
            IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
                Refl -> case substTConSpineCast c (cohEvidence k0 e0) u eq of
                    Refl -> SCastCon (readySubst c (cohEvidence k0 e0) es ready) Refl
    SCastNomR crv -> case e of
        ECast (ECastR v rco) _ -> SCastNomR (castRValSubst sig c k0 e0 ur v rco crv)
    SPush ready eq -> case e of
        ECast (ECon _ j _ ord xs kos es) co -> case conEndOfJust (coRight sig co) eq of
            IsJust u -> case substCoRight sig c k0 e0 ur co Refl of
                Refl -> case substTConSpine c (cohEvidence k0 e0) u eq of
                    Refl -> case substPushXsOrd c k0 e0 ur ord j co xs Zero xs kos es of
                        Refl -> case substPushEsOrd c (cohEvidence k0 e0) ord j co xs Zero kos es kos es of
                            Refl -> case substPushKosOrd c (cohEvidence k0 e0) ord j co xs Zero kos es kos es of
                                Refl -> SPush (readySubst c (cohEvidence k0 e0) es ready) Refl
    SCastRCong st' -> case e of
        ECastR e1 _ -> SCastRCong (stepSubst sig c k0 e0 ur e1 st')
    SCastRTrans crv -> case e of
        ECastR (ECastR v r1) _ -> SCastRTrans (castRValSubst sig c k0 e0 ur v r1 crv)
    SPushRCon ready eq -> case e of
        ECastR (ECon _ j _ ord xs kos es) rco -> case conEndOfJust (rcoRight sig rco) eq of
            IsJust u -> case substRCoRight sig c k0 e0 ur rco Refl of
                Refl -> case substTConSpine c (cohEvidence k0 e0) u eq of
                    Refl -> case substPushXsOrdR c k0 e0 ur ord j rco xs Zero xs kos es of
                        Refl -> case substPushEsOrdR c (cohEvidence k0 e0) ord j rco xs Zero kos es kos es of
                            Refl -> case substPushKosOrdR c (cohEvidence k0 e0) ord j rco xs Zero kos es kos es of
                                Refl -> SPushRCon (readySubst c (cohEvidence k0 e0) es ready) Refl
    SPushRApp -> case e of
        EApp (ECastR (ELam _ _) _) _ -> SPushRApp
    SPushRAppR -> case e of
        EApp (ECastR (ELamR vis _ _) _) _ -> SPushRAppR
    SPushRTApp -> case e of
        ETApp (ECastR (ETLam KType _) _) _ -> SPushRTApp
    SPushRTAppK -> case e of
        ETApp (ECastR (ETLam (KTy _) _) _) t -> case substUnreflect c k0 e0 t ur of
            Refl -> SPushRTAppK
    SPushRTAppArr -> case e of
        ETApp (ECastR (ETLam (KFun _ _ _) _) _) _ -> SPushRTAppArr
    SPushRCoApp -> case e of
        ECoApp (ECastR (ECoLam _ _ _) _) _ -> SPushRCoApp
    SPushRCoAppR -> case e of
        ECoAppR (ECastR (ECoLamR _ _ _) _) _ -> SPushRCoAppR
    SCaseMatchScrut st' -> case e of
        ECaseMatch scrut _ _ _ -> SCaseMatchScrut (stepSubst sig c k0 e0 ur scrut st')
    SCaseMatchM -> SCaseMatchM
    SCaseMatchU -> SCaseMatchU
    SCaseMatchCastM -> SCaseMatchCastM
    SCaseMatchCastU -> SCaseMatchCastU
    SCaseLitScrut st' -> case e of
        ECaseLit a _ _ _ _ -> SCaseLitScrut (stepSubst sig c k0 e0 ur a st')
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
            Refl -> case substBranchAt (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (findLit l keys) arms def of
                Refl -> SLitCase
    SLitCaseCast -> case e of
        ECaseLit (ECastR (ELit l) _) _ keys arms def -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
            Refl -> case substBranchAt (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (findLit l keys) arms def of
                Refl -> SLitCaseCast
    SCaseScrut st' -> case e of
        ECase e1 _ _ -> SCaseScrut (stepSubst sig c k0 e0 ur e1 st')
    SCase ready l -> case e of
        ECase (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts l of
            Is alt -> case substApplyOrd c (cohEvidence k0 e0) ord alt xs kos es of
                Refl -> SCase (readySubst c (cohEvidence k0 e0) es ready) (lookupSubstE c (cohEvidence k0 e0) l)
    SCaseRScrut st' -> case e of
        ECaseR _ e1 _ _ _ -> SCaseRScrut (stepSubst sig c k0 e0 ur e1 st')
    SCaseR ready l -> case e of
        ECaseR _ (ECon _ _ _ ord [] [] es) _ _ alts -> case lookupVal alts l of
            Is alt -> case substApplyOrd c (cohEvidence k0 e0) ord alt [] [] es of
                Refl -> SCaseR (readySubst c (cohEvidence k0 e0) es ready) (lookupSubstE c (cohEvidence k0 e0) l)
    SLet -> case e of
        ELet _ a b -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl a) b of
            Refl -> case substCohRepl c k0 e0 (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) a of
                Refl -> SLet
    SFix -> case e of
        EFix t e1 -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl (EFix t e1)) e1 of
            Refl -> SFix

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

shiftFamilyRight ::
    foreach (c :: Nat) (ts :: List Ty) (m :: Maybe FamilyRule) ->
    familyRight m ts :~: Just t ->
    familyRight m (shiftTys c ts) :~: Just (shiftTy c t)
shiftFamilyRight c ts Nothing eq = case eq of {}
shiftFamilyRight c ts (Just (MkFamilyRule _ _ rhs)) Refl = case shiftRevTys c ts of
    Refl -> case shiftParamsU c (revTys ts) rhs of Refl -> Refl

substFamilyRight ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (ts :: List Ty) (m :: Maybe FamilyRule) ->
    familyRight m ts :~: Just t ->
    familyRight m (substTys c (cohEvidence k0 e0) ts) :~: Just (substTy c (cohEvidence k0 e0) t)
substFamilyRight c k0 e0 ur ts Nothing eq = case eq of {}
substFamilyRight c k0 e0 ur ts (Just (MkFamilyRule _ _ rhs)) Refl = case substRevTys c (cohEvidence k0 e0) ts of
    Refl -> case substParamsU c k0 e0 ur (revTys ts) rhs of Refl -> Refl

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
