{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | The step relation of the second kernel is stable under shift and under
coherent substitution (Note [Coherent replacements] in
"DHCore.Dep.Syntax"). The coercion of a retained match contains 'CoStep',
and the alternative that gets it moves it under binders, so the typing
lemmas need this stability.
-}
module DHCore.Dep.StepLemmas (
    shiftReflect (..),
    shiftReflects (..),
    substReflect (..),
    substReflects (..),
    shiftCohRepl (..),
    substCohRepl (..),
    shiftUnreflect (..),
    substUnreflect (..),
    shiftCanonTm (..),
    shiftCall (..),
    substCall (..),
    substCanonTm (..),
    shiftApplyArgs (..),
    substApplyArgs (..),
    shiftApplyTys (..),
    substApplyTys (..),
    shiftApplyCos (..),
    substApplyCos (..),
    shiftApplySlots (..),
    substApplySlots (..),
    shiftPushEs (..),
    substPushEs (..),
    shiftPushKos (..),
    shiftEnvTys (..),
    substEnvTys (..),
    substPushKos (..),
    shiftApplyOrd (..),
    substApplyOrd (..),
    shiftPushEsOrd (..),
    substPushEsOrd (..),
    shiftPushKosOrd (..),
    substPushKosOrd (..),
    shiftPushEsOrdR (..),
    substPushEsOrdR (..),
    shiftPushKosOrdR (..),
    substPushKosOrdR (..),
    applyOrdSlotOrder (..),
    applySlotsFields (..),
    pushKosOrdSlotOrder (..),
    pushEsOrdSlotOrder (..),
    pushKosOrdRSlotOrder (..),
    pushEsOrdRSlotOrder (..),
    shiftAppendTys (..),
    substAppendTys (..),
    lookupShiftE (..),
    lookupSubstE (..),
    shiftNthTy (..),
    substNthTy (..),
    shiftParamsU (..),
    shiftParamsListU (..),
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
    stepShift (..),
    AppBeta (..),
    TAppBeta (..),
    CoAppBeta (..),
    CastPush (..),
    CastNomR (..),
    CastRTrans (..),
    CastRPush (..),
    CaseHit (..),
    CaseRHit (..),
    stepSubst (..),
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Ends
import DHCore.Dep.Lemmas
import DHCore.Dep.Sig
import DHCore.Dep.Step
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (SlotsOk (..))
import DHCore.Type (thick)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A shift moves into the type form of an expression.
shiftReflect :: foreach (c :: Nat) (e :: Expr) -> shiftTy c (reflect e) :~: reflect (shiftE c e)
shiftReflect _ (EVar _) = Refl
shiftReflect c (ECon d i ts ord xs kos es) = shiftReflectCon c d i ts ord xs kos es
shiftReflect _ (ELam _ _) = Refl
shiftReflect _ (ELamR _ _) = Refl
shiftReflect _ (EApp _ _) = Refl
shiftReflect _ (ETLam _ _) = Refl
shiftReflect _ (ETApp _ _) = Refl
shiftReflect _ (ECoLam _ _ _) = Refl
shiftReflect _ (ECoApp _ _) = Refl
shiftReflect _ (ECast _ _) = Refl
shiftReflect _ (ECastR _ _) = Refl
shiftReflect _ (ECase _ _ _) = Refl
shiftReflect _ (ECaseR _ _ _ _ _) = Refl
shiftReflect _ (ELet _ _ _) = Refl
shiftReflect _ (EFix _ _) = Refl
shiftReflect _ (ETy _) = Refl
shiftReflect _ (EAbsurd _ _) = Refl

-- | A shift moves into the forms at the tags of a constructor.
shiftReflectFields ::
    foreach (c :: Nat) (ord :: List SlotTag) (es :: List Expr) ->
    shiftTys c (reflectFields ord es) :~: reflectFields ord (shiftEs c es)
shiftReflectFields _ [] [] = Refl
shiftReflectFields _ [] (_ : _) = Refl
shiftReflectFields _ (TagTy : _) _ = Refl
shiftReflectFields _ (TagCo : _) _ = Refl
shiftReflectFields _ (TagTm : _) [] = Refl
shiftReflectFields c (TagTm : ord) (e : es) = case shiftReflect c e of
    Refl -> case shiftReflectFields c ord es of
        Refl -> Refl

-- | 'shiftReflect' for a constructor.
shiftReflectCon ::
    foreach (c :: Nat) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    shiftTy c (reflectCon d i ts ord xs kos es) :~: reflectCon d i (shiftTys c ts) ord (shiftTys c xs) (shiftCos c kos) (shiftEs c es)
shiftReflectCon c _ _ [] ord [] [] es = case shiftReflectFields c ord es of
    Refl -> Refl
shiftReflectCon _ _ _ (_ : _) _ _ _ _ = Refl
shiftReflectCon _ _ _ [] _ (_ : _) _ _ = Refl
shiftReflectCon _ _ _ [] _ [] (_ : _) _ = Refl

-- | 'shiftReflect' on each expression of a list.
shiftReflects :: foreach (c :: Nat) (es :: List Expr) -> shiftTys c (reflects es) :~: reflects (shiftEs c es)
shiftReflects _ [] = Refl
shiftReflects c (e : es) = case shiftReflect c e of
    Refl -> case shiftReflects c es of
        Refl -> Refl

{- | A coherent substitution moves into the type form of an expression.
See Note [Coherent replacements] in "DHCore.Dep.Syntax".
-}
substReflect ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (e :: Expr) ->
    substTy c (cohRepl k0 e0) (reflect e) :~: reflect (substE c (cohRepl k0 e0) e)
substReflect c k0 e0 (EVar x) = reflectVar k0 e0 (thick c x)
substReflect c k0 e0 (ECon d i ts ord xs kos es) = substReflectCon c k0 e0 d i ts ord xs kos es
substReflect _ _ _ (ELam _ _) = Refl
substReflect _ _ _ (ELamR _ _) = Refl
substReflect _ _ _ (EApp _ _) = Refl
substReflect _ _ _ (ETLam _ _) = Refl
substReflect _ _ _ (ETApp _ _) = Refl
substReflect _ _ _ (ECoLam _ _ _) = Refl
substReflect _ _ _ (ECoApp _ _) = Refl
substReflect _ _ _ (ECast _ _) = Refl
substReflect _ _ _ (ECastR _ _) = Refl
substReflect _ _ _ (ECase _ _ _) = Refl
substReflect _ _ _ (ECaseR _ _ _ _ _) = Refl
substReflect _ _ _ (ELet _ _ _) = Refl
substReflect _ _ _ (EFix _ _) = Refl
substReflect _ _ _ (ETy _) = Refl
substReflect _ _ _ (EAbsurd _ _) = Refl

-- | The variable case of 'substReflect'.
reflectVar ::
    foreach (k0 :: Co) (e0 :: Expr) (m :: Maybe Nat) ->
    substVar (cohRepl k0 e0) m :~: reflect (substEVar (cohRepl k0 e0) m)
reflectVar _ _ Nothing = Refl
reflectVar _ _ (Just _) = Refl

-- | A substitution moves into the forms at the tags of a constructor.
substReflectFields ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (ord :: List SlotTag) (es :: List Expr) ->
    substTys c (cohRepl k0 e0) (reflectFields ord es) :~: reflectFields ord (substEs c (cohRepl k0 e0) es)
substReflectFields _ _ _ [] [] = Refl
substReflectFields _ _ _ [] (_ : _) = Refl
substReflectFields _ _ _ (TagTy : _) _ = Refl
substReflectFields _ _ _ (TagCo : _) _ = Refl
substReflectFields _ _ _ (TagTm : _) [] = Refl
substReflectFields c k0 e0 (TagTm : ord) (e : es) = case substReflect c k0 e0 e of
    Refl -> case substReflectFields c k0 e0 ord es of
        Refl -> Refl

-- | 'substReflect' for a constructor.
substReflectCon ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    substTy c (cohRepl k0 e0) (reflectCon d i ts ord xs kos es)
        :~: reflectCon
                d
                i
                (substTys c (cohRepl k0 e0) ts)
                ord
                (substTys c (cohRepl k0 e0) xs)
                (substCos c (cohRepl k0 e0) kos)
                (substEs c (cohRepl k0 e0) es)
substReflectCon c k0 e0 _ _ [] ord [] [] es = case substReflectFields c k0 e0 ord es of
    Refl -> Refl
substReflectCon _ _ _ _ _ (_ : _) _ _ _ _ = Refl
substReflectCon _ _ _ _ _ [] _ (_ : _) _ _ = Refl
substReflectCon _ _ _ _ _ [] _ [] (_ : _) _ = Refl

-- | 'substReflect' on each expression of a list.
substReflects ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (es :: List Expr) ->
    substTys c (cohRepl k0 e0) (reflects es) :~: reflects (substEs c (cohRepl k0 e0) es)
substReflects _ _ _ [] = Refl
substReflects c k0 e0 (e : es) = case substReflect c k0 e0 e of
    Refl -> case substReflects c k0 e0 es of
        Refl -> Refl

-- | A shift keeps coherent replacements coherent.
shiftCohRepl :: foreach (c :: Nat) (k :: Co) (e :: Expr) -> shiftRepl c (cohRepl k e) :~: cohRepl (shiftCo c k) (shiftE c e)
shiftCohRepl c _ e = case shiftReflect c e of
    Refl -> Refl

-- | A coherent substitution keeps coherent replacements coherent.
substCohRepl ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (k :: Co) (e :: Expr) ->
    substRepl c (cohRepl k0 e0) (cohRepl k e)
        :~: cohRepl (substCo c (cohRepl k0 e0) k) (substE c (cohRepl k0 e0) e)
substCohRepl c k0 e0 _ e = case substReflect c k0 e0 e of
    Refl -> Refl

-- | A shift keeps the field tags of a list of types.
shiftTagsTm :: foreach (c :: Nat) (ts :: List Ty) -> tagsTmTys (shiftTys c ts) :~: tagsTmTys ts
shiftTagsTm _ [] = Refl
shiftTagsTm c (_ : ts) = case shiftTagsTm c ts of
    Refl -> Refl

-- | A substitution keeps the field tags of a list of types.
substTagsTm ::
    foreach (c :: Nat) (s :: Repl) (ts :: List Ty) ->
    tagsTmTys (substTys c s ts) :~: tagsTmTys ts
substTagsTm _ _ [] = Refl
substTagsTm c s (_ : ts) = case substTagsTm c s ts of
    Refl -> Refl

-- | A shift moves into the canonical expression of a type.
shiftUnreflect :: foreach (c :: Nat) (t :: Ty) -> shiftE c (unreflect t) :~: unreflect (shiftTy c t)
shiftUnreflect _ (TVar _) = Refl
shiftUnreflect c (TPro _ _ ts) = case shiftUnreflects c ts of
    Refl -> case shiftTagsTm c ts of
        Refl -> Refl
shiftUnreflect _ (TTm _) = Refl
shiftUnreflect _ (TArr _ _) = Refl
shiftUnreflect _ (TAll _ _) = Refl
shiftUnreflect _ (TPi _ _) = Refl
shiftUnreflect _ (TCoArr _ _ _) = Refl
shiftUnreflect _ (TCon _ _) = Refl

-- | 'shiftUnreflect' on each type of a list.
shiftUnreflects :: foreach (c :: Nat) (ts :: List Ty) -> shiftEs c (unreflects ts) :~: unreflects (shiftTys c ts)
shiftUnreflects _ [] = Refl
shiftUnreflects c (t : ts) = case shiftUnreflect c t of
    Refl -> case shiftUnreflects c ts of
        Refl -> Refl

{- | A coherent substitution moves into the canonical expression of a type,
when the substituted expression is the canonical expression of its type
form. See Note [Coherent replacements] in "DHCore.Dep.Syntax".
-}
substUnreflect ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (t :: Ty) ->
    unreflect (reflect e0) :~: e0 ->
    substE c (cohRepl k0 e0) (unreflect t) :~: unreflect (substTy c (cohRepl k0 e0) t)
substUnreflect c k0 e0 (TVar x) ur = unreflectVar k0 e0 (thick c x) ur
substUnreflect c k0 e0 (TPro _ _ ts) ur = case substUnreflects c k0 e0 ts ur of
    Refl -> case substTagsTm c (cohRepl k0 e0) ts of
        Refl -> Refl
substUnreflect _ _ _ (TTm _) _ = Refl
substUnreflect _ _ _ (TArr _ _) _ = Refl
substUnreflect _ _ _ (TAll _ _) _ = Refl
substUnreflect _ _ _ (TPi _ _) _ = Refl
substUnreflect _ _ _ (TCoArr _ _ _) _ = Refl
substUnreflect _ _ _ (TCon _ _) _ = Refl

-- | The variable case of 'substUnreflect'.
unreflectVar ::
    foreach (k0 :: Co) (e0 :: Expr) (m :: Maybe Nat) ->
    unreflect (reflect e0) :~: e0 ->
    substEVar (cohRepl k0 e0) m :~: unreflect (substVar (cohRepl k0 e0) m)
unreflectVar _ _ Nothing ur = case ur of
    Refl -> Refl
unreflectVar _ _ (Just _) _ = Refl

-- | 'substUnreflect' on each type of a list.
substUnreflects ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (ts :: List Ty) ->
    unreflect (reflect e0) :~: e0 ->
    substEs c (cohRepl k0 e0) (unreflects ts) :~: unreflects (substTys c (cohRepl k0 e0) ts)
substUnreflects _ _ _ [] _ = Refl
substUnreflects c k0 e0 (t : ts) ur = case substUnreflect c k0 e0 t ur of
    Refl -> case substUnreflects c k0 e0 ts ur of
        Refl -> Refl

-- | A shift keeps the canonical form of a 'TTm'.
shiftCanonTm :: foreach (c :: Nat) (e :: Expr) -> reflect e :~: TTm e -> reflect (shiftE c e) :~: TTm (shiftE c e)
shiftCanonTm c e eq = case shiftReflect c e of
    Refl -> case eq of
        Refl -> Refl

-- | A coherent substitution keeps the canonical form of a 'TTm'.
substCanonTm ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (e :: Expr) ->
    reflect e :~: TTm e ->
    reflect (substE c (cohRepl k0 e0) e) :~: TTm (substE c (cohRepl k0 e0) e)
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

-- | A shift moves into an application to many types.
shiftApplyTys ::
    foreach (c :: Nat) (f :: Expr) (ts :: List Ty) ->
    shiftE c (applyTys f ts) :~: applyTys (shiftE c f) (shiftTys c ts)
shiftApplyTys _ _ [] = Refl
shiftApplyTys c f (t : ts) = case shiftApplyTys c (ETApp f t) ts of
    Refl -> Refl

-- | A substitution moves into an application to many types.
substApplyTys ::
    foreach (c :: Nat) (s :: Repl) (f :: Expr) (ts :: List Ty) ->
    substE c s (applyTys f ts) :~: applyTys (substE c s f) (substTys c s ts)
substApplyTys _ _ _ [] = Refl
substApplyTys c s f (t : ts) = case substApplyTys c s (ETApp f t) ts of
    Refl -> Refl

-- | A shift moves into an application to many coercions.
shiftApplyCos ::
    foreach (c :: Nat) (f :: Expr) (kos :: List Co) ->
    shiftE c (applyCos f kos) :~: applyCos (shiftE c f) (shiftCos c kos)
shiftApplyCos _ _ [] = Refl
shiftApplyCos c f (k : kos) = case shiftApplyCos c (ECoApp f k) kos of
    Refl -> Refl

-- | A substitution moves into an application to many coercions.
substApplyCos ::
    foreach (c :: Nat) (s :: Repl) (f :: Expr) (kos :: List Co) ->
    substE c s (applyCos f kos) :~: applyCos (substE c s f) (substCos c s kos)
substApplyCos _ _ _ [] = Refl
substApplyCos c s f (k : kos) = case substApplyCos c s (ECoApp f k) kos of
    Refl -> Refl

-- | A shift moves into the application of an alternative to a constructor.
shiftApplySlots ::
    foreach (c :: Nat) (slots :: List Slot) (f :: Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    shiftE c (applySlots slots f xs kos es)
        :~: applySlots slots (shiftE c f) (shiftTys c xs) (shiftCos c kos) (shiftEs c es)
shiftApplySlots _ [] _ _ _ _ = Refl
shiftApplySlots c (SEx _ : slots) f (x : xs) kos es = case shiftApplySlots c slots (ETApp f x) xs kos es of
    Refl -> Refl
shiftApplySlots _ (SEx _ : _) _ [] _ _ = Refl
shiftApplySlots c (SEq _ : slots) f xs (k : kos) es = case shiftApplySlots c slots (ECoApp f k) xs kos es of
    Refl -> Refl
shiftApplySlots _ (SEq _ : _) _ _ [] _ = Refl
shiftApplySlots c (SField _ : slots) f xs kos (e : es) = case shiftApplySlots c slots (EApp f e) xs kos es of
    Refl -> Refl
shiftApplySlots _ (SField _ : _) _ _ _ [] = Refl
shiftApplySlots c (SRField _ : slots) f xs kos (e : es) = case shiftApplySlots c slots (EApp f e) xs kos es of
    Refl -> Refl
shiftApplySlots _ (SRField _ : _) _ _ _ [] = Refl

-- | A substitution moves into the application of an alternative to a constructor.
substApplySlots ::
    foreach (c :: Nat) (s :: Repl) (slots :: List Slot) (f :: Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    substE c s (applySlots slots f xs kos es)
        :~: applySlots slots (substE c s f) (substTys c s xs) (substCos c s kos) (substEs c s es)
substApplySlots _ _ [] _ _ _ _ = Refl
substApplySlots c s (SEx _ : slots) f (x : xs) kos es = case substApplySlots c s slots (ETApp f x) xs kos es of
    Refl -> Refl
substApplySlots _ _ (SEx _ : _) _ [] _ _ = Refl
substApplySlots c s (SEq _ : slots) f xs (k : kos) es = case substApplySlots c s slots (ECoApp f k) xs kos es of
    Refl -> Refl
substApplySlots _ _ (SEq _ : _) _ _ [] _ = Refl
substApplySlots c s (SField _ : slots) f xs kos (e : es) = case substApplySlots c s slots (EApp f e) xs kos es of
    Refl -> Refl
substApplySlots _ _ (SField _ : _) _ _ _ [] = Refl
substApplySlots c s (SRField _ : slots) f xs kos (e : es) = case substApplySlots c s slots (EApp f e) xs kos es of
    Refl -> Refl
substApplySlots _ _ (SRField _ : _) _ _ _ [] = Refl

-- | A shift moves into the fields of a pushed constructor.
shiftPushEs ::
    foreach (c :: Nat) (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    shiftEs c (pushEs slots j co xs k kos es kos0 es0) :~: pushEs slots j (shiftCo c co) (shiftTys c xs) k (shiftCos c kos) (shiftEs c es) (shiftCos c kos0) (shiftEs c es0)
shiftPushEs _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushEs c (SEx _ : slots) j co xs k kos es kos0 es0 = case shiftPushEs c slots j co xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushEs c (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = case shiftPushEs c slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushEs c (SEq _ : slots) j co xs k [] es kos0 es0 = case shiftPushEs c slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushEs c (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = case shiftPushEs c slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEs c (SField _ : slots) j co xs k kos [] kos0 es0 = case shiftPushEs c slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushEs c (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = case shiftPushEs c slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEs c (SRField _ : slots) j co xs k kos [] kos0 es0 = case shiftPushEs c slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the fields of a pushed constructor.
substPushEs ::
    foreach (c :: Nat) (s :: Repl) (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    substEs c s (pushEs slots j co xs k kos es kos0 es0) :~: pushEs slots j (substCo c s co) (substTys c s xs) k (substCos c s kos) (substEs c s es) (substCos c s kos0) (substEs c s es0)
substPushEs _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushEs c s (SEx _ : slots) j co xs k kos es kos0 es0 = case substPushEs c s slots j co xs k kos es kos0 es0 of
    Refl -> Refl
substPushEs c s (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = case substPushEs c s slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushEs c s (SEq _ : slots) j co xs k [] es kos0 es0 = case substPushEs c s slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushEs c s (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = case substPushEs c s slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEs c s (SField _ : slots) j co xs k kos [] kos0 es0 = case substPushEs c s slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushEs c s (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = case substPushEs c s slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEs c s (SRField _ : slots) j co xs k kos [] kos0 es0 = case substPushEs c s slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into the equation coercions of a pushed constructor.
shiftPushKos ::
    foreach (c :: Nat) (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    shiftCos c (pushKos slots j co xs k kos es kos0 es0) :~: pushKos slots j (shiftCo c co) (shiftTys c xs) k (shiftCos c kos) (shiftEs c es) (shiftCos c kos0) (shiftEs c es0)
shiftPushKos _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushKos c (SEx _ : slots) j co xs k kos es kos0 es0 = case shiftPushKos c slots j co xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushKos c (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = case shiftPushKos c slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKos c (SEq _ : slots) j co xs k [] es kos0 es0 = case shiftPushKos c slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushKos c (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = case shiftPushKos c slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKos c (SField _ : slots) j co xs k kos [] kos0 es0 = case shiftPushKos c slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
shiftPushKos c (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = case shiftPushKos c slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKos c (SRField _ : slots) j co xs k kos [] kos0 es0 = case shiftPushKos c slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the equation coercions of a pushed constructor.
substPushKos ::
    foreach (c :: Nat) (s :: Repl) (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    substCos c s (pushKos slots j co xs k kos es kos0 es0) :~: pushKos slots j (substCo c s co) (substTys c s xs) k (substCos c s kos) (substEs c s es) (substCos c s kos0) (substEs c s es0)
substPushKos _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushKos c s (SEx _ : slots) j co xs k kos es kos0 es0 = case substPushKos c s slots j co xs k kos es kos0 es0 of
    Refl -> Refl
substPushKos c s (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = case substPushKos c s slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKos c s (SEq _ : slots) j co xs k [] es kos0 es0 = case substPushKos c s slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushKos c s (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = case substPushKos c s slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKos c s (SField _ : slots) j co xs k kos [] kos0 es0 = case substPushKos c s slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
substPushKos c s (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = case substPushKos c s slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKos c s (SRField _ : slots) j co xs k kos [] kos0 es0 = case substPushKos c s slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into the tagged application of an alternative.
shiftApplyOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    shiftE c (applyOrd ord f xs kos es)
        :~: applyOrd ord (shiftE c f) (shiftTys c xs) (shiftCos c kos) (shiftEs c es)
shiftApplyOrd _ [] _ _ _ _ = Refl
shiftApplyOrd c (TagTy : ord) f (x : xs) kos es = case shiftApplyOrd c ord (ETApp f x) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTy : _) _ [] _ _ = Refl
shiftApplyOrd c (TagCo : ord) f xs (k : kos) es = case shiftApplyOrd c ord (ECoApp f k) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagCo : _) _ _ [] _ = Refl
shiftApplyOrd c (TagTm : ord) f xs kos (e : es) = case shiftApplyOrd c ord (EApp f e) xs kos es of
    Refl -> Refl
shiftApplyOrd _ (TagTm : _) _ _ _ [] = Refl

-- | A substitution moves into the tagged application of an alternative.
substApplyOrd ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (f :: Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    substE c s (applyOrd ord f xs kos es)
        :~: applyOrd ord (substE c s f) (substTys c s xs) (substCos c s kos) (substEs c s es)
substApplyOrd _ _ [] _ _ _ _ = Refl
substApplyOrd c s (TagTy : ord) f (x : xs) kos es = case substApplyOrd c s ord (ETApp f x) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTy : _) _ [] _ _ = Refl
substApplyOrd c s (TagCo : ord) f xs (k : kos) es = case substApplyOrd c s ord (ECoApp f k) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagCo : _) _ _ [] _ = Refl
substApplyOrd c s (TagTm : ord) f xs kos (e : es) = case substApplyOrd c s ord (EApp f e) xs kos es of
    Refl -> Refl
substApplyOrd _ _ (TagTm : _) _ _ _ [] = Refl

-- | A shift moves into the tagged fields of a pushed constructor.
shiftPushEsOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    shiftEs c (pushEsOrd ord j co xs k kos es kos0 es0) :~: pushEsOrd ord j (shiftCo c co) (shiftTys c xs) k (shiftCos c kos) (shiftEs c es) (shiftCos c kos0) (shiftEs c es0)
shiftPushEsOrd _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushEsOrd c (TagTy : ord) j co xs k kos es kos0 es0 = case shiftPushEsOrd c ord j co xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagCo : ord) j co xs k [] es kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrd c (TagTm : ord) j co xs k kos [] kos0 es0 = case shiftPushEsOrd c ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged fields of a pushed constructor.
substPushEsOrd ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    substEs c s (pushEsOrd ord j co xs k kos es kos0 es0) :~: pushEsOrd ord j (substCo c s co) (substTys c s xs) k (substCos c s kos) (substEs c s es) (substCos c s kos0) (substEs c s es0)
substPushEsOrd _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushEsOrd c s (TagTy : ord) j co xs k kos es kos0 es0 = case substPushEsOrd c s ord j co xs k kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = case substPushEsOrd c s ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagCo : ord) j co xs k [] es kos0 es0 = case substPushEsOrd c s ord j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrd c s (TagTm : ord) j co xs k kos [] kos0 es0 = case substPushEsOrd c s ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into the tagged equation coercions of a pushed constructor.
shiftPushKosOrd ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    shiftCos c (pushKosOrd ord j co xs k kos es kos0 es0) :~: pushKosOrd ord j (shiftCo c co) (shiftTys c xs) k (shiftCos c kos) (shiftEs c es) (shiftCos c kos0) (shiftEs c es0)
shiftPushKosOrd _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushKosOrd c (TagTy : ord) j co xs k kos es kos0 es0 = case shiftPushKosOrd c ord j co xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagCo : ord) j co xs k [] es kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrd c (TagTm : ord) j co xs k kos [] kos0 es0 = case shiftPushKosOrd c ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged equation coercions of a pushed constructor.
substPushKosOrd ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    substCos c s (pushKosOrd ord j co xs k kos es kos0 es0) :~: pushKosOrd ord j (substCo c s co) (substTys c s xs) k (substCos c s kos) (substEs c s es) (substCos c s kos0) (substEs c s es0)
substPushKosOrd _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushKosOrd c s (TagTy : ord) j co xs k kos es kos0 es0 = case substPushKosOrd c s ord j co xs k kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = case substPushKosOrd c s ord j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagCo : ord) j co xs k [] es kos0 es0 = case substPushKosOrd c s ord j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrd c s (TagTm : ord) j co xs k kos [] kos0 es0 = case substPushKosOrd c s ord j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into the tagged fields of a representationally pushed constructor.
shiftPushEsOrdR ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    shiftEs c (pushEsOrdR ord j rco xs k kos es kos0 es0) :~: pushEsOrdR ord j (shiftRCo c rco) (shiftTys c xs) k (shiftCos c kos) (shiftEs c es) (shiftCos c kos0) (shiftEs c es0)
shiftPushEsOrdR _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushEsOrdR c (TagTy : ord) j rco xs k kos es kos0 es0 = case shiftPushEsOrdR c ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagCo : ord) j rco xs k [] es kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushEsOrdR c (TagTm : ord) j rco xs k kos [] kos0 es0 = case shiftPushEsOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged fields of a representationally pushed constructor.
substPushEsOrdR ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    substEs c s (pushEsOrdR ord j rco xs k kos es kos0 es0) :~: pushEsOrdR ord j (substRCo c s rco) (substTys c s xs) k (substCos c s kos) (substEs c s es) (substCos c s kos0) (substEs c s es0)
substPushEsOrdR _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushEsOrdR c s (TagTy : ord) j rco xs k kos es kos0 es0 = case substPushEsOrdR c s ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagCo : ord) j rco xs k [] es kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushEsOrdR c s (TagTm : ord) j rco xs k kos [] kos0 es0 = case substPushEsOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into the tagged equation coercions of a representationally pushed constructor.
shiftPushKosOrdR ::
    foreach (c :: Nat) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    shiftCos c (pushKosOrdR ord j rco xs k kos es kos0 es0) :~: pushKosOrdR ord j (shiftRCo c rco) (shiftTys c xs) k (shiftCos c kos) (shiftEs c es) (shiftCos c kos0) (shiftEs c es0)
shiftPushKosOrdR _ [] _ _ _ _ _ _ _ _ = Refl
shiftPushKosOrdR c (TagTy : ord) j rco xs k kos es kos0 es0 = case shiftPushKosOrdR c ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagCo : ord) j rco xs k [] es kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
shiftPushKosOrdR c (TagTm : ord) j rco xs k kos [] kos0 es0 = case shiftPushKosOrdR c ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A substitution moves into the tagged equation coercions of a representationally pushed constructor.
substPushKosOrdR ::
    foreach (c :: Nat) (s :: Repl) (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    substCos c s (pushKosOrdR ord j rco xs k kos es kos0 es0) :~: pushKosOrdR ord j (substRCo c s rco) (substTys c s xs) k (substCos c s kos) (substEs c s es) (substCos c s kos0) (substEs c s es0)
substPushKosOrdR _ _ [] _ _ _ _ _ _ _ _ = Refl
substPushKosOrdR c s (TagTy : ord) j rco xs k kos es kos0 es0 = case substPushKosOrdR c s ord j rco xs k kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagCo : ord) j rco xs k [] es kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
substPushKosOrdR c s (TagTm : ord) j rco xs k kos [] kos0 es0 = case substPushKosOrdR c s ord j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged application at the tags of a telescope is its application.
applyOrdSlotOrder ::
    foreach (slots :: List Slot) (f :: Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    applyOrd (slotOrder slots) f xs kos es :~: applySlots slots f xs kos es
applyOrdSlotOrder [] _ _ _ _ = Refl
applyOrdSlotOrder (SEx _ : slots) f (x : xs) kos es = applyOrdSlotOrder slots (ETApp f x) xs kos es
applyOrdSlotOrder (SEx _ : _) _ [] _ _ = Refl
applyOrdSlotOrder (SEq _ : slots) f xs (k : kos) es = applyOrdSlotOrder slots (ECoApp f k) xs kos es
applyOrdSlotOrder (SEq _ : _) _ _ [] _ = Refl
applyOrdSlotOrder (SField _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f e) xs kos es
applyOrdSlotOrder (SField _ : _) _ _ _ [] = Refl
applyOrdSlotOrder (SRField _ : slots) f xs kos (e : es) = applyOrdSlotOrder slots (EApp f e) xs kos es
applyOrdSlotOrder (SRField _ : _) _ _ _ [] = Refl

-- | The application at an all-fields telescope is the application to its fields.
applySlotsFields ::
    foreach (slots :: List Slot) (f :: Expr) (es :: List Expr) ->
    SlotsOk sig g slots [] [] es env ->
    applySlots slots f [] [] es :~: applyArgs f es
applySlotsFields [] _ [] SlotsNil = Refl
applySlotsFields (SField _ : slots) f (e : es) (SlotsField _ rest) = applySlotsFields slots (EApp f e) es rest
applySlotsFields (SRField _ : slots) f (e : es) (SlotsFieldR _ rest) = applySlotsFields slots (EApp f e) es rest
applySlotsFields [] _ (_ : _) ok = case ok of {}
applySlotsFields (SEx _ : _) _ _ ok = case ok of {}
applySlotsFields (SEq _ : _) _ _ ok = case ok of {}
applySlotsFields (SField _ : _) _ [] ok = case ok of {}
applySlotsFields (SRField _ : _) _ [] ok = case ok of {}

-- | The tagged pushed coercions at the tags of a telescope are its pushed coercions.
pushKosOrdSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    pushKosOrd (slotOrder slots) j co xs k kos es kos0 es0 :~: pushKos slots j co xs k kos es kos0 es0
pushKosOrdSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushKosOrdSlotOrder (SEx _ : slots) j co xs k kos es kos0 es0 = pushKosOrdSlotOrder slots j co xs k kos es kos0 es0
pushKosOrdSlotOrder (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SEq _ : slots) j co xs k [] es kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SField _ : slots) j co xs k kos [] kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdSlotOrder (SRField _ : slots) j co xs k kos [] kos0 es0 = case pushKosOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged pushed fields at the tags of a telescope are its pushed fields.
pushEsOrdSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    pushEsOrd (slotOrder slots) j co xs k kos es kos0 es0 :~: pushEs slots j co xs k kos es kos0 es0
pushEsOrdSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushEsOrdSlotOrder (SEx _ : slots) j co xs k kos es kos0 es0 = pushEsOrdSlotOrder slots j co xs k kos es kos0 es0
pushEsOrdSlotOrder (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SEq _ : slots) j co xs k [] es kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SField _ : slots) j co xs k kos [] kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdSlotOrder (SRField _ : slots) j co xs k kos [] kos0 es0 = case pushEsOrdSlotOrder slots j co xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged representationally pushed coercions at the tags of a telescope are its pushed coercions.
pushKosOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    pushKosOrdR (slotOrder slots) j rco xs k kos es kos0 es0 :~: pushKosR slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushKosOrdRSlotOrder (SEx _ : slots) j rco xs k kos es kos0 es0 = pushKosOrdRSlotOrder slots j rco xs k kos es kos0 es0
pushKosOrdRSlotOrder (SEq _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SEq _ : slots) j rco xs k [] es kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SField _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SRField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushKosOrdRSlotOrder (SRField _ : slots) j rco xs k kos [] kos0 es0 = case pushKosOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | The tagged representationally pushed fields at the tags of a telescope are its pushed fields.
pushEsOrdRSlotOrder ::
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    pushEsOrdR (slotOrder slots) j rco xs k kos es kos0 es0 :~: pushEsR slots j rco xs k kos es kos0 es0
pushEsOrdRSlotOrder [] _ _ _ _ _ _ _ _ = Refl
pushEsOrdRSlotOrder (SEx _ : slots) j rco xs k kos es kos0 es0 = pushEsOrdRSlotOrder slots j rco xs k kos es kos0 es0
pushEsOrdRSlotOrder (SEq _ : slots) j rco xs k (_ : kos) es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SEq _ : slots) j rco xs k [] es kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ (Succ k)) [] es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SField _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SRField _ : slots) j rco xs k kos (_ : es) kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos es kos0 es0 of
    Refl -> Refl
pushEsOrdRSlotOrder (SRField _ : slots) j rco xs k kos [] kos0 es0 = case pushEsOrdRSlotOrder slots j rco xs (Succ k) kos [] kos0 es0 of
    Refl -> Refl

-- | A shift moves into an append of types.
shiftAppendTys :: foreach (c :: Nat) (us :: List Ty) (ts :: List Ty) -> shiftTys c (appendTys us ts) :~: appendTys (shiftTys c us) (shiftTys c ts)
shiftAppendTys _ [] _ = Refl
shiftAppendTys c (_ : us) ts = case shiftAppendTys c us ts of
    Refl -> Refl

-- | A substitution moves into an append of types.
substAppendTys ::
    foreach (c :: Nat) (s :: Repl) (us :: List Ty) (ts :: List Ty) ->
    substTys c s (appendTys us ts) :~: appendTys (substTys c s us) (substTys c s ts)
substAppendTys _ _ [] _ = Refl
substAppendTys c s (_ : us) ts = case substAppendTys c s us ts of
    Refl -> Refl

-- | A lookup moves into a shifted list.
lookupShiftE :: foreach (c :: Nat) -> Lookup xs i x -> Lookup (shiftEs c xs) i (shiftE c x)
lookupShiftE _ Here = Here
lookupShiftE c (There l) = There (lookupShiftE c l)

-- | A lookup moves into a substituted list.
lookupSubstE :: foreach (c :: Nat) (s :: Repl) -> Lookup xs i x -> Lookup (substEs c s xs) i (substE c s x)
lookupSubstE _ _ Here = Here
lookupSubstE c s (There l) = There (lookupSubstE c s l)

-- | A shift moves into a list position.
shiftNthTy :: foreach (c :: Nat) (ts :: List Ty) (x :: Nat) -> shiftTy c (nthTy ts x) :~: nthTy (shiftTys c ts) x
shiftNthTy _ [] _ = Refl
shiftNthTy _ (_ : _) Zero = Refl
shiftNthTy c (_ : ts) (Succ x) = shiftNthTy c ts x

-- | A substitution moves into a list position.
substNthTy :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) (x :: Nat) -> substTy c s (nthTy ts x) :~: nthTy (substTys c s ts) x
substNthTy _ _ [] _ = Refl
substNthTy _ _ (_ : _) Zero = Refl
substNthTy c s (_ : ts) (Succ x) = substNthTy c s ts x

-- | A shift moves into the instantiation of a field type.
shiftParamsU :: foreach (c :: Nat) (ts :: List Ty) (f :: Ty) -> shiftTy c (substParams ts f) :~: substParams (shiftTys c ts) f
shiftParamsU c ts (TVar x) = shiftNthTy c ts x
shiftParamsU c ts (TArr a b) = case shiftParamsU c ts a of
    Refl -> case shiftParamsU c ts b of
        Refl -> Refl
shiftParamsU c ts (TAll _ b) = case shiftShiftTys (LeZero :: Le Zero c) ts of
    Refl -> case shiftParamsU (Succ c) (TVar Zero : shiftTys Zero ts) b of
        Refl -> Refl
shiftParamsU c ts (TPi a b) = case shiftParamsU c ts a of
    Refl -> case shiftShiftTys (LeZero :: Le Zero c) ts of
        Refl -> case shiftParamsU (Succ c) (TVar Zero : shiftTys Zero ts) b of
            Refl -> Refl
shiftParamsU c ts (TCoArr t1 t2 b) = case shiftParamsU c ts t1 of
    Refl -> case shiftParamsU c ts t2 of
        Refl -> case shiftShiftTys (LeZero :: Le Zero c) ts of
            Refl -> case shiftParamsU (Succ c) (TVar Zero : shiftTys Zero ts) b of
                Refl -> Refl
shiftParamsU c ts (TCon _ us) = case shiftParamsListU c ts us of
    Refl -> Refl
shiftParamsU c ts (TPro _ _ us) = case shiftParamsListU c ts us of
    Refl -> Refl
shiftParamsU _ _ (TTm _) = Refl

-- | 'shiftParamsU' on each type of a list.
shiftParamsListU ::
    foreach (c :: Nat) (ts :: List Ty) (us :: List Ty) ->
    shiftTys c (substParamsList ts us) :~: substParamsList (shiftTys c ts) us
shiftParamsListU _ _ [] = Refl
shiftParamsListU c ts (u : us) = case shiftParamsU c ts u of
    Refl -> case shiftParamsListU c ts us of
        Refl -> Refl

-- | A substitution moves into the instantiation of a field type.
substParamsU ::
    foreach (c :: Nat) (s :: Repl) (ts :: List Ty) (f :: Ty) ->
    substTy c s (substParams ts f) :~: substParams (substTys c s ts) f
substParamsU c s ts (TVar x) = substNthTy c s ts x
substParamsU c s ts (TArr a b) = case substParamsU c s ts a of
    Refl -> case substParamsU c s ts b of
        Refl -> Refl
substParamsU c s ts (TAll _ b) = case shiftSubstTys Zero c LeZero s ts of
    Refl -> case substParamsU (Succ c) (shiftRepl Zero s) (TVar Zero : shiftTys Zero ts) b of
        Refl -> Refl
substParamsU c s ts (TPi a b) = case substParamsU c s ts a of
    Refl -> case shiftSubstTys Zero c LeZero s ts of
        Refl -> case substParamsU (Succ c) (shiftRepl Zero s) (TVar Zero : shiftTys Zero ts) b of
            Refl -> Refl
substParamsU c s ts (TCoArr t1 t2 b) = case substParamsU c s ts t1 of
    Refl -> case substParamsU c s ts t2 of
        Refl -> case shiftSubstTys Zero c LeZero s ts of
            Refl -> case substParamsU (Succ c) (shiftRepl Zero s) (TVar Zero : shiftTys Zero ts) b of
                Refl -> Refl
substParamsU c s ts (TCon _ us) = case substParamsListU c s ts us of
    Refl -> Refl
substParamsU c s ts (TPro _ _ us) = case substParamsListU c s ts us of
    Refl -> Refl
substParamsU _ _ _ (TTm _) = Refl

-- | 'substParamsU' on each type of a list.
substParamsListU ::
    foreach (c :: Nat) (s :: Repl) (ts :: List Ty) (us :: List Ty) ->
    substTys c s (substParamsList ts us) :~: substParamsList (substTys c s ts) us
substParamsListU _ _ _ [] = Refl
substParamsListU c s ts (u : us) = case substParamsU c s ts u of
    Refl -> case substParamsListU c s ts us of
        Refl -> Refl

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

{- | A shift moves into the left type of a coercion, when it exists. The
lemmas on 'coLeft' and 'coRight' take the computed results as retained
arguments with an equation, so that no proof matches on a call.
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
shiftCoLeft sig c (CoCon d kos) eq = shiftConEnd d c (coLefts sig kos) (shiftCoLefts sig c kos) eq
shiftCoLeft sig c (CoPro d i kos) eq = shiftProEnd d i c (coLefts sig kos) (shiftCoLefts sig c kos) eq
shiftCoLeft _ _ (CoStep _ _) Refl = Refl
shiftCoLeft sig c (CoNth k co) eq = shiftNthEnd c k (coLeft sig co) (shiftCoLeft sig c co) eq
shiftCoLeft sig c (CoField j k xs kos es co) eq = shiftFieldEnd sig j k xs es c (coLeft sig co) (shiftCoLeft sig c co) eq
shiftCoLeft sig c (CoCall f kos) eq = shiftCallEnd f c (coLefts sig kos) (shiftCoLefts sig c kos) eq
shiftCoLeft sig c (CoFieldR j k xs _ es rco) eq = shiftFieldEnd sig j k xs es c (rcoLeft sig rco) (shiftRCoLeft sig c rco) eq
shiftCoLeft sig c (CoCoArrL rco) eq = shiftCoArrEndL c (rcoLeft sig rco) (shiftRCoLeft sig c rco) eq
shiftCoLeft sig c (CoCoArrR rco) eq = shiftCoArrEndR c (rcoLeft sig rco) (shiftRCoLeft sig c rco) eq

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
shiftCoRight sig c (CoCon d kos) eq = shiftConEnd d c (coRights sig kos) (shiftCoRights sig c kos) eq
shiftCoRight sig c (CoPro d i kos) eq = shiftProEnd d i c (coRights sig kos) (shiftCoRights sig c kos) eq
shiftCoRight _ c (CoStep _ e') Refl = case shiftReflect c e' of
    Refl -> Refl
shiftCoRight sig c (CoNth k co) eq = shiftNthEnd c k (coRight sig co) (shiftCoRight sig c co) eq
shiftCoRight sig c (CoField j k xs kos es co) eq = shiftFieldEndR sig j k co xs kos es c (coRight sig co) (shiftCoRight sig c co) eq
shiftCoRight sig c (CoCall f kos) eq = shiftCallEnd f c (coRights sig kos) (shiftCoRights sig c kos) eq
shiftCoRight sig c (CoFieldR j k xs kos es rco) eq = shiftFieldEndRR sig j k rco xs kos es c (rcoRight sig rco) (shiftRCoRight sig c rco) eq
shiftCoRight sig c (CoCoArrL rco) eq = shiftCoArrEndL c (rcoRight sig rco) (shiftRCoRight sig c rco) eq
shiftCoRight sig c (CoCoArrR rco) eq = shiftCoArrEndR c (rcoRight sig rco) (shiftRCoRight sig c rco) eq

-- | A shift moves into the left type of a representational coercion.
shiftRCoLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (rco :: RCo) ->
    rcoLeft sig rco :~: Just t ->
    rcoLeft sig (shiftRCo c rco) :~: Just (shiftTy c t)
shiftRCoLeft _ _ (RCoRefl _) Refl = Refl
shiftRCoLeft sig c (RCoSym r) eq = shiftRCoRight sig c r eq
shiftRCoLeft sig c (RCoTrans r1 _) eq = shiftRCoLeft sig c r1 eq
shiftRCoLeft sig c (RCoSub co) eq = shiftCoLeft sig c co eq
shiftRCoLeft _ _ (RCoNew _ _) Refl = Refl
shiftRCoLeft sig c (RCoArr r1 r2) eq = shiftArrEnd c (rcoLeft sig r1) (rcoLeft sig r2) (shiftRCoLeft sig c r1) (shiftRCoLeft sig c r2) eq
shiftRCoLeft sig c (RCoAll k r) eq = shiftAllEnd k c (rcoLeft sig r) (shiftRCoLeft sig (Succ c) r) eq
shiftRCoLeft sig c (RCoPi a r) eq = shiftPiEnd a c (rcoLeft sig r) (shiftRCoLeft sig (Succ c) r) eq
shiftRCoLeft sig c (RCoCon d rargs) eq = shiftConEnd d c (rcoArgLefts sig rargs) (shiftRCoArgLefts sig c rargs) eq
shiftRCoLeft sig c (RCoDom r) eq = shiftDomEnd c (rcoLeft sig r) (shiftRCoLeft sig c r) eq
shiftRCoLeft sig c (RCoCod r) eq = shiftCodEnd c (rcoLeft sig r) (shiftRCoLeft sig c r) eq
shiftRCoLeft sig c (RCoInst r t) eq = shiftInstEnd c t (rcoLeft sig r) (shiftRCoLeft sig c r) eq
shiftRCoLeft sig c (RCoPiDom r) eq = shiftPiDomEnd c (rcoLeft sig r) (shiftRCoLeft sig c r) eq
shiftRCoLeft sig c (RCoInstR r e) eq = shiftInstRLeftEnd c r e (rcoLeft sig r) (shiftRCoLeft sig c r) eq
shiftRCoLeft sig c (RCoCoInst r co) eq = shiftCoInstLeftEnd c r co (rcoLeft sig r) (shiftRCoLeft sig c r) eq
shiftRCoLeft sig c (RCoField j k xs _ es r) eq = shiftFieldEnd sig j k xs es c (rcoLeft sig r) (shiftRCoLeft sig c r) eq

-- | A shift moves into the right type of a representational coercion.
shiftRCoRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (rco :: RCo) ->
    rcoRight sig rco :~: Just t ->
    rcoRight sig (shiftRCo c rco) :~: Just (shiftTy c t)
shiftRCoRight _ _ (RCoRefl _) Refl = Refl
shiftRCoRight sig c (RCoSym r) eq = shiftRCoLeft sig c r eq
shiftRCoRight sig c (RCoTrans _ r2) eq = shiftRCoRight sig c r2 eq
shiftRCoRight sig c (RCoSub co) eq = shiftCoRight sig c co eq
shiftRCoRight sig c (RCoNew d ts) eq = shiftNewRepDecl c ts (nthMay sig d) eq
shiftRCoRight sig c (RCoArr r1 r2) eq = shiftArrEnd c (rcoRight sig r1) (rcoRight sig r2) (shiftRCoRight sig c r1) (shiftRCoRight sig c r2) eq
shiftRCoRight sig c (RCoAll k r) eq = shiftAllEnd k c (rcoRight sig r) (shiftRCoRight sig (Succ c) r) eq
shiftRCoRight sig c (RCoPi a r) eq = shiftPiEnd a c (rcoRight sig r) (shiftRCoRight sig (Succ c) r) eq
shiftRCoRight sig c (RCoCon d rargs) eq = shiftConEnd d c (rcoArgRights sig rargs) (shiftRCoArgRights sig c rargs) eq
shiftRCoRight sig c (RCoDom r) eq = shiftDomEnd c (rcoRight sig r) (shiftRCoRight sig c r) eq
shiftRCoRight sig c (RCoCod r) eq = shiftCodEnd c (rcoRight sig r) (shiftRCoRight sig c r) eq
shiftRCoRight sig c (RCoInst r t) eq = shiftInstEnd c t (rcoRight sig r) (shiftRCoRight sig c r) eq
shiftRCoRight sig c (RCoPiDom r) eq = shiftPiDomEnd c (rcoRight sig r) (shiftRCoRight sig c r) eq
shiftRCoRight sig c (RCoInstR r e) eq = shiftInstRRightEnd c e (rcoRight sig r) (shiftRCoRight sig c r) eq
shiftRCoRight sig c (RCoCoInst r co) eq = shiftCoInstRightEnd c co (rcoRight sig r) (shiftRCoRight sig c r) eq
shiftRCoRight sig c (RCoField j k xs kos es r) eq = shiftFieldEndRR sig j k r xs kos es c (rcoRight sig r) (shiftRCoRight sig c r) eq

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
shiftRCoArgLefts sig c (a : as) eq =
    shiftConsEnd c (rcoArgLeft sig a) (rcoArgLefts sig as) (shiftRCoArgLeft sig c a) (shiftRCoArgLefts sig c as) eq

-- | 'shiftRCoArgRight' on a list.
shiftRCoArgRights ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (as :: List RArg) ->
    rcoArgRights sig as :~: Just ts ->
    rcoArgRights sig (shiftRArgs c as) :~: Just (shiftTys c ts)
shiftRCoArgRights _ _ [] Refl = Refl
shiftRCoArgRights sig c (a : as) eq =
    shiftConsEnd c (rcoArgRight sig a) (rcoArgRights sig as) (shiftRCoArgRight sig c a) (shiftRCoArgRights sig c as) eq

-- | Newtype representation case of 'shiftRCoRight'.
shiftNewRepDecl ::
    forall t.
    foreach (c :: Nat) (ts :: List Ty) (m :: Maybe Decl) ->
    newRepDecl m ts :~: Just t ->
    newRepDecl m (shiftTys c ts) :~: Just (shiftTy c t)
shiftNewRepDecl _ _ Nothing eq = case eq of {}
shiftNewRepDecl _ _ (Just (MkDecl _ _)) eq = case eq of {}
shiftNewRepDecl c ts (Just (MkNewDecl _ rep)) Refl = case shiftParamsU c ts rep of
    Refl -> Refl

-- | Arrow case of the shift lemmas.
shiftArrEnd ::
    forall m1' m2' t.
    foreach (c :: Nat) (m1 :: Maybe Ty) (m2 :: Maybe Ty) ->
    (forall u. m1 :~: Just u -> m1' :~: Just (shiftTy c u)) ->
    (forall v. m2 :~: Just v -> m2' :~: Just (shiftTy c v)) ->
    arrEnd m1 m2 :~: Just t ->
    arrEnd m1' m2' :~: Just (shiftTy c t)
shiftArrEnd _ Nothing _ _ _ eq = case eq of {}
shiftArrEnd _ (Just _) Nothing _ _ eq = case eq of {}
shiftArrEnd _ (Just _) (Just _) f g Refl = case f Refl of
    Refl -> case g Refl of
        Refl -> Refl

-- | Universal case of the shift lemmas.
shiftAllEnd ::
    forall m' t.
    foreach (k :: Kind) (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy (Succ c) u)) ->
    allEnd k m :~: Just t ->
    allEnd k m' :~: Just (shiftTy c t)
shiftAllEnd _ _ Nothing _ eq = case eq of {}
shiftAllEnd _ _ (Just _) f Refl = case f Refl of
    Refl -> Refl

-- | Dependent function case of the shift lemmas.
shiftPiEnd ::
    forall m' t.
    foreach (a :: Ty) (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy (Succ c) u)) ->
    piEnd a m :~: Just t ->
    piEnd (shiftTy c a) m' :~: Just (shiftTy c t)
shiftPiEnd _ _ Nothing _ eq = case eq of {}
shiftPiEnd _ _ (Just _) f Refl = case f Refl of
    Refl -> Refl

-- | Domain case of the shift lemmas.
shiftDomEnd ::
    forall m' t.
    foreach (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    domEnd m :~: Just t ->
    domEnd m' :~: Just (shiftTy c t)
shiftDomEnd _ Nothing _ eq = case eq of {}
shiftDomEnd c (Just u) f eq = case f Refl of
    Refl -> shiftDomArg c u eq

-- | See 'shiftDomEnd'.
shiftDomArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    domArg u :~: Just t ->
    domArg (shiftTy c u) :~: Just (shiftTy c t)
shiftDomArg _ (TArr _ _) Refl = Refl
shiftDomArg _ (TVar _) eq = case eq of {}
shiftDomArg _ (TAll _ _) eq = case eq of {}
shiftDomArg _ (TPi _ _) eq = case eq of {}
shiftDomArg _ (TCoArr _ _ _) eq = case eq of {}
shiftDomArg _ (TCon _ _) eq = case eq of {}
shiftDomArg _ (TPro _ _ _) eq = case eq of {}
shiftDomArg _ (TTm _) eq = case eq of {}

-- | Codomain case of the shift lemmas.
shiftCodEnd ::
    forall m' t.
    foreach (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    codEnd m :~: Just t ->
    codEnd m' :~: Just (shiftTy c t)
shiftCodEnd _ Nothing _ eq = case eq of {}
shiftCodEnd c (Just u) f eq = case f Refl of
    Refl -> shiftCodArg c u eq

-- | See 'shiftCodEnd'.
shiftCodArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    codArg u :~: Just t ->
    codArg (shiftTy c u) :~: Just (shiftTy c t)
shiftCodArg _ (TArr _ _) Refl = Refl
shiftCodArg _ (TVar _) eq = case eq of {}
shiftCodArg _ (TAll _ _) eq = case eq of {}
shiftCodArg _ (TPi _ _) eq = case eq of {}
shiftCodArg _ (TCoArr _ _ _) eq = case eq of {}
shiftCodArg _ (TCon _ _) eq = case eq of {}
shiftCodArg _ (TPro _ _ _) eq = case eq of {}
shiftCodArg _ (TTm _) eq = case eq of {}

-- | Instantiation case of the shift lemmas.
shiftInstEnd ::
    forall m' t.
    foreach (c :: Nat) (arg :: Ty) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    instEnd arg m :~: Just t ->
    instEnd (shiftTy c arg) m' :~: Just (shiftTy c t)
shiftInstEnd _ _ Nothing _ eq = case eq of {}
shiftInstEnd c arg (Just u) f eq = case f Refl of
    Refl -> shiftInstArg c arg u eq

-- | See 'shiftInstEnd'.
shiftInstArg ::
    forall t.
    foreach (c :: Nat) (arg :: Ty) (u :: Ty) ->
    instArg arg u :~: Just t ->
    instArg (shiftTy c arg) (shiftTy c u) :~: Just (shiftTy c t)
shiftInstArg c arg (TAll _ b) Refl = case shiftInstTy Zero c LeZero (typeRepl arg) b of
    Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) (unreflect arg) of
        Refl -> case shiftUnreflect c arg of
            Refl -> Refl
shiftInstArg _ _ (TVar _) eq = case eq of {}
shiftInstArg _ _ (TArr _ _) eq = case eq of {}
shiftInstArg _ _ (TPi _ _) eq = case eq of {}
shiftInstArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftInstArg _ _ (TCon _ _) eq = case eq of {}
shiftInstArg _ _ (TPro _ _ _) eq = case eq of {}
shiftInstArg _ _ (TTm _) eq = case eq of {}

-- | Dependent function domain case of the shift lemmas.
shiftPiDomEnd ::
    forall m' t.
    foreach (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    piDomEnd m :~: Just t ->
    piDomEnd m' :~: Just (shiftTy c t)
shiftPiDomEnd _ Nothing _ eq = case eq of {}
shiftPiDomEnd c (Just u) f eq = case f Refl of
    Refl -> shiftPiDomArg c u eq

-- | See 'shiftPiDomEnd'.
shiftPiDomArg ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    piDomArg u :~: Just t ->
    piDomArg (shiftTy c u) :~: Just (shiftTy c t)
shiftPiDomArg _ (TPi _ _) Refl = Refl
shiftPiDomArg _ (TVar _) eq = case eq of {}
shiftPiDomArg _ (TArr _ _) eq = case eq of {}
shiftPiDomArg _ (TAll _ _) eq = case eq of {}
shiftPiDomArg _ (TCoArr _ _ _) eq = case eq of {}
shiftPiDomArg _ (TCon _ _) eq = case eq of {}
shiftPiDomArg _ (TPro _ _ _) eq = case eq of {}
shiftPiDomArg _ (TTm _) eq = case eq of {}

-- | Left dependent instantiation case of the shift lemmas.
shiftInstRLeftEnd ::
    forall m' t.
    foreach (c :: Nat) (r :: RCo) (e :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    instRLeftEnd r e m :~: Just t ->
    instRLeftEnd (shiftRCo c r) (shiftE c e) m' :~: Just (shiftTy c t)
shiftInstRLeftEnd _ _ _ Nothing _ eq = case eq of {}
shiftInstRLeftEnd c r e (Just u) f eq = case f Refl of
    Refl -> shiftInstRLeftArg c r e u eq

-- | See 'shiftInstRLeftEnd'.
shiftInstRLeftArg ::
    forall t.
    foreach (c :: Nat) (r :: RCo) (e :: Expr) (u :: Ty) ->
    instRLeftArg r e u :~: Just t ->
    instRLeftArg (shiftRCo c r) (shiftE c e) (shiftTy c u) :~: Just (shiftTy c t)
shiftInstRLeftArg c r e (TPi _ b) Refl =
    case shiftInstTy Zero c LeZero (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b of
        Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) (ECastR e (RCoSym (RCoPiDom r))) of
            Refl -> Refl
shiftInstRLeftArg _ _ _ (TVar _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TArr _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TAll _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TCon _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TPro _ _ _) eq = case eq of {}
shiftInstRLeftArg _ _ _ (TTm _) eq = case eq of {}

-- | Right dependent instantiation case of the shift lemmas.
shiftInstRRightEnd ::
    forall m' t.
    foreach (c :: Nat) (e :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    instRRightEnd e m :~: Just t ->
    instRRightEnd (shiftE c e) m' :~: Just (shiftTy c t)
shiftInstRRightEnd _ _ Nothing _ eq = case eq of {}
shiftInstRRightEnd c e (Just u) f eq = case f Refl of
    Refl -> shiftInstRRightArg c e u eq

-- | See 'shiftInstRRightEnd'.
shiftInstRRightArg ::
    forall t.
    foreach (c :: Nat) (e :: Expr) (u :: Ty) ->
    instRRightArg e u :~: Just t ->
    instRRightArg (shiftE c e) (shiftTy c u) :~: Just (shiftTy c t)
shiftInstRRightArg c e (TPi _ b) Refl = case shiftInstTy Zero c LeZero (termRepl e) b of
    Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) e of
        Refl -> Refl
shiftInstRRightArg _ _ (TVar _) eq = case eq of {}
shiftInstRRightArg _ _ (TArr _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TAll _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TCon _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TPro _ _ _) eq = case eq of {}
shiftInstRRightArg _ _ (TTm _) eq = case eq of {}

-- | Left coercion instantiation case of the shift lemmas.
shiftCoInstLeftEnd ::
    forall m' t.
    foreach (c :: Nat) (r :: RCo) (co :: Co) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    coInstLeftEnd r co m :~: Just t ->
    coInstLeftEnd (shiftRCo c r) (shiftCo c co) m' :~: Just (shiftTy c t)
shiftCoInstLeftEnd _ _ _ Nothing _ eq = case eq of {}
shiftCoInstLeftEnd c r co (Just u) f eq = case f Refl of
    Refl -> shiftCoInstLeftArg c r co u eq

-- | See 'shiftCoInstLeftEnd'.
shiftCoInstLeftArg ::
    forall t.
    foreach (c :: Nat) (r :: RCo) (co :: Co) (u :: Ty) ->
    coInstLeftArg r co u :~: Just t ->
    coInstLeftArg (shiftRCo c r) (shiftCo c co) (shiftTy c u) :~: Just (shiftTy c t)
shiftCoInstLeftArg c r co (TCoArr _ _ b) Refl =
    case shiftInstTy Zero c LeZero (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b of
        Refl -> Refl
shiftCoInstLeftArg _ _ _ (TVar _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TArr _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TAll _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TPi _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TCon _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TPro _ _ _) eq = case eq of {}
shiftCoInstLeftArg _ _ _ (TTm _) eq = case eq of {}

-- | Right coercion instantiation case of the shift lemmas.
shiftCoInstRightEnd ::
    forall m' t.
    foreach (c :: Nat) (co :: Co) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    coInstRightEnd co m :~: Just t ->
    coInstRightEnd (shiftCo c co) m' :~: Just (shiftTy c t)
shiftCoInstRightEnd _ _ Nothing _ eq = case eq of {}
shiftCoInstRightEnd c co (Just u) f eq = case f Refl of
    Refl -> shiftCoInstRightArg c co u eq

-- | See 'shiftCoInstRightEnd'.
shiftCoInstRightArg ::
    forall t.
    foreach (c :: Nat) (co :: Co) (u :: Ty) ->
    coInstRightArg co u :~: Just t ->
    coInstRightArg (shiftCo c co) (shiftTy c u) :~: Just (shiftTy c t)
shiftCoInstRightArg c co (TCoArr _ _ b) Refl = case shiftInstTy Zero c LeZero (coerRepl co) b of
    Refl -> Refl
shiftCoInstRightArg _ _ (TVar _) eq = case eq of {}
shiftCoInstRightArg _ _ (TArr _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TAll _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TPi _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TCon _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TPro _ _ _) eq = case eq of {}
shiftCoInstRightArg _ _ (TTm _) eq = case eq of {}

-- | Left coercion-arrow endpoint case of the shift lemmas.
shiftCoArrEndL ::
    forall m' t.
    foreach (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    coArrEndL m :~: Just t ->
    coArrEndL m' :~: Just (shiftTy c t)
shiftCoArrEndL _ Nothing _ eq = case eq of {}
shiftCoArrEndL c (Just u) f eq = case f Refl of
    Refl -> shiftCoArrArgL c u eq

-- | See 'shiftCoArrEndL'.
shiftCoArrArgL ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    coArrArgL u :~: Just t ->
    coArrArgL (shiftTy c u) :~: Just (shiftTy c t)
shiftCoArrArgL _ (TCoArr _ _ _) Refl = Refl
shiftCoArrArgL _ (TVar _) eq = case eq of {}
shiftCoArrArgL _ (TArr _ _) eq = case eq of {}
shiftCoArrArgL _ (TAll _ _) eq = case eq of {}
shiftCoArrArgL _ (TPi _ _) eq = case eq of {}
shiftCoArrArgL _ (TCon _ _) eq = case eq of {}
shiftCoArrArgL _ (TPro _ _ _) eq = case eq of {}
shiftCoArrArgL _ (TTm _) eq = case eq of {}

-- | Right coercion-arrow endpoint case of the shift lemmas.
shiftCoArrEndR ::
    forall m' t.
    foreach (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    coArrEndR m :~: Just t ->
    coArrEndR m' :~: Just (shiftTy c t)
shiftCoArrEndR _ Nothing _ eq = case eq of {}
shiftCoArrEndR c (Just u) f eq = case f Refl of
    Refl -> shiftCoArrArgR c u eq

-- | See 'shiftCoArrEndR'.
shiftCoArrArgR ::
    forall t.
    foreach (c :: Nat) (u :: Ty) ->
    coArrArgR u :~: Just t ->
    coArrArgR (shiftTy c u) :~: Just (shiftTy c t)
shiftCoArrArgR _ (TCoArr _ _ _) Refl = Refl
shiftCoArrArgR _ (TVar _) eq = case eq of {}
shiftCoArrArgR _ (TArr _ _) eq = case eq of {}
shiftCoArrArgR _ (TAll _ _) eq = case eq of {}
shiftCoArrArgR _ (TPi _ _) eq = case eq of {}
shiftCoArrArgR _ (TCon _ _) eq = case eq of {}
shiftCoArrArgR _ (TPro _ _ _) eq = case eq of {}
shiftCoArrArgR _ (TTm _) eq = case eq of {}

-- | 'shiftCoLeft' on each coercion of a list.
shiftCoLefts ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (kos :: List Co) ->
    coLefts sig kos :~: Just ts ->
    coLefts sig (shiftCos c kos) :~: Just (shiftTys c ts)
shiftCoLefts _ _ [] Refl = Refl
shiftCoLefts sig c (co : kos) eq =
    shiftConsEnd c (coLeft sig co) (coLefts sig kos) (shiftCoLeft sig c co) (shiftCoLefts sig c kos) eq

-- | 'shiftCoRight' on each coercion of a list.
shiftCoRights ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (kos :: List Co) ->
    coRights sig kos :~: Just ts ->
    coRights sig (shiftCos c kos) :~: Just (shiftTys c ts)
shiftCoRights _ _ [] Refl = Refl
shiftCoRights sig c (co : kos) eq =
    shiftConsEnd c (coRight sig co) (coRights sig kos) (shiftCoRight sig c co) (shiftCoRights sig c kos) eq

{- | The list case of the shift lemmas: the two parts of 'consEnd', with the
lemmas for each part.
-}
shiftConsEnd ::
    forall m2' m1' ts.
    foreach (c :: Nat) (m1 :: Maybe Ty) (m2 :: Maybe (List Ty)) ->
    (forall u. m1 :~: Just u -> m1' :~: Just (shiftTy c u)) ->
    (forall us. m2 :~: Just us -> m2' :~: Just (shiftTys c us)) ->
    consEnd m1 m2 :~: Just ts ->
    consEnd m1' m2' :~: Just (shiftTys c ts)
shiftConsEnd _ Nothing _ _ _ eq = case eq of {}
shiftConsEnd _ (Just _) Nothing _ _ eq = case eq of {}
shiftConsEnd _ (Just _) (Just _) f g Refl = case f Refl of
    Refl -> case g Refl of
        Refl -> Refl

-- | The datatype case of the shift lemmas.
shiftConEnd ::
    forall m' t.
    foreach (d :: Nat) (c :: Nat) (m :: Maybe (List Ty)) ->
    (forall us. m :~: Just us -> m' :~: Just (shiftTys c us)) ->
    conEnd d m :~: Just t ->
    conEnd d m' :~: Just (shiftTy c t)
shiftConEnd _ _ Nothing _ eq = case eq of {}
shiftConEnd _ _ (Just _) f Refl = case f Refl of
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
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (f :: Expr) (ts :: List Ty) ->
    substTy c (cohRepl k0 e0) (reflect (applyArgs f (unreflects ts)))
        :~: reflect (applyArgs (substE c (cohRepl k0 e0) f) (unreflects (substTys c (cohRepl k0 e0) ts)))
substCall c k0 e0 ur f ts = case substReflect c k0 e0 (applyArgs f (unreflects ts)) of
    Refl -> case substApplyArgs c (cohRepl k0 e0) f (unreflects ts) of
        Refl -> case substUnreflects c k0 e0 ts ur of
            Refl -> Refl

-- | The call case of the shift lemmas.
shiftCallEnd ::
    forall m' t.
    foreach (f :: Expr) (c :: Nat) (m :: Maybe (List Ty)) ->
    (forall us. m :~: Just us -> m' :~: Just (shiftTys c us)) ->
    callEnd f m :~: Just t ->
    callEnd (shiftE c f) m' :~: Just (shiftTy c t)
shiftCallEnd _ _ Nothing _ eq = case eq of {}
shiftCallEnd f c (Just us) g Refl = case g Refl of
    Refl -> case shiftReflect c (applyArgs f (unreflects us)) of
        Refl -> case shiftApplyArgs c f (unreflects us) of
            Refl -> case shiftUnreflects c us of
                Refl -> Refl

-- | The promoted constructor case of the shift lemmas.
shiftProEnd ::
    forall m' t.
    foreach (d :: Nat) (i :: Nat) (c :: Nat) (m :: Maybe (List Ty)) ->
    (forall us. m :~: Just us -> m' :~: Just (shiftTys c us)) ->
    proEnd d i m :~: Just t ->
    proEnd d i m' :~: Just (shiftTy c t)
shiftProEnd _ _ _ Nothing _ eq = case eq of {}
shiftProEnd _ _ _ (Just _) f Refl = case f Refl of
    Refl -> Refl

-- | The decomposition case of the shift lemmas.
shiftNthEnd ::
    forall m' t.
    foreach (c :: Nat) (k :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    nthEnd k m :~: Just t ->
    nthEnd k m' :~: Just (shiftTy c t)
shiftNthEnd _ _ Nothing _ eq = case eq of {}
shiftNthEnd c k (Just u) f eq = case f Refl of
    Refl -> shiftNthArg c k u eq

-- | See 'shiftNthEnd'.
shiftNthArg ::
    forall t.
    foreach (c :: Nat) (k :: Nat) (u :: Ty) ->
    nthArg k u :~: Just t ->
    nthArg k (shiftTy c u) :~: Just (shiftTy c t)
shiftNthArg c k (TCon _ us) eq = shiftNthMay c us k eq
shiftNthArg c k (TPro _ _ us) eq = shiftNthMay c us k eq
shiftNthArg _ _ (TVar _) eq = case eq of {}
shiftNthArg _ _ (TArr _ _) eq = case eq of {}
shiftNthArg _ _ (TAll _ _) eq = case eq of {}
shiftNthArg _ _ (TPi _ _) eq = case eq of {}
shiftNthArg _ _ (TCoArr _ _ _) eq = case eq of {}
shiftNthArg _ _ (TTm _) eq = case eq of {}

-- | A shift moves into the environment entries of a telescope.
shiftEnvTys ::
    foreach (c :: Nat) (slots :: List Slot) (xs :: List Ty) (es :: List Expr) ->
    envTys slots (shiftTys c xs) (shiftEs c es) :~: shiftTys c (envTys slots xs es)
shiftEnvTys _ [] _ _ = Refl
shiftEnvTys c (SEx _ : slots) (_ : xs) es = case shiftEnvTys c slots xs es of
    Refl -> Refl
shiftEnvTys _ (SEx _ : _) [] _ = Refl
shiftEnvTys c (SEq _ : slots) xs es = shiftEnvTys c slots xs es
shiftEnvTys c (SRField _ : slots) xs (e : es) = case shiftReflect c e of
    Refl -> case shiftEnvTys c slots xs es of
        Refl -> Refl
shiftEnvTys _ (SRField _ : _) _ [] = Refl
shiftEnvTys c (SField _ : slots) xs (_ : es) = shiftEnvTys c slots xs es
shiftEnvTys _ (SField _ : _) _ [] = Refl

-- | A shift moves into a field type at arguments.
shiftParamsEnd ::
    forall t.
    foreach (c :: Nat) (ts :: List Ty) (m :: Maybe Ty) ->
    paramsEnd ts m :~: Just t ->
    paramsEnd (shiftTys c ts) m :~: Just (shiftTy c t)
shiftParamsEnd _ _ Nothing eq = case eq of {}
shiftParamsEnd c ts (Just f) Refl = case shiftParamsU c ts f of
    Refl -> Refl

-- | A shift moves into the environment entries of a constructor.
shiftEnvTysOf ::
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (c :: Nat) (xs :: List Ty) (es :: List Expr) ->
    envTysOf sig d j (shiftTys c xs) (shiftEs c es) :~: shiftTys c (envTysOf sig d j xs es)
shiftEnvTysOf [] _ _ _ _ _ = Refl
shiftEnvTysOf (MkDecl _ cs : _) Zero j c xs es = shiftEnvTysCons cs j c xs es
shiftEnvTysOf (MkNewDecl _ _ : _) Zero _ _ _ _ = Refl
shiftEnvTysOf (MkDecl _ _ : sig) (Succ d) j c xs es = shiftEnvTysOf sig d j c xs es
shiftEnvTysOf (MkNewDecl _ _ : sig) (Succ d) j c xs es = shiftEnvTysOf sig d j c xs es

-- | See 'shiftEnvTysOf'.
shiftEnvTysCons ::
    foreach (cs :: List Con) (j :: Nat) (c :: Nat) (xs :: List Ty) (es :: List Expr) ->
    envTysCons cs j (shiftTys c xs) (shiftEs c es) :~: shiftTys c (envTysCons cs j xs es)
shiftEnvTysCons [] _ _ _ _ = Refl
shiftEnvTysCons (MkCon slots : _) Zero c xs es = shiftEnvTys c slots xs es
shiftEnvTysCons (MkCon _ : cs) (Succ j) c xs es = shiftEnvTysCons cs j c xs es

-- | A shift moves into the environment entries at the pushed fields.
shiftEnvTysROf ::
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (c :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    envTysROf sig d j (shiftCo c co) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) :~: shiftTys c (envTysROf sig d j co xs kos es)
shiftEnvTysROf [] _ _ _ _ _ _ _ = Refl
shiftEnvTysROf (MkDecl _ cs : _) Zero j c co xs kos es = shiftEnvTysRCons cs Zero j c co xs kos es
shiftEnvTysROf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ = Refl
shiftEnvTysROf (MkDecl _ _ : sig) (Succ d) j c co xs kos es = shiftEnvTysROf sig d j c co xs kos es
shiftEnvTysROf (MkNewDecl _ _ : sig) (Succ d) j c co xs kos es = shiftEnvTysROf sig d j c co xs kos es

-- | See 'shiftEnvTysROf'.
shiftEnvTysRCons ::
    foreach (cs :: List Con) (j :: Nat) (i :: Nat) (c :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    envTysRCons cs j i (shiftCo c co) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) :~: shiftTys c (envTysRCons cs j i co xs kos es)
shiftEnvTysRCons [] _ _ _ _ _ _ _ = Refl
shiftEnvTysRCons (MkCon slots : _) j Zero c co xs kos es = case shiftPushEsOrd c (slotOrder slots) j co xs Zero kos es kos es of
    Refl -> case shiftEnvTys c slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es) of
        Refl -> Refl
shiftEnvTysRCons (MkCon _ : cs) j (Succ i) c co xs kos es = shiftEnvTysRCons cs (Succ j) i c co xs kos es

-- | The field case of the shift lemmas.
shiftFieldEnd ::
    forall m' t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (es :: List Expr) (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    fieldEnd sig j k xs es m :~: Just t ->
    fieldEnd sig j k (shiftTys c xs) (shiftEs c es) m' :~: Just (shiftTy c t)
shiftFieldEnd _ _ _ _ _ _ Nothing _ eq = case eq of {}
shiftFieldEnd sig j k xs es c (Just u) f eq = case f Refl of
    Refl -> shiftFieldArg sig j k xs es c u eq

-- | See 'shiftFieldEnd'.
shiftFieldArg ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (es :: List Expr) (c :: Nat) (u :: Ty) ->
    fieldArg sig j k xs es u :~: Just t ->
    fieldArg sig j k (shiftTys c xs) (shiftEs c es) (shiftTy c u) :~: Just (shiftTy c t)
shiftFieldArg sig j k xs es c (TCon d ts) eq = case shiftAppendTys c ts (envTysOf sig d j xs es) of
    Refl -> case shiftEnvTysOf sig d j c xs es of
        Refl -> shiftParamsEnd c (appendTys ts (envTysOf sig d j xs es)) (fieldOf sig d j k) eq
shiftFieldArg _ _ _ _ _ _ (TVar _) eq = case eq of {}
shiftFieldArg _ _ _ _ _ _ (TArr _ _) eq = case eq of {}
shiftFieldArg _ _ _ _ _ _ (TAll _ _) eq = case eq of {}
shiftFieldArg _ _ _ _ _ _ (TPi _ _) eq = case eq of {}
shiftFieldArg _ _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
shiftFieldArg _ _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
shiftFieldArg _ _ _ _ _ _ (TTm _) eq = case eq of {}

-- | The right field case of the shift lemmas.
shiftFieldEndR ::
    forall m' t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    fieldEndR sig j k co xs kos es m :~: Just t ->
    fieldEndR sig j k (shiftCo c co) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) m' :~: Just (shiftTy c t)
shiftFieldEndR _ _ _ _ _ _ _ _ Nothing _ eq = case eq of {}
shiftFieldEndR sig j k co xs kos es c (Just u) f eq = case f Refl of
    Refl -> shiftFieldArgR sig j k co xs kos es c u eq

-- | See 'shiftFieldEndR'.
shiftFieldArgR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (c :: Nat) (u :: Ty) ->
    fieldArgR sig j k co xs kos es u :~: Just t ->
    fieldArgR sig j k (shiftCo c co) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) (shiftTy c u) :~: Just (shiftTy c t)
shiftFieldArgR sig j k co xs kos es c (TCon d ts) eq = case shiftAppendTys c ts (envTysROf sig d j co xs kos es) of
    Refl -> case shiftEnvTysROf sig d j c co xs kos es of
        Refl -> shiftParamsEnd c (appendTys ts (envTysROf sig d j co xs kos es)) (fieldOf sig d j k) eq
shiftFieldArgR _ _ _ _ _ _ _ _ (TVar _) eq = case eq of {}
shiftFieldArgR _ _ _ _ _ _ _ _ (TArr _ _) eq = case eq of {}
shiftFieldArgR _ _ _ _ _ _ _ _ (TAll _ _) eq = case eq of {}
shiftFieldArgR _ _ _ _ _ _ _ _ (TPi _ _) eq = case eq of {}
shiftFieldArgR _ _ _ _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
shiftFieldArgR _ _ _ _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
shiftFieldArgR _ _ _ _ _ _ _ _ (TTm _) eq = case eq of {}

-- | A shift moves into the environment entries at the representationally pushed fields.
shiftEnvTysRROf ::
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (c :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    envTysRROf sig d j (shiftRCo c rco) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) :~: shiftTys c (envTysRROf sig d j rco xs kos es)
shiftEnvTysRROf [] _ _ _ _ _ _ _ = Refl
shiftEnvTysRROf (MkDecl _ cs : _) Zero j c rco xs kos es = shiftEnvTysRRCons cs Zero j c rco xs kos es
shiftEnvTysRROf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ = Refl
shiftEnvTysRROf (MkDecl _ _ : sig) (Succ d) j c rco xs kos es = shiftEnvTysRROf sig d j c rco xs kos es
shiftEnvTysRROf (MkNewDecl _ _ : sig) (Succ d) j c rco xs kos es = shiftEnvTysRROf sig d j c rco xs kos es

-- | See 'shiftEnvTysRROf'.
shiftEnvTysRRCons ::
    foreach (cs :: List Con) (j :: Nat) (i :: Nat) (c :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    envTysRRCons cs j i (shiftRCo c rco) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) :~: shiftTys c (envTysRRCons cs j i rco xs kos es)
shiftEnvTysRRCons [] _ _ _ _ _ _ _ = Refl
shiftEnvTysRRCons (MkCon slots : _) j Zero c rco xs kos es = case shiftPushEsOrdR c (slotOrder slots) j rco xs Zero kos es kos es of
    Refl -> case shiftEnvTys c slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es) of
        Refl -> Refl
shiftEnvTysRRCons (MkCon _ : cs) j (Succ i) c rco xs kos es = shiftEnvTysRRCons cs (Succ j) i c rco xs kos es

-- | The representational right field case of the shift lemmas.
shiftFieldEndRR ::
    forall m' t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (c :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (shiftTy c u)) ->
    fieldEndRR sig j k rco xs kos es m :~: Just t ->
    fieldEndRR sig j k (shiftRCo c rco) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) m' :~: Just (shiftTy c t)
shiftFieldEndRR _ _ _ _ _ _ _ _ Nothing _ eq = case eq of {}
shiftFieldEndRR sig j k rco xs kos es c (Just u) f eq = case f Refl of
    Refl -> shiftFieldArgRR sig j k rco xs kos es c u eq

-- | See 'shiftFieldEndRR'.
shiftFieldArgRR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (c :: Nat) (u :: Ty) ->
    fieldArgRR sig j k rco xs kos es u :~: Just t ->
    fieldArgRR sig j k (shiftRCo c rco) (shiftTys c xs) (shiftCos c kos) (shiftEs c es) (shiftTy c u) :~: Just (shiftTy c t)
shiftFieldArgRR sig j k rco xs kos es c (TCon d ts) eq = case shiftAppendTys c ts (envTysRROf sig d j rco xs kos es) of
    Refl -> case shiftEnvTysRROf sig d j c rco xs kos es of
        Refl -> shiftParamsEnd c (appendTys ts (envTysRROf sig d j rco xs kos es)) (fieldOf sig d j k) eq
shiftFieldArgRR _ _ _ _ _ _ _ _ (TVar _) eq = case eq of {}
shiftFieldArgRR _ _ _ _ _ _ _ _ (TArr _ _) eq = case eq of {}
shiftFieldArgRR _ _ _ _ _ _ _ _ (TAll _ _) eq = case eq of {}
shiftFieldArgRR _ _ _ _ _ _ _ _ (TPi _ _) eq = case eq of {}
shiftFieldArgRR _ _ _ _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
shiftFieldArgRR _ _ _ _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
shiftFieldArgRR _ _ _ _ _ _ _ _ (TTm _) eq = case eq of {}

-- | A substitution moves into the environment entries of a telescope.
substEnvTys ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (slots :: List Slot) (xs :: List Ty) (es :: List Expr) ->
    envTys slots (substTys c (cohRepl k0 e0) xs) (substEs c (cohRepl k0 e0) es) :~: substTys c (cohRepl k0 e0) (envTys slots xs es)
substEnvTys _ _ _ [] _ _ = Refl
substEnvTys c k0 e0 (SEx _ : slots) (_ : xs) es = case substEnvTys c k0 e0 slots xs es of
    Refl -> Refl
substEnvTys _ _ _ (SEx _ : _) [] _ = Refl
substEnvTys c k0 e0 (SEq _ : slots) xs es = substEnvTys c k0 e0 slots xs es
substEnvTys c k0 e0 (SRField _ : slots) xs (e : es) = case substReflect c k0 e0 e of
    Refl -> case substEnvTys c k0 e0 slots xs es of
        Refl -> Refl
substEnvTys _ _ _ (SRField _ : _) _ [] = Refl
substEnvTys c k0 e0 (SField _ : slots) xs (_ : es) = substEnvTys c k0 e0 slots xs es
substEnvTys _ _ _ (SField _ : _) _ [] = Refl

{- | A coherent substitution moves into the left type of a coercion, when it exists. The
lemmas on 'coLeft' and 'coRight' take the computed results as retained
arguments with an equation, so that no proof matches on a call.
-}
substCoLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (co :: Co) ->
    coLeft sig co :~: Just t ->
    coLeft sig (substCo c (cohRepl k0 e0) co) :~: Just (substTy c (cohRepl k0 e0) t)
substCoLeft _ _ _ _ _ (CoVar _) eq = case eq of {}
substCoLeft _ _ _ _ _ (CoRefl _) Refl = Refl
substCoLeft sig c k0 e0 ur (CoSym co) eq = substCoRight sig c k0 e0 ur co eq
substCoLeft sig c k0 e0 ur (CoTrans c1 _) eq = substCoLeft sig c k0 e0 ur c1 eq
substCoLeft sig c k0 e0 ur (CoCon d kos) eq = substConEnd d c k0 e0 (coLefts sig kos) (substCoLefts sig c k0 e0 ur kos) eq
substCoLeft sig c k0 e0 ur (CoPro d i kos) eq = substProEnd d i c k0 e0 (coLefts sig kos) (substCoLefts sig c k0 e0 ur kos) eq
substCoLeft _ _ _ _ _ (CoStep _ _) Refl = Refl
substCoLeft sig c k0 e0 ur (CoNth k co) eq = substNthEnd c k0 e0 k (coLeft sig co) (substCoLeft sig c k0 e0 ur co) eq
substCoLeft sig c k0 e0 ur (CoField j k xs kos es co) eq = substFieldEnd sig j k xs es c k0 e0 (coLeft sig co) (substCoLeft sig c k0 e0 ur co) eq
substCoLeft sig c k0 e0 ur (CoCall f kos) eq = substCallEnd f c k0 e0 ur (coLefts sig kos) (substCoLefts sig c k0 e0 ur kos) eq
substCoLeft sig c k0 e0 ur (CoFieldR j k xs _ es rco) eq = substFieldEnd sig j k xs es c k0 e0 (rcoLeft sig rco) (substRCoLeft sig c k0 e0 ur rco) eq
substCoLeft sig c k0 e0 ur (CoCoArrL rco) eq = substCoArrEndL c k0 e0 (rcoLeft sig rco) (substRCoLeft sig c k0 e0 ur rco) eq
substCoLeft sig c k0 e0 ur (CoCoArrR rco) eq = substCoArrEndR c k0 e0 (rcoLeft sig rco) (substRCoLeft sig c k0 e0 ur rco) eq

-- | See 'substCoLeft'.
substCoRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (co :: Co) ->
    coRight sig co :~: Just t ->
    coRight sig (substCo c (cohRepl k0 e0) co) :~: Just (substTy c (cohRepl k0 e0) t)
substCoRight _ _ _ _ _ (CoVar _) eq = case eq of {}
substCoRight _ _ _ _ _ (CoRefl _) Refl = Refl
substCoRight sig c k0 e0 ur (CoSym co) eq = substCoLeft sig c k0 e0 ur co eq
substCoRight sig c k0 e0 ur (CoTrans _ c2) eq = substCoRight sig c k0 e0 ur c2 eq
substCoRight sig c k0 e0 ur (CoCon d kos) eq = substConEnd d c k0 e0 (coRights sig kos) (substCoRights sig c k0 e0 ur kos) eq
substCoRight sig c k0 e0 ur (CoPro d i kos) eq = substProEnd d i c k0 e0 (coRights sig kos) (substCoRights sig c k0 e0 ur kos) eq
substCoRight _ c k0 e0 ur (CoStep _ e') Refl = case substReflect c k0 e0 e' of
    Refl -> Refl
substCoRight sig c k0 e0 ur (CoNth k co) eq = substNthEnd c k0 e0 k (coRight sig co) (substCoRight sig c k0 e0 ur co) eq
substCoRight sig c k0 e0 ur (CoField j k xs kos es co) eq = substFieldEndR sig j k co xs kos es c k0 e0 (coRight sig co) (substCoRight sig c k0 e0 ur co) eq
substCoRight sig c k0 e0 ur (CoCall f kos) eq = substCallEnd f c k0 e0 ur (coRights sig kos) (substCoRights sig c k0 e0 ur kos) eq
substCoRight sig c k0 e0 ur (CoFieldR j k xs kos es rco) eq = substFieldEndRR sig j k rco xs kos es c k0 e0 (rcoRight sig rco) (substRCoRight sig c k0 e0 ur rco) eq
substCoRight sig c k0 e0 ur (CoCoArrL rco) eq = substCoArrEndL c k0 e0 (rcoRight sig rco) (substRCoRight sig c k0 e0 ur rco) eq
substCoRight sig c k0 e0 ur (CoCoArrR rco) eq = substCoArrEndR c k0 e0 (rcoRight sig rco) (substRCoRight sig c k0 e0 ur rco) eq

-- | Shifting preserves canonical unreflection.
shiftUR ::
    foreach (c :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    unreflect (reflect (shiftE c e0)) :~: shiftE c e0
shiftUR c e0 ur = case shiftReflect c e0 of
    Refl -> case shiftUnreflect c (reflect e0) of
        Refl -> case ur of
            Refl -> Refl

-- | A coherent substitution moves into the left type of a representational coercion.
substRCoLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (rco :: RCo) ->
    rcoLeft sig rco :~: Just t ->
    rcoLeft sig (substRCo c (cohRepl k0 e0) rco) :~: Just (substTy c (cohRepl k0 e0) t)
substRCoLeft _ _ _ _ _ (RCoRefl _) Refl = Refl
substRCoLeft sig c k0 e0 ur (RCoSym r) eq = substRCoRight sig c k0 e0 ur r eq
substRCoLeft sig c k0 e0 ur (RCoTrans r1 _) eq = substRCoLeft sig c k0 e0 ur r1 eq
substRCoLeft sig c k0 e0 ur (RCoSub co) eq = substCoLeft sig c k0 e0 ur co eq
substRCoLeft _ _ _ _ _ (RCoNew _ _) Refl = Refl
substRCoLeft sig c k0 e0 ur (RCoArr r1 r2) eq = substArrEnd c k0 e0 (rcoLeft sig r1) (rcoLeft sig r2) (substRCoLeft sig c k0 e0 ur r1) (substRCoLeft sig c k0 e0 ur r2) eq
substRCoLeft sig c k0 e0 ur (RCoAll k r) eq = case shiftCohRepl Zero k0 e0 of
    Refl -> substAllEnd k c k0 e0 (rcoLeft sig r) (substRCoLeft sig (Succ c) (shiftCo Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r) eq
substRCoLeft sig c k0 e0 ur (RCoPi a r) eq = case shiftCohRepl Zero k0 e0 of
    Refl -> substPiEnd a c k0 e0 (rcoLeft sig r) (substRCoLeft sig (Succ c) (shiftCo Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r) eq
substRCoLeft sig c k0 e0 ur (RCoCon d rargs) eq = substConEnd d c k0 e0 (rcoArgLefts sig rargs) (substRCoArgLefts sig c k0 e0 ur rargs) eq
substRCoLeft sig c k0 e0 ur (RCoDom r) eq = substDomEnd c k0 e0 (rcoLeft sig r) (substRCoLeft sig c k0 e0 ur r) eq
substRCoLeft sig c k0 e0 ur (RCoCod r) eq = substCodEnd c k0 e0 (rcoLeft sig r) (substRCoLeft sig c k0 e0 ur r) eq
substRCoLeft sig c k0 e0 ur (RCoInst r t) eq = substInstEnd c k0 e0 ur t (rcoLeft sig r) (substRCoLeft sig c k0 e0 ur r) eq
substRCoLeft sig c k0 e0 ur (RCoPiDom r) eq = substPiDomEnd c k0 e0 (rcoLeft sig r) (substRCoLeft sig c k0 e0 ur r) eq
substRCoLeft sig c k0 e0 ur (RCoInstR r e) eq = substInstRLeftEnd c k0 e0 r e (rcoLeft sig r) (substRCoLeft sig c k0 e0 ur r) eq
substRCoLeft sig c k0 e0 ur (RCoCoInst r co) eq = substCoInstLeftEnd c k0 e0 r co (rcoLeft sig r) (substRCoLeft sig c k0 e0 ur r) eq
substRCoLeft sig c k0 e0 ur (RCoField j k xs _ es r) eq = substFieldEnd sig j k xs es c k0 e0 (rcoLeft sig r) (substRCoLeft sig c k0 e0 ur r) eq

-- | A coherent substitution moves into the right type of a representational coercion.
substRCoRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (rco :: RCo) ->
    rcoRight sig rco :~: Just t ->
    rcoRight sig (substRCo c (cohRepl k0 e0) rco) :~: Just (substTy c (cohRepl k0 e0) t)
substRCoRight _ _ _ _ _ (RCoRefl _) Refl = Refl
substRCoRight sig c k0 e0 ur (RCoSym r) eq = substRCoLeft sig c k0 e0 ur r eq
substRCoRight sig c k0 e0 ur (RCoTrans _ r2) eq = substRCoRight sig c k0 e0 ur r2 eq
substRCoRight sig c k0 e0 ur (RCoSub co) eq = substCoRight sig c k0 e0 ur co eq
substRCoRight sig c k0 e0 _ (RCoNew d ts) eq = substNewRepDecl c k0 e0 ts (nthMay sig d) eq
substRCoRight sig c k0 e0 ur (RCoArr r1 r2) eq = substArrEnd c k0 e0 (rcoRight sig r1) (rcoRight sig r2) (substRCoRight sig c k0 e0 ur r1) (substRCoRight sig c k0 e0 ur r2) eq
substRCoRight sig c k0 e0 ur (RCoAll k r) eq = case shiftCohRepl Zero k0 e0 of
    Refl -> substAllEnd k c k0 e0 (rcoRight sig r) (substRCoRight sig (Succ c) (shiftCo Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r) eq
substRCoRight sig c k0 e0 ur (RCoPi a r) eq = case shiftCohRepl Zero k0 e0 of
    Refl -> substPiEnd a c k0 e0 (rcoRight sig r) (substRCoRight sig (Succ c) (shiftCo Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) r) eq
substRCoRight sig c k0 e0 ur (RCoCon d rargs) eq = substConEnd d c k0 e0 (rcoArgRights sig rargs) (substRCoArgRights sig c k0 e0 ur rargs) eq
substRCoRight sig c k0 e0 ur (RCoDom r) eq = substDomEnd c k0 e0 (rcoRight sig r) (substRCoRight sig c k0 e0 ur r) eq
substRCoRight sig c k0 e0 ur (RCoCod r) eq = substCodEnd c k0 e0 (rcoRight sig r) (substRCoRight sig c k0 e0 ur r) eq
substRCoRight sig c k0 e0 ur (RCoInst r t) eq = substInstEnd c k0 e0 ur t (rcoRight sig r) (substRCoRight sig c k0 e0 ur r) eq
substRCoRight sig c k0 e0 ur (RCoPiDom r) eq = substPiDomEnd c k0 e0 (rcoRight sig r) (substRCoRight sig c k0 e0 ur r) eq
substRCoRight sig c k0 e0 ur (RCoInstR r e) eq = substInstRRightEnd c k0 e0 e (rcoRight sig r) (substRCoRight sig c k0 e0 ur r) eq
substRCoRight sig c k0 e0 ur (RCoCoInst r co) eq = substCoInstRightEnd c k0 e0 co (rcoRight sig r) (substRCoRight sig c k0 e0 ur r) eq
substRCoRight sig c k0 e0 ur (RCoField j k xs kos es r) eq = substFieldEndRR sig j k r xs kos es c k0 e0 (rcoRight sig r) (substRCoRight sig c k0 e0 ur r) eq

-- | 'substRCoLeft' on one 'RArg'.
substRCoArgLeft ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (a :: RArg) ->
    rcoArgLeft sig a :~: Just t ->
    rcoArgLeft sig (substRArg c (cohRepl k0 e0) a) :~: Just (substTy c (cohRepl k0 e0) t)
substRCoArgLeft sig c k0 e0 ur (RANom co) eq = substCoLeft sig c k0 e0 ur co eq
substRCoArgLeft sig c k0 e0 ur (RARep r) eq = substRCoLeft sig c k0 e0 ur r eq
substRCoArgLeft _ _ _ _ _ (RAPhant _ _) Refl = Refl

-- | 'substRCoRight' on one 'RArg'.
substRCoArgRight ::
    forall t.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (a :: RArg) ->
    rcoArgRight sig a :~: Just t ->
    rcoArgRight sig (substRArg c (cohRepl k0 e0) a) :~: Just (substTy c (cohRepl k0 e0) t)
substRCoArgRight sig c k0 e0 ur (RANom co) eq = substCoRight sig c k0 e0 ur co eq
substRCoArgRight sig c k0 e0 ur (RARep r) eq = substRCoRight sig c k0 e0 ur r eq
substRCoArgRight _ _ _ _ _ (RAPhant _ _) Refl = Refl

-- | 'substRCoArgLeft' on a list.
substRCoArgLefts ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (as :: List RArg) ->
    rcoArgLefts sig as :~: Just ts ->
    rcoArgLefts sig (substRArgs c (cohRepl k0 e0) as) :~: Just (substTys c (cohRepl k0 e0) ts)
substRCoArgLefts _ _ _ _ _ [] Refl = Refl
substRCoArgLefts sig c k0 e0 ur (a : as) eq =
    substConsEnd c k0 e0 (rcoArgLeft sig a) (rcoArgLefts sig as) (substRCoArgLeft sig c k0 e0 ur a) (substRCoArgLefts sig c k0 e0 ur as) eq

-- | 'substRCoArgRight' on a list.
substRCoArgRights ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (as :: List RArg) ->
    rcoArgRights sig as :~: Just ts ->
    rcoArgRights sig (substRArgs c (cohRepl k0 e0) as) :~: Just (substTys c (cohRepl k0 e0) ts)
substRCoArgRights _ _ _ _ _ [] Refl = Refl
substRCoArgRights sig c k0 e0 ur (a : as) eq =
    substConsEnd c k0 e0 (rcoArgRight sig a) (rcoArgRights sig as) (substRCoArgRight sig c k0 e0 ur a) (substRCoArgRights sig c k0 e0 ur as) eq

-- | Newtype representation case of 'substRCoRight'.
substNewRepDecl ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (ts :: List Ty) (m :: Maybe Decl) ->
    newRepDecl m ts :~: Just t ->
    newRepDecl m (substTys c (cohRepl k0 e0) ts) :~: Just (substTy c (cohRepl k0 e0) t)
substNewRepDecl _ _ _ _ Nothing eq = case eq of {}
substNewRepDecl _ _ _ _ (Just (MkDecl _ _)) eq = case eq of {}
substNewRepDecl c k0 e0 ts (Just (MkNewDecl _ rep)) Refl = case substParamsU c (cohRepl k0 e0) ts rep of
    Refl -> Refl

-- | Arrow case of the substitution lemmas.
substArrEnd ::
    forall m1' m2' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (m1 :: Maybe Ty) (m2 :: Maybe Ty) ->
    (forall u. m1 :~: Just u -> m1' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    (forall v. m2 :~: Just v -> m2' :~: Just (substTy c (cohRepl k0 e0) v)) ->
    arrEnd m1 m2 :~: Just t ->
    arrEnd m1' m2' :~: Just (substTy c (cohRepl k0 e0) t)
substArrEnd _ _ _ Nothing _ _ _ eq = case eq of {}
substArrEnd _ _ _ (Just _) Nothing _ _ eq = case eq of {}
substArrEnd _ _ _ (Just _) (Just _) f g Refl = case f Refl of
    Refl -> case g Refl of
        Refl -> Refl

-- | Universal case of the substitution lemmas.
substAllEnd ::
    forall m' t.
    foreach (k :: Kind) (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy (Succ c) (shiftRepl Zero (cohRepl k0 e0)) u)) ->
    allEnd k m :~: Just t ->
    allEnd k m' :~: Just (substTy c (cohRepl k0 e0) t)
substAllEnd _ _ _ _ Nothing _ eq = case eq of {}
substAllEnd _ _ _ _ (Just _) f Refl = case f Refl of
    Refl -> Refl

-- | Dependent function case of the substitution lemmas.
substPiEnd ::
    forall m' t.
    foreach (a :: Ty) (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy (Succ c) (shiftRepl Zero (cohRepl k0 e0)) u)) ->
    piEnd a m :~: Just t ->
    piEnd (substTy c (cohRepl k0 e0) a) m' :~: Just (substTy c (cohRepl k0 e0) t)
substPiEnd _ _ _ _ Nothing _ eq = case eq of {}
substPiEnd _ _ _ _ (Just _) f Refl = case f Refl of
    Refl -> Refl

-- | Domain case of the substitution lemmas.
substDomEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    domEnd m :~: Just t ->
    domEnd m' :~: Just (substTy c (cohRepl k0 e0) t)
substDomEnd _ _ _ Nothing _ eq = case eq of {}
substDomEnd c k0 e0 (Just u) f eq = case f Refl of
    Refl -> substDomArg c k0 e0 u eq

-- | See 'substDomEnd'.
substDomArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (u :: Ty) ->
    domArg u :~: Just t ->
    domArg (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substDomArg _ _ _ (TArr _ _) Refl = Refl
substDomArg _ _ _ (TVar _) eq = case eq of {}
substDomArg _ _ _ (TAll _ _) eq = case eq of {}
substDomArg _ _ _ (TPi _ _) eq = case eq of {}
substDomArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substDomArg _ _ _ (TCon _ _) eq = case eq of {}
substDomArg _ _ _ (TPro _ _ _) eq = case eq of {}
substDomArg _ _ _ (TTm _) eq = case eq of {}

-- | Codomain case of the substitution lemmas.
substCodEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    codEnd m :~: Just t ->
    codEnd m' :~: Just (substTy c (cohRepl k0 e0) t)
substCodEnd _ _ _ Nothing _ eq = case eq of {}
substCodEnd c k0 e0 (Just u) f eq = case f Refl of
    Refl -> substCodArg c k0 e0 u eq

-- | See 'substCodEnd'.
substCodArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (u :: Ty) ->
    codArg u :~: Just t ->
    codArg (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substCodArg _ _ _ (TArr _ _) Refl = Refl
substCodArg _ _ _ (TVar _) eq = case eq of {}
substCodArg _ _ _ (TAll _ _) eq = case eq of {}
substCodArg _ _ _ (TPi _ _) eq = case eq of {}
substCodArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substCodArg _ _ _ (TCon _ _) eq = case eq of {}
substCodArg _ _ _ (TPro _ _ _) eq = case eq of {}
substCodArg _ _ _ (TTm _) eq = case eq of {}

-- | Instantiation case of the substitution lemmas.
substInstEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (arg :: Ty) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    instEnd arg m :~: Just t ->
    instEnd (substTy c (cohRepl k0 e0) arg) m' :~: Just (substTy c (cohRepl k0 e0) t)
substInstEnd _ _ _ _ _ Nothing _ eq = case eq of {}
substInstEnd c k0 e0 ur arg (Just u) f eq = case f Refl of
    Refl -> substInstArg c k0 e0 ur arg u eq

-- | See 'substInstEnd'.
substInstArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (arg :: Ty) (u :: Ty) ->
    instArg arg u :~: Just t ->
    instArg (substTy c (cohRepl k0 e0) arg) (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substInstArg c k0 e0 ur arg (TAll _ b) Refl = case substSubstTy Zero c LeZero (cohRepl k0 e0) (typeRepl arg) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) (unreflect arg) of
        Refl -> case substUnreflect c k0 e0 arg ur of
            Refl -> Refl
substInstArg _ _ _ _ _ (TVar _) eq = case eq of {}
substInstArg _ _ _ _ _ (TArr _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TPi _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TCon _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
substInstArg _ _ _ _ _ (TTm _) eq = case eq of {}

-- | Dependent function domain case of the substitution lemmas.
substPiDomEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    piDomEnd m :~: Just t ->
    piDomEnd m' :~: Just (substTy c (cohRepl k0 e0) t)
substPiDomEnd _ _ _ Nothing _ eq = case eq of {}
substPiDomEnd c k0 e0 (Just u) f eq = case f Refl of
    Refl -> substPiDomArg c k0 e0 u eq

-- | See 'substPiDomEnd'.
substPiDomArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (u :: Ty) ->
    piDomArg u :~: Just t ->
    piDomArg (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substPiDomArg _ _ _ (TPi _ _) Refl = Refl
substPiDomArg _ _ _ (TVar _) eq = case eq of {}
substPiDomArg _ _ _ (TArr _ _) eq = case eq of {}
substPiDomArg _ _ _ (TAll _ _) eq = case eq of {}
substPiDomArg _ _ _ (TCoArr _ _ _) eq = case eq of {}
substPiDomArg _ _ _ (TCon _ _) eq = case eq of {}
substPiDomArg _ _ _ (TPro _ _ _) eq = case eq of {}
substPiDomArg _ _ _ (TTm _) eq = case eq of {}

-- | Left dependent instantiation case of the substitution lemmas.
substInstRLeftEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (r :: RCo) (e :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    instRLeftEnd r e m :~: Just t ->
    instRLeftEnd (substRCo c (cohRepl k0 e0) r) (substE c (cohRepl k0 e0) e) m' :~: Just (substTy c (cohRepl k0 e0) t)
substInstRLeftEnd _ _ _ _ _ Nothing _ eq = case eq of {}
substInstRLeftEnd c k0 e0 r e (Just u) f eq = case f Refl of
    Refl -> substInstRLeftArg c k0 e0 r e u eq

-- | See 'substInstRLeftEnd'.
substInstRLeftArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (r :: RCo) (e :: Expr) (u :: Ty) ->
    instRLeftArg r e u :~: Just t ->
    instRLeftArg (substRCo c (cohRepl k0 e0) r) (substE c (cohRepl k0 e0) e) (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substInstRLeftArg c k0 e0 r e (TPi _ b) Refl =
    case substSubstTy Zero c LeZero (cohRepl k0 e0) (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b of
        Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) (ECastR e (RCoSym (RCoPiDom r))) of
            Refl -> Refl
substInstRLeftArg _ _ _ _ _ (TVar _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TArr _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TAll _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TCon _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
substInstRLeftArg _ _ _ _ _ (TTm _) eq = case eq of {}

-- | Right dependent instantiation case of the substitution lemmas.
substInstRRightEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (e :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    instRRightEnd e m :~: Just t ->
    instRRightEnd (substE c (cohRepl k0 e0) e) m' :~: Just (substTy c (cohRepl k0 e0) t)
substInstRRightEnd _ _ _ _ Nothing _ eq = case eq of {}
substInstRRightEnd c k0 e0 e (Just u) f eq = case f Refl of
    Refl -> substInstRRightArg c k0 e0 e u eq

-- | See 'substInstRRightEnd'.
substInstRRightArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (e :: Expr) (u :: Ty) ->
    instRRightArg e u :~: Just t ->
    instRRightArg (substE c (cohRepl k0 e0) e) (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substInstRRightArg c k0 e0 e (TPi _ b) Refl = case substSubstTy Zero c LeZero (cohRepl k0 e0) (termRepl e) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) e of
        Refl -> Refl
substInstRRightArg _ _ _ _ (TVar _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TArr _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TAll _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TCon _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TPro _ _ _) eq = case eq of {}
substInstRRightArg _ _ _ _ (TTm _) eq = case eq of {}

-- | Left coercion instantiation case of the substitution lemmas.
substCoInstLeftEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (r :: RCo) (co :: Co) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    coInstLeftEnd r co m :~: Just t ->
    coInstLeftEnd (substRCo c (cohRepl k0 e0) r) (substCo c (cohRepl k0 e0) co) m' :~: Just (substTy c (cohRepl k0 e0) t)
substCoInstLeftEnd _ _ _ _ _ Nothing _ eq = case eq of {}
substCoInstLeftEnd c k0 e0 r co (Just u) f eq = case f Refl of
    Refl -> substCoInstLeftArg c k0 e0 r co u eq

-- | See 'substCoInstLeftEnd'.
substCoInstLeftArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (r :: RCo) (co :: Co) (u :: Ty) ->
    coInstLeftArg r co u :~: Just t ->
    coInstLeftArg (substRCo c (cohRepl k0 e0) r) (substCo c (cohRepl k0 e0) co) (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substCoInstLeftArg c k0 e0 r co (TCoArr _ _ b) Refl =
    case substSubstTy Zero c LeZero (cohRepl k0 e0) (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b of
        Refl -> Refl
substCoInstLeftArg _ _ _ _ _ (TVar _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TArr _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TAll _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TPi _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TCon _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
substCoInstLeftArg _ _ _ _ _ (TTm _) eq = case eq of {}

-- | Right coercion instantiation case of the substitution lemmas.
substCoInstRightEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (co :: Co) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    coInstRightEnd co m :~: Just t ->
    coInstRightEnd (substCo c (cohRepl k0 e0) co) m' :~: Just (substTy c (cohRepl k0 e0) t)
substCoInstRightEnd _ _ _ _ Nothing _ eq = case eq of {}
substCoInstRightEnd c k0 e0 co (Just u) f eq = case f Refl of
    Refl -> substCoInstRightArg c k0 e0 co u eq

-- | See 'substCoInstRightEnd'.
substCoInstRightArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (co :: Co) (u :: Ty) ->
    coInstRightArg co u :~: Just t ->
    coInstRightArg (substCo c (cohRepl k0 e0) co) (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substCoInstRightArg c k0 e0 co (TCoArr _ _ b) Refl = case substSubstTy Zero c LeZero (cohRepl k0 e0) (coerRepl co) b of
    Refl -> Refl
substCoInstRightArg _ _ _ _ (TVar _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TArr _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TAll _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TPi _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TCon _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TPro _ _ _) eq = case eq of {}
substCoInstRightArg _ _ _ _ (TTm _) eq = case eq of {}

-- | Left coercion-arrow endpoint case of the substitution lemmas.
substCoArrEndL ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    coArrEndL m :~: Just t ->
    coArrEndL m' :~: Just (substTy c (cohRepl k0 e0) t)
substCoArrEndL _ _ _ Nothing _ eq = case eq of {}
substCoArrEndL c k0 e0 (Just u) f eq = case f Refl of
    Refl -> substCoArrArgL c k0 e0 u eq

-- | See 'substCoArrEndL'.
substCoArrArgL ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (u :: Ty) ->
    coArrArgL u :~: Just t ->
    coArrArgL (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substCoArrArgL _ _ _ (TCoArr _ _ _) Refl = Refl
substCoArrArgL _ _ _ (TVar _) eq = case eq of {}
substCoArrArgL _ _ _ (TArr _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TAll _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TPi _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TCon _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TPro _ _ _) eq = case eq of {}
substCoArrArgL _ _ _ (TTm _) eq = case eq of {}

-- | Right coercion-arrow endpoint case of the substitution lemmas.
substCoArrEndR ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    coArrEndR m :~: Just t ->
    coArrEndR m' :~: Just (substTy c (cohRepl k0 e0) t)
substCoArrEndR _ _ _ Nothing _ eq = case eq of {}
substCoArrEndR c k0 e0 (Just u) f eq = case f Refl of
    Refl -> substCoArrArgR c k0 e0 u eq

-- | See 'substCoArrEndR'.
substCoArrArgR ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (u :: Ty) ->
    coArrArgR u :~: Just t ->
    coArrArgR (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substCoArrArgR _ _ _ (TCoArr _ _ _) Refl = Refl
substCoArrArgR _ _ _ (TVar _) eq = case eq of {}
substCoArrArgR _ _ _ (TArr _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TAll _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TPi _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TCon _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TPro _ _ _) eq = case eq of {}
substCoArrArgR _ _ _ (TTm _) eq = case eq of {}

-- | 'substCoLeft' on each coercion of a list.
substCoLefts ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (kos :: List Co) ->
    coLefts sig kos :~: Just ts ->
    coLefts sig (substCos c (cohRepl k0 e0) kos) :~: Just (substTys c (cohRepl k0 e0) ts)
substCoLefts _ _ _ _ _ [] Refl = Refl
substCoLefts sig c k0 e0 ur (co : kos) eq =
    substConsEnd c k0 e0 (coLeft sig co) (coLefts sig kos) (substCoLeft sig c k0 e0 ur co) (substCoLefts sig c k0 e0 ur kos) eq

-- | 'substCoRight' on each coercion of a list.
substCoRights ::
    forall ts.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (kos :: List Co) ->
    coRights sig kos :~: Just ts ->
    coRights sig (substCos c (cohRepl k0 e0) kos) :~: Just (substTys c (cohRepl k0 e0) ts)
substCoRights _ _ _ _ _ [] Refl = Refl
substCoRights sig c k0 e0 ur (co : kos) eq =
    substConsEnd c k0 e0 (coRight sig co) (coRights sig kos) (substCoRight sig c k0 e0 ur co) (substCoRights sig c k0 e0 ur kos) eq

{- | The list case of the substitution lemmas: the two parts of 'consEnd', with the
lemmas for each part.
-}
substConsEnd ::
    forall m2' m1' ts.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (m1 :: Maybe Ty) (m2 :: Maybe (List Ty)) ->
    (forall u. m1 :~: Just u -> m1' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    (forall us. m2 :~: Just us -> m2' :~: Just (substTys c (cohRepl k0 e0) us)) ->
    consEnd m1 m2 :~: Just ts ->
    consEnd m1' m2' :~: Just (substTys c (cohRepl k0 e0) ts)
substConsEnd _ _ _ Nothing _ _ _ eq = case eq of {}
substConsEnd _ _ _ (Just _) Nothing _ _ eq = case eq of {}
substConsEnd _ _ _ (Just _) (Just _) f g Refl = case f Refl of
    Refl -> case g Refl of
        Refl -> Refl

-- | The datatype case of the substitution lemmas.
substConEnd ::
    forall m' t.
    foreach (d :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe (List Ty)) ->
    (forall us. m :~: Just us -> m' :~: Just (substTys c (cohRepl k0 e0) us)) ->
    conEnd d m :~: Just t ->
    conEnd d m' :~: Just (substTy c (cohRepl k0 e0) t)
substConEnd _ _ _ _ Nothing _ eq = case eq of {}
substConEnd _ _ _ _ (Just _) f Refl = case f Refl of
    Refl -> Refl

-- | The call case of the substitution lemmas.
substCallEnd ::
    forall m' t.
    foreach (f :: Expr) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (m :: Maybe (List Ty)) ->
    (forall us. m :~: Just us -> m' :~: Just (substTys c (cohRepl k0 e0) us)) ->
    callEnd f m :~: Just t ->
    callEnd (substE c (cohRepl k0 e0) f) m' :~: Just (substTy c (cohRepl k0 e0) t)
substCallEnd _ _ _ _ _ Nothing _ eq = case eq of {}
substCallEnd f c k0 e0 ur (Just us) g Refl = case g Refl of
    Refl -> case substReflect c k0 e0 (applyArgs f (unreflects us)) of
        Refl -> case substApplyArgs c (cohRepl k0 e0) f (unreflects us) of
            Refl -> case substUnreflects c k0 e0 us ur of
                Refl -> Refl

-- | The promoted constructor case of the substitution lemmas.
substProEnd ::
    forall m' t.
    foreach (d :: Nat) (i :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe (List Ty)) ->
    (forall us. m :~: Just us -> m' :~: Just (substTys c (cohRepl k0 e0) us)) ->
    proEnd d i m :~: Just t ->
    proEnd d i m' :~: Just (substTy c (cohRepl k0 e0) t)
substProEnd _ _ _ _ _ Nothing _ eq = case eq of {}
substProEnd _ _ _ _ _ (Just _) f Refl = case f Refl of
    Refl -> Refl

-- | The decomposition case of the substitution lemmas.
substNthEnd ::
    forall m' t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (k :: Nat) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    nthEnd k m :~: Just t ->
    nthEnd k m' :~: Just (substTy c (cohRepl k0 e0) t)
substNthEnd _ _ _ _ Nothing _ eq = case eq of {}
substNthEnd c k0 e0 k (Just u) f eq = case f Refl of
    Refl -> substNthArg c k0 e0 k u eq

-- | See 'substNthEnd'.
substNthArg ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (k :: Nat) (u :: Ty) ->
    nthArg k u :~: Just t ->
    nthArg k (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substNthArg c k0 e0 k (TCon _ us) eq = substNthMay c (cohRepl k0 e0) us k eq
substNthArg c k0 e0 k (TPro _ _ us) eq = substNthMay c (cohRepl k0 e0) us k eq
substNthArg _ _ _ _ (TVar _) eq = case eq of {}
substNthArg _ _ _ _ (TArr _ _) eq = case eq of {}
substNthArg _ _ _ _ (TAll _ _) eq = case eq of {}
substNthArg _ _ _ _ (TPi _ _) eq = case eq of {}
substNthArg _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substNthArg _ _ _ _ (TTm _) eq = case eq of {}

-- | A substitution moves into the environment entries of a constructor.
substEnvTysOf ::
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) (xs :: List Ty) (es :: List Expr) ->
    envTysOf sig d j (substTys c (cohRepl k0 e0) xs) (substEs c (cohRepl k0 e0) es) :~: substTys c (cohRepl k0 e0) (envTysOf sig d j xs es)
substEnvTysOf [] _ _ _ _ _ _ _ = Refl
substEnvTysOf (MkDecl _ cs : _) Zero j c k0 e0 xs es = substEnvTysCons cs j c k0 e0 xs es
substEnvTysOf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ = Refl
substEnvTysOf (MkDecl _ _ : sig) (Succ d) j c k0 e0 xs es = substEnvTysOf sig d j c k0 e0 xs es
substEnvTysOf (MkNewDecl _ _ : sig) (Succ d) j c k0 e0 xs es = substEnvTysOf sig d j c k0 e0 xs es

-- | See 'substEnvTysOf'.
substEnvTysCons ::
    foreach (cs :: List Con) (j :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) (xs :: List Ty) (es :: List Expr) ->
    envTysCons cs j (substTys c (cohRepl k0 e0) xs) (substEs c (cohRepl k0 e0) es) :~: substTys c (cohRepl k0 e0) (envTysCons cs j xs es)
substEnvTysCons [] _ _ _ _ _ _ = Refl
substEnvTysCons (MkCon slots : _) Zero c k0 e0 xs es = substEnvTys c k0 e0 slots xs es
substEnvTysCons (MkCon _ : cs) (Succ j) c k0 e0 xs es = substEnvTysCons cs j c k0 e0 xs es

-- | A substitution moves into the environment entries at the pushed fields.
substEnvTysROf ::
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    envTysROf sig d j (substCo c (cohRepl k0 e0) co) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es)
        :~: substTys c (cohRepl k0 e0) (envTysROf sig d j co xs kos es)
substEnvTysROf [] _ _ _ _ _ _ _ _ _ = Refl
substEnvTysROf (MkDecl _ cs : _) Zero j c k0 e0 co xs kos es = substEnvTysRCons cs Zero j c k0 e0 co xs kos es
substEnvTysROf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ _ _ = Refl
substEnvTysROf (MkDecl _ _ : sig) (Succ d) j c k0 e0 co xs kos es = substEnvTysROf sig d j c k0 e0 co xs kos es
substEnvTysROf (MkNewDecl _ _ : sig) (Succ d) j c k0 e0 co xs kos es = substEnvTysROf sig d j c k0 e0 co xs kos es

-- | See 'substEnvTysROf'.
substEnvTysRCons ::
    foreach (cs :: List Con) (j :: Nat) (i :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    envTysRCons cs j i (substCo c (cohRepl k0 e0) co) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es)
        :~: substTys c (cohRepl k0 e0) (envTysRCons cs j i co xs kos es)
substEnvTysRCons [] _ _ _ _ _ _ _ _ _ = Refl
substEnvTysRCons (MkCon slots : _) j Zero c k0 e0 co xs kos es = case substPushEsOrd c (cohRepl k0 e0) (slotOrder slots) j co xs Zero kos es kos es of
    Refl -> case substEnvTys c k0 e0 slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es) of
        Refl -> Refl
substEnvTysRCons (MkCon _ : cs) j (Succ i) c k0 e0 co xs kos es = substEnvTysRCons cs (Succ j) i c k0 e0 co xs kos es

-- | The field case of the substitution lemmas.
substFieldEnd ::
    forall m' t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (es :: List Expr) (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    fieldEnd sig j k xs es m :~: Just t ->
    fieldEnd sig j k (substTys c (cohRepl k0 e0) xs) (substEs c (cohRepl k0 e0) es) m' :~: Just (substTy c (cohRepl k0 e0) t)
substFieldEnd _ _ _ _ _ _ _ _ Nothing _ eq = case eq of {}
substFieldEnd sig j k xs es c k0 e0 (Just u) f eq = case f Refl of
    Refl -> substFieldArg sig j k xs es c k0 e0 u eq

-- | See 'substFieldEnd'.
substFieldArg ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (xs :: List Ty) (es :: List Expr) (c :: Nat) (k0 :: Co) (e0 :: Expr) (u :: Ty) ->
    fieldArg sig j k xs es u :~: Just t ->
    fieldArg sig j k (substTys c (cohRepl k0 e0) xs) (substEs c (cohRepl k0 e0) es) (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substFieldArg sig j k xs es c k0 e0 (TCon d ts) eq = case substAppendTys c (cohRepl k0 e0) ts (envTysOf sig d j xs es) of
    Refl -> case substEnvTysOf sig d j c k0 e0 xs es of
        Refl -> substParamsEnd c k0 e0 (appendTys ts (envTysOf sig d j xs es)) (fieldOf sig d j k) eq
substFieldArg _ _ _ _ _ _ _ _ (TVar _) eq = case eq of {}
substFieldArg _ _ _ _ _ _ _ _ (TArr _ _) eq = case eq of {}
substFieldArg _ _ _ _ _ _ _ _ (TAll _ _) eq = case eq of {}
substFieldArg _ _ _ _ _ _ _ _ (TPi _ _) eq = case eq of {}
substFieldArg _ _ _ _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substFieldArg _ _ _ _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
substFieldArg _ _ _ _ _ _ _ _ (TTm _) eq = case eq of {}

-- | The right field case of the substitution lemmas.
substFieldEndR ::
    forall m' t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    fieldEndR sig j k co xs kos es m :~: Just t ->
    fieldEndR sig j k (substCo c (cohRepl k0 e0) co) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) m' :~: Just (substTy c (cohRepl k0 e0) t)
substFieldEndR _ _ _ _ _ _ _ _ _ _ Nothing _ eq = case eq of {}
substFieldEndR sig j k co xs kos es c k0 e0 (Just u) f eq = case f Refl of
    Refl -> substFieldArgR sig j k co xs kos es c k0 e0 u eq

-- | See 'substFieldEndR'.
substFieldArgR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (c :: Nat) (k0 :: Co) (e0 :: Expr) (u :: Ty) ->
    fieldArgR sig j k co xs kos es u :~: Just t ->
    fieldArgR sig j k (substCo c (cohRepl k0 e0) co) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substFieldArgR sig j k co xs kos es c k0 e0 (TCon d ts) eq = case substAppendTys c (cohRepl k0 e0) ts (envTysROf sig d j co xs kos es) of
    Refl -> case substEnvTysROf sig d j c k0 e0 co xs kos es of
        Refl -> substParamsEnd c k0 e0 (appendTys ts (envTysROf sig d j co xs kos es)) (fieldOf sig d j k) eq
substFieldArgR _ _ _ _ _ _ _ _ _ _ (TVar _) eq = case eq of {}
substFieldArgR _ _ _ _ _ _ _ _ _ _ (TArr _ _) eq = case eq of {}
substFieldArgR _ _ _ _ _ _ _ _ _ _ (TAll _ _) eq = case eq of {}
substFieldArgR _ _ _ _ _ _ _ _ _ _ (TPi _ _) eq = case eq of {}
substFieldArgR _ _ _ _ _ _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substFieldArgR _ _ _ _ _ _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
substFieldArgR _ _ _ _ _ _ _ _ _ _ (TTm _) eq = case eq of {}

-- | A substitution moves into the environment entries at the representationally pushed fields.
substEnvTysRROf ::
    foreach (sig :: Sig) (d :: Nat) (j :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    envTysRROf sig d j (substRCo c (cohRepl k0 e0) rco) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es)
        :~: substTys c (cohRepl k0 e0) (envTysRROf sig d j rco xs kos es)
substEnvTysRROf [] _ _ _ _ _ _ _ _ _ = Refl
substEnvTysRROf (MkDecl _ cs : _) Zero j c k0 e0 rco xs kos es = substEnvTysRRCons cs Zero j c k0 e0 rco xs kos es
substEnvTysRROf (MkNewDecl _ _ : _) Zero _ _ _ _ _ _ _ _ = Refl
substEnvTysRROf (MkDecl _ _ : sig) (Succ d) j c k0 e0 rco xs kos es = substEnvTysRROf sig d j c k0 e0 rco xs kos es
substEnvTysRROf (MkNewDecl _ _ : sig) (Succ d) j c k0 e0 rco xs kos es = substEnvTysRROf sig d j c k0 e0 rco xs kos es

-- | See 'substEnvTysRROf'.
substEnvTysRRCons ::
    foreach (cs :: List Con) (j :: Nat) (i :: Nat) (c :: Nat) (k0 :: Co) (e0 :: Expr) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    envTysRRCons cs j i (substRCo c (cohRepl k0 e0) rco) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es)
        :~: substTys c (cohRepl k0 e0) (envTysRRCons cs j i rco xs kos es)
substEnvTysRRCons [] _ _ _ _ _ _ _ _ _ = Refl
substEnvTysRRCons (MkCon slots : _) j Zero c k0 e0 rco xs kos es = case substPushEsOrdR c (cohRepl k0 e0) (slotOrder slots) j rco xs Zero kos es kos es of
    Refl -> case substEnvTys c k0 e0 slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es) of
        Refl -> Refl
substEnvTysRRCons (MkCon _ : cs) j (Succ i) c k0 e0 rco xs kos es = substEnvTysRRCons cs (Succ j) i c k0 e0 rco xs kos es

-- | The representational right field case of the substitution lemmas.
substFieldEndRR ::
    forall m' t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (c :: Nat) (k0 :: Co) (e0 :: Expr) (m :: Maybe Ty) ->
    (forall u. m :~: Just u -> m' :~: Just (substTy c (cohRepl k0 e0) u)) ->
    fieldEndRR sig j k rco xs kos es m :~: Just t ->
    fieldEndRR sig j k (substRCo c (cohRepl k0 e0) rco) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) m' :~: Just (substTy c (cohRepl k0 e0) t)
substFieldEndRR _ _ _ _ _ _ _ _ _ _ Nothing _ eq = case eq of {}
substFieldEndRR sig j k rco xs kos es c k0 e0 (Just u) f eq = case f Refl of
    Refl -> substFieldArgRR sig j k rco xs kos es c k0 e0 u eq

-- | See 'substFieldEndRR'.
substFieldArgRR ::
    forall t.
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (c :: Nat) (k0 :: Co) (e0 :: Expr) (u :: Ty) ->
    fieldArgRR sig j k rco xs kos es u :~: Just t ->
    fieldArgRR sig j k (substRCo c (cohRepl k0 e0) rco) (substTys c (cohRepl k0 e0) xs) (substCos c (cohRepl k0 e0) kos) (substEs c (cohRepl k0 e0) es) (substTy c (cohRepl k0 e0) u) :~: Just (substTy c (cohRepl k0 e0) t)
substFieldArgRR sig j k rco xs kos es c k0 e0 (TCon d ts) eq = case substAppendTys c (cohRepl k0 e0) ts (envTysRROf sig d j rco xs kos es) of
    Refl -> case substEnvTysRROf sig d j c k0 e0 rco xs kos es of
        Refl -> substParamsEnd c k0 e0 (appendTys ts (envTysRROf sig d j rco xs kos es)) (fieldOf sig d j k) eq
substFieldArgRR _ _ _ _ _ _ _ _ _ _ (TVar _) eq = case eq of {}
substFieldArgRR _ _ _ _ _ _ _ _ _ _ (TArr _ _) eq = case eq of {}
substFieldArgRR _ _ _ _ _ _ _ _ _ _ (TAll _ _) eq = case eq of {}
substFieldArgRR _ _ _ _ _ _ _ _ _ _ (TPi _ _) eq = case eq of {}
substFieldArgRR _ _ _ _ _ _ _ _ _ _ (TCoArr _ _ _) eq = case eq of {}
substFieldArgRR _ _ _ _ _ _ _ _ _ _ (TPro _ _ _) eq = case eq of {}
substFieldArgRR _ _ _ _ _ _ _ _ _ _ (TTm _) eq = case eq of {}

-- | See 'substFieldEnd'.
substParamsEnd ::
    forall t.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (ts :: List Ty) (m :: Maybe Ty) ->
    paramsEnd ts m :~: Just t ->
    paramsEnd (substTys c (cohRepl k0 e0) ts) m :~: Just (substTy c (cohRepl k0 e0) t)
substParamsEnd _ _ _ _ Nothing eq = case eq of {}
substParamsEnd c k0 e0 ts (Just f) Refl = case substParamsU c (cohRepl k0 e0) ts f of
    Refl -> Refl

-- | A shift keeps a lambda value.
lamShift :: foreach (c :: Nat) -> LamValue v -> LamValue (shiftE c v)
lamShift _ LVLam = LVLam
lamShift _ LVLamR = LVLamR
lamShift _ LVTLam = LVTLam
lamShift _ LVCoLam = LVCoLam

-- | A substitution keeps a lambda value.
lamSubst :: foreach (c :: Nat) (s :: Repl) -> LamValue v -> LamValue (substE c s v)
lamSubst _ _ LVLam = LVLam
lamSubst _ _ LVLamR = LVLamR
lamSubst _ _ LVTLam = LVTLam
lamSubst _ _ LVCoLam = LVCoLam

-- | A shift keeps a representational-cast value.
castRValShift ::
    foreach (sig :: Sig) (c :: Nat) (rco :: RCo) ->
    CastRValue sig v rco ->
    CastRValue sig (shiftE c v) (shiftRCo c rco)
castRValShift _ c _ (CRVLam lv) = CRVLam (lamShift c lv)
castRValShift sig c rco (CRVNew neq eq) = CRVNew neq (shiftRCoRight sig c rco eq)

-- | A coherent substitution keeps a representational-cast value.
castRValSubst ::
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (rco :: RCo) ->
    CastRValue sig v rco ->
    CastRValue sig (substE c (cohRepl k0 e0) v) (substRCo c (cohRepl k0 e0) rco)
castRValSubst _ c k0 e0 _ _ (CRVLam lv) = CRVLam (lamSubst c (cohRepl k0 e0) lv)
castRValSubst sig c k0 e0 ur rco (CRVNew neq eq) = CRVNew neq (substRCoRight sig c k0 e0 ur rco eq)

-- | A retained copy of an erased expression.
type IsExpr :: Expr -> Type
data IsExpr e where
    IsExpr :: foreach (f :: Expr) -> IsExpr f

-- | The element at a position of a list of expressions, as a retained value.
lookupExpr :: foreach (xs :: List Expr) -> Lookup xs j x -> IsExpr x
lookupExpr (y : _) Here = IsExpr y
lookupExpr (_ : ys) (There l) = lookupExpr ys l
lookupExpr [] l = case l of {}

{- Note [Retained subterms in the step lemmas]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A step lemma needs the subterms of the expression as retained values, for
the commutation lemmas. A match on the retained expression with a nested
pattern (a beta redex) and a variable pattern (a congruence) in two
equations makes GHC split the variable into constructors, and the Given of
each branch relates a retained variable to a constructor term under 'shiftE'
(repros/RetainedGivenCongruence.hs). So 'stepShift' matches only the head
constructor of the expression. A beta, push or match step gives a small
evidence value ('AppBeta', 'CastPush', 'CaseHit') to a helper that matches
the retained subterm with one equation for each constructor.
-}

-- | The beta steps of an application.
type AppBeta :: Expr -> Expr -> Expr -> Type
data AppBeta f a e' where
    ABeta :: AppBeta (ELam t b) a (substE Zero (termRepl a) b)
    ABetaR :: AppBeta (ELamR t b) a (substE Zero (termRepl a) b)

-- | The beta step of a type application.
type TAppBeta :: Expr -> Ty -> Expr -> Type
data TAppBeta f t e' where
    ATBeta :: TAppBeta (ETLam k b) t (substE Zero (typeRepl t) b)

-- | The beta step of a coercion application.
type CoAppBeta :: Expr -> Co -> Expr -> Type
data CoAppBeta f co e' where
    ACoBeta :: CoAppBeta (ECoLam t1 t2 b) co (substE Zero (coerRepl co) b)

-- | The push step of a cast.
type CastPush :: Sig -> Expr -> Co -> Expr -> Type
data CastPush sig e co e' where
    APush ::
        coRight sig co :~: Just (TCon d ts') ->
        CastPush sig (ECon d j ts ord xs kos es) co (ECon d j ts' ord xs (pushKosOrd ord j co xs Zero kos es kos es) (pushEsOrd ord j co xs Zero kos es kos es))

-- | The collapse step of a nominal cast around a representational cast.
type CastNomR :: Sig -> Expr -> Co -> Expr -> Type
data CastNomR sig e co e' where
    ANomR ::
        CastRValue sig v rco ->
        CastNomR sig (ECastR v rco) co (ECastR v (RCoTrans rco (RCoSub co)))

-- | The composition step of nested representational casts.
type CastRTrans :: Sig -> Expr -> RCo -> Expr -> Type
data CastRTrans sig e r2 e' where
    ARTrans ::
        CastRValue sig v r1 ->
        CastRTrans sig (ECastR v r1) r2 (ECastR v (RCoTrans r1 r2))

-- | The push step of a representational cast into a constructor.
type CastRPush :: Sig -> Expr -> RCo -> Expr -> Type
data CastRPush sig e rco e' where
    ARPush ::
        rcoRight sig rco :~: Just (TCon d ts') ->
        CastRPush sig (ECon d j ts ord xs kos es) rco (ECon d j ts' ord xs (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))

-- | The match step of an ordinary match.
type CaseHit :: Expr -> List Expr -> Expr -> Type
data CaseHit e alts e' where
    ACase :: Lookup alts i alt -> CaseHit (ECon d i ts ord xs kos es) alts (applyOrd ord alt xs kos es)

-- | The match step of a retained match.
type CaseRHit :: Expr -> Co -> List Expr -> Expr -> Type
data CaseRHit e co alts e' where
    ACaseR :: Lookup alts j alt -> CaseRHit (ECon d j [] ord [] [] es) co alts (ECoApp (applyOrd ord alt [] [] es) co)

-- | A shift keeps a step. See Note [Retained subterms in the step lemmas].
stepShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) ->
    Step sig e e' ->
    Step sig (shiftE c e) (shiftE c e')
stepShift sig c (EApp f a) st = case st of
    SAppL st' -> SAppL (stepShift sig c f st')
    SBeta -> betaShift c f a ABeta
    SBetaR -> betaShift c f a ABetaR
    SPushRApp -> SPushRApp
    SPushRAppR -> SPushRAppR
stepShift sig c (ETApp e t) st = case st of
    STAppL st' -> STAppL (stepShift sig c e st')
    STBeta -> tbetaShift c e t ATBeta
    SPushRTApp -> SPushRTApp
stepShift sig c (ECoApp f co) st = case st of
    SCoAppL st' -> SCoAppL (stepShift sig c f st')
    SCoBeta -> cobetaShift c f co ACoBeta
    SPushRCoApp -> SPushRCoApp
stepShift sig c (ECast e co) st = case st of
    SCastCong st' -> SCastCong (stepShift sig c e st')
    SCastLam lv -> SCastLam (lamShift c lv)
    SCastNomR crv -> castNomRShift sig c e co (ANomR crv)
    SPush eq -> pushShift sig c e co (APush eq)
stepShift sig c (ECastR e rco) st = case st of
    SCastRCong st' -> SCastRCong (stepShift sig c e st')
    SCastRTrans crv -> castRTransShift sig c e rco (ARTrans crv)
    SPushRCon eq -> pushRShift sig c e rco (ARPush eq)
stepShift sig c (ECase e r alts) st = case st of
    SCaseScrut st' -> SCaseScrut (stepShift sig c e st')
    SCase l -> caseShift sig c e r alts (ACase l)
stepShift sig c (ECaseR i e co r alts) st = case st of
    SCaseRScrut st' -> SCaseRScrut (stepShift sig c e st')
    SCaseR l -> caseRShift c i e co r alts (ACaseR l)
stepShift _ c (ELet _ a b) SLet = case shiftInstE Zero c LeZero (termRepl a) b of
    Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) a of
        Refl -> SLet
stepShift _ c (EFix t e) SFix = case shiftInstE Zero c LeZero (termRepl (EFix t e)) e of
    Refl -> SFix
stepShift _ _ (EVar _) st = case st of {}
stepShift _ _ (ELam _ _) st = case st of {}
stepShift _ _ (ELamR _ _) st = case st of {}
stepShift _ _ (ETLam _ _) st = case st of {}
stepShift _ _ (ECoLam _ _ _) st = case st of {}
stepShift _ _ (ECon _ _ _ _ _ _ _) st = case st of {}
stepShift _ _ (ETy _) st = case st of {}
stepShift _ _ (EAbsurd _ _) st = case st of {}

-- | The beta steps of 'stepShift'.
betaShift ::
    forall sig e'.
    foreach (c :: Nat) (f :: Expr) (a :: Expr) ->
    AppBeta f a e' ->
    Step sig (shiftE c (EApp f a)) (shiftE c e')
betaShift c (ELam _ b) a ABeta = case shiftInstE Zero c LeZero (termRepl a) b of
    Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) a of
        Refl -> SBeta
betaShift c (ELamR _ b) a ABetaR = case shiftInstE Zero c LeZero (termRepl a) b of
    Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) a of
        Refl -> SBetaR
betaShift _ (EVar _) _ ev = case ev of {}
betaShift _ (EApp _ _) _ ev = case ev of {}
betaShift _ (ETLam _ _) _ ev = case ev of {}
betaShift _ (ETApp _ _) _ ev = case ev of {}
betaShift _ (ECoLam _ _ _) _ ev = case ev of {}
betaShift _ (ECoApp _ _) _ ev = case ev of {}
betaShift _ (ECast _ _) _ ev = case ev of {}
betaShift _ (ECastR _ _) _ ev = case ev of {}
betaShift _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
betaShift _ (ECase _ _ _) _ ev = case ev of {}
betaShift _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
betaShift _ (ELet _ _ _) _ ev = case ev of {}
betaShift _ (EFix _ _) _ ev = case ev of {}
betaShift _ (ETy _) _ ev = case ev of {}
betaShift _ (EAbsurd _ _) _ ev = case ev of {}

-- | The beta step of 'stepShift' for a type application.
tbetaShift ::
    forall sig e'.
    foreach (c :: Nat) (f :: Expr) (t :: Ty) ->
    TAppBeta f t e' ->
    Step sig (shiftE c (ETApp f t)) (shiftE c e')
tbetaShift c (ETLam _ b) t ATBeta = case shiftInstE Zero c LeZero (typeRepl t) b of
    Refl -> case shiftCohRepl c (CoRefl (TCon Zero [])) (unreflect t) of
        Refl -> case shiftUnreflect c t of
            Refl -> STBeta
tbetaShift _ (EVar _) _ ev = case ev of {}
tbetaShift _ (ELam _ _) _ ev = case ev of {}
tbetaShift _ (ELamR _ _) _ ev = case ev of {}
tbetaShift _ (EApp _ _) _ ev = case ev of {}
tbetaShift _ (ETApp _ _) _ ev = case ev of {}
tbetaShift _ (ECoLam _ _ _) _ ev = case ev of {}
tbetaShift _ (ECoApp _ _) _ ev = case ev of {}
tbetaShift _ (ECast _ _) _ ev = case ev of {}
tbetaShift _ (ECastR _ _) _ ev = case ev of {}
tbetaShift _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
tbetaShift _ (ECase _ _ _) _ ev = case ev of {}
tbetaShift _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
tbetaShift _ (ELet _ _ _) _ ev = case ev of {}
tbetaShift _ (EFix _ _) _ ev = case ev of {}
tbetaShift _ (ETy _) _ ev = case ev of {}
tbetaShift _ (EAbsurd _ _) _ ev = case ev of {}

-- | The beta step of 'stepShift' for a coercion application.
cobetaShift ::
    forall sig e'.
    foreach (c :: Nat) (f :: Expr) (co :: Co) ->
    CoAppBeta f co e' ->
    Step sig (shiftE c (ECoApp f co)) (shiftE c e')
cobetaShift c (ECoLam _ _ b) co ACoBeta = case shiftInstE Zero c LeZero (coerRepl co) b of
    Refl -> SCoBeta
cobetaShift _ (EVar _) _ ev = case ev of {}
cobetaShift _ (ELam _ _) _ ev = case ev of {}
cobetaShift _ (ELamR _ _) _ ev = case ev of {}
cobetaShift _ (EApp _ _) _ ev = case ev of {}
cobetaShift _ (ETLam _ _) _ ev = case ev of {}
cobetaShift _ (ETApp _ _) _ ev = case ev of {}
cobetaShift _ (ECoApp _ _) _ ev = case ev of {}
cobetaShift _ (ECast _ _) _ ev = case ev of {}
cobetaShift _ (ECastR _ _) _ ev = case ev of {}
cobetaShift _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
cobetaShift _ (ECase _ _ _) _ ev = case ev of {}
cobetaShift _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
cobetaShift _ (ELet _ _ _) _ ev = case ev of {}
cobetaShift _ (EFix _ _) _ ev = case ev of {}
cobetaShift _ (ETy _) _ ev = case ev of {}
cobetaShift _ (EAbsurd _ _) _ ev = case ev of {}

-- | The push step of 'stepShift'.
pushShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) (co :: Co) ->
    CastPush sig e co e' ->
    Step sig (shiftE c (ECast e co)) (shiftE c e')
pushShift sig c (ECon _ j _ ord xs kos es) co (APush eq) = case shiftCoRight sig c co eq of
    Refl -> case shiftPushEsOrd c ord j co xs Zero kos es kos es of
        Refl -> case shiftPushKosOrd c ord j co xs Zero kos es kos es of
            Refl -> SPush Refl
pushShift _ _ (EVar _) _ ev = case ev of {}
pushShift _ _ (ELam _ _) _ ev = case ev of {}
pushShift _ _ (ELamR _ _) _ ev = case ev of {}
pushShift _ _ (EApp _ _) _ ev = case ev of {}
pushShift _ _ (ETLam _ _) _ ev = case ev of {}
pushShift _ _ (ETApp _ _) _ ev = case ev of {}
pushShift _ _ (ECoLam _ _ _) _ ev = case ev of {}
pushShift _ _ (ECoApp _ _) _ ev = case ev of {}
pushShift _ _ (ECast _ _) _ ev = case ev of {}
pushShift _ _ (ECastR _ _) _ ev = case ev of {}
pushShift _ _ (ECase _ _ _) _ ev = case ev of {}
pushShift _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushShift _ _ (ELet _ _ _) _ ev = case ev of {}
pushShift _ _ (EFix _ _) _ ev = case ev of {}
pushShift _ _ (ETy _) _ ev = case ev of {}
pushShift _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The nominal-around-representational cast step of 'stepShift'.
castNomRShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) (co :: Co) ->
    CastNomR sig e co e' ->
    Step sig (shiftE c (ECast e co)) (shiftE c e')
castNomRShift sig c (ECastR _ rco) _ (ANomR crv) = SCastNomR (castRValShift sig c rco crv)
castNomRShift _ _ (EVar _) _ ev = case ev of {}
castNomRShift _ _ (ELam _ _) _ ev = case ev of {}
castNomRShift _ _ (ELamR _ _) _ ev = case ev of {}
castNomRShift _ _ (EApp _ _) _ ev = case ev of {}
castNomRShift _ _ (ETLam _ _) _ ev = case ev of {}
castNomRShift _ _ (ETApp _ _) _ ev = case ev of {}
castNomRShift _ _ (ECoLam _ _ _) _ ev = case ev of {}
castNomRShift _ _ (ECoApp _ _) _ ev = case ev of {}
castNomRShift _ _ (ECast _ _) _ ev = case ev of {}
castNomRShift _ _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
castNomRShift _ _ (ECase _ _ _) _ ev = case ev of {}
castNomRShift _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
castNomRShift _ _ (ELet _ _ _) _ ev = case ev of {}
castNomRShift _ _ (EFix _ _) _ ev = case ev of {}
castNomRShift _ _ (ETy _) _ ev = case ev of {}
castNomRShift _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The nested representational cast step of 'stepShift'.
castRTransShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) (r2 :: RCo) ->
    CastRTrans sig e r2 e' ->
    Step sig (shiftE c (ECastR e r2)) (shiftE c e')
castRTransShift sig c (ECastR _ r1) _ (ARTrans crv) = SCastRTrans (castRValShift sig c r1 crv)
castRTransShift _ _ (EVar _) _ ev = case ev of {}
castRTransShift _ _ (ELam _ _) _ ev = case ev of {}
castRTransShift _ _ (ELamR _ _) _ ev = case ev of {}
castRTransShift _ _ (EApp _ _) _ ev = case ev of {}
castRTransShift _ _ (ETLam _ _) _ ev = case ev of {}
castRTransShift _ _ (ETApp _ _) _ ev = case ev of {}
castRTransShift _ _ (ECoLam _ _ _) _ ev = case ev of {}
castRTransShift _ _ (ECoApp _ _) _ ev = case ev of {}
castRTransShift _ _ (ECast _ _) _ ev = case ev of {}
castRTransShift _ _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
castRTransShift _ _ (ECase _ _ _) _ ev = case ev of {}
castRTransShift _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
castRTransShift _ _ (ELet _ _ _) _ ev = case ev of {}
castRTransShift _ _ (EFix _ _) _ ev = case ev of {}
castRTransShift _ _ (ETy _) _ ev = case ev of {}
castRTransShift _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The representational push step of 'stepShift'.
pushRShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) (rco :: RCo) ->
    CastRPush sig e rco e' ->
    Step sig (shiftE c (ECastR e rco)) (shiftE c e')
pushRShift sig c (ECon _ j _ ord xs kos es) rco (ARPush eq) = case shiftRCoRight sig c rco eq of
    Refl -> case shiftPushEsOrdR c ord j rco xs Zero kos es kos es of
        Refl -> case shiftPushKosOrdR c ord j rco xs Zero kos es kos es of
            Refl -> SPushRCon Refl
pushRShift _ _ (EVar _) _ ev = case ev of {}
pushRShift _ _ (ELam _ _) _ ev = case ev of {}
pushRShift _ _ (ELamR _ _) _ ev = case ev of {}
pushRShift _ _ (EApp _ _) _ ev = case ev of {}
pushRShift _ _ (ETLam _ _) _ ev = case ev of {}
pushRShift _ _ (ETApp _ _) _ ev = case ev of {}
pushRShift _ _ (ECoLam _ _ _) _ ev = case ev of {}
pushRShift _ _ (ECoApp _ _) _ ev = case ev of {}
pushRShift _ _ (ECast _ _) _ ev = case ev of {}
pushRShift _ _ (ECastR _ _) _ ev = case ev of {}
pushRShift _ _ (ECase _ _ _) _ ev = case ev of {}
pushRShift _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushRShift _ _ (ELet _ _ _) _ ev = case ev of {}
pushRShift _ _ (EFix _ _) _ ev = case ev of {}
pushRShift _ _ (ETy _) _ ev = case ev of {}
pushRShift _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The match step of 'stepShift' for an ordinary match.
caseShift ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    CaseHit e alts e' ->
    Step sig (shiftE c (ECase e r alts)) (shiftE c e')
caseShift _ c (ECon _ _ _ ord xs kos es) _ alts (ACase l) = case lookupExpr alts l of
    IsExpr alt -> case shiftApplyOrd c ord alt xs kos es of
        Refl -> SCase (lookupShiftE c l)
caseShift _ _ (EVar _) _ _ ev = case ev of {}
caseShift _ _ (ELam _ _) _ _ ev = case ev of {}
caseShift _ _ (ELamR _ _) _ _ ev = case ev of {}
caseShift _ _ (EApp _ _) _ _ ev = case ev of {}
caseShift _ _ (ETLam _ _) _ _ ev = case ev of {}
caseShift _ _ (ETApp _ _) _ _ ev = case ev of {}
caseShift _ _ (ECoLam _ _ _) _ _ ev = case ev of {}
caseShift _ _ (ECoApp _ _) _ _ ev = case ev of {}
caseShift _ _ (ECast _ _) _ _ ev = case ev of {}
caseShift _ _ (ECastR _ _) _ _ ev = case ev of {}
caseShift _ _ (ECase _ _ _) _ _ ev = case ev of {}
caseShift _ _ (ECaseR _ _ _ _ _) _ _ ev = case ev of {}
caseShift _ _ (ELet _ _ _) _ _ ev = case ev of {}
caseShift _ _ (EFix _ _) _ _ ev = case ev of {}
caseShift _ _ (ETy _) _ _ ev = case ev of {}
caseShift _ _ (EAbsurd _ _) _ _ ev = case ev of {}

-- | The match step of 'stepShift' for a retained match.
caseRShift ::
    forall sig e'.
    foreach (c :: Nat) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    CaseRHit e co alts e' ->
    Step sig (shiftE c (ECaseR i e co r alts)) (shiftE c e')
caseRShift c _ (ECon _ _ [] ord [] [] es) _ _ alts (ACaseR l) = case lookupExpr alts l of
    IsExpr alt -> case shiftApplyOrd c ord alt [] [] es of
        Refl -> SCaseR (lookupShiftE c l)
caseRShift _ _ (ECon _ _ (_ : _) _ _ _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ECon _ _ [] _ (_ : _) _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ECon _ _ [] _ [] (_ : _) _) _ _ _ ev = case ev of {}
caseRShift _ _ (EVar _) _ _ _ ev = case ev of {}
caseRShift _ _ (ELam _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ELamR _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (EApp _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ETLam _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ETApp _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ECoLam _ _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ECoApp _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ECast _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ECastR _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ECase _ _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ECaseR _ _ _ _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ELet _ _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (EFix _ _) _ _ _ ev = case ev of {}
caseRShift _ _ (ETy _) _ _ _ ev = case ev of {}
caseRShift _ _ (EAbsurd _ _) _ _ _ ev = case ev of {}

{- | A coherent substitution keeps a step, when the substituted expression
is the canonical expression of its type form (for the step of a type
application). See Note [Retained subterms in the step lemmas].
-}
stepSubst ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (e :: Expr) ->
    Step sig e e' ->
    Step sig (substE c (cohRepl k0 e0) e) (substE c (cohRepl k0 e0) e')
stepSubst sig c k0 e0 ur (EApp f a) st = case st of
    SAppL st' -> SAppL (stepSubst sig c k0 e0 ur f st')
    SBeta -> betaSubst c k0 e0 f a ABeta
    SBetaR -> betaSubst c k0 e0 f a ABetaR
    SPushRApp -> SPushRApp
    SPushRAppR -> SPushRAppR
stepSubst sig c k0 e0 ur (ETApp e t) st = case st of
    STAppL st' -> STAppL (stepSubst sig c k0 e0 ur e st')
    STBeta -> tbetaSubst c k0 e0 ur e t ATBeta
    SPushRTApp -> SPushRTApp
stepSubst sig c k0 e0 ur (ECoApp f co) st = case st of
    SCoAppL st' -> SCoAppL (stepSubst sig c k0 e0 ur f st')
    SCoBeta -> cobetaSubst c k0 e0 f co ACoBeta
    SPushRCoApp -> SPushRCoApp
stepSubst sig c k0 e0 ur (ECast e co) st = case st of
    SCastCong st' -> SCastCong (stepSubst sig c k0 e0 ur e st')
    SCastLam lv -> SCastLam (lamSubst c (cohRepl k0 e0) lv)
    SCastNomR crv -> castNomRSubst sig c k0 e0 ur e co (ANomR crv)
    SPush eq -> pushSubst sig c k0 e0 ur e co (APush eq)
stepSubst sig c k0 e0 ur (ECastR e rco) st = case st of
    SCastRCong st' -> SCastRCong (stepSubst sig c k0 e0 ur e st')
    SCastRTrans crv -> castRTransSubst sig c k0 e0 ur e rco (ARTrans crv)
    SPushRCon eq -> pushRSubst sig c k0 e0 ur e rco (ARPush eq)
stepSubst sig c k0 e0 ur (ECase e r alts) st = case st of
    SCaseScrut st' -> SCaseScrut (stepSubst sig c k0 e0 ur e st')
    SCase l -> caseSubst sig c k0 e0 e r alts (ACase l)
stepSubst sig c k0 e0 ur (ECaseR i e co r alts) st = case st of
    SCaseRScrut st' -> SCaseRScrut (stepSubst sig c k0 e0 ur e st')
    SCaseR l -> caseRSubst c k0 e0 i e co r alts (ACaseR l)
stepSubst _ c k0 e0 _ (ELet _ a b) SLet = case substSubstE Zero c LeZero (cohRepl k0 e0) (termRepl a) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) a of
        Refl -> SLet
stepSubst _ c k0 e0 _ (EFix t e) SFix = case substSubstE Zero c LeZero (cohRepl k0 e0) (termRepl (EFix t e)) e of
    Refl -> SFix
stepSubst _ _ _ _ _ (EVar _) st = case st of {}
stepSubst _ _ _ _ _ (ELam _ _) st = case st of {}
stepSubst _ _ _ _ _ (ELamR _ _) st = case st of {}
stepSubst _ _ _ _ _ (ETLam _ _) st = case st of {}
stepSubst _ _ _ _ _ (ECoLam _ _ _) st = case st of {}
stepSubst _ _ _ _ _ (ECon _ _ _ _ _ _ _) st = case st of {}
stepSubst _ _ _ _ _ (ETy _) st = case st of {}
stepSubst _ _ _ _ _ (EAbsurd _ _) st = case st of {}

-- | The beta steps of 'stepSubst'.
betaSubst ::
    forall sig e'.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (f :: Expr) (a :: Expr) ->
    AppBeta f a e' ->
    Step sig (substE c (cohRepl k0 e0) (EApp f a)) (substE c (cohRepl k0 e0) e')
betaSubst c k0 e0 (ELam _ b) a ABeta = case substSubstE Zero c LeZero (cohRepl k0 e0) (termRepl a) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) a of
        Refl -> SBeta
betaSubst c k0 e0 (ELamR _ b) a ABetaR = case substSubstE Zero c LeZero (cohRepl k0 e0) (termRepl a) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) a of
        Refl -> SBetaR
betaSubst _ _ _ (EVar _) _ ev = case ev of {}
betaSubst _ _ _ (EApp _ _) _ ev = case ev of {}
betaSubst _ _ _ (ETLam _ _) _ ev = case ev of {}
betaSubst _ _ _ (ETApp _ _) _ ev = case ev of {}
betaSubst _ _ _ (ECoLam _ _ _) _ ev = case ev of {}
betaSubst _ _ _ (ECoApp _ _) _ ev = case ev of {}
betaSubst _ _ _ (ECast _ _) _ ev = case ev of {}
betaSubst _ _ _ (ECastR _ _) _ ev = case ev of {}
betaSubst _ _ _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
betaSubst _ _ _ (ECase _ _ _) _ ev = case ev of {}
betaSubst _ _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
betaSubst _ _ _ (ELet _ _ _) _ ev = case ev of {}
betaSubst _ _ _ (EFix _ _) _ ev = case ev of {}
betaSubst _ _ _ (ETy _) _ ev = case ev of {}
betaSubst _ _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The beta step of 'stepSubst' for a type application.
tbetaSubst ::
    forall sig e'.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (f :: Expr) (t :: Ty) ->
    TAppBeta f t e' ->
    Step sig (substE c (cohRepl k0 e0) (ETApp f t)) (substE c (cohRepl k0 e0) e')
tbetaSubst c k0 e0 ur (ETLam _ b) t ATBeta = case substSubstE Zero c LeZero (cohRepl k0 e0) (typeRepl t) b of
    Refl -> case substCohRepl c k0 e0 (CoRefl (TCon Zero [])) (unreflect t) of
        Refl -> case substUnreflect c k0 e0 t ur of
            Refl -> STBeta
tbetaSubst _ _ _ _ (EVar _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ELam _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ELamR _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (EApp _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ETApp _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ECoLam _ _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ECoApp _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ECast _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ECastR _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ECase _ _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ELet _ _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (EFix _ _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (ETy _) _ ev = case ev of {}
tbetaSubst _ _ _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The beta step of 'stepSubst' for a coercion application.
cobetaSubst ::
    forall sig e'.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (f :: Expr) (co :: Co) ->
    CoAppBeta f co e' ->
    Step sig (substE c (cohRepl k0 e0) (ECoApp f co)) (substE c (cohRepl k0 e0) e')
cobetaSubst c k0 e0 (ECoLam _ _ b) co ACoBeta = case substSubstE Zero c LeZero (cohRepl k0 e0) (coerRepl co) b of
    Refl -> SCoBeta
cobetaSubst _ _ _ (EVar _) _ ev = case ev of {}
cobetaSubst _ _ _ (ELam _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ELamR _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (EApp _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ETLam _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ETApp _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ECoApp _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ECast _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ECastR _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ECase _ _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ELet _ _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (EFix _ _) _ ev = case ev of {}
cobetaSubst _ _ _ (ETy _) _ ev = case ev of {}
cobetaSubst _ _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The push step of 'stepSubst'.
pushSubst ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (e :: Expr) (co :: Co) ->
    CastPush sig e co e' ->
    Step sig (substE c (cohRepl k0 e0) (ECast e co)) (substE c (cohRepl k0 e0) e')
pushSubst sig c k0 e0 ur (ECon _ j _ ord xs kos es) co (APush eq) = case substCoRight sig c k0 e0 ur co eq of
    Refl -> case substPushEsOrd c (cohRepl k0 e0) ord j co xs Zero kos es kos es of
        Refl -> case substPushKosOrd c (cohRepl k0 e0) ord j co xs Zero kos es kos es of
            Refl -> SPush Refl
pushSubst _ _ _ _ _ (EVar _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ELam _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ELamR _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (EApp _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ETLam _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ETApp _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ECoLam _ _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ECoApp _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ECast _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ECastR _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ECase _ _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ELet _ _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (EFix _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ETy _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The nominal-around-representational cast step of 'stepSubst'.
castNomRSubst ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (e :: Expr) (co :: Co) ->
    CastNomR sig e co e' ->
    Step sig (substE c (cohRepl k0 e0) (ECast e co)) (substE c (cohRepl k0 e0) e')
castNomRSubst sig c k0 e0 ur (ECastR _ rco) _ (ANomR crv) = SCastNomR (castRValSubst sig c k0 e0 ur rco crv)
castNomRSubst _ _ _ _ _ (EVar _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ELam _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ELamR _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (EApp _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ETLam _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ETApp _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ECoLam _ _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ECoApp _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ECast _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ECase _ _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ELet _ _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (EFix _ _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (ETy _) _ ev = case ev of {}
castNomRSubst _ _ _ _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The nested representational cast step of 'stepSubst'.
castRTransSubst ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (e :: Expr) (r2 :: RCo) ->
    CastRTrans sig e r2 e' ->
    Step sig (substE c (cohRepl k0 e0) (ECastR e r2)) (substE c (cohRepl k0 e0) e')
castRTransSubst sig c k0 e0 ur (ECastR _ r1) _ (ARTrans crv) = SCastRTrans (castRValSubst sig c k0 e0 ur r1 crv)
castRTransSubst _ _ _ _ _ (EVar _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ELam _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ELamR _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (EApp _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ETLam _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ETApp _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ECoLam _ _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ECoApp _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ECast _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ECon _ _ _ _ _ _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ECase _ _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ELet _ _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (EFix _ _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (ETy _) _ ev = case ev of {}
castRTransSubst _ _ _ _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The representational push step of 'stepSubst'.
pushRSubst ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (e :: Expr) (rco :: RCo) ->
    CastRPush sig e rco e' ->
    Step sig (substE c (cohRepl k0 e0) (ECastR e rco)) (substE c (cohRepl k0 e0) e')
pushRSubst sig c k0 e0 ur (ECon _ j _ ord xs kos es) rco (ARPush eq) = case substRCoRight sig c k0 e0 ur rco eq of
    Refl -> case substPushEsOrdR c (cohRepl k0 e0) ord j rco xs Zero kos es kos es of
        Refl -> case substPushKosOrdR c (cohRepl k0 e0) ord j rco xs Zero kos es kos es of
            Refl -> SPushRCon Refl
pushRSubst _ _ _ _ _ (EVar _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ELam _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ELamR _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (EApp _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ETLam _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ETApp _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ECoLam _ _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ECoApp _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ECast _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ECastR _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ECase _ _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ELet _ _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (EFix _ _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (ETy _) _ ev = case ev of {}
pushRSubst _ _ _ _ _ (EAbsurd _ _) _ ev = case ev of {}

-- | The match step of 'stepSubst' for an ordinary match.
caseSubst ::
    forall e'.
    foreach (sig :: Sig) (c :: Nat) (k0 :: Co) (e0 :: Expr) (e :: Expr) (r :: Ty) (alts :: List Expr) ->
    CaseHit e alts e' ->
    Step sig (substE c (cohRepl k0 e0) (ECase e r alts)) (substE c (cohRepl k0 e0) e')
caseSubst _ c k0 e0 (ECon _ _ _ ord xs kos es) _ alts (ACase l) = case lookupExpr alts l of
    IsExpr alt -> case substApplyOrd c (cohRepl k0 e0) ord alt xs kos es of
        Refl -> SCase (lookupSubstE c (cohRepl k0 e0) l)
caseSubst _ _ _ _ (EVar _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ELam _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ELamR _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (EApp _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ETLam _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ETApp _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ECoLam _ _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ECoApp _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ECast _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ECastR _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ECase _ _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ECaseR _ _ _ _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ELet _ _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (EFix _ _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (ETy _) _ _ ev = case ev of {}
caseSubst _ _ _ _ (EAbsurd _ _) _ _ ev = case ev of {}

-- | The match step of 'stepSubst' for a retained match.
caseRSubst ::
    forall sig e'.
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) (i :: Ty) (e :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    CaseRHit e co alts e' ->
    Step sig (substE c (cohRepl k0 e0) (ECaseR i e co r alts)) (substE c (cohRepl k0 e0) e')
caseRSubst c k0 e0 _ (ECon _ _ [] ord [] [] es) _ _ alts (ACaseR l) = case lookupExpr alts l of
    IsExpr alt -> case substApplyOrd c (cohRepl k0 e0) ord alt [] [] es of
        Refl -> SCaseR (lookupSubstE c (cohRepl k0 e0) l)
caseRSubst _ _ _ _ (ECon _ _ (_ : _) _ _ _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECon _ _ [] _ (_ : _) _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECon _ _ [] _ [] (_ : _) _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (EVar _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ELam _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ELamR _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (EApp _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ETLam _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ETApp _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECoLam _ _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECoApp _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECast _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECastR _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECase _ _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECaseR _ _ _ _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ELet _ _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (EFix _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ETy _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (EAbsurd _ _) _ _ _ ev = case ev of {}
