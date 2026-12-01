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
    applyOrdSlotOrder (..),
    applySlotsFields (..),
    pushKosOrdSlotOrder (..),
    pushEsOrdSlotOrder (..),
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
    substCoLeft (..),
    substCoRight (..),
    stepShift (..),
    AppBeta (..),
    TAppBeta (..),
    CoAppBeta (..),
    CastPush (..),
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
stepShift sig c (ETApp e t) st = case st of
    STAppL st' -> STAppL (stepShift sig c e st')
    STBeta -> tbetaShift c e t ATBeta
stepShift sig c (ECoApp f co) st = case st of
    SCoAppL st' -> SCoAppL (stepShift sig c f st')
    SCoBeta -> cobetaShift c f co ACoBeta
stepShift sig c (ECast e co) st = case st of
    SCastCong st' -> SCastCong (stepShift sig c e st')
    SCastLam lv -> SCastLam (lamShift c lv)
    SPush eq -> pushShift sig c e co (APush eq)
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
pushShift _ _ (ECase _ _ _) _ ev = case ev of {}
pushShift _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushShift _ _ (ELet _ _ _) _ ev = case ev of {}
pushShift _ _ (EFix _ _) _ ev = case ev of {}
pushShift _ _ (ETy _) _ ev = case ev of {}
pushShift _ _ (EAbsurd _ _) _ ev = case ev of {}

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
stepSubst sig c k0 e0 ur (ETApp e t) st = case st of
    STAppL st' -> STAppL (stepSubst sig c k0 e0 ur e st')
    STBeta -> tbetaSubst c k0 e0 ur e t ATBeta
stepSubst sig c k0 e0 ur (ECoApp f co) st = case st of
    SCoAppL st' -> SCoAppL (stepSubst sig c k0 e0 ur f st')
    SCoBeta -> cobetaSubst c k0 e0 f co ACoBeta
stepSubst sig c k0 e0 ur (ECast e co) st = case st of
    SCastCong st' -> SCastCong (stepSubst sig c k0 e0 ur e st')
    SCastLam lv -> SCastLam (lamSubst c (cohRepl k0 e0) lv)
    SPush eq -> pushSubst sig c k0 e0 ur e co (APush eq)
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
pushSubst _ _ _ _ _ (ECase _ _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ECaseR _ _ _ _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ELet _ _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (EFix _ _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (ETy _) _ ev = case ev of {}
pushSubst _ _ _ _ _ (EAbsurd _ _) _ ev = case ev of {}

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
caseRSubst _ _ _ _ (ECase _ _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ECaseR _ _ _ _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ELet _ _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (EFix _ _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (ETy _) _ _ _ ev = case ev of {}
caseRSubst _ _ _ _ (EAbsurd _ _) _ _ _ ev = case ev of {}
