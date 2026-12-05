{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | A computed endpoint of a local coercion stays in its finite scope.
module DHCore.Dep.Indexed.Ends where

import qualified DHCore.Dep.Ends as E
import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Fixed (fixedCo, fixedRCo, recoverTy)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.StepLemmas (shiftCoRight, shiftRCoRight)
import qualified DHCore.Dep.Syntax as R
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A successful nominal right endpoint has a finite image.
coTarget :: foreach (n :: Nat) (sig :: Sig) (co :: Co (Bounds n n)) (t :: R.Ty) -> E.coRight sig (forgetCo co) :~: Just t -> ImageTy (Bounds n n) t
coTarget n sig co t ok = case fixedCo n co of
    Refl -> case shiftCoRight sig n (forgetCo co) ok of
        Refl -> case ok of Refl -> recoverTy n t Refl

-- | A successful representational right endpoint has a finite image.
rcoTarget :: foreach (n :: Nat) (sig :: Sig) (co :: RCo (Bounds n n)) (t :: R.Ty) -> E.rcoRight sig (forgetRCo co) :~: Just t -> ImageTy (Bounds n n) t
rcoTarget n sig co t ok = case fixedRCo n co of
    Refl -> case shiftRCoRight sig n (forgetRCo co) ok of
        Refl -> case ok of Refl -> recoverTy n t Refl

-- | Recover the finite arguments of a datatype-headed application.
spineArguments ::
    forall {c :: Nat} {n :: Nat} d ts.
    foreach (t :: Ty (Bounds c n)) (args :: List (Ty (Bounds c n))) ->
    R.tConSpineAcc (forgetTy t) (forgetTys args) :~: R.IsConSpine d ts ->
    ImageTys (Bounds c n) ts
spineArguments (TCon _) args Refl = ImageTys (Is args) Refl
spineArguments (TApp f x) args eq = spineArguments f (x : args) eq
spineArguments (TVar _) _ eq = noSpine eq
spineArguments TMatchability _ eq = noSpine eq
spineArguments (TArr _ _ _) _ eq = noSpine eq
spineArguments (TAll _ _ _) _ eq = noSpine eq
spineArguments (TExists _ _ _) _ eq = noSpine eq
spineArguments (TPi _ _ _) _ eq = noSpine eq
spineArguments (TCoArr _ _ _) _ eq = noSpine eq
spineArguments (TCoArrR _ _ _) _ eq = noSpine eq
spineArguments (THidden _) _ eq = castSpine eq
spineArguments (TFam _ _) _ eq = castSpine eq
spineArguments (TPrim _) _ eq = noSpine eq
spineArguments (TCast _ _) _ eq = castSpine eq
spineArguments (TPro _ _ _ _) _ eq = noSpine eq
spineArguments (TTm _) _ eq = noSpine eq
spineArguments (TCo _) _ eq = noSpine eq

noSpine :: R.NoConSpine :~: R.IsConSpine d ts -> a
noSpine eq = case eq of {}

castSpine :: R.IsCastSpine :~: R.IsConSpine d ts -> a
castSpine eq = case eq of {}

-- | A successful constructor head exposes its raw endpoint and spine.
data ConstructorEnd (result :: Maybe R.Ty) (d :: Nat) (ts :: List R.Ty) where
    ConstructorEnd :: Is t -> result :~: Just t -> R.tConSpine t :~: R.IsConSpine d ts -> ConstructorEnd result d ts

constructorEnd :: forall d ts. foreach (result :: Maybe R.Ty) -> E.conEndOf result :~: R.IsConSpine d ts -> ConstructorEnd result d ts
constructorEnd Nothing eq = case eq of {}
constructorEnd (Just t) eq = ConstructorEnd (Is t) Refl eq

-- | Constructor parameters obtained by pushing nominal evidence.
coTargetArgs :: forall d ts. foreach (n :: Nat) (sig :: Sig) (co :: Co (Bounds n n)) -> E.conEndOf (E.coRight sig (forgetCo co)) :~: R.IsConSpine d ts -> ImageTys (Bounds n n) ts
coTargetArgs n sig co eq = case constructorEnd (E.coRight sig (forgetCo co)) eq of
    ConstructorEnd (Is t) ok spine -> case coTarget n sig co t ok of
        ImageTy (Is x) Refl -> spineArguments x [] spine

-- | Constructor parameters obtained by pushing representational evidence.
rcoTargetArgs :: forall d ts. foreach (n :: Nat) (sig :: Sig) (co :: RCo (Bounds n n)) -> E.conEndOf (E.rcoRight sig (forgetRCo co)) :~: R.IsConSpine d ts -> ImageTys (Bounds n n) ts
rcoTargetArgs n sig co eq = case constructorEnd (E.rcoRight sig (forgetRCo co)) eq of
    ConstructorEnd (Is t) ok spine -> case rcoTarget n sig co t ok of
        ImageTy (Is x) Refl -> spineArguments x [] spine
