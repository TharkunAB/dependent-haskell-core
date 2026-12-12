{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typed usage preservation for call-by-need allocation.
module DHCore.Dep.Linear.TypedNeed (preserveNeedBeta) where

import DHCore.Dep.EraseThm.CallByNeed (NeedStep (NBeta))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Fresh (LetIndexOk)
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), TypedUsageOk (..), letIndexToTermVarOk)
import DHCore.Dep.Syntax (Expr (..))
import DHCore.Dep.Typing (HasType (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Tuple (Tuple3)

-- | The same annotation and binder depth determine the same grade.
multOfTyUnique :: MultOfTy depth mp p -> MultOfTy depth mp q -> p :~: q
multOfTyUnique MOOne MOOne = Refl
multOfTyUnique MOMany MOMany = Refl
multOfTyUnique MOVar MOVar = Refl
multOfTyUnique (MOMul p q) (MOMul p' q') = case multOfTyUnique p p' of
    Refl -> case multOfTyUnique q q' of
        Refl -> Refl

{- | Allocate an ordinary beta argument as an unevaluated let binding.
The new let needs its own index premise. The type and usage vector agree
with the application, including any uses charged to its argument.
-}
preserveNeedBeta ::
    HasType sig g (EApp (ELam mode mp dom body) arg) a ->
    TypedUsageOk sig g (EApp (ELam mode mp dom body) arg) a delta ->
    LetIndexOk mp body ->
    Tuple3
        (HasType sig g (ELet mp dom arg body) a)
        (TypedUsageOk sig g (ELet mp dom arg body) a delta)
        (NeedStep (eraseTerm (EApp (ELam mode mp dom body) arg)) (eraseTerm (ELet mp dom arg body)))
preserveNeedBeta (TyApp (TyLam kmp ka body fresh) arg) (TUOApp pm grade (TUOLam _ binderGrade usage use) argUsage) index =
    case multOfTyUnique grade binderGrade of
        Refl -> (TyLet kmp ka arg body fresh index, TUOLet pm grade argUsage usage use (letIndexToTermVarOk grade index), NBeta)
preserveNeedBeta (TyAppR f _) _ _ = case f of {}
preserveNeedBeta _ (TUOAppR _ _ f _) _ = case f of {}
