{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Transport a checked telescope to its relevant context.
module DHCore.Dep.ContextRelevance (relWfCtx) where

import DHCore.Dep.LocalContext
import DHCore.Dep.Rel (relWkKind)
import DHCore.Dep.Syntax (Kind (..), Ty (TPrim))
import DHCore.Dep.Typing
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The binder of a well-kinded forall stays well formed in the relevant context.
indexKindScope :: foreach (g :: List Entry) -> WfKind sig g k -> WfKind sig (relCtx g) k
indexKindScope g wk = case relWkKind g (KAll (KTm TyMatch Refl) wk KMatchability) of KAll _ w _ -> w

-- | Preserve the runtime sort in the relevant context.
runtimeScope :: foreach (g :: List Entry) -> RuntimeType sig g t -> RuntimeType sig (relCtx g) t
runtimeScope g (LiftedResult ka) = LiftedResult (relWkKind g ka)
runtimeScope g (SoloResult ka) = SoloResult (relWkKind g ka)
runtimeScope _ PrimitiveResult = PrimitiveResult

-- | Relax an entry in the context formed by the preceding binders.
relevantEntry :: foreach (g :: List Entry) (en :: Entry) -> WfEntry sig g en -> WfEntry sig (relCtx g) (relEntry en)
relevantEntry _ (EType KType) (TypeEntry WfKType) = TypeEntry WfKType
relevantEntry _ (EType (KUnboxed _)) (TypeEntry wk) = case wk of {}
relevantEntry g (EType (KTy _)) (TypeEntry wk) = RelevantEntry (runtimeScope g (indexRuntime wk))
relevantEntry g (EType (KFun _ _ _)) (TypeEntry wk) = TypeEntry (indexKindScope g wk)
relevantEntry g (EType (KCoFun _ _ _)) (TypeEntry wk) = TypeEntry (indexKindScope g wk)
relevantEntry g (ETerm _) (TermEntry ka) = TermEntry (runtimeScope g ka)
relevantEntry g (ERet _) (RetEntry ka) = RetEntry (runtimeScope g ka)
relevantEntry g (ETypeR _) (RelevantEntry ka) = RelevantEntry (runtimeScope g ka)
relevantEntry g (ECoer _ _) (NomEntry ka kb) = NomEntry (relWkKind g ka) (relWkKind g kb)
relevantEntry g (ECoerR _ _) (RepEntry ka kb) = RepEntry (relWkKind g ka) (relWkKind g kb)
relevantEntry _ (ECoerR (TPrim _) (TPrim _)) (RepPrimEntry eq) = RepPrimEntry eq
relevantEntry g (ESizeOrd _) (SizeOrdEntry isp kp) = SizeOrdEntry isp (relWkKind g kp)
relevantEntry g (ESizeSub _ _) (SizeSubEntry ka kb) = SizeSubEntry (relWkKind g ka) (relWkKind g kb)

-- | Admit relevant index variables in a checked context.
relWfCtx :: foreach (g :: List Entry) -> WfCtx sig g -> WfCtx sig (relCtx g)
relWfCtx [] EmptyCtx = EmptyCtx
relWfCtx (en : g) (ExtendCtx we wg) = ExtendCtx (relevantEntry g en we) (relWfCtx g wg)
