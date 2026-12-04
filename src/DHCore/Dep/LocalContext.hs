{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Declaration evidence for each entry of a local telescope.
module DHCore.Dep.LocalContext where

import DHCore.Dep.Context
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk, runtimeWk, wfKindWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:))
import GHC.List (List)

-- | Evidence for an entry in the context preceding it.
type WfEntry :: Sig -> List Entry -> Entry -> Type
data WfEntry sig g en where
    TypeEntry :: WfKind sig g k -> WfEntry sig g (EType k)
    TermEntry :: RuntimeType sig g a -> WfEntry sig g (ETerm a)
    RetEntry :: RuntimeType sig g a -> WfEntry sig g (ERet a)
    RelevantEntry :: RuntimeType sig g a -> WfEntry sig g (ETypeR a)
    NomEntry :: HasKind sig g a k -> HasKind sig g b k -> WfEntry sig g (ECoer a b)
    RepEntry :: HasKind sig g a KType -> HasKind sig g b KType -> WfEntry sig g (ECoerR a b)
    RepPrimEntry :: primRep p :~: primRep q -> WfEntry sig g (ECoerR (TPrim p) (TPrim q))

-- | Each entry is checked against its tail.
type WfCtx :: Sig -> List Entry -> Type
data WfCtx sig g where
    EmptyCtx :: WfCtx sig []
    ExtendCtx :: WfEntry sig g en -> WfCtx sig g -> WfCtx sig (en : g)

-- | Insert one binder in the scope of a checked entry.
weakenWfEntry ::
    foreach (sig :: Sig) (g :: List Entry) (en :: Entry) ->
    WfEntry sig g en -> WfEntry sig (b : g) (shiftEntry Zero en)
weakenWfEntry sig g (EType k) (TypeEntry wk) = TypeEntry (wfKindWk sig Zero g k InsZ wk)
weakenWfEntry sig g (ETerm a) (TermEntry ka) = TermEntry (runtimeWk sig Zero g a InsZ ka)
weakenWfEntry sig g (ERet a) (RetEntry ka) = RetEntry (runtimeWk sig Zero g a InsZ ka)
weakenWfEntry sig g (ETypeR a) (RelevantEntry ka) = RelevantEntry (runtimeWk sig Zero g a InsZ ka)
weakenWfEntry sig g (ECoer a b) (NomEntry ka kb) = NomEntry (kindWk sig Zero g a InsZ ka) (kindWk sig Zero g b InsZ kb)
weakenWfEntry sig g (ECoerR a b) (RepEntry ka kb) = RepEntry (kindWk sig Zero g a InsZ ka) (kindWk sig Zero g b InsZ kb)
weakenWfEntry _ _ (ECoerR (TPrim _) (TPrim _)) (RepPrimEntry eq) = RepPrimEntry eq

-- | Recover an entry's evidence at its occurrence.
lookupEntryWf ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x en ->
    WfEntry sig g en
lookupEntryWf _ [] EmptyCtx l = case l of {}
lookupEntryWf sig (b : g) (ExtendCtx wb _) EHere = weakenWfEntry sig g b wb
lookupEntryWf sig (_ : g) (ExtendCtx _ wg) (EThere l) =
    case entryAt g l of Is b -> weakenWfEntry sig g b (lookupEntryWf sig g wg l)

-- | The runtime sort carried by a well-formed index kind.
indexRuntime :: WfKind sig g (KTy a) -> RuntimeType sig g a
indexRuntime WfKPrimIndex = PrimitiveResult
indexRuntime (WfKTy ka) = LiftedResult ka
