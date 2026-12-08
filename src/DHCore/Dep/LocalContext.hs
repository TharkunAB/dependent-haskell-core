{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Declaration evidence for each entry of a local telescope.
module DHCore.Dep.LocalContext where

import DHCore.Dep.Context
import DHCore.Dep.Prim (UnliftedRep (ZeroBitRep))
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
    NomEntry :: HasKind sig g a k1 -> HasKind sig g b k2 -> WfEntry sig g (ECoer a b)
    RepEntry :: HasKind sig g a KType -> HasKind sig g b KType -> WfEntry sig g (ECoerR a b)
    RepPrimEntry :: primRep p :~: primRep q -> WfEntry sig g (ECoerR (TPrim p) (TPrim q))
    SizeOrdEntry :: IsSizeOrdPred p -> HasKind sig g p (KUnboxed ZeroBitRep) -> WfEntry sig g (ESizeOrd p)
    SizeSubEntry :: HasKind sig g a KType -> HasKind sig g b KType -> WfEntry sig g (ESizeSub a b)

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
weakenWfEntry sig g (ESizeOrd p) (SizeOrdEntry isp kp) = SizeOrdEntry (isSizeOrdPredShift @Zero isp) (kindWk sig Zero g p InsZ kp)
weakenWfEntry sig g (ESizeSub a b) (SizeSubEntry ka kb) = SizeSubEntry (kindWk sig Zero g a InsZ ka) (kindWk sig Zero g b InsZ kb)

{- Note [Single-pass context lookup]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'lookupEntryWf' previously called 'entryAt' at each 'EThere' step, which
shifted the target entry O(k^2) times at depth k. 'lookupEntryWfWith'
carries the shifted entry alongside its weakened 'WfEntry' so each step
shifts once (O(k)).

The specialized accessors ('lookupTermRuntime', 'lookupRetRuntime',
'lookupRelRuntime') let callers place the lookup lazily inside
'TypedSynth', avoiding all weakening work when the runtime sort of a
variable occurrence is not demanded.
-}

-- | An entry value paired with its well-formedness evidence.
type LookedUpWf :: Sig -> List Entry -> Entry -> Type
data LookedUpWf sig g en where
    LookedUpWf :: Is en -> WfEntry sig g en -> LookedUpWf sig g en

-- | Recover an entry and its evidence in one traversal of the lookup path.
lookupEntryWfWith ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x en ->
    LookedUpWf sig g en
lookupEntryWfWith _ [] EmptyCtx l = case l of {}
lookupEntryWfWith sig (b : g) (ExtendCtx wb _) EHere =
    LookedUpWf (Is (shiftEntry Zero b)) (weakenWfEntry sig g b wb)
lookupEntryWfWith sig (_ : g) (ExtendCtx _ wg) (EThere l) =
    case lookupEntryWfWith sig g wg l of
        LookedUpWf (Is b) wb -> LookedUpWf (Is (shiftEntry Zero b)) (weakenWfEntry sig g b wb)

-- | Recover an entry's evidence at its occurrence.
lookupEntryWf ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x en ->
    WfEntry sig g en
lookupEntryWf sig g wg l = case lookupEntryWfWith sig g wg l of
    LookedUpWf _ wb -> wb

-- | Recover the runtime sort of a term variable.
lookupTermRuntime ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x (ETerm a) ->
    RuntimeType sig g a
lookupTermRuntime sig g wg l = case lookupEntryWf sig g wg l of
    TermEntry r -> r

-- | Recover the runtime sort of a retained term variable.
lookupRetRuntime ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x (ERet a) ->
    RuntimeType sig g a
lookupRetRuntime sig g wg l = case lookupEntryWf sig g wg l of
    RetEntry r -> r

-- | Recover the runtime sort of a relevant variable.
lookupRelRuntime ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    LookupEntry g x (ETypeR a) ->
    RuntimeType sig g a
lookupRelRuntime sig g wg l = case lookupEntryWf sig g wg l of
    RelevantEntry r -> r

-- | The runtime sort carried by a well-formed index kind.
indexRuntime :: WfKind sig g (KTy a) -> RuntimeType sig g a
indexRuntime WfKPrimIndex = PrimitiveResult
indexRuntime (WfKTy ka) = LiftedResult ka
