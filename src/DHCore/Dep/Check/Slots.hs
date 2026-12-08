{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check constructor arguments in declaration order.
module DHCore.Dep.Check.Slots (TypeChecks (..), TermChecks (..), CoArgChecks (..), checkSlots) where

import Control.Monad.Chain.Dependent (bindMaybeDep2)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | One kind check per original type child, in source order.
data TypeChecks sig g ts where
    NoTypeChecks :: TypeChecks sig g []
    CheckType ::
        Is t ->
        (foreach (k :: Kind) -> Maybe (HasKind sig g t k)) ->
        TypeChecks sig g ts ->
        TypeChecks sig g (t : ts)

-- | Store the field or alternative and its expected-type check.
data TermChecks sig g es where
    NoTermChecks :: TermChecks sig g []
    CheckTerm :: Is e -> (foreach (t :: Ty) -> Maybe (HasType sig g e t)) -> TermChecks sig g es -> TermChecks sig g (e : es)

-- | A constructor equation requires a nominal or representational argument.
data CoArgChecks sig g args where
    NoCoArgChecks :: CoArgChecks sig g []
    CheckNom :: Is c -> (foreach (l :: Ty) (r :: Ty) -> Maybe (CoHas sig g c l r)) -> CoArgChecks sig g cs -> CoArgChecks sig g (RANom c : cs)
    CheckRep :: (foreach (l :: Ty) (r :: Ty) -> Maybe (RCoHas sig g c l r)) -> CoArgChecks sig g cs -> CoArgChecks sig g (RARep c : cs)
    CheckSizeOrd :: (foreach (p :: Ty) -> Maybe (SizeOrdHas sig g ev p)) -> CoArgChecks sig g cs -> CoArgChecks sig g (RASizeOrd ev : cs)
    CheckSizeSub :: CoArgChecks sig g (RASizeSub sc : cs)
    PhantomArg :: CoArgChecks sig g (RAPhant l r : cs)

-- | Consume the check for the argument required by each constructor slot.
checkSlots ::
    foreach (slots :: List Slot) ->
    TypeChecks sig g xs ->
    CoArgChecks sig g kos ->
    TermChecks sig g es ->
    foreach (env :: List Arg) -> Maybe (SlotsOk sig g slots xs kos es env)
checkSlots [] NoTypeChecks NoCoArgChecks NoTermChecks _ = Just SlotsNil
checkSlots (SEx k : slots) (CheckType (Is x) atKind xs) kos es env =
    bindMaybeDep2 (atKind (substParamsKindD Zero env k)) (checkSlots slots xs kos es (ArgTy x : env)) (\d ds -> Just (SlotsEx d ds))
checkSlots (SEq (MkEqn l r) : slots) xs (CheckNom (Is c) atEnds kos) es env =
    bindMaybeDep2 (atEnds (substParamsD Zero env l) (substParamsD Zero env r)) (checkSlots slots xs kos es (ArgCo c : env)) (\d ds -> Just (SlotsEq d ds))
checkSlots (SEqR (MkEqn l r) : slots) xs (CheckRep atEnds kos) es env =
    bindMaybeDep2 (atEnds (substParamsD Zero env l) (substParamsD Zero env r)) (checkSlots slots xs kos es env) (\d ds -> Just (SlotsEqR d ds))
checkSlots (SPrimField p : slots) xs kos (CheckTerm _ atType es) env =
    bindMaybeDep2 (atType (TPrim p)) (checkSlots slots xs kos es env) (\d ds -> Just (SlotsPrim d ds))
checkSlots (SSizeOrd rel s l r : slots) xs (CheckSizeOrd atPred kos) es env =
    bindMaybeDep2 (atPred (sizeOrdPred rel s (substParamsD Zero env l) (substParamsD Zero env r))) (checkSlots slots xs kos es env) (\d ds -> Just (SlotsSizeOrd d ds))
checkSlots (SField _ f : slots) xs kos (CheckTerm (Is e) atType es) env =
    bindMaybeDep2 (atType (substParamsD Zero env f)) (checkSlots slots xs kos es (ArgTy (reflect e) : env)) (\d ds -> Just (SlotsField d ds))
checkSlots _ _ _ _ _ = Nothing
