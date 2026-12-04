{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check constructor arguments in declaration order.
module DHCore.Dep.Check.Slots (checkSlots) where

import Control.Monad.Chain.Dependent (bindMaybeDep2, (>>=?))
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import GHC.List (List)

-- | Consume one slot and its corresponding argument at each step.
checkSlots ::
    (foreach (x :: I.Ty s) (k :: Kind) -> Maybe (HasKind sig g (I.forgetTy x) k)) ->
    (foreach (c :: I.Co s) (l :: Ty) (r :: Ty) -> Maybe (CoHas sig g (I.forgetCo c) l r)) ->
    (foreach (c :: I.RCo s) (l :: Ty) (r :: Ty) -> Maybe (RCoHas sig g (I.forgetRCo c) l r)) ->
    (foreach (e :: I.Expr s) (a :: Ty) -> Maybe (HasType sig g (I.forgetE e) a)) ->
    foreach (slots :: List Slot) (xs :: List (I.Ty s)) (kos :: List (I.RArg s)) (es :: List (I.Expr s)) (env :: List Ty) ->
    Maybe (SlotsOk sig g slots (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) env)
checkSlots ty nom rep term slots xs kos es env = case slots of
    [] -> case xs of
        [] -> case kos of
            [] -> case es of
                [] -> Just SlotsNil
                _ -> Nothing
            _ -> Nothing
        _ -> Nothing
    slot : rest -> case slot of
        SEx k -> case xs of
            x : more -> bindMaybeDep2 (ty x (substParamsKind env k)) (checkSlots ty nom rep term rest more kos es (I.forgetTy x : env)) (\d ds -> Just (SlotsEx d ds))
            [] -> Nothing
        SEq (MkEqn l r) -> case kos of
            arg : more -> case arg of
                I.RANom c -> bindMaybeDep2 (nom c (substParams env l) (substParams env r)) (checkSlots ty nom rep term rest xs more es env) (\d ds -> Just (SlotsEq d ds))
                _ -> Nothing
            _ -> Nothing
        SEqR (MkEqn l r) -> case kos of
            arg : more -> case arg of
                I.RARep c -> bindMaybeDep2 (rep c (substParams env l) (substParams env r)) (checkSlots ty nom rep term rest xs more es env) (\d ds -> Just (SlotsEqR d ds))
                _ -> Nothing
            _ -> Nothing
        SPrimField p -> case es of
            e : more -> bindMaybeDep2 (term e (TPrim p)) (checkSlots ty nom rep term rest xs kos more env) (\d ds -> Just (SlotsPrim d ds))
            [] -> Nothing
        SField f -> case es of
            e : more -> bindMaybeDep2 (term e (substParams env f)) (checkSlots ty nom rep term rest xs kos more env) (\d ds -> Just (SlotsField d ds))
            [] -> Nothing
        SRField f -> case es of
            e : more -> bindMaybeDep2 (term e (substParams env f)) (checkSlots ty nom rep term rest xs kos more (reflect (I.forgetE e) : env)) (\d ds -> Just (SlotsFieldR d ds))
            [] -> Nothing
