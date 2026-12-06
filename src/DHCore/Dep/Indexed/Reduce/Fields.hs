{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Select a strict field directly in a finite constructor spine.
module DHCore.Dep.Indexed.Reduce.Fields (FiniteField (..), FieldResult (..), scan, ready) where

import DHCore.Dep.Indexed
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (PrimFieldReduction)
import DHCore.Dep.StrictFields
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (Entry)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat)
import GHC.List (List)

-- | A primitive-field step between finite terms with a raw witness.
type FiniteField :: forall {s}. Sig -> List Entry -> Expr s -> Expr s -> Type
data FiniteField sig g e target where
    FiniteField :: PrimFieldReduction sig g (forgetE e) (forgetE target) -> FiniteField sig g e target

-- | A strict scan either reaches a constructor value or changes one finite field.
type FieldResult :: Sig -> List Entry -> Scope -> List R.SlotTag -> List R.Expr -> Type
data FieldResult sig g s ord es where
    Ready :: FieldsReady R.ELit ord es -> FieldResult sig g s ord es
    Field :: foreach (fs :: List (Expr s)) -> FieldStep R.ELit (PrimFieldReduction sig g) ord es (forgetEs fs) -> FieldResult sig g s ord es

forgetReady :: forall {d :: Nat} {n :: Nat} ord. foreach (es :: List (Expr (Bounds d n))) -> FieldsReady ELit ord es -> FieldsReady R.ELit ord (forgetEs es)
forgetReady es r = case r of
    ReadyEnd -> ReadyEnd
    ReadyErased tag rest -> ReadyErased tag (forgetReady es rest)
    ReadyLazy tag rest -> case es of
        _ : xs -> ReadyLazy tag (forgetReady xs rest)
    ReadyPrim rest -> case es of
        _ : xs -> ReadyPrim (forgetReady xs rest)

forgetField :: forall {d :: Nat} {n :: Nat} sig g ord. foreach (es :: List (Expr (Bounds d n))) (fs :: List (Expr (Bounds d n))) -> FieldStep ELit (FiniteField sig g) ord es fs -> FieldStep R.ELit (PrimFieldReduction sig g) ord (forgetEs es) (forgetEs fs)
forgetField es fs st = case st of
    FieldHere (FiniteField s) -> FieldHere s
    FieldPastPrim s -> case es of
        _ : xs -> case fs of
            _ : ys -> FieldPastPrim (forgetField xs ys s)
    FieldPastLazy tag s -> case es of
        _ : xs -> case fs of
            _ : ys -> FieldPastLazy tag (forgetField xs ys s)
    FieldPastErased tag s -> FieldPastErased tag (forgetField es fs s)

-- | Observe fields in tag order and retain the result in its original scope.
scan :: forall {d :: Nat} {n :: Nat} sig g. (foreach (v :: Expr (Bounds d n)) -> Maybe (Observation ELit (FiniteField sig g) v)) -> foreach (ord :: List R.SlotTag) (es :: List (Expr (Bounds d n))) -> Maybe (FieldResult sig g (Bounds d n) ord (forgetEs es))
scan obs ord es = case scanFields obs ord es of
    Just (AllReady r) -> Just (Ready (forgetReady es r))
    Just (NextField (Is fs) st) -> Just (Field fs (forgetField es fs st))
    Nothing -> Nothing

-- | A value must already store bare literals at every strict position.
ready :: forall {d :: Nat} {n :: Nat}. foreach (ord :: List R.SlotTag) (es :: List (Expr (Bounds d n))) -> Maybe (FieldsReady R.ELit ord (forgetEs es))
ready ord es = case scanFields literal ord es of
    Just (AllReady r) -> Just (forgetReady es r)
    _ -> Nothing
  where
    literal :: forall {d1 :: Nat} {n1 :: Nat}. foreach (e :: Expr (Bounds d1 n1)) -> Maybe (Observation ELit (FiniteField [] []) e)
    literal (ELit l) = Just (Observed (Is l))
    literal _ = Nothing
