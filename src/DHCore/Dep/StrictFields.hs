{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Left-to-right evaluation contexts for the primitive fields of a constructor.
module DHCore.Dep.StrictFields where

import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax (PrimLit, SlotTag (..))
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A telescope position that contributes no runtime field.
data ErasedSlot (tag :: SlotTag) where
    EraseTy :: ErasedSlot TagTy
    EraseTyK :: ErasedSlot TagTyK
    EraseTyArr :: ErasedSlot TagTyArr
    EraseCo :: ErasedSlot TagCo

-- | A field whose value is not needed to observe the constructor.
data LazySlot (tag :: SlotTag) where
    LazyTm :: LazySlot TagTm
    LazyRet :: LazySlot TagRet

-- | Every strict field stores a literal. The other fields remain lazy.
type FieldsReady :: forall a. (PrimLit -> a) -> List SlotTag -> List a -> Type
data FieldsReady lit ord es where
    ReadyEnd :: FieldsReady lit [] es
    ReadyErased :: ErasedSlot t -> FieldsReady lit ord es -> FieldsReady lit (t : ord) es
    ReadyLazy :: LazySlot t -> FieldsReady lit ord es -> FieldsReady lit (t : ord) (e : es)
    ReadyPrim :: FieldsReady lit ord es -> FieldsReady lit (TagPrim : ord) (lit l : es)

-- | Step in the first strict field that has yet to reach a literal.
type FieldStep :: forall a. (PrimLit -> a) -> (a -> a -> Type) -> List SlotTag -> List a -> List a -> Type
data FieldStep lit red ord es es' where
    FieldHere :: red x x' -> FieldStep lit red (TagPrim : ord) (x : xs) (x' : xs)
    FieldPastPrim :: FieldStep lit red ord xs ys -> FieldStep lit red (TagPrim : ord) (lit l : xs) (lit l : ys)
    FieldPastLazy :: LazySlot t -> FieldStep lit red ord xs ys -> FieldStep lit red (t : ord) (e : xs) (e : ys)
    FieldPastErased :: ErasedSlot t -> FieldStep lit red ord xs ys -> FieldStep lit red (t : ord) xs ys

-- | An erased slot cannot consume a lazy term field.
disjointFields :: ErasedSlot t -> LazySlot t -> r
disjointFields EraseTy l = case l of {}
disjointFields EraseTyK l = case l of {}
disjointFields EraseTyArr l = case l of {}
disjointFields EraseCo l = case l of {}

-- | Literals cannot reduce, so a ready constructor has no field step.
readyNoFieldStep ::
    (forall l x r. red (lit l) x -> r) ->
    FieldsReady lit ord xs ->
    FieldStep lit red ord xs ys ->
    a
readyNoFieldStep _ ReadyEnd s = case s of {}
readyNoFieldStep no (ReadyErased _ d) (FieldPastErased _ s) = readyNoFieldStep no d s
readyNoFieldStep _ (ReadyErased e _) (FieldPastLazy l _) = disjointFields e l
readyNoFieldStep _ (ReadyErased e _) (FieldHere _) = case e of {}
readyNoFieldStep _ (ReadyErased e _) (FieldPastPrim _) = case e of {}
readyNoFieldStep no (ReadyLazy _ d) (FieldPastLazy _ s) = readyNoFieldStep no d s
readyNoFieldStep _ (ReadyLazy l _) (FieldPastErased e _) = disjointFields e l
readyNoFieldStep _ (ReadyLazy l _) (FieldHere _) = case l of {}
readyNoFieldStep _ (ReadyLazy l _) (FieldPastPrim _) = case l of {}
readyNoFieldStep no (ReadyPrim _) (FieldHere s) = no s
readyNoFieldStep no (ReadyPrim d) (FieldPastPrim s) = readyNoFieldStep no d s
readyNoFieldStep _ (ReadyPrim _) (FieldPastLazy l _) = case l of {}
readyNoFieldStep _ (ReadyPrim _) (FieldPastErased e _) = case e of {}

-- | Left-to-right selection preserves determinism of the field reduction.
fieldStepUnique ::
    (forall l x r. red (lit l) x -> r) ->
    (forall x a b. red x a -> red x b -> a :~: b) ->
    FieldStep lit red ord xs ys ->
    FieldStep lit red ord xs zs ->
    ys :~: zs
fieldStepUnique _ uniq (FieldHere s) (FieldHere t) = case uniq s t of Refl -> Refl
fieldStepUnique no _ (FieldHere s) (FieldPastPrim _) = no s
fieldStepUnique no _ (FieldPastPrim _) (FieldHere t) = no t
fieldStepUnique no u (FieldPastPrim s) (FieldPastPrim t) = case fieldStepUnique no u s t of Refl -> Refl
fieldStepUnique no u (FieldPastLazy _ s) (FieldPastLazy _ t) = case fieldStepUnique no u s t of Refl -> Refl
fieldStepUnique no u (FieldPastErased _ s) (FieldPastErased _ t) = fieldStepUnique no u s t
fieldStepUnique _ _ (FieldPastLazy l _) (FieldPastErased e _) = disjointFields e l
fieldStepUnique _ _ (FieldPastErased e _) (FieldPastLazy l _) = disjointFields e l
fieldStepUnique _ _ (FieldHere _) (FieldPastLazy l _) = case l of {}
fieldStepUnique _ _ (FieldHere _) (FieldPastErased e _) = case e of {}
fieldStepUnique _ _ (FieldPastPrim _) (FieldPastLazy l _) = case l of {}
fieldStepUnique _ _ (FieldPastPrim _) (FieldPastErased e _) = case e of {}
fieldStepUnique _ _ (FieldPastLazy l _) (FieldHere _) = case l of {}
fieldStepUnique _ _ (FieldPastErased e _) (FieldHere _) = case e of {}
fieldStepUnique _ _ (FieldPastLazy l _) (FieldPastPrim _) = case l of {}
fieldStepUnique _ _ (FieldPastErased e _) (FieldPastPrim _) = case e of {}

-- | The field either contains an observed literal or takes a step.
type Observation :: forall a. (PrimLit -> a) -> (a -> a -> Type) -> a -> Type
data Observation lit red e where
    Observed :: Is l -> Observation lit red (lit l)
    Reduces :: Is e' -> red e e' -> Observation lit red e

-- | A constructor is ready or steps in one selected field.
type FieldProgress :: forall a. (PrimLit -> a) -> (a -> a -> Type) -> List SlotTag -> List a -> Type
data FieldProgress lit red ord es where
    AllReady :: FieldsReady lit ord es -> FieldProgress lit red ord es
    NextField :: Is xs -> FieldStep lit red ord es xs -> FieldProgress lit red ord es

-- | Lift the result of a field scan past a type or coercion binder.
skipErased :: ErasedSlot t -> FieldProgress lit red ord es -> FieldProgress lit red (t : ord) es
skipErased t (AllReady ready) = AllReady (ReadyErased t ready)
skipErased t (NextField (Is xs) s) = NextField (Is xs) (FieldPastErased t s)

-- | Lift the result of a field scan past a lazy field.
skipLazy ::
    forall {a} {lit :: PrimLit -> a} {red :: a -> a -> Type} t ord es.
    foreach (e :: a) -> LazySlot t -> FieldProgress lit red ord es -> FieldProgress lit red (t : ord) (e : es)
skipLazy _ t (AllReady ready) = AllReady (ReadyLazy t ready)
skipLazy e t (NextField (Is xs) s) = NextField (Is (e : xs)) (FieldPastLazy t s)

-- | Lift the result of a field scan past an observed primitive.
skipLiteral ::
    forall {a} {lit :: PrimLit -> a} {red :: a -> a -> Type} ord es.
    foreach (l :: PrimLit) -> foreach (v :: a) -> v :~: lit l -> FieldProgress lit red ord es -> FieldProgress lit red (TagPrim : ord) (v : es)
skipLiteral _ _ Refl (AllReady ready) = AllReady (ReadyPrim ready)
skipLiteral _ v Refl (NextField (Is xs) s) = NextField (Is (v : xs)) (FieldPastPrim s)

-- | Find the first pending primitive field using the supplied evaluator.
scanFields ::
    forall {a} {lit :: PrimLit -> a} {red :: a -> a -> Type}.
    (foreach (v :: a) -> Maybe (Observation lit red v)) ->
    foreach (ord :: List SlotTag) (es :: List a) -> Maybe (FieldProgress lit red ord es)
scanFields _ [] _ = Just (AllReady ReadyEnd)
scanFields obs (tag : ord) es = case tag of
    TagTy -> skipErased EraseTy <$> scanFields obs ord es
    TagTyK -> skipErased EraseTyK <$> scanFields obs ord es
    TagTyArr -> skipErased EraseTyArr <$> scanFields obs ord es
    TagCo -> skipErased EraseCo <$> scanFields obs ord es
    TagTm -> case es of
        [] -> Nothing
        x : xs -> skipLazy x LazyTm <$> scanFields obs ord xs
    TagRet -> case es of
        [] -> Nothing
        x : xs -> skipLazy x LazyRet <$> scanFields obs ord xs
    TagPrim -> case es of
        [] -> Nothing
        x : xs -> case obs x of
            Just (Observed (Is l)) -> skipLiteral l x Refl <$> scanFields obs ord xs
            Just (Reduces (Is v) s) -> Just (NextField (Is (v : xs)) (FieldHere s))
            Nothing -> Nothing

-- | Remove a telescope position with no runtime term.
pastErased :: ErasedSlot t -> FieldStep lit red (t : ord) xs ys -> FieldStep lit red ord xs ys
pastErased _ (FieldPastErased _ s) = s
pastErased e (FieldPastLazy l _) = disjointFields e l
pastErased e (FieldPastPrim _) = case e of {}
pastErased e (FieldHere _) = case e of {}

-- | A lazy prefix preserves its head field.
data LazyTail lit red ord x xs fs where
    LazyTail :: FieldStep lit red ord xs ys -> LazyTail lit red ord x xs (x : ys)

-- | Project the reduction below a lazy field.
pastLazy :: LazySlot t -> FieldStep lit red (t : ord) (x : xs) fs -> LazyTail lit red ord x xs fs
pastLazy _ (FieldPastLazy _ s) = LazyTail s
pastLazy l (FieldPastErased e _) = disjointFields e l
pastLazy l (FieldHere _) = case l of {}
pastLazy l (FieldPastPrim _) = case l of {}
