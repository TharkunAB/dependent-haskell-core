{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Lemmas about the judgments of "DHCore.Dep.Typing" that the preservation
proof uses.
-}
module DHCore.Dep.Meta (
    coClosed,
    coClosedArgs,
    substTysSnoc,
    appendNil,
    appendSnoc,
    substAltTy,
    reflectEq,
    reflectsEq,
    applyAlt,
) where

import DHCore.Arith (Le (..))
import DHCore.Dep.Lemmas
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | A coercion in an empty context relates equal types: without coercion
variables and axioms, every coercion is built from reflexivity. A cast in a
closed term can therefore step to its body.
-}
coClosed :: CoHas sig [] co t1 t2 -> t1 :~: t2
coClosed CRefl = Refl
coClosed (CSym c) = case coClosed c of
    Refl -> Refl
coClosed (CTrans c1 c2) = case coClosed c1 of
    Refl -> case coClosed c2 of
        Refl -> Refl
coClosed (CVar l) = case l of {}
coClosed (CCon as) = case coClosedArgs as of
    Refl -> Refl
coClosed (CPro as) = case coClosedArgs as of
    Refl -> Refl

-- | 'coClosed' on each coercion of a list.
coClosedArgs :: CoArgs sig [] kos ts1 ts2 -> ts1 :~: ts2
coClosedArgs CoArgsNil = Refl
coClosedArgs (CoArgsCons c cs) = case coClosed c of
    Refl -> case coClosedArgs cs of
        Refl -> Refl

-- | A substitution moves into a list with an added type.
substTysSnoc ::
    foreach (c :: Nat) (s :: Ty) (us :: List Ty) (t :: Ty) ->
    substTys c s (snocTy us t) :~: snocTy (substTys c s us) (substTy c s t)
substTysSnoc _ _ [] _ = Refl
substTysSnoc c s (_ : us) t = case substTysSnoc c s us t of
    Refl -> Refl

-- | The empty list is a right unit of 'appendTys'.
appendNil :: foreach (us :: List Ty) -> appendTys us [] :~: us
appendNil [] = Refl
appendNil (_ : us) = case appendNil us of
    Refl -> Refl

-- | An added type at the end moves to the front of the second list.
appendSnoc ::
    foreach (us :: List Ty) (t :: Ty) (ts :: List Ty) ->
    appendTys (snocTy us t) ts :~: appendTys us (t : ts)
appendSnoc [] _ _ = Refl
appendSnoc (_ : us) t ts = case appendSnoc us t ts of
    Refl -> Refl

{- | A substitution moves into the type of an alternative of a retained
match. The fields are closed (index datatypes), so they do not change.
-}
substAltTy ::
    forall sig fs.
    foreach (c :: Nat) (s :: Ty) ->
    IdxFields sig fs ->
    foreach (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) (acc :: List Ty) ->
    substTy c s (altTy fs i d j r acc) :~: altTy fs (substTy c s i) d j (substTy c s r) (substTys c s acc)
substAltTy c s IdxFieldsNil _ _ _ r _ = case shiftSubstTy Zero c LeZero s r of
    Refl -> Refl
substAltTy c s (IdxFieldsCons _ fs) i d j r acc =
    case substAltTy
        (Succ c)
        (shiftTy Zero s)
        fs
        (shiftTy Zero i)
        d
        j
        (shiftTy Zero r)
        (snocTy (shiftTys Zero acc) (TVar Zero)) of
        Refl -> case shiftSubstTy Zero c LeZero s i of
            Refl -> case shiftSubstTy Zero c LeZero s r of
                Refl -> case substTysSnoc (Succ c) (shiftTy Zero s) (shiftTys Zero acc) (TVar Zero) of
                    Refl -> case shiftSubstTys Zero c LeZero s acc of
                        Refl -> Refl

-- | The index form of an index term is the result of 'reflect'.
reflectEq :: Reflect g e i -> i :~: reflect e
reflectEq (RVar _) = Refl
reflectEq (RCon rs) = case reflectsEq rs of
    Refl -> Refl

-- | 'reflectEq' on each expression of a list.
reflectsEq :: Reflects g es is -> is :~: reflects es
reflectsEq RNil = Refl
reflectsEq (RCons r rs) = case reflectEq r of
    Refl -> case reflectsEq rs of
        Refl -> Refl

{- | An alternative of a retained match, applied to index terms for its
fields, has the type of a function of the refinement coercion. The
retained match step uses this lemma with an empty @acc@.
-}
applyAlt ::
    forall sig g fs es is.
    IdxFields sig fs ->
    foreach (alt :: Expr) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) (acc :: List Ty) ->
    HasType sig g alt (altTy fs i d j r acc) ->
    ArgsOk sig g es fs ->
    Reflects g es is ->
    foreach (es' :: List Expr) ->
    es :~: es' ->
    HasType sig g (applyArgs alt es) (TCoArr i (TPro d j (appendTys acc is)) (shiftTy Zero r))
applyAlt IdxFieldsNil _ _ _ _ _ acc dalt ArgsNil RNil _ Refl = case appendNil acc of
    Refl -> dalt
applyAlt (IdxFieldsCons _ _) _ _ _ _ _ _ _ (ArgsCons _ _) (RCons _ _) [] eq = case eq of {}
applyAlt (IdxFieldsCons _ fs) alt i d j r acc dalt (ArgsCons de des) (RCons re res) (e : es) Refl =
    case reflectEq re of
        Refl -> case substAltTy
            Zero
            (reflect e)
            fs
            (shiftTy Zero i)
            d
            j
            (shiftTy Zero r)
            (snocTy (shiftTys Zero acc) (TVar Zero)) of
            Refl -> case substShiftTy Zero (reflect e) i of
                Refl -> case substShiftTy Zero (reflect e) r of
                    Refl -> case substTysSnoc Zero (reflect e) (shiftTys Zero acc) (TVar Zero) of
                        Refl -> case substShiftTys Zero (reflect e) acc of
                            Refl -> case appendSnoc acc (reflect e) (reflects es) of
                                Refl -> case reflectsEq res of
                                    Refl ->
                                        applyAlt
                                            fs
                                            (EApp alt e)
                                            i
                                            d
                                            j
                                            r
                                            (snocTy acc (reflect e))
                                            (TyAppR dalt de re)
                                            des
                                            res
                                            es
                                            Refl
