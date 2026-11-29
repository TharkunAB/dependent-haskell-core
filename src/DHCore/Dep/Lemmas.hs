{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Equational lemmas about the operations of "DHCore.Dep.Syntax". They
have the same statements as the lemmas of "DHCore.Lemmas", with cases for
the new constructors. See Note [Variable lemmas by comparison] in
"DHCore.Arith" and Note [Erased variables in variable lemmas] in
"DHCore.Lemmas".
-}
module DHCore.Dep.Lemmas (
    substShiftTy (..),
    substShiftTys (..),
    shiftShiftTy (..),
    shiftShiftTys (..),
    shiftSubstTy (..),
    shiftSubstTys (..),
    shiftInstTy (..),
    shiftInstTys (..),
    substSubstTy (..),
    substSubstTys (..),
) where

import DHCore.Arith
import DHCore.Dep.Syntax
import DHCore.Lemmas (shiftVarShiftVar, thickShiftVar)
import DHCore.Type (shiftVar, thick)
import DHCore.Typing (Lt (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A substitution at a fresh variable cancels a shift.
substShiftTy :: foreach (c :: Nat) (s :: Ty) (t :: Ty) -> substTy c s (shiftTy c t) :~: t
substShiftTy c _ (TVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftTy c s (TArr a b) = case substShiftTy c s a of
    Refl -> case substShiftTy c s b of
        Refl -> Refl
substShiftTy c s (TAll _ b) = case substShiftTy (Succ c) (shiftTy Zero s) b of
    Refl -> Refl
substShiftTy c s (TPi a b) = case substShiftTy c s a of
    Refl -> case substShiftTy (Succ c) (shiftTy Zero s) b of
        Refl -> Refl
substShiftTy c s (TCoArr t1 t2 b) = case substShiftTy c s t1 of
    Refl -> case substShiftTy c s t2 of
        Refl -> case substShiftTy (Succ c) (shiftTy Zero s) b of
            Refl -> Refl
substShiftTy c s (TCon _ ts) = case substShiftTys c s ts of
    Refl -> Refl
substShiftTy c s (TPro _ _ ts) = case substShiftTys c s ts of
    Refl -> Refl

-- | 'substShiftTy' on each type of a list.
substShiftTys :: foreach (c :: Nat) (s :: Ty) (ts :: List Ty) -> substTys c s (shiftTys c ts) :~: ts
substShiftTys _ _ [] = Refl
substShiftTys c s (t : ts) = case substShiftTy c s t of
    Refl -> case substShiftTys c s ts of
        Refl -> Refl

-- | Two shifts commute: for @i <= c@.
shiftShiftTy ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: Ty) ->
    shiftTy (Succ c) (shiftTy i t) :~: shiftTy i (shiftTy c t)
shiftShiftTy le (TVar x) = case shiftVarShiftVar le x of
    Refl -> Refl
shiftShiftTy le (TArr a b) = case shiftShiftTy le a of
    Refl -> case shiftShiftTy le b of
        Refl -> Refl
shiftShiftTy le (TAll _ b) = case shiftShiftTy (LeSucc le) b of
    Refl -> Refl
shiftShiftTy le (TPi a b) = case shiftShiftTy le a of
    Refl -> case shiftShiftTy (LeSucc le) b of
        Refl -> Refl
shiftShiftTy le (TCoArr t1 t2 b) = case shiftShiftTy le t1 of
    Refl -> case shiftShiftTy le t2 of
        Refl -> case shiftShiftTy (LeSucc le) b of
            Refl -> Refl
shiftShiftTy le (TCon _ ts) = case shiftShiftTys le ts of
    Refl -> Refl
shiftShiftTy le (TPro _ _ ts) = case shiftShiftTys le ts of
    Refl -> Refl

-- | 'shiftShiftTy' on each type of a list.
shiftShiftTys ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (ts :: List Ty) ->
    shiftTys (Succ c) (shiftTys i ts) :~: shiftTys i (shiftTys c ts)
shiftShiftTys _ [] = Refl
shiftShiftTys le (t : ts) = case shiftShiftTy le t of
    Refl -> case shiftShiftTys le ts of
        Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubstTy ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Ty) (t :: Ty) ->
    substTy (Succ c) (shiftTy i s) (shiftTy i t) :~: shiftTy i (substTy c s t)
shiftSubstTy i c le s (TVar x) = shiftSubstVar i c le s (tri x c) (dich x i)
shiftSubstTy i c le s (TArr a b) = case shiftSubstTy i c le s a of
    Refl -> case shiftSubstTy i c le s b of
        Refl -> Refl
shiftSubstTy i c le s (TAll _ b) = case shiftShiftTy (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy (Succ i) (Succ c) (LeSucc le) (shiftTy Zero s) b of
        Refl -> Refl
shiftSubstTy i c le s (TPi a b) = case shiftSubstTy i c le s a of
    Refl -> case shiftShiftTy (LeZero :: Le Zero i) s of
        Refl -> case shiftSubstTy (Succ i) (Succ c) (LeSucc le) (shiftTy Zero s) b of
            Refl -> Refl
shiftSubstTy i c le s (TCoArr t1 t2 b) = case shiftSubstTy i c le s t1 of
    Refl -> case shiftSubstTy i c le s t2 of
        Refl -> case shiftShiftTy (LeZero :: Le Zero i) s of
            Refl -> case shiftSubstTy (Succ i) (Succ c) (LeSucc le) (shiftTy Zero s) b of
                Refl -> Refl
shiftSubstTy i c le s (TCon _ ts) = case shiftSubstTys i c le s ts of
    Refl -> Refl
shiftSubstTy i c le s (TPro _ _ ts) = case shiftSubstTys i c le s ts of
    Refl -> Refl

-- | 'shiftSubstTy' on each type of a list.
shiftSubstTys ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Ty) (ts :: List Ty) ->
    substTys (Succ c) (shiftTy i s) (shiftTys i ts) :~: shiftTys i (substTys c s ts)
shiftSubstTys _ _ _ _ [] = Refl
shiftSubstTys i c le s (t : ts) = case shiftSubstTy i c le s t of
    Refl -> case shiftSubstTys i c le s ts of
        Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInstTy ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Ty) (b :: Ty) ->
    shiftTy c (substTy j t b) :~: substTy j (shiftTy c t) (shiftTy (Succ c) b)
shiftInstTy j c le t (TVar x) = shiftInstVar j c le t (tri x j)
shiftInstTy j c le t (TArr a b) = case shiftInstTy j c le t a of
    Refl -> case shiftInstTy j c le t b of
        Refl -> Refl
shiftInstTy j c le t (TAll _ b) = case shiftShiftTy (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy (Succ j) (Succ c) (LeSucc le) (shiftTy Zero t) b of
        Refl -> Refl
shiftInstTy j c le t (TPi a b) = case shiftInstTy j c le t a of
    Refl -> case shiftShiftTy (LeZero :: Le Zero c) t of
        Refl -> case shiftInstTy (Succ j) (Succ c) (LeSucc le) (shiftTy Zero t) b of
            Refl -> Refl
shiftInstTy j c le t (TCoArr t1 t2 b) = case shiftInstTy j c le t t1 of
    Refl -> case shiftInstTy j c le t t2 of
        Refl -> case shiftShiftTy (LeZero :: Le Zero c) t of
            Refl -> case shiftInstTy (Succ j) (Succ c) (LeSucc le) (shiftTy Zero t) b of
                Refl -> Refl
shiftInstTy j c le t (TCon _ ts) = case shiftInstTys j c le t ts of
    Refl -> Refl
shiftInstTy j c le t (TPro _ _ ts) = case shiftInstTys j c le t ts of
    Refl -> Refl

-- | 'shiftInstTy' on each type of a list.
shiftInstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Ty) (bs :: List Ty) ->
    shiftTys c (substTys j t bs) :~: substTys j (shiftTy c t) (shiftTys (Succ c) bs)
shiftInstTys _ _ _ _ [] = Refl
shiftInstTys j c le t (b : bs) = case shiftInstTy j c le t b of
    Refl -> case shiftInstTys j c le t bs of
        Refl -> Refl

-- | Two substitutions commute: for @j <= c@.
substSubstTy ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Ty) (t :: Ty) (b :: Ty) ->
    substTy c s (substTy j t b) :~: substTy j (substTy c s t) (substTy (Succ c) (shiftTy j s) b)
substSubstTy j c le s t (TVar x) = substSubstVar j c le s t (tri x j)
substSubstTy j c le s t (TArr a b) = case substSubstTy j c le s t a of
    Refl -> case substSubstTy j c le s t b of
        Refl -> Refl
substSubstTy j c le s t (TAll _ b) = case shiftSubstTy Zero c LeZero s t of
    Refl -> case shiftShiftTy (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy (Succ j) (Succ c) (LeSucc le) (shiftTy Zero s) (shiftTy Zero t) b of
            Refl -> Refl
substSubstTy j c le s t (TPi a b) = case substSubstTy j c le s t a of
    Refl -> case shiftSubstTy Zero c LeZero s t of
        Refl -> case shiftShiftTy (LeZero :: Le Zero j) s of
            Refl -> case substSubstTy (Succ j) (Succ c) (LeSucc le) (shiftTy Zero s) (shiftTy Zero t) b of
                Refl -> Refl
substSubstTy j c le s t (TCoArr t1 t2 b) = case substSubstTy j c le s t t1 of
    Refl -> case substSubstTy j c le s t t2 of
        Refl -> case shiftSubstTy Zero c LeZero s t of
            Refl -> case shiftShiftTy (LeZero :: Le Zero j) s of
                Refl -> case substSubstTy (Succ j) (Succ c) (LeSucc le) (shiftTy Zero s) (shiftTy Zero t) b of
                    Refl -> Refl
substSubstTy j c le s t (TCon _ bs) = case substSubstTys j c le s t bs of
    Refl -> Refl
substSubstTy j c le s t (TPro _ _ bs) = case substSubstTys j c le s t bs of
    Refl -> Refl

-- | 'substSubstTy' on each type of a list.
substSubstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Ty) (t :: Ty) (bs :: List Ty) ->
    substTys c s (substTys j t bs) :~: substTys j (substTy c s t) (substTys (Succ c) (shiftTy j s) bs)
substSubstTys _ _ _ _ _ [] = Refl
substSubstTys j c le s t (b : bs) = case substSubstTy j c le s t b of
    Refl -> case substSubstTys j c le s t bs of
        Refl -> Refl

{- | The variable case of 'shiftSubstTy'. See Note [Erased variables in
variable lemmas].
-}
shiftSubstVar ::
    forall (x :: Nat).
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Ty) ->
    Tri x c ->
    Dich x i ->
    substVar (shiftTy i s) (thick (Succ c) (shiftVar i x)) :~: shiftTy i (substVar s (thick c x))
shiftSubstVar _ _ _ _ (TriLt xc) (Below xi) = case thickLt xc of
    Refl -> case shiftVarLt xi of
        Refl -> case thickLt (ltSuccR xc) of
            Refl -> Refl
shiftSubstVar _ _ _ _ (TriLt xc) (AtOrAbove ix) = case thickLt xc of
    Refl -> case shiftVarGe ix of
        Refl -> case thickLt (LtSucc xc) of
            Refl -> Refl
shiftSubstVar _ c le _ TriEq _ = case thickEq c of
    Refl -> case shiftVarGe le of
        Refl -> case thickEq (Succ c) of
            Refl -> Refl
shiftSubstVar _ _ le _ (TriGt _ cy) _ = case thickGt cy of
    Refl -> case shiftVarGe (leTrans le cy) of
        Refl -> case shiftVarGe (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (LeSucc cy) of
                Refl -> Refl

{- | The variable case of 'shiftInstTy'. See Note [Erased variables in
variable lemmas].
-}
shiftInstVar ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Ty) ->
    Tri x j ->
    shiftTy c (substVar t (thick j x)) :~: substVar (shiftTy c t) (thick j (shiftVar (Succ c) x))
shiftInstVar _ _ le _ (TriLt xj) = case thickLt xj of
    Refl -> case shiftVarLt (ltLeTrans xj le) of
        Refl -> case shiftVarLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVar j _ le _ TriEq = case thickEq j of
    Refl -> case shiftVarLt (leToLtSucc le) of
        Refl -> Refl
shiftInstVar _ c _ _ (TriGt y jy) = case thickGt jy of
    Refl -> case thickGt (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

{- | The variable case of 'substSubstTy'. See Note [Erased variables in
variable lemmas].
-}
substSubstVar ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Ty) (t :: Ty) ->
    Tri x j ->
    substTy c s (substVar t (thick j x))
        :~: substTy j (substTy c s t) (substVar (shiftTy j s) (thick (Succ c) x))
substSubstVar _ _ le _ _ (TriLt xj) = case thickLt xj of
    Refl -> case thickLt (ltLeTrans xj le) of
        Refl -> case thickLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVar j _ le _ _ TriEq = case thickEq j of
    Refl -> case thickLt (leToLtSucc le) of
        Refl -> Refl
substSubstVar j c le s t (TriGt y jy) = case thickGt jy of
    Refl -> substSubstAbove j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVar'. The variable @y@
is erased here. See Note [Erased variables in variable lemmas].
-}
substSubstAbove ::
    forall (y :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Ty) (t :: Ty) ->
    Le j y ->
    Tri y c ->
    substTy c s (TVar y)
        :~: substTy j (substTy c s t) (substVar (shiftTy j s) (thick (Succ c) (Succ y)))
substSubstAbove _ _ _ _ _ jy (TriLt yc) = case thickLt yc of
    Refl -> case thickLt (LtSucc yc) of
        Refl -> case thickGt jy of
            Refl -> Refl
substSubstAbove j c _ s t _ TriEq = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case substShiftTy j (substTy c s t) s of
            Refl -> Refl
substSubstAbove _ _ le _ _ _ (TriGt _ cz) = case thickGt cz of
    Refl -> case thickGt (LeSucc cz) of
        Refl -> case thickGt (leTrans le cz) of
            Refl -> Refl
