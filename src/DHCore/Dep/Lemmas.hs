{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Equational lemmas about the shift and substitution functions of
"DHCore.Dep.Syntax", for types, coercions and expressions and their lists.
The three sorts are mutually recursive, because a type can contain an
expression ('TTm'). The lemmas have the statements of "DHCore.Lemmas",
with replacements ('Repl') for the substituted variable. See Note
[Variable lemmas by comparison] in "DHCore.Arith" and Note [Erased variables
in variable lemmas] in "DHCore.Lemmas".

scripts/gen-dep-lemmas.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Lemmas (
    substShiftTy (..),
    substShiftTys (..),
    substShiftCo (..),
    substShiftCos (..),
    substShiftRCo (..),
    substShiftRArg (..),
    substShiftRArgs (..),
    substShiftE (..),
    substShiftEs (..),
    substShiftRepl (..),
    shiftShiftTy (..),
    shiftShiftTys (..),
    shiftShiftCo (..),
    shiftShiftCos (..),
    shiftShiftRCo (..),
    shiftShiftRArg (..),
    shiftShiftRArgs (..),
    shiftShiftE (..),
    shiftShiftEs (..),
    shiftShiftRepl (..),
    shiftSubstTy (..),
    shiftSubstTys (..),
    shiftSubstCo (..),
    shiftSubstCos (..),
    shiftSubstRCo (..),
    shiftSubstRArg (..),
    shiftSubstRArgs (..),
    shiftSubstE (..),
    shiftSubstEs (..),
    shiftSubstRepl (..),
    shiftInstTy (..),
    shiftInstTys (..),
    shiftInstCo (..),
    shiftInstCos (..),
    shiftInstRCo (..),
    shiftInstRArg (..),
    shiftInstRArgs (..),
    shiftInstE (..),
    shiftInstEs (..),
    shiftInstRepl (..),
    substSubstTy (..),
    substSubstTys (..),
    substSubstCo (..),
    substSubstCos (..),
    substSubstRCo (..),
    substSubstRArg (..),
    substSubstRArgs (..),
    substSubstE (..),
    substSubstEs (..),
    substSubstRepl (..),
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
substShiftTy :: foreach (c :: Nat) (s :: Repl) (t :: Ty) -> substTy c s (shiftTy c t) :~: t
substShiftTy c _ (TVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftTy c s (TArr a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl
substShiftTy c s (TAll _ a1) = case substShiftTy (Succ c) (shiftRepl Zero s) a1 of
    Refl -> Refl
substShiftTy c s (TPi a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftTy (Succ c) (shiftRepl Zero s) a1 of
        Refl -> Refl
substShiftTy c s (TCoArr a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftTy (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftTy c s (TCon _ a1) = case substShiftTys c s a1 of
    Refl -> Refl
substShiftTy c s (TPro _ _ a2) = case substShiftTys c s a2 of
    Refl -> Refl
substShiftTy c s (TTm a0) = case substShiftE c s a0 of
    Refl -> Refl

-- | 'substShiftTy' for List Ty.
substShiftTys ::
    foreach (c :: Nat) (s :: Repl) (t :: List Ty) -> substTys c s (shiftTys c t) :~: t
substShiftTys _ _ [] = Refl
substShiftTys c s (x : xs) = case substShiftTy c s x of
    Refl -> case substShiftTys c s xs of
        Refl -> Refl

-- | 'substShiftTy' for Co.
substShiftCo :: foreach (c :: Nat) (s :: Repl) (t :: Co) -> substCo c s (shiftCo c t) :~: t
substShiftCo c _ (CoVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftCo c s (CoRefl a0) = case substShiftTy c s a0 of
    Refl -> Refl
substShiftCo c s (CoSym a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoTrans a0 a1) = case substShiftCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftCo c s (CoCon _ a1) = case substShiftCos c s a1 of
    Refl -> Refl
substShiftCo c s (CoPro _ _ a2) = case substShiftCos c s a2 of
    Refl -> Refl
substShiftCo c s (CoStep a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> Refl
substShiftCo c s (CoNth _ a1) = case substShiftCo c s a1 of
    Refl -> Refl
substShiftCo c s (CoField _ _ a2 a3 a4 a5) = case substShiftTys c s a2 of
    Refl -> case substShiftCos c s a3 of
        Refl -> case substShiftEs c s a4 of
            Refl -> case substShiftCo c s a5 of
                Refl -> Refl
substShiftCo c s (CoCall a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftCos c s a1 of
        Refl -> Refl
substShiftCo c s (CoFieldR _ _ a2 a3 a4 a5) = case substShiftTys c s a2 of
    Refl -> case substShiftCos c s a3 of
        Refl -> case substShiftEs c s a4 of
            Refl -> case substShiftRCo c s a5 of
                Refl -> Refl
substShiftCo c s (CoCoArrL a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoCoArrR a0) = case substShiftRCo c s a0 of
    Refl -> Refl

-- | 'substShiftTy' for List Co.
substShiftCos ::
    foreach (c :: Nat) (s :: Repl) (t :: List Co) -> substCos c s (shiftCos c t) :~: t
substShiftCos _ _ [] = Refl
substShiftCos c s (x : xs) = case substShiftCo c s x of
    Refl -> case substShiftCos c s xs of
        Refl -> Refl

-- | 'substShiftTy' for RCo.
substShiftRCo :: foreach (c :: Nat) (s :: Repl) (t :: RCo) -> substRCo c s (shiftRCo c t) :~: t
substShiftRCo c s (RCoRefl a0) = case substShiftTy c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoSym a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoTrans a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftRCo c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoSub a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoNew _ a1) = case substShiftTys c s a1 of
    Refl -> Refl
substShiftRCo c s (RCoArr a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftRCo c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoAll _ a1) = case substShiftRCo (Succ c) (shiftRepl Zero s) a1 of
    Refl -> Refl
substShiftRCo c s (RCoPi a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftRCo (Succ c) (shiftRepl Zero s) a1 of
        Refl -> Refl
substShiftRCo c s (RCoCon _ a1) = case substShiftRArgs c s a1 of
    Refl -> Refl
substShiftRCo c s (RCoDom a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoCod a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoInst a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoPiDom a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoInstR a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoCoInst a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoField _ _ a2 a3 a4 a5) = case substShiftTys c s a2 of
    Refl -> case substShiftCos c s a3 of
        Refl -> case substShiftEs c s a4 of
            Refl -> case substShiftRCo c s a5 of
                Refl -> Refl

-- | 'substShiftTy' for RArg.
substShiftRArg ::
    foreach (c :: Nat) (s :: Repl) (t :: RArg) -> substRArg c s (shiftRArg c t) :~: t
substShiftRArg c s (RANom a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftRArg c s (RARep a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRArg c s (RAPhant a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl

-- | 'substShiftTy' for List RArg.
substShiftRArgs ::
    foreach (c :: Nat) (s :: Repl) (t :: List RArg) -> substRArgs c s (shiftRArgs c t) :~: t
substShiftRArgs _ _ [] = Refl
substShiftRArgs c s (x : xs) = case substShiftRArg c s x of
    Refl -> case substShiftRArgs c s xs of
        Refl -> Refl

-- | 'substShiftTy' for Expr.
substShiftE :: foreach (c :: Nat) (s :: Repl) (t :: Expr) -> substE c s (shiftE c t) :~: t
substShiftE c _ (EVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftE c s (ELam a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a1 of
        Refl -> Refl
substShiftE c s (ELamR a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a1 of
        Refl -> Refl
substShiftE c s (EApp a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> Refl
substShiftE c s (ETLam _ a1) = case substShiftE (Succ c) (shiftRepl Zero s) a1 of
    Refl -> Refl
substShiftE c s (ETApp a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl
substShiftE c s (ECoLam a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftE c s (ECoApp a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftE c s (ECast a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftE c s (ECastR a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftRCo c s a1 of
        Refl -> Refl
substShiftE c s (ECon _ _ a2 _ a4 a5 a6) = case substShiftTys c s a2 of
    Refl -> case substShiftTys c s a4 of
        Refl -> case substShiftCos c s a5 of
            Refl -> case substShiftEs c s a6 of
                Refl -> Refl
substShiftE c s (ECase a0 a1 a2) = case substShiftE c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftEs c s a2 of
            Refl -> Refl
substShiftE c s (ECaseR a0 a1 a2 a3 a4) = case substShiftTy c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> case substShiftCo c s a2 of
            Refl -> case substShiftTy c s a3 of
                Refl -> case substShiftEs c s a4 of
                    Refl -> Refl
substShiftE c s (ELet a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftE c s (EFix a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a1 of
        Refl -> Refl
substShiftE c s (ETy a0) = case substShiftTy c s a0 of
    Refl -> Refl
substShiftE c s (EAbsurd a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl

-- | 'substShiftTy' for List Expr.
substShiftEs ::
    foreach (c :: Nat) (s :: Repl) (t :: List Expr) -> substEs c s (shiftEs c t) :~: t
substShiftEs _ _ [] = Refl
substShiftEs c s (x : xs) = case substShiftE c s x of
    Refl -> case substShiftEs c s xs of
        Refl -> Refl

-- | 'substShiftTy' for each replacement.
substShiftRepl ::
    foreach (c :: Nat) (s :: Repl) (t :: Repl) -> substRepl c s (shiftRepl c t) :~: t
substShiftRepl c s (Repl a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> Refl

-- | Two shifts commute: for @i <= c@.
shiftShiftTy ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: Ty) ->
    shiftTy (Succ c) (shiftTy i t) :~: shiftTy i (shiftTy c t)
shiftShiftTy le (TVar x) = case shiftVarShiftVar le x of
    Refl -> Refl
shiftShiftTy le (TArr a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl
shiftShiftTy le (TAll _ a1) = case shiftShiftTy (LeSucc le) a1 of
    Refl -> Refl
shiftShiftTy le (TPi a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy (LeSucc le) a1 of
        Refl -> Refl
shiftShiftTy le (TCoArr a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftTy (LeSucc le) a2 of
            Refl -> Refl
shiftShiftTy le (TCon _ a1) = case shiftShiftTys le a1 of
    Refl -> Refl
shiftShiftTy le (TPro _ _ a2) = case shiftShiftTys le a2 of
    Refl -> Refl
shiftShiftTy le (TTm a0) = case shiftShiftE le a0 of
    Refl -> Refl

-- | 'shiftShiftTy' for List Ty.
shiftShiftTys ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: List Ty) ->
    shiftTys (Succ c) (shiftTys i t) :~: shiftTys i (shiftTys c t)
shiftShiftTys _ [] = Refl
shiftShiftTys le (x : xs) = case shiftShiftTy le x of
    Refl -> case shiftShiftTys le xs of
        Refl -> Refl

-- | 'shiftShiftTy' for Co.
shiftShiftCo ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: Co) ->
    shiftCo (Succ c) (shiftCo i t) :~: shiftCo i (shiftCo c t)
shiftShiftCo le (CoVar x) = case shiftVarShiftVar le x of
    Refl -> Refl
shiftShiftCo le (CoRefl a0) = case shiftShiftTy le a0 of
    Refl -> Refl
shiftShiftCo le (CoSym a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoTrans a0 a1) = case shiftShiftCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftCo le (CoCon _ a1) = case shiftShiftCos le a1 of
    Refl -> Refl
shiftShiftCo le (CoPro _ _ a2) = case shiftShiftCos le a2 of
    Refl -> Refl
shiftShiftCo le (CoStep a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> Refl
shiftShiftCo le (CoNth _ a1) = case shiftShiftCo le a1 of
    Refl -> Refl
shiftShiftCo le (CoField _ _ a2 a3 a4 a5) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftCos le a3 of
        Refl -> case shiftShiftEs le a4 of
            Refl -> case shiftShiftCo le a5 of
                Refl -> Refl
shiftShiftCo le (CoCall a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftCos le a1 of
        Refl -> Refl
shiftShiftCo le (CoFieldR _ _ a2 a3 a4 a5) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftCos le a3 of
        Refl -> case shiftShiftEs le a4 of
            Refl -> case shiftShiftRCo le a5 of
                Refl -> Refl
shiftShiftCo le (CoCoArrL a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoCoArrR a0) = case shiftShiftRCo le a0 of
    Refl -> Refl

-- | 'shiftShiftTy' for List Co.
shiftShiftCos ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: List Co) ->
    shiftCos (Succ c) (shiftCos i t) :~: shiftCos i (shiftCos c t)
shiftShiftCos _ [] = Refl
shiftShiftCos le (x : xs) = case shiftShiftCo le x of
    Refl -> case shiftShiftCos le xs of
        Refl -> Refl

-- | 'shiftShiftTy' for RCo.
shiftShiftRCo ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: RCo) ->
    shiftRCo (Succ c) (shiftRCo i t) :~: shiftRCo i (shiftRCo c t)
shiftShiftRCo le (RCoRefl a0) = case shiftShiftTy le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoSym a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoTrans a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoSub a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoNew _ a1) = case shiftShiftTys le a1 of
    Refl -> Refl
shiftShiftRCo le (RCoArr a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoAll _ a1) = case shiftShiftRCo (LeSucc le) a1 of
    Refl -> Refl
shiftShiftRCo le (RCoPi a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftRCo (LeSucc le) a1 of
        Refl -> Refl
shiftShiftRCo le (RCoCon _ a1) = case shiftShiftRArgs le a1 of
    Refl -> Refl
shiftShiftRCo le (RCoDom a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoCod a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoInst a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoPiDom a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoInstR a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoCoInst a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoField _ _ a2 a3 a4 a5) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftCos le a3 of
        Refl -> case shiftShiftEs le a4 of
            Refl -> case shiftShiftRCo le a5 of
                Refl -> Refl

-- | 'shiftShiftTy' for RArg.
shiftShiftRArg ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: RArg) ->
    shiftRArg (Succ c) (shiftRArg i t) :~: shiftRArg i (shiftRArg c t)
shiftShiftRArg le (RANom a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftRArg le (RARep a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRArg le (RAPhant a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl

-- | 'shiftShiftTy' for List RArg.
shiftShiftRArgs ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: List RArg) ->
    shiftRArgs (Succ c) (shiftRArgs i t) :~: shiftRArgs i (shiftRArgs c t)
shiftShiftRArgs _ [] = Refl
shiftShiftRArgs le (x : xs) = case shiftShiftRArg le x of
    Refl -> case shiftShiftRArgs le xs of
        Refl -> Refl

-- | 'shiftShiftTy' for Expr.
shiftShiftE ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: Expr) ->
    shiftE (Succ c) (shiftE i t) :~: shiftE i (shiftE c t)
shiftShiftE le (EVar x) = case shiftVarShiftVar le x of
    Refl -> Refl
shiftShiftE le (ELam a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE (LeSucc le) a1 of
        Refl -> Refl
shiftShiftE le (ELamR a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE (LeSucc le) a1 of
        Refl -> Refl
shiftShiftE le (EApp a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> Refl
shiftShiftE le (ETLam _ a1) = case shiftShiftE (LeSucc le) a1 of
    Refl -> Refl
shiftShiftE le (ETApp a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl
shiftShiftE le (ECoLam a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftE (LeSucc le) a2 of
            Refl -> Refl
shiftShiftE le (ECoApp a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftE le (ECast a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftE le (ECastR a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> Refl
shiftShiftE le (ECon _ _ a2 _ a4 a5 a6) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftTys le a4 of
        Refl -> case shiftShiftCos le a5 of
            Refl -> case shiftShiftEs le a6 of
                Refl -> Refl
shiftShiftE le (ECase a0 a1 a2) = case shiftShiftE le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftEs le a2 of
            Refl -> Refl
shiftShiftE le (ECaseR a0 a1 a2 a3 a4) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftCo le a2 of
            Refl -> case shiftShiftTy le a3 of
                Refl -> case shiftShiftEs le a4 of
                    Refl -> Refl
shiftShiftE le (ELet a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftE (LeSucc le) a2 of
            Refl -> Refl
shiftShiftE le (EFix a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE (LeSucc le) a1 of
        Refl -> Refl
shiftShiftE le (ETy a0) = case shiftShiftTy le a0 of
    Refl -> Refl
shiftShiftE le (EAbsurd a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl

-- | 'shiftShiftTy' for List Expr.
shiftShiftEs ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: List Expr) ->
    shiftEs (Succ c) (shiftEs i t) :~: shiftEs i (shiftEs c t)
shiftShiftEs _ [] = Refl
shiftShiftEs le (x : xs) = case shiftShiftE le x of
    Refl -> case shiftShiftEs le xs of
        Refl -> Refl

-- | 'shiftShiftTy' for each replacement.
shiftShiftRepl ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: Repl) ->
    shiftRepl (Succ c) (shiftRepl i t) :~: shiftRepl i (shiftRepl c t)
shiftShiftRepl le (Repl a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubstTy ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: Ty) ->
    substTy (Succ c) (shiftRepl i s) (shiftTy i t) :~: shiftTy i (substTy c s t)
shiftSubstTy i c le s (TVar x) = shiftSubstVarTy i c le s (tri x c) (dich x i)
shiftSubstTy i c le s (TArr a0 a1) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl
shiftSubstTy i c le s (TAll _ a1) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a1 of
        Refl -> Refl
shiftSubstTy i c le s (TPi a0 a1) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstTy (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a1 of
            Refl -> Refl
shiftSubstTy i c le s (TCoArr a0 a1 a2) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstTy i c le s a1 of
            Refl -> case shiftSubstTy (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstTy i c le s (TCon _ a1) = case shiftSubstTys i c le s a1 of
    Refl -> Refl
shiftSubstTy i c le s (TPro _ _ a2) = case shiftSubstTys i c le s a2 of
    Refl -> Refl
shiftSubstTy i c le s (TTm a0) = case shiftSubstE i c le s a0 of
    Refl -> Refl

-- | 'shiftSubstTy' for List Ty.
shiftSubstTys ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: List Ty) ->
    substTys (Succ c) (shiftRepl i s) (shiftTys i t) :~: shiftTys i (substTys c s t)
shiftSubstTys _ _ _ _ [] = Refl
shiftSubstTys i c le s (x : xs) = case shiftSubstTy i c le s x of
    Refl -> case shiftSubstTys i c le s xs of
        Refl -> Refl

-- | 'shiftSubstTy' for Co.
shiftSubstCo ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: Co) ->
    substCo (Succ c) (shiftRepl i s) (shiftCo i t) :~: shiftCo i (substCo c s t)
shiftSubstCo i c le s (CoVar x) = shiftSubstVarCo i c le s (tri x c) (dich x i)
shiftSubstCo i c le s (CoRefl a0) = case shiftSubstTy i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoSym a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoTrans a0 a1) = case shiftSubstCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoCon _ a1) = case shiftSubstCos i c le s a1 of
    Refl -> Refl
shiftSubstCo i c le s (CoPro _ _ a2) = case shiftSubstCos i c le s a2 of
    Refl -> Refl
shiftSubstCo i c le s (CoStep a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoNth _ a1) = case shiftSubstCo i c le s a1 of
    Refl -> Refl
shiftSubstCo i c le s (CoField _ _ a2 a3 a4 a5) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstCos i c le s a3 of
        Refl -> case shiftSubstEs i c le s a4 of
            Refl -> case shiftSubstCo i c le s a5 of
                Refl -> Refl
shiftSubstCo i c le s (CoCall a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstCos i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoFieldR _ _ a2 a3 a4 a5) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstCos i c le s a3 of
        Refl -> case shiftSubstEs i c le s a4 of
            Refl -> case shiftSubstRCo i c le s a5 of
                Refl -> Refl
shiftSubstCo i c le s (CoCoArrL a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoCoArrR a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl

-- | 'shiftSubstTy' for List Co.
shiftSubstCos ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: List Co) ->
    substCos (Succ c) (shiftRepl i s) (shiftCos i t) :~: shiftCos i (substCos c s t)
shiftSubstCos _ _ _ _ [] = Refl
shiftSubstCos i c le s (x : xs) = case shiftSubstCo i c le s x of
    Refl -> case shiftSubstCos i c le s xs of
        Refl -> Refl

-- | 'shiftSubstTy' for RCo.
shiftSubstRCo ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: RCo) ->
    substRCo (Succ c) (shiftRepl i s) (shiftRCo i t) :~: shiftRCo i (substRCo c s t)
shiftSubstRCo i c le s (RCoRefl a0) = case shiftSubstTy i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoSym a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoTrans a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoSub a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoNew _ a1) = case shiftSubstTys i c le s a1 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoArr a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoAll _ a1) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstRCo (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoPi a0 a1) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstRCo (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a1 of
            Refl -> Refl
shiftSubstRCo i c le s (RCoCon _ a1) = case shiftSubstRArgs i c le s a1 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoDom a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoCod a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoInst a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoPiDom a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoInstR a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoCoInst a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoField _ _ a2 a3 a4 a5) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstCos i c le s a3 of
        Refl -> case shiftSubstEs i c le s a4 of
            Refl -> case shiftSubstRCo i c le s a5 of
                Refl -> Refl

-- | 'shiftSubstTy' for RArg.
shiftSubstRArg ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: RArg) ->
    substRArg (Succ c) (shiftRepl i s) (shiftRArg i t) :~: shiftRArg i (substRArg c s t)
shiftSubstRArg i c le s (RANom a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstRArg i c le s (RARep a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRArg i c le s (RAPhant a0 a1) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl

-- | 'shiftSubstTy' for List RArg.
shiftSubstRArgs ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: List RArg) ->
    substRArgs (Succ c) (shiftRepl i s) (shiftRArgs i t) :~: shiftRArgs i (substRArgs c s t)
shiftSubstRArgs _ _ _ _ [] = Refl
shiftSubstRArgs i c le s (x : xs) = case shiftSubstRArg i c le s x of
    Refl -> case shiftSubstRArgs i c le s xs of
        Refl -> Refl

-- | 'shiftSubstTy' for Expr.
shiftSubstE ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: Expr) ->
    substE (Succ c) (shiftRepl i s) (shiftE i t) :~: shiftE i (substE c s t)
shiftSubstE i c le s (EVar x) = shiftSubstVarE i c le s (tri x c) (dich x i)
shiftSubstE i c le s (ELam a0 a1) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstE (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a1 of
            Refl -> Refl
shiftSubstE i c le s (ELamR a0 a1) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstE (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a1 of
            Refl -> Refl
shiftSubstE i c le s (EApp a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ETLam _ a1) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstE (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a1 of
        Refl -> Refl
shiftSubstE i c le s (ETApp a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECoLam a0 a1 a2) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstTy i c le s a1 of
            Refl -> case shiftSubstE (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstE i c le s (ECoApp a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECast a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECastR a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECon _ _ a2 _ a4 a5 a6) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstTys i c le s a4 of
        Refl -> case shiftSubstCos i c le s a5 of
            Refl -> case shiftSubstEs i c le s a6 of
                Refl -> Refl
shiftSubstE i c le s (ECase a0 a1 a2) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstEs i c le s a2 of
            Refl -> Refl
shiftSubstE i c le s (ECaseR a0 a1 a2 a3 a4) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> case shiftSubstCo i c le s a2 of
            Refl -> case shiftSubstTy i c le s a3 of
                Refl -> case shiftSubstEs i c le s a4 of
                    Refl -> Refl
shiftSubstE i c le s (ELet a0 a1 a2) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstE i c le s a1 of
            Refl -> case shiftSubstE (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstE i c le s (EFix a0 a1) = case shiftShiftRepl (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstE (Succ i) (Succ c) (LeSucc le) (shiftRepl Zero s) a1 of
            Refl -> Refl
shiftSubstE i c le s (ETy a0) = case shiftSubstTy i c le s a0 of
    Refl -> Refl
shiftSubstE i c le s (EAbsurd a0 a1) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl

-- | 'shiftSubstTy' for List Expr.
shiftSubstEs ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: List Expr) ->
    substEs (Succ c) (shiftRepl i s) (shiftEs i t) :~: shiftEs i (substEs c s t)
shiftSubstEs _ _ _ _ [] = Refl
shiftSubstEs i c le s (x : xs) = case shiftSubstE i c le s x of
    Refl -> case shiftSubstEs i c le s xs of
        Refl -> Refl

-- | 'shiftSubstTy' for each replacement.
shiftSubstRepl ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) (t :: Repl) ->
    substRepl (Succ c) (shiftRepl i s) (shiftRepl i t) :~: shiftRepl i (substRepl c s t)
shiftSubstRepl i c le s (Repl a0 a1 a2) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> case shiftSubstE i c le s a2 of
            Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInstTy ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: Ty) ->
    shiftTy c (substTy j t b) :~: substTy j (shiftRepl c t) (shiftTy (Succ c) b)
shiftInstTy j c le t (TVar x) = shiftInstVarTy j c le t (tri x j)
shiftInstTy j c le t (TArr a0 a1) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl
shiftInstTy j c le t (TAll _ a1) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a1 of
        Refl -> Refl
shiftInstTy j c le t (TPi a0 a1) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstTy (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a1 of
            Refl -> Refl
shiftInstTy j c le t (TCoArr a0 a1 a2) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstTy j c le t a1 of
            Refl -> case shiftInstTy (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstTy j c le t (TCon _ a1) = case shiftInstTys j c le t a1 of
    Refl -> Refl
shiftInstTy j c le t (TPro _ _ a2) = case shiftInstTys j c le t a2 of
    Refl -> Refl
shiftInstTy j c le t (TTm a0) = case shiftInstE j c le t a0 of
    Refl -> Refl

-- | 'shiftInstTy' for List Ty.
shiftInstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: List Ty) ->
    shiftTys c (substTys j t b) :~: substTys j (shiftRepl c t) (shiftTys (Succ c) b)
shiftInstTys _ _ _ _ [] = Refl
shiftInstTys j c le t (x : xs) = case shiftInstTy j c le t x of
    Refl -> case shiftInstTys j c le t xs of
        Refl -> Refl

-- | 'shiftInstTy' for Co.
shiftInstCo ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: Co) ->
    shiftCo c (substCo j t b) :~: substCo j (shiftRepl c t) (shiftCo (Succ c) b)
shiftInstCo j c le t (CoVar x) = shiftInstVarCo j c le t (tri x j)
shiftInstCo j c le t (CoRefl a0) = case shiftInstTy j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoSym a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoTrans a0 a1) = case shiftInstCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoCon _ a1) = case shiftInstCos j c le t a1 of
    Refl -> Refl
shiftInstCo j c le t (CoPro _ _ a2) = case shiftInstCos j c le t a2 of
    Refl -> Refl
shiftInstCo j c le t (CoStep a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoNth _ a1) = case shiftInstCo j c le t a1 of
    Refl -> Refl
shiftInstCo j c le t (CoField _ _ a2 a3 a4 a5) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstCos j c le t a3 of
        Refl -> case shiftInstEs j c le t a4 of
            Refl -> case shiftInstCo j c le t a5 of
                Refl -> Refl
shiftInstCo j c le t (CoCall a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstCos j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoFieldR _ _ a2 a3 a4 a5) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstCos j c le t a3 of
        Refl -> case shiftInstEs j c le t a4 of
            Refl -> case shiftInstRCo j c le t a5 of
                Refl -> Refl
shiftInstCo j c le t (CoCoArrL a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoCoArrR a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl

-- | 'shiftInstTy' for List Co.
shiftInstCos ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: List Co) ->
    shiftCos c (substCos j t b) :~: substCos j (shiftRepl c t) (shiftCos (Succ c) b)
shiftInstCos _ _ _ _ [] = Refl
shiftInstCos j c le t (x : xs) = case shiftInstCo j c le t x of
    Refl -> case shiftInstCos j c le t xs of
        Refl -> Refl

-- | 'shiftInstTy' for RCo.
shiftInstRCo ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: RCo) ->
    shiftRCo c (substRCo j t b) :~: substRCo j (shiftRepl c t) (shiftRCo (Succ c) b)
shiftInstRCo j c le t (RCoRefl a0) = case shiftInstTy j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoSym a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoTrans a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoSub a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoNew _ a1) = case shiftInstTys j c le t a1 of
    Refl -> Refl
shiftInstRCo j c le t (RCoArr a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoAll _ a1) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstRCo (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoPi a0 a1) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstRCo (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a1 of
            Refl -> Refl
shiftInstRCo j c le t (RCoCon _ a1) = case shiftInstRArgs j c le t a1 of
    Refl -> Refl
shiftInstRCo j c le t (RCoDom a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoCod a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoInst a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoPiDom a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoInstR a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoCoInst a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoField _ _ a2 a3 a4 a5) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstCos j c le t a3 of
        Refl -> case shiftInstEs j c le t a4 of
            Refl -> case shiftInstRCo j c le t a5 of
                Refl -> Refl

-- | 'shiftInstTy' for RArg.
shiftInstRArg ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: RArg) ->
    shiftRArg c (substRArg j t b) :~: substRArg j (shiftRepl c t) (shiftRArg (Succ c) b)
shiftInstRArg j c le t (RANom a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstRArg j c le t (RARep a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRArg j c le t (RAPhant a0 a1) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl

-- | 'shiftInstTy' for List RArg.
shiftInstRArgs ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: List RArg) ->
    shiftRArgs c (substRArgs j t b) :~: substRArgs j (shiftRepl c t) (shiftRArgs (Succ c) b)
shiftInstRArgs _ _ _ _ [] = Refl
shiftInstRArgs j c le t (x : xs) = case shiftInstRArg j c le t x of
    Refl -> case shiftInstRArgs j c le t xs of
        Refl -> Refl

-- | 'shiftInstTy' for Expr.
shiftInstE ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: Expr) ->
    shiftE c (substE j t b) :~: substE j (shiftRepl c t) (shiftE (Succ c) b)
shiftInstE j c le t (EVar x) = shiftInstVarE j c le t (tri x j)
shiftInstE j c le t (ELam a0 a1) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a1 of
            Refl -> Refl
shiftInstE j c le t (ELamR a0 a1) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a1 of
            Refl -> Refl
shiftInstE j c le t (EApp a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ETLam _ a1) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a1 of
        Refl -> Refl
shiftInstE j c le t (ETApp a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECoLam a0 a1 a2) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstTy j c le t a1 of
            Refl -> case shiftInstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstE j c le t (ECoApp a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECast a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECastR a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECon _ _ a2 _ a4 a5 a6) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstTys j c le t a4 of
        Refl -> case shiftInstCos j c le t a5 of
            Refl -> case shiftInstEs j c le t a6 of
                Refl -> Refl
shiftInstE j c le t (ECase a0 a1 a2) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstEs j c le t a2 of
            Refl -> Refl
shiftInstE j c le t (ECaseR a0 a1 a2 a3 a4) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> case shiftInstCo j c le t a2 of
            Refl -> case shiftInstTy j c le t a3 of
                Refl -> case shiftInstEs j c le t a4 of
                    Refl -> Refl
shiftInstE j c le t (ELet a0 a1 a2) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstE j c le t a1 of
            Refl -> case shiftInstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstE j c le t (EFix a0 a1) = case shiftShiftRepl (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero t) a1 of
            Refl -> Refl
shiftInstE j c le t (ETy a0) = case shiftInstTy j c le t a0 of
    Refl -> Refl
shiftInstE j c le t (EAbsurd a0 a1) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl

-- | 'shiftInstTy' for List Expr.
shiftInstEs ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: List Expr) ->
    shiftEs c (substEs j t b) :~: substEs j (shiftRepl c t) (shiftEs (Succ c) b)
shiftInstEs _ _ _ _ [] = Refl
shiftInstEs j c le t (x : xs) = case shiftInstE j c le t x of
    Refl -> case shiftInstEs j c le t xs of
        Refl -> Refl

-- | 'shiftInstTy' for each replacement.
shiftInstRepl ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) (b :: Repl) ->
    shiftRepl c (substRepl j t b) :~: substRepl j (shiftRepl c t) (shiftRepl (Succ c) b)
shiftInstRepl j c le t (Repl a0 a1 a2) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> case shiftInstE j c le t a2 of
            Refl -> Refl

-- | Two substitutions commute: for @j <= c@.
substSubstTy ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Ty) ->
    substTy c s (substTy j t b) :~: substTy j (substRepl c s t) (substTy (Succ c) (shiftRepl j s) b)
substSubstTy j c le s t (TVar x) = substSubstVarTy j c le s t (tri x j)
substSubstTy j c le s t (TArr a0 a1) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl
substSubstTy j c le s t (TAll _ a1) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
            Refl -> Refl
substSubstTy j c le s t (TPi a0 a1) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstTy (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
                Refl -> Refl
substSubstTy j c le s t (TCoArr a0 a1 a2) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstTy j c le s t a1 of
                Refl -> case substSubstTy (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstTy j c le s t (TCon _ a1) = case substSubstTys j c le s t a1 of
    Refl -> Refl
substSubstTy j c le s t (TPro _ _ a2) = case substSubstTys j c le s t a2 of
    Refl -> Refl
substSubstTy j c le s t (TTm a0) = case substSubstE j c le s t a0 of
    Refl -> Refl

-- | 'substSubstTy' for List Ty.
substSubstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: List Ty) ->
    substTys c s (substTys j t b) :~: substTys j (substRepl c s t) (substTys (Succ c) (shiftRepl j s) b)
substSubstTys _ _ _ _ _ [] = Refl
substSubstTys j c le s t (x : xs) = case substSubstTy j c le s t x of
    Refl -> case substSubstTys j c le s t xs of
        Refl -> Refl

-- | 'substSubstTy' for Co.
substSubstCo ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Co) ->
    substCo c s (substCo j t b) :~: substCo j (substRepl c s t) (substCo (Succ c) (shiftRepl j s) b)
substSubstCo j c le s t (CoVar x) = substSubstVarCo j c le s t (tri x j)
substSubstCo j c le s t (CoRefl a0) = case substSubstTy j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoSym a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoTrans a0 a1) = case substSubstCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoCon _ a1) = case substSubstCos j c le s t a1 of
    Refl -> Refl
substSubstCo j c le s t (CoPro _ _ a2) = case substSubstCos j c le s t a2 of
    Refl -> Refl
substSubstCo j c le s t (CoStep a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoNth _ a1) = case substSubstCo j c le s t a1 of
    Refl -> Refl
substSubstCo j c le s t (CoField _ _ a2 a3 a4 a5) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstCos j c le s t a3 of
        Refl -> case substSubstEs j c le s t a4 of
            Refl -> case substSubstCo j c le s t a5 of
                Refl -> Refl
substSubstCo j c le s t (CoCall a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstCos j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoFieldR _ _ a2 a3 a4 a5) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstCos j c le s t a3 of
        Refl -> case substSubstEs j c le s t a4 of
            Refl -> case substSubstRCo j c le s t a5 of
                Refl -> Refl
substSubstCo j c le s t (CoCoArrL a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoCoArrR a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl

-- | 'substSubstTy' for List Co.
substSubstCos ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: List Co) ->
    substCos c s (substCos j t b) :~: substCos j (substRepl c s t) (substCos (Succ c) (shiftRepl j s) b)
substSubstCos _ _ _ _ _ [] = Refl
substSubstCos j c le s t (x : xs) = case substSubstCo j c le s t x of
    Refl -> case substSubstCos j c le s t xs of
        Refl -> Refl

-- | 'substSubstTy' for RCo.
substSubstRCo ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: RCo) ->
    substRCo c s (substRCo j t b) :~: substRCo j (substRepl c s t) (substRCo (Succ c) (shiftRepl j s) b)
substSubstRCo j c le s t (RCoRefl a0) = case substSubstTy j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoSym a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoTrans a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoSub a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoNew _ a1) = case substSubstTys j c le s t a1 of
    Refl -> Refl
substSubstRCo j c le s t (RCoArr a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoAll _ a1) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstRCo (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
            Refl -> Refl
substSubstRCo j c le s t (RCoPi a0 a1) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstRCo (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
                Refl -> Refl
substSubstRCo j c le s t (RCoCon _ a1) = case substSubstRArgs j c le s t a1 of
    Refl -> Refl
substSubstRCo j c le s t (RCoDom a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoCod a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoInst a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoPiDom a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoInstR a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoCoInst a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoField _ _ a2 a3 a4 a5) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstCos j c le s t a3 of
        Refl -> case substSubstEs j c le s t a4 of
            Refl -> case substSubstRCo j c le s t a5 of
                Refl -> Refl

-- | 'substSubstTy' for RArg.
substSubstRArg ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: RArg) ->
    substRArg c s (substRArg j t b) :~: substRArg j (substRepl c s t) (substRArg (Succ c) (shiftRepl j s) b)
substSubstRArg j c le s t (RANom a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstRArg j c le s t (RARep a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRArg j c le s t (RAPhant a0 a1) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl

-- | 'substSubstTy' for List RArg.
substSubstRArgs ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: List RArg) ->
    substRArgs c s (substRArgs j t b) :~: substRArgs j (substRepl c s t) (substRArgs (Succ c) (shiftRepl j s) b)
substSubstRArgs _ _ _ _ _ [] = Refl
substSubstRArgs j c le s t (x : xs) = case substSubstRArg j c le s t x of
    Refl -> case substSubstRArgs j c le s t xs of
        Refl -> Refl

-- | 'substSubstTy' for Expr.
substSubstE ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Expr) ->
    substE c s (substE j t b) :~: substE j (substRepl c s t) (substE (Succ c) (shiftRepl j s) b)
substSubstE j c le s t (EVar x) = substSubstVarE j c le s t (tri x j)
substSubstE j c le s t (ELam a0 a1) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
                Refl -> Refl
substSubstE j c le s t (ELamR a0 a1) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
                Refl -> Refl
substSubstE j c le s t (EApp a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ETLam _ a1) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
            Refl -> Refl
substSubstE j c le s t (ETApp a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECoLam a0 a1 a2) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstTy j c le s t a1 of
                Refl -> case substSubstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstE j c le s t (ECoApp a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECast a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECastR a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECon _ _ a2 _ a4 a5 a6) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstTys j c le s t a4 of
        Refl -> case substSubstCos j c le s t a5 of
            Refl -> case substSubstEs j c le s t a6 of
                Refl -> Refl
substSubstE j c le s t (ECase a0 a1 a2) = case substSubstE j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> case substSubstEs j c le s t a2 of
            Refl -> Refl
substSubstE j c le s t (ECaseR a0 a1 a2 a3 a4) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> case substSubstCo j c le s t a2 of
            Refl -> case substSubstTy j c le s t a3 of
                Refl -> case substSubstEs j c le s t a4 of
                    Refl -> Refl
substSubstE j c le s t (ELet a0 a1 a2) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstE j c le s t a1 of
                Refl -> case substSubstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstE j c le s t (EFix a0 a1) = case shiftSubstRepl Zero c LeZero s t of
    Refl -> case shiftShiftRepl (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstE (Succ j) (Succ c) (LeSucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
                Refl -> Refl
substSubstE j c le s t (ETy a0) = case substSubstTy j c le s t a0 of
    Refl -> Refl
substSubstE j c le s t (EAbsurd a0 a1) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl

-- | 'substSubstTy' for List Expr.
substSubstEs ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: List Expr) ->
    substEs c s (substEs j t b) :~: substEs j (substRepl c s t) (substEs (Succ c) (shiftRepl j s) b)
substSubstEs _ _ _ _ _ [] = Refl
substSubstEs j c le s t (x : xs) = case substSubstE j c le s t x of
    Refl -> case substSubstEs j c le s t xs of
        Refl -> Refl

-- | 'substSubstTy' for each replacement.
substSubstRepl ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Repl) ->
    substRepl c s (substRepl j t b) :~: substRepl j (substRepl c s t) (substRepl (Succ c) (shiftRepl j s) b)
substSubstRepl j c le s t (Repl a0 a1 a2) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> case substSubstE j c le s t a2 of
            Refl -> Refl

{- | The variable case of 'shiftSubstTy'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftSubstVarTy ::
    forall (x :: Nat).
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich x i ->
    substVar (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: shiftTy i (substVar s (thick c x))
shiftSubstVarTy _ _ _ _ (TriLt xc) (Below xi) = case thickLt xc of
    Refl -> case shiftVarLt xi of
        Refl -> case thickLt (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarTy _ _ _ _ (TriLt xc) (AtOrAbove ix) = case thickLt xc of
    Refl -> case shiftVarGe ix of
        Refl -> case thickLt (LtSucc xc) of
            Refl -> Refl
shiftSubstVarTy _ c le s TriEq _ = case thickEq c of
    Refl -> case shiftVarGe le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ _ _ -> Refl
shiftSubstVarTy _ _ le _ (TriGt _ cy) _ = case thickGt cy of
    Refl -> case shiftVarGe (leTrans le cy) of
        Refl -> case shiftVarGe (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (LeSucc cy) of
                Refl -> Refl

{- | The variable case of 'shiftInstTy'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftInstVarTy ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    shiftTy c (substVar t (thick j x)) :~: substVar (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVarTy _ _ le _ (TriLt xj) = case thickLt xj of
    Refl -> case shiftVarLt (ltLeTrans xj le) of
        Refl -> case shiftVarLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarTy j _ le t TriEq = case thickEq j of
    Refl -> case shiftVarLt (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
shiftInstVarTy _ c _ _ (TriGt y jy) = case thickGt jy of
    Refl -> case thickGt (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

{- | The variable case of 'substSubstTy'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
substSubstVarTy ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    substTy c s (substVar t (thick j x))
        :~: substTy j (substRepl c s t) (substVar (shiftRepl j s) (thick (Succ c) x))
substSubstVarTy _ _ le _ _ (TriLt xj) = case thickLt xj of
    Refl -> case thickLt (ltLeTrans xj le) of
        Refl -> case thickLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarTy j _ le _ t TriEq = case thickEq j of
    Refl -> case thickLt (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
substSubstVarTy j c le s t (TriGt y jy) = case thickGt jy of
    Refl -> substSubstAboveTy j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarTy'. The variable
@y@ is erased here.
-}
substSubstAboveTy ::
    forall (y :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Le j y ->
    Tri y c ->
    substTy c s (TVar y)
        :~: substTy j (substRepl c s t) (substVar (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAboveTy _ _ _ _ _ jy (TriLt yc) = case thickLt yc of
    Refl -> case thickLt (LtSucc yc) of
        Refl -> case thickGt jy of
            Refl -> Refl
substSubstAboveTy j c _ s t _ TriEq = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 s1 s2 -> case substShiftTy j (substRepl c (Repl s0 s1 s2) t) s0 of
                Refl -> Refl
substSubstAboveTy _ _ le _ _ _ (TriGt _ cz) = case thickGt cz of
    Refl -> case thickGt (LeSucc cz) of
        Refl -> case thickGt (leTrans le cz) of
            Refl -> Refl

{- | The variable case of 'shiftSubstCo'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftSubstVarCo ::
    forall (x :: Nat).
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich x i ->
    substCoVar (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: shiftCo i (substCoVar s (thick c x))
shiftSubstVarCo _ _ _ _ (TriLt xc) (Below xi) = case thickLt xc of
    Refl -> case shiftVarLt xi of
        Refl -> case thickLt (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarCo _ _ _ _ (TriLt xc) (AtOrAbove ix) = case thickLt xc of
    Refl -> case shiftVarGe ix of
        Refl -> case thickLt (LtSucc xc) of
            Refl -> Refl
shiftSubstVarCo _ c le s TriEq _ = case thickEq c of
    Refl -> case shiftVarGe le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ _ _ -> Refl
shiftSubstVarCo _ _ le _ (TriGt _ cy) _ = case thickGt cy of
    Refl -> case shiftVarGe (leTrans le cy) of
        Refl -> case shiftVarGe (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (LeSucc cy) of
                Refl -> Refl

{- | The variable case of 'shiftInstCo'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftInstVarCo ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    shiftCo c (substCoVar t (thick j x)) :~: substCoVar (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVarCo _ _ le _ (TriLt xj) = case thickLt xj of
    Refl -> case shiftVarLt (ltLeTrans xj le) of
        Refl -> case shiftVarLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarCo j _ le t TriEq = case thickEq j of
    Refl -> case shiftVarLt (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
shiftInstVarCo _ c _ _ (TriGt y jy) = case thickGt jy of
    Refl -> case thickGt (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

{- | The variable case of 'substSubstCo'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
substSubstVarCo ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    substCo c s (substCoVar t (thick j x))
        :~: substCo j (substRepl c s t) (substCoVar (shiftRepl j s) (thick (Succ c) x))
substSubstVarCo _ _ le _ _ (TriLt xj) = case thickLt xj of
    Refl -> case thickLt (ltLeTrans xj le) of
        Refl -> case thickLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarCo j _ le _ t TriEq = case thickEq j of
    Refl -> case thickLt (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
substSubstVarCo j c le s t (TriGt y jy) = case thickGt jy of
    Refl -> substSubstAboveCo j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarCo'. The variable
@y@ is erased here.
-}
substSubstAboveCo ::
    forall (y :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Le j y ->
    Tri y c ->
    substCo c s (CoVar y)
        :~: substCo j (substRepl c s t) (substCoVar (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAboveCo _ _ _ _ _ jy (TriLt yc) = case thickLt yc of
    Refl -> case thickLt (LtSucc yc) of
        Refl -> case thickGt jy of
            Refl -> Refl
substSubstAboveCo j c _ s t _ TriEq = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 s1 s2 -> case substShiftCo j (substRepl c (Repl s0 s1 s2) t) s1 of
                Refl -> Refl
substSubstAboveCo _ _ le _ _ _ (TriGt _ cz) = case thickGt cz of
    Refl -> case thickGt (LeSucc cz) of
        Refl -> case thickGt (leTrans le cz) of
            Refl -> Refl

{- | The variable case of 'shiftSubstE'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftSubstVarE ::
    forall (x :: Nat).
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich x i ->
    substEVar (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: shiftE i (substEVar s (thick c x))
shiftSubstVarE _ _ _ _ (TriLt xc) (Below xi) = case thickLt xc of
    Refl -> case shiftVarLt xi of
        Refl -> case thickLt (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarE _ _ _ _ (TriLt xc) (AtOrAbove ix) = case thickLt xc of
    Refl -> case shiftVarGe ix of
        Refl -> case thickLt (LtSucc xc) of
            Refl -> Refl
shiftSubstVarE _ c le s TriEq _ = case thickEq c of
    Refl -> case shiftVarGe le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ _ _ -> Refl
shiftSubstVarE _ _ le _ (TriGt _ cy) _ = case thickGt cy of
    Refl -> case shiftVarGe (leTrans le cy) of
        Refl -> case shiftVarGe (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (LeSucc cy) of
                Refl -> Refl

{- | The variable case of 'shiftInstE'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftInstVarE ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    shiftE c (substEVar t (thick j x)) :~: substEVar (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVarE _ _ le _ (TriLt xj) = case thickLt xj of
    Refl -> case shiftVarLt (ltLeTrans xj le) of
        Refl -> case shiftVarLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarE j _ le t TriEq = case thickEq j of
    Refl -> case shiftVarLt (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
shiftInstVarE _ c _ _ (TriGt y jy) = case thickGt jy of
    Refl -> case thickGt (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

{- | The variable case of 'substSubstE'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
substSubstVarE ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    substE c s (substEVar t (thick j x))
        :~: substE j (substRepl c s t) (substEVar (shiftRepl j s) (thick (Succ c) x))
substSubstVarE _ _ le _ _ (TriLt xj) = case thickLt xj of
    Refl -> case thickLt (ltLeTrans xj le) of
        Refl -> case thickLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarE j _ le _ t TriEq = case thickEq j of
    Refl -> case thickLt (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
substSubstVarE j c le s t (TriGt y jy) = case thickGt jy of
    Refl -> substSubstAboveE j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarE'. The variable
@y@ is erased here.
-}
substSubstAboveE ::
    forall (y :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Le j y ->
    Tri y c ->
    substE c s (EVar y)
        :~: substE j (substRepl c s t) (substEVar (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAboveE _ _ _ _ _ jy (TriLt yc) = case thickLt yc of
    Refl -> case thickLt (LtSucc yc) of
        Refl -> case thickGt jy of
            Refl -> Refl
substSubstAboveE j c _ s t _ TriEq = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 s1 s2 -> case substShiftE j (substRepl c (Repl s0 s1 s2) t) s2 of
                Refl -> Refl
substSubstAboveE _ _ le _ _ _ (TriGt _ cz) = case thickGt cz of
    Refl -> case thickGt (LeSucc cz) of
        Refl -> case thickGt (leTrans le cz) of
            Refl -> Refl
