{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Equational lemmas about the shift and substitution functions of
"DHCore.Dep.Syntax", transported generically from "DHCore.Dep.Desc".

See Note [Multi-sorted Desc transport] in "DHCore.Dep.Desc".
-}
module DHCore.Dep.Lemmas (
    substShiftK (..),
    substShiftTy (..),
    substShiftTys (..),
    substShiftCo (..),
    substShiftCos (..),
    substShiftKCo (..),
    substShiftRCo (..),
    substShiftRArg (..),
    substShiftRArgs (..),
    substShiftSubMultCo (..),
    substShiftSizeOrd (..),
    substShiftSizeSub (..),
    substShiftE (..),
    substShiftEs (..),
    substShiftRepl (..),
    shiftShiftK (..),
    shiftShiftTy (..),
    shiftShiftTys (..),
    shiftShiftCo (..),
    shiftShiftCos (..),
    shiftShiftKCo (..),
    shiftShiftRCo (..),
    shiftShiftRArg (..),
    shiftShiftRArgs (..),
    shiftShiftSubMultCo (..),
    shiftShiftSizeOrd (..),
    shiftShiftSizeSub (..),
    shiftShiftE (..),
    shiftShiftEs (..),
    shiftShiftRepl (..),
    shiftSubstK (..),
    shiftSubstTy (..),
    shiftSubstTys (..),
    shiftSubstCo (..),
    shiftSubstCos (..),
    shiftSubstKCo (..),
    shiftSubstRCo (..),
    shiftSubstRArg (..),
    shiftSubstRArgs (..),
    shiftSubstSubMultCo (..),
    shiftSubstSizeOrd (..),
    shiftSubstSizeSub (..),
    shiftSubstE (..),
    shiftSubstEs (..),
    shiftSubstRepl (..),
    shiftInstK (..),
    shiftInstTy (..),
    shiftInstTys (..),
    shiftInstCo (..),
    shiftInstCos (..),
    shiftInstKCo (..),
    shiftInstRCo (..),
    shiftInstRArg (..),
    shiftInstRArgs (..),
    shiftInstSubMultCo (..),
    shiftInstSizeOrd (..),
    shiftInstSizeSub (..),
    shiftInstE (..),
    shiftInstEs (..),
    shiftInstRepl (..),
    substSubstK (..),
    substSubstTy (..),
    substSubstTys (..),
    substSubstCo (..),
    substSubstCos (..),
    substSubstKCo (..),
    substSubstRCo (..),
    substSubstRArg (..),
    substSubstRArgs (..),
    substSubstSubMultCo (..),
    substSubstSizeOrd (..),
    substSubstSizeSub (..),
    substSubstE (..),
    substSubstEs (..),
    substSubstRepl (..),
    shiftCastKindVar (..),
    substCastKindVar (..),
    shiftCastKindVarRepl (..),
    substCastKindVarRepl (..),
    isAtomSubMultShift (..),
    isAtomSubMultSubst (..),
    isAtomSizeSubShift (..),
    isAtomSizeSubSubst (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Desc (
    shiftInst4,
    shiftShift4,
    shiftSubst4,
    substShift4,
    substSubst4,
 )
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc
import DHCore.Dep.Syntax.DescLaws
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- ---------------------------------------------------------------------------
-- 1. substShift
-- ---------------------------------------------------------------------------

-- | A substitution at a fresh variable cancels a shift.
substShiftK :: foreach (c :: Nat) (s :: Repl) (t :: Kind) -> substKind c s (shiftKind c t) :~: t
substShiftK c s t =
    toDescKInj (substKind c s (shiftKind c t)) t $
        case toSubstK c s (shiftKind c t) of
            Refl -> case toShiftK c t of
                Refl -> substShift4 c (toDescRepl s) (toDescK t)

-- | 'substShiftK' for 'Ty'.
substShiftTy :: foreach (c :: Nat) (s :: Repl) (t :: Ty) -> substTy c s (shiftTy c t) :~: t
substShiftTy c s t =
    toDescTyInj (substTy c s (shiftTy c t)) t $
        case toSubstTy c s (shiftTy c t) of
            Refl -> case toShiftTy c t of
                Refl -> substShift4 c (toDescRepl s) (toDescTy t)

-- | 'substShiftTy' for @List Ty@.
substShiftTys :: foreach (c :: Nat) (s :: Repl) (t :: List Ty) -> substTys c s (shiftTys c t) :~: t
substShiftTys _ _ [] = Refl
substShiftTys c s (x : xs) = case substShiftTy c s x of
    Refl -> case substShiftTys c s xs of Refl -> Refl

-- | 'substShiftK' for 'Co'.
substShiftCo :: foreach (c :: Nat) (s :: Repl) (t :: Co) -> substCo c s (shiftCo c t) :~: t
substShiftCo c s t =
    toDescCoInj (substCo c s (shiftCo c t)) t $
        case toSubstCo c s (shiftCo c t) of
            Refl -> case toShiftCo c t of
                Refl -> substShift4 c (toDescRepl s) (toDescCo t)

-- | 'substShiftCo' for @List Co@.
substShiftCos :: foreach (c :: Nat) (s :: Repl) (t :: List Co) -> substCos c s (shiftCos c t) :~: t
substShiftCos _ _ [] = Refl
substShiftCos c s (x : xs) = case substShiftCo c s x of
    Refl -> case substShiftCos c s xs of Refl -> Refl

-- | 'substShiftK' for 'KCo'.
substShiftKCo :: foreach (c :: Nat) (s :: Repl) (t :: KCo) -> substKCo c s (shiftKCo c t) :~: t
substShiftKCo c s t =
    toDescKCoInj (substKCo c s (shiftKCo c t)) t $
        case toSubstKCo c s (shiftKCo c t) of
            Refl -> case toShiftKCo c t of
                Refl -> substShift4 c (toDescRepl s) (toDescKCo t)

-- | 'substShiftK' for 'RCo'.
substShiftRCo :: foreach (c :: Nat) (s :: Repl) (t :: RCo) -> substRCo c s (shiftRCo c t) :~: t
substShiftRCo c s t =
    toDescRCoInj (substRCo c s (shiftRCo c t)) t $
        case toSubstRCo c s (shiftRCo c t) of
            Refl -> case toShiftRCo c t of
                Refl -> substShift4 c (toDescRepl s) (toDescRCo t)

-- | 'substShiftK' for 'RArg'.
substShiftRArg :: foreach (c :: Nat) (s :: Repl) (t :: RArg) -> substRArg c s (shiftRArg c t) :~: t
substShiftRArg c s t =
    toDescRArgInj (substRArg c s (shiftRArg c t)) t $
        case toSubstRArg c s (shiftRArg c t) of
            Refl -> case toShiftRArg c t of
                Refl -> substShift4 c (toDescRepl s) (toDescRArg t)

-- | 'substShiftRArg' for @List RArg@.
substShiftRArgs :: foreach (c :: Nat) (s :: Repl) (t :: List RArg) -> substRArgs c s (shiftRArgs c t) :~: t
substShiftRArgs _ _ [] = Refl
substShiftRArgs c s (x : xs) = case substShiftRArg c s x of
    Refl -> case substShiftRArgs c s xs of Refl -> Refl

-- | 'substShiftK' for 'SubMultCo'.
substShiftSubMultCo :: foreach (c :: Nat) (s :: Repl) (t :: SubMultCo) -> substSubMultCo c s (shiftSubMultCo c t) :~: t
substShiftSubMultCo c s t =
    toDescSubMultCoInj (substSubMultCo c s (shiftSubMultCo c t)) t $
        case toSubstSubMultCo c s (shiftSubMultCo c t) of
            Refl -> case toShiftSubMultCo c t of
                Refl -> substShift4 c (toDescRepl s) (toDescSubMultCo t)

-- | 'substShiftK' for 'SizeOrdEv'.
substShiftSizeOrd :: foreach (c :: Nat) (s :: Repl) (t :: SizeOrdEv) -> substSizeOrd c s (shiftSizeOrd c t) :~: t
substShiftSizeOrd c s t =
    toDescSizeOrdInj (substSizeOrd c s (shiftSizeOrd c t)) t $
        case toSubstSizeOrd c s (shiftSizeOrd c t) of
            Refl -> case toShiftSizeOrd c t of
                Refl -> substShift4 c (toDescRepl s) (toDescSizeOrd t)

-- | 'substShiftK' for 'SizeSubEv'.
substShiftSizeSub :: foreach (c :: Nat) (s :: Repl) (t :: SizeSubEv) -> substSizeSub c s (shiftSizeSub c t) :~: t
substShiftSizeSub c s t =
    toDescSizeSubInj (substSizeSub c s (shiftSizeSub c t)) t $
        case toSubstSizeSub c s (shiftSizeSub c t) of
            Refl -> case toShiftSizeSub c t of
                Refl -> substShift4 c (toDescRepl s) (toDescSizeSub t)

-- | 'substShiftK' for 'Expr'.
substShiftE :: foreach (c :: Nat) (s :: Repl) (t :: Expr) -> substE c s (shiftE c t) :~: t
substShiftE c s t =
    toDescEInj (substE c s (shiftE c t)) t $
        case toSubstE c s (shiftE c t) of
            Refl -> case toShiftE c t of
                Refl -> substShift4 c (toDescRepl s) (toDescE t)

-- | 'substShiftE' for @List Expr@.
substShiftEs :: foreach (c :: Nat) (s :: Repl) (t :: List Expr) -> substEs c s (shiftEs c t) :~: t
substShiftEs _ _ [] = Refl
substShiftEs c s (x : xs) = case substShiftE c s x of
    Refl -> case substShiftEs c s xs of Refl -> Refl

-- | 'substShiftK' for 'Repl'.
substShiftRepl :: foreach (c :: Nat) (s :: Repl) (t :: Repl) -> substRepl c s (shiftRepl c t) :~: t
substShiftRepl c s (Repl t k e) = case substShiftTy c s t of
    Refl -> case substShiftRArg c s k of
        Refl -> case substShiftE c s e of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 2. shiftShift
-- ---------------------------------------------------------------------------

-- | Two shifts commute for @i <= c@.
shiftShiftK :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: Kind) -> shiftKind (Succ c) (shiftKind i t) :~: shiftKind i (shiftKind c t)
shiftShiftK le t = case fromShift2K @(Succ c) @i t of
    Refl -> case fromShift2K @i @c t of
        Refl -> case shiftShift4 le (toDescK t) of Refl -> Refl

-- | 'shiftShiftK' for 'Ty'.
shiftShiftTy :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: Ty) -> shiftTy (Succ c) (shiftTy i t) :~: shiftTy i (shiftTy c t)
shiftShiftTy le t = case fromShift2Ty @(Succ c) @i t of
    Refl -> case fromShift2Ty @i @c t of
        Refl -> case shiftShift4 le (toDescTy t) of Refl -> Refl

-- | 'shiftShiftTy' for @List Ty@.
shiftShiftTys :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: List Ty) -> shiftTys (Succ c) (shiftTys i t) :~: shiftTys i (shiftTys c t)
shiftShiftTys _ [] = Refl
shiftShiftTys le (x : xs) = case shiftShiftTy le x of
    Refl -> case shiftShiftTys le xs of Refl -> Refl

-- | 'shiftShiftK' for 'Co'.
shiftShiftCo :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: Co) -> shiftCo (Succ c) (shiftCo i t) :~: shiftCo i (shiftCo c t)
shiftShiftCo le t = case fromShift2Co @(Succ c) @i t of
    Refl -> case fromShift2Co @i @c t of
        Refl -> case shiftShift4 le (toDescCo t) of Refl -> Refl

-- | 'shiftShiftCo' for @List Co@.
shiftShiftCos :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: List Co) -> shiftCos (Succ c) (shiftCos i t) :~: shiftCos i (shiftCos c t)
shiftShiftCos _ [] = Refl
shiftShiftCos le (x : xs) = case shiftShiftCo le x of
    Refl -> case shiftShiftCos le xs of Refl -> Refl

-- | 'shiftShiftK' for 'KCo'.
shiftShiftKCo :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: KCo) -> shiftKCo (Succ c) (shiftKCo i t) :~: shiftKCo i (shiftKCo c t)
shiftShiftKCo le t = case fromShift2KCo @(Succ c) @i t of
    Refl -> case fromShift2KCo @i @c t of
        Refl -> case shiftShift4 le (toDescKCo t) of Refl -> Refl

-- | 'shiftShiftK' for 'RCo'.
shiftShiftRCo :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: RCo) -> shiftRCo (Succ c) (shiftRCo i t) :~: shiftRCo i (shiftRCo c t)
shiftShiftRCo le t = case fromShift2RCo @(Succ c) @i t of
    Refl -> case fromShift2RCo @i @c t of
        Refl -> case shiftShift4 le (toDescRCo t) of Refl -> Refl

-- | 'shiftShiftK' for 'RArg'.
shiftShiftRArg :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: RArg) -> shiftRArg (Succ c) (shiftRArg i t) :~: shiftRArg i (shiftRArg c t)
shiftShiftRArg le t = case fromShift2RArg @(Succ c) @i t of
    Refl -> case fromShift2RArg @i @c t of
        Refl -> case shiftShift4 le (toDescRArg t) of Refl -> Refl

-- | 'shiftShiftRArg' for @List RArg@.
shiftShiftRArgs :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: List RArg) -> shiftRArgs (Succ c) (shiftRArgs i t) :~: shiftRArgs i (shiftRArgs c t)
shiftShiftRArgs _ [] = Refl
shiftShiftRArgs le (x : xs) = case shiftShiftRArg le x of
    Refl -> case shiftShiftRArgs le xs of Refl -> Refl

-- | 'shiftShiftK' for 'SubMultCo'.
shiftShiftSubMultCo :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: SubMultCo) -> shiftSubMultCo (Succ c) (shiftSubMultCo i t) :~: shiftSubMultCo i (shiftSubMultCo c t)
shiftShiftSubMultCo le t = case fromShift2SubMultCo @(Succ c) @i t of
    Refl -> case fromShift2SubMultCo @i @c t of
        Refl -> case shiftShift4 le (toDescSubMultCo t) of Refl -> Refl

-- | 'shiftShiftK' for 'SizeOrdEv'.
shiftShiftSizeOrd :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: SizeOrdEv) -> shiftSizeOrd (Succ c) (shiftSizeOrd i t) :~: shiftSizeOrd i (shiftSizeOrd c t)
shiftShiftSizeOrd le t = case fromShift2SizeOrd @(Succ c) @i t of
    Refl -> case fromShift2SizeOrd @i @c t of
        Refl -> case shiftShift4 le (toDescSizeOrd t) of Refl -> Refl

-- | 'shiftShiftK' for 'SizeSubEv'.
shiftShiftSizeSub :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: SizeSubEv) -> shiftSizeSub (Succ c) (shiftSizeSub i t) :~: shiftSizeSub i (shiftSizeSub c t)
shiftShiftSizeSub le t = case fromShift2SizeSub @(Succ c) @i t of
    Refl -> case fromShift2SizeSub @i @c t of
        Refl -> case shiftShift4 le (toDescSizeSub t) of Refl -> Refl

-- | 'shiftShiftK' for 'Expr'.
shiftShiftE :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: Expr) -> shiftE (Succ c) (shiftE i t) :~: shiftE i (shiftE c t)
shiftShiftE le t = case fromShift2E @(Succ c) @i t of
    Refl -> case fromShift2E @i @c t of
        Refl -> case shiftShift4 le (toDescE t) of Refl -> Refl

-- | 'shiftShiftE' for @List Expr@.
shiftShiftEs :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: List Expr) -> shiftEs (Succ c) (shiftEs i t) :~: shiftEs i (shiftEs c t)
shiftShiftEs _ [] = Refl
shiftShiftEs le (x : xs) = case shiftShiftE le x of
    Refl -> case shiftShiftEs le xs of Refl -> Refl

-- | 'shiftShiftK' for 'Repl'.
shiftShiftRepl :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (s :: Repl) -> shiftRepl (Succ c) (shiftRepl i s) :~: shiftRepl i (shiftRepl c s)
shiftShiftRepl le (Repl t k e) = case shiftShiftTy le t of
    Refl -> case shiftShiftRArg le k of
        Refl -> case shiftShiftE le e of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 3. shiftSubst
-- ---------------------------------------------------------------------------

-- | A shift commutes with a substitution above it for @i <= c@.
shiftSubstK :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: Kind) -> substKind (Succ c) (shiftRepl i s) (shiftKind i t) :~: shiftKind i (substKind c s t)
shiftSubstK i c le s t =
    toDescKInj (substKind (Succ c) (shiftRepl i s) (shiftKind i t)) (shiftKind i (substKind c s t)) $
        case toSubstK (Succ c) (shiftRepl i s) (shiftKind i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftK i t of
                    Refl -> case toShiftK i (substKind c s t) of
                        Refl -> case toSubstK c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescK t)

-- | 'shiftSubstK' for 'Ty'.
shiftSubstTy :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: Ty) -> substTy (Succ c) (shiftRepl i s) (shiftTy i t) :~: shiftTy i (substTy c s t)
shiftSubstTy i c le s t =
    toDescTyInj (substTy (Succ c) (shiftRepl i s) (shiftTy i t)) (shiftTy i (substTy c s t)) $
        case toSubstTy (Succ c) (shiftRepl i s) (shiftTy i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftTy i t of
                    Refl -> case toShiftTy i (substTy c s t) of
                        Refl -> case toSubstTy c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescTy t)

-- | 'shiftSubstTy' for @List Ty@.
shiftSubstTys :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: List Ty) -> substTys (Succ c) (shiftRepl i s) (shiftTys i t) :~: shiftTys i (substTys c s t)
shiftSubstTys _ _ _ _ [] = Refl
shiftSubstTys i c le s (x : xs) = case shiftSubstTy i c le s x of
    Refl -> case shiftSubstTys i c le s xs of Refl -> Refl

-- | 'shiftSubstK' for 'Co'.
shiftSubstCo :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: Co) -> substCo (Succ c) (shiftRepl i s) (shiftCo i t) :~: shiftCo i (substCo c s t)
shiftSubstCo i c le s t =
    toDescCoInj (substCo (Succ c) (shiftRepl i s) (shiftCo i t)) (shiftCo i (substCo c s t)) $
        case toSubstCo (Succ c) (shiftRepl i s) (shiftCo i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftCo i t of
                    Refl -> case toShiftCo i (substCo c s t) of
                        Refl -> case toSubstCo c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescCo t)

-- | 'shiftSubstCo' for @List Co@.
shiftSubstCos :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: List Co) -> substCos (Succ c) (shiftRepl i s) (shiftCos i t) :~: shiftCos i (substCos c s t)
shiftSubstCos _ _ _ _ [] = Refl
shiftSubstCos i c le s (x : xs) = case shiftSubstCo i c le s x of
    Refl -> case shiftSubstCos i c le s xs of Refl -> Refl

-- | 'shiftSubstK' for 'KCo'.
shiftSubstKCo :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: KCo) -> substKCo (Succ c) (shiftRepl i s) (shiftKCo i t) :~: shiftKCo i (substKCo c s t)
shiftSubstKCo i c le s t =
    toDescKCoInj (substKCo (Succ c) (shiftRepl i s) (shiftKCo i t)) (shiftKCo i (substKCo c s t)) $
        case toSubstKCo (Succ c) (shiftRepl i s) (shiftKCo i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftKCo i t of
                    Refl -> case toShiftKCo i (substKCo c s t) of
                        Refl -> case toSubstKCo c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescKCo t)

-- | 'shiftSubstK' for 'RCo'.
shiftSubstRCo :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: RCo) -> substRCo (Succ c) (shiftRepl i s) (shiftRCo i t) :~: shiftRCo i (substRCo c s t)
shiftSubstRCo i c le s t =
    toDescRCoInj (substRCo (Succ c) (shiftRepl i s) (shiftRCo i t)) (shiftRCo i (substRCo c s t)) $
        case toSubstRCo (Succ c) (shiftRepl i s) (shiftRCo i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftRCo i t of
                    Refl -> case toShiftRCo i (substRCo c s t) of
                        Refl -> case toSubstRCo c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescRCo t)

-- | 'shiftSubstK' for 'RArg'.
shiftSubstRArg :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: RArg) -> substRArg (Succ c) (shiftRepl i s) (shiftRArg i t) :~: shiftRArg i (substRArg c s t)
shiftSubstRArg i c le s t =
    toDescRArgInj (substRArg (Succ c) (shiftRepl i s) (shiftRArg i t)) (shiftRArg i (substRArg c s t)) $
        case toSubstRArg (Succ c) (shiftRepl i s) (shiftRArg i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftRArg i t of
                    Refl -> case toShiftRArg i (substRArg c s t) of
                        Refl -> case toSubstRArg c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescRArg t)

-- | 'shiftSubstRArg' for @List RArg@.
shiftSubstRArgs :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: List RArg) -> substRArgs (Succ c) (shiftRepl i s) (shiftRArgs i t) :~: shiftRArgs i (substRArgs c s t)
shiftSubstRArgs _ _ _ _ [] = Refl
shiftSubstRArgs i c le s (x : xs) = case shiftSubstRArg i c le s x of
    Refl -> case shiftSubstRArgs i c le s xs of Refl -> Refl

-- | 'shiftSubstK' for 'SubMultCo'.
shiftSubstSubMultCo :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: SubMultCo) -> substSubMultCo (Succ c) (shiftRepl i s) (shiftSubMultCo i t) :~: shiftSubMultCo i (substSubMultCo c s t)
shiftSubstSubMultCo i c le s t =
    toDescSubMultCoInj (substSubMultCo (Succ c) (shiftRepl i s) (shiftSubMultCo i t)) (shiftSubMultCo i (substSubMultCo c s t)) $
        case toSubstSubMultCo (Succ c) (shiftRepl i s) (shiftSubMultCo i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftSubMultCo i t of
                    Refl -> case toShiftSubMultCo i (substSubMultCo c s t) of
                        Refl -> case toSubstSubMultCo c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescSubMultCo t)

-- | 'shiftSubstK' for 'SizeOrdEv'.
shiftSubstSizeOrd :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: SizeOrdEv) -> substSizeOrd (Succ c) (shiftRepl i s) (shiftSizeOrd i t) :~: shiftSizeOrd i (substSizeOrd c s t)
shiftSubstSizeOrd i c le s t =
    toDescSizeOrdInj (substSizeOrd (Succ c) (shiftRepl i s) (shiftSizeOrd i t)) (shiftSizeOrd i (substSizeOrd c s t)) $
        case toSubstSizeOrd (Succ c) (shiftRepl i s) (shiftSizeOrd i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftSizeOrd i t of
                    Refl -> case toShiftSizeOrd i (substSizeOrd c s t) of
                        Refl -> case toSubstSizeOrd c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescSizeOrd t)

-- | 'shiftSubstK' for 'SizeSubEv'.
shiftSubstSizeSub :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: SizeSubEv) -> substSizeSub (Succ c) (shiftRepl i s) (shiftSizeSub i t) :~: shiftSizeSub i (substSizeSub c s t)
shiftSubstSizeSub i c le s t =
    toDescSizeSubInj (substSizeSub (Succ c) (shiftRepl i s) (shiftSizeSub i t)) (shiftSizeSub i (substSizeSub c s t)) $
        case toSubstSizeSub (Succ c) (shiftRepl i s) (shiftSizeSub i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftSizeSub i t of
                    Refl -> case toShiftSizeSub i (substSizeSub c s t) of
                        Refl -> case toSubstSizeSub c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescSizeSub t)

-- | 'shiftSubstK' for 'Expr'.
shiftSubstE :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: Expr) -> substE (Succ c) (shiftRepl i s) (shiftE i t) :~: shiftE i (substE c s t)
shiftSubstE i c le s t =
    toDescEInj (substE (Succ c) (shiftRepl i s) (shiftE i t)) (shiftE i (substE c s t)) $
        case toSubstE (Succ c) (shiftRepl i s) (shiftE i t) of
            Refl -> case toShiftRepl i s of
                Refl -> case toShiftE i t of
                    Refl -> case toShiftE i (substE c s t) of
                        Refl -> case toSubstE c s t of
                            Refl -> shiftSubst4 i c le (toDescRepl s) (toDescE t)

-- | 'shiftSubstE' for @List Expr@.
shiftSubstEs :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: List Expr) -> substEs (Succ c) (shiftRepl i s) (shiftEs i t) :~: shiftEs i (substEs c s t)
shiftSubstEs _ _ _ _ [] = Refl
shiftSubstEs i c le s (x : xs) = case shiftSubstE i c le s x of
    Refl -> case shiftSubstEs i c le s xs of Refl -> Refl

-- | 'shiftSubstK' for 'Repl'.
shiftSubstRepl :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (t :: Repl) -> substRepl (Succ c) (shiftRepl i s) (shiftRepl i t) :~: shiftRepl i (substRepl c s t)
shiftSubstRepl i c le s (Repl t k e) = case shiftSubstTy i c le s t of
    Refl -> case shiftSubstRArg i c le s k of
        Refl -> case shiftSubstE i c le s e of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 4. shiftInst
-- ---------------------------------------------------------------------------

-- | A shift above a substitution moves into it for @j <= c@.
shiftInstK :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: Kind) -> shiftKind c (substKind j t b) :~: substKind j (shiftRepl c t) (shiftKind (Succ c) b)
shiftInstK j c le t b =
    toDescKInj (shiftKind c (substKind j t b)) (substKind j (shiftRepl c t) (shiftKind (Succ c) b)) $
        case toShiftK c (substKind j t b) of
            Refl -> case toSubstK j t b of
                Refl -> case toSubstK j (shiftRepl c t) (shiftKind (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftK (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescK b)

-- | 'shiftInstK' for 'Ty'.
shiftInstTy :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: Ty) -> shiftTy c (substTy j t b) :~: substTy j (shiftRepl c t) (shiftTy (Succ c) b)
shiftInstTy j c le t b =
    toDescTyInj (shiftTy c (substTy j t b)) (substTy j (shiftRepl c t) (shiftTy (Succ c) b)) $
        case toShiftTy c (substTy j t b) of
            Refl -> case toSubstTy j t b of
                Refl -> case toSubstTy j (shiftRepl c t) (shiftTy (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftTy (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescTy b)

-- | 'shiftInstTy' for @List Ty@.
shiftInstTys :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: List Ty) -> shiftTys c (substTys j t b) :~: substTys j (shiftRepl c t) (shiftTys (Succ c) b)
shiftInstTys _ _ _ _ [] = Refl
shiftInstTys j c le t (x : xs) = case shiftInstTy j c le t x of
    Refl -> case shiftInstTys j c le t xs of Refl -> Refl

-- | 'shiftInstK' for 'Co'.
shiftInstCo :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: Co) -> shiftCo c (substCo j t b) :~: substCo j (shiftRepl c t) (shiftCo (Succ c) b)
shiftInstCo j c le t b =
    toDescCoInj (shiftCo c (substCo j t b)) (substCo j (shiftRepl c t) (shiftCo (Succ c) b)) $
        case toShiftCo c (substCo j t b) of
            Refl -> case toSubstCo j t b of
                Refl -> case toSubstCo j (shiftRepl c t) (shiftCo (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftCo (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescCo b)

-- | 'shiftInstCo' for @List Co@.
shiftInstCos :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: List Co) -> shiftCos c (substCos j t b) :~: substCos j (shiftRepl c t) (shiftCos (Succ c) b)
shiftInstCos _ _ _ _ [] = Refl
shiftInstCos j c le t (x : xs) = case shiftInstCo j c le t x of
    Refl -> case shiftInstCos j c le t xs of Refl -> Refl

-- | 'shiftInstK' for 'KCo'.
shiftInstKCo :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: KCo) -> shiftKCo c (substKCo j t b) :~: substKCo j (shiftRepl c t) (shiftKCo (Succ c) b)
shiftInstKCo j c le t b =
    toDescKCoInj (shiftKCo c (substKCo j t b)) (substKCo j (shiftRepl c t) (shiftKCo (Succ c) b)) $
        case toShiftKCo c (substKCo j t b) of
            Refl -> case toSubstKCo j t b of
                Refl -> case toSubstKCo j (shiftRepl c t) (shiftKCo (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftKCo (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescKCo b)

-- | 'shiftInstK' for 'RCo'.
shiftInstRCo :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: RCo) -> shiftRCo c (substRCo j t b) :~: substRCo j (shiftRepl c t) (shiftRCo (Succ c) b)
shiftInstRCo j c le t b =
    toDescRCoInj (shiftRCo c (substRCo j t b)) (substRCo j (shiftRepl c t) (shiftRCo (Succ c) b)) $
        case toShiftRCo c (substRCo j t b) of
            Refl -> case toSubstRCo j t b of
                Refl -> case toSubstRCo j (shiftRepl c t) (shiftRCo (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftRCo (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescRCo b)

-- | 'shiftInstK' for 'RArg'.
shiftInstRArg :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: RArg) -> shiftRArg c (substRArg j t b) :~: substRArg j (shiftRepl c t) (shiftRArg (Succ c) b)
shiftInstRArg j c le t b =
    toDescRArgInj (shiftRArg c (substRArg j t b)) (substRArg j (shiftRepl c t) (shiftRArg (Succ c) b)) $
        case toShiftRArg c (substRArg j t b) of
            Refl -> case toSubstRArg j t b of
                Refl -> case toSubstRArg j (shiftRepl c t) (shiftRArg (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftRArg (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescRArg b)

-- | 'shiftInstRArg' for @List RArg@.
shiftInstRArgs :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: List RArg) -> shiftRArgs c (substRArgs j t b) :~: substRArgs j (shiftRepl c t) (shiftRArgs (Succ c) b)
shiftInstRArgs _ _ _ _ [] = Refl
shiftInstRArgs j c le t (x : xs) = case shiftInstRArg j c le t x of
    Refl -> case shiftInstRArgs j c le t xs of Refl -> Refl

-- | 'shiftInstK' for 'SubMultCo'.
shiftInstSubMultCo :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: SubMultCo) -> shiftSubMultCo c (substSubMultCo j t b) :~: substSubMultCo j (shiftRepl c t) (shiftSubMultCo (Succ c) b)
shiftInstSubMultCo j c le t b =
    toDescSubMultCoInj (shiftSubMultCo c (substSubMultCo j t b)) (substSubMultCo j (shiftRepl c t) (shiftSubMultCo (Succ c) b)) $
        case toShiftSubMultCo c (substSubMultCo j t b) of
            Refl -> case toSubstSubMultCo j t b of
                Refl -> case toSubstSubMultCo j (shiftRepl c t) (shiftSubMultCo (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftSubMultCo (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescSubMultCo b)

-- | 'shiftInstK' for 'SizeOrdEv'.
shiftInstSizeOrd :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: SizeOrdEv) -> shiftSizeOrd c (substSizeOrd j t b) :~: substSizeOrd j (shiftRepl c t) (shiftSizeOrd (Succ c) b)
shiftInstSizeOrd j c le t b =
    toDescSizeOrdInj (shiftSizeOrd c (substSizeOrd j t b)) (substSizeOrd j (shiftRepl c t) (shiftSizeOrd (Succ c) b)) $
        case toShiftSizeOrd c (substSizeOrd j t b) of
            Refl -> case toSubstSizeOrd j t b of
                Refl -> case toSubstSizeOrd j (shiftRepl c t) (shiftSizeOrd (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftSizeOrd (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescSizeOrd b)

-- | 'shiftInstK' for 'SizeSubEv'.
shiftInstSizeSub :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: SizeSubEv) -> shiftSizeSub c (substSizeSub j t b) :~: substSizeSub j (shiftRepl c t) (shiftSizeSub (Succ c) b)
shiftInstSizeSub j c le t b =
    toDescSizeSubInj (shiftSizeSub c (substSizeSub j t b)) (substSizeSub j (shiftRepl c t) (shiftSizeSub (Succ c) b)) $
        case toShiftSizeSub c (substSizeSub j t b) of
            Refl -> case toSubstSizeSub j t b of
                Refl -> case toSubstSizeSub j (shiftRepl c t) (shiftSizeSub (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftSizeSub (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescSizeSub b)

-- | 'shiftInstK' for 'Expr'.
shiftInstE :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: Expr) -> shiftE c (substE j t b) :~: substE j (shiftRepl c t) (shiftE (Succ c) b)
shiftInstE j c le t b =
    toDescEInj (shiftE c (substE j t b)) (substE j (shiftRepl c t) (shiftE (Succ c) b)) $
        case toShiftE c (substE j t b) of
            Refl -> case toSubstE j t b of
                Refl -> case toSubstE j (shiftRepl c t) (shiftE (Succ c) b) of
                    Refl -> case toShiftRepl c t of
                        Refl -> case toShiftE (Succ c) b of
                            Refl -> shiftInst4 j c le (toDescRepl t) (toDescE b)

-- | 'shiftInstE' for @List Expr@.
shiftInstEs :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: List Expr) -> shiftEs c (substEs j t b) :~: substEs j (shiftRepl c t) (shiftEs (Succ c) b)
shiftInstEs _ _ _ _ [] = Refl
shiftInstEs j c le t (x : xs) = case shiftInstE j c le t x of
    Refl -> case shiftInstEs j c le t xs of Refl -> Refl

-- | 'shiftInstK' for 'Repl'.
shiftInstRepl :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (t :: Repl) (b :: Repl) -> shiftRepl c (substRepl j t b) :~: substRepl j (shiftRepl c t) (shiftRepl (Succ c) b)
shiftInstRepl j c le t (Repl a k e) = case shiftInstTy j c le t a of
    Refl -> case shiftInstRArg j c le t k of
        Refl -> case shiftInstE j c le t e of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 5. substSubst
-- ---------------------------------------------------------------------------

-- | Two substitutions commute for @j <= c@.
substSubstK :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: Kind) -> substKind c s (substKind j t b) :~: substKind j (substRepl c s t) (substKind (Succ c) (shiftRepl j s) b)
substSubstK j c le s t b =
    toDescKInj (substKind c s (substKind j t b)) (substKind j (substRepl c s t) (substKind (Succ c) (shiftRepl j s) b)) $
        case toSubstK c s (substKind j t b) of
            Refl -> case toSubstK j t b of
                Refl -> case toSubstK j (substRepl c s t) (substKind (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstK (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescK b)

-- | 'substSubstK' for 'Ty'.
substSubstTy :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: Ty) -> substTy c s (substTy j t b) :~: substTy j (substRepl c s t) (substTy (Succ c) (shiftRepl j s) b)
substSubstTy j c le s t b =
    toDescTyInj (substTy c s (substTy j t b)) (substTy j (substRepl c s t) (substTy (Succ c) (shiftRepl j s) b)) $
        case toSubstTy c s (substTy j t b) of
            Refl -> case toSubstTy j t b of
                Refl -> case toSubstTy j (substRepl c s t) (substTy (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstTy (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescTy b)

-- | 'substSubstTy' for @List Ty@.
substSubstTys :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: List Ty) -> substTys c s (substTys j t b) :~: substTys j (substRepl c s t) (substTys (Succ c) (shiftRepl j s) b)
substSubstTys _ _ _ _ _ [] = Refl
substSubstTys j c le s t (x : xs) = case substSubstTy j c le s t x of
    Refl -> case substSubstTys j c le s t xs of Refl -> Refl

-- | 'substSubstK' for 'Co'.
substSubstCo :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: Co) -> substCo c s (substCo j t b) :~: substCo j (substRepl c s t) (substCo (Succ c) (shiftRepl j s) b)
substSubstCo j c le s t b =
    toDescCoInj (substCo c s (substCo j t b)) (substCo j (substRepl c s t) (substCo (Succ c) (shiftRepl j s) b)) $
        case toSubstCo c s (substCo j t b) of
            Refl -> case toSubstCo j t b of
                Refl -> case toSubstCo j (substRepl c s t) (substCo (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstCo (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescCo b)

-- | 'substSubstCo' for @List Co@.
substSubstCos :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: List Co) -> substCos c s (substCos j t b) :~: substCos j (substRepl c s t) (substCos (Succ c) (shiftRepl j s) b)
substSubstCos _ _ _ _ _ [] = Refl
substSubstCos j c le s t (x : xs) = case substSubstCo j c le s t x of
    Refl -> case substSubstCos j c le s t xs of Refl -> Refl

-- | 'substSubstK' for 'KCo'.
substSubstKCo :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: KCo) -> substKCo c s (substKCo j t b) :~: substKCo j (substRepl c s t) (substKCo (Succ c) (shiftRepl j s) b)
substSubstKCo j c le s t b =
    toDescKCoInj (substKCo c s (substKCo j t b)) (substKCo j (substRepl c s t) (substKCo (Succ c) (shiftRepl j s) b)) $
        case toSubstKCo c s (substKCo j t b) of
            Refl -> case toSubstKCo j t b of
                Refl -> case toSubstKCo j (substRepl c s t) (substKCo (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstKCo (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescKCo b)

-- | 'substSubstK' for 'RCo'.
substSubstRCo :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: RCo) -> substRCo c s (substRCo j t b) :~: substRCo j (substRepl c s t) (substRCo (Succ c) (shiftRepl j s) b)
substSubstRCo j c le s t b =
    toDescRCoInj (substRCo c s (substRCo j t b)) (substRCo j (substRepl c s t) (substRCo (Succ c) (shiftRepl j s) b)) $
        case toSubstRCo c s (substRCo j t b) of
            Refl -> case toSubstRCo j t b of
                Refl -> case toSubstRCo j (substRepl c s t) (substRCo (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstRCo (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescRCo b)

-- | 'substSubstK' for 'RArg'.
substSubstRArg :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: RArg) -> substRArg c s (substRArg j t b) :~: substRArg j (substRepl c s t) (substRArg (Succ c) (shiftRepl j s) b)
substSubstRArg j c le s t b =
    toDescRArgInj (substRArg c s (substRArg j t b)) (substRArg j (substRepl c s t) (substRArg (Succ c) (shiftRepl j s) b)) $
        case toSubstRArg c s (substRArg j t b) of
            Refl -> case toSubstRArg j t b of
                Refl -> case toSubstRArg j (substRepl c s t) (substRArg (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstRArg (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescRArg b)

-- | 'substSubstRArg' for @List RArg@.
substSubstRArgs :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: List RArg) -> substRArgs c s (substRArgs j t b) :~: substRArgs j (substRepl c s t) (substRArgs (Succ c) (shiftRepl j s) b)
substSubstRArgs _ _ _ _ _ [] = Refl
substSubstRArgs j c le s t (x : xs) = case substSubstRArg j c le s t x of
    Refl -> case substSubstRArgs j c le s t xs of Refl -> Refl

-- | 'substSubstK' for 'SubMultCo'.
substSubstSubMultCo :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: SubMultCo) -> substSubMultCo c s (substSubMultCo j t b) :~: substSubMultCo j (substRepl c s t) (substSubMultCo (Succ c) (shiftRepl j s) b)
substSubstSubMultCo j c le s t b =
    toDescSubMultCoInj (substSubMultCo c s (substSubMultCo j t b)) (substSubMultCo j (substRepl c s t) (substSubMultCo (Succ c) (shiftRepl j s) b)) $
        case toSubstSubMultCo c s (substSubMultCo j t b) of
            Refl -> case toSubstSubMultCo j t b of
                Refl -> case toSubstSubMultCo j (substRepl c s t) (substSubMultCo (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstSubMultCo (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescSubMultCo b)

-- | 'substSubstK' for 'SizeOrdEv'.
substSubstSizeOrd :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: SizeOrdEv) -> substSizeOrd c s (substSizeOrd j t b) :~: substSizeOrd j (substRepl c s t) (substSizeOrd (Succ c) (shiftRepl j s) b)
substSubstSizeOrd j c le s t b =
    toDescSizeOrdInj (substSizeOrd c s (substSizeOrd j t b)) (substSizeOrd j (substRepl c s t) (substSizeOrd (Succ c) (shiftRepl j s) b)) $
        case toSubstSizeOrd c s (substSizeOrd j t b) of
            Refl -> case toSubstSizeOrd j t b of
                Refl -> case toSubstSizeOrd j (substRepl c s t) (substSizeOrd (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstSizeOrd (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescSizeOrd b)

-- | 'substSubstK' for 'SizeSubEv'.
substSubstSizeSub :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: SizeSubEv) -> substSizeSub c s (substSizeSub j t b) :~: substSizeSub j (substRepl c s t) (substSizeSub (Succ c) (shiftRepl j s) b)
substSubstSizeSub j c le s t b =
    toDescSizeSubInj (substSizeSub c s (substSizeSub j t b)) (substSizeSub j (substRepl c s t) (substSizeSub (Succ c) (shiftRepl j s) b)) $
        case toSubstSizeSub c s (substSizeSub j t b) of
            Refl -> case toSubstSizeSub j t b of
                Refl -> case toSubstSizeSub j (substRepl c s t) (substSizeSub (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstSizeSub (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescSizeSub b)

-- | 'substSubstK' for 'Expr'.
substSubstE :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: Expr) -> substE c s (substE j t b) :~: substE j (substRepl c s t) (substE (Succ c) (shiftRepl j s) b)
substSubstE j c le s t b =
    toDescEInj (substE c s (substE j t b)) (substE j (substRepl c s t) (substE (Succ c) (shiftRepl j s) b)) $
        case toSubstE c s (substE j t b) of
            Refl -> case toSubstE j t b of
                Refl -> case toSubstE j (substRepl c s t) (substE (Succ c) (shiftRepl j s) b) of
                    Refl -> case toSubstRepl c s t of
                        Refl -> case toSubstE (Succ c) (shiftRepl j s) b of
                            Refl -> case toShiftRepl j s of
                                Refl -> substSubst4 j c le (toDescRepl s) (toDescRepl t) (toDescE b)

-- | 'substSubstE' for @List Expr@.
substSubstEs :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: List Expr) -> substEs c s (substEs j t b) :~: substEs j (substRepl c s t) (substEs (Succ c) (shiftRepl j s) b)
substSubstEs _ _ _ _ _ [] = Refl
substSubstEs j c le s t (x : xs) = case substSubstE j c le s t x of
    Refl -> case substSubstEs j c le s t xs of Refl -> Refl

-- | 'substSubstK' for 'Repl'.
substSubstRepl :: foreach (j :: Nat) (c :: Nat) -> LE j c -> foreach (s :: Repl) (t :: Repl) (b :: Repl) -> substRepl c s (substRepl j t b) :~: substRepl j (substRepl c s t) (substRepl (Succ c) (shiftRepl j s) b)
substSubstRepl j c le s t (Repl a k e) = case substSubstTy j c le s t a of
    Refl -> case substSubstRArg j c le s t k of
        Refl -> case substSubstE j c le s t e of Refl -> Refl

-- | Shifting above index 0 commutes with 'castKindVar'.
shiftCastKindVar :: foreach (c :: Nat) (k :: Kind) (kco :: KCo) -> shiftTy (Succ c) (castKindVar k kco) :~: castKindVar (shiftKind c k) (shiftKCo c kco)
shiftCastKindVar _ KType _ = Refl
shiftCastKindVar _ (KUnboxed _) _ = Refl
shiftCastKindVar c (KTy _) kco = case shiftShiftKCo @Zero @c LEZero kco of Refl -> Refl
shiftCastKindVar c (KFun _ _ _) kco = case shiftShiftKCo @Zero @c LEZero kco of Refl -> Refl
shiftCastKindVar c (KCoFun _ _ _) kco = case shiftShiftKCo @Zero @c LEZero kco of Refl -> Refl

-- | Substituting above index 0 commutes with 'castKindVar'.
substCastKindVar :: foreach (c :: Nat) (s :: Repl) (k :: Kind) (kco :: KCo) -> substTy (Succ c) (shiftRepl Zero s) (castKindVar k kco) :~: castKindVar (substKind c s k) (substKCo c s kco)
substCastKindVar _ _ KType _ = Refl
substCastKindVar _ _ (KUnboxed _) _ = Refl
substCastKindVar c s (KTy _) kco = case shiftSubstKCo Zero c LEZero s kco of Refl -> Refl
substCastKindVar c s (KFun _ _ _) kco = case shiftSubstKCo Zero c LEZero s kco of Refl -> Refl
substCastKindVar c s (KCoFun _ _ _) kco = case shiftSubstKCo Zero c LEZero s kco of Refl -> Refl

-- | Shifting above index 0 commutes with @typeRepl (castKindVar k kco)@.
shiftCastKindVarRepl :: foreach (c :: Nat) (k :: Kind) (kco :: KCo) -> shiftRepl (Succ c) (typeRepl (castKindVar k kco)) :~: typeRepl (castKindVar (shiftKind c k) (shiftKCo c kco))
shiftCastKindVarRepl _ KType _ = Refl
shiftCastKindVarRepl _ (KUnboxed _) _ = Refl
shiftCastKindVarRepl c (KTy _) kco = case shiftShiftKCo @Zero @c LEZero kco of Refl -> Refl
shiftCastKindVarRepl c (KFun _ _ _) kco = case shiftShiftKCo @Zero @c LEZero kco of Refl -> Refl
shiftCastKindVarRepl c (KCoFun _ _ _) kco = case shiftShiftKCo @Zero @c LEZero kco of Refl -> Refl

-- | Substituting above index 0 commutes with @typeRepl (castKindVar k kco)@.
substCastKindVarRepl :: foreach (c :: Nat) (s :: Repl) (k :: Kind) (kco :: KCo) -> substRepl (Succ c) (shiftRepl Zero s) (typeRepl (castKindVar k kco)) :~: typeRepl (castKindVar (substKind c s k) (substKCo c s kco))
substCastKindVarRepl _ _ KType _ = Refl
substCastKindVarRepl _ _ (KUnboxed _) _ = Refl
substCastKindVarRepl c s (KTy _) kco = case shiftSubstKCo Zero c LEZero s kco of Refl -> Refl
substCastKindVarRepl c s (KFun _ _ _) kco = case shiftSubstKCo Zero c LEZero s kco of Refl -> Refl
substCastKindVarRepl c s (KCoFun _ _ _) kco = case shiftSubstKCo Zero c LEZero s kco of Refl -> Refl

-- | Shifting preserves 'isAtomSubMult'.
isAtomSubMultShift :: foreach (c :: Nat) (sc :: SubMultCo) -> isAtomSubMult (shiftSubMultCo c sc) :~: isAtomSubMult sc
isAtomSubMultShift _ (SMCoRefl _) = Refl
isAtomSubMultShift _ (SMCoOne _ _ _ _ _) = Refl
isAtomSubMultShift _ (SMCoArr _ _ _ _ _) = Refl
isAtomSubMultShift _ (SMCoAll _ _ _ _) = Refl
isAtomSubMultShift _ (SMCoPi _ _ _ _ _) = Refl
isAtomSubMultShift _ (SMCoTrans _ _) = Refl

-- | Substitution preserves 'isAtomSubMult'.
isAtomSubMultSubst :: foreach (c :: Nat) (s :: Repl) (sc :: SubMultCo) -> isAtomSubMult (substSubMultCo c s sc) :~: isAtomSubMult sc
isAtomSubMultSubst _ _ (SMCoRefl _) = Refl
isAtomSubMultSubst _ _ (SMCoOne _ _ _ _ _) = Refl
isAtomSubMultSubst _ _ (SMCoArr _ _ _ _ _) = Refl
isAtomSubMultSubst _ _ (SMCoAll _ _ _ _) = Refl
isAtomSubMultSubst _ _ (SMCoPi _ _ _ _ _) = Refl
isAtomSubMultSubst _ _ (SMCoTrans _ _) = Refl

-- | Shifting preserves 'isAtomSizeSub'.
isAtomSizeSubShift :: foreach (c :: Nat) (sc :: SizeSubEv) -> isAtomSizeSub (shiftSizeSub c sc) :~: isAtomSizeSub sc
isAtomSizeSubShift _ (SSubVar _) = Refl
isAtomSizeSubShift _ (SubCast _ _) = Refl
isAtomSizeSubShift _ (SubRefl _) = Refl
isAtomSizeSubShift _ (SubTrans _ _) = Refl
isAtomSizeSubShift _ (SubFun _ _ _ _ _) = Refl
isAtomSizeSubShift _ (SubDelay _ _ _ _ _ _ _) = Refl

-- | Substitution preserves atomic 'isAtomSizeSub' proofs.
isAtomSizeSubSubst :: foreach (c :: Nat) (s :: Repl) (sc :: SizeSubEv) -> isAtomSizeSub sc :~: True -> isAtomSizeSub (substSizeSub c s sc) :~: True
isAtomSizeSubSubst _ _ (SubFun _ _ _ _ _) Refl = Refl
isAtomSizeSubSubst _ _ (SubDelay _ _ _ _ _ _ _) Refl = Refl
