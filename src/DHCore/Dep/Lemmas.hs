{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Equational lemmas about the shift and substitution functions of
"DHCore.Dep.Syntax", for types, coercions and expressions and their lists.
The three sorts are mutually recursive, because a type can contain an
expression ('TTm'). The lemmas have the statements of "DHCore.Lemmas",
with replacements ('Repl') for the substituted variable. See Note
[Variable lemmas by comparison] in "DHCore.Arith".

scripts/gen-dep.hs lemmas generates this module from a table of the
constructors.
-}
module DHCore.Dep.Lemmas (
    substShiftK (..),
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
    shiftShiftK (..),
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
    shiftSubstK (..),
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
    shiftInstK (..),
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
    substSubstK (..),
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
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A substitution at a fresh variable cancels a shift.
substShiftK ::
    foreach (c :: Nat) (s :: Repl) (t :: Kind) -> substKind c s (shiftKind c t) :~: t
substShiftK _ _ KType = Refl
substShiftK _ _ (KUnboxed _) = Refl
substShiftK c s (KTy a0) = case substShiftTy c s a0 of
    Refl -> Refl
substShiftK c s (KFun a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftK c s a1 of
        Refl -> case substShiftK (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl

-- | 'substShiftTy' for Ty.
substShiftTy :: foreach (c :: Nat) (s :: Repl) (t :: Ty) -> substTy c s (shiftTy c t) :~: t
substShiftTy c _ (TVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftTy _ _ TMatchability = Refl
substShiftTy c s (THidden a0) = case substShiftE c s a0 of
    Refl -> Refl
substShiftTy c s (TArr a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftTy c s a2 of
            Refl -> Refl
substShiftTy c s (TAll a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftK c s a1 of
        Refl -> case substShiftTy (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftTy c s (TExists _ a1 a2) = case substShiftK c s a1 of
    Refl -> case substShiftTy (Succ c) (shiftRepl Zero s) a2 of
        Refl -> Refl
substShiftTy c s (TPi _ a1 a2) = case substShiftTy c s a1 of
    Refl -> case substShiftTy (Succ c) (shiftRepl Zero s) a2 of
        Refl -> Refl
substShiftTy c s (TCoArr a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftTy (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftTy c s (TCoArrR a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftTy (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftTy _ _ (TCon _) = Refl
substShiftTy c s (TFam _ a1) = case substShiftTys c s a1 of
    Refl -> Refl
substShiftTy _ _ (TPrim _) = Refl
substShiftTy c s (TApp a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl
substShiftTy c s (TCast a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftRCo c s a1 of
        Refl -> Refl
substShiftTy c s (TCo a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftTy c s (TPro _ _ a2 a3) = case substShiftTys c s a2 of
    Refl -> case substShiftTys c s a3 of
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
substShiftCo c s (CoFamily _ _ a2 a3) = case substShiftTys c s a2 of
    Refl -> case substShiftTys c s a3 of
        Refl -> Refl
substShiftCo c s (CoFamilyCong _ a1) = case substShiftCos c s a1 of
    Refl -> Refl
substShiftCo c s (CoApp a0 a1) = case substShiftCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftCo c s (CoAppL a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoAppR a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoPro _ _ a2 a3) = case substShiftTys c s a2 of
    Refl -> case substShiftCos c s a3 of
        Refl -> Refl
substShiftCo c s (CoStep a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> Refl
substShiftCo c s (CoNth _ a1) = case substShiftCo c s a1 of
    Refl -> Refl
substShiftCo c s (CoField _ _ a2 a3 a4 a5) = case substShiftTys c s a2 of
    Refl -> case substShiftRArgs c s a3 of
        Refl -> case substShiftEs c s a4 of
            Refl -> case substShiftCo c s a5 of
                Refl -> Refl
substShiftCo c s (CoCall a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftCos c s a1 of
        Refl -> Refl
substShiftCo c s (CoCase a0 a1 a2) = case substShiftCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> case substShiftCos c s a2 of
            Refl -> Refl
substShiftCo c s (CoCaseR a0 a1 a2 a3 a4 a5) = case substShiftCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> case substShiftCo c s a2 of
            Refl -> case substShiftCo c s a3 of
                Refl -> case substShiftCo c s a4 of
                    Refl -> case substShiftCos c s a5 of
                        Refl -> Refl
substShiftCo c s (CoFieldR _ _ a2 a3 a4 a5) = case substShiftTys c s a2 of
    Refl -> case substShiftRArgs c s a3 of
        Refl -> case substShiftEs c s a4 of
            Refl -> case substShiftRCo c s a5 of
                Refl -> Refl
substShiftCo c s (CoCoArrL a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoCoArrR a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoAllDom a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoArr a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> case substShiftCo c s a2 of
            Refl -> Refl
substShiftCo c s (CoAllIndexDom a0 a1 a2 a3) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftCo c s a2 of
            Refl -> case substShiftTy c s a3 of
                Refl -> Refl
substShiftCo c s (CoAllFunFlag a0 a1 a2 a3 a4) = case substShiftTy c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> case substShiftK c s a2 of
            Refl -> case substShiftK (Succ c) (shiftRepl Zero s) a3 of
                Refl -> case substShiftTy c s a4 of
                    Refl -> Refl
substShiftCo c s (CoAllFunBody a0 a1 a2 a3 a4) = case substShiftTy c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> case substShiftK c s a2 of
            Refl -> case substShiftK (Succ c) (shiftRepl Zero s) a3 of
                Refl -> case substShiftTy (Succ c) (shiftRepl Zero s) a4 of
                    Refl -> Refl
substShiftCo c s (CoAll a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftK c s a1 of
        Refl -> case substShiftCo (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftCo c s (CoExists _ a1) = case substShiftCo c s a1 of
    Refl -> Refl
substShiftCo c s (CoPi _ _ a2 a3) = case substShiftTy c s a2 of
    Refl -> case substShiftCo (Succ c) (shiftRepl Zero s) a3 of
        Refl -> Refl
substShiftCo c s (CoPiD _ _ a2 a3) = case substShiftCo c s a2 of
    Refl -> case substShiftCo (Succ c) (shiftRepl Zero s) a3 of
        Refl -> Refl
substShiftCo c s (CoPiDom a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoDom a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoCod a0) = case substShiftCo c s a0 of
    Refl -> Refl
substShiftCo c s (CoInst a0 a1) = case substShiftCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftCo c s (CoInstR a0 a1) = case substShiftCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftCo c s (CoCoInst a0 a1 a2) = case substShiftCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> case substShiftCo c s a2 of
            Refl -> Refl
substShiftCo c s (CoGRefl a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftCo c s (CoGReflFun a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftRCo c s a1 of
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
substShiftRCo c _ (RCoVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftRCo c s (RCoRefl a0) = case substShiftTy c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoReplay a0 a1 a2 a3) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> case substShiftE c s a3 of
                Refl -> Refl
substShiftRCo c s (RCoPackPush a0 a1 a2 a3) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> case substShiftRCo c s a3 of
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
substShiftRCo c s (RCoArr a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftRCo c s a1 of
        Refl -> case substShiftRCo c s a2 of
            Refl -> Refl
substShiftRCo c s (RCoAll a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftK c s a1 of
        Refl -> case substShiftRCo (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftRCo c s (RCoExists _ a1) = case substShiftRCo c s a1 of
    Refl -> Refl
substShiftRCo c s (RCoPi _ _ a2 a3) = case substShiftTy c s a2 of
    Refl -> case substShiftRCo (Succ c) (shiftRepl Zero s) a3 of
        Refl -> Refl
substShiftRCo c s (RCoPiD _ _ a2 a3) = case substShiftCo c s a2 of
    Refl -> case substShiftRCo (Succ c) (shiftRepl Zero s) a3 of
        Refl -> Refl
substShiftRCo c s (RCoCon _ a1) = case substShiftRArgs c s a1 of
    Refl -> Refl
substShiftRCo c s (RCoApp a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoDom a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoCod a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoInst a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoInstK a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoInstArr a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoFunDom a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoFunInst a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoPiDom a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoInstR a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoCoInst a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoRCoArrL a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoRCoArrR a0) = case substShiftRCo c s a0 of
    Refl -> Refl
substShiftRCo c s (RCoRCoInst a0 a1) = case substShiftRCo c s a0 of
    Refl -> case substShiftRCo c s a1 of
        Refl -> Refl
substShiftRCo c s (RCoField _ _ a2 a3 a4 a5) = case substShiftTys c s a2 of
    Refl -> case substShiftRArgs c s a3 of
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
substShiftE _ _ (EMatch _) = Refl
substShiftE c s (ELam a0 a1) = case substShiftTy c s a0 of
    Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a1 of
        Refl -> Refl
substShiftE c s (ELamR _ a1 a2) = case substShiftTy c s a1 of
    Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a2 of
        Refl -> Refl
substShiftE c s (EApp a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> Refl
substShiftE c s (ETLam a0 a1) = case substShiftK c s a0 of
    Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a1 of
        Refl -> Refl
substShiftE c s (ETApp a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> Refl
substShiftE c s (ECoLam a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftE c s (ECoLamR a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a2 of
            Refl -> Refl
substShiftE c s (EPack a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> Refl
substShiftE c s (EUnpack a0 a1 a2 a3) = case substShiftTy c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> case substShiftTy c s a2 of
            Refl -> case substShiftE (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) a3 of
                Refl -> Refl
substShiftE c s (EObservedCase a0 a1 a2 a3 a4) = case substShiftTy c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> case substShiftTy c s a3 of
                Refl -> case substShiftEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) a4 of
                    Refl -> Refl
substShiftE c s (EObservedField a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> Refl
substShiftE c s (EPrivateField a0 a1 a2) = case substShiftTy c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> Refl
substShiftE c s (EUnpackNested a0 a1 a2 a3) = case substShiftTy c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> case substShiftTy c s a2 of
            Refl -> case substShiftEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) a3 of
                Refl -> Refl
substShiftE c s (EUnpackCase a0 a1 a2 a3) = case substShiftTy c s a0 of
    Refl -> case substShiftE c s a1 of
        Refl -> case substShiftTy c s a2 of
            Refl -> case substShiftEs (Succ c) (shiftRepl Zero s) a3 of
                Refl -> Refl
substShiftE c s (EUnpackPack a0 a1 a2 a3) = case substShiftTy c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> case substShiftE (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) a3 of
                Refl -> Refl
substShiftE c s (ECoApp a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftE c s (ECoAppR a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftRCo c s a1 of
        Refl -> Refl
substShiftE c s (ECast a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftCo c s a1 of
        Refl -> Refl
substShiftE c s (ECastR a0 a1) = case substShiftE c s a0 of
    Refl -> case substShiftRCo c s a1 of
        Refl -> Refl
substShiftE c s (ECon _ _ a2 _ a4 a5 a6) = case substShiftTys c s a2 of
    Refl -> case substShiftTys c s a4 of
        Refl -> case substShiftRArgs c s a5 of
            Refl -> case substShiftEs c s a6 of
                Refl -> Refl
substShiftE c s (ECaseLit a0 a1 _ a3 a4) = case substShiftE c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftEs (Succ c) (shiftRepl Zero s) a3 of
            Refl -> case substShiftE (Succ c) (shiftRepl Zero s) a4 of
                Refl -> Refl
substShiftE c s (ECase a0 a1 a2) = case substShiftE c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftEs c s a2 of
            Refl -> Refl
substShiftE c s (ECaseMatch a0 a1 a2 a3) = case substShiftE c s a0 of
    Refl -> case substShiftTy c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> case substShiftE c s a3 of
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
substShiftE _ _ (ELit _) = Refl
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
    Refl -> case substShiftRArg c s a1 of
        Refl -> case substShiftE c s a2 of
            Refl -> Refl

-- | Two shifts commute: for @i <= c@.
shiftShiftK ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: Kind) ->
    shiftKind (Succ c) (shiftKind i t) :~: shiftKind i (shiftKind c t)
shiftShiftK _ KType = Refl
shiftShiftK _ (KUnboxed _) = Refl
shiftShiftK le (KTy a0) = case shiftShiftTy le a0 of
    Refl -> Refl
shiftShiftK le (KFun a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftK le a1 of
        Refl -> case shiftShiftK (LESucc le) a2 of
            Refl -> Refl

-- | 'shiftShiftTy' for Ty.
shiftShiftTy ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: Ty) ->
    shiftTy (Succ c) (shiftTy i t) :~: shiftTy i (shiftTy c t)
shiftShiftTy le (TVar x) = case shiftVarShiftVarE le x of
    Refl -> Refl
shiftShiftTy _ TMatchability = Refl
shiftShiftTy le (THidden a0) = case shiftShiftE le a0 of
    Refl -> Refl
shiftShiftTy le (TArr a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftTy le a2 of
            Refl -> Refl
shiftShiftTy le (TAll a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftK le a1 of
        Refl -> case shiftShiftTy (LESucc le) a2 of
            Refl -> Refl
shiftShiftTy le (TExists _ a1 a2) = case shiftShiftK le a1 of
    Refl -> case shiftShiftTy (LESucc le) a2 of
        Refl -> Refl
shiftShiftTy le (TPi _ a1 a2) = case shiftShiftTy le a1 of
    Refl -> case shiftShiftTy (LESucc le) a2 of
        Refl -> Refl
shiftShiftTy le (TCoArr a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftTy (LESucc le) a2 of
            Refl -> Refl
shiftShiftTy le (TCoArrR a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftTy (LESucc le) a2 of
            Refl -> Refl
shiftShiftTy _ (TCon _) = Refl
shiftShiftTy le (TFam _ a1) = case shiftShiftTys le a1 of
    Refl -> Refl
shiftShiftTy _ (TPrim _) = Refl
shiftShiftTy le (TApp a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl
shiftShiftTy le (TCast a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> Refl
shiftShiftTy le (TCo a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftTy le (TPro _ _ a2 a3) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftTys le a3 of
        Refl -> Refl
shiftShiftTy le (TTm a0) = case shiftShiftE le a0 of
    Refl -> Refl

-- | 'shiftShiftTy' for List Ty.
shiftShiftTys ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: List Ty) ->
    shiftTys (Succ c) (shiftTys i t) :~: shiftTys i (shiftTys c t)
shiftShiftTys _ [] = Refl
shiftShiftTys le (x : xs) = case shiftShiftTy le x of
    Refl -> case shiftShiftTys le xs of
        Refl -> Refl

-- | 'shiftShiftTy' for Co.
shiftShiftCo ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: Co) ->
    shiftCo (Succ c) (shiftCo i t) :~: shiftCo i (shiftCo c t)
shiftShiftCo le (CoVar x) = case shiftVarShiftVarE le x of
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
shiftShiftCo le (CoFamily _ _ a2 a3) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftTys le a3 of
        Refl -> Refl
shiftShiftCo le (CoFamilyCong _ a1) = case shiftShiftCos le a1 of
    Refl -> Refl
shiftShiftCo le (CoApp a0 a1) = case shiftShiftCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftCo le (CoAppL a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoAppR a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoPro _ _ a2 a3) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftCos le a3 of
        Refl -> Refl
shiftShiftCo le (CoStep a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> Refl
shiftShiftCo le (CoNth _ a1) = case shiftShiftCo le a1 of
    Refl -> Refl
shiftShiftCo le (CoField _ _ a2 a3 a4 a5) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftRArgs le a3 of
        Refl -> case shiftShiftEs le a4 of
            Refl -> case shiftShiftCo le a5 of
                Refl -> Refl
shiftShiftCo le (CoCall a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftCos le a1 of
        Refl -> Refl
shiftShiftCo le (CoCase a0 a1 a2) = case shiftShiftCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> case shiftShiftCos le a2 of
            Refl -> Refl
shiftShiftCo le (CoCaseR a0 a1 a2 a3 a4 a5) = case shiftShiftCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> case shiftShiftCo le a2 of
            Refl -> case shiftShiftCo le a3 of
                Refl -> case shiftShiftCo le a4 of
                    Refl -> case shiftShiftCos le a5 of
                        Refl -> Refl
shiftShiftCo le (CoFieldR _ _ a2 a3 a4 a5) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftRArgs le a3 of
        Refl -> case shiftShiftEs le a4 of
            Refl -> case shiftShiftRCo le a5 of
                Refl -> Refl
shiftShiftCo le (CoCoArrL a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoCoArrR a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoAllDom a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoArr a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> case shiftShiftCo le a2 of
            Refl -> Refl
shiftShiftCo le (CoAllIndexDom a0 a1 a2 a3) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftCo le a2 of
            Refl -> case shiftShiftTy le a3 of
                Refl -> Refl
shiftShiftCo le (CoAllFunFlag a0 a1 a2 a3 a4) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> case shiftShiftK le a2 of
            Refl -> case shiftShiftK (LESucc le) a3 of
                Refl -> case shiftShiftTy le a4 of
                    Refl -> Refl
shiftShiftCo le (CoAllFunBody a0 a1 a2 a3 a4) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> case shiftShiftK le a2 of
            Refl -> case shiftShiftK (LESucc le) a3 of
                Refl -> case shiftShiftTy (LESucc le) a4 of
                    Refl -> Refl
shiftShiftCo le (CoAll a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftK le a1 of
        Refl -> case shiftShiftCo (LESucc le) a2 of
            Refl -> Refl
shiftShiftCo le (CoExists _ a1) = case shiftShiftCo le a1 of
    Refl -> Refl
shiftShiftCo le (CoPi _ _ a2 a3) = case shiftShiftTy le a2 of
    Refl -> case shiftShiftCo (LESucc le) a3 of
        Refl -> Refl
shiftShiftCo le (CoPiD _ _ a2 a3) = case shiftShiftCo le a2 of
    Refl -> case shiftShiftCo (LESucc le) a3 of
        Refl -> Refl
shiftShiftCo le (CoPiDom a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoDom a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoCod a0) = case shiftShiftCo le a0 of
    Refl -> Refl
shiftShiftCo le (CoInst a0 a1) = case shiftShiftCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftCo le (CoInstR a0 a1) = case shiftShiftCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftCo le (CoCoInst a0 a1 a2) = case shiftShiftCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> case shiftShiftCo le a2 of
            Refl -> Refl
shiftShiftCo le (CoGRefl a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftCo le (CoGReflFun a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> Refl

-- | 'shiftShiftTy' for List Co.
shiftShiftCos ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: List Co) ->
    shiftCos (Succ c) (shiftCos i t) :~: shiftCos i (shiftCos c t)
shiftShiftCos _ [] = Refl
shiftShiftCos le (x : xs) = case shiftShiftCo le x of
    Refl -> case shiftShiftCos le xs of
        Refl -> Refl

-- | 'shiftShiftTy' for RCo.
shiftShiftRCo ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: RCo) ->
    shiftRCo (Succ c) (shiftRCo i t) :~: shiftRCo i (shiftRCo c t)
shiftShiftRCo le (RCoVar x) = case shiftVarShiftVarE le x of
    Refl -> Refl
shiftShiftRCo le (RCoRefl a0) = case shiftShiftTy le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoReplay a0 a1 a2 a3) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> case shiftShiftE le a3 of
                Refl -> Refl
shiftShiftRCo le (RCoPackPush a0 a1 a2 a3) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> case shiftShiftRCo le a3 of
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
shiftShiftRCo le (RCoArr a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> case shiftShiftRCo le a2 of
            Refl -> Refl
shiftShiftRCo le (RCoAll a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftK le a1 of
        Refl -> case shiftShiftRCo (LESucc le) a2 of
            Refl -> Refl
shiftShiftRCo le (RCoExists _ a1) = case shiftShiftRCo le a1 of
    Refl -> Refl
shiftShiftRCo le (RCoPi _ _ a2 a3) = case shiftShiftTy le a2 of
    Refl -> case shiftShiftRCo (LESucc le) a3 of
        Refl -> Refl
shiftShiftRCo le (RCoPiD _ _ a2 a3) = case shiftShiftCo le a2 of
    Refl -> case shiftShiftRCo (LESucc le) a3 of
        Refl -> Refl
shiftShiftRCo le (RCoCon _ a1) = case shiftShiftRArgs le a1 of
    Refl -> Refl
shiftShiftRCo le (RCoApp a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoDom a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoCod a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoInst a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoInstK a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoInstArr a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoFunDom a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoFunInst a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoPiDom a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoInstR a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoCoInst a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoRCoArrL a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoRCoArrR a0) = case shiftShiftRCo le a0 of
    Refl -> Refl
shiftShiftRCo le (RCoRCoInst a0 a1) = case shiftShiftRCo le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> Refl
shiftShiftRCo le (RCoField _ _ a2 a3 a4 a5) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftRArgs le a3 of
        Refl -> case shiftShiftEs le a4 of
            Refl -> case shiftShiftRCo le a5 of
                Refl -> Refl

-- | 'shiftShiftTy' for RArg.
shiftShiftRArg ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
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
    LE i c ->
    foreach (t :: List RArg) ->
    shiftRArgs (Succ c) (shiftRArgs i t) :~: shiftRArgs i (shiftRArgs c t)
shiftShiftRArgs _ [] = Refl
shiftShiftRArgs le (x : xs) = case shiftShiftRArg le x of
    Refl -> case shiftShiftRArgs le xs of
        Refl -> Refl

-- | 'shiftShiftTy' for Expr.
shiftShiftE ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: Expr) ->
    shiftE (Succ c) (shiftE i t) :~: shiftE i (shiftE c t)
shiftShiftE le (EVar x) = case shiftVarShiftVarE le x of
    Refl -> Refl
shiftShiftE _ (EMatch _) = Refl
shiftShiftE le (ELam a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE (LESucc le) a1 of
        Refl -> Refl
shiftShiftE le (ELamR _ a1 a2) = case shiftShiftTy le a1 of
    Refl -> case shiftShiftE (LESucc le) a2 of
        Refl -> Refl
shiftShiftE le (EApp a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> Refl
shiftShiftE le (ETLam a0 a1) = case shiftShiftK le a0 of
    Refl -> case shiftShiftE (LESucc le) a1 of
        Refl -> Refl
shiftShiftE le (ETApp a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> Refl
shiftShiftE le (ECoLam a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftE (LESucc le) a2 of
            Refl -> Refl
shiftShiftE le (ECoLamR a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftE (LESucc le) a2 of
            Refl -> Refl
shiftShiftE le (EPack a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> Refl
shiftShiftE le (EUnpack a0 a1 a2 a3) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftTy le a2 of
            Refl -> case shiftShiftE (LESucc (LESucc le)) a3 of
                Refl -> Refl
shiftShiftE le (EObservedCase a0 a1 a2 a3 a4) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> case shiftShiftTy le a3 of
                Refl -> case shiftShiftEs (LESucc (LESucc le)) a4 of
                    Refl -> Refl
shiftShiftE le (EObservedField a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> Refl
shiftShiftE le (EPrivateField a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> Refl
shiftShiftE le (EUnpackNested a0 a1 a2 a3) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftTy le a2 of
            Refl -> case shiftShiftEs (LESucc (LESucc le)) a3 of
                Refl -> Refl
shiftShiftE le (EUnpackCase a0 a1 a2 a3) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftTy le a2 of
            Refl -> case shiftShiftEs (LESucc le) a3 of
                Refl -> Refl
shiftShiftE le (EUnpackPack a0 a1 a2 a3) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> case shiftShiftE (LESucc (LESucc le)) a3 of
                Refl -> Refl
shiftShiftE le (ECoApp a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftE le (ECoAppR a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> Refl
shiftShiftE le (ECast a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl
shiftShiftE le (ECastR a0 a1) = case shiftShiftE le a0 of
    Refl -> case shiftShiftRCo le a1 of
        Refl -> Refl
shiftShiftE le (ECon _ _ a2 _ a4 a5 a6) = case shiftShiftTys le a2 of
    Refl -> case shiftShiftTys le a4 of
        Refl -> case shiftShiftRArgs le a5 of
            Refl -> case shiftShiftEs le a6 of
                Refl -> Refl
shiftShiftE le (ECaseLit a0 a1 _ a3 a4) = case shiftShiftE le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftEs (LESucc le) a3 of
            Refl -> case shiftShiftE (LESucc le) a4 of
                Refl -> Refl
shiftShiftE le (ECase a0 a1 a2) = case shiftShiftE le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftEs le a2 of
            Refl -> Refl
shiftShiftE le (ECaseMatch a0 a1 a2 a3) = case shiftShiftE le a0 of
    Refl -> case shiftShiftTy le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> case shiftShiftE le a3 of
                Refl -> Refl
shiftShiftE le (ECaseR a0 a1 a2 a3 a4) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftCo le a2 of
            Refl -> case shiftShiftTy le a3 of
                Refl -> case shiftShiftEs le a4 of
                    Refl -> Refl
shiftShiftE le (ELet a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE le a1 of
        Refl -> case shiftShiftE (LESucc le) a2 of
            Refl -> Refl
shiftShiftE le (EFix a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftE (LESucc le) a1 of
        Refl -> Refl
shiftShiftE _ (ELit _) = Refl
shiftShiftE le (ETy a0) = case shiftShiftTy le a0 of
    Refl -> Refl
shiftShiftE le (EAbsurd a0 a1) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftCo le a1 of
        Refl -> Refl

-- | 'shiftShiftTy' for List Expr.
shiftShiftEs ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: List Expr) ->
    shiftEs (Succ c) (shiftEs i t) :~: shiftEs i (shiftEs c t)
shiftShiftEs _ [] = Refl
shiftShiftEs le (x : xs) = case shiftShiftE le x of
    Refl -> case shiftShiftEs le xs of
        Refl -> Refl

-- | 'shiftShiftTy' for each replacement.
shiftShiftRepl ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: Repl) ->
    shiftRepl (Succ c) (shiftRepl i t) :~: shiftRepl i (shiftRepl c t)
shiftShiftRepl le (Repl a0 a1 a2) = case shiftShiftTy le a0 of
    Refl -> case shiftShiftRArg le a1 of
        Refl -> case shiftShiftE le a2 of
            Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubstK ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: Kind) ->
    substKind (Succ c) (shiftRepl i s) (shiftKind i t) :~: shiftKind i (substKind c s t)
shiftSubstK _ _ _ _ KType = Refl
shiftSubstK _ _ _ _ (KUnboxed _) = Refl
shiftSubstK i c le s (KTy a0) = case shiftSubstTy i c le s a0 of
    Refl -> Refl
shiftSubstK i c le s (KFun a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstK i c le s a1 of
            Refl -> case shiftSubstK (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl

-- | 'shiftSubstTy' for Ty.
shiftSubstTy ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: Ty) ->
    substTy (Succ c) (shiftRepl i s) (shiftTy i t) :~: shiftTy i (substTy c s t)
shiftSubstTy i c le s (TVar x) = shiftSubstVarTy x i c le s (tri x c) (dich i x)
shiftSubstTy _ _ _ _ TMatchability = Refl
shiftSubstTy i c le s (THidden a0) = case shiftSubstE i c le s a0 of
    Refl -> Refl
shiftSubstTy i c le s (TArr a0 a1 a2) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstTy i c le s a2 of
            Refl -> Refl
shiftSubstTy i c le s (TAll a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstK i c le s a1 of
            Refl -> case shiftSubstTy (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstTy i c le s (TExists _ a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstK i c le s a1 of
        Refl -> case shiftSubstTy (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
            Refl -> Refl
shiftSubstTy i c le s (TPi _ a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstTy (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
            Refl -> Refl
shiftSubstTy i c le s (TCoArr a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstTy i c le s a1 of
            Refl -> case shiftSubstTy (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstTy i c le s (TCoArrR a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstTy i c le s a1 of
            Refl -> case shiftSubstTy (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstTy _ _ _ _ (TCon _) = Refl
shiftSubstTy i c le s (TFam _ a1) = case shiftSubstTys i c le s a1 of
    Refl -> Refl
shiftSubstTy _ _ _ _ (TPrim _) = Refl
shiftSubstTy i c le s (TApp a0 a1) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl
shiftSubstTy i c le s (TCast a0 a1) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> Refl
shiftSubstTy i c le s (TCo a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstTy i c le s (TPro _ _ a2 a3) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstTys i c le s a3 of
        Refl -> Refl
shiftSubstTy i c le s (TTm a0) = case shiftSubstE i c le s a0 of
    Refl -> Refl

-- | 'shiftSubstTy' for List Ty.
shiftSubstTys ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: List Ty) ->
    substTys (Succ c) (shiftRepl i s) (shiftTys i t) :~: shiftTys i (substTys c s t)
shiftSubstTys _ _ _ _ [] = Refl
shiftSubstTys i c le s (x : xs) = case shiftSubstTy i c le s x of
    Refl -> case shiftSubstTys i c le s xs of
        Refl -> Refl

-- | 'shiftSubstTy' for Co.
shiftSubstCo ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: Co) ->
    substCo (Succ c) (shiftRepl i s) (shiftCo i t) :~: shiftCo i (substCo c s t)
shiftSubstCo i c le s (CoVar x) = shiftSubstVarCo x i c le s (tri x c) (dich i x)
shiftSubstCo i c le s (CoRefl a0) = case shiftSubstTy i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoSym a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoTrans a0 a1) = case shiftSubstCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoCon _ a1) = case shiftSubstCos i c le s a1 of
    Refl -> Refl
shiftSubstCo i c le s (CoFamily _ _ a2 a3) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstTys i c le s a3 of
        Refl -> Refl
shiftSubstCo i c le s (CoFamilyCong _ a1) = case shiftSubstCos i c le s a1 of
    Refl -> Refl
shiftSubstCo i c le s (CoApp a0 a1) = case shiftSubstCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoAppL a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoAppR a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoPro _ _ a2 a3) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstCos i c le s a3 of
        Refl -> Refl
shiftSubstCo i c le s (CoStep a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoNth _ a1) = case shiftSubstCo i c le s a1 of
    Refl -> Refl
shiftSubstCo i c le s (CoField _ _ a2 a3 a4 a5) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstRArgs i c le s a3 of
        Refl -> case shiftSubstEs i c le s a4 of
            Refl -> case shiftSubstCo i c le s a5 of
                Refl -> Refl
shiftSubstCo i c le s (CoCall a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstCos i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoCase a0 a1 a2) = case shiftSubstCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> case shiftSubstCos i c le s a2 of
            Refl -> Refl
shiftSubstCo i c le s (CoCaseR a0 a1 a2 a3 a4 a5) = case shiftSubstCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> case shiftSubstCo i c le s a2 of
            Refl -> case shiftSubstCo i c le s a3 of
                Refl -> case shiftSubstCo i c le s a4 of
                    Refl -> case shiftSubstCos i c le s a5 of
                        Refl -> Refl
shiftSubstCo i c le s (CoFieldR _ _ a2 a3 a4 a5) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstRArgs i c le s a3 of
        Refl -> case shiftSubstEs i c le s a4 of
            Refl -> case shiftSubstRCo i c le s a5 of
                Refl -> Refl
shiftSubstCo i c le s (CoCoArrL a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoCoArrR a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoAllDom a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoArr a0 a1 a2) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> case shiftSubstCo i c le s a2 of
            Refl -> Refl
shiftSubstCo i c le s (CoAllIndexDom a0 a1 a2 a3) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstCo i c le s a2 of
            Refl -> case shiftSubstTy i c le s a3 of
                Refl -> Refl
shiftSubstCo i c le s (CoAllFunFlag a0 a1 a2 a3 a4) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstCo i c le s a1 of
            Refl -> case shiftSubstK i c le s a2 of
                Refl -> case shiftSubstK (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a3 of
                    Refl -> case shiftSubstTy i c le s a4 of
                        Refl -> Refl
shiftSubstCo i c le s (CoAllFunBody a0 a1 a2 a3 a4) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstCo i c le s a1 of
            Refl -> case shiftSubstK i c le s a2 of
                Refl -> case shiftSubstK (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a3 of
                    Refl -> case shiftSubstTy (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a4 of
                        Refl -> Refl
shiftSubstCo i c le s (CoAll a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstK i c le s a1 of
            Refl -> case shiftSubstCo (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstCo i c le s (CoExists _ a1) = case shiftSubstCo i c le s a1 of
    Refl -> Refl
shiftSubstCo i c le s (CoPi _ _ a2 a3) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a2 of
        Refl -> case shiftSubstCo (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a3 of
            Refl -> Refl
shiftSubstCo i c le s (CoPiD _ _ a2 a3) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstCo i c le s a2 of
        Refl -> case shiftSubstCo (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a3 of
            Refl -> Refl
shiftSubstCo i c le s (CoPiDom a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoDom a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoCod a0) = case shiftSubstCo i c le s a0 of
    Refl -> Refl
shiftSubstCo i c le s (CoInst a0 a1) = case shiftSubstCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoInstR a0 a1) = case shiftSubstCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoCoInst a0 a1 a2) = case shiftSubstCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> case shiftSubstCo i c le s a2 of
            Refl -> Refl
shiftSubstCo i c le s (CoGRefl a0 a1) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstCo i c le s (CoGReflFun a0 a1) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> Refl

-- | 'shiftSubstTy' for List Co.
shiftSubstCos ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: List Co) ->
    substCos (Succ c) (shiftRepl i s) (shiftCos i t) :~: shiftCos i (substCos c s t)
shiftSubstCos _ _ _ _ [] = Refl
shiftSubstCos i c le s (x : xs) = case shiftSubstCo i c le s x of
    Refl -> case shiftSubstCos i c le s xs of
        Refl -> Refl

-- | 'shiftSubstTy' for RCo.
shiftSubstRCo ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: RCo) ->
    substRCo (Succ c) (shiftRepl i s) (shiftRCo i t) :~: shiftRCo i (substRCo c s t)
shiftSubstRCo i c le s (RCoVar x) = shiftSubstVarRCo x i c le s (tri x c) (dich i x)
shiftSubstRCo i c le s (RCoRefl a0) = case shiftSubstTy i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoReplay a0 a1 a2 a3) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstE i c le s a2 of
            Refl -> case shiftSubstE i c le s a3 of
                Refl -> Refl
shiftSubstRCo i c le s (RCoPackPush a0 a1 a2 a3) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstE i c le s a2 of
            Refl -> case shiftSubstRCo i c le s a3 of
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
shiftSubstRCo i c le s (RCoArr a0 a1 a2) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> case shiftSubstRCo i c le s a2 of
            Refl -> Refl
shiftSubstRCo i c le s (RCoAll a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstK i c le s a1 of
            Refl -> case shiftSubstRCo (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstRCo i c le s (RCoExists _ a1) = case shiftSubstRCo i c le s a1 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoPi _ _ a2 a3) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a2 of
        Refl -> case shiftSubstRCo (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a3 of
            Refl -> Refl
shiftSubstRCo i c le s (RCoPiD _ _ a2 a3) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstCo i c le s a2 of
        Refl -> case shiftSubstRCo (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a3 of
            Refl -> Refl
shiftSubstRCo i c le s (RCoCon _ a1) = case shiftSubstRArgs i c le s a1 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoApp a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoDom a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoCod a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoInst a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoInstK a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoInstArr a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoFunDom a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoFunInst a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoPiDom a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoInstR a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoCoInst a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoRCoArrL a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoRCoArrR a0) = case shiftSubstRCo i c le s a0 of
    Refl -> Refl
shiftSubstRCo i c le s (RCoRCoInst a0 a1) = case shiftSubstRCo i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> Refl
shiftSubstRCo i c le s (RCoField _ _ a2 a3 a4 a5) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstRArgs i c le s a3 of
        Refl -> case shiftSubstEs i c le s a4 of
            Refl -> case shiftSubstRCo i c le s a5 of
                Refl -> Refl

-- | 'shiftSubstTy' for RArg.
shiftSubstRArg ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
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
    LE i c ->
    foreach (s :: Repl) (t :: List RArg) ->
    substRArgs (Succ c) (shiftRepl i s) (shiftRArgs i t) :~: shiftRArgs i (substRArgs c s t)
shiftSubstRArgs _ _ _ _ [] = Refl
shiftSubstRArgs i c le s (x : xs) = case shiftSubstRArg i c le s x of
    Refl -> case shiftSubstRArgs i c le s xs of
        Refl -> Refl

-- | 'shiftSubstTy' for Expr.
shiftSubstE ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: Expr) ->
    substE (Succ c) (shiftRepl i s) (shiftE i t) :~: shiftE i (substE c s t)
shiftSubstE i c le s (EVar x) = shiftSubstVarE x i c le s (tri x c) (dich i x)
shiftSubstE _ _ _ _ (EMatch _) = Refl
shiftSubstE i c le s (ELam a0 a1) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstE (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a1 of
            Refl -> Refl
shiftSubstE i c le s (ELamR _ a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstE (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
            Refl -> Refl
shiftSubstE i c le s (EApp a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ETLam a0 a1) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstK i c le s a0 of
        Refl -> case shiftSubstE (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a1 of
            Refl -> Refl
shiftSubstE i c le s (ETApp a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECoLam a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstTy i c le s a1 of
            Refl -> case shiftSubstE (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstE i c le s (ECoLamR a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstTy i c le s a1 of
            Refl -> case shiftSubstE (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstE i c le s (EPack a0 a1 a2) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstE i c le s a2 of
            Refl -> Refl
shiftSubstE i c le s (EUnpack a0 a1 a2 a3) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ i)) (shiftRepl Zero s) of
        Refl -> case shiftSubstTy i c le s a0 of
            Refl -> case shiftSubstE i c le s a1 of
                Refl -> case shiftSubstTy i c le s a2 of
                    Refl -> case shiftSubstE (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero s)) a3 of
                        Refl -> Refl
shiftSubstE i c le s (EObservedCase a0 a1 a2 a3 a4) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ i)) (shiftRepl Zero s) of
        Refl -> case shiftSubstTy i c le s a0 of
            Refl -> case shiftSubstE i c le s a1 of
                Refl -> case shiftSubstE i c le s a2 of
                    Refl -> case shiftSubstTy i c le s a3 of
                        Refl -> case shiftSubstEs (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero s)) a4 of
                            Refl -> Refl
shiftSubstE i c le s (EObservedField a0 a1 a2) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> case shiftSubstE i c le s a2 of
            Refl -> Refl
shiftSubstE i c le s (EPrivateField a0 a1 a2) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> case shiftSubstE i c le s a2 of
            Refl -> Refl
shiftSubstE i c le s (EUnpackNested a0 a1 a2 a3) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ i)) (shiftRepl Zero s) of
        Refl -> case shiftSubstTy i c le s a0 of
            Refl -> case shiftSubstE i c le s a1 of
                Refl -> case shiftSubstTy i c le s a2 of
                    Refl -> case shiftSubstEs (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero s)) a3 of
                        Refl -> Refl
shiftSubstE i c le s (EUnpackCase a0 a1 a2 a3) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstE i c le s a1 of
            Refl -> case shiftSubstTy i c le s a2 of
                Refl -> case shiftSubstEs (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a3 of
                    Refl -> Refl
shiftSubstE i c le s (EUnpackPack a0 a1 a2 a3) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ i)) (shiftRepl Zero s) of
        Refl -> case shiftSubstTy i c le s a0 of
            Refl -> case shiftSubstTy i c le s a1 of
                Refl -> case shiftSubstE i c le s a2 of
                    Refl -> case shiftSubstE (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero s)) a3 of
                        Refl -> Refl
shiftSubstE i c le s (ECoApp a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECoAppR a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECast a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECastR a0 a1) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstRCo i c le s a1 of
        Refl -> Refl
shiftSubstE i c le s (ECon _ _ a2 _ a4 a5 a6) = case shiftSubstTys i c le s a2 of
    Refl -> case shiftSubstTys i c le s a4 of
        Refl -> case shiftSubstRArgs i c le s a5 of
            Refl -> case shiftSubstEs i c le s a6 of
                Refl -> Refl
shiftSubstE i c le s (ECaseLit a0 a1 _ a3 a4) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstE i c le s a0 of
        Refl -> case shiftSubstTy i c le s a1 of
            Refl -> case shiftSubstEs (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a3 of
                Refl -> case shiftSubstE (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a4 of
                    Refl -> Refl
shiftSubstE i c le s (ECase a0 a1 a2) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstEs i c le s a2 of
            Refl -> Refl
shiftSubstE i c le s (ECaseMatch a0 a1 a2 a3) = case shiftSubstE i c le s a0 of
    Refl -> case shiftSubstTy i c le s a1 of
        Refl -> case shiftSubstE i c le s a2 of
            Refl -> case shiftSubstE i c le s a3 of
                Refl -> Refl
shiftSubstE i c le s (ECaseR a0 a1 a2 a3 a4) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstE i c le s a1 of
        Refl -> case shiftSubstCo i c le s a2 of
            Refl -> case shiftSubstTy i c le s a3 of
                Refl -> case shiftSubstEs i c le s a4 of
                    Refl -> Refl
shiftSubstE i c le s (ELet a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstE i c le s a1 of
            Refl -> case shiftSubstE (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a2 of
                Refl -> Refl
shiftSubstE i c le s (EFix a0 a1) = case shiftShiftRepl (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy i c le s a0 of
        Refl -> case shiftSubstE (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) a1 of
            Refl -> Refl
shiftSubstE _ _ _ _ (ELit _) = Refl
shiftSubstE i c le s (ETy a0) = case shiftSubstTy i c le s a0 of
    Refl -> Refl
shiftSubstE i c le s (EAbsurd a0 a1) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstCo i c le s a1 of
        Refl -> Refl

-- | 'shiftSubstTy' for List Expr.
shiftSubstEs ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: List Expr) ->
    substEs (Succ c) (shiftRepl i s) (shiftEs i t) :~: shiftEs i (substEs c s t)
shiftSubstEs _ _ _ _ [] = Refl
shiftSubstEs i c le s (x : xs) = case shiftSubstE i c le s x of
    Refl -> case shiftSubstEs i c le s xs of
        Refl -> Refl

-- | 'shiftSubstTy' for each replacement.
shiftSubstRepl ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (t :: Repl) ->
    substRepl (Succ c) (shiftRepl i s) (shiftRepl i t) :~: shiftRepl i (substRepl c s t)
shiftSubstRepl i c le s (Repl a0 a1 a2) = case shiftSubstTy i c le s a0 of
    Refl -> case shiftSubstRArg i c le s a1 of
        Refl -> case shiftSubstE i c le s a2 of
            Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInstK ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: Kind) ->
    shiftKind c (substKind j t b) :~: substKind j (shiftRepl c t) (shiftKind (Succ c) b)
shiftInstK _ _ _ _ KType = Refl
shiftInstK _ _ _ _ (KUnboxed _) = Refl
shiftInstK j c le t (KTy a0) = case shiftInstTy j c le t a0 of
    Refl -> Refl
shiftInstK j c le t (KFun a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstK j c le t a1 of
            Refl -> case shiftInstK (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl

-- | 'shiftInstTy' for Ty.
shiftInstTy ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: Ty) ->
    shiftTy c (substTy j t b) :~: substTy j (shiftRepl c t) (shiftTy (Succ c) b)
shiftInstTy j c le t (TVar x) = shiftInstVarTy x j c le t (tri x j)
shiftInstTy _ _ _ _ TMatchability = Refl
shiftInstTy j c le t (THidden a0) = case shiftInstE j c le t a0 of
    Refl -> Refl
shiftInstTy j c le t (TArr a0 a1 a2) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstTy j c le t a2 of
            Refl -> Refl
shiftInstTy j c le t (TAll a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstK j c le t a1 of
            Refl -> case shiftInstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstTy j c le t (TExists _ a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstK j c le t a1 of
        Refl -> case shiftInstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
            Refl -> Refl
shiftInstTy j c le t (TPi _ a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
            Refl -> Refl
shiftInstTy j c le t (TCoArr a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstTy j c le t a1 of
            Refl -> case shiftInstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstTy j c le t (TCoArrR a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstTy j c le t a1 of
            Refl -> case shiftInstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstTy _ _ _ _ (TCon _) = Refl
shiftInstTy j c le t (TFam _ a1) = case shiftInstTys j c le t a1 of
    Refl -> Refl
shiftInstTy _ _ _ _ (TPrim _) = Refl
shiftInstTy j c le t (TApp a0 a1) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl
shiftInstTy j c le t (TCast a0 a1) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> Refl
shiftInstTy j c le t (TCo a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstTy j c le t (TPro _ _ a2 a3) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstTys j c le t a3 of
        Refl -> Refl
shiftInstTy j c le t (TTm a0) = case shiftInstE j c le t a0 of
    Refl -> Refl

-- | 'shiftInstTy' for List Ty.
shiftInstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: List Ty) ->
    shiftTys c (substTys j t b) :~: substTys j (shiftRepl c t) (shiftTys (Succ c) b)
shiftInstTys _ _ _ _ [] = Refl
shiftInstTys j c le t (x : xs) = case shiftInstTy j c le t x of
    Refl -> case shiftInstTys j c le t xs of
        Refl -> Refl

-- | 'shiftInstTy' for Co.
shiftInstCo ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: Co) ->
    shiftCo c (substCo j t b) :~: substCo j (shiftRepl c t) (shiftCo (Succ c) b)
shiftInstCo j c le t (CoVar x) = shiftInstVarCo x j c le t (tri x j)
shiftInstCo j c le t (CoRefl a0) = case shiftInstTy j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoSym a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoTrans a0 a1) = case shiftInstCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoCon _ a1) = case shiftInstCos j c le t a1 of
    Refl -> Refl
shiftInstCo j c le t (CoFamily _ _ a2 a3) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstTys j c le t a3 of
        Refl -> Refl
shiftInstCo j c le t (CoFamilyCong _ a1) = case shiftInstCos j c le t a1 of
    Refl -> Refl
shiftInstCo j c le t (CoApp a0 a1) = case shiftInstCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoAppL a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoAppR a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoPro _ _ a2 a3) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstCos j c le t a3 of
        Refl -> Refl
shiftInstCo j c le t (CoStep a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoNth _ a1) = case shiftInstCo j c le t a1 of
    Refl -> Refl
shiftInstCo j c le t (CoField _ _ a2 a3 a4 a5) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstRArgs j c le t a3 of
        Refl -> case shiftInstEs j c le t a4 of
            Refl -> case shiftInstCo j c le t a5 of
                Refl -> Refl
shiftInstCo j c le t (CoCall a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstCos j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoCase a0 a1 a2) = case shiftInstCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> case shiftInstCos j c le t a2 of
            Refl -> Refl
shiftInstCo j c le t (CoCaseR a0 a1 a2 a3 a4 a5) = case shiftInstCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> case shiftInstCo j c le t a2 of
            Refl -> case shiftInstCo j c le t a3 of
                Refl -> case shiftInstCo j c le t a4 of
                    Refl -> case shiftInstCos j c le t a5 of
                        Refl -> Refl
shiftInstCo j c le t (CoFieldR _ _ a2 a3 a4 a5) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstRArgs j c le t a3 of
        Refl -> case shiftInstEs j c le t a4 of
            Refl -> case shiftInstRCo j c le t a5 of
                Refl -> Refl
shiftInstCo j c le t (CoCoArrL a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoCoArrR a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoAllDom a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoArr a0 a1 a2) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> case shiftInstCo j c le t a2 of
            Refl -> Refl
shiftInstCo j c le t (CoAllIndexDom a0 a1 a2 a3) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstCo j c le t a2 of
            Refl -> case shiftInstTy j c le t a3 of
                Refl -> Refl
shiftInstCo j c le t (CoAllFunFlag a0 a1 a2 a3 a4) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstCo j c le t a1 of
            Refl -> case shiftInstK j c le t a2 of
                Refl -> case shiftInstK (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a3 of
                    Refl -> case shiftInstTy j c le t a4 of
                        Refl -> Refl
shiftInstCo j c le t (CoAllFunBody a0 a1 a2 a3 a4) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstCo j c le t a1 of
            Refl -> case shiftInstK j c le t a2 of
                Refl -> case shiftInstK (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a3 of
                    Refl -> case shiftInstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a4 of
                        Refl -> Refl
shiftInstCo j c le t (CoAll a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstK j c le t a1 of
            Refl -> case shiftInstCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstCo j c le t (CoExists _ a1) = case shiftInstCo j c le t a1 of
    Refl -> Refl
shiftInstCo j c le t (CoPi _ _ a2 a3) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a2 of
        Refl -> case shiftInstCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a3 of
            Refl -> Refl
shiftInstCo j c le t (CoPiD _ _ a2 a3) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstCo j c le t a2 of
        Refl -> case shiftInstCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a3 of
            Refl -> Refl
shiftInstCo j c le t (CoPiDom a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoDom a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoCod a0) = case shiftInstCo j c le t a0 of
    Refl -> Refl
shiftInstCo j c le t (CoInst a0 a1) = case shiftInstCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoInstR a0 a1) = case shiftInstCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoCoInst a0 a1 a2) = case shiftInstCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> case shiftInstCo j c le t a2 of
            Refl -> Refl
shiftInstCo j c le t (CoGRefl a0 a1) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstCo j c le t (CoGReflFun a0 a1) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> Refl

-- | 'shiftInstTy' for List Co.
shiftInstCos ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: List Co) ->
    shiftCos c (substCos j t b) :~: substCos j (shiftRepl c t) (shiftCos (Succ c) b)
shiftInstCos _ _ _ _ [] = Refl
shiftInstCos j c le t (x : xs) = case shiftInstCo j c le t x of
    Refl -> case shiftInstCos j c le t xs of
        Refl -> Refl

-- | 'shiftInstTy' for RCo.
shiftInstRCo ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: RCo) ->
    shiftRCo c (substRCo j t b) :~: substRCo j (shiftRepl c t) (shiftRCo (Succ c) b)
shiftInstRCo j c le t (RCoVar x) = shiftInstVarRCo x j c le t (tri x j)
shiftInstRCo j c le t (RCoRefl a0) = case shiftInstTy j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoReplay a0 a1 a2 a3) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstE j c le t a2 of
            Refl -> case shiftInstE j c le t a3 of
                Refl -> Refl
shiftInstRCo j c le t (RCoPackPush a0 a1 a2 a3) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstE j c le t a2 of
            Refl -> case shiftInstRCo j c le t a3 of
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
shiftInstRCo j c le t (RCoArr a0 a1 a2) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> case shiftInstRCo j c le t a2 of
            Refl -> Refl
shiftInstRCo j c le t (RCoAll a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstK j c le t a1 of
            Refl -> case shiftInstRCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstRCo j c le t (RCoExists _ a1) = case shiftInstRCo j c le t a1 of
    Refl -> Refl
shiftInstRCo j c le t (RCoPi _ _ a2 a3) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a2 of
        Refl -> case shiftInstRCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a3 of
            Refl -> Refl
shiftInstRCo j c le t (RCoPiD _ _ a2 a3) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstCo j c le t a2 of
        Refl -> case shiftInstRCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a3 of
            Refl -> Refl
shiftInstRCo j c le t (RCoCon _ a1) = case shiftInstRArgs j c le t a1 of
    Refl -> Refl
shiftInstRCo j c le t (RCoApp a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoDom a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoCod a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoInst a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoInstK a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoInstArr a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoFunDom a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoFunInst a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoPiDom a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoInstR a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoCoInst a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoRCoArrL a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoRCoArrR a0) = case shiftInstRCo j c le t a0 of
    Refl -> Refl
shiftInstRCo j c le t (RCoRCoInst a0 a1) = case shiftInstRCo j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> Refl
shiftInstRCo j c le t (RCoField _ _ a2 a3 a4 a5) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstRArgs j c le t a3 of
        Refl -> case shiftInstEs j c le t a4 of
            Refl -> case shiftInstRCo j c le t a5 of
                Refl -> Refl

-- | 'shiftInstTy' for RArg.
shiftInstRArg ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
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
    LE j c ->
    foreach (t :: Repl) (b :: List RArg) ->
    shiftRArgs c (substRArgs j t b) :~: substRArgs j (shiftRepl c t) (shiftRArgs (Succ c) b)
shiftInstRArgs _ _ _ _ [] = Refl
shiftInstRArgs j c le t (x : xs) = case shiftInstRArg j c le t x of
    Refl -> case shiftInstRArgs j c le t xs of
        Refl -> Refl

-- | 'shiftInstTy' for Expr.
shiftInstE ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: Expr) ->
    shiftE c (substE j t b) :~: substE j (shiftRepl c t) (shiftE (Succ c) b)
shiftInstE j c le t (EVar x) = shiftInstVarE x j c le t (tri x j)
shiftInstE _ _ _ _ (EMatch _) = Refl
shiftInstE j c le t (ELam a0 a1) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a1 of
            Refl -> Refl
shiftInstE j c le t (ELamR _ a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
            Refl -> Refl
shiftInstE j c le t (EApp a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ETLam a0 a1) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstK j c le t a0 of
        Refl -> case shiftInstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a1 of
            Refl -> Refl
shiftInstE j c le t (ETApp a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECoLam a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstTy j c le t a1 of
            Refl -> case shiftInstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstE j c le t (ECoLamR a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstTy j c le t a1 of
            Refl -> case shiftInstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstE j c le t (EPack a0 a1 a2) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstE j c le t a2 of
            Refl -> Refl
shiftInstE j c le t (EUnpack a0 a1 a2 a3) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ c)) (shiftRepl Zero t) of
        Refl -> case shiftInstTy j c le t a0 of
            Refl -> case shiftInstE j c le t a1 of
                Refl -> case shiftInstTy j c le t a2 of
                    Refl -> case shiftInstE (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero t)) a3 of
                        Refl -> Refl
shiftInstE j c le t (EObservedCase a0 a1 a2 a3 a4) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ c)) (shiftRepl Zero t) of
        Refl -> case shiftInstTy j c le t a0 of
            Refl -> case shiftInstE j c le t a1 of
                Refl -> case shiftInstE j c le t a2 of
                    Refl -> case shiftInstTy j c le t a3 of
                        Refl -> case shiftInstEs (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero t)) a4 of
                            Refl -> Refl
shiftInstE j c le t (EObservedField a0 a1 a2) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> case shiftInstE j c le t a2 of
            Refl -> Refl
shiftInstE j c le t (EPrivateField a0 a1 a2) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> case shiftInstE j c le t a2 of
            Refl -> Refl
shiftInstE j c le t (EUnpackNested a0 a1 a2 a3) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ c)) (shiftRepl Zero t) of
        Refl -> case shiftInstTy j c le t a0 of
            Refl -> case shiftInstE j c le t a1 of
                Refl -> case shiftInstTy j c le t a2 of
                    Refl -> case shiftInstEs (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero t)) a3 of
                        Refl -> Refl
shiftInstE j c le t (EUnpackCase a0 a1 a2 a3) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstE j c le t a1 of
            Refl -> case shiftInstTy j c le t a2 of
                Refl -> case shiftInstEs (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a3 of
                    Refl -> Refl
shiftInstE j c le t (EUnpackPack a0 a1 a2 a3) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ c)) (shiftRepl Zero t) of
        Refl -> case shiftInstTy j c le t a0 of
            Refl -> case shiftInstTy j c le t a1 of
                Refl -> case shiftInstE j c le t a2 of
                    Refl -> case shiftInstE (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero t)) a3 of
                        Refl -> Refl
shiftInstE j c le t (ECoApp a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECoAppR a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECast a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECastR a0 a1) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstRCo j c le t a1 of
        Refl -> Refl
shiftInstE j c le t (ECon _ _ a2 _ a4 a5 a6) = case shiftInstTys j c le t a2 of
    Refl -> case shiftInstTys j c le t a4 of
        Refl -> case shiftInstRArgs j c le t a5 of
            Refl -> case shiftInstEs j c le t a6 of
                Refl -> Refl
shiftInstE j c le t (ECaseLit a0 a1 _ a3 a4) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstE j c le t a0 of
        Refl -> case shiftInstTy j c le t a1 of
            Refl -> case shiftInstEs (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a3 of
                Refl -> case shiftInstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a4 of
                    Refl -> Refl
shiftInstE j c le t (ECase a0 a1 a2) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstEs j c le t a2 of
            Refl -> Refl
shiftInstE j c le t (ECaseMatch a0 a1 a2 a3) = case shiftInstE j c le t a0 of
    Refl -> case shiftInstTy j c le t a1 of
        Refl -> case shiftInstE j c le t a2 of
            Refl -> case shiftInstE j c le t a3 of
                Refl -> Refl
shiftInstE j c le t (ECaseR a0 a1 a2 a3 a4) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstE j c le t a1 of
        Refl -> case shiftInstCo j c le t a2 of
            Refl -> case shiftInstTy j c le t a3 of
                Refl -> case shiftInstEs j c le t a4 of
                    Refl -> Refl
shiftInstE j c le t (ELet a0 a1 a2) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstE j c le t a1 of
            Refl -> case shiftInstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a2 of
                Refl -> Refl
shiftInstE j c le t (EFix a0 a1) = case shiftShiftRepl (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy j c le t a0 of
        Refl -> case shiftInstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero t) a1 of
            Refl -> Refl
shiftInstE _ _ _ _ (ELit _) = Refl
shiftInstE j c le t (ETy a0) = case shiftInstTy j c le t a0 of
    Refl -> Refl
shiftInstE j c le t (EAbsurd a0 a1) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstCo j c le t a1 of
        Refl -> Refl

-- | 'shiftInstTy' for List Expr.
shiftInstEs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: List Expr) ->
    shiftEs c (substEs j t b) :~: substEs j (shiftRepl c t) (shiftEs (Succ c) b)
shiftInstEs _ _ _ _ [] = Refl
shiftInstEs j c le t (x : xs) = case shiftInstE j c le t x of
    Refl -> case shiftInstEs j c le t xs of
        Refl -> Refl

-- | 'shiftInstTy' for each replacement.
shiftInstRepl ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) (b :: Repl) ->
    shiftRepl c (substRepl j t b) :~: substRepl j (shiftRepl c t) (shiftRepl (Succ c) b)
shiftInstRepl j c le t (Repl a0 a1 a2) = case shiftInstTy j c le t a0 of
    Refl -> case shiftInstRArg j c le t a1 of
        Refl -> case shiftInstE j c le t a2 of
            Refl -> Refl

-- | Two substitutions commute: for @j <= c@.
substSubstK ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Kind) ->
    substKind c s (substKind j t b) :~: substKind j (substRepl c s t) (substKind (Succ c) (shiftRepl j s) b)
substSubstK _ _ _ _ _ KType = Refl
substSubstK _ _ _ _ _ (KUnboxed _) = Refl
substSubstK j c le s t (KTy a0) = case substSubstTy j c le s t a0 of
    Refl -> Refl
substSubstK j c le s t (KFun a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstK j c le s t a1 of
                Refl -> case substSubstK (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl

-- | 'substSubstTy' for Ty.
substSubstTy ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Ty) ->
    substTy c s (substTy j t b) :~: substTy j (substRepl c s t) (substTy (Succ c) (shiftRepl j s) b)
substSubstTy j c le s t (TVar x) = substSubstVarTy x j c le s t (tri x j)
substSubstTy _ _ _ _ _ TMatchability = Refl
substSubstTy j c le s t (THidden a0) = case substSubstE j c le s t a0 of
    Refl -> Refl
substSubstTy j c le s t (TArr a0 a1 a2) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> case substSubstTy j c le s t a2 of
            Refl -> Refl
substSubstTy j c le s t (TAll a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstK j c le s t a1 of
                Refl -> case substSubstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstTy j c le s t (TExists _ a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstK j c le s t a1 of
            Refl -> case substSubstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                Refl -> Refl
substSubstTy j c le s t (TPi _ a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a1 of
            Refl -> case substSubstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                Refl -> Refl
substSubstTy j c le s t (TCoArr a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstTy j c le s t a1 of
                Refl -> case substSubstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstTy j c le s t (TCoArrR a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstTy j c le s t a1 of
                Refl -> case substSubstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstTy _ _ _ _ _ (TCon _) = Refl
substSubstTy j c le s t (TFam _ a1) = case substSubstTys j c le s t a1 of
    Refl -> Refl
substSubstTy _ _ _ _ _ (TPrim _) = Refl
substSubstTy j c le s t (TApp a0 a1) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl
substSubstTy j c le s t (TCast a0 a1) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> Refl
substSubstTy j c le s t (TCo a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstTy j c le s t (TPro _ _ a2 a3) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstTys j c le s t a3 of
        Refl -> Refl
substSubstTy j c le s t (TTm a0) = case substSubstE j c le s t a0 of
    Refl -> Refl

-- | 'substSubstTy' for List Ty.
substSubstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: List Ty) ->
    substTys c s (substTys j t b) :~: substTys j (substRepl c s t) (substTys (Succ c) (shiftRepl j s) b)
substSubstTys _ _ _ _ _ [] = Refl
substSubstTys j c le s t (x : xs) = case substSubstTy j c le s t x of
    Refl -> case substSubstTys j c le s t xs of
        Refl -> Refl

-- | 'substSubstTy' for Co.
substSubstCo ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Co) ->
    substCo c s (substCo j t b) :~: substCo j (substRepl c s t) (substCo (Succ c) (shiftRepl j s) b)
substSubstCo j c le s t (CoVar x) = substSubstVarCo x j c le s t (tri x j)
substSubstCo j c le s t (CoRefl a0) = case substSubstTy j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoSym a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoTrans a0 a1) = case substSubstCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoCon _ a1) = case substSubstCos j c le s t a1 of
    Refl -> Refl
substSubstCo j c le s t (CoFamily _ _ a2 a3) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstTys j c le s t a3 of
        Refl -> Refl
substSubstCo j c le s t (CoFamilyCong _ a1) = case substSubstCos j c le s t a1 of
    Refl -> Refl
substSubstCo j c le s t (CoApp a0 a1) = case substSubstCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoAppL a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoAppR a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoPro _ _ a2 a3) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstCos j c le s t a3 of
        Refl -> Refl
substSubstCo j c le s t (CoStep a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoNth _ a1) = case substSubstCo j c le s t a1 of
    Refl -> Refl
substSubstCo j c le s t (CoField _ _ a2 a3 a4 a5) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstRArgs j c le s t a3 of
        Refl -> case substSubstEs j c le s t a4 of
            Refl -> case substSubstCo j c le s t a5 of
                Refl -> Refl
substSubstCo j c le s t (CoCall a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstCos j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoCase a0 a1 a2) = case substSubstCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> case substSubstCos j c le s t a2 of
            Refl -> Refl
substSubstCo j c le s t (CoCaseR a0 a1 a2 a3 a4 a5) = case substSubstCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> case substSubstCo j c le s t a2 of
            Refl -> case substSubstCo j c le s t a3 of
                Refl -> case substSubstCo j c le s t a4 of
                    Refl -> case substSubstCos j c le s t a5 of
                        Refl -> Refl
substSubstCo j c le s t (CoFieldR _ _ a2 a3 a4 a5) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstRArgs j c le s t a3 of
        Refl -> case substSubstEs j c le s t a4 of
            Refl -> case substSubstRCo j c le s t a5 of
                Refl -> Refl
substSubstCo j c le s t (CoCoArrL a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoCoArrR a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoAllDom a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoArr a0 a1 a2) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> case substSubstCo j c le s t a2 of
            Refl -> Refl
substSubstCo j c le s t (CoAllIndexDom a0 a1 a2 a3) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> case substSubstCo j c le s t a2 of
            Refl -> case substSubstTy j c le s t a3 of
                Refl -> Refl
substSubstCo j c le s t (CoAllFunFlag a0 a1 a2 a3 a4) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstCo j c le s t a1 of
                Refl -> case substSubstK j c le s t a2 of
                    Refl -> case substSubstK (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a3 of
                        Refl -> case substSubstTy j c le s t a4 of
                            Refl -> Refl
substSubstCo j c le s t (CoAllFunBody a0 a1 a2 a3 a4) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstCo j c le s t a1 of
                Refl -> case substSubstK j c le s t a2 of
                    Refl -> case substSubstK (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a3 of
                        Refl -> case substSubstTy (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a4 of
                            Refl -> Refl
substSubstCo j c le s t (CoAll a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstK j c le s t a1 of
                Refl -> case substSubstCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstCo j c le s t (CoExists _ a1) = case substSubstCo j c le s t a1 of
    Refl -> Refl
substSubstCo j c le s t (CoPi _ _ a2 a3) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a2 of
            Refl -> case substSubstCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a3 of
                Refl -> Refl
substSubstCo j c le s t (CoPiD _ _ a2 a3) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstCo j c le s t a2 of
            Refl -> case substSubstCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a3 of
                Refl -> Refl
substSubstCo j c le s t (CoPiDom a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoDom a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoCod a0) = case substSubstCo j c le s t a0 of
    Refl -> Refl
substSubstCo j c le s t (CoInst a0 a1) = case substSubstCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoInstR a0 a1) = case substSubstCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoCoInst a0 a1 a2) = case substSubstCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> case substSubstCo j c le s t a2 of
            Refl -> Refl
substSubstCo j c le s t (CoGRefl a0 a1) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstCo j c le s t (CoGReflFun a0 a1) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> Refl

-- | 'substSubstTy' for List Co.
substSubstCos ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: List Co) ->
    substCos c s (substCos j t b) :~: substCos j (substRepl c s t) (substCos (Succ c) (shiftRepl j s) b)
substSubstCos _ _ _ _ _ [] = Refl
substSubstCos j c le s t (x : xs) = case substSubstCo j c le s t x of
    Refl -> case substSubstCos j c le s t xs of
        Refl -> Refl

-- | 'substSubstTy' for RCo.
substSubstRCo ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: RCo) ->
    substRCo c s (substRCo j t b) :~: substRCo j (substRepl c s t) (substRCo (Succ c) (shiftRepl j s) b)
substSubstRCo j c le s t (RCoVar x) = substSubstVarRCo x j c le s t (tri x j)
substSubstRCo j c le s t (RCoRefl a0) = case substSubstTy j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoReplay a0 a1 a2 a3) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> case substSubstE j c le s t a2 of
            Refl -> case substSubstE j c le s t a3 of
                Refl -> Refl
substSubstRCo j c le s t (RCoPackPush a0 a1 a2 a3) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> case substSubstE j c le s t a2 of
            Refl -> case substSubstRCo j c le s t a3 of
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
substSubstRCo j c le s t (RCoArr a0 a1 a2) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> case substSubstRCo j c le s t a2 of
            Refl -> Refl
substSubstRCo j c le s t (RCoAll a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstK j c le s t a1 of
                Refl -> case substSubstRCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstRCo j c le s t (RCoExists _ a1) = case substSubstRCo j c le s t a1 of
    Refl -> Refl
substSubstRCo j c le s t (RCoPi _ _ a2 a3) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a2 of
            Refl -> case substSubstRCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a3 of
                Refl -> Refl
substSubstRCo j c le s t (RCoPiD _ _ a2 a3) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstCo j c le s t a2 of
            Refl -> case substSubstRCo (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a3 of
                Refl -> Refl
substSubstRCo j c le s t (RCoCon _ a1) = case substSubstRArgs j c le s t a1 of
    Refl -> Refl
substSubstRCo j c le s t (RCoApp a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoDom a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoCod a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoInst a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoInstK a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoInstArr a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoFunDom a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoFunInst a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoPiDom a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoInstR a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoCoInst a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoRCoArrL a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoRCoArrR a0) = case substSubstRCo j c le s t a0 of
    Refl -> Refl
substSubstRCo j c le s t (RCoRCoInst a0 a1) = case substSubstRCo j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> Refl
substSubstRCo j c le s t (RCoField _ _ a2 a3 a4 a5) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstRArgs j c le s t a3 of
        Refl -> case substSubstEs j c le s t a4 of
            Refl -> case substSubstRCo j c le s t a5 of
                Refl -> Refl

-- | 'substSubstTy' for RArg.
substSubstRArg ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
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
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: List RArg) ->
    substRArgs c s (substRArgs j t b) :~: substRArgs j (substRepl c s t) (substRArgs (Succ c) (shiftRepl j s) b)
substSubstRArgs _ _ _ _ _ [] = Refl
substSubstRArgs j c le s t (x : xs) = case substSubstRArg j c le s t x of
    Refl -> case substSubstRArgs j c le s t xs of
        Refl -> Refl

-- | 'substSubstTy' for Expr.
substSubstE ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Expr) ->
    substE c s (substE j t b) :~: substE j (substRepl c s t) (substE (Succ c) (shiftRepl j s) b)
substSubstE j c le s t (EVar x) = substSubstVarE x j c le s t (tri x j)
substSubstE _ _ _ _ _ (EMatch _) = Refl
substSubstE j c le s t (ELam a0 a1) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
                Refl -> Refl
substSubstE j c le s t (ELamR _ a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a1 of
            Refl -> case substSubstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                Refl -> Refl
substSubstE j c le s t (EApp a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ETLam a0 a1) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstK j c le s t a0 of
            Refl -> case substSubstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
                Refl -> Refl
substSubstE j c le s t (ETApp a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECoLam a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstTy j c le s t a1 of
                Refl -> case substSubstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstE j c le s t (ECoLamR a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstTy j c le s t a1 of
                Refl -> case substSubstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstE j c le s t (EPack a0 a1 a2) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> case substSubstE j c le s t a2 of
            Refl -> Refl
substSubstE j c le s t (EUnpack a0 a1 a2 a3) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case shiftSubstRepl Zero (Succ c) LEZero (shiftRepl Zero s) (shiftRepl Zero t) of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ j)) (shiftRepl Zero s) of
                Refl -> case substSubstTy j c le s t a0 of
                    Refl -> case substSubstE j c le s t a1 of
                        Refl -> case substSubstTy j c le s t a2 of
                            Refl -> case substSubstE (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl Zero (shiftRepl Zero t)) a3 of
                                Refl -> Refl
substSubstE j c le s t (EObservedCase a0 a1 a2 a3 a4) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case shiftSubstRepl Zero (Succ c) LEZero (shiftRepl Zero s) (shiftRepl Zero t) of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ j)) (shiftRepl Zero s) of
                Refl -> case substSubstTy j c le s t a0 of
                    Refl -> case substSubstE j c le s t a1 of
                        Refl -> case substSubstE j c le s t a2 of
                            Refl -> case substSubstTy j c le s t a3 of
                                Refl -> case substSubstEs (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl Zero (shiftRepl Zero t)) a4 of
                                    Refl -> Refl
substSubstE j c le s t (EObservedField a0 a1 a2) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> case substSubstE j c le s t a2 of
            Refl -> Refl
substSubstE j c le s t (EPrivateField a0 a1 a2) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> case substSubstE j c le s t a2 of
            Refl -> Refl
substSubstE j c le s t (EUnpackNested a0 a1 a2 a3) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case shiftSubstRepl Zero (Succ c) LEZero (shiftRepl Zero s) (shiftRepl Zero t) of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ j)) (shiftRepl Zero s) of
                Refl -> case substSubstTy j c le s t a0 of
                    Refl -> case substSubstE j c le s t a1 of
                        Refl -> case substSubstTy j c le s t a2 of
                            Refl -> case substSubstEs (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl Zero (shiftRepl Zero t)) a3 of
                                Refl -> Refl
substSubstE j c le s t (EUnpackCase a0 a1 a2 a3) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstE j c le s t a1 of
                Refl -> case substSubstTy j c le s t a2 of
                    Refl -> case substSubstEs (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a3 of
                        Refl -> Refl
substSubstE j c le s t (EUnpackPack a0 a1 a2 a3) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case shiftSubstRepl Zero (Succ c) LEZero (shiftRepl Zero s) (shiftRepl Zero t) of
            Refl -> case shiftShiftRepl (LEZero :: LE Zero (Succ j)) (shiftRepl Zero s) of
                Refl -> case substSubstTy j c le s t a0 of
                    Refl -> case substSubstTy j c le s t a1 of
                        Refl -> case substSubstE j c le s t a2 of
                            Refl -> case substSubstE (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftRepl Zero (shiftRepl Zero s)) (shiftRepl Zero (shiftRepl Zero t)) a3 of
                                Refl -> Refl
substSubstE j c le s t (ECoApp a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECoAppR a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECast a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECastR a0 a1) = case substSubstE j c le s t a0 of
    Refl -> case substSubstRCo j c le s t a1 of
        Refl -> Refl
substSubstE j c le s t (ECon _ _ a2 _ a4 a5 a6) = case substSubstTys j c le s t a2 of
    Refl -> case substSubstTys j c le s t a4 of
        Refl -> case substSubstRArgs j c le s t a5 of
            Refl -> case substSubstEs j c le s t a6 of
                Refl -> Refl
substSubstE j c le s t (ECaseLit a0 a1 _ a3 a4) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstE j c le s t a0 of
            Refl -> case substSubstTy j c le s t a1 of
                Refl -> case substSubstEs (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a3 of
                    Refl -> case substSubstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a4 of
                        Refl -> Refl
substSubstE j c le s t (ECase a0 a1 a2) = case substSubstE j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> case substSubstEs j c le s t a2 of
            Refl -> Refl
substSubstE j c le s t (ECaseMatch a0 a1 a2 a3) = case substSubstE j c le s t a0 of
    Refl -> case substSubstTy j c le s t a1 of
        Refl -> case substSubstE j c le s t a2 of
            Refl -> case substSubstE j c le s t a3 of
                Refl -> Refl
substSubstE j c le s t (ECaseR a0 a1 a2 a3 a4) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstE j c le s t a1 of
        Refl -> case substSubstCo j c le s t a2 of
            Refl -> case substSubstTy j c le s t a3 of
                Refl -> case substSubstEs j c le s t a4 of
                    Refl -> Refl
substSubstE j c le s t (ELet a0 a1 a2) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstE j c le s t a1 of
                Refl -> case substSubstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a2 of
                    Refl -> Refl
substSubstE j c le s t (EFix a0 a1) = case shiftSubstRepl Zero c LEZero s t of
    Refl -> case shiftShiftRepl (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy j c le s t a0 of
            Refl -> case substSubstE (Succ j) (Succ c) (LESucc le) (shiftRepl Zero s) (shiftRepl Zero t) a1 of
                Refl -> Refl
substSubstE _ _ _ _ _ (ELit _) = Refl
substSubstE j c le s t (ETy a0) = case substSubstTy j c le s t a0 of
    Refl -> Refl
substSubstE j c le s t (EAbsurd a0 a1) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstCo j c le s t a1 of
        Refl -> Refl

-- | 'substSubstTy' for List Expr.
substSubstEs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: List Expr) ->
    substEs c s (substEs j t b) :~: substEs j (substRepl c s t) (substEs (Succ c) (shiftRepl j s) b)
substSubstEs _ _ _ _ _ [] = Refl
substSubstEs j c le s t (x : xs) = case substSubstE j c le s t x of
    Refl -> case substSubstEs j c le s t xs of
        Refl -> Refl

-- | 'substSubstTy' for each replacement.
substSubstRepl ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) (b :: Repl) ->
    substRepl c s (substRepl j t b) :~: substRepl j (substRepl c s t) (substRepl (Succ c) (shiftRepl j s) b)
substSubstRepl j c le s t (Repl a0 a1 a2) = case substSubstTy j c le s t a0 of
    Refl -> case substSubstRArg j c le s t a1 of
        Refl -> case substSubstE j c le s t a2 of
            Refl -> Refl

-- | The variable case of 'shiftSubstTy'.
shiftSubstVarTy ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich i x ->
    substVar (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: shiftTy i (substVar s (thick c x))
shiftSubstVarTy x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarTy x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
            Refl -> Refl
shiftSubstVarTy _ i c le s (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ _ _ -> Refl
shiftSubstVarTy _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                Refl -> Refl

-- | The variable case of 'shiftInstTy'.
shiftInstVarTy ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    shiftTy c (substVar t (thick j x)) :~: substVar (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVarTy x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarTy _ j c le t (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
shiftInstVarTy _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

-- | The variable case of 'substSubstTy'.
substSubstVarTy ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    substTy c s (substVar t (thick j x))
        :~: substTy j (substRepl c s t) (substVar (shiftRepl j s) (thick (Succ c) x))
substSubstVarTy x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarTy _ j c le _ t (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
substSubstVarTy _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAboveTy y j c le s t jy (tri y c)

-- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarTy'.
substSubstAboveTy ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    LE j y ->
    Tri y c ->
    substTy c s (TVar y)
        :~: substTy j (substRepl c s t) (substVar (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAboveTy y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of
            Refl -> Refl
substSubstAboveTy _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 s1 s2 -> case substShiftTy j (substRepl c (Repl s0 s1 s2) t) s0 of
                Refl -> Refl
substSubstAboveTy _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of
            Refl -> Refl

-- | The variable case of 'shiftSubstCo'.
shiftSubstVarCo ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich i x ->
    substCoVar (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: shiftCo i (substCoVar s (thick c x))
shiftSubstVarCo x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarCo x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
            Refl -> Refl
shiftSubstVarCo _ i c le s (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ (RANom k) _ -> Refl
                Repl _ (RARep r) _ -> Refl
                Repl _ (RAPhant _ _) _ -> Refl
shiftSubstVarCo _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                Refl -> Refl

-- | The variable case of 'shiftInstCo'.
shiftInstVarCo ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    shiftCo c (substCoVar t (thick j x)) :~: substCoVar (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVarCo x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarCo _ j c le t (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ (RANom k) _ -> Refl
            Repl _ (RARep r) _ -> Refl
            Repl _ (RAPhant _ _) _ -> Refl
shiftInstVarCo _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

-- | The variable case of 'substSubstCo'.
substSubstVarCo ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    substCo c s (substCoVar t (thick j x))
        :~: substCo j (substRepl c s t) (substCoVar (shiftRepl j s) (thick (Succ c) x))
substSubstVarCo x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarCo _ j c le _ t (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ (RANom k) _ -> Refl
            Repl _ (RARep r) _ -> Refl
            Repl _ (RAPhant _ _) _ -> Refl
substSubstVarCo _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAboveCo y j c le s t jy (tri y c)

-- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarCo'.
substSubstAboveCo ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    LE j y ->
    Tri y c ->
    substCo c s (CoVar y)
        :~: substCo j (substRepl c s t) (substCoVar (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAboveCo y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of
            Refl -> Refl
substSubstAboveCo _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 (RANom k) s2 -> case substShiftCo j (substRepl c (Repl s0 (RANom k) s2) t) k of
                Refl -> Refl
            Repl _ (RARep r) _ -> Refl
            Repl _ (RAPhant _ _) _ -> Refl
substSubstAboveCo _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of
            Refl -> Refl

-- | The variable case of 'shiftSubstRCo'.
shiftSubstVarRCo ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich i x ->
    substRCoVar (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: shiftRCo i (substRCoVar s (thick c x))
shiftSubstVarRCo x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarRCo x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
            Refl -> Refl
shiftSubstVarRCo _ i c le s (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ (RANom k) _ -> Refl
                Repl _ (RARep r) _ -> Refl
                Repl _ (RAPhant _ _) _ -> Refl
shiftSubstVarRCo _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                Refl -> Refl

-- | The variable case of 'shiftInstRCo'.
shiftInstVarRCo ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    shiftRCo c (substRCoVar t (thick j x)) :~: substRCoVar (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVarRCo x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarRCo _ j c le t (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ (RANom k) _ -> Refl
            Repl _ (RARep r) _ -> Refl
            Repl _ (RAPhant _ _) _ -> Refl
shiftInstVarRCo _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

-- | The variable case of 'substSubstRCo'.
substSubstVarRCo ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    substRCo c s (substRCoVar t (thick j x))
        :~: substRCo j (substRepl c s t) (substRCoVar (shiftRepl j s) (thick (Succ c) x))
substSubstVarRCo x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarRCo _ j c le _ t (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ (RANom k) _ -> Refl
            Repl _ (RARep r) _ -> Refl
            Repl _ (RAPhant _ _) _ -> Refl
substSubstVarRCo _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAboveRCo y j c le s t jy (tri y c)

-- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarRCo'.
substSubstAboveRCo ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    LE j y ->
    Tri y c ->
    substRCo c s (RCoVar y)
        :~: substRCo j (substRepl c s t) (substRCoVar (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAboveRCo y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of
            Refl -> Refl
substSubstAboveRCo _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 (RANom k) s2 -> case substShiftRCo j (substRepl c (Repl s0 (RANom k) s2) t) (RCoSub k) of
                Refl -> Refl
            Repl s0 (RARep r) s2 -> case substShiftRCo j (substRepl c (Repl s0 (RARep r) s2) t) r of
                Refl -> Refl
            Repl _ (RAPhant _ _) _ -> Refl
substSubstAboveRCo _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of
            Refl -> Refl

-- | The variable case of 'shiftSubstE'.
shiftSubstVarE ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) ->
    Tri x c ->
    Dich i x ->
    substEVar (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: shiftE i (substEVar s (thick c x))
shiftSubstVarE x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarE x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
            Refl -> Refl
shiftSubstVarE _ i c le s (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> case s of
                Repl _ _ _ -> Refl
shiftSubstVarE _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                Refl -> Refl

-- | The variable case of 'shiftInstE'.
shiftInstVarE ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Repl) ->
    Tri x j ->
    shiftE c (substEVar t (thick j x)) :~: substEVar (shiftRepl c t) (thick j (shiftVar (Succ c) x))
shiftInstVarE x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarE _ j c le t (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
shiftInstVarE _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

-- | The variable case of 'substSubstE'.
substSubstVarE ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    Tri x j ->
    substE c s (substEVar t (thick j x))
        :~: substE j (substRepl c s t) (substEVar (shiftRepl j s) (thick (Succ c) x))
substSubstVarE x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarE _ j c le _ t (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> case t of
            Repl _ _ _ -> Refl
substSubstVarE _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAboveE y j c le s t jy (tri y c)

-- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarE'.
substSubstAboveE ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl) (t :: Repl) ->
    LE j y ->
    Tri y c ->
    substE c s (EVar y)
        :~: substE j (substRepl c s t) (substEVar (shiftRepl j s) (thick (Succ c) (Succ y)))
substSubstAboveE y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of
            Refl -> Refl
substSubstAboveE _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case s of
            Repl s0 s1 s2 -> case substShiftE j (substRepl c (Repl s0 s1 s2) t) s2 of
                Refl -> Refl
substSubstAboveE _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of
            Refl -> Refl
