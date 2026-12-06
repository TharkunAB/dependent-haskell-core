{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Declaration scope evidence and its forcing functions.
See Note [Bounds of declaration syntax] in DHCore.Dep.Indexed.
-}
module DHCore.Dep.Scoped (
    indexTypeScope,
    ScopedK,
    checkScopedK,
    scopedKSize,
    ScopedTy,
    checkScopedTy,
    scopedTySize,
    ScopedTys,
    checkScopedTys,
    scopedTysSize,
    ScopedCo,
    checkScopedCo,
    scopedCoSize,
    ScopedCos,
    checkScopedCos,
    scopedCosSize,
    ScopedRCo,
    checkScopedRCo,
    scopedRCoSize,
    ScopedRArg,
    checkScopedRArg,
    scopedRArgSize,
    ScopedRArgs,
    checkScopedRArgs,
    scopedRArgsSize,
    ScopedE,
    checkScopedE,
    scopedESize,
    ScopedEs,
    checkScopedEs,
    scopedEsSize,
) where

import DHCore.Dep.Indexed (ScopedK, ScopedTy, indexTypeScope)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Force a finite variable up to its outermost binder.
positionSize :: Fin n -> Int
positionSize FZ = 1
positionSize (FS i) = 1 + positionSize i

-- | Check the scope of a raw Kind.
checkScopedK :: foreach (d :: Nat) (n :: Nat) (t :: Kind) -> Maybe (ScopedK d n t)
checkScopedK = I.elaborateK

-- | Force the checked Kind and its equality proof.
scopedKSize :: ScopedK d n t -> Int
scopedKSize (I.ImageK (Is t) Refl) = sizeK t

sizeK :: I.Kind s -> Int
sizeK I.KType = 1
sizeK (I.KUnboxed _) = 1
sizeK (I.KTy x0) = 1 + sizeTy x0
sizeK (I.KFun x0 x1 x2) = 1 + sizeTy x0 + sizeK x1 + sizeK x2

-- | Check the scope of a raw Ty.
checkScopedTy :: foreach (d :: Nat) (n :: Nat) (t :: Ty) -> Maybe (ScopedTy d n t)
checkScopedTy = I.elaborateTy

-- | Force the checked Ty and its equality proof.
scopedTySize :: ScopedTy d n t -> Int
scopedTySize (I.ImageTy (Is t) Refl) = sizeTy t

sizeTy :: I.Ty s -> Int
sizeTy (I.TVar i) = 1 + positionSize i
sizeTy I.TMatchability = 1
sizeTy (I.THidden x0) = 1 + sizeE x0
sizeTy (I.TArr x0 x1 x2) = 1 + sizeTy x0 + sizeTy x1 + sizeTy x2
sizeTy (I.TAll x0 x1 x2) = 1 + sizeTy x0 + sizeK x1 + sizeTy x2
sizeTy (I.TExists _ x1 x2) = 1 + sizeK x1 + sizeTy x2
sizeTy (I.TPi _ x1 x2) = 1 + sizeTy x1 + sizeTy x2
sizeTy (I.TCoArr x0 x1 x2) = 1 + sizeTy x0 + sizeTy x1 + sizeTy x2
sizeTy (I.TCoArrR x0 x1 x2) = 1 + sizeTy x0 + sizeTy x1 + sizeTy x2
sizeTy (I.TCon _) = 1
sizeTy (I.TFam _ x1) = 1 + sizeTys x1
sizeTy (I.TPrim _) = 1
sizeTy (I.TApp x0 x1) = 1 + sizeTy x0 + sizeTy x1
sizeTy (I.TCast x0 x1) = 1 + sizeTy x0 + sizeRCo x1
sizeTy (I.TCo x0) = 1 + sizeCo x0
sizeTy (I.TPro _ _ x2 x3) = 1 + sizeTys x2 + sizeTys x3
sizeTy (I.TTm x0) = 1 + sizeE x0

-- | A scoped List Ty together with its raw projection.
type ScopedTys :: Nat -> Nat -> List Ty -> Type
type ScopedTys d n = I.ImageTys (I.Bounds d n)

-- | Check the scope of a raw List Ty.
checkScopedTys :: foreach (d :: Nat) (n :: Nat) (t :: List Ty) -> Maybe (ScopedTys d n t)
checkScopedTys = I.elaborateTys

-- | Force the checked List Ty and its equality proof.
scopedTysSize :: ScopedTys d n t -> Int
scopedTysSize (I.ImageTys (Is t) Refl) = sizeTys t

sizeTys :: List (I.Ty s) -> Int
sizeTys [] = 1
sizeTys (x : xs) = 1 + sizeTy x + sizeTys xs

-- | A scoped Co together with its raw projection.
type ScopedCo :: Nat -> Nat -> Co -> Type
type ScopedCo d n = I.ImageCo (I.Bounds d n)

-- | Check the scope of a raw Co.
checkScopedCo :: foreach (d :: Nat) (n :: Nat) (t :: Co) -> Maybe (ScopedCo d n t)
checkScopedCo = I.elaborateCo

-- | Force the checked Co and its equality proof.
scopedCoSize :: ScopedCo d n t -> Int
scopedCoSize (I.ImageCo (Is t) Refl) = sizeCo t

sizeCo :: I.Co s -> Int
sizeCo (I.CoVar i) = 1 + positionSize i
sizeCo (I.CoRefl x0) = 1 + sizeTy x0
sizeCo (I.CoSym x0) = 1 + sizeCo x0
sizeCo (I.CoTrans x0 x1) = 1 + sizeCo x0 + sizeCo x1
sizeCo (I.CoCon _ x1) = 1 + sizeCos x1
sizeCo (I.CoFamily _ _ x2 x3) = 1 + sizeTys x2 + sizeTys x3
sizeCo (I.CoFamilyCong _ x1) = 1 + sizeCos x1
sizeCo (I.CoApp x0 x1) = 1 + sizeCo x0 + sizeCo x1
sizeCo (I.CoAppL x0) = 1 + sizeCo x0
sizeCo (I.CoAppR x0) = 1 + sizeCo x0
sizeCo (I.CoPro _ _ x2 x3) = 1 + sizeTys x2 + sizeCos x3
sizeCo (I.CoStep x0 x1) = 1 + sizeE x0 + sizeE x1
sizeCo (I.CoNth _ x1) = 1 + sizeCo x1
sizeCo (I.CoField _ _ x2 x3 x4 x5) = 1 + sizeTys x2 + sizeRArgs x3 + sizeEs x4 + sizeCo x5
sizeCo (I.CoCall x0 x1) = 1 + sizeE x0 + sizeCos x1
sizeCo (I.CoCase x0 x1 x2) = 1 + sizeCo x0 + sizeCo x1 + sizeCos x2
sizeCo (I.CoCaseR x0 x1 x2 x3 x4 x5) = 1 + sizeCo x0 + sizeCo x1 + sizeCo x2 + sizeCo x3 + sizeCo x4 + sizeCos x5
sizeCo (I.CoFieldR _ _ x2 x3 x4 x5) = 1 + sizeTys x2 + sizeRArgs x3 + sizeEs x4 + sizeRCo x5
sizeCo (I.CoCoArrL x0) = 1 + sizeRCo x0
sizeCo (I.CoCoArrR x0) = 1 + sizeRCo x0
sizeCo (I.CoAllDom x0) = 1 + sizeRCo x0
sizeCo (I.CoArr x0 x1 x2) = 1 + sizeTy x0 + sizeCo x1 + sizeCo x2
sizeCo (I.CoAllIndexDom x0 x1 x2 x3) = 1 + sizeTy x0 + sizeTy x1 + sizeCo x2 + sizeTy x3
sizeCo (I.CoAllFunFlag x0 x1 x2 x3 x4) = 1 + sizeTy x0 + sizeCo x1 + sizeK x2 + sizeK x3 + sizeTy x4
sizeCo (I.CoAllFunBody x0 x1 x2 x3 x4) = 1 + sizeTy x0 + sizeCo x1 + sizeK x2 + sizeK x3 + sizeTy x4
sizeCo (I.CoAll x0 x1 x2) = 1 + sizeTy x0 + sizeK x1 + sizeCo x2
sizeCo (I.CoExists _ x1) = 1 + sizeCo x1
sizeCo (I.CoPi _ _ x2 x3) = 1 + sizeTy x2 + sizeCo x3
sizeCo (I.CoPiD _ _ x2 x3) = 1 + sizeCo x2 + sizeCo x3
sizeCo (I.CoPiDom x0) = 1 + sizeCo x0
sizeCo (I.CoDom x0) = 1 + sizeCo x0
sizeCo (I.CoCod x0) = 1 + sizeCo x0
sizeCo (I.CoInst x0 x1) = 1 + sizeCo x0 + sizeCo x1
sizeCo (I.CoInstR x0 x1) = 1 + sizeCo x0 + sizeCo x1
sizeCo (I.CoCoInst x0 x1 x2) = 1 + sizeCo x0 + sizeCo x1 + sizeCo x2
sizeCo (I.CoGRefl x0 x1) = 1 + sizeTy x0 + sizeCo x1
sizeCo (I.CoGReflFun x0 x1) = 1 + sizeTy x0 + sizeRCo x1

-- | A scoped List Co together with its raw projection.
type ScopedCos :: Nat -> Nat -> List Co -> Type
type ScopedCos d n = I.ImageCos (I.Bounds d n)

-- | Check the scope of a raw List Co.
checkScopedCos :: foreach (d :: Nat) (n :: Nat) (t :: List Co) -> Maybe (ScopedCos d n t)
checkScopedCos = I.elaborateCos

-- | Force the checked List Co and its equality proof.
scopedCosSize :: ScopedCos d n t -> Int
scopedCosSize (I.ImageCos (Is t) Refl) = sizeCos t

sizeCos :: List (I.Co s) -> Int
sizeCos [] = 1
sizeCos (x : xs) = 1 + sizeCo x + sizeCos xs

-- | A scoped RCo together with its raw projection.
type ScopedRCo :: Nat -> Nat -> RCo -> Type
type ScopedRCo d n = I.ImageRCo (I.Bounds d n)

-- | Check the scope of a raw RCo.
checkScopedRCo :: foreach (d :: Nat) (n :: Nat) (t :: RCo) -> Maybe (ScopedRCo d n t)
checkScopedRCo = I.elaborateRCo

-- | Force the checked RCo and its equality proof.
scopedRCoSize :: ScopedRCo d n t -> Int
scopedRCoSize (I.ImageRCo (Is t) Refl) = sizeRCo t

sizeRCo :: I.RCo s -> Int
sizeRCo (I.RCoVar i) = 1 + positionSize i
sizeRCo (I.RCoRefl x0) = 1 + sizeTy x0
sizeRCo (I.RCoReplay x0 x1 x2 x3) = 1 + sizeTy x0 + sizeTy x1 + sizeE x2 + sizeE x3
sizeRCo (I.RCoPackPush x0 x1 x2 x3) = 1 + sizeTy x0 + sizeTy x1 + sizeE x2 + sizeRCo x3
sizeRCo (I.RCoSym x0) = 1 + sizeRCo x0
sizeRCo (I.RCoTrans x0 x1) = 1 + sizeRCo x0 + sizeRCo x1
sizeRCo (I.RCoSub x0) = 1 + sizeCo x0
sizeRCo (I.RCoNew _ x1) = 1 + sizeTys x1
sizeRCo (I.RCoArr x0 x1 x2) = 1 + sizeTy x0 + sizeRCo x1 + sizeRCo x2
sizeRCo (I.RCoAll x0 x1 x2) = 1 + sizeTy x0 + sizeK x1 + sizeRCo x2
sizeRCo (I.RCoExists _ x1) = 1 + sizeRCo x1
sizeRCo (I.RCoPi _ _ x2 x3) = 1 + sizeTy x2 + sizeRCo x3
sizeRCo (I.RCoPiD _ _ x2 x3) = 1 + sizeCo x2 + sizeRCo x3
sizeRCo (I.RCoCon _ x1) = 1 + sizeRArgs x1
sizeRCo (I.RCoApp x0 x1) = 1 + sizeRCo x0 + sizeCo x1
sizeRCo (I.RCoDom x0) = 1 + sizeRCo x0
sizeRCo (I.RCoCod x0) = 1 + sizeRCo x0
sizeRCo (I.RCoInst x0 x1) = 1 + sizeRCo x0 + sizeTy x1
sizeRCo (I.RCoInstK x0 x1) = 1 + sizeRCo x0 + sizeTy x1
sizeRCo (I.RCoInstArr x0 x1) = 1 + sizeRCo x0 + sizeTy x1
sizeRCo (I.RCoFunDom x0) = 1 + sizeRCo x0
sizeRCo (I.RCoFunInst x0 x1) = 1 + sizeRCo x0 + sizeE x1
sizeRCo (I.RCoPiDom x0) = 1 + sizeRCo x0
sizeRCo (I.RCoInstR x0 x1) = 1 + sizeRCo x0 + sizeE x1
sizeRCo (I.RCoCoInst x0 x1) = 1 + sizeRCo x0 + sizeCo x1
sizeRCo (I.RCoRCoArrL x0) = 1 + sizeRCo x0
sizeRCo (I.RCoRCoArrR x0) = 1 + sizeRCo x0
sizeRCo (I.RCoRCoInst x0 x1) = 1 + sizeRCo x0 + sizeRCo x1
sizeRCo (I.RCoField _ _ x2 x3 x4 x5) = 1 + sizeTys x2 + sizeRArgs x3 + sizeEs x4 + sizeRCo x5

-- | A scoped RArg together with its raw projection.
type ScopedRArg :: Nat -> Nat -> RArg -> Type
type ScopedRArg d n = I.ImageRArg (I.Bounds d n)

-- | Check the scope of a raw RArg.
checkScopedRArg :: foreach (d :: Nat) (n :: Nat) (t :: RArg) -> Maybe (ScopedRArg d n t)
checkScopedRArg = I.elaborateRArg

-- | Force the checked RArg and its equality proof.
scopedRArgSize :: ScopedRArg d n t -> Int
scopedRArgSize (I.ImageRArg (Is t) Refl) = sizeRArg t

sizeRArg :: I.RArg s -> Int
sizeRArg (I.RANom x0) = 1 + sizeCo x0
sizeRArg (I.RARep x0) = 1 + sizeRCo x0
sizeRArg (I.RAPhant x0 x1) = 1 + sizeTy x0 + sizeTy x1

-- | A scoped List RArg together with its raw projection.
type ScopedRArgs :: Nat -> Nat -> List RArg -> Type
type ScopedRArgs d n = I.ImageRArgs (I.Bounds d n)

-- | Check the scope of a raw List RArg.
checkScopedRArgs :: foreach (d :: Nat) (n :: Nat) (t :: List RArg) -> Maybe (ScopedRArgs d n t)
checkScopedRArgs = I.elaborateRArgs

-- | Force the checked List RArg and its equality proof.
scopedRArgsSize :: ScopedRArgs d n t -> Int
scopedRArgsSize (I.ImageRArgs (Is t) Refl) = sizeRArgs t

sizeRArgs :: List (I.RArg s) -> Int
sizeRArgs [] = 1
sizeRArgs (x : xs) = 1 + sizeRArg x + sizeRArgs xs

-- | A scoped Expr together with its raw projection.
type ScopedE :: Nat -> Nat -> Expr -> Type
type ScopedE d n = I.ImageE (I.Bounds d n)

-- | Check the scope of a raw Expr.
checkScopedE :: foreach (d :: Nat) (n :: Nat) (t :: Expr) -> Maybe (ScopedE d n t)
checkScopedE = I.elaborateE

-- | Force the checked Expr and its equality proof.
scopedESize :: ScopedE d n t -> Int
scopedESize (I.ImageE (Is t) Refl) = sizeE t

sizeE :: I.Expr s -> Int
sizeE (I.EVar i) = 1 + positionSize i
sizeE (I.EMatch _) = 1
sizeE (I.ELam x0 x1) = 1 + sizeTy x0 + sizeE x1
sizeE (I.ELamR _ x1 x2) = 1 + sizeTy x1 + sizeE x2
sizeE (I.EApp x0 x1) = 1 + sizeE x0 + sizeE x1
sizeE (I.ETLam x0 x1) = 1 + sizeK x0 + sizeE x1
sizeE (I.ETApp x0 x1) = 1 + sizeE x0 + sizeTy x1
sizeE (I.ECoLam x0 x1 x2) = 1 + sizeTy x0 + sizeTy x1 + sizeE x2
sizeE (I.ECoLamR x0 x1 x2) = 1 + sizeTy x0 + sizeTy x1 + sizeE x2
sizeE (I.EPack x0 x1 x2) = 1 + sizeTy x0 + sizeTy x1 + sizeE x2
sizeE (I.EUnpack x0 x1 x2 x3) = 1 + sizeTy x0 + sizeE x1 + sizeTy x2 + sizeE x3
sizeE (I.EObservedCase x0 x1 x2 x3 x4) = 1 + sizeTy x0 + sizeE x1 + sizeE x2 + sizeTy x3 + sizeEs x4
sizeE (I.EObservedField x0 x1 x2) = 1 + sizeTy x0 + sizeE x1 + sizeE x2
sizeE (I.EPrivateField x0 x1 x2) = 1 + sizeTy x0 + sizeE x1 + sizeE x2
sizeE (I.EUnpackNested x0 x1 x2 x3) = 1 + sizeTy x0 + sizeE x1 + sizeTy x2 + sizeEs x3
sizeE (I.EUnpackCase x0 x1 x2 x3) = 1 + sizeTy x0 + sizeE x1 + sizeTy x2 + sizeEs x3
sizeE (I.EUnpackPack x0 x1 x2 x3) = 1 + sizeTy x0 + sizeTy x1 + sizeE x2 + sizeE x3
sizeE (I.ECoApp x0 x1) = 1 + sizeE x0 + sizeCo x1
sizeE (I.ECoAppR x0 x1) = 1 + sizeE x0 + sizeRCo x1
sizeE (I.ECast x0 x1) = 1 + sizeE x0 + sizeCo x1
sizeE (I.ECastR x0 x1) = 1 + sizeE x0 + sizeRCo x1
sizeE (I.ECon _ _ x2 _ x4 x5 x6) = 1 + sizeTys x2 + sizeTys x4 + sizeRArgs x5 + sizeEs x6
sizeE (I.ECaseLit x0 x1 _ x3 x4) = 1 + sizeE x0 + sizeTy x1 + sizeEs x3 + sizeE x4
sizeE (I.ECase x0 x1 x2) = 1 + sizeE x0 + sizeTy x1 + sizeEs x2
sizeE (I.ECaseMatch x0 x1 x2 x3) = 1 + sizeE x0 + sizeTy x1 + sizeE x2 + sizeE x3
sizeE (I.ECaseR x0 x1 x2 x3 x4) = 1 + sizeTy x0 + sizeE x1 + sizeCo x2 + sizeTy x3 + sizeEs x4
sizeE (I.ELet x0 x1 x2) = 1 + sizeTy x0 + sizeE x1 + sizeE x2
sizeE (I.EFix x0 x1) = 1 + sizeTy x0 + sizeE x1
sizeE (I.ELit _) = 1
sizeE (I.ETy x0) = 1 + sizeTy x0
sizeE (I.EAbsurd x0 x1) = 1 + sizeTy x0 + sizeCo x1

-- | A scoped List Expr together with its raw projection.
type ScopedEs :: Nat -> Nat -> List Expr -> Type
type ScopedEs d n = I.ImageEs (I.Bounds d n)

-- | Check the scope of a raw List Expr.
checkScopedEs :: foreach (d :: Nat) (n :: Nat) (t :: List Expr) -> Maybe (ScopedEs d n t)
checkScopedEs = I.elaborateEs

-- | Force the checked List Expr and its equality proof.
scopedEsSize :: ScopedEs d n t -> Int
scopedEsSize (I.ImageEs (Is t) Refl) = sizeEs t

sizeEs :: List (I.Expr s) -> Int
sizeEs [] = 1
sizeEs (x : xs) = 1 + sizeE x + sizeEs xs
