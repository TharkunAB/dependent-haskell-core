{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | A raw term has a finite image exactly when shifting at its bound leaves it
unchanged.

All structural fixed-point and recovery proofs transport generically from
"DHCore.Dep.Indexed.Desc" through "DHCore.Dep.Indexed.View". See Note
[Scope-indexed Desc transport] in "DHCore.Dep.Indexed.Desc".
-}
module DHCore.Dep.Indexed.Fixed (
    fixedIndex,
    fixedBoundIndex,
    noSuccessor,
    recoverIndex,
    recoverSucc,
    fixedBoundK,
    fixedBoundKCo,
    fixedBoundTy,
    fixedBoundCo,
    fixedBoundRCo,
    fixedBoundRArg,
    fixedBoundSizeOrd,
    fixedBoundSizeSub,
    fixedBoundE,
    fixedBoundTys,
    fixedBoundCos,
    fixedBoundRArgs,
    fixedBoundEs,
    fixedK,
    fixedKCo,
    fixedTy,
    fixedCo,
    fixedRCo,
    fixedRArg,
    fixedSizeOrd,
    fixedSizeSub,
    fixedE,
    fixedTys,
    fixedCos,
    fixedRArgs,
    fixedEs,
    recoverK,
    recoverKCo,
    recoverTy,
    recoverCo,
    recoverRCo,
    recoverRArg,
    recoverSizeOrd,
    recoverSizeSub,
    recoverE,
    recoverTys,
    recoverCos,
    recoverRArgs,
    recoverEs,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Desc (
    fixedBoundIndex,
    fixedIndex,
    noSuccessor,
    recoverIndex,
    recoverSucc,
    sfixedBoundTm4,
    sfixedBoundTms4,
    srecoverTm4,
    srecoverTms4,
 )
import DHCore.Dep.Indexed.View (
    forgetToSDescCo,
    forgetToSDescCos,
    forgetToSDescE,
    forgetToSDescEs,
    forgetToSDescK,
    forgetToSDescKCo,
    forgetToSDescRArg,
    forgetToSDescRArgs,
    forgetToSDescRCo,
    forgetToSDescSizeOrd,
    forgetToSDescSizeSub,
    forgetToSDescTy,
    forgetToSDescTys,
    liftImageCo,
    liftImageCos,
    liftImageE,
    liftImageEs,
    liftImageK,
    liftImageKCo,
    liftImageRArg,
    liftImageRArgs,
    liftImageRCo,
    liftImageSizeOrd,
    liftImageSizeSub,
    liftImageTy,
    liftImageTys,
    toSDescCo (..),
    toSDescCos (..),
    toSDescE (..),
    toSDescEs (..),
    toSDescK (..),
    toSDescKCo (..),
    toSDescRArg (..),
    toSDescRArgs (..),
    toSDescRCo (..),
    toSDescSizeOrd (..),
    toSDescSizeSub (..),
    toSDescTy (..),
    toSDescTys (..),
 )
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Syntax.Desc (
    toDescCo (..),
    toDescCoInj,
    toDescCos (..),
    toDescCosInj,
    toDescE (..),
    toDescEInj,
    toDescEs (..),
    toDescEsInj,
    toDescK (..),
    toDescKCo (..),
    toDescKCoInj,
    toDescKInj,
    toDescRArg (..),
    toDescRArgInj,
    toDescRArgs (..),
    toDescRArgsInj,
    toDescRCo (..),
    toDescRCoInj,
    toDescSizeOrd (..),
    toDescSizeOrdInj,
    toDescSizeSub (..),
    toDescSizeSubInj,
    toDescTy (..),
    toDescTyInj,
    toDescTys (..),
    toDescTysInj,
 )
import DHCore.Dep.Syntax.DescLaws (
    toShiftCo,
    toShiftCos,
    toShiftE,
    toShiftEs,
    toShiftK,
    toShiftKCo,
    toShiftRArg,
    toShiftRArgs,
    toShiftRCo,
    toShiftSizeOrd,
    toShiftSizeSub,
    toShiftTy,
    toShiftTys,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Weakening at the scope boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An index below the cutoff stays fixed. Every index at or above it
increases by one. Under a binder, both the scope and the cutoff increase.
The generic inductions in "DHCore.Dep.Indexed.Desc" transport this fact
through every syntax constructor. Their conclusions also apply to terms
with unchecked annotations. They require no typing or well-formed
signature premise.
-}

-- | A 'R.Kind' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundK :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: Kind (Bounds d n)) -> R.shiftKind n (forgetK v) :~: forgetK v
fixedBoundK d n le v =
    toDescKInj (R.shiftKind n (forgetK v)) (forgetK v) $
        case toShiftK n (forgetK v) of
            Refl -> case forgetToSDescK v of
                Refl -> sfixedBoundTm4 d n le (toSDescK v)

-- | A 'R.KCo' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundKCo :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: KCo (Bounds d n)) -> R.shiftKCo n (forgetKCo v) :~: forgetKCo v
fixedBoundKCo d n le v =
    toDescKCoInj (R.shiftKCo n (forgetKCo v)) (forgetKCo v) $
        case toShiftKCo n (forgetKCo v) of
            Refl -> case forgetToSDescKCo v of
                Refl -> sfixedBoundTm4 d n le (toSDescKCo v)

-- | A 'R.Ty' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundTy :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: Ty (Bounds d n)) -> R.shiftTy n (forgetTy v) :~: forgetTy v
fixedBoundTy d n le v =
    toDescTyInj (R.shiftTy n (forgetTy v)) (forgetTy v) $
        case toShiftTy n (forgetTy v) of
            Refl -> case forgetToSDescTy v of
                Refl -> sfixedBoundTm4 d n le (toSDescTy v)

-- | A 'R.Co' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundCo :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: Co (Bounds d n)) -> R.shiftCo n (forgetCo v) :~: forgetCo v
fixedBoundCo d n le v =
    toDescCoInj (R.shiftCo n (forgetCo v)) (forgetCo v) $
        case toShiftCo n (forgetCo v) of
            Refl -> case forgetToSDescCo v of
                Refl -> sfixedBoundTm4 d n le (toSDescCo v)

-- | A 'R.RCo' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundRCo :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: RCo (Bounds d n)) -> R.shiftRCo n (forgetRCo v) :~: forgetRCo v
fixedBoundRCo d n le v =
    toDescRCoInj (R.shiftRCo n (forgetRCo v)) (forgetRCo v) $
        case toShiftRCo n (forgetRCo v) of
            Refl -> case forgetToSDescRCo v of
                Refl -> sfixedBoundTm4 d n le (toSDescRCo v)

-- | A 'R.RArg' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundRArg :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: RArg (Bounds d n)) -> R.shiftRArg n (forgetRArg v) :~: forgetRArg v
fixedBoundRArg d n le v =
    toDescRArgInj (R.shiftRArg n (forgetRArg v)) (forgetRArg v) $
        case toShiftRArg n (forgetRArg v) of
            Refl -> case forgetToSDescRArg v of
                Refl -> sfixedBoundTm4 d n le (toSDescRArg v)

-- | A 'R.SizeOrdEv' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundSizeOrd :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: SizeOrdEv (Bounds d n)) -> R.shiftSizeOrd n (forgetSizeOrd v) :~: forgetSizeOrd v
fixedBoundSizeOrd d n le v =
    toDescSizeOrdInj (R.shiftSizeOrd n (forgetSizeOrd v)) (forgetSizeOrd v) $
        case toShiftSizeOrd n (forgetSizeOrd v) of
            Refl -> case forgetToSDescSizeOrd v of
                Refl -> sfixedBoundTm4 d n le (toSDescSizeOrd v)

-- | A 'R.SizeSubEv' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundSizeSub :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: SizeSubEv (Bounds d n)) -> R.shiftSizeSub n (forgetSizeSub v) :~: forgetSizeSub v
fixedBoundSizeSub d n le v =
    toDescSizeSubInj (R.shiftSizeSub n (forgetSizeSub v)) (forgetSizeSub v) $
        case toShiftSizeSub n (forgetSizeSub v) of
            Refl -> case forgetToSDescSizeSub v of
                Refl -> sfixedBoundTm4 d n le (toSDescSizeSub v)

-- | A 'R.Expr' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundE :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: Expr (Bounds d n)) -> R.shiftE n (forgetE v) :~: forgetE v
fixedBoundE d n le v =
    toDescEInj (R.shiftE n (forgetE v)) (forgetE v) $
        case toShiftE n (forgetE v) of
            Refl -> case forgetToSDescE v of
                Refl -> sfixedBoundTm4 d n le (toSDescE v)

-- | A 'List R.Ty' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundTys :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: List (Ty (Bounds d n))) -> R.shiftTys n (forgetTys v) :~: forgetTys v
fixedBoundTys d n le v =
    toDescTysInj (R.shiftTys n (forgetTys v)) (forgetTys v) $
        case toShiftTys n (forgetTys v) of
            Refl -> case forgetToSDescTys v of
                Refl -> sfixedBoundTms4 d n le (toSDescTys v)

-- | A 'List R.Co' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundCos :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: List (Co (Bounds d n))) -> R.shiftCos n (forgetCos v) :~: forgetCos v
fixedBoundCos d n le v =
    toDescCosInj (R.shiftCos n (forgetCos v)) (forgetCos v) $
        case toShiftCos n (forgetCos v) of
            Refl -> case forgetToSDescCos v of
                Refl -> sfixedBoundTms4 d n le (toSDescCos v)

-- | A 'List R.RArg' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundRArgs :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: List (RArg (Bounds d n))) -> R.shiftRArgs n (forgetRArgs v) :~: forgetRArgs v
fixedBoundRArgs d n le v =
    toDescRArgsInj (R.shiftRArgs n (forgetRArgs v)) (forgetRArgs v) $
        case toShiftRArgs n (forgetRArgs v) of
            Refl -> case forgetToSDescRArgs v of
                Refl -> sfixedBoundTms4 d n le (toSDescRArgs v)

-- | A 'List R.Expr' scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@.
fixedBoundEs :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: List (Expr (Bounds d n))) -> R.shiftEs n (forgetEs v) :~: forgetEs v
fixedBoundEs d n le v =
    toDescEsInj (R.shiftEs n (forgetEs v)) (forgetEs v) $
        case toShiftEs n (forgetEs v) of
            Refl -> case forgetToSDescEs v of
                Refl -> sfixedBoundTms4 d n le (toSDescEs v)

-- | A bounded 'R.Kind' is fixed by weakening at its boundary.
fixedK :: foreach (n :: Nat) (v :: Kind (Bounds n n)) -> R.shiftKind n (forgetK v) :~: forgetK v
fixedK n = fixedBoundK n n (leRefl n)

-- | A bounded 'R.KCo' is fixed by weakening at its boundary.
fixedKCo :: foreach (n :: Nat) (v :: KCo (Bounds n n)) -> R.shiftKCo n (forgetKCo v) :~: forgetKCo v
fixedKCo n = fixedBoundKCo n n (leRefl n)

-- | A bounded 'R.Ty' is fixed by weakening at its boundary.
fixedTy :: foreach (n :: Nat) (v :: Ty (Bounds n n)) -> R.shiftTy n (forgetTy v) :~: forgetTy v
fixedTy n = fixedBoundTy n n (leRefl n)

-- | A bounded 'R.Co' is fixed by weakening at its boundary.
fixedCo :: foreach (n :: Nat) (v :: Co (Bounds n n)) -> R.shiftCo n (forgetCo v) :~: forgetCo v
fixedCo n = fixedBoundCo n n (leRefl n)

-- | A bounded 'R.RCo' is fixed by weakening at its boundary.
fixedRCo :: foreach (n :: Nat) (v :: RCo (Bounds n n)) -> R.shiftRCo n (forgetRCo v) :~: forgetRCo v
fixedRCo n = fixedBoundRCo n n (leRefl n)

-- | A bounded 'R.RArg' is fixed by weakening at its boundary.
fixedRArg :: foreach (n :: Nat) (v :: RArg (Bounds n n)) -> R.shiftRArg n (forgetRArg v) :~: forgetRArg v
fixedRArg n = fixedBoundRArg n n (leRefl n)

-- | A bounded 'R.SizeOrdEv' is fixed by weakening at its boundary.
fixedSizeOrd :: foreach (n :: Nat) (v :: SizeOrdEv (Bounds n n)) -> R.shiftSizeOrd n (forgetSizeOrd v) :~: forgetSizeOrd v
fixedSizeOrd n = fixedBoundSizeOrd n n (leRefl n)

-- | A bounded 'R.SizeSubEv' is fixed by weakening at its boundary.
fixedSizeSub :: foreach (n :: Nat) (v :: SizeSubEv (Bounds n n)) -> R.shiftSizeSub n (forgetSizeSub v) :~: forgetSizeSub v
fixedSizeSub n = fixedBoundSizeSub n n (leRefl n)

-- | A bounded 'R.Expr' is fixed by weakening at its boundary.
fixedE :: foreach (n :: Nat) (v :: Expr (Bounds n n)) -> R.shiftE n (forgetE v) :~: forgetE v
fixedE n = fixedBoundE n n (leRefl n)

-- | A bounded 'List R.Ty' is fixed by weakening at its boundary.
fixedTys :: foreach (n :: Nat) (v :: List (Ty (Bounds n n))) -> R.shiftTys n (forgetTys v) :~: forgetTys v
fixedTys n = fixedBoundTys n n (leRefl n)

-- | A bounded 'List R.Co' is fixed by weakening at its boundary.
fixedCos :: foreach (n :: Nat) (v :: List (Co (Bounds n n))) -> R.shiftCos n (forgetCos v) :~: forgetCos v
fixedCos n = fixedBoundCos n n (leRefl n)

-- | A bounded 'List R.RArg' is fixed by weakening at its boundary.
fixedRArgs :: foreach (n :: Nat) (v :: List (RArg (Bounds n n))) -> R.shiftRArgs n (forgetRArgs v) :~: forgetRArgs v
fixedRArgs n = fixedBoundRArgs n n (leRefl n)

-- | A bounded 'List R.Expr' is fixed by weakening at its boundary.
fixedEs :: foreach (n :: Nat) (v :: List (Expr (Bounds n n))) -> R.shiftEs n (forgetEs v) :~: forgetEs v
fixedEs n = fixedBoundEs n n (leRefl n)

-- | Reconstruct the finite image of a fixed 'R.Kind'.
recoverK :: foreach (n :: Nat) (x :: R.Kind) -> R.shiftKind n x :~: x -> ImageK (Bounds n n) x
recoverK n x eq = liftImageK x (srecoverTm4 n (toDescK x) (case eq of Refl -> case toShiftK n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'R.KCo'.
recoverKCo :: foreach (n :: Nat) (x :: R.KCo) -> R.shiftKCo n x :~: x -> ImageKCo (Bounds n n) x
recoverKCo n x eq = liftImageKCo x (srecoverTm4 n (toDescKCo x) (case eq of Refl -> case toShiftKCo n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'R.Ty'.
recoverTy :: foreach (n :: Nat) (x :: R.Ty) -> R.shiftTy n x :~: x -> ImageTy (Bounds n n) x
recoverTy n x eq = liftImageTy x (srecoverTm4 n (toDescTy x) (case eq of Refl -> case toShiftTy n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'R.Co'.
recoverCo :: foreach (n :: Nat) (x :: R.Co) -> R.shiftCo n x :~: x -> ImageCo (Bounds n n) x
recoverCo n x eq = liftImageCo x (srecoverTm4 n (toDescCo x) (case eq of Refl -> case toShiftCo n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'R.RCo'.
recoverRCo :: foreach (n :: Nat) (x :: R.RCo) -> R.shiftRCo n x :~: x -> ImageRCo (Bounds n n) x
recoverRCo n x eq = liftImageRCo x (srecoverTm4 n (toDescRCo x) (case eq of Refl -> case toShiftRCo n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'R.RArg'.
recoverRArg :: foreach (n :: Nat) (x :: R.RArg) -> R.shiftRArg n x :~: x -> ImageRArg (Bounds n n) x
recoverRArg n x eq = liftImageRArg x (srecoverTm4 n (toDescRArg x) (case eq of Refl -> case toShiftRArg n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'R.SizeOrdEv'.
recoverSizeOrd :: foreach (n :: Nat) (x :: R.SizeOrdEv) -> R.shiftSizeOrd n x :~: x -> ImageSizeOrd (Bounds n n) x
recoverSizeOrd n x eq = liftImageSizeOrd x (srecoverTm4 n (toDescSizeOrd x) (case eq of Refl -> case toShiftSizeOrd n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'R.SizeSubEv'.
recoverSizeSub :: foreach (n :: Nat) (x :: R.SizeSubEv) -> R.shiftSizeSub n x :~: x -> ImageSizeSub (Bounds n n) x
recoverSizeSub n x eq = liftImageSizeSub x (srecoverTm4 n (toDescSizeSub x) (case eq of Refl -> case toShiftSizeSub n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'R.Expr'.
recoverE :: foreach (n :: Nat) (x :: R.Expr) -> R.shiftE n x :~: x -> ImageE (Bounds n n) x
recoverE n x eq = liftImageE x (srecoverTm4 n (toDescE x) (case eq of Refl -> case toShiftE n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'List R.Ty'.
recoverTys :: foreach (n :: Nat) (x :: List R.Ty) -> R.shiftTys n x :~: x -> ImageTys (Bounds n n) x
recoverTys n x eq = liftImageTys x (srecoverTms4 n (toDescTys x) (case eq of Refl -> case toShiftTys n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'List R.Co'.
recoverCos :: foreach (n :: Nat) (x :: List R.Co) -> R.shiftCos n x :~: x -> ImageCos (Bounds n n) x
recoverCos n x eq = liftImageCos x (srecoverTms4 n (toDescCos x) (case eq of Refl -> case toShiftCos n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'List R.RArg'.
recoverRArgs :: foreach (n :: Nat) (x :: List R.RArg) -> R.shiftRArgs n x :~: x -> ImageRArgs (Bounds n n) x
recoverRArgs n x eq = liftImageRArgs x (srecoverTms4 n (toDescRArgs x) (case eq of Refl -> case toShiftRArgs n x of Refl -> Refl))

-- | Reconstruct the finite image of a fixed 'List R.Expr'.
recoverEs :: foreach (n :: Nat) (x :: List R.Expr) -> R.shiftEs n x :~: x -> ImageEs (Bounds n n) x
recoverEs n x eq = liftImageEs x (srecoverTms4 n (toDescEs x) (case eq of Refl -> case toShiftEs n x of Refl -> Refl))
