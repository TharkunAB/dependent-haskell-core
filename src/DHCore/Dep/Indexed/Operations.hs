{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Bounded weakening, substitution, and reflection, with their raw de Bruijn
equations.

Structural shifting and substitution transport generically from
"DHCore.Dep.Indexed.Desc" through "DHCore.Dep.Indexed.View". See Note
[Scope-indexed Desc transport] in "DHCore.Dep.Indexed.Desc".
-}
module DHCore.Dep.Indexed.Operations (
    -- * Simultaneous replacements and reflection
    Replacement (..),
    forgetReplacement (..),
    underBinder (..),
    forgetPosition (..),
    forgetThick,
    forgetUnderBinder,
    reflect (..),
    reflects (..),
    reflectConFlag (..),
    reflectCon (..),
    forgetReflectFlag,
    forgetReflectCon,
    forgetReflect,
    forgetReflects,
    cohReplacement (..),
    cohEvidence (..),
    forgetCohEvidence,
    forgetCohReplacement,
    replaceTy (..),
    forgetReplaceTy,
    replaceCo (..),
    forgetReplaceCo,
    replaceRCo (..),
    forgetReplaceRCo,
    replaceE (..),
    forgetReplaceE,
    replaceSizeOrd (..),
    forgetReplaceSizeOrd,
    replaceSizeSub (..),
    forgetReplaceSizeSub,
    toSRepl4 (..),

    -- * Bounded weakening
    shiftK,
    shiftKCo,
    shiftTy,
    shiftCo,
    shiftRCo,
    shiftRArg,
    shiftSubMultCo,
    shiftSizeOrd,
    shiftSizeSub,
    shiftE,
    shiftTys,
    shiftCos,
    shiftRArgs,
    shiftEs,
    forgetShiftK,
    forgetShiftKCo,
    forgetShiftTy,
    forgetShiftCo,
    forgetShiftRCo,
    forgetShiftRArg,
    forgetShiftSubMultCo,
    forgetShiftSizeOrd,
    forgetShiftSizeSub,
    forgetShiftE,
    forgetShiftTys,
    forgetShiftCos,
    forgetShiftRArgs,
    forgetShiftEs,

    -- * Bounded substitution
    substK (..),
    substKCo (..),
    substTy (..),
    substCo (..),
    substRCo (..),
    substRArg (..),
    substSubMultCo (..),
    substSizeOrd (..),
    substSizeSub (..),
    substE (..),
    substTys (..),
    substCos (..),
    substRArgs (..),
    substEs (..),
    forgetSubstK,
    forgetSubstKCo,
    forgetSubstTy,
    forgetSubstCo,
    forgetSubstRCo,
    forgetSubstRArg,
    forgetSubstSubMultCo,
    forgetSubstSizeOrd,
    forgetSubstSizeSub,
    forgetSubstE,
    forgetSubstTys,
    forgetSubstCos,
    forgetSubstRArgs,
    forgetSubstEs,
) where

import DHCore.Dep.Desc (Arg4 (..), Repl4 (..), Tm4 (..), VarSort (..))
import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Desc (
    SArg4 (..),
    SRepl4 (..),
    STm4 (..),
    forgetPosition (..),
    forgetRepl4 (..),
    forgetSShiftTm4,
    forgetSShiftTms4,
    forgetSSubstTm4,
    forgetSSubstTms4,
    forgetThick,
    sshiftTm4 (..),
    sshiftTms4 (..),
    ssubstTm4 (..),
    ssubstTms4 (..),
 )
import DHCore.Dep.Indexed.View (
    ArgNode (..),
    Node (..),
    SArgNode (..),
    SNode (..),
    forgetFromSDescCo,
    forgetFromSDescCos,
    forgetFromSDescE,
    forgetFromSDescEs,
    forgetFromSDescK,
    forgetFromSDescKCo,
    forgetFromSDescRArg,
    forgetFromSDescRArgs,
    forgetFromSDescRCo,
    forgetFromSDescSizeOrd,
    forgetFromSDescSizeSub,
    forgetFromSDescSubMultCo,
    forgetFromSDescTy,
    forgetFromSDescTys,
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
    forgetToSDescSubMultCo,
    forgetToSDescTy,
    forgetToSDescTys,
    fromDescNodeToCo,
    fromDescNodeToCos,
    fromDescNodeToE,
    fromDescNodeToEs,
    fromDescNodeToK,
    fromDescNodeToKCo,
    fromDescNodeToRArg,
    fromDescNodeToRArgs,
    fromDescNodeToRCo,
    fromDescNodeToSizeOrd,
    fromDescNodeToSizeSub,
    fromDescNodeToSubMultCo,
    fromDescNodeToTy,
    fromDescNodeToTys,
    fromSDescCo (..),
    fromSDescCos (..),
    fromSDescE (..),
    fromSDescEs (..),
    fromSDescK (..),
    fromSDescKCo (..),
    fromSDescRArg (..),
    fromSDescRArgs (..),
    fromSDescRCo (..),
    fromSDescSizeOrd (..),
    fromSDescSizeSub (..),
    fromSDescSubMultCo (..),
    fromSDescTy (..),
    fromSDescTys (..),
    shiftCo (..),
    shiftCos (..),
    shiftE (..),
    shiftEs (..),
    shiftK (..),
    shiftKCo (..),
    shiftRArg (..),
    shiftRArgs (..),
    shiftRCo (..),
    shiftSizeOrd (..),
    shiftSizeSub (..),
    shiftSubMultCo (..),
    shiftTy (..),
    shiftTys (..),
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
    toSDescSubMultCo (..),
    toSDescTy (..),
    toSDescTys (..),
 )
import DHCore.Dep.Prim
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Syntax.Desc (SynTag (..), toDescRepl (..))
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
    toShiftSubMultCo,
    toShiftTy,
    toShiftTys,
    toSubstCo,
    toSubstCos,
    toSubstE,
    toSubstEs,
    toSubstK,
    toSubstKCo,
    toSubstRArg,
    toSubstRArgs,
    toSubstRCo,
    toSubstSizeOrd,
    toSubstSizeSub,
    toSubstSubMultCo,
    toSubstTy,
    toSubstTys,
 )
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Cutoffs of a bounded telescope]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The coercion prefix and the full context have different bounds. Each
cutoff fits its own bound. The projection laws identify the numerical
positions of both cutoffs. A local binder increments both positions.

The structural shift and subst operations are exported without @(..)@ so
downstream source tables (such as 'DHCore.Dep.Indexed.Context.weakenEntry')
do not pull internal descriptor datatypes into their public source-table
closure. All callers transport equations via 'forgetShift*' and
'forgetSubst*'.
-}

-- | The three replacements at a common target scope.
data Replacement (s :: Scope) = Replacement (Ty s) (RArg s) (Expr s)

-- | Forget all finite bounds in a simultaneous replacement.
forgetReplacement :: forall {s :: Scope}. Replacement s -> R.Repl
forgetReplacement (Replacement a co e) = R.Repl (forgetTy a) (forgetRArg co) (forgetE e)

-- | Move a replacement under a new local binder.
underBinder :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> Replacement (Bounds (Succ d) (Succ n))
underBinder (Replacement a co e) = Replacement (shiftTy FZ FZ a) (shiftRArg FZ FZ co) (shiftE FZ FZ e)

-- | Moving a replacement under a binder commutes with forgetting bounds.
forgetUnderBinder :: forall {d :: Nat} {n :: Nat}. foreach (s :: Replacement (Bounds d n)) -> forgetReplacement (underBinder s) :~: R.shiftRepl Zero (forgetReplacement s)
forgetUnderBinder (Replacement a co e) = case forgetShiftTy FZ FZ Refl a of
    Refl -> case forgetShiftRArg FZ FZ Refl co of
        Refl -> case forgetShiftE FZ FZ Refl e of Refl -> Refl

-- | The type denoted by an expression in the same telescope.
reflect :: forall {d :: Nat} {n :: Nat}. Expr (Bounds d n) -> Ty (Bounds d n)
reflect (EVar i) = TVar i
reflect (EMatch x0) = TTm (EMatch x0)
reflect EMultOne = TMultOne
reflect EMultMany = TMultMany
reflect (EMultMul x0 x1) = TMultMul (reflect x0) (reflect x1)
reflect ESize0 = TSize0
reflect (ESizeUp x0) = TSizeUp (reflect x0)
reflect (ESizeMax x0 x1) = TSizeMax (reflect x0) (reflect x1)
reflect (ESizeFin x0) = TSizeFin (reflect x0)
reflect ESizeInfty = TSizeInfty
reflect (ELam x0 x1 x2 x3) = TTm (ELam x0 x1 x2 x3)
reflect (ELamR x0 x1 x2 x3 x4) = TTm (ELamR x0 x1 x2 x3 x4)
reflect (EIntAdd w a b) = TTm (EIntAdd w a b)
reflect (ESolo e) = TTm (ESolo e)
reflect (ECaseSolo e arm) = TTm (ECaseSolo e arm)
reflect (EApp x0 x1) = TTm (EApp x0 x1)
reflect (ETLam x0 x1 x2) = TTm (ETLam x0 x1 x2)
reflect (ETApp x0 x1) = TTm (ETApp x0 x1)
reflect (ECoLam x0 x1 x2) = TTm (ECoLam x0 x1 x2)
reflect (ECoLamR x0 x1 x2) = TTm (ECoLamR x0 x1 x2)
reflect (EPack x0 x1 x2) = TTm (EPack x0 x1 x2)
reflect (EUnpack x0 x1 x2 x3 x4) = TTm (EUnpack x0 x1 x2 x3 x4)
reflect (EObservedCase x0 x1 x2 x3 x4) = TTm (EObservedCase x0 x1 x2 x3 x4)
reflect (EObservedField x0 x1 x2) = TTm (EObservedField x0 x1 x2)
reflect (EPrivateField x0 x1 x2) = TTm (EPrivateField x0 x1 x2)
reflect (EUnpackNested x0 x1 x2 x3) = TTm (EUnpackNested x0 x1 x2 x3)
reflect (EUnpackCase x0 x1 x2 x3) = TTm (EUnpackCase x0 x1 x2 x3)
reflect (EUnpackPack x0 x1 x2 x3 x4) = TTm (EUnpackPack x0 x1 x2 x3 x4)
reflect (ECoApp x0 x1) = TTm (ECoApp x0 x1)
reflect (ECoAppR x0 x1) = TTm (ECoAppR x0 x1)
reflect (ECast x0 x1) = TTm (ECast x0 x1)
reflect (ECastR x0 x1) = TTm (ECastR x0 x1)
reflect (ESubMult x0 x1) = TTm (ESubMult x0 x1)
reflect (ESizeOrdLam x0 x1) = TTm (ESizeOrdLam x0 x1)
reflect (ESizeSubLam x0 x1 x2) = TTm (ESizeSubLam x0 x1 x2)
reflect (ESizeOrdApp x0 x1) = TTm (ESizeOrdApp x0 x1)
reflect (ESizeSubApp x0 x1) = TTm (ESizeSubApp x0 x1)
reflect (EDelay s x0 x1 x2) = TTm (EDelay s x0 x1 x2)
reflect (EForce x0 x1 x2) = TTm (EForce x0 x1 x2)
reflect (ECoerceSize x0 x1) = TTm (ECoerceSize x0 x1)
reflect (ECon x0 x1 x2 x3 x4 x5 x6) = reflectCon x0 x1 x2 x3 x4 x5 x6
reflect (ECaseLit x0 x1 x2 x3 x4) = TTm (ECaseLit x0 x1 x2 x3 x4)
reflect (ECase x0 x1 x2 x3) = TTm (ECase x0 x1 x2 x3)
reflect (ECaseMatch x0 x1 x2 x3) = TTm (ECaseMatch x0 x1 x2 x3)
reflect (ECaseR x0 x1 x2 x3 x4 x5) = TTm (ECaseR x0 x1 x2 x3 x4 x5)
reflect (ELet x0 x1 x2 x3) = TTm (ELet x0 x1 x2 x3)
reflect (EFix x0 x1) = TTm (EFix x0 x1)
reflect (ELit x0) = TTm (ELit x0)
reflect (ETy x0) = x0
reflect (EAbsurd x0 x1) = TTm (EAbsurd x0 x1)

-- | Reflect each argument of an ordinary constructor.
reflects :: forall {d :: Nat} {n :: Nat}. List (Expr (Bounds d n)) -> List (Ty (Bounds d n))
reflects [] = []
reflects (e : es) = reflect e : reflects es

-- | Reflect a constructor with ordinary fields.
reflectConFlag :: forall {d :: Nat} {n :: Nat}. Bool -> Nat -> Nat -> List (Ty (Bounds d n)) -> List R.SlotTag -> List (Expr (Bounds d n)) -> Ty (Bounds d n)
reflectConFlag True d i ts _ es = TPro d i ts (reflects es)
reflectConFlag False d i ts ord es = TTm (ECon d i ts ord [] [] es)

-- | Use the raw slot-tag test to select the promoted constructor form.
reflectCon :: forall {d :: Nat} {n :: Nat}. Nat -> Nat -> List (Ty (Bounds d n)) -> List R.SlotTag -> List (Ty (Bounds d n)) -> List (RArg (Bounds d n)) -> List (Expr (Bounds d n)) -> Ty (Bounds d n)
reflectCon d i ts ord [] [] es = reflectConFlag (R.allTagTmLen ord (forgetEs es)) d i ts ord es
reflectCon d i ts ord (x : xs) kos es = TTm (ECon d i ts ord (x : xs) kos es)
reflectCon d i ts ord [] (k : kos) es = TTm (ECon d i ts ord [] (k : kos) es)

-- | Reflect before or after forgetting the bounds of a constructor.
forgetReflectFlag :: forall {d :: Nat} {n :: Nat}. foreach (f :: Bool) (j :: Nat) (i :: Nat) (ts :: List (Ty (Bounds d n))) (ord :: List R.SlotTag) (es :: List (Expr (Bounds d n))) -> forgetTy (reflectConFlag f j i ts ord es) :~: R.reflectConFlag f j i (forgetTys ts) ord (forgetEs es)
forgetReflectFlag True _ _ _ _ es = case forgetReflects es of Refl -> Refl
forgetReflectFlag False _ _ _ _ _ = Refl

-- | Bounded constructor reflection projects to raw constructor reflection.
forgetReflectCon :: forall {d :: Nat} {n :: Nat}. foreach (j :: Nat) (i :: Nat) (ts :: List (Ty (Bounds d n))) (ord :: List R.SlotTag) (xs :: List (Ty (Bounds d n))) (kos :: List (RArg (Bounds d n))) (es :: List (Expr (Bounds d n))) -> forgetTy (reflectCon j i ts ord xs kos es) :~: R.reflectCon j i (forgetTys ts) ord (forgetTys xs) (forgetRArgs kos) (forgetEs es)
forgetReflectCon d i ts ord [] [] es = forgetReflectFlag (R.allTagTmLen ord (forgetEs es)) d i ts ord es
forgetReflectCon _ _ _ _ (_ : _) _ _ = Refl
forgetReflectCon _ _ _ _ [] (_ : _) _ = Refl

-- | Reflecting an open expression commutes with erasing its bounds.
forgetReflect :: forall {d :: Nat} {n :: Nat}. foreach (e :: Expr (Bounds d n)) -> forgetTy (reflect e) :~: R.reflect (forgetE e)
forgetReflect (EVar _) = Refl
forgetReflect (EMatch _) = Refl
forgetReflect EMultOne = Refl
forgetReflect EMultMany = Refl
forgetReflect (EMultMul x0 x1) = case forgetReflect x0 of Refl -> case forgetReflect x1 of Refl -> Refl
forgetReflect ESize0 = Refl
forgetReflect (ESizeUp x0) = case forgetReflect x0 of Refl -> Refl
forgetReflect (ESizeMax x0 x1) = case forgetReflect x0 of Refl -> case forgetReflect x1 of Refl -> Refl
forgetReflect (ESizeFin x0) = case forgetReflect x0 of Refl -> Refl
forgetReflect ESizeInfty = Refl
forgetReflect (ELam _ _ _ _) = Refl
forgetReflect (ELamR _ _ _ _ _) = Refl
forgetReflect (EIntAdd _ _ _) = Refl
forgetReflect (ESolo _) = Refl
forgetReflect (ECaseSolo _ _) = Refl
forgetReflect (EApp _ _) = Refl
forgetReflect (ETLam _ _ _) = Refl
forgetReflect (ETApp _ _) = Refl
forgetReflect (ECoLam _ _ _) = Refl
forgetReflect (ECoLamR _ _ _) = Refl
forgetReflect (EPack _ _ _) = Refl
forgetReflect (EUnpack _ _ _ _ _) = Refl
forgetReflect (EObservedCase _ _ _ _ _) = Refl
forgetReflect (EObservedField _ _ _) = Refl
forgetReflect (EPrivateField _ _ _) = Refl
forgetReflect (EUnpackNested _ _ _ _) = Refl
forgetReflect (EUnpackCase _ _ _ _) = Refl
forgetReflect (EUnpackPack _ _ _ _ _) = Refl
forgetReflect (ECoApp _ _) = Refl
forgetReflect (ECoAppR _ _) = Refl
forgetReflect (ECast _ _) = Refl
forgetReflect (ECastR _ _) = Refl
forgetReflect (ESubMult _ _) = Refl
forgetReflect (ESizeOrdLam _ _) = Refl
forgetReflect (ESizeSubLam _ _ _) = Refl
forgetReflect (ESizeOrdApp _ _) = Refl
forgetReflect (ESizeSubApp _ _) = Refl
forgetReflect (EDelay _ _ _ _) = Refl
forgetReflect (EForce _ _ _) = Refl
forgetReflect (ECoerceSize _ _) = Refl
forgetReflect (ECon x0 x1 x2 x3 x4 x5 x6) = forgetReflectCon x0 x1 x2 x3 x4 x5 x6
forgetReflect (ECaseLit _ _ _ _ _) = Refl
forgetReflect (ECase _ _ _ _) = Refl
forgetReflect (ECaseMatch _ _ _ _) = Refl
forgetReflect (ECaseR _ _ _ _ _ _) = Refl
forgetReflect (ELet _ _ _ _) = Refl
forgetReflect (EFix _ _) = Refl
forgetReflect (ELit _) = Refl
forgetReflect (ETy _) = Refl
forgetReflect (EAbsurd _ _) = Refl

-- | Bounded list reflection commutes with erasing bounds.
forgetReflects :: forall {d :: Nat} {n :: Nat}. foreach (es :: List (Expr (Bounds d n))) -> forgetTys (reflects es) :~: R.reflects (forgetEs es)
forgetReflects [] = Refl
forgetReflects (e : es) = case forgetReflect e of Refl -> case forgetReflects es of Refl -> Refl

-- | A coherent replacement uses the same expression at its type and term positions.
cohReplacement :: forall {d :: Nat} {n :: Nat}. Co (Bounds d n) -> Expr (Bounds d n) -> Replacement (Bounds d n)
cohReplacement co e = Replacement (reflect e) (RANom co) e

-- | A coherent replacement retains the role of the supplied evidence.
cohEvidence :: forall {d :: Nat} {n :: Nat}. RArg (Bounds d n) -> Expr (Bounds d n) -> Replacement (Bounds d n)
cohEvidence w e = Replacement (reflect e) w e

-- | Forgetting a coherent replacement preserves its evidence role.
forgetCohEvidence :: forall {d :: Nat} {n :: Nat}. foreach (w :: RArg (Bounds d n)) (e :: Expr (Bounds d n)) -> forgetReplacement (cohEvidence w e) :~: R.cohEvidence (forgetRArg w) (forgetE e)
forgetCohEvidence _ e = case forgetReflect e of Refl -> Refl

-- | The bounded coherence constructor agrees with the raw constructor.
forgetCohReplacement :: forall {d :: Nat} {n :: Nat}. foreach (co :: Co (Bounds d n)) (e :: Expr (Bounds d n)) -> forgetReplacement (cohReplacement co e) :~: R.cohRepl (forgetCo co) (forgetE e)
forgetCohReplacement _ e = case forgetReflect e of Refl -> Refl

-- | Replace a removed Ty variable, or keep its adjusted position.
replaceTy :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> Maybe (Fin n) -> Ty (Bounds d n)
replaceTy (Replacement a _ _) Nothing = a
replaceTy _ (Just i) = TVar i

-- | The bounded replacement agrees with its raw variable equation.
forgetReplaceTy ::
    forall {d :: Nat} {n :: Nat}.
    foreach (s :: Replacement (Bounds d n)) (p :: Maybe (Fin n)) ->
    forgetTy (replaceTy s p) :~: R.substVar (forgetReplacement s) (forgetPosition p)
forgetReplaceTy (Replacement _ _ _) Nothing = Refl
forgetReplaceTy _ (Just _) = Refl

-- | Replace a removed Co variable, or keep its adjusted position.
replaceCo :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> Maybe (Fin d) -> Co (Bounds d n)
replaceCo (Replacement _ (RANom k) _) Nothing = k
replaceCo (Replacement _ (RARep _) _) Nothing = CoRefl (TAll R.ModeP (TTm (EMatch R.Unmatchable)) KType (TArr R.ModeP (TTm (EMatch R.Unmatchable)) TMultMany (TVar FZ) (TVar FZ)))
replaceCo (Replacement _ (RAPhant _ _) _) Nothing = CoRefl (TAll R.ModeP (TTm (EMatch R.Unmatchable)) KType (TArr R.ModeP (TTm (EMatch R.Unmatchable)) TMultMany (TVar FZ) (TVar FZ)))
replaceCo (Replacement _ (RASizeOrd _) _) Nothing = CoRefl (TAll R.ModeP (TTm (EMatch R.Unmatchable)) KType (TArr R.ModeP (TTm (EMatch R.Unmatchable)) TMultMany (TVar FZ) (TVar FZ)))
replaceCo (Replacement _ (RASizeSub _) _) Nothing = CoRefl (TAll R.ModeP (TTm (EMatch R.Unmatchable)) KType (TArr R.ModeP (TTm (EMatch R.Unmatchable)) TMultMany (TVar FZ) (TVar FZ)))
replaceCo _ (Just i) = CoVar i

-- | The bounded replacement agrees with its raw variable equation.
forgetReplaceCo ::
    forall {d :: Nat} {n :: Nat}.
    foreach (s :: Replacement (Bounds d n)) (p :: Maybe (Fin d)) ->
    forgetCo (replaceCo s p) :~: R.substCoVar (forgetReplacement s) (forgetPosition p)
forgetReplaceCo (Replacement _ (RANom _) _) Nothing = Refl
forgetReplaceCo (Replacement _ (RARep _) _) Nothing = Refl
forgetReplaceCo (Replacement _ (RAPhant _ _) _) Nothing = Refl
forgetReplaceCo (Replacement _ (RASizeOrd _) _) Nothing = Refl
forgetReplaceCo (Replacement _ (RASizeSub _) _) Nothing = Refl
forgetReplaceCo _ (Just _) = Refl

-- | Replace a removed RCo variable, or keep its adjusted position.
replaceRCo :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> Maybe (Fin d) -> RCo (Bounds d n)
replaceRCo (Replacement _ (RANom k) _) Nothing = RCoSub k
replaceRCo (Replacement _ (RARep r) _) Nothing = r
replaceRCo (Replacement _ (RAPhant _ _) _) Nothing = RCoSub (CoRefl (TAll R.ModeP (TTm (EMatch R.Unmatchable)) KType (TArr R.ModeP (TTm (EMatch R.Unmatchable)) TMultMany (TVar FZ) (TVar FZ))))
replaceRCo (Replacement _ (RASizeOrd _) _) Nothing = RCoSub (CoRefl (TAll R.ModeP (TTm (EMatch R.Unmatchable)) KType (TArr R.ModeP (TTm (EMatch R.Unmatchable)) TMultMany (TVar FZ) (TVar FZ))))
replaceRCo (Replacement _ (RASizeSub _) _) Nothing = RCoSub (CoRefl (TAll R.ModeP (TTm (EMatch R.Unmatchable)) KType (TArr R.ModeP (TTm (EMatch R.Unmatchable)) TMultMany (TVar FZ) (TVar FZ))))
replaceRCo _ (Just i) = RCoVar i

-- | The bounded replacement agrees with its raw variable equation.
forgetReplaceRCo ::
    forall {d :: Nat} {n :: Nat}.
    foreach (s :: Replacement (Bounds d n)) (p :: Maybe (Fin d)) ->
    forgetRCo (replaceRCo s p) :~: R.substRCoVar (forgetReplacement s) (forgetPosition p)
forgetReplaceRCo (Replacement _ (RANom _) _) Nothing = Refl
forgetReplaceRCo (Replacement _ (RARep _) _) Nothing = Refl
forgetReplaceRCo (Replacement _ (RAPhant _ _) _) Nothing = Refl
forgetReplaceRCo (Replacement _ (RASizeOrd _) _) Nothing = Refl
forgetReplaceRCo (Replacement _ (RASizeSub _) _) Nothing = Refl
forgetReplaceRCo _ (Just _) = Refl

-- | Replace a removed Expr variable, or keep its adjusted position.
replaceE :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> Maybe (Fin n) -> Expr (Bounds d n)
replaceE (Replacement _ _ a) Nothing = a
replaceE _ (Just i) = EVar i

-- | The bounded replacement agrees with its raw variable equation.
forgetReplaceE ::
    forall {d :: Nat} {n :: Nat}.
    foreach (s :: Replacement (Bounds d n)) (p :: Maybe (Fin n)) ->
    forgetE (replaceE s p) :~: R.substEVar (forgetReplacement s) (forgetPosition p)
forgetReplaceE (Replacement _ _ _) Nothing = Refl
forgetReplaceE _ (Just _) = Refl

-- | Replace a removed SizeOrdEv variable, or keep its adjusted position.
replaceSizeOrd :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> Maybe (Fin d) -> SizeOrdEv (Bounds d n)
replaceSizeOrd (Replacement _ (RASizeOrd ev) _) Nothing = ev
replaceSizeOrd (Replacement _ (RANom _) _) Nothing = SOrdReflLe R.SortSize TSize0
replaceSizeOrd (Replacement _ (RARep _) _) Nothing = SOrdReflLe R.SortSize TSize0
replaceSizeOrd (Replacement _ (RAPhant _ _) _) Nothing = SOrdReflLe R.SortSize TSize0
replaceSizeOrd (Replacement _ (RASizeSub _) _) Nothing = SOrdReflLe R.SortSize TSize0
replaceSizeOrd _ (Just i) = SOrdVar i

-- | The bounded replacement agrees with its raw variable equation.
forgetReplaceSizeOrd ::
    forall {d :: Nat} {n :: Nat}.
    foreach (s :: Replacement (Bounds d n)) (p :: Maybe (Fin d)) ->
    forgetSizeOrd (replaceSizeOrd s p) :~: R.substSizeOrdVar (forgetReplacement s) (forgetPosition p)
forgetReplaceSizeOrd (Replacement _ (RANom _) _) Nothing = Refl
forgetReplaceSizeOrd (Replacement _ (RARep _) _) Nothing = Refl
forgetReplaceSizeOrd (Replacement _ (RAPhant _ _) _) Nothing = Refl
forgetReplaceSizeOrd (Replacement _ (RASizeOrd _) _) Nothing = Refl
forgetReplaceSizeOrd (Replacement _ (RASizeSub _) _) Nothing = Refl
forgetReplaceSizeOrd _ (Just _) = Refl

-- | Replace a removed SizeSubEv variable, or keep its adjusted position.
replaceSizeSub :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> Maybe (Fin d) -> SizeSubEv (Bounds d n)
replaceSizeSub (Replacement _ (RASizeSub ev) _) Nothing = ev
replaceSizeSub (Replacement _ (RANom _) _) Nothing = SubRefl TSize
replaceSizeSub (Replacement _ (RARep _) _) Nothing = SubRefl TSize
replaceSizeSub (Replacement _ (RAPhant _ _) _) Nothing = SubRefl TSize
replaceSizeSub (Replacement _ (RASizeOrd _) _) Nothing = SubRefl TSize
replaceSizeSub _ (Just i) = SSubVar i

-- | The bounded replacement agrees with its raw variable equation.
forgetReplaceSizeSub ::
    forall {d :: Nat} {n :: Nat}.
    foreach (s :: Replacement (Bounds d n)) (p :: Maybe (Fin d)) ->
    forgetSizeSub (replaceSizeSub s p) :~: R.substSizeSubVar (forgetReplacement s) (forgetPosition p)
forgetReplaceSizeSub (Replacement _ (RANom _) _) Nothing = Refl
forgetReplaceSizeSub (Replacement _ (RARep _) _) Nothing = Refl
forgetReplaceSizeSub (Replacement _ (RAPhant _ _) _) Nothing = Refl
forgetReplaceSizeSub (Replacement _ (RASizeOrd _) _) Nothing = Refl
forgetReplaceSizeSub (Replacement _ (RASizeSub _) _) Nothing = Refl
forgetReplaceSizeSub _ (Just _) = Refl

-- | Embed a scoped replacement into 'SRepl4'.
toSRepl4 :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> SRepl4 SynTag (Bounds d n)
toSRepl4 (Replacement a w e) =
    SRepl4
        (toSDescTy a)
        (toSDescCo (replaceCo (Replacement a w e) Nothing))
        (toSDescRCo (replaceRCo (Replacement a w e) Nothing))
        (toSDescE e)
        (toSDescSizeOrd (replaceSizeOrd (Replacement a w e) Nothing))
        (toSDescSizeSub (replaceSizeSub (Replacement a w e) Nothing))

-- | Forgetting bounds commutes with 'toSRepl4'.
forgetToSRepl4 ::
    forall {d :: Nat} {n :: Nat}.
    foreach (s :: Replacement (Bounds d n)) ->
    forgetRepl4 (toSRepl4 s) :~: toDescRepl (forgetReplacement s)
forgetToSRepl4 (Replacement a (RANom k) e) =
    case forgetToSDescTy a of
        Refl -> case forgetToSDescCo k of
            Refl -> case forgetToSDescRCo (RCoSub k) of
                Refl -> case forgetToSDescE e of Refl -> Refl
forgetToSRepl4 (Replacement a (RARep r) e) =
    case forgetToSDescTy a of
        Refl -> case forgetToSDescRCo r of
            Refl -> case forgetToSDescE e of Refl -> Refl
forgetToSRepl4 (Replacement a (RAPhant _ _) e) =
    case forgetToSDescTy a of
        Refl -> case forgetToSDescE e of Refl -> Refl
forgetToSRepl4 (Replacement a (RASizeOrd ev) e) =
    case forgetToSDescTy a of
        Refl -> case forgetToSDescE e of
            Refl -> case forgetToSDescSizeOrd ev of Refl -> Refl
forgetToSRepl4 (Replacement a (RASizeSub ev) e) =
    case forgetToSDescTy a of
        Refl -> case forgetToSDescE e of
            Refl -> case forgetToSDescSizeSub ev of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftK :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: Kind (Bounds d n)) -> forgetK (shiftK c t v) :~: R.shiftKind (finToNat t) (forgetK v)
forgetShiftK c t Refl v =
    case forgetFromSDescK (sshiftTm4 c t (toSDescK v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescK v) of
            Refl -> case forgetToSDescK v of
                Refl -> case toShiftK (finToNat t) (forgetK v) of
                    Refl -> case fromDescNodeToK (R.shiftKind (finToNat t) (forgetK v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftKCo :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: KCo (Bounds d n)) -> forgetKCo (shiftKCo c t v) :~: R.shiftKCo (finToNat t) (forgetKCo v)
forgetShiftKCo c t Refl v =
    case forgetFromSDescKCo (sshiftTm4 c t (toSDescKCo v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescKCo v) of
            Refl -> case forgetToSDescKCo v of
                Refl -> case toShiftKCo (finToNat t) (forgetKCo v) of
                    Refl -> case fromDescNodeToKCo (R.shiftKCo (finToNat t) (forgetKCo v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftTy :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: Ty (Bounds d n)) -> forgetTy (shiftTy c t v) :~: R.shiftTy (finToNat t) (forgetTy v)
forgetShiftTy c t Refl v =
    case forgetFromSDescTy (sshiftTm4 c t (toSDescTy v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescTy v) of
            Refl -> case forgetToSDescTy v of
                Refl -> case toShiftTy (finToNat t) (forgetTy v) of
                    Refl -> case fromDescNodeToTy (R.shiftTy (finToNat t) (forgetTy v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftCo :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: Co (Bounds d n)) -> forgetCo (shiftCo c t v) :~: R.shiftCo (finToNat t) (forgetCo v)
forgetShiftCo c t Refl v =
    case forgetFromSDescCo (sshiftTm4 c t (toSDescCo v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescCo v) of
            Refl -> case forgetToSDescCo v of
                Refl -> case toShiftCo (finToNat t) (forgetCo v) of
                    Refl -> case fromDescNodeToCo (R.shiftCo (finToNat t) (forgetCo v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftRCo :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: RCo (Bounds d n)) -> forgetRCo (shiftRCo c t v) :~: R.shiftRCo (finToNat t) (forgetRCo v)
forgetShiftRCo c t Refl v =
    case forgetFromSDescRCo (sshiftTm4 c t (toSDescRCo v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescRCo v) of
            Refl -> case forgetToSDescRCo v of
                Refl -> case toShiftRCo (finToNat t) (forgetRCo v) of
                    Refl -> case fromDescNodeToRCo (R.shiftRCo (finToNat t) (forgetRCo v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftRArg :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: RArg (Bounds d n)) -> forgetRArg (shiftRArg c t v) :~: R.shiftRArg (finToNat t) (forgetRArg v)
forgetShiftRArg c t Refl v =
    case forgetFromSDescRArg (sshiftTm4 c t (toSDescRArg v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescRArg v) of
            Refl -> case forgetToSDescRArg v of
                Refl -> case toShiftRArg (finToNat t) (forgetRArg v) of
                    Refl -> case fromDescNodeToRArg (R.shiftRArg (finToNat t) (forgetRArg v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftSubMultCo :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: SubMultCo (Bounds d n)) -> forgetSubMultCo (shiftSubMultCo c t v) :~: R.shiftSubMultCo (finToNat t) (forgetSubMultCo v)
forgetShiftSubMultCo c t Refl v =
    case forgetFromSDescSubMultCo (sshiftTm4 c t (toSDescSubMultCo v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescSubMultCo v) of
            Refl -> case forgetToSDescSubMultCo v of
                Refl -> case toShiftSubMultCo (finToNat t) (forgetSubMultCo v) of
                    Refl -> case fromDescNodeToSubMultCo (R.shiftSubMultCo (finToNat t) (forgetSubMultCo v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftSizeOrd :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: SizeOrdEv (Bounds d n)) -> forgetSizeOrd (shiftSizeOrd c t v) :~: R.shiftSizeOrd (finToNat t) (forgetSizeOrd v)
forgetShiftSizeOrd c t Refl v =
    case forgetFromSDescSizeOrd (sshiftTm4 c t (toSDescSizeOrd v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescSizeOrd v) of
            Refl -> case forgetToSDescSizeOrd v of
                Refl -> case toShiftSizeOrd (finToNat t) (forgetSizeOrd v) of
                    Refl -> case fromDescNodeToSizeOrd (R.shiftSizeOrd (finToNat t) (forgetSizeOrd v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftSizeSub :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: SizeSubEv (Bounds d n)) -> forgetSizeSub (shiftSizeSub c t v) :~: R.shiftSizeSub (finToNat t) (forgetSizeSub v)
forgetShiftSizeSub c t Refl v =
    case forgetFromSDescSizeSub (sshiftTm4 c t (toSDescSizeSub v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescSizeSub v) of
            Refl -> case forgetToSDescSizeSub v of
                Refl -> case toShiftSizeSub (finToNat t) (forgetSizeSub v) of
                    Refl -> case fromDescNodeToSizeSub (R.shiftSizeSub (finToNat t) (forgetSizeSub v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftE :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: Expr (Bounds d n)) -> forgetE (shiftE c t v) :~: R.shiftE (finToNat t) (forgetE v)
forgetShiftE c t Refl v =
    case forgetFromSDescE (sshiftTm4 c t (toSDescE v)) of
        Refl -> case forgetSShiftTm4 c t Refl (toSDescE v) of
            Refl -> case forgetToSDescE v of
                Refl -> case toShiftE (finToNat t) (forgetE v) of
                    Refl -> case fromDescNodeToE (R.shiftE (finToNat t) (forgetE v)) of Refl -> Refl

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftTys :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: List (Ty (Bounds d n))) -> forgetTys (shiftTys c t v) :~: R.shiftTys (finToNat t) (forgetTys v)
forgetShiftTys c t Refl v =
    case forgetFromSDescTys (sshiftTms4 c t (toSDescTys v)) of
        Refl -> case forgetSShiftTms4 c t Refl (toSDescTys v) of
            Refl -> case forgetToSDescTys v of
                Refl -> case toShiftTys (finToNat t) (forgetTys v) of
                    Refl -> fromDescNodeToTys (R.shiftTys (finToNat t) (forgetTys v))

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftCos :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: List (Co (Bounds d n))) -> forgetCos (shiftCos c t v) :~: R.shiftCos (finToNat t) (forgetCos v)
forgetShiftCos c t Refl v =
    case forgetFromSDescCos (sshiftTms4 c t (toSDescCos v)) of
        Refl -> case forgetSShiftTms4 c t Refl (toSDescCos v) of
            Refl -> case forgetToSDescCos v of
                Refl -> case toShiftCos (finToNat t) (forgetCos v) of
                    Refl -> fromDescNodeToCos (R.shiftCos (finToNat t) (forgetCos v))

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftRArgs :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: List (RArg (Bounds d n))) -> forgetRArgs (shiftRArgs c t v) :~: R.shiftRArgs (finToNat t) (forgetRArgs v)
forgetShiftRArgs c t Refl v =
    case forgetFromSDescRArgs (sshiftTms4 c t (toSDescRArgs v)) of
        Refl -> case forgetSShiftTms4 c t Refl (toSDescRArgs v) of
            Refl -> case forgetToSDescRArgs v of
                Refl -> case toShiftRArgs (finToNat t) (forgetRArgs v) of
                    Refl -> fromDescNodeToRArgs (R.shiftRArgs (finToNat t) (forgetRArgs v))

-- | Shift and then forget the bounds, or shift the raw syntax.
forgetShiftEs :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (v :: List (Expr (Bounds d n))) -> forgetEs (shiftEs c t v) :~: R.shiftEs (finToNat t) (forgetEs v)
forgetShiftEs c t Refl v =
    case forgetFromSDescEs (sshiftTms4 c t (toSDescEs v)) of
        Refl -> case forgetSShiftTms4 c t Refl (toSDescEs v) of
            Refl -> case forgetToSDescEs v of
                Refl -> case toShiftEs (finToNat t) (forgetEs v) of
                    Refl -> fromDescNodeToEs (R.shiftEs (finToNat t) (forgetEs v))

-- | Subst a bounded K.
substK :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> Kind (Bounds (Succ d) (Succ n)) -> Kind (Bounds d n)
substK c t (Replacement a w e) v = fromSDescK (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescK v))

-- | Subst a bounded KCo.
substKCo :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> KCo (Bounds (Succ d) (Succ n)) -> KCo (Bounds d n)
substKCo c t (Replacement a w e) v = fromSDescKCo (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescKCo v))

-- | Subst a bounded Ty.
substTy :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> Ty (Bounds (Succ d) (Succ n)) -> Ty (Bounds d n)
substTy c t (Replacement a w e) v = fromSDescTy (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescTy v))

-- | Subst a bounded Co.
substCo :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> Co (Bounds (Succ d) (Succ n)) -> Co (Bounds d n)
substCo c t (Replacement a w e) v = fromSDescCo (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescCo v))

-- | Subst a bounded RCo.
substRCo :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> RCo (Bounds (Succ d) (Succ n)) -> RCo (Bounds d n)
substRCo c t (Replacement a w e) v = fromSDescRCo (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescRCo v))

-- | Subst a bounded RArg.
substRArg :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> RArg (Bounds (Succ d) (Succ n)) -> RArg (Bounds d n)
substRArg c t (Replacement a w e) v = fromSDescRArg (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescRArg v))

-- | Subst a bounded SubMultCo.
substSubMultCo :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> SubMultCo (Bounds (Succ d) (Succ n)) -> SubMultCo (Bounds d n)
substSubMultCo c t (Replacement a w e) v = fromSDescSubMultCo (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescSubMultCo v))

-- | Subst a bounded SizeOrdEv.
substSizeOrd :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> SizeOrdEv (Bounds (Succ d) (Succ n)) -> SizeOrdEv (Bounds d n)
substSizeOrd c t (Replacement a w e) v = fromSDescSizeOrd (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescSizeOrd v))

-- | Subst a bounded SizeSubEv.
substSizeSub :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> SizeSubEv (Bounds (Succ d) (Succ n)) -> SizeSubEv (Bounds d n)
substSizeSub c t (Replacement a w e) v = fromSDescSizeSub (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescSizeSub v))

-- | Subst a bounded E.
substE :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> Expr (Bounds (Succ d) (Succ n)) -> Expr (Bounds d n)
substE c t (Replacement a w e) v = fromSDescE (ssubstTm4 c t (toSRepl4 (Replacement a w e)) (toSDescE v))

-- | Subst a bounded Tys.
substTys :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> List (Ty (Bounds (Succ d) (Succ n))) -> List (Ty (Bounds d n))
substTys c t (Replacement a w e) v = fromSDescTys (ssubstTms4 c t (toSRepl4 (Replacement a w e)) (toSDescTys v))

-- | Subst a bounded Cos.
substCos :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> List (Co (Bounds (Succ d) (Succ n))) -> List (Co (Bounds d n))
substCos c t (Replacement a w e) v = fromSDescCos (ssubstTms4 c t (toSRepl4 (Replacement a w e)) (toSDescCos v))

-- | Subst a bounded RArgs.
substRArgs :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> List (RArg (Bounds (Succ d) (Succ n))) -> List (RArg (Bounds d n))
substRArgs c t (Replacement a w e) v = fromSDescRArgs (ssubstTms4 c t (toSRepl4 (Replacement a w e)) (toSDescRArgs v))

-- | Subst a bounded Es.
substEs :: forall {d :: Nat} {n :: Nat}. Fin (Succ d) -> Fin (Succ n) -> Replacement (Bounds d n) -> List (Expr (Bounds (Succ d) (Succ n))) -> List (Expr (Bounds d n))
substEs c t (Replacement a w e) v = fromSDescEs (ssubstTms4 c t (toSRepl4 (Replacement a w e)) (toSDescEs v))

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstK :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: Kind (Bounds (Succ d) (Succ n))) -> forgetK (substK c t s v) :~: R.substKind (finToNat t) (forgetReplacement s) (forgetK v)
forgetSubstK c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescK (ssubstTm4 c t (toSRepl4 s) (toSDescK v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescK v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescK v of
                    Refl -> case toSubstK (finToNat t) (forgetReplacement s) (forgetK v) of
                        Refl -> case fromDescNodeToK (R.substKind (finToNat t) (forgetReplacement s) (forgetK v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstKCo :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: KCo (Bounds (Succ d) (Succ n))) -> forgetKCo (substKCo c t s v) :~: R.substKCo (finToNat t) (forgetReplacement s) (forgetKCo v)
forgetSubstKCo c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescKCo (ssubstTm4 c t (toSRepl4 s) (toSDescKCo v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescKCo v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescKCo v of
                    Refl -> case toSubstKCo (finToNat t) (forgetReplacement s) (forgetKCo v) of
                        Refl -> case fromDescNodeToKCo (R.substKCo (finToNat t) (forgetReplacement s) (forgetKCo v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstTy :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: Ty (Bounds (Succ d) (Succ n))) -> forgetTy (substTy c t s v) :~: R.substTy (finToNat t) (forgetReplacement s) (forgetTy v)
forgetSubstTy c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescTy (ssubstTm4 c t (toSRepl4 s) (toSDescTy v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescTy v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescTy v of
                    Refl -> case toSubstTy (finToNat t) (forgetReplacement s) (forgetTy v) of
                        Refl -> case fromDescNodeToTy (R.substTy (finToNat t) (forgetReplacement s) (forgetTy v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstCo :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: Co (Bounds (Succ d) (Succ n))) -> forgetCo (substCo c t s v) :~: R.substCo (finToNat t) (forgetReplacement s) (forgetCo v)
forgetSubstCo c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescCo (ssubstTm4 c t (toSRepl4 s) (toSDescCo v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescCo v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescCo v of
                    Refl -> case toSubstCo (finToNat t) (forgetReplacement s) (forgetCo v) of
                        Refl -> case fromDescNodeToCo (R.substCo (finToNat t) (forgetReplacement s) (forgetCo v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstRCo :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: RCo (Bounds (Succ d) (Succ n))) -> forgetRCo (substRCo c t s v) :~: R.substRCo (finToNat t) (forgetReplacement s) (forgetRCo v)
forgetSubstRCo c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescRCo (ssubstTm4 c t (toSRepl4 s) (toSDescRCo v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescRCo v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescRCo v of
                    Refl -> case toSubstRCo (finToNat t) (forgetReplacement s) (forgetRCo v) of
                        Refl -> case fromDescNodeToRCo (R.substRCo (finToNat t) (forgetReplacement s) (forgetRCo v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstRArg :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: RArg (Bounds (Succ d) (Succ n))) -> forgetRArg (substRArg c t s v) :~: R.substRArg (finToNat t) (forgetReplacement s) (forgetRArg v)
forgetSubstRArg c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescRArg (ssubstTm4 c t (toSRepl4 s) (toSDescRArg v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescRArg v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescRArg v of
                    Refl -> case toSubstRArg (finToNat t) (forgetReplacement s) (forgetRArg v) of
                        Refl -> case fromDescNodeToRArg (R.substRArg (finToNat t) (forgetReplacement s) (forgetRArg v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstSubMultCo :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: SubMultCo (Bounds (Succ d) (Succ n))) -> forgetSubMultCo (substSubMultCo c t s v) :~: R.substSubMultCo (finToNat t) (forgetReplacement s) (forgetSubMultCo v)
forgetSubstSubMultCo c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescSubMultCo (ssubstTm4 c t (toSRepl4 s) (toSDescSubMultCo v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescSubMultCo v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescSubMultCo v of
                    Refl -> case toSubstSubMultCo (finToNat t) (forgetReplacement s) (forgetSubMultCo v) of
                        Refl -> case fromDescNodeToSubMultCo (R.substSubMultCo (finToNat t) (forgetReplacement s) (forgetSubMultCo v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstSizeOrd :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: SizeOrdEv (Bounds (Succ d) (Succ n))) -> forgetSizeOrd (substSizeOrd c t s v) :~: R.substSizeOrd (finToNat t) (forgetReplacement s) (forgetSizeOrd v)
forgetSubstSizeOrd c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescSizeOrd (ssubstTm4 c t (toSRepl4 s) (toSDescSizeOrd v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescSizeOrd v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescSizeOrd v of
                    Refl -> case toSubstSizeOrd (finToNat t) (forgetReplacement s) (forgetSizeOrd v) of
                        Refl -> case fromDescNodeToSizeOrd (R.substSizeOrd (finToNat t) (forgetReplacement s) (forgetSizeOrd v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstSizeSub :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: SizeSubEv (Bounds (Succ d) (Succ n))) -> forgetSizeSub (substSizeSub c t s v) :~: R.substSizeSub (finToNat t) (forgetReplacement s) (forgetSizeSub v)
forgetSubstSizeSub c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescSizeSub (ssubstTm4 c t (toSRepl4 s) (toSDescSizeSub v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescSizeSub v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescSizeSub v of
                    Refl -> case toSubstSizeSub (finToNat t) (forgetReplacement s) (forgetSizeSub v) of
                        Refl -> case fromDescNodeToSizeSub (R.substSizeSub (finToNat t) (forgetReplacement s) (forgetSizeSub v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstE :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: Expr (Bounds (Succ d) (Succ n))) -> forgetE (substE c t s v) :~: R.substE (finToNat t) (forgetReplacement s) (forgetE v)
forgetSubstE c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescE (ssubstTm4 c t (toSRepl4 s) (toSDescE v)) of
        Refl -> case forgetSSubstTm4 c t Refl (toSRepl4 s) (toSDescE v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescE v of
                    Refl -> case toSubstE (finToNat t) (forgetReplacement s) (forgetE v) of
                        Refl -> case fromDescNodeToE (R.substE (finToNat t) (forgetReplacement s) (forgetE v)) of Refl -> Refl

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstTys :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: List (Ty (Bounds (Succ d) (Succ n)))) -> forgetTys (substTys c t s v) :~: R.substTys (finToNat t) (forgetReplacement s) (forgetTys v)
forgetSubstTys c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescTys (ssubstTms4 c t (toSRepl4 s) (toSDescTys v)) of
        Refl -> case forgetSSubstTms4 c t Refl (toSRepl4 s) (toSDescTys v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescTys v of
                    Refl -> case toSubstTys (finToNat t) (forgetReplacement s) (forgetTys v) of
                        Refl -> fromDescNodeToTys (R.substTys (finToNat t) (forgetReplacement s) (forgetTys v))

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstCos :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: List (Co (Bounds (Succ d) (Succ n)))) -> forgetCos (substCos c t s v) :~: R.substCos (finToNat t) (forgetReplacement s) (forgetCos v)
forgetSubstCos c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescCos (ssubstTms4 c t (toSRepl4 s) (toSDescCos v)) of
        Refl -> case forgetSSubstTms4 c t Refl (toSRepl4 s) (toSDescCos v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescCos v of
                    Refl -> case toSubstCos (finToNat t) (forgetReplacement s) (forgetCos v) of
                        Refl -> fromDescNodeToCos (R.substCos (finToNat t) (forgetReplacement s) (forgetCos v))

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstRArgs :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: List (RArg (Bounds (Succ d) (Succ n)))) -> forgetRArgs (substRArgs c t s v) :~: R.substRArgs (finToNat t) (forgetReplacement s) (forgetRArgs v)
forgetSubstRArgs c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescRArgs (ssubstTms4 c t (toSRepl4 s) (toSDescRArgs v)) of
        Refl -> case forgetSSubstTms4 c t Refl (toSRepl4 s) (toSDescRArgs v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescRArgs v of
                    Refl -> case toSubstRArgs (finToNat t) (forgetReplacement s) (forgetRArgs v) of
                        Refl -> fromDescNodeToRArgs (R.substRArgs (finToNat t) (forgetReplacement s) (forgetRArgs v))

-- | Subst and then forget the bounds, or subst the raw syntax.
forgetSubstEs :: forall {d :: Nat} {n :: Nat}. foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t -> foreach (s :: Replacement (Bounds d n)) (v :: List (Expr (Bounds (Succ d) (Succ n)))) -> forgetEs (substEs c t s v) :~: R.substEs (finToNat t) (forgetReplacement s) (forgetEs v)
forgetSubstEs c t Refl s@(Replacement _ _ _) v =
    case forgetFromSDescEs (ssubstTms4 c t (toSRepl4 s) (toSDescEs v)) of
        Refl -> case forgetSSubstTms4 c t Refl (toSRepl4 s) (toSDescEs v) of
            Refl -> case forgetToSRepl4 s of
                Refl -> case forgetToSDescEs v of
                    Refl -> case toSubstEs (finToNat t) (forgetReplacement s) (forgetEs v) of
                        Refl -> fromDescNodeToEs (R.substEs (finToNat t) (forgetReplacement s) (forgetEs v))
