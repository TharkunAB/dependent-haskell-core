{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Shifting commutes with reflection and preserves coherent replacements.
module DHCore.Dep.Reflect (
    shiftReflect (..),
    allTagTmLenShift (..),
    shiftCohRepl (..),
    shiftCohEvidence (..),
) where

import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A shift moves into the type form of an expression.
shiftReflect :: foreach (c :: Nat) (e :: Expr) -> shiftTy c (reflect e) :~: reflect (shiftE c e)
shiftReflect _ (EMatch _) = Refl
shiftReflect _ EMultOne = Refl
shiftReflect _ EMultMany = Refl
shiftReflect c (EMultMul p q) = case shiftReflect c p of
    Refl -> case shiftReflect c q of
        Refl -> Refl
shiftReflect _ ESize0 = Refl
shiftReflect c (ESizeUp i) = case shiftReflect c i of
    Refl -> Refl
shiftReflect c (ESizeMax i j) = case shiftReflect c i of
    Refl -> case shiftReflect c j of
        Refl -> Refl
shiftReflect c (ESizeFin i) = case shiftReflect c i of
    Refl -> Refl
shiftReflect _ ESizeInfty = Refl
shiftReflect _ (EVar _) = Refl
shiftReflect c (ECon d i ts ord xs kos es) = shiftReflectCon c d i ts ord xs kos es
shiftReflect _ (ELam _ _ _ _) = Refl
shiftReflect _ (ELit _) = Refl
shiftReflect _ (ELamR _ _ _ _ _) = Refl
shiftReflect _ (ESolo _) = Refl
shiftReflect _ (ECaseSolo _ _) = Refl
shiftReflect _ (EIntAdd _ _ _) = Refl
shiftReflect _ (EApp _ _) = Refl
shiftReflect _ (ETLam _ _ _) = Refl
shiftReflect _ (ETApp _ _) = Refl
shiftReflect _ (ECoLam _ _ _) = Refl
shiftReflect _ (ECoLamR _ _ _) = Refl
shiftReflect _ (ECoApp _ _) = Refl
shiftReflect _ (ECoAppR _ _) = Refl
shiftReflect _ (EPack _ _ _) = Refl
shiftReflect _ (EUnpack _ _ _ _ _) = Refl
shiftReflect _ (EPrivateField _ _ _) = Refl
shiftReflect _ (EObservedCase _ _ _ _ _) = Refl
shiftReflect _ (EObservedField _ _ _) = Refl
shiftReflect _ (EUnpackNested _ _ _ _) = Refl
shiftReflect _ (EUnpackCase _ _ _ _) = Refl
shiftReflect _ (EUnpackPack _ _ _ _ _) = Refl
shiftReflect _ (ECast _ _) = Refl
shiftReflect _ (ECastR _ _) = Refl
shiftReflect _ (ESubMult _ _) = Refl
shiftReflect _ (ESizeOrdLam _ _) = Refl
shiftReflect _ (ESizeSubLam _ _ _) = Refl
shiftReflect _ (ESizeOrdApp _ _) = Refl
shiftReflect _ (ESizeSubApp _ _) = Refl
shiftReflect _ (EDelay _ _ _ _) = Refl
shiftReflect _ (EForce _ _ _) = Refl
shiftReflect _ (ECoerceSize _ _) = Refl
shiftReflect _ (ECaseMatch _ _ _ _) = Refl
shiftReflect _ (ECaseLit _ _ _ _ _) = Refl
shiftReflect _ (ECase _ _ _ _) = Refl
shiftReflect _ (ECaseR _ _ _ _ _ _) = Refl
shiftReflect _ (ELet _ _ _ _) = Refl
shiftReflect _ (EFix _ _) = Refl
shiftReflect _ (ETy _) = Refl
shiftReflect _ (EAbsurd _ _) = Refl

-- | A shift keeps the tag check for vanilla constructors.
allTagTmLenShift ::
    foreach (c :: Nat) (ord :: List SlotTag) (es :: List Expr) ->
    allTagTmLen ord (shiftEs c es) :~: allTagTmLen ord es
allTagTmLenShift _ [] [] = Refl
allTagTmLenShift _ [] (_ : _) = Refl
allTagTmLenShift _ (TagTy : _) _ = Refl
allTagTmLenShift _ (TagTyK : _) _ = Refl
allTagTmLenShift _ (TagTyArr : _) _ = Refl
allTagTmLenShift _ (TagCo : _) _ = Refl
allTagTmLenShift _ (TagPrim : _) _ = Refl
allTagTmLenShift _ (TagTm : _) [] = Refl
allTagTmLenShift c (TagTm : ord) (_ : es) = allTagTmLenShift c ord es

-- | 'shiftReflect' on a list of expressions.
shiftReflects ::
    foreach (c :: Nat) (es :: List Expr) ->
    shiftTys c (reflects es) :~: reflects (shiftEs c es)
shiftReflects _ [] = Refl
shiftReflects c (e : es) = case shiftReflect c e of
    Refl -> case shiftReflects c es of
        Refl -> Refl

-- | 'shiftReflect' on the dispatch of 'reflectCon'.
shiftReflectConFlag ::
    foreach (c :: Nat) (b :: Bool) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (es :: List Expr) ->
    shiftTy c (reflectConFlag b d i ts ord es) :~: reflectConFlag b d i (shiftTys c ts) ord (shiftEs c es)
shiftReflectConFlag c True _ _ _ _ es = case shiftReflects c es of
    Refl -> Refl
shiftReflectConFlag _ False _ _ _ _ _ = Refl

-- | 'shiftReflect' for a constructor.
shiftReflectCon ::
    foreach (c :: Nat) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    shiftTy c (reflectCon d i ts ord xs kos es) :~: reflectCon d i (shiftTys c ts) ord (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es)
shiftReflectCon c d i ts ord [] [] es = case allTagTmLenShift c ord es of
    Refl -> shiftReflectConFlag c (allTagTmLen ord es) d i ts ord es
shiftReflectCon _ _ _ _ _ (_ : _) _ _ = Refl
shiftReflectCon _ _ _ _ _ [] (_ : _) _ = Refl

-- | Shifting a coherent replacement keeps it coherent.
shiftCohRepl ::
    foreach (c :: Nat) (k0 :: Co) (e0 :: Expr) ->
    shiftRepl c (cohRepl k0 e0) :~: cohRepl (shiftCo c k0) (shiftE c e0)
shiftCohRepl c _ e0 = case shiftReflect c e0 of
    Refl -> Refl

-- | Weakening commutes with the role-tagged coherent replacement.
shiftCohEvidence ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    shiftRepl c (cohEvidence k0 e0) :~: cohEvidence (shiftRArg c k0) (shiftE c e0)
shiftCohEvidence c _ e0 = case shiftReflect c e0 of
    Refl -> Refl
