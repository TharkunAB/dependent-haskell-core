{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Sortedness of kernel substitution]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'DHCore.Dep.Logical.SortedSubst.substSorted' is generic. This module moves it
to the kernel syntax by the laws @toSubstXWith@ of "DHCore.Dep.Syntax.DescLaws".

The replacements of the kernel are built with 'reflect' and 'unreflect'.
'termRepl' puts @reflect e@ in the type slot. 'typeRepl' puts
@reflect (unreflect t)@ in the type slot and @unreflect t@ in the expression
slot. So the sortedness of these replacements needs 'occReflect' and
'occUnreflect'. A variable of sort @VEx@ becomes a variable of sort @VTy@ and
back. Both sorts are accepted by 'CTm'. Every other constructor is mapped
structurally, or it is wrapped in 'TTm' or 'ETy'.
-}
module DHCore.Dep.Logical.SortedSubstKernel (
    occReflect (..),
    occReflects (..),
    occUnreflect (..),
    occUnreflects (..),
    sortedReflect (..),
    sortedUnreflect (..),
    termReplSorted (..),
    typeReplSorted (..),
    coerReplSorted (..),
    repReplSorted (..),
    substSortedTy (..),
    substSortedK (..),
    substSortedE (..),
    substSortedCo (..),
    substSortedRCo (..),
    substSortedRArg (..),
) where

import DHCore.Dep.Desc (Arg4 (..), Repl4 (..), Tm4 (..), VarSort (..), pick4 (..), substTm4 (..))
import DHCore.Dep.Logical.SortedId
import DHCore.Dep.Logical.SortedSubst
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Syntax.Desc
import DHCore.Dep.Syntax.DescLaws
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A wrapped expression is sorted.
occTTm :: forall d cls. foreach (e :: Expr) -> OccTm4 d cls (toDescE e) -> OccTm4 d cls (toDescTy (TTm e))
occTTm _ o = OccCon4 (OccArgsCons4 (OccOne4 o) OccArgsNil4)

-- | A wrapped type is sorted.
occETy :: forall d cls. foreach (t :: Ty) -> OccTm4 d cls (toDescTy t) -> OccTm4 d cls (toDescE (ETy t))
occETy _ o = OccCon4 (OccArgsCons4 (OccOne4 o) OccArgsNil4)

-- | 'reflect' keeps the occurrences.
occReflect :: forall d cls. foreach (e :: Expr) -> OccTm4 d cls (toDescE e) -> OccTm4 d cls (toDescTy (reflect e))
occReflect EMultOne _ = OccCon4 OccArgsNil4
occReflect EMultMany _ = OccCon4 OccArgsNil4
occReflect (EMultMul p q) (OccCon4 (OccArgsCons4 (OccOne4 o1) (OccArgsCons4 (OccOne4 o2) OccArgsNil4))) =
    OccCon4 (OccArgsCons4 (OccOne4 (occReflect p o1)) (OccArgsCons4 (OccOne4 (occReflect q o2)) OccArgsNil4))
occReflect ESize0 _ = OccCon4 OccArgsNil4
occReflect (ESizeUp i) (OccCon4 (OccArgsCons4 (OccOne4 o1) OccArgsNil4)) =
    OccCon4 (OccArgsCons4 (OccOne4 (occReflect i o1)) OccArgsNil4)
occReflect (ESizeMax i j) (OccCon4 (OccArgsCons4 (OccOne4 o1) (OccArgsCons4 (OccOne4 o2) OccArgsNil4))) =
    OccCon4 (OccArgsCons4 (OccOne4 (occReflect i o1)) (OccArgsCons4 (OccOne4 (occReflect j o2)) OccArgsNil4))
occReflect (ESizeFin i) (OccCon4 (OccArgsCons4 (OccOne4 o1) OccArgsNil4)) =
    OccCon4 (OccArgsCons4 (OccOne4 (occReflect i o1)) OccArgsNil4)
occReflect ESizeInfty _ = OccCon4 OccArgsNil4
occReflect (EVar _) (OccNeq4 n) = OccNeq4 n
occReflect (EVar _) (OccHit4 acc) = case acc of
    AccEx -> OccHit4 AccTy
occReflect (ECon d i ts ord xs kos es) o = occReflectCon d i ts ord xs kos es o
occReflect (ETy _) (OccCon4 (OccArgsCons4 (OccOne4 o) OccArgsNil4)) = o
occReflect e@(ELam _ _ _ _) o = occTTm e o
occReflect e@(ELamR _ _ _ _ _) o = occTTm e o
occReflect e@(ESolo _) o = occTTm e o
occReflect e@(ECaseSolo _ _) o = occTTm e o
occReflect e@(EIntAdd _ _ _) o = occTTm e o
occReflect e@(EApp _ _) o = occTTm e o
occReflect e@(ETLam _ _ _) o = occTTm e o
occReflect e@(ETApp _ _) o = occTTm e o
occReflect e@(ECoLam _ _ _) o = occTTm e o
occReflect e@(ECoLamR _ _ _) o = occTTm e o
occReflect e@(ECoApp _ _) o = occTTm e o
occReflect e@(ECoAppR _ _) o = occTTm e o
occReflect e@(EPack _ _ _) o = occTTm e o
occReflect e@(EUnpack _ _ _ _ _) o = occTTm e o
occReflect e@(EPrivateField _ _ _) o = occTTm e o
occReflect e@(EObservedCase _ _ _ _ _) o = occTTm e o
occReflect e@(EObservedField _ _ _) o = occTTm e o
occReflect e@(EUnpackNested _ _ _ _) o = occTTm e o
occReflect e@(EUnpackCase _ _ _ _) o = occTTm e o
occReflect e@(EUnpackPack _ _ _ _ _) o = occTTm e o
occReflect e@(ECast _ _) o = occTTm e o
occReflect e@(ECastR _ _) o = occTTm e o
occReflect e@(ESubMult _ _) o = occTTm e o
occReflect e@(ESizeOrdLam _ _) o = occTTm e o
occReflect e@(ESizeSubLam _ _ _) o = occTTm e o
occReflect e@(ESizeOrdApp _ _) o = occTTm e o
occReflect e@(ESizeSubApp _ _) o = occTTm e o
occReflect e@(EDelay _ _ _ _) o = occTTm e o
occReflect e@(EForce _ _ _) o = occTTm e o
occReflect e@(ECoerceSize _ _) o = occTTm e o
occReflect e@(ECaseMatch _ _ _ _) o = occTTm e o
occReflect e@(ECaseLit _ _ _ _ _) o = occTTm e o
occReflect e@(ECase _ _ _ _) o = occTTm e o
occReflect e@(ECaseR _ _ _ _ _ _) o = occTTm e o
occReflect e@(ELet _ _ _ _) o = occTTm e o
occReflect e@(EFix _ _) o = occTTm e o
occReflect e@(ELit _) o = occTTm e o
occReflect e@(EAbsurd _ _) o = occTTm e o
occReflect e@(EMatch _) o = occTTm e o

-- | 'occReflect' on a list of expressions.
occReflects :: forall d cls. foreach (es :: List Expr) -> OccTms4 d cls (toDescEs es) -> OccTms4 d cls (toDescTys (reflects es))
occReflects [] OccTmsNil4 = OccTmsNil4
occReflects (e : es) (OccTmsCons4 o os) = OccTmsCons4 (occReflect e o) (occReflects es os)

-- | 'occReflect' on the dispatch of 'reflectCon'.
occReflectConFlag ::
    forall dd cls.
    foreach (b :: Bool) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (es :: List Expr) ->
    OccTm4 dd cls (toDescE (ECon d i ts ord [] [] es)) ->
    OccTm4 dd cls (toDescTy (reflectConFlag b d i ts ord es))
occReflectConFlag True _ _ _ _ es (OccCon4 (OccArgsCons4 (OccMany4 ots) (OccArgsCons4 _ (OccArgsCons4 _ (OccArgsCons4 (OccMany4 oes) OccArgsNil4))))) =
    OccCon4 (OccArgsCons4 (OccMany4 ots) (OccArgsCons4 (OccMany4 (occReflects es oes)) OccArgsNil4))
occReflectConFlag False d i ts ord es o = occTTm (ECon d i ts ord [] [] es) o

-- | 'occReflect' for a constructor.
occReflectCon ::
    forall dd cls.
    foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    OccTm4 dd cls (toDescE (ECon d i ts ord xs kos es)) ->
    OccTm4 dd cls (toDescTy (reflectCon d i ts ord xs kos es))
occReflectCon d i ts ord [] [] es o = occReflectConFlag (allTagTmLen ord es) d i ts ord es o
occReflectCon d i ts ord (x : xs) kos es o = occTTm (ECon d i ts ord (x : xs) kos es) o
occReflectCon d i ts ord [] (k : kos) es o = occTTm (ECon d i ts ord [] (k : kos) es) o

-- | 'unreflect' keeps the occurrences.
occUnreflect :: forall d cls. foreach (t :: Ty) -> OccTm4 d cls (toDescTy t) -> OccTm4 d cls (toDescE (unreflect t))
occUnreflect TMultOne _ = OccCon4 OccArgsNil4
occUnreflect TMultMany _ = OccCon4 OccArgsNil4
occUnreflect (TMultMul p q) (OccCon4 (OccArgsCons4 (OccOne4 o1) (OccArgsCons4 (OccOne4 o2) OccArgsNil4))) =
    OccCon4 (OccArgsCons4 (OccOne4 (occUnreflect p o1)) (OccArgsCons4 (OccOne4 (occUnreflect q o2)) OccArgsNil4))
occUnreflect TSize0 _ = OccCon4 OccArgsNil4
occUnreflect (TSolo _) o = OccCon4 (OccArgsCons4 (OccOne4 o) OccArgsNil4)
occUnreflect (TSizeUp i) (OccCon4 (OccArgsCons4 (OccOne4 o1) OccArgsNil4)) =
    OccCon4 (OccArgsCons4 (OccOne4 (occUnreflect i o1)) OccArgsNil4)
occUnreflect (TSizeMax i j) (OccCon4 (OccArgsCons4 (OccOne4 o1) (OccArgsCons4 (OccOne4 o2) OccArgsNil4))) =
    OccCon4 (OccArgsCons4 (OccOne4 (occUnreflect i o1)) (OccArgsCons4 (OccOne4 (occUnreflect j o2)) OccArgsNil4))
occUnreflect (TSizeFin i) (OccCon4 (OccArgsCons4 (OccOne4 o1) OccArgsNil4)) =
    OccCon4 (OccArgsCons4 (OccOne4 (occUnreflect i o1)) OccArgsNil4)
occUnreflect TSizeInfty _ = OccCon4 OccArgsNil4
occUnreflect (TVar _) (OccNeq4 n) = OccNeq4 n
occUnreflect (TVar _) (OccHit4 acc) = case acc of
    AccTy -> OccHit4 AccEx
occUnreflect (TPro _ _ _ fs) (OccCon4 (OccArgsCons4 (OccMany4 ots) (OccArgsCons4 (OccMany4 ofs) OccArgsNil4))) =
    OccCon4 (OccArgsCons4 (OccMany4 ots) (OccArgsCons4 (OccMany4 OccTmsNil4) (OccArgsCons4 (OccMany4 OccTmsNil4) (OccArgsCons4 (OccMany4 (occUnreflects fs ofs)) OccArgsNil4))))
occUnreflect (TTm _) (OccCon4 (OccArgsCons4 (OccOne4 o) OccArgsNil4)) = o
occUnreflect t@TMatchability o = occETy t o
occUnreflect t@TMultiplicity o = occETy t o
occUnreflect t@TSize o = occETy t o
occUnreflect t@TExtSize o = occETy t o
occUnreflect t@(TSizeLt _ _ _) o = occETy t o
occUnreflect t@(TSizeLe _ _ _) o = occETy t o
occUnreflect t@(TSizeSub _ _) o = occETy t o
occUnreflect t@(TDelayed _ _ _) o = occETy t o
occUnreflect t@(TSizeArr _ _) o = occETy t o
occUnreflect t@(TArr _ _ _ _ _) o = occETy t o
occUnreflect t@(TAll _ _ _ _) o = occETy t o
occUnreflect t@(TExists _ _ _) o = occETy t o
occUnreflect t@(TPi _ _ _ _ _) o = occETy t o
occUnreflect t@(TCoArr _ _ _) o = occETy t o
occUnreflect t@(TCoArrR _ _ _) o = occETy t o
occUnreflect t@(THidden _) o = occETy t o
occUnreflect t@(TFam _ _) o = occETy t o
occUnreflect t@(TCon _) o = occETy t o
occUnreflect t@(TPrim _) o = occETy t o
occUnreflect t@(TApp _ _) o = occETy t o
occUnreflect t@(TCast _ _) o = occETy t o
occUnreflect t@(TCApp _ _) o = occETy t o

-- | 'occUnreflect' on a list of types.
occUnreflects :: forall d cls. foreach (ts :: List Ty) -> OccTms4 d cls (toDescTys ts) -> OccTms4 d cls (toDescEs (unreflects ts))
occUnreflects [] OccTmsNil4 = OccTmsNil4
occUnreflects (t : ts) (OccTmsCons4 o os) = OccTmsCons4 (occUnreflect t o) (occUnreflects ts os)

-- | A sorted expression has a sorted type form.
sortedReflect :: forall c cs. foreach (e :: Expr) -> SortedL c cs (toDescE e) -> SortedL c cs (toDescTy (reflect e))
sortedReflect _ SortNil = SortNil
sortedReflect e (SortCons o r) = SortCons (occReflect e o) (sortedReflect e r)

-- | A sorted type has a sorted expression form.
sortedUnreflect :: forall c cs. foreach (t :: Ty) -> SortedL c cs (toDescTy t) -> SortedL c cs (toDescE (unreflect t))
sortedUnreflect _ SortNil = SortNil
sortedUnreflect t (SortCons o r) = SortCons (occUnreflect t o) (sortedUnreflect t r)

-- | The replacement of a sorted expression is sorted.
termReplSorted :: forall c cs. foreach (e :: Expr) -> SortedL c cs (toDescE e) -> ReplSorted c cs CTm (toDescRepl (termRepl e))
termReplSorted e s =
    ReplSorted
        ( \acc -> case acc of
            AccTy -> sortedReflect e s
            AccEx -> s
        )

-- | The replacement of a sorted type is sorted.
typeReplSorted :: forall c cs. foreach (t :: Ty) -> SortedL c cs (toDescTy t) -> ReplSorted c cs CTm (toDescRepl (typeRepl t))
typeReplSorted t s =
    ReplSorted
        ( \acc -> case acc of
            AccTy -> sortedReflect (unreflect t) (sortedUnreflect t s)
            AccEx -> sortedUnreflect t s
        )

-- | The replacement of a sorted coercion is sorted.
coerReplSorted :: forall c cs. foreach (k :: Co) -> SortedL c cs (toDescCo k) -> ReplSorted c cs CCo (toDescRepl (coerRepl k))
coerReplSorted _ s =
    ReplSorted
        ( \acc -> case acc of
            AccCo -> s
        )

-- | The replacement of a sorted representational coercion is sorted.
repReplSorted :: forall c cs. foreach (r :: RCo) -> SortedL c cs (toDescRCo r) -> ReplSorted c cs CRCo (toDescRepl (repRepl r))
repReplSorted _ s =
    ReplSorted
        ( \acc -> case acc of
            AccRCo -> s
        )

-- | Substitution at the head position preserves sortedness.
substSortedTy :: forall cls0 cs. foreach (c :: Nat) (s :: Repl) (t :: Ty) -> SortedL c (cls0 : cs) (toDescTy t) -> ReplSorted c cs cls0 (toDescRepl s) -> SortedL c cs (toDescTy (substTy c s t))
substSortedTy c s t o rp = case toSubstTy c s t of
    Refl -> substSorted c (toDescRepl s) (toDescTy t) o rp

-- | Substitution at the head position preserves sortedness.
substSortedK :: forall cls0 cs. foreach (c :: Nat) (s :: Repl) (t :: Kind) -> SortedL c (cls0 : cs) (toDescK t) -> ReplSorted c cs cls0 (toDescRepl s) -> SortedL c cs (toDescK (substKind c s t))
substSortedK c s t o rp = case toSubstK c s t of
    Refl -> substSorted c (toDescRepl s) (toDescK t) o rp

-- | Substitution at the head position preserves sortedness.
substSortedE :: forall cls0 cs. foreach (c :: Nat) (s :: Repl) (t :: Expr) -> SortedL c (cls0 : cs) (toDescE t) -> ReplSorted c cs cls0 (toDescRepl s) -> SortedL c cs (toDescE (substE c s t))
substSortedE c s t o rp = case toSubstE c s t of
    Refl -> substSorted c (toDescRepl s) (toDescE t) o rp

-- | Substitution at the head position preserves sortedness.
substSortedCo :: forall cls0 cs. foreach (c :: Nat) (s :: Repl) (t :: Co) -> SortedL c (cls0 : cs) (toDescCo t) -> ReplSorted c cs cls0 (toDescRepl s) -> SortedL c cs (toDescCo (substCo c s t))
substSortedCo c s t o rp = case toSubstCo c s t of
    Refl -> substSorted c (toDescRepl s) (toDescCo t) o rp

-- | Substitution at the head position preserves sortedness.
substSortedRCo :: forall cls0 cs. foreach (c :: Nat) (s :: Repl) (t :: RCo) -> SortedL c (cls0 : cs) (toDescRCo t) -> ReplSorted c cs cls0 (toDescRepl s) -> SortedL c cs (toDescRCo (substRCo c s t))
substSortedRCo c s t o rp = case toSubstRCo c s t of
    Refl -> substSorted c (toDescRepl s) (toDescRCo t) o rp

-- | Substitution at the head position preserves sortedness.
substSortedRArg :: forall cls0 cs. foreach (c :: Nat) (s :: Repl) (t :: RArg) -> SortedL c (cls0 : cs) (toDescRArg t) -> ReplSorted c cs cls0 (toDescRepl s) -> SortedL c cs (toDescRArg (substRArg c s t))
substSortedRArg c s t o rp = case toSubstRArg c s t of
    Refl -> substSorted c (toDescRepl s) (toDescRArg t) o rp
