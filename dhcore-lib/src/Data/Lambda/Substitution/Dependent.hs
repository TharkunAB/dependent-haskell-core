{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Weak call-by-name reduction on untyped de Bruijn lambda terms
('LamStep'), and the lemmas that relate shifting, substitution and parallel
substitution on 'LTerm'.

This module has no dependency on a kernel.

See Note [Upstreaming to dependent-math] in
"Data.Algebra.Combinatory.Dependent".
-}
module Data.Lambda.Substitution.Dependent (
    LamStep (..),
    LamStepsTo,
    lamStepAppList,
    lamStepsAppL,
    lamStepsAppList,
    shiftShiftL,
    substShiftL,
    shiftSubstL,
    shiftSubstLGe,
    substSubstL,
    shiftLShiftLN,
    shiftLNShiftL,
    shiftLNShiftLList,
    substLNShiftLN,
    substLNShiftLNList,
    shiftLAppList,
    substLAppList,
    shiftLWrapLams,
    substLWrapLams,
    subNatLe,
    psubstLNil,
    psubstLAppList,
    psubstLShift0,
    psubstLCons,
    psubstLShiftLN,
    psubstLShiftLNList,
    appWrapLams,
    lookupRevL,
) where

import Data.Kind (Type)
import Data.Lambda.Dependent
import Data.List.Dependent.All (Lookup (..))
import Data.List.Thinning.Dependent (
    Len (..),
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVarE,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (leRefl, plusSucc, plusZero)
import Data.Nat.Order.Dependent (
    LE (..),
    LTNat,
    Tri (..),
    leAddR,
    leSuccR,
    leTrans,
    ltLeTrans,
    tri,
 )
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

--------------------------------------------------------------------------------
-- Part 1: Weak call-by-name lambda reduction
--------------------------------------------------------------------------------

-- | Weak call-by-name reduction on untyped de Bruijn lambda terms.
type LamStep :: LTerm -> LTerm -> Type
data LamStep a b where
    LBeta :: LamStep (LApp (LLam b) a) (substL Zero a b)
    LAppL :: LamStep f f' -> LamStep (LApp f a) (LApp f' a)
    LFix :: LamStep (LApp LY f) (LApp f (LApp LY f))

-- | Multi-step weak call-by-name reduction on 'LTerm'.
type LamStepsTo = Star LamStep

-- | Lift a single 'LamStep' under a spine of arguments.
lamStepAppList ::
    forall f f'.
    foreach (as :: List LTerm) ->
    LamStep f f' ->
    LamStep (appList f as) (appList f' as)
lamStepAppList [] st = st
lamStepAppList (a : as) st = lamStepAppList as (LAppL st :: LamStep (LApp f a) (LApp f' a))

-- | Lift a multi-step 'LamStepsTo' into application head position.
lamStepsAppL :: LamStepsTo f f' -> LamStepsTo (LApp f a) (LApp f' a)
lamStepsAppL StarRefl = StarRefl
lamStepsAppL (StarStep st rest) = StarStep (LAppL st) (lamStepsAppL rest)

-- | Lift a multi-step 'LamStepsTo' under a spine of arguments.
lamStepsAppList ::
    forall f f'.
    foreach (as :: List LTerm) ->
    LamStepsTo f f' ->
    LamStepsTo (appList f as) (appList f' as)
lamStepsAppList [] steps = steps
lamStepsAppList (a : as) steps = lamStepsAppList as (lamStepsAppL steps :: LamStepsTo (LApp f a) (LApp f' a))

--------------------------------------------------------------------------------
-- Part 2: De Bruijn shifting, substitution, and parallel substitution lemmas
--------------------------------------------------------------------------------

-- | Commuting two shifts with @c1 <= c2@.
shiftShiftL ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (t :: LTerm) ->
    shiftL (Succ c2) (shiftL c1 t) :~: shiftL c1 (shiftL c2 t)
shiftShiftL _ _ le (LVar x) = case shiftVarShiftVarE le x of Refl -> Refl
shiftShiftL c1 c2 le (LLam b) = case shiftShiftL (Succ c1) (Succ c2) (LESucc le) b of Refl -> Refl
shiftShiftL c1 c2 le (LApp f a) = case shiftShiftL c1 c2 le f of
    Refl -> case shiftShiftL c1 c2 le a of Refl -> Refl
shiftShiftL _ _ _ LY = Refl
shiftShiftL _ _ _ (LProbe _) = Refl

-- | Substituting into a shifted term at the same cutoff cancels identically.
substShiftL :: foreach (c :: Nat) (s :: LTerm) (t :: LTerm) -> substL c s (shiftL c t) :~: t
substShiftL c _ (LVar x) = case thickShiftVar c x of Refl -> Refl
substShiftL c s (LLam b) = case substShiftL (Succ c) (shiftL Zero s) b of Refl -> Refl
substShiftL c s (LApp f a) = case substShiftL c s f of
    Refl -> case substShiftL c s a of Refl -> Refl
substShiftL _ _ LY = Refl
substShiftL _ _ (LProbe _) = Refl

-- | Shifting above a substitution cutoff commutes with substitution.
shiftSubstL ::
    forall {c1 :: Nat} {c2 :: Nat}.
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (s :: LTerm) (t :: LTerm) ->
    shiftL c2 (substL c1 s t) :~: substL c1 (shiftL c2 s) (shiftL (Succ c2) t)
shiftSubstL c1 c2 le _ (LVar x) = case tri x c1 of
    TriLt lt -> case thickLt c1 x lt of
        Refl ->
            let lt2 = ltLeTrans lt le
             in case shiftVarLt c2 x lt2 of
                    Refl -> case shiftVarLt (Succ c2) x (leSuccR lt2) of
                        Refl -> case thickLt c1 x lt of Refl -> Refl
    TriEq Refl -> case thickEq c1 of
        Refl -> case shiftVarLt (Succ c2) c1 (LESucc le) of
            Refl -> case thickEq c1 of Refl -> Refl
    TriGt y Refl le1 -> case thickGt c1 y le1 of
        Refl -> case tri y c2 of
            TriLt lt2 -> case shiftVarLt c2 y lt2 of
                Refl -> case shiftVarLt (Succ c2) (Succ y) (LESucc lt2) of
                    Refl -> case thickGt c1 y le1 of Refl -> Refl
            TriEq Refl -> case shiftVarGe c2 c2 (leRefl c2) of
                Refl -> case shiftVarGe (Succ c2) (Succ c2) (leRefl (Succ c2)) of
                    Refl -> case thickGt c1 (Succ c2) (leSuccR le1) of Refl -> Refl
            TriGt z Refl le2 -> case shiftVarGe c2 (Succ z) (leSuccR le2) of
                Refl -> case shiftVarGe (Succ c2) (Succ (Succ z)) (LESucc (leSuccR le2)) of
                    Refl -> case thickGt c1 (Succ (Succ z)) (leSuccR le1) of Refl -> Refl
shiftSubstL c1 c2 le s (LLam b) = case shiftShiftL Zero c2 LEZero s of
    Refl -> case shiftSubstL (Succ c1) (Succ c2) (LESucc le) (shiftL Zero s) b of Refl -> Refl
shiftSubstL c1 c2 le s (LApp f a) = case shiftSubstL c1 c2 le s f of
    Refl -> case shiftSubstL c1 c2 le s a of Refl -> Refl
shiftSubstL _ _ _ _ LY = Refl
shiftSubstL _ _ _ _ (LProbe _) = Refl

-- | Shifting at or below a substitution cutoff commutes with substitution.
shiftSubstLGe ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (s :: LTerm) (t :: LTerm) ->
    shiftL c1 (substL c2 s t) :~: substL (Succ c2) (shiftL c1 s) (shiftL c1 t)
shiftSubstLGe c1 c2 le _ (LVar x) = case tri x c2 of
    TriLt lt -> case thickLt c2 x lt of
        Refl -> case tri x c1 of
            TriLt lt1 -> case shiftVarLt c1 x lt1 of
                Refl -> case thickLt (Succ c2) x (leSuccR lt) of Refl -> Refl
            TriEq Refl -> case shiftVarGe c1 c1 (leRefl c1) of
                Refl -> case thickLt (Succ c2) (Succ c1) (LESucc lt) of Refl -> Refl
            TriGt y Refl le1 -> case shiftVarGe c1 (Succ y) (leSuccR le1) of
                Refl -> case thickLt (Succ c2) (Succ (Succ y)) (LESucc lt) of Refl -> Refl
    TriEq Refl -> case thickEq c2 of
        Refl -> case shiftVarGe c1 c2 le of
            Refl -> case thickEq (Succ c2) of Refl -> Refl
    TriGt y Refl le2 -> case thickGt c2 y le2 of
        Refl -> case shiftVarGe c1 y (leTrans le le2) of
            Refl -> case shiftVarGe c1 (Succ y) (leSuccR (leTrans le le2)) of
                Refl -> case thickGt (Succ c2) (Succ y) (LESucc le2) of Refl -> Refl
shiftSubstLGe c1 c2 le s (LLam b) = case shiftShiftL Zero c1 LEZero s of
    Refl -> case shiftSubstLGe (Succ c1) (Succ c2) (LESucc le) (shiftL Zero s) b of Refl -> Refl
shiftSubstLGe c1 c2 le s (LApp f a) = case shiftSubstLGe c1 c2 le s f of
    Refl -> case shiftSubstLGe c1 c2 le s a of Refl -> Refl
shiftSubstLGe _ _ _ _ LY = Refl
shiftSubstLGe _ _ _ _ (LProbe _) = Refl

-- | Substitution composition law for @c1 <= c2@.
substSubstL ::
    foreach (c1 :: Nat) (c2 :: Nat) ->
    LE c1 c2 ->
    foreach (s2 :: LTerm) (s1 :: LTerm) (t :: LTerm) ->
    substL c2 s2 (substL c1 s1 t) :~: substL c1 (substL c2 s2 s1) (substL (Succ c2) (shiftL c1 s2) t)
substSubstL c1 c2 le s2 s1 (LVar x) = case tri x c1 of
    TriLt lt -> case thickLt c1 x lt of
        Refl ->
            let lt2 = ltLeTrans lt le
             in case thickLt c2 x lt2 of
                    Refl -> case thickLt (Succ c2) x (leSuccR lt2) of
                        Refl -> case thickLt c1 x lt of Refl -> Refl
    TriEq Refl -> case thickEq c1 of
        Refl -> case thickLt (Succ c2) c1 (LESucc le) of
            Refl -> case thickEq c1 of Refl -> Refl
    TriGt y Refl le1 -> case thickGt c1 y le1 of
        Refl -> case tri y c2 of
            TriLt lt2 -> case thickLt c2 y lt2 of
                Refl -> case thickLt (Succ c2) (Succ y) (LESucc lt2) of
                    Refl -> case thickGt c1 y le1 of Refl -> Refl
            TriEq Refl -> case thickEq c2 of
                Refl -> case thickEq (Succ c2) of
                    Refl -> case substShiftL c1 (substL c2 s2 s1) s2 of Refl -> Refl
            TriGt z Refl le2 -> case thickGt c2 z le2 of
                Refl -> case thickGt (Succ c2) (Succ z) (LESucc le2) of
                    Refl -> case thickGt c1 z (leTrans le le2) of Refl -> Refl
substSubstL c1 c2 le s2 s1 (LLam b) = case shiftShiftL Zero c1 LEZero s2 of
    Refl -> case shiftSubstLGe Zero c2 LEZero s2 s1 of
        Refl -> case substSubstL (Succ c1) (Succ c2) (LESucc le) (shiftL Zero s2) (shiftL Zero s1) b of Refl -> Refl
substSubstL c1 c2 le s2 s1 (LApp f a) = case substSubstL c1 c2 le s2 s1 f of
    Refl -> case substSubstL c1 c2 le s2 s1 a of Refl -> Refl
substSubstL _ _ _ _ _ LY = Refl
substSubstL _ _ _ _ _ (LProbe _) = Refl

-- | Shifting at @c <= u@ on a term already shifted @u@ times equals shifting @Succ u@ times.
shiftLShiftLN ::
    foreach (c :: Nat) (u :: Nat) ->
    LE c u ->
    foreach (t :: LTerm) ->
    shiftL c (shiftLN u t) :~: shiftLN (Succ u) t
shiftLShiftLN Zero _ LEZero _ = Refl
shiftLShiftLN (Succ _) Zero le _ = case le of {}
shiftLShiftLN (Succ c) (Succ u) (LESucc le) t =
    case shiftShiftL Zero c LEZero (shiftLN u t) of
        Refl -> case shiftLShiftLN c u le t of Refl -> Refl

-- | Shifting above @n@ commutes with @shiftLN n@.
shiftLNShiftL ::
    foreach (n :: Nat) (c :: Nat) (t :: LTerm) ->
    shiftL (plus n c) (shiftLN n t) :~: shiftLN n (shiftL c t)
shiftLNShiftL Zero _ _ = Refl
shiftLNShiftL (Succ n) c t =
    case shiftShiftL Zero (plus n c) LEZero (shiftLN n t) of
        Refl -> case shiftLNShiftL n c t of Refl -> Refl

shiftLNShiftLList ::
    foreach (n :: Nat) (c :: Nat) (ts :: List LTerm) ->
    shiftLList (plus n c) (shiftLNList n ts) :~: shiftLNList n (shiftLList c ts)
shiftLNShiftLList _ _ [] = Refl
shiftLNShiftLList n c (t : ts) = case shiftLNShiftL n c t of
    Refl -> case shiftLNShiftLList n c ts of Refl -> Refl

-- | Substituting above @n@ commutes with @shiftLN n@.
substLNShiftLN ::
    foreach (n :: Nat) (c :: Nat) (s :: LTerm) (t :: LTerm) ->
    substL (plus n c) (shiftLN n s) (shiftLN n t) :~: shiftLN n (substL c s t)
substLNShiftLN Zero _ _ _ = Refl
substLNShiftLN (Succ n) c s t =
    case shiftSubstLGe Zero (plus n c) LEZero (shiftLN n s) (shiftLN n t) of
        Refl -> case substLNShiftLN n c s t of Refl -> Refl

substLNShiftLNList ::
    foreach (n :: Nat) (c :: Nat) (s :: LTerm) (ts :: List LTerm) ->
    substLList (plus n c) (shiftLN n s) (shiftLNList n ts) :~: shiftLNList n (substLList c s ts)
substLNShiftLNList _ _ _ [] = Refl
substLNShiftLNList n c s (t : ts) = case substLNShiftLN n c s t of
    Refl -> case substLNShiftLNList n c s ts of Refl -> Refl

shiftLAppList ::
    foreach (c :: Nat) (f :: LTerm) (as :: List LTerm) ->
    shiftL c (appList f as) :~: appList (shiftL c f) (shiftLList c as)
shiftLAppList _ _ [] = Refl
shiftLAppList c f (a : as) = shiftLAppList c (LApp f a) as

substLAppList ::
    foreach (c :: Nat) (s :: LTerm) (f :: LTerm) (as :: List LTerm) ->
    substL c s (appList f as) :~: appList (substL c s f) (substLList c s as)
substLAppList _ _ _ [] = Refl
substLAppList c s f (a : as) = substLAppList c s (LApp f a) as

shiftLWrapLams ::
    foreach (n :: Nat) (c :: Nat) (b :: LTerm) ->
    shiftL c (wrapLams n b) :~: wrapLams n (shiftL (plus n c) b)
shiftLWrapLams Zero _ _ = Refl
shiftLWrapLams (Succ n) c b = case plusSucc n c of
    Refl -> case shiftLWrapLams n (Succ c) b of Refl -> Refl

substLWrapLams ::
    foreach (n :: Nat) (c :: Nat) (s :: LTerm) (b :: LTerm) ->
    substL c s (wrapLams n b) :~: wrapLams n (substL (plus n c) (shiftLN n s) b)
substLWrapLams Zero _ _ _ = Refl
substLWrapLams (Succ n) c s b = case plusSucc n c of
    Refl -> case shiftLNShift0 n s of
        Refl -> case substLWrapLams n (Succ c) (shiftL Zero s) b of Refl -> Refl
  where
    shiftLNShift0 :: foreach (k :: Nat) (u :: LTerm) -> shiftLN k (shiftL Zero u) :~: shiftL Zero (shiftLN k u)
    shiftLNShift0 Zero _ = Refl
    shiftLNShift0 (Succ k) u = case shiftLNShift0 k u of Refl -> Refl

-- | Truncating subtraction never exceeds its first argument.
subNatLe :: foreach (n :: Nat) (i :: Nat) -> LE (subNat n i) n
subNatLe n Zero = leRefl n
subNatLe Zero (Succ _) = LEZero
subNatLe (Succ n) (Succ i) = leSuccR (subNatLe n i)

-- | Helper splitting @LE u y@ into @y :~: plus u r@.
data SplitGe (u :: Nat) (y :: Nat) where
    SplitGe :: foreach (r :: Nat) -> y :~: plus u r -> SplitGe u y

splitGe :: foreach (u :: Nat) (y :: Nat) -> LE u y -> SplitGe u y
splitGe Zero y LEZero = SplitGe y Refl
splitGe (Succ u) (Succ y) (LESucc le) = case splitGe u y le of
    SplitGe r Refl -> SplitGe r Refl

lookupAtDepthLt ::
    foreach (origU :: Nat) (origX :: Nat) (es :: List LTerm) (u :: Nat) (x :: Nat) ->
    LTNat x u ->
    lookupAtDepthL origU origX es u x :~: LVar origX
lookupAtDepthLt _ _ _ Zero _ lt = case lt of {}
lookupAtDepthLt _ _ _ (Succ _) Zero _ = Refl
lookupAtDepthLt origU origX es (Succ u) (Succ x) (LESucc lt) = lookupAtDepthLt origU origX es u x lt

lookupAtDepthPlus ::
    foreach (origU :: Nat) (origX :: Nat) (es :: List LTerm) (u :: Nat) (r :: Nat) ->
    lookupAtDepthL origU origX es u (plus u r) :~: lookupTailL origU es r
lookupAtDepthPlus _ _ _ Zero _ = Refl
lookupAtDepthPlus origU origX es (Succ u) r = lookupAtDepthPlus origU origX es u r

-- | Empty parallel substitution is the identity at any binder depth.
psubstLNil :: foreach (u :: Nat) (t :: LTerm) -> psubstL u [] t :~: t
psubstLNil u (LVar x) = case tri x u of
    TriLt lt -> lookupAtDepthLt u x [] u x lt
    TriEq Refl -> case plusZero u of
        Refl -> case lookupAtDepthPlus u u [] u Zero of Refl -> Refl
    TriGt y Refl le -> case splitGe u y le of
        SplitGe r Refl -> case plusSucc u r of
            Refl -> case lookupAtDepthPlus u (Succ (plus u r)) [] u (Succ r) of Refl -> Refl
psubstLNil u (LLam b) = case psubstLNil (Succ u) b of Refl -> Refl
psubstLNil u (LApp f a) = case psubstLNil u f of
    Refl -> case psubstLNil u a of Refl -> Refl
psubstLNil _ LY = Refl
psubstLNil _ (LProbe _) = Refl

-- | Parallel substitution distributes over 'appList'.
psubstLAppList ::
    foreach (u :: Nat) (es :: List LTerm) (f :: LTerm) (as :: List LTerm) ->
    psubstL u es (appList f as) :~: appList (psubstL u es f) (psubstLList u es as)
psubstLAppList _ _ _ [] = Refl
psubstLAppList u es f (a : as) = psubstLAppList u es (LApp f a) as

-- | Shifting at depth 0 commutes with parallel substitution by incrementing the binder depth.
psubstLShift0 ::
    foreach (u :: Nat) (es :: List LTerm) (t :: LTerm) ->
    psubstL (Succ u) es (shiftL u t) :~: shiftL u (psubstL u es t)
psubstLShift0 u es (LVar x) = case tri x u of
    TriLt lt -> case shiftVarLt u x lt of
        Refl -> case lookupAtDepthLt (Succ u) x es (Succ u) x (leSuccR lt) of
            Refl -> case lookupAtDepthLt u x es u x lt of
                Refl -> case shiftVarLt u x lt of Refl -> Refl
    TriEq Refl -> case shiftVarGe u u (leRefl u) of
        Refl -> case plusZero u of
            Refl -> case lookupAtDepthPlus (Succ u) (Succ u) es (Succ u) Zero of
                Refl -> case lookupAtDepthPlus u u es u Zero of
                    Refl -> shiftTail u es Zero
    TriGt y Refl le -> case shiftVarGe u (Succ y) (leSuccR le) of
        Refl -> case splitGe u y le of
            SplitGe r Refl -> case plusSucc u r of
                Refl -> case lookupAtDepthPlus (Succ u) (Succ (Succ (plus u r))) es (Succ u) (Succ r) of
                    Refl -> case lookupAtDepthPlus u (Succ (plus u r)) es u (Succ r) of
                        Refl -> shiftTail u es (Succ r)
  where
    shiftTail ::
        foreach (k :: Nat) (xs :: List LTerm) (j :: Nat) ->
        lookupTailL (Succ k) xs j :~: shiftL k (lookupTailL k xs j)
    shiftTail k [] j = case shiftVarGe k (plus k j) (leAddR @j k) of Refl -> Refl
    shiftTail k (e : _) Zero = case shiftLShiftLN k k (leRefl k) e of Refl -> Refl
    shiftTail k (_ : xs) (Succ j) = shiftTail k xs j
psubstLShift0 u es (LLam b) = case psubstLShift0 (Succ u) es b of Refl -> Refl
psubstLShift0 u es (LApp f a) = case psubstLShift0 u es f of
    Refl -> case psubstLShift0 u es a of Refl -> Refl
psubstLShift0 _ _ LY = Refl
psubstLShift0 _ _ (LProbe _) = Refl

-- | Substituting the head entry merges cleanly into parallel substitution.
psubstLCons ::
    foreach (u :: Nat) (a :: LTerm) (es :: List LTerm) (t :: LTerm) ->
    substL u (shiftLN u a) (psubstL (Succ u) es t) :~: psubstL u (a : es) t
psubstLCons u a es (LVar x) = case tri x u of
    TriLt lt -> case lookupAtDepthLt (Succ u) x es (Succ u) x (leSuccR lt) of
        Refl -> case thickLt u x lt of
            Refl -> case lookupAtDepthLt u x (a : es) u x lt of Refl -> Refl
    TriEq Refl -> case lookupAtDepthLt (Succ u) u es (Succ u) u (leRefl (Succ u)) of
        Refl -> case thickEq u of
            Refl -> case plusZero u of
                Refl -> case lookupAtDepthPlus u u (a : es) u Zero of Refl -> Refl
    TriGt y Refl le -> case splitGe u y le of
        SplitGe r Refl -> case plusSucc u r of
            Refl -> case lookupAtDepthPlus (Succ u) (Succ (plus u r)) es (Succ u) r of
                Refl -> case lookupAtDepthPlus u (Succ (plus u r)) (a : es) u (Succ r) of
                    Refl -> substTail u a es r
  where
    substTail ::
        foreach (k :: Nat) (s :: LTerm) (xs :: List LTerm) (j :: Nat) ->
        substL k (shiftLN k s) (lookupTailL (Succ k) xs j) :~: lookupTailL k xs j
    substTail k _ [] j = case thickGt k (plus k j) (leAddR @j k) of Refl -> Refl
    substTail k s (e : _) Zero =
        case shiftLShiftLN k k (leRefl k) e of
            Refl -> substShiftL k (shiftLN k s) (shiftLN k e)
    substTail k s (_ : xs) (Succ j) = substTail k s xs j
psubstLCons u a es (LLam b) = case psubstLCons (Succ u) a es b of Refl -> Refl
psubstLCons u a es (LApp f x) = case psubstLCons u a es f of
    Refl -> case psubstLCons u a es x of Refl -> Refl
psubstLCons _ _ _ LY = Refl
psubstLCons _ _ _ (LProbe _) = Refl

-- | Parallel substitution of @n@ terms cancels @shiftLN n@.
psubstLShiftLN ::
    foreach (es :: List LTerm) (n :: Nat) (t :: LTerm) ->
    Len es n ->
    psubstL Zero es (shiftLN n t) :~: t
psubstLShiftLN [] Zero t LenNil = psubstLNil Zero t
psubstLShiftLN (e : es) (Succ n) t (LenCons len) =
    case psubstLCons Zero e es (shiftL Zero (shiftLN n t)) of
        Refl -> case psubstLShift0 Zero es (shiftLN n t) of
            Refl -> case substShiftL Zero e (psubstL Zero es (shiftLN n t)) of
                Refl -> psubstLShiftLN es n t len

psubstLShiftLNList ::
    foreach (es :: List LTerm) (n :: Nat) (ts :: List LTerm) ->
    Len es n ->
    psubstLList Zero es (shiftLNList n ts) :~: ts
psubstLShiftLNList _ _ [] _ = Refl
psubstLShiftLNList es n (t : ts) len = case psubstLShiftLN es n t len of
    Refl -> case psubstLShiftLNList es n ts len of Refl -> Refl

-- | Applying @n@ nested lambdas to @n@ arguments performs parallel substitution in @n@ head beta steps.
appWrapLamsGen ::
    foreach (n :: Nat) (es :: List LTerm) (body :: LTerm) (as :: List LTerm) ->
    Len as n ->
    LamStepsTo
        (appList (wrapLams n (psubstL n es body)) as)
        (psubstL Zero (revAccL as es) body)
appWrapLamsGen Zero _ _ [] LenNil = StarRefl
appWrapLamsGen (Succ n) es body (a : as) (LenCons len) =
    case substLWrapLams n Zero a (psubstL (Succ n) es body) of
        Refl -> case plusZero n of
            Refl -> case psubstLCons n a es body of
                Refl ->
                    StarStep
                        ( lamStepAppList
                            as
                            ( LBeta ::
                                LamStep
                                    (LApp (LLam (wrapLams n (psubstL (Succ n) es body))) a)
                                    (substL Zero a (wrapLams n (psubstL (Succ n) es body)))
                            )
                        )
                        (appWrapLamsGen n (a : es) body as len)

appWrapLams ::
    foreach (n :: Nat) (body :: LTerm) (as :: List LTerm) ->
    Len as n ->
    LamStepsTo (appList (wrapLams n body) as) (psubstL Zero (revL as) body)
appWrapLams n body as len = case psubstLNil n body of
    Refl -> appWrapLamsGen n [] body as len

lookupToTail :: foreach (xs :: List LTerm) (j :: Nat) (x :: LTerm) -> Lookup xs j x -> lookupTailL Zero xs j :~: x
lookupToTail (_ : _) Zero _ LHere = Refl
lookupToTail (_ : xs) (Succ j) x (LThere hit) = lookupToTail xs j x hit

lookupTailRevAcc ::
    foreach (xs :: List LTerm) (acc :: List LTerm) (m :: Nat) (j :: Nat) (x :: LTerm) ->
    Len xs m ->
    Lookup acc j x ->
    lookupTailL Zero (revAccL xs acc) (plus m j) :~: x
lookupTailRevAcc [] acc Zero j x LenNil hit = lookupToTail acc j x hit
lookupTailRevAcc (y : xs) acc (Succ m) j x (LenCons len) hit =
    case plusSucc m j of
        Refl -> lookupTailRevAcc xs (y : acc) m (Succ j) x len (LThere hit)

lookupRevAccL ::
    foreach (as :: List LTerm) (acc :: List LTerm) (n' :: Nat) (i :: Nat) (a :: LTerm) ->
    Len as (Succ n') ->
    Lookup as i a ->
    lookupTailL Zero (revAccL as acc) (subNat n' i) :~: a
lookupRevAccL (a : xs) acc n' Zero _ (LenCons len) LHere =
    case plusZero n' of
        Refl -> lookupTailRevAcc xs (a : acc) n' Zero a len LHere
lookupRevAccL (_ : xs) _ Zero (Succ _) _ (LenCons len) (LThere hit) = case len of
    LenNil -> case hit of {}
lookupRevAccL (x : xs) acc (Succ n'') (Succ i) a (LenCons len) (LThere hit) =
    lookupRevAccL xs (x : acc) n'' i a len hit

-- | Looking up @subNat n' i@ in @revL as@ retrieves element @i@ of @as@.
lookupRevL ::
    foreach (as :: List LTerm) (n' :: Nat) (i :: Nat) (a :: LTerm) ->
    Len as (Succ n') ->
    Lookup as i a ->
    lookupTailL Zero (revL as) (subNat n' i) :~: a
lookupRevL as n' i a len hit = lookupRevAccL as [] n' i a len hit
