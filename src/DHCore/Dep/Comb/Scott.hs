{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Stage 1 of verified combinator compilation: Scott-encoding simulation from
pure erased runtime terms ('RTerm') and well-typed Dependent Core ('Expr') to
weak call-by-name untyped lambda reduction ('LamStep').

See Note [Pure fragment and arity-safe Scott simulation].
-}
module DHCore.Dep.Comb.Scott (
    -- * Weak call-by-name lambda reduction
    LamStep (..),
    LamStepsTo,
    lamStepAppList,
    lamStepsAppL,
    lamStepsAppList,

    -- * De Bruijn shifting, substitution, and parallel substitution lemmas for LTerm
    shiftShiftL,
    substShiftL,
    shiftSubstL,
    shiftSubstLGe,
    substSubstL,
    shiftLShiftLN,
    shiftLNShiftL,
    substLNShiftLN,
    psubstLNil,
    psubstLShift0,
    psubstLCons,
    psubstLShiftLN,
    psubstLAppList,

    -- * Pure fragment predicates and Scott-encoding translation lemmas
    PureSlots (..),
    PureRTerm (..),
    PureRTerms (..),
    pureRTermShift,
    pureRTermSubst,
    pureRTermApplyOrd,
    rtermToLamShift,
    rtermToLamSubst,
    rtermToLamApplyOrd,

    -- * Arity-safe runtime stepping and Stage 1 simulation theorems
    AritySafeStep (..),
    aritySafeStepPure,
    scottStep,
    scottSteps,
    typedStepToAritySafe,
    typedStepsToAritySafe,
    typedStepsToLam,

    -- * Observable Scott constructor probing
    probeListLLen,
    probeListLLookup,
    scottConArgsProbe,
    scottConProbe,
) where

import DHCore.Dep.Comb.Lambda (
    LTerm (..),
    appList (..),
    appProbesL (..),
    conCount (..),
    conListLen (..),
    declConCount (..),
    lookupAtDepthL (..),
    lookupTailL (..),
    lowerArgs (..),
    probeListL (..),
    psubstL (..),
    psubstLList (..),
    revAccL (..),
    revL (..),
    rtermToLam (..),
    rtermsToLam (..),
    scottCon (..),
    shiftL (..),
    shiftLList (..),
    shiftLN (..),
    shiftLNList (..),
    subNat (..),
    substL (..),
    substLList (..),
    wrapLams (..),
 )
import DHCore.Dep.Context (tConSpineConApp)
import DHCore.Dep.EraseThm (eraseStep)
import DHCore.Dep.EraseThm.CallByNeed (lookupAlt)
import DHCore.Dep.EraseThm.Runtime (
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
 )
import DHCore.Dep.EraseThm.RuntimeLemmas (substShiftRTerm)
import DHCore.Dep.EraseThm.Step (
    AtIrrel (..),
    RStep (..),
    RValue (..),
    eraseOpenPack,
    eraseSubstEs,
    eraseTerm (..),
    eraseTerms (..),
    irrelSubst,
    rApplyOrd (..),
    rValueNoStep,
    stepTarget,
 )
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Sig (AlgDecl (..), AlgEq (..), Con (..), Decl (..), LookupAlg (..), Sig, lookupAlgUnique, lookupUnique, lookupVal, slotOrder (..))
import DHCore.Dep.Step (Step (..), StepsTo, pushedParts)
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldStep (..), FieldsReady (..), LazySlot (..), disjointFields)
import DHCore.Dep.Syntax (
    Expr (..),
    MatchFlag (..),
    SlotTag (..),
    Ty (..),
    appendTys (..),
    applyTyArgs (..),
    replE (..),
    shiftRepl (..),
    substEs (..),
    tConApp (..),
    tConSpineAcc (..),
    termRepl (..),
    typeRepl (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (AltsOk (..), AltsROk (..), Entry (..), HasKind, HasType (..), KArgs (..), LookupEntry (..), WfSig)
import Data.Kind (Type)
import Data.List.Dependent.All (Lookup (..))
import Data.List.Thinning.Dependent (
    Len (..),
    shiftVar (..),
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVarE,
    thick (..),
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusSucc, plusZero)
import Data.Nat.Order.Dependent (
    LE (..),
    LTNat,
    Tri (..),
    leAddR,
    leRefl,
    leSuccR,
    leTrans,
    ltLeTrans,
    tri,
 )
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..), starSingle, starTrans)
import Data.Retained.Dependent (Is (..), Is2 (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Pure fragment and arity-safe Scott simulation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Stage 1 translates erased runtime terms ('RTerm') to untyped lambda terms
('LTerm') using Scott constructors ('scottCon'). Two preconditions delineate
the exact verified fragment:

  1. Literal-free purity ('PureRTerm' / 'PureSlots'): excludes 'RLit',
     'RCaseLit', and 'TagPrim' constructor slots, which have no native
     unboxed machine representation in pure Iota. 'PureRTerm' is closed under
     shifting, substitution, 'rApplyOrd', and every pure runtime step.
  2. Case arity alignment ('AritySafeStep'): an untyped 'RCase' or 'RCaseR'
     on @RCon d i ord es@ requires @Len alts (conCount sig d)@ so that the
     @n@-argument Scott selector receives exactly @n@ alternative arguments.
     For every closed well-typed 'Expr' ('HasType sig [] e a'), 'AltsOk' and
     'AltsROk' certify this length automatically along every 'StepsTo' trace
     ('typedStepsToLam').
-}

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

--------------------------------------------------------------------------------
-- Part 3: Pure fragment predicates and Scott-encoding translation lemmas
--------------------------------------------------------------------------------

-- | Pure constructor fields: no strict primitive 'TagPrim' slots, and every runtime field is 'PureRTerm'.
type PureSlots :: List SlotTag -> List RTerm -> Type
data PureSlots ord es where
    PSEnd :: PureSlots [] []
    PSErased :: ErasedSlot t -> PureSlots ord es -> PureSlots (t : ord) es
    PSTm :: PureRTerm e -> PureSlots ord es -> PureSlots (TagTm : ord) (e : es)

-- | Pure literal-free runtime terms ('RLit', 'RCaseLit', and 'TagPrim' excluded).
type PureRTerm :: RTerm -> Type
data PureRTerm e where
    PRTVar :: PureRTerm (RVar x)
    PRTLam :: PureRTerm b -> PureRTerm (RLam b)
    PRTApp :: PureRTerm f -> PureRTerm a -> PureRTerm (RApp f a)
    PRTBox :: PureRTerm b -> PureRTerm (RBox b)
    PRTUnbox :: PureRTerm e -> PureRTerm (RUnbox e)
    PRTCoLam :: PureRTerm b -> PureRTerm (RCoLam b)
    PRTCoApp :: PureRTerm e -> PureRTerm (RCoApp e)
    PRTCon :: PureSlots ord es -> PureRTerm (RCon d i ord es)
    PRTCase :: PureRTerm e -> PureRTerms alts -> PureRTerm (RCase e alts)
    PRTCaseR :: PureRTerm e -> PureRTerms alts -> PureRTerm (RCaseR e alts)
    PRTLet :: PureRTerm e -> PureRTerm b -> PureRTerm (RLet e b)
    PRTFix :: PureRTerm e -> PureRTerm (RFix e)
    PRTAbsurd :: PureRTerm RAbsurd

-- | Pointwise 'PureRTerm' over a list of runtime terms.
type PureRTerms :: List RTerm -> Type
data PureRTerms es where
    PRTsNil :: PureRTerms []
    PRTsCons :: PureRTerm e -> PureRTerms es -> PureRTerms (e : es)

pureSlotsNoFieldStep :: PureSlots ord es -> FieldStep RLit RStep ord es fs -> r
pureSlotsNoFieldStep PSEnd st = case st of {}
pureSlotsNoFieldStep (PSErased _ rest) (FieldPastErased _ st) = pureSlotsNoFieldStep rest st
pureSlotsNoFieldStep (PSErased e _) (FieldPastLazy l _) = disjointFields e l
pureSlotsNoFieldStep (PSErased e _) (FieldHere _) = case e of {}
pureSlotsNoFieldStep (PSErased e _) (FieldPastPrim _) = case e of {}
pureSlotsNoFieldStep (PSTm _ rest) (FieldPastLazy _ st) = pureSlotsNoFieldStep rest st
pureSlotsNoFieldStep (PSTm _ _) (FieldPastErased e _) = case e of {}

pureSlotsShift :: foreach (c :: Nat) (ord :: List SlotTag) (es :: List RTerm) -> PureSlots ord es -> PureSlots ord (shiftRTerms c es)
pureSlotsShift c ord es ps = case ps of
    PSEnd -> PSEnd
    PSErased t rest -> case ord of
        _ : ord' -> PSErased t (pureSlotsShift c ord' es rest)
    PSTm pe rest -> case ord of
        _ : ord' -> case es of
            e : es' -> PSTm (pureRTermShift c e pe) (pureSlotsShift c ord' es' rest)

pureRTermShift :: foreach (c :: Nat) (e :: RTerm) -> PureRTerm e -> PureRTerm (shiftRTerm c e)
pureRTermShift _ _ PRTVar = PRTVar
pureRTermShift c (RLam b) (PRTLam pb) = PRTLam (pureRTermShift (Succ c) b pb)
pureRTermShift c (RApp f a) (PRTApp pf pa) = PRTApp (pureRTermShift c f pf) (pureRTermShift c a pa)
pureRTermShift c (RBox b) (PRTBox pb) = PRTBox (pureRTermShift (Succ c) b pb)
pureRTermShift c (RUnbox e) (PRTUnbox pe) = PRTUnbox (pureRTermShift c e pe)
pureRTermShift c (RCoLam b) (PRTCoLam pb) = PRTCoLam (pureRTermShift (Succ c) b pb)
pureRTermShift c (RCoApp e) (PRTCoApp pe) = PRTCoApp (pureRTermShift c e pe)
pureRTermShift c (RCon _ _ ord es) (PRTCon ps) = PRTCon (pureSlotsShift c ord es ps)
pureRTermShift c (RCase e alts) (PRTCase pe pas) = PRTCase (pureRTermShift c e pe) (pureRTermsShift c alts pas)
pureRTermShift c (RCaseR e alts) (PRTCaseR pe pas) = PRTCaseR (pureRTermShift c e pe) (pureRTermsShift c alts pas)
pureRTermShift c (RLet e b) (PRTLet pe pb) = PRTLet (pureRTermShift c e pe) (pureRTermShift (Succ c) b pb)
pureRTermShift c (RFix e) (PRTFix pe) = PRTFix (pureRTermShift (Succ c) e pe)
pureRTermShift _ _ PRTAbsurd = PRTAbsurd

pureRTermsShift :: foreach (c :: Nat) (es :: List RTerm) -> PureRTerms es -> PureRTerms (shiftRTerms c es)
pureRTermsShift _ [] PRTsNil = PRTsNil
pureRTermsShift c (e : es) (PRTsCons pe pes) = PRTsCons (pureRTermShift c e pe) (pureRTermsShift c es pes)

pureSlotsSubst ::
    foreach (c :: Nat) (s :: RTerm) (ord :: List SlotTag) (es :: List RTerm) ->
    PureRTerm s ->
    PureSlots ord es ->
    PureSlots ord (substRTerms c s es)
pureSlotsSubst c s ord es ps pslots = case pslots of
    PSEnd -> PSEnd
    PSErased t rest -> case ord of
        _ : ord' -> PSErased t (pureSlotsSubst c s ord' es ps rest)
    PSTm pe rest -> case ord of
        _ : ord' -> case es of
            e : es' -> PSTm (pureRTermSubst c s e ps pe) (pureSlotsSubst c s ord' es' ps rest)

pureRTermSubst ::
    foreach (c :: Nat) (s :: RTerm) (e :: RTerm) ->
    PureRTerm s ->
    PureRTerm e ->
    PureRTerm (substRTerm c s e)
pureRTermSubst c _ (RVar x) ps PRTVar = case thick c x of
    Nothing -> ps
    Just _ -> PRTVar
pureRTermSubst c s (RLam b) ps (PRTLam pb) = PRTLam (pureRTermSubst (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb)
pureRTermSubst c s (RApp f a) ps (PRTApp pf pa) = PRTApp (pureRTermSubst c s f ps pf) (pureRTermSubst c s a ps pa)
pureRTermSubst c s (RBox b) ps (PRTBox pb) = PRTBox (pureRTermSubst (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb)
pureRTermSubst c s (RUnbox e) ps (PRTUnbox pe) = PRTUnbox (pureRTermSubst c s e ps pe)
pureRTermSubst c s (RCoLam b) ps (PRTCoLam pb) = PRTCoLam (pureRTermSubst (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb)
pureRTermSubst c s (RCoApp e) ps (PRTCoApp pe) = PRTCoApp (pureRTermSubst c s e ps pe)
pureRTermSubst c s (RCon _ _ ord es) ps (PRTCon pslots) = PRTCon (pureSlotsSubst c s ord es ps pslots)
pureRTermSubst c s (RCase e alts) ps (PRTCase pe pas) = PRTCase (pureRTermSubst c s e ps pe) (pureRTermsSubst c s alts ps pas)
pureRTermSubst c s (RCaseR e alts) ps (PRTCaseR pe pas) = PRTCaseR (pureRTermSubst c s e ps pe) (pureRTermsSubst c s alts ps pas)
pureRTermSubst c s (RLet e b) ps (PRTLet pe pb) =
    PRTLet (pureRTermSubst c s e ps pe) (pureRTermSubst (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb)
pureRTermSubst c s (RFix e) ps (PRTFix pe) = PRTFix (pureRTermSubst (Succ c) (shiftRTerm Zero s) e (pureRTermShift Zero s ps) pe)
pureRTermSubst _ _ RAbsurd _ PRTAbsurd = PRTAbsurd

pureRTermsSubst ::
    foreach (c :: Nat) (s :: RTerm) (es :: List RTerm) ->
    PureRTerm s ->
    PureRTerms es ->
    PureRTerms (substRTerms c s es)
pureRTermsSubst _ _ [] _ PRTsNil = PRTsNil
pureRTermsSubst c s (e : es) ps (PRTsCons pe pes) = PRTsCons (pureRTermSubst c s e ps pe) (pureRTermsSubst c s es ps pes)

pureRTermLookup :: PureRTerms alts -> Lookup alts i alt -> PureRTerm alt
pureRTermLookup PRTsNil hit = case hit of {}
pureRTermLookup (PRTsCons pa _) LHere = pa
pureRTermLookup (PRTsCons _ pas) (LThere hit) = pureRTermLookup pas hit

pureRTermApplyOrd ::
    PureRTerm alt ->
    PureSlots ord es ->
    PureRTerm (rApplyOrd ord alt es)
pureRTermApplyOrd pa PSEnd = pa
pureRTermApplyOrd pa (PSErased EraseTy rest) = pureRTermApplyOrd (PRTUnbox pa) rest
pureRTermApplyOrd pa (PSErased EraseTyK rest) = pureRTermApplyOrd (PRTUnbox pa) rest
pureRTermApplyOrd pa (PSErased EraseTyArr rest) = pureRTermApplyOrd (PRTUnbox pa) rest
pureRTermApplyOrd pa (PSErased EraseCo rest) = pureRTermApplyOrd (PRTCoApp pa) rest
pureRTermApplyOrd pa (PSTm pe rest) = pureRTermApplyOrd (PRTApp pa pe) rest

lowerArgsShift ::
    foreach (sig :: Sig) (c :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    PureSlots ord es ->
    lowerArgs sig ord (shiftRTerms c es) :~: shiftLList c (lowerArgs sig ord es)
lowerArgsShift sig c ord es ps = case ps of
    PSEnd -> Refl
    PSErased tag rest -> case ord of
        _ : ord' -> case tag of
            EraseTy -> case lowerArgsShift sig c ord' es rest of Refl -> Refl
            EraseTyK -> case lowerArgsShift sig c ord' es rest of Refl -> Refl
            EraseTyArr -> case lowerArgsShift sig c ord' es rest of Refl -> Refl
            EraseCo -> case lowerArgsShift sig c ord' es rest of Refl -> Refl
    PSTm pe rest -> case ord of
        _ : ord' -> case es of
            e : es' -> case rtermToLamShift sig c e pe of
                Refl -> case lowerArgsShift sig c ord' es' rest of Refl -> Refl

scottConShift ::
    foreach (n :: Nat) (i :: Nat) (c :: Nat) (args :: List LTerm) ->
    shiftL c (scottCon n i args) :~: scottCon n i (shiftLList c args)
scottConShift Zero _ _ _ = Refl
scottConShift (Succ n') i c args =
    case shiftLWrapLams (Succ n') c (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) of
        Refl -> case shiftLAppList (plus (Succ n') c) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl ->
                let ltIdx = leTrans (LESucc (subNatLe n' i)) (leAddR @c (Succ n'))
                 in case shiftVarLt (plus (Succ n') c) (subNat n' i) ltIdx of
                        Refl -> case shiftLNShiftLList (Succ n') c args of Refl -> Refl

-- | Scott encoding commutes with shifting on pure runtime terms.
rtermToLamShift ::
    foreach (sig :: Sig) (c :: Nat) (e :: RTerm) ->
    PureRTerm e ->
    rtermToLam sig (shiftRTerm c e) :~: shiftL c (rtermToLam sig e)
rtermToLamShift _ _ (RVar _) PRTVar = Refl
rtermToLamShift sig c (RLam b) (PRTLam pb) = case rtermToLamShift sig (Succ c) b pb of Refl -> Refl
rtermToLamShift sig c (RApp f a) (PRTApp pf pa) = case rtermToLamShift sig c f pf of
    Refl -> case rtermToLamShift sig c a pa of Refl -> Refl
rtermToLamShift sig c (RBox b) (PRTBox pb) = case rtermToLamShift sig (Succ c) b pb of Refl -> Refl
rtermToLamShift sig c (RUnbox e) (PRTUnbox pe) = case rtermToLamShift sig c e pe of Refl -> Refl
rtermToLamShift sig c (RCoLam b) (PRTCoLam pb) = case rtermToLamShift sig (Succ c) b pb of Refl -> Refl
rtermToLamShift sig c (RCoApp e) (PRTCoApp pe) = case rtermToLamShift sig c e pe of Refl -> Refl
rtermToLamShift sig c (RCon d i ord es) (PRTCon ps) = case lowerArgsShift sig c ord es ps of
    Refl -> case scottConShift (conCount sig d) i c (lowerArgs sig ord es) of Refl -> Refl
rtermToLamShift sig c (RCase e alts) (PRTCase pe pas) = case rtermToLamShift sig c e pe of
    Refl -> case rtermsToLamShift sig c alts pas of
        Refl -> case shiftLAppList c (rtermToLam sig e) (rtermsToLam sig alts) of Refl -> Refl
rtermToLamShift sig c (RCaseR e alts) (PRTCaseR pe pas) = case rtermToLamShift sig c e pe of
    Refl -> case rtermsToLamShift sig c alts pas of
        Refl -> case shiftLAppList c (rtermToLam sig e) (rtermsToLam sig alts) of Refl -> Refl
rtermToLamShift sig c (RLet e b) (PRTLet pe pb) = case rtermToLamShift sig c e pe of
    Refl -> case rtermToLamShift sig (Succ c) b pb of Refl -> Refl
rtermToLamShift sig c (RFix e) (PRTFix pe) = case rtermToLamShift sig (Succ c) e pe of Refl -> Refl
rtermToLamShift _ _ RAbsurd PRTAbsurd = Refl

rtermsToLamShift ::
    foreach (sig :: Sig) (c :: Nat) (es :: List RTerm) ->
    PureRTerms es ->
    rtermsToLam sig (shiftRTerms c es) :~: shiftLList c (rtermsToLam sig es)
rtermsToLamShift _ _ [] PRTsNil = Refl
rtermsToLamShift sig c (e : es) (PRTsCons pe pes) = case rtermToLamShift sig c e pe of
    Refl -> case rtermsToLamShift sig c es pes of Refl -> Refl

lowerArgsSubst ::
    foreach (sig :: Sig) (c :: Nat) (s :: RTerm) (ord :: List SlotTag) (es :: List RTerm) ->
    PureRTerm s ->
    PureSlots ord es ->
    lowerArgs sig ord (substRTerms c s es) :~: substLList c (rtermToLam sig s) (lowerArgs sig ord es)
lowerArgsSubst sig c s ord es ps pslots = case pslots of
    PSEnd -> Refl
    PSErased tag rest -> case ord of
        _ : ord' -> case tag of
            EraseTy -> case lowerArgsSubst sig c s ord' es ps rest of Refl -> Refl
            EraseTyK -> case lowerArgsSubst sig c s ord' es ps rest of Refl -> Refl
            EraseTyArr -> case lowerArgsSubst sig c s ord' es ps rest of Refl -> Refl
            EraseCo -> case lowerArgsSubst sig c s ord' es ps rest of Refl -> Refl
    PSTm pe rest -> case ord of
        _ : ord' -> case es of
            e : es' -> case rtermToLamSubst sig c s e ps pe of
                Refl -> case lowerArgsSubst sig c s ord' es' ps rest of Refl -> Refl

scottConSubst ::
    foreach (n :: Nat) (i :: Nat) (c :: Nat) (s :: LTerm) (args :: List LTerm) ->
    substL c s (scottCon n i args) :~: scottCon n i (substLList c s args)
scottConSubst Zero _ _ _ _ = Refl
scottConSubst (Succ n') i c s args =
    case substLWrapLams (Succ n') c s (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) of
        Refl -> case substLAppList (plus (Succ n') c) (shiftLN (Succ n') s) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl ->
                let ltIdx = leTrans (LESucc (subNatLe n' i)) (leAddR @c (Succ n'))
                 in case thickLt (plus (Succ n') c) (subNat n' i) ltIdx of
                        Refl -> case substLNShiftLNList (Succ n') c s args of Refl -> Refl

-- | Scott encoding commutes with substitution on pure runtime terms.
rtermToLamSubst ::
    foreach (sig :: Sig) (c :: Nat) (s :: RTerm) (e :: RTerm) ->
    PureRTerm s ->
    PureRTerm e ->
    rtermToLam sig (substRTerm c s e) :~: substL c (rtermToLam sig s) (rtermToLam sig e)
rtermToLamSubst _ c _ (RVar x) _ PRTVar = case thick c x of
    Nothing -> Refl
    Just _ -> Refl
rtermToLamSubst sig c s (RLam b) ps (PRTLam pb) = case rtermToLamShift sig Zero s ps of
    Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb of Refl -> Refl
rtermToLamSubst sig c s (RApp f a) ps (PRTApp pf pa) = case rtermToLamSubst sig c s f ps pf of
    Refl -> case rtermToLamSubst sig c s a ps pa of Refl -> Refl
rtermToLamSubst sig c s (RBox b) ps (PRTBox pb) = case rtermToLamShift sig Zero s ps of
    Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb of Refl -> Refl
rtermToLamSubst sig c s (RUnbox e) ps (PRTUnbox pe) = case rtermToLamSubst sig c s e ps pe of Refl -> Refl
rtermToLamSubst sig c s (RCoLam b) ps (PRTCoLam pb) = case rtermToLamShift sig Zero s ps of
    Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb of Refl -> Refl
rtermToLamSubst sig c s (RCoApp e) ps (PRTCoApp pe) = case rtermToLamSubst sig c s e ps pe of Refl -> Refl
rtermToLamSubst sig c s (RCon d i ord es) ps (PRTCon pslots) = case lowerArgsSubst sig c s ord es ps pslots of
    Refl -> case scottConSubst (conCount sig d) i c (rtermToLam sig s) (lowerArgs sig ord es) of Refl -> Refl
rtermToLamSubst sig c s (RCase e alts) ps (PRTCase pe pas) = case rtermToLamSubst sig c s e ps pe of
    Refl -> case rtermsToLamSubst sig c s alts ps pas of
        Refl -> case substLAppList c (rtermToLam sig s) (rtermToLam sig e) (rtermsToLam sig alts) of Refl -> Refl
rtermToLamSubst sig c s (RCaseR e alts) ps (PRTCaseR pe pas) = case rtermToLamSubst sig c s e ps pe of
    Refl -> case rtermsToLamSubst sig c s alts ps pas of
        Refl -> case substLAppList c (rtermToLam sig s) (rtermToLam sig e) (rtermsToLam sig alts) of Refl -> Refl
rtermToLamSubst sig c s (RLet e b) ps (PRTLet pe pb) = case rtermToLamSubst sig c s e ps pe of
    Refl -> case rtermToLamShift sig Zero s ps of
        Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) b (pureRTermShift Zero s ps) pb of Refl -> Refl
rtermToLamSubst sig c s (RFix e) ps (PRTFix pe) = case rtermToLamShift sig Zero s ps of
    Refl -> case rtermToLamSubst sig (Succ c) (shiftRTerm Zero s) e (pureRTermShift Zero s ps) pe of Refl -> Refl
rtermToLamSubst _ _ _ RAbsurd _ PRTAbsurd = Refl

rtermsToLamSubst ::
    foreach (sig :: Sig) (c :: Nat) (s :: RTerm) (es :: List RTerm) ->
    PureRTerm s ->
    PureRTerms es ->
    rtermsToLam sig (substRTerms c s es) :~: substLList c (rtermToLam sig s) (rtermsToLam sig es)
rtermsToLamSubst _ _ _ [] _ PRTsNil = Refl
rtermsToLamSubst sig c s (e : es) ps (PRTsCons pe pes) = case rtermToLamSubst sig c s e ps pe of
    Refl -> case rtermsToLamSubst sig c s es ps pes of Refl -> Refl

-- | Applying lowered arguments to a translated alternative equals translating 'rApplyOrd'.
rtermToLamApplyOrd ::
    foreach (sig :: Sig) (ord :: List SlotTag) (alt :: RTerm) (es :: List RTerm) ->
    PureSlots ord es ->
    appList (rtermToLam sig alt) (lowerArgs sig ord es) :~: rtermToLam sig (rApplyOrd ord alt es)
rtermToLamApplyOrd sig ord alt es ps = case ps of
    PSEnd -> Refl
    PSErased tag rest -> case ord of
        _ : ord' -> case tag of
            EraseTy -> rtermToLamApplyOrd sig ord' (RUnbox alt) es rest
            EraseTyK -> rtermToLamApplyOrd sig ord' (RUnbox alt) es rest
            EraseTyArr -> rtermToLamApplyOrd sig ord' (RUnbox alt) es rest
            EraseCo -> rtermToLamApplyOrd sig ord' (RCoApp alt) es rest
    PSTm _ rest -> case ord of
        _ : ord' -> case es of
            e : es' -> rtermToLamApplyOrd sig ord' (RApp alt e) es' rest

--------------------------------------------------------------------------------
-- Part 4: Arity-safe runtime steps and Stage 1 Scott simulation
--------------------------------------------------------------------------------

-- | Pure runtime step with case-alternative count matching @conCount sig d@.
type AritySafeStep :: Sig -> RTerm -> RTerm -> Type
data AritySafeStep sig a b where
    ASBeta :: AritySafeStep sig (RApp (RLam b) e) (substRTerm Zero e b)
    ASUnbox :: AritySafeStep sig (RUnbox (RBox b)) (substRTerm Zero RAbsurd b)
    ASCoBeta :: AritySafeStep sig (RCoApp (RCoLam b)) (substRTerm Zero RAbsurd b)
    ASAppL :: AritySafeStep sig f f' -> AritySafeStep sig (RApp f e) (RApp f' e)
    ASUnboxCong :: AritySafeStep sig e e' -> AritySafeStep sig (RUnbox e) (RUnbox e')
    ASCoAppCong :: AritySafeStep sig f f' -> AritySafeStep sig (RCoApp f) (RCoApp f')
    ASCaseScrut :: AritySafeStep sig e e' -> AritySafeStep sig (RCase e alts) (RCase e' alts)
    ASCase ::
        Lookup alts i alt ->
        Len alts (conCount sig d) ->
        AritySafeStep sig (RCase (RCon d i ord es) alts) (rApplyOrd ord alt es)
    ASCaseRScrut :: AritySafeStep sig e e' -> AritySafeStep sig (RCaseR e alts) (RCaseR e' alts)
    ASCaseR ::
        Lookup alts i alt ->
        Len alts (conCount sig d) ->
        AritySafeStep sig (RCaseR (RCon d i ord es) alts) (RCoApp (rApplyOrd ord alt es))
    ASLet :: AritySafeStep sig (RLet e b) (substRTerm Zero e b)
    ASFix :: AritySafeStep sig (RFix e) (substRTerm Zero (RFix e) e)

aritySafeStepTarget :: foreach (a :: RTerm) -> AritySafeStep sig a b -> Is b
aritySafeStepTarget (RApp (RLam b) e) ASBeta = Is (substRTerm Zero e b)
aritySafeStepTarget (RUnbox (RBox b)) ASUnbox = Is (substRTerm Zero RAbsurd b)
aritySafeStepTarget (RCoApp (RCoLam b)) ASCoBeta = Is (substRTerm Zero RAbsurd b)
aritySafeStepTarget (RApp f e) (ASAppL st) = case aritySafeStepTarget f st of Is f' -> Is (RApp f' e)
aritySafeStepTarget (RUnbox e) (ASUnboxCong st) = case aritySafeStepTarget e st of Is e' -> Is (RUnbox e')
aritySafeStepTarget (RCoApp f) (ASCoAppCong st) = case aritySafeStepTarget f st of Is f' -> Is (RCoApp f')
aritySafeStepTarget (RCase e alts) (ASCaseScrut st) = case aritySafeStepTarget e st of Is e' -> Is (RCase e' alts)
aritySafeStepTarget (RCase (RCon _ _ ord es) alts) (ASCase hit _) = case lookupAlt alts hit of
    Is alt -> Is (rApplyOrd ord alt es)
aritySafeStepTarget (RCaseR e alts) (ASCaseRScrut st) = case aritySafeStepTarget e st of Is e' -> Is (RCaseR e' alts)
aritySafeStepTarget (RCaseR (RCon _ _ ord es) alts) (ASCaseR hit _) = case lookupAlt alts hit of
    Is alt -> Is (RCoApp (rApplyOrd ord alt es))
aritySafeStepTarget (RLet e b) ASLet = Is (substRTerm Zero e b)
aritySafeStepTarget (RFix e) ASFix = Is (substRTerm Zero (RFix e) e)

-- | Pure runtime steps preserve 'PureRTerm'.
aritySafeStepPure :: foreach (a :: RTerm) -> PureRTerm a -> AritySafeStep sig a b -> PureRTerm b
aritySafeStepPure (RApp (RLam b) e) (PRTApp (PRTLam pb) pe) ASBeta = pureRTermSubst Zero e b pe pb
aritySafeStepPure (RUnbox (RBox b)) (PRTUnbox (PRTBox pb)) ASUnbox = pureRTermSubst Zero RAbsurd b PRTAbsurd pb
aritySafeStepPure (RCoApp (RCoLam b)) (PRTCoApp (PRTCoLam pb)) ASCoBeta = pureRTermSubst Zero RAbsurd b PRTAbsurd pb
aritySafeStepPure (RApp f _) (PRTApp pf pa) (ASAppL st) = PRTApp (aritySafeStepPure f pf st) pa
aritySafeStepPure (RUnbox e) (PRTUnbox pe) (ASUnboxCong st) = PRTUnbox (aritySafeStepPure e pe st)
aritySafeStepPure (RCoApp f) (PRTCoApp pf) (ASCoAppCong st) = PRTCoApp (aritySafeStepPure f pf st)
aritySafeStepPure (RCase e _) (PRTCase pe pas) (ASCaseScrut st) = PRTCase (aritySafeStepPure e pe st) pas
aritySafeStepPure (RCase (RCon _ _ _ _) _) (PRTCase (PRTCon pslots) pas) (ASCase hit _) =
    pureRTermApplyOrd (pureRTermLookup pas hit) pslots
aritySafeStepPure (RCaseR e _) (PRTCaseR pe pas) (ASCaseRScrut st) = PRTCaseR (aritySafeStepPure e pe st) pas
aritySafeStepPure (RCaseR (RCon _ _ _ _) _) (PRTCaseR (PRTCon pslots) pas) (ASCaseR hit _) =
    PRTCoApp (pureRTermApplyOrd (pureRTermLookup pas hit) pslots)
aritySafeStepPure (RLet e b) (PRTLet pe pb) ASLet = pureRTermSubst Zero e b pe pb
aritySafeStepPure (RFix e) (PRTFix pe) ASFix = pureRTermSubst Zero (RFix e) e (PRTFix pe) pe

rtermsToLamLen :: foreach (sig :: Sig) (xs :: List RTerm) -> Len xs n -> Len (rtermsToLam sig xs) n
rtermsToLamLen _ [] LenNil = LenNil
rtermsToLamLen sig (x : xs) (LenCons len) = LenCons (rtermsToLamLen sig xs len)

rtermsToLamLookup ::
    foreach (sig :: Sig) (xs :: List RTerm) ->
    Lookup xs i x ->
    Lookup (rtermsToLam sig xs) i (rtermToLam sig x)
rtermsToLamLookup _ (x : xs) LHere = LHere
rtermsToLamLookup sig (x : xs) (LThere hit) = LThere (rtermsToLamLookup sig xs hit)

scottCaseSim ::
    foreach (n :: Nat) (i :: Nat) (args :: List LTerm) (alts :: List LTerm) (alt :: LTerm) ->
    Len alts n ->
    Lookup alts i alt ->
    LamStepsTo (appList (scottCon n i args) alts) (appList alt args)
scottCaseSim Zero _ _ _ _ LenNil hit = case hit of {}
scottCaseSim (Succ n') i args alts alt len hit =
    case appWrapLams (Succ n') (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) alts len of
        steps -> case psubstLAppList Zero (revL alts) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl -> case lookupRevL alts n' i alt len hit of
                Refl -> case psubstLShiftLNList (revL alts) (Succ n') args (revLen alts (Succ n') len) of
                    Refl -> steps
  where
    revAccLen ::
        foreach (xs :: List LTerm) (acc :: List LTerm) (m :: Nat) (k :: Nat) ->
        Len xs m ->
        Len acc k ->
        Len (revAccL xs acc) (plus m k)
    revAccLen [] _ Zero _ LenNil lAcc = lAcc
    revAccLen (x : xs) acc (Succ m) k (LenCons lXs) lAcc =
        case plusSucc m k of
            Refl -> revAccLen xs (x : acc) m (Succ k) lXs (LenCons lAcc)

    revLen :: foreach (xs :: List LTerm) (m :: Nat) -> Len xs m -> Len (revL xs) m
    revLen xs m lenXs = case plusZero m of
        Refl -> revAccLen xs [] m Zero lenXs LenNil

-- | Stage 1 single-step simulation: every pure arity-safe runtime step simulates in 'LamStepsTo'.
scottStep ::
    foreach (sig :: Sig) (a :: RTerm) (b :: RTerm) ->
    PureRTerm a ->
    AritySafeStep sig a b ->
    LamStepsTo (rtermToLam sig a) (rtermToLam sig b)
scottStep sig a b pa st = case st of
    ASBeta -> case a of
        RApp (RLam body) arg -> case pa of
            PRTApp (PRTLam pbody) parg -> case rtermToLamSubst sig Zero arg body parg pbody of
                Refl -> starSingle LBeta
    ASUnbox -> case a of
        RUnbox (RBox body) -> case pa of
            PRTUnbox (PRTBox pbody) -> case rtermToLamSubst sig Zero RAbsurd body PRTAbsurd pbody of
                Refl -> starSingle LBeta
    ASCoBeta -> case a of
        RCoApp (RCoLam body) -> case pa of
            PRTCoApp (PRTCoLam pbody) -> case rtermToLamSubst sig Zero RAbsurd body PRTAbsurd pbody of
                Refl -> starSingle LBeta
    ASAppL stF -> case a of
        RApp f _ -> case b of
            RApp f' _ -> case pa of
                PRTApp pf _ -> lamStepsAppL (scottStep sig f f' pf stF)
    ASUnboxCong stE -> case a of
        RUnbox e -> case b of
            RUnbox e' -> case pa of
                PRTUnbox pe -> lamStepsAppL (scottStep sig e e' pe stE)
    ASCoAppCong stE -> case a of
        RCoApp e -> case b of
            RCoApp e' -> case pa of
                PRTCoApp pe -> lamStepsAppL (scottStep sig e e' pe stE)
    ASCaseScrut stE -> case a of
        RCase e alts -> case b of
            RCase e' _ -> case pa of
                PRTCase pe _ -> lamStepsAppList (rtermsToLam sig alts) (scottStep sig e e' pe stE)
    ASCase hit len -> case a of
        RCase (RCon d i ord es) alts -> case pa of
            PRTCase (PRTCon pslots) _ -> case lookupAlt alts hit of
                Is alt -> case rtermToLamApplyOrd sig ord alt es pslots of
                    Refl ->
                        scottCaseSim
                            (conCount sig d)
                            i
                            (lowerArgs sig ord es)
                            (rtermsToLam sig alts)
                            (rtermToLam sig alt)
                            (rtermsToLamLen sig alts len)
                            (rtermsToLamLookup sig alts hit)
    ASCaseRScrut stE -> case a of
        RCaseR e alts -> case b of
            RCaseR e' _ -> case pa of
                PRTCaseR pe _ -> lamStepsAppL (lamStepsAppList (rtermsToLam sig alts) (scottStep sig e e' pe stE))
    ASCaseR hit len -> case a of
        RCaseR (RCon d i ord es) alts -> case pa of
            PRTCaseR (PRTCon pslots) _ -> case lookupAlt alts hit of
                Is alt -> case rtermToLamApplyOrd sig ord alt es pslots of
                    Refl ->
                        lamStepsAppL
                            ( scottCaseSim
                                (conCount sig d)
                                i
                                (lowerArgs sig ord es)
                                (rtermsToLam sig alts)
                                (rtermToLam sig alt)
                                (rtermsToLamLen sig alts len)
                                (rtermsToLamLookup sig alts hit)
                            )
    ASLet -> case a of
        RLet e body -> case pa of
            PRTLet pe pbody -> case rtermToLamSubst sig Zero e body pe pbody of
                Refl -> starSingle LBeta
    ASFix -> case a of
        RFix body -> case pa of
            PRTFix pbody -> case rtermToLamSubst sig Zero (RFix body) body (PRTFix pbody) pbody of
                Refl -> StarStep LFix (starSingle LBeta)

-- | Stage 1 multi-step simulation over pure arity-safe runtime steps.
scottSteps ::
    foreach (sig :: Sig) (a :: RTerm) (b :: RTerm) ->
    PureRTerm a ->
    Star (AritySafeStep sig) a b ->
    LamStepsTo (rtermToLam sig a) (rtermToLam sig b)
scottSteps _ _ _ _ StarRefl = StarRefl
scottSteps sig a b pa (StarStep st rest) = case aritySafeStepTarget a st of
    Is mid -> starTrans (scottStep sig a mid pa st) (scottSteps sig mid b (aritySafeStepPure a pa st) rest)

--------------------------------------------------------------------------------
-- Part 5: Lifting typed Dependent Core steps to arity-safe steps and LamStepsTo
--------------------------------------------------------------------------------

tConSpineAccKArgsLocal ::
    forall sig g f ts ks env acc.
    KArgs sig g ts ks env ->
    tConSpineAcc (applyTyArgs f ts) acc :~: tConSpineAcc f (appendTys ts acc)
tConSpineAccKArgsLocal KArgsNil = Refl
tConSpineAccKArgsLocal (KArgsCons (_ :: HasKind sig g t kt) rest) =
    tConSpineAccKArgsLocal @_ @_ @(TApp f t) @_ @_ @_ @acc rest

appendTysNilKArgsLocal ::
    forall sig g ts ks env.
    KArgs sig g ts ks env ->
    appendTys ts [] :~: ts
appendTysNilKArgsLocal KArgsNil = Refl
appendTysNilKArgsLocal (KArgsCons _ rest) = case appendTysNilKArgsLocal rest of Refl -> Refl

tConAppHeadEqKArgs ::
    forall sig g d2 decl ts2 ks2 env2.
    foreach (d1 :: Nat) (ts1 :: List Ty) ->
    Lookup sig d2 decl ->
    KArgs sig g ts2 ks2 env2 ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    d1 :~: d2
tConAppHeadEqKArgs d1 ts1 _ ka2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineAccKArgsLocal @_ @_ @(TCon d2) @_ @_ @_ @[] ka2 of
        Refl -> case appendTysNilKArgsLocal ka2 of
            Refl -> case eq of
                Refl -> Refl

pureSlotsReady :: PureSlots ord es -> FieldsReady RLit ord es
pureSlotsReady PSEnd = ReadyEnd
pureSlotsReady (PSErased t rest) = ReadyErased t (pureSlotsReady rest)
pureSlotsReady (PSTm _ rest) = ReadyLazy LazyTm (pureSlotsReady rest)

irrelSubstAltsLocal ::
    forall sig g q cs ts r.
    foreach (c :: Nat) (s :: RTerm) (alts :: List Expr) ->
    AtIrrel g c ->
    AltsOk sig g q alts cs ts r ->
    substRTerms c s (eraseTerms alts) :~: substRTerms c RAbsurd (eraseTerms alts)
irrelSubstAltsLocal _ _ [] _ AltsNil = Refl
irrelSubstAltsLocal c s (a : as) ai (AltsCons _ da rest) =
    case irrelSubst c s a ai da of
        Refl -> case irrelSubstAltsLocal c s as ai rest of Refl -> Refl

eraseObservedArmsLocal ::
    forall sig g q k a cs ts r.
    foreach (w :: Ty) (suspended :: Expr) (arms :: List Expr) ->
    AltsOk sig (ETerm a : EType k : g) q arms cs ts r ->
    eraseTerms (substEs Zero (termRepl suspended) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
        :~: substRTerms Zero (eraseTerm suspended) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))
eraseObservedArmsLocal _ _ [] AltsNil = Refl
eraseObservedArmsLocal w s (e : es) (AltsCons _ d ds) = case eraseOpenPack w s e d of
    RSLet -> case eraseObservedArmsLocal w s es ds of Refl -> Refl

lookupDeclConCount ::
    foreach (sig :: Sig) (d :: Nat) ->
    LookupAlg sig d ks cs ->
    conCount sig (Succ d) :~: conListLen cs
lookupDeclConCount [] _ (LookupAlg hit _) = case hit of {}
lookupDeclConCount (MkDecl _ _ : _) Zero (LookupAlg LHere AlgInd) = Refl
lookupDeclConCount (MkCoDecl _ _ : _) Zero (LookupAlg LHere AlgCo) = Refl
lookupDeclConCount (MkNewDecl _ _ : _) Zero (LookupAlg LHere alg) = case alg of {}
lookupDeclConCount (MkFamilyDecl _ _ _ : _) Zero (LookupAlg LHere alg) = case alg of {}
lookupDeclConCount (_ : ds) (Succ d) (LookupAlg (LThere hit) alg) = lookupDeclConCount ds d (LookupAlg hit alg)

altsOkLen ::
    foreach (alts :: List Expr) (cs :: List Con) ->
    AltsOk sig g q alts cs ts r ->
    Len (eraseTerms alts) (conListLen cs)
altsOkLen [] [] AltsNil = LenNil
altsOkLen (_ : alts) (MkCon _ : cs) (AltsCons _ _ rest) = LenCons (altsOkLen alts cs rest)

altsROkLen ::
    foreach (alts :: List Expr) (cs :: List Con) ->
    AltsROk sig g q alts cs ts ix d j r ->
    Len (eraseTerms alts) (conListLen cs)
altsROkLen [] [] AltsRNil = LenNil
altsROkLen (_ : alts) (MkCon _ : cs) (AltsRCons _ _ _ rest) = LenCons (altsROkLen alts cs rest)

-- | Lift a single typed 'Step' on a pure expression into an optional 'AritySafeStep'.
typedStepToAritySafe ::
    forall g a e'.
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig g e a ->
    PureRTerm (eraseTerm e) ->
    Step sig g e e' ->
    OptStep (AritySafeStep sig) (eraseTerm e) (eraseTerm e')
typedStepToAritySafe sig e d pe st = case st of
    SConField _ -> case er of
        OptZero -> OptZero
        OptOne (RSConField fstep) -> case pe of
            PRTCon pslots -> pureSlotsNoFieldStep pslots fstep
    SAppL st' -> case e of
        EApp f _ -> case pe of
            PRTApp pf _ -> case d of
                TyApp df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASAppL s)
                TyAppR df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASAppL s)
    STAppL st' -> case e of
        ETApp e0 _ -> case pe of
            PRTUnbox pe0 -> case d of
                TyTApp de0 _ -> case typedStepToAritySafe sig e0 de0 pe0 st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASUnboxCong s)
    SCoAppL st' -> case e of
        ECoApp f _ -> case pe of
            PRTCoApp pf -> case d of
                TyCoApp df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong s)
    SCoAppLR st' -> case e of
        ECoAppR f _ -> case pe of
            PRTCoApp pf -> case d of
                TyCoAppR df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong s)
    SCastCong _ st' -> case e of
        ECast e0 _ -> case d of
            TyCast de0 _ _ -> typedStepToAritySafe sig e0 de0 pe st'
            TyCastPrim de0 _ -> typedStepToAritySafe sig e0 de0 pe st'
    SCastRCong _ st' -> case e of
        ECastR e0 _ -> case d of
            TyCastR de0 _ _ -> typedStepToAritySafe sig e0 de0 pe st'
            TyCastRPrim de0 _ -> typedStepToAritySafe sig e0 de0 pe st'
    SSubMultCong _ st' -> case e of
        ESubMult e0 _ -> case d of
            TySubMult de0 _ -> typedStepToAritySafe sig e0 de0 pe st'
    SPackCong st' -> case e of
        EPack _ _ payload -> case d of
            TyPack _ _ dp -> typedStepToAritySafe sig payload dp pe st'
    SSuspendScrut st' -> case e of
        EPrivateField _ _ cur -> case d of
            TyPrivateField _ _ _ dq _ -> typedStepToAritySafe sig cur dq pe st'
    SObservedFieldScrut st' -> case e of
        EObservedField _ cur _ -> case d of
            TyObservedField _ dq _ _ -> typedStepToAritySafe sig cur dq pe st'
    SObservedScrut st' -> case e of
        EObservedCase _ _ cur _ _ -> case pe of
            PRTCase pcur _ -> case d of
                TyObservedCase _ _ _ _ dq _ _ _ _ _ -> case typedStepToAritySafe sig cur dq pcur st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SNestedScrut st' -> case e of
        EUnpackNested _ pkg _ _ -> case pe of
            PRTCase ppkg _ -> case d of
                TyUnpackNested _ _ _ dp _ _ _ _ -> case typedStepToAritySafe sig pkg dp ppkg st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SOpenCaseScrut st' -> case e of
        EUnpackCase _ pkg _ _ -> case pe of
            PRTCase ppkg _ -> case d of
                TyUnpackCase _ _ _ dp _ _ _ _ -> case typedStepToAritySafe sig pkg dp ppkg st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SCaseMatchScrut st' -> case e of
        ECaseMatch e0 _ _ _ -> case pe of
            PRTCase pe0 _ -> case d of
                TyCaseMatch de0 _ _ _ -> case typedStepToAritySafe sig e0 de0 pe0 st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SCaseMatchM -> OptOne (ASCase LHere (LenCons (LenCons LenNil)))
    SCaseMatchCastM -> OptOne (ASCase LHere (LenCons (LenCons LenNil)))
    SCaseMatchU -> OptOne (ASCase (LThere LHere) (LenCons (LenCons LenNil)))
    SCaseMatchCastU -> OptOne (ASCase (LThere LHere) (LenCons (LenCons LenNil)))
    SCaseLitScrut _ -> case pe of {}
    SLitCase -> case pe of {}
    SLitCaseCast _ -> case pe of {}
    SCaseScrut st' -> case e of
        ECase _ e0 _ _ -> case pe of
            PRTCase pe0 _ -> case d of
                TyCase _ de0 _ _ _ _ -> case typedStepToAritySafe sig e0 de0 pe0 st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseScrut s)
    SCase _ _ -> case er of
        OptZero -> OptZero
        OptOne rs -> case e of
            ECase _ scrut _ alts -> case scrut of
                ECon d1 _ ts1 _ _ _ _ -> case pe of
                    PRTCase (PRTCon pslots) _ -> case d of
                        TyCase _ (TyCon ld1@(LookupAlg ld1' alg1) _ _ _) ld2@(LookupAlg ld2' _) ka2 _ altsOk ->
                            case tConAppHeadEqKArgs d1 ts1 ld2' ka2 Refl of
                                Refl -> case lookupAlgUnique ld1 ld2 of
                                    AlgEq Refl Refl -> case alg1 of
                                        AlgInd -> case lookupVal sig ld1' of
                                            Is (MkDecl _ cs1) -> case lookupDeclConCount sig d1 ld1 of
                                                Refl -> case rs of
                                                    RSCase _ hit -> OptOne (ASCase hit (altsOkLen alts cs1 altsOk))
                                                    RSCaseScrut stBad -> case rValueNoStep (RVCon (pureSlotsReady pslots)) stBad of {}
                                        AlgCo -> case lookupVal sig ld1' of
                                            Is (MkCoDecl _ cs1) -> case lookupDeclConCount sig d1 ld1 of
                                                Refl -> case rs of
                                                    RSCase _ hit -> OptOne (ASCase hit (altsOkLen alts cs1 altsOk))
                                                    RSCaseScrut stBad -> case rValueNoStep (RVCon (pureSlotsReady pslots)) stBad of {}
    SCaseRScrut st' -> case e of
        ECaseR _ _ e0 _ _ _ -> case pe of
            PRTCaseR pe0 _ -> case d of
                TyCaseR _ de0 _ _ _ _ _ _ -> case typedStepToAritySafe sig e0 de0 pe0 st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCaseRScrut s)
    SCaseR _ _ -> case er of
        OptOne rs -> case e of
            ECaseR _ _ scrut _ _ alts -> case scrut of
                ECon d1 _ ts1 _ _ _ _ -> case pe of
                    PRTCaseR _ _ -> case d of
                        TyCaseR _ (TyCon ld1@(LookupAlg ld1' alg1) _ _ _) _ _ ld2@(LookupAlg ld2' _) ka2 _ altsROk ->
                            case tConAppHeadEqKArgs d1 ts1 ld2' ka2 Refl of
                                Refl -> case lookupAlgUnique ld1 ld2 of
                                    AlgEq Refl Refl -> case alg1 of
                                        AlgInd -> case lookupVal sig ld1' of
                                            Is (MkDecl _ cs1) -> case lookupDeclConCount sig d1 ld1 of
                                                Refl -> case rs of
                                                    RSCaseR _ hit -> OptOne (ASCaseR hit (altsROkLen alts cs1 altsROk))
                                        AlgCo -> case lookupVal sig ld1' of
                                            Is (MkCoDecl _ cs1) -> case lookupDeclConCount sig d1 ld1 of
                                                Refl -> case rs of
                                                    RSCaseR _ hit -> OptOne (ASCaseR hit (altsROkLen alts cs1 altsROk))
    SBeta -> case er of
        OptZero -> OptZero
        OptOne RSBeta -> OptOne ASBeta
        OptOne (RSAppL stBad) -> case rValueNoStep RVLam stBad of {}
    SBetaR -> case er of
        OptZero -> OptZero
        OptOne RSBeta -> OptOne ASBeta
        OptOne (RSAppL stBad) -> case rValueNoStep RVLam stBad of {}
    STBeta -> case er of
        OptZero -> OptZero
        OptOne RSUnbox -> OptOne ASUnbox
        OptOne (RSUnboxCong stBad) -> case rValueNoStep RVBox stBad of {}
    SCoBeta -> case er of
        OptZero -> OptZero
        OptOne RSCoBeta -> OptOne ASCoBeta
        OptOne (RSCoAppCong stBad) -> case rValueNoStep RVCoLam stBad of {}
    SCoBetaR -> case er of
        OptZero -> OptZero
        OptOne RSCoBeta -> OptOne ASCoBeta
        OptOne (RSCoAppCong stBad) -> case rValueNoStep RVCoLam stBad of {}
    SSizeOrdBeta -> case er of
        OptZero -> OptZero
        OptOne RSCoBeta -> OptOne ASCoBeta
        OptOne (RSCoAppCong stBad) -> case rValueNoStep RVCoLam stBad of {}
    SSizeSubBeta -> case er of
        OptZero -> OptZero
        OptOne RSCoBeta -> OptOne ASCoBeta
        OptOne (RSCoAppCong stBad) -> case rValueNoStep RVCoLam stBad of {}
    SSizeOrdAppL st' -> case e of
        ESizeOrdApp f _ -> case pe of
            PRTCoApp pf -> case d of
                TySizeOrdApp df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong s)
    SSizeSubAppL st' -> case e of
        ESizeSubApp f _ -> case pe of
            PRTCoApp pf -> case d of
                TySizeSubApp df _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong s)
    SForceCong st' -> case e of
        EForce _ _ f -> case pe of
            PRTCoApp (PRTUnbox (PRTUnbox pf)) -> case d of
                TyForce df _ _ -> case typedStepToAritySafe sig f df pf st' of
                    OptZero -> OptZero
                    OptOne s -> OptOne (ASCoAppCong (ASUnboxCong (ASUnboxCong s)))
    SForceBeta -> case e of
        EForce _ _ (EDelay _ _ _ body) -> case substShiftRTerm Zero RAbsurd (eraseTerm body) of
            Refl -> OptOne (ASCoAppCong (ASUnboxCong ASUnbox))
    SForceSubDelay _ -> OptZero
    SPushRAppCS _ -> OptZero
    SCoerceSizeRefl -> OptZero
    SCoerceSizeTrans -> OptZero
    SCoerceSizeCast -> OptZero
    SCoerceSizeAppFun _ -> OptZero
    SCoerceSizeCong _ st' -> case e of
        ECoerceSize e0 _ -> case d of
            TyCoerceSize de0 _ -> typedStepToAritySafe sig e0 de0 pe st'
    SCastSize0 -> OptZero
    SCastSizeUp -> OptZero
    SCastSizeMax -> OptZero
    SCastSizeFin -> OptZero
    SCastSizeInfty -> OptZero
    SCastDelay -> OptZero
    SCastCoerceSize _ _ -> OptZero
    SPushRSizeOrdAppLt _ -> OptZero
    SPushRSizeOrdAppLe _ -> OptZero
    SPushRSizeSubApp _ -> OptZero
    SPushRForce _ _ -> OptZero
    SLet -> case er of
        OptZero -> OptZero
        OptOne RSLet -> OptOne ASLet
    SFix -> case er of
        OptZero -> OptZero
        OptOne RSFix -> OptOne ASFix
    SUnpack _ -> case er of
        OptZero -> OptZero
        OptOne RSLet -> OptOne ASLet
    SUnpackPack -> case er of
        OptZero -> OptZero
        OptOne RSLet -> OptOne ASLet
    SCastLam _ -> OptZero
    SCastMatch -> OptZero
    SCastMultOne -> OptZero
    SCastMultMany -> OptZero
    SCastMultMul -> OptZero
    SCastLit -> OptZero
    SCastPack _ -> OptZero
    SCastSubMult _ _ -> OptZero
    SCastCon _ _ _ -> OptZero
    SCastTrans -> OptZero
    SCastNomR -> OptZero
    SCastRNom -> OptZero
    SCastRTrans -> OptZero
    SSubMultRefl -> OptZero
    SSubMultTrans -> OptZero
    SSubMultAppOne _ -> OptZero
    SSubMultAppArr _ -> OptZero
    SSubMultTApp _ -> OptZero
    SSubMultAppPi _ -> OptZero
    SPushRApp -> OptZero
    SPushRAppR -> OptZero
    SPushRAppSM _ _ -> OptZero
    SPushRTApp _ -> OptZero
    SPushRTAppK _ -> OptZero
    SPushRTAppArr _ _ -> OptZero
    SPushRTAppSM _ _ -> OptZero
    SPushRTAppKSM _ _ -> OptZero
    SPushRTAppArrSM _ _ _ -> OptZero
    SPushRCoApp -> OptZero
    SPushRCoAppR -> OptZero
    SObservedFieldPack _ -> OptZero
    SObservedFieldCast _ _ -> OptZero
    SSuspendPack _ _ -> OptZero
    SSuspendCast _ _ _ -> OptZero
    SPush _ _ _ _ _ -> case pe of
        PRTCon pslots -> case er of
            OptZero -> OptZero
            OptOne rsBad -> case rValueNoStep (RVCon (pureSlotsReady pslots)) rsBad of {}
    SPushRCon _ _ _ -> case pe of
        PRTCon pslots -> case er of
            OptZero -> OptZero
            OptOne rsBad -> case rValueNoStep (RVCon (pureSlotsReady pslots)) rsBad of {}
    SObservedPack _ -> case e of
        EObservedCase schema orig cur _ arms -> case cur of
            EPack _ w _ -> case d of
                TyObservedCase _ _ _ _ _ _ _ _ _ da -> case eraseObservedArmsLocal w (EObservedField schema orig cur) arms da of
                    Refl -> OptZero
    SObservedCast _ _ -> case e of
        EObservedCase schema orig cur _ arms -> case schema of
            TExists _ k2 b2 -> case cur of
                ECastR pk gamma -> case pk of
                    EPack ty1 w field -> case ty1 of
                        TExists f k1 b1 -> case d of
                            TyObservedCase _ _ _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 b2 w field gamma of
                                Is2 w2 _ -> case eraseObservedArmsLocal w2 (EObservedField schema orig cur) arms da of
                                    Refl -> OptZero
    SNestedPack _ -> case e of
        EUnpackNested _ cur _ arms -> case cur of
            EPack _ w _ -> case d of
                TyUnpackNested _ _ _ _ _ _ _ da ->
                    let rep = shiftRepl Zero (typeRepl w)
                     in case eraseSubstEs (Succ Zero) rep arms of
                            Refl -> case irrelSubstAltsLocal (Succ Zero) (eraseTerm (replE rep)) arms (AtIrrelType (EThere EHere)) da of
                                Refl -> OptZero
    SNestedCast _ _ -> case e of
        EUnpackNested ty2 cur _ arms -> case ty2 of
            TExists _ k2 inner -> case cur of
                ECastR pk co -> case pk of
                    EPack ty1 w field -> case ty1 of
                        TExists f k1 b1 -> case d of
                            TyUnpackNested _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 inner w field co of
                                Is2 w2 _ ->
                                    let rep = shiftRepl Zero (typeRepl w2)
                                     in case eraseSubstEs (Succ Zero) rep arms of
                                            Refl -> case irrelSubstAltsLocal (Succ Zero) (eraseTerm (replE rep)) arms (AtIrrelType (EThere EHere)) da of
                                                Refl -> OptZero
    SOpenCasePack _ -> case e of
        EUnpackCase _ cur _ arms -> case cur of
            EPack _ w _ -> case d of
                TyUnpackCase _ _ _ _ _ _ _ da -> case eraseSubstEs Zero (typeRepl w) arms of
                    Refl -> case irrelSubstAltsLocal Zero (eraseTerm (unreflect w)) arms (AtIrrelType EHere) da of
                        Refl -> OptZero
    SOpenCaseCast _ _ -> case e of
        EUnpackCase ty2 cur _ arms -> case ty2 of
            TExists _ k2 b2 -> case cur of
                ECastR pk co -> case pk of
                    EPack ty1 w payload -> case ty1 of
                        TExists f k1 b1 -> case d of
                            TyUnpackCase _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 b2 w payload co of
                                Is2 w2 _ -> case eraseSubstEs Zero (typeRepl w2) arms of
                                    Refl -> case irrelSubstAltsLocal Zero (eraseTerm (unreflect w2)) arms (AtIrrelType EHere) da of
                                        Refl -> OptZero
  where
    er = eraseStep sig e d st

-- | Multi-step lifting of typed 'StepsTo' on a pure expression into 'Star (AritySafeStep sig)'.
typedStepsToAritySafe ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (e' :: Expr) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig [] e e' ->
    Star (AritySafeStep sig) (eraseTerm e) (eraseTerm e')
typedStepsToAritySafe _ _ _ _ _ _ StarRefl = StarRefl
typedStepsToAritySafe sig ws e e' d pe (StarStep st rest) = case stepTarget sig [] e st of
    Is e1 ->
        let d1 = preserve sig ws e d st
         in case typedStepToAritySafe sig e d pe st of
                OptZero -> typedStepsToAritySafe sig ws e1 e' d1 pe rest
                OptOne as -> StarStep as (typedStepsToAritySafe sig ws e1 e' d1 (aritySafeStepPure (eraseTerm e) pe as) rest)

-- | End-to-end Stage 1 simulation: typed 'StepsTo' on a pure closed expression simulates in 'LamStepsTo'.
typedStepsToLam ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (e' :: Expr) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig [] e e' ->
    LamStepsTo (rtermToLam sig (eraseTerm e)) (rtermToLam sig (eraseTerm e'))
typedStepsToLam sig ws e e' d pe steps =
    scottSteps sig (eraseTerm e) (eraseTerm e') pe (typedStepsToAritySafe sig ws e e' d pe steps)

--------------------------------------------------------------------------------
-- Part 6: Observable Scott constructor probing
--------------------------------------------------------------------------------

-- | Length of @probeListL k n@ is @n@.
probeListLLen :: foreach (k :: Nat) (n :: Nat) -> Len (probeListL k n) n
probeListLLen _ Zero = LenNil
probeListLLen k (Succ n) = LenCons (probeListLLen (Succ k) n)

-- | Index @i < n@ of @probeListL k n@ is @LProbe (plus k i)@.
probeListLLookup ::
    foreach (k :: Nat) (n :: Nat) (i :: Nat) ->
    LTNat i n ->
    Lookup (probeListL k n) i (LProbe (plus k i))
probeListLLookup _ Zero _ lt = case lt of {}
probeListLLookup k (Succ _) Zero _ = case plusZero k of Refl -> LHere
probeListLLookup k (Succ n) (Succ i) (LESucc lt) =
    case plusSucc k i of
        Refl -> LThere (probeListLLookup (Succ k) n i lt)

-- | Probing a Scott constructor with @n@ probes exposes @LProbe i@ applied to its lowered fields.
scottConArgsProbe ::
    foreach (n' :: Nat) (i :: Nat) (args :: List LTerm) ->
    LTNat i (Succ n') ->
    LamStepsTo (appProbesL (scottCon (Succ n') i args) (Succ n')) (appList (LProbe i) args)
scottConArgsProbe n' i args lt =
    scottCaseSim
        (Succ n')
        i
        args
        (probeListL Zero (Succ n'))
        (LProbe i)
        (probeListLLen Zero (Succ n'))
        (probeListLLookup Zero (Succ n') i lt)

-- | Probing a nullary Scott constructor with @n@ probes reduces directly to @LProbe i@.
scottConProbe ::
    foreach (n' :: Nat) (i :: Nat) ->
    LTNat i (Succ n') ->
    LamStepsTo (appProbesL (scottCon (Succ n') i []) (Succ n')) (LProbe i)
scottConProbe n' i lt = scottConArgsProbe n' i [] lt
