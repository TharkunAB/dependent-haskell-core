{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Graded weakening, substitution (GraD Lemma 3.6), and call-by-name usage
preservation across all rules of "DHCore.Dep.Step".

See Note [Graded substitution and usage preservation].
-}
module DHCore.Dep.Linear.Preserve (
    -- * Context recovery and algebra helpers
    sameLenL,
    sameLenR,
    lookupInsertAt,
    ThickLookup (..),
    thickLookup,
    insertAtBF,
    removeAtZeroCtx,
    usageAtZeroCtx,
    uScaleZeroEq,
    uScaleUZeroREq,
    scaleZeroCtx,
    scaleUZeroCtx,
    scaleUOneCtx,
    scaleUZeroRCtx,
    removeAtAddCtx,
    usageAtAddCtx,
    removeAtSupCtx,
    removeAtScaleCtx,
    usageAtScaleCtx,
    removeAtScaleUCtx,
    usageAtScaleUCtx,
    subCtxRemoveAt,
    subUsageAt,
    combineSubstAdd,
    combineSubstScale,
    combineSubstScaleU,
    combineSubstSup,
    combineSubstBinder,
    addCtxRearrange3,
    subUsageScaleAddDistRevBF,
    subCtxScaleAddDistRev,

    -- * Weakening
    usageShift,
    fieldsUsageShift,
    altsUsageShift,
    altsRUsageShift,
    litAltsUsageShift,

    -- * Graded substitution
    UsageSubstResult (..),
    FieldsSubstResult (..),
    AltsSubstResult (..),
    AltsRSubstResult (..),
    LitAltsSubstResult (..),
    usageSubstIrrel,
    altsUsageSubstIrrel,
    usageSubstTerm,
    altsUsageSubstTerm,

    -- * Call-by-name usage preservation
    UsageStepResult (..),
    usageStep,
    usageSteps,
) where

import DHCore.Dep.Ends (
    applyEvidence (..),
    applyOrd (..),
    conPushTy (..),
    kpushEs (..),
    kpushKos (..),
    kpushNextEq (..),
    kpushParams (..),
    kpushXs (..),
    pushEsOrdR (..),
    pushKosOrdR (..),
    pushXsOrdR (..),
 )
import DHCore.Dep.Fresh (freshShiftedRepl)
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Usage
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (
    AlgDecl (..),
    Con (..),
    Decl (..),
    Is (..),
    LE (..),
    Lookup (..),
    LookupAlg (..),
    Sig,
    Slot (..),
    lookupUnique,
    lookupVal,
    slotOrder (..),
 )
import DHCore.Dep.Step (stepTarget)
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldStep (..), LazySlot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    adjustPackWitness (..),
    coerRepl (..),
    openPackArms (..),
    openPackBody (..),
    reflect (..),
    repRepl (..),
    replE (..),
    shiftE (..),
    shiftEs (..),
    shiftRArgs (..),
    shiftRepl (..),
    shiftTys (..),
    substE (..),
    substEs (..),
    substParams (..),
    substRArgs (..),
    substTys (..),
    termRepl (..),
    typeRepl (..),
 )
import DHCore.Dep.Typing (Entry, PrimFieldReduction (..), Step (..), StepsTo)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Graded substitution and usage preservation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module proves the core metatheory of GraD (Choudhury et al., POPL 2021,
§3.2) directly for the full "DHCore.Dep.Syntax" expression language and
"DHCore.Dep.Typing.Step":

  1. 'usageShift': inserting any entry at cutoff @c@ inserts 'UZero' at @c@.
  2. 'usageSubstIrrel': substituting any 'Repl' at an 'LEIrrel' binder (type
     or coercion variable, as in 'STBeta', 'SCoBeta', 'SCoBetaR', and
     existential witness opening) drops the irrelevant entry with 'SubCtx'
     bounded by @removeAt c deltaE@.
  3. 'usageSubstTerm': substituting a runtime replacement @s@ with
     @UsageOk lsig (removeAt c env) (replE s) b deltaV@ at an 'LETerm' binder
     produces @UsageOk@ bounded by @combineSubstCtx c deltaE deltaV =
     removeAt c deltaE + usageAt c deltaE · deltaV@ (GraD Lemma 3.6).
  4. 'usageStep' / 'usageSteps': every single-step and multi-step call-by-name
     reduction in "DHCore.Dep.Step" preserves 'UsageOk' monotonically
     (@SubCtx delta' delta@), including nominal/representational cast pushes
     ('SPush', 'SPushRCon', 'SPushRApp*'), fixpoint unfolding ('SFix'),
     lazy existential opening ('SUnpack', 'SObservedPack', 'SOpenCasePack',
     'SNestedPack'), and @CORE.md@ §3.2 'ELet' elimination ('SLet').
-}

-- ---------------------------------------------------------------------------
-- Helper lemmas for SameLen, Lookup, insertAt, removeAt, and combineSubstCtx
-- ---------------------------------------------------------------------------

-- | Recover the left list from a 'SameLen' witness.
sameLenL :: SameLen xs ys -> Is xs
sameLenL SameLenNil = Is []
sameLenL (SameLenCons x _ r) = case sameLenL r of Is xs -> Is (x : xs)

-- | Recover the right list from a 'SameLen' witness.
sameLenR :: SameLen xs ys -> Is ys
sameLenR SameLenNil = Is []
sameLenR (SameLenCons _ y r) = case sameLenR r of Is ys -> Is (y : ys)

-- | Shifting a lookup index across an inserted binder.
lookupInsertAt ::
    forall a (env :: List a) (x :: Nat) (v :: a).
    foreach (c :: Nat) (ent :: a) ->
    Lookup env x v ->
    Lookup (insertAt c ent env) (shiftVar c x) v
lookupInsertAt c ent l = case c of
    Zero -> LThere l
    Succ c' -> case l of
        LHere -> LHere
        LThere l' -> LThere (lookupInsertAt c' ent l')

-- | Case split when removing binder @c@ from @Lookup env x v@.
data ThickLookup (env :: List a) (c :: Nat) (x :: Nat) (v :: a) where
    TLHit ::
        thick c x :~: Nothing ->
        Lookup env c v ->
        removeAt c (singleCtx env x) :~: zeroCtx (removeAt c env) ->
        usageAt c (singleCtx env x) :~: UMult MOne ->
        ThickLookup env c x v
    TLMiss ::
        foreach (y :: Nat) ->
        thick c x :~: Just y ->
        Lookup (removeAt c env) y v ->
        removeAt c (singleCtx env x) :~: singleCtx (removeAt c env) y ->
        usageAt c (singleCtx env x) :~: UZero ->
        ThickLookup env c x v

-- | Helper: @removeAt c (zeroCtx xs) == zeroCtx (removeAt c xs)@.
removeAtZeroCtx :: forall a. foreach (c :: Nat) (xs :: List a) -> removeAt c (zeroCtx xs) :~: zeroCtx (removeAt c xs)
removeAtZeroCtx _ [] = Refl
removeAtZeroCtx Zero (_ : _) = Refl
removeAtZeroCtx (Succ c) (_ : xs) = case removeAtZeroCtx c xs of Refl -> Refl

-- | Helper: @usageAt c (zeroCtx xs) == UZero@.
usageAtZeroCtx :: forall a. foreach (c :: Nat) (xs :: List a) -> usageAt c (zeroCtx xs) :~: UZero
usageAtZeroCtx _ [] = Refl
usageAtZeroCtx Zero (_ : _) = Refl
usageAtZeroCtx (Succ c) (_ : xs) = usageAtZeroCtx c xs

-- | Classify a variable lookup @Lookup env x v@ relative to removed index @c@.
thickLookup ::
    forall a v.
    foreach (env :: List a) (c :: Nat) (x :: Nat) ->
    Lookup env x v ->
    ThickLookup env c x v
thickLookup env c x l = case env of
    [] -> case l of {}
    _ : xs -> case c of
        Zero -> case l of
            LHere -> TLHit Refl LHere Refl Refl
            LThere l' -> case x of
                Succ y -> TLMiss y Refl l' Refl Refl
        Succ c' -> case l of
            LHere -> case removeAtZeroCtx c' xs of
                Refl -> case usageAtZeroCtx c' xs of
                    Refl -> TLMiss Zero Refl LHere Refl Refl
            LThere l' -> case x of
                Succ x' -> case thickLookup xs c' x' l' of
                    TLHit eq lc eqRem eqAt -> case eq of
                        Refl -> case eqRem of
                            Refl -> case eqAt of
                                Refl -> TLHit Refl (LThere lc) Refl Refl
                    TLMiss y eq ly eqRem eqAt -> case eq of
                        Refl -> case eqRem of
                            Refl -> case eqAt of
                                Refl -> TLMiss (Succ y) Refl (LThere ly) Refl Refl

-- | Helper: @appendDef@ commutes with @shiftEs@.
shiftAppendDef :: foreach (c :: Nat) (arms :: List Expr) (def :: Expr) -> shiftEs c (appendDef arms def) :~: appendDef (shiftEs c arms) (shiftE c def)
shiftAppendDef _ [] _ = Refl
shiftAppendDef c (_ : arms) def = case shiftAppendDef c arms def of Refl -> Refl

-- | Helper: @appendDef@ commutes with @substEs@.
substAppendDef :: foreach (c :: Nat) (s :: Repl) (arms :: List Expr) (def :: Expr) -> substEs c s (appendDef arms def) :~: appendDef (substEs c s arms) (substE c s def)
substAppendDef _ _ [] _ = Refl
substAppendDef c s (_ : arms) def = case substAppendDef c s arms def of Refl -> Refl

-- | Helper: @uScale p UZero == UZero@.
uScaleZeroEq :: foreach (p :: Mult) -> uScale p UZero :~: UZero
uScaleZeroEq MOne = Refl
uScaleZeroEq MMany = Refl
uScaleZeroEq (MVar _) = Refl
uScaleZeroEq (MMul _ _) = Refl

-- | Helper: @uScaleU s UZero == UZero@ for 'BotFree' @s@.
uScaleUZeroREq :: foreach (s :: Usage) -> BotFree s -> uScaleU s UZero :~: UZero
uScaleUZeroREq UZero BFZero = Refl
uScaleUZeroREq (UMult p) (BFMult _) = uScaleZeroEq p

-- | Helper: @scaleCtx p (zeroCtx env) == zeroCtx env@.
scaleZeroCtx :: forall a. foreach (p :: Mult) (env :: List a) -> scaleCtx p (zeroCtx env) :~: zeroCtx env
scaleZeroCtx _ [] = Refl
scaleZeroCtx p (_ : xs) = case uScaleZeroEq p of
    Refl -> case scaleZeroCtx p xs of Refl -> Refl

-- | Helper: @scaleUCtx UZero d == zeroCtx env@.
scaleUZeroCtx :: SameLen env d -> scaleUCtx UZero d :~: zeroCtx env
scaleUZeroCtx SameLenNil = Refl
scaleUZeroCtx (SameLenCons _ _ r) = case scaleUZeroCtx r of Refl -> Refl

-- | Helper: @scaleUCtx (UMult MOne) d == d@.
scaleUOneCtx :: foreach (d :: UsageCtx) -> scaleUCtx (UMult MOne) d :~: d
scaleUOneCtx [] = Refl
scaleUOneCtx (_ : ds) = case scaleUOneCtx ds of Refl -> Refl

-- | Helper: @scaleUCtx s (zeroCtx env) == zeroCtx env@ for 'BotFree' @s@.
scaleUZeroRCtx :: forall a. foreach (s :: Usage) (env :: List a) -> BotFree s -> scaleUCtx s (zeroCtx env) :~: zeroCtx env
scaleUZeroRCtx _ [] _ = Refl
scaleUZeroRCtx s (_ : xs) bfs = case uScaleUZeroREq s bfs of
    Refl -> case scaleUZeroRCtx s xs bfs of Refl -> Refl

-- | Helper: @removeAt c (addCtx d1 d2) == addCtx (removeAt c d1) (removeAt c d2)@.
removeAtAddCtx :: foreach (c :: Nat) -> SameLen d1 d2 -> removeAt c (addCtx d1 d2) :~: addCtx (removeAt c d1) (removeAt c d2)
removeAtAddCtx _ SameLenNil = Refl
removeAtAddCtx Zero (SameLenCons _ _ _) = Refl
removeAtAddCtx (Succ c) (SameLenCons _ _ r) = case removeAtAddCtx c r of Refl -> Refl

-- | Helper: @usageAt c (addCtx d1 d2) == uAdd (usageAt c d1) (usageAt c d2)@.
usageAtAddCtx :: foreach (c :: Nat) -> SameLen d1 d2 -> usageAt c (addCtx d1 d2) :~: uAdd (usageAt c d1) (usageAt c d2)
usageAtAddCtx _ SameLenNil = Refl
usageAtAddCtx Zero (SameLenCons _ _ _) = Refl
usageAtAddCtx (Succ c) (SameLenCons _ _ r) = usageAtAddCtx c r

-- | Helper: @removeAt c (supCtx d1 d2) == supCtx (removeAt c d1) (removeAt c d2)@.
removeAtSupCtx :: foreach (c :: Nat) -> SameLen d1 d2 -> removeAt c (supCtx d1 d2) :~: supCtx (removeAt c d1) (removeAt c d2)
removeAtSupCtx _ SameLenNil = Refl
removeAtSupCtx Zero (SameLenCons _ _ _) = Refl
removeAtSupCtx (Succ c) (SameLenCons _ _ r) = case removeAtSupCtx c r of Refl -> Refl

-- | Helper: @removeAt c (scaleCtx p d) == scaleCtx p (removeAt c d)@.
removeAtScaleCtx :: foreach (c :: Nat) (p :: Mult) (d :: UsageCtx) -> removeAt c (scaleCtx p d) :~: scaleCtx p (removeAt c d)
removeAtScaleCtx _ _ [] = Refl
removeAtScaleCtx Zero _ (_ : _) = Refl
removeAtScaleCtx (Succ c) p (_ : ds) = case removeAtScaleCtx c p ds of Refl -> Refl

-- | Helper: @usageAt c (scaleCtx p d) == uScale p (usageAt c d)@.
usageAtScaleCtx :: foreach (c :: Nat) (p :: Mult) (d :: UsageCtx) -> usageAt c (scaleCtx p d) :~: uScale p (usageAt c d)
usageAtScaleCtx _ p [] = case uScaleZeroEq p of Refl -> Refl
usageAtScaleCtx Zero _ (_ : _) = Refl
usageAtScaleCtx (Succ c) p (_ : ds) = usageAtScaleCtx c p ds

-- | Helper: @removeAt c (scaleUCtx s d) == scaleUCtx s (removeAt c d)@.
removeAtScaleUCtx :: foreach (c :: Nat) (s :: Usage) (d :: UsageCtx) -> removeAt c (scaleUCtx s d) :~: scaleUCtx s (removeAt c d)
removeAtScaleUCtx _ _ [] = Refl
removeAtScaleUCtx Zero _ (_ : _) = Refl
removeAtScaleUCtx (Succ c) s (_ : ds) = case removeAtScaleUCtx c s ds of Refl -> Refl

-- | Helper: @usageAt c (scaleUCtx s d) == uScaleU s (usageAt c d)@ for 'BotFree' @s@.
usageAtScaleUCtx :: foreach (c :: Nat) (s :: Usage) (d :: UsageCtx) -> BotFree s -> usageAt c (scaleUCtx s d) :~: uScaleU s (usageAt c d)
usageAtScaleUCtx _ s [] bfs = case uScaleUZeroREq s bfs of Refl -> Refl
usageAtScaleUCtx Zero _ (_ : _) _ = Refl
usageAtScaleUCtx (Succ c) s (_ : ds) bfs = usageAtScaleUCtx c s ds bfs

-- | 'removeAt' preserves 'SubCtx'.
subCtxRemoveAt :: foreach (c :: Nat) -> SubCtx d1 d2 -> SubCtx (removeAt c d1) (removeAt c d2)
subCtxRemoveAt _ SCNil = SCNil
subCtxRemoveAt Zero (SCCons _ _ _ r) = r
subCtxRemoveAt (Succ c) (SCCons u v d r) = SCCons u v d (subCtxRemoveAt c r)

-- | 'usageAt' preserves 'SubUsage'.
subUsageAt :: foreach (c :: Nat) -> SubCtx d1 d2 -> SubUsage (usageAt c d1) (usageAt c d2)
subUsageAt _ SCNil = SUZero
subUsageAt Zero (SCCons _ _ d _) = d
subUsageAt (Succ c) (SCCons _ _ _ r) = subUsageAt c r

-- | Monotonicity of 'combineSubstCtx' in its first context argument.
subCtxCombineL ::
    foreach (c :: Nat) (d1 :: UsageCtx) (d2 :: UsageCtx) (dv :: UsageCtx) ->
    BotFreeCtx d1 ->
    BotFreeCtx dv ->
    SubCtx d1 d2 ->
    SubCtx (combineSubstCtx c d1 dv) (combineSubstCtx c d2 dv)
subCtxCombineL c d1 d2 dv bfd1 bfdv sub =
    subCtxAdd
        (subCtxRemoveAt c sub)
        (subCtxScaleUBF (usageAt c d1) (usageAt c d2) (usageAtBF c bfd1) bfdv (subUsageAt c sub) (subCtxRefl dv))

-- | Four-way shuffle: @(a + b) + (c + d) == (a + c) + (b + d)@.
addCtxShuffle ::
    SameLen a b ->
    SameLen b c ->
    SameLen c d ->
    addCtx (addCtx a b) (addCtx c d) :~: addCtx (addCtx a c) (addCtx b d)
addCtxShuffle SameLenNil SameLenNil SameLenNil = Refl
addCtxShuffle (SameLenCons a b r1) (SameLenCons _ c r2) (SameLenCons _ d r3) =
    case addCtxShuffle r1 r2 r3 of
        Refl -> case uAddAssoc (uAdd a b) c d of
            Refl -> case uAddAssoc a b (uAdd c d) of
                Refl -> case uAddAssoc b c d of
                    Refl -> case uAddComm b c of
                        Refl -> case uAddAssoc c b d of
                            Refl -> case uAddAssoc a c (uAdd b d) of
                                Refl -> Refl

-- | Combine rule for 'addCtx': @combine c d1 dv + combine c d2 dv <= combine c (d1 + d2) dv@.
combineSubstAdd ::
    foreach (c :: Nat) (d1 :: UsageCtx) (d2 :: UsageCtx) (dv :: UsageCtx) ->
    SameLen d1 d2 ->
    SameLen (removeAt c d1) dv ->
    BotFreeCtx d1 ->
    BotFreeCtx d2 ->
    BotFreeCtx dv ->
    SubCtx (addCtx (combineSubstCtx c d1 dv) (combineSubstCtx c d2 dv)) (combineSubstCtx c (addCtx d1 d2) dv)
combineSubstAdd c d1 d2 dv l12 ldv bf1 bf2 bfv =
    let lRem12 = removeAtLen c l12
        lR1S1 = scaleUCtxLen (usageAt c d1) ldv
        lS1R2 = sameLenTrans (sameLenSym lR1S1) lRem12
        lR2S2 = scaleUCtxLen (usageAt c d2) (sameLenTrans (sameLenSym lRem12) ldv)
     in case addCtxShuffle lR1S1 lS1R2 lR2S2 of
            Refl -> case removeAtAddCtx c l12 of
                Refl -> case usageAtAddCtx c l12 of
                    Refl ->
                        subCtxAdd
                            (subCtxRefl (addCtx (removeAt c d1) (removeAt c d2)))
                            (subCtxScaleUAddDistLBF (usageAt c d1) (usageAt c d2) (usageAtBF c bf1) (usageAtBF c bf2) bfv)

-- | Combine rule for 'scaleCtx': @p · combine c d dv <= combine c (p · d) dv@.
combineSubstScale ::
    foreach (c :: Nat) (p :: Mult) (d :: UsageCtx) (dv :: UsageCtx) ->
    SameLen (removeAt c d) dv ->
    BotFreeCtx d ->
    BotFreeCtx dv ->
    SubCtx (scaleCtx p (combineSubstCtx c d dv)) (combineSubstCtx c (scaleCtx p d) dv)
combineSubstScale c p d dv ldv bfd bfv =
    let bfRem = removeAtBF c bfd
        bfSc = scaleUCtxBF (usageAt c d) (usageAtBF c bfd) bfv
        step1 = subCtxScaleAddDistBF p (scaleUCtxLen (usageAt c d) ldv) bfRem bfSc
        step2 =
            subCtxAdd
                (subCtxRefl (scaleCtx p (removeAt c d)))
                (subCtxScaleUScaleAssocBF (UMult p) (usageAt c d) (BFMult p) (usageAtBF c bfd) bfv)
     in case removeAtScaleCtx c p d of
            Refl -> case usageAtScaleCtx c p d of
                Refl -> case scaleUCtxMultEq p (scaleUCtx (usageAt c d) dv) of
                    Refl -> subCtxTrans step1 step2

-- | Combine rule for 'scaleUCtx': @s · combine c d dv <= combine c (s · d) dv@.
combineSubstScaleU ::
    foreach (c :: Nat) (s :: Usage) (d :: UsageCtx) (dv :: UsageCtx) ->
    BotFree s ->
    SameLen (removeAt c d) dv ->
    BotFreeCtx d ->
    BotFreeCtx dv ->
    SubCtx (scaleUCtx s (combineSubstCtx c d dv)) (combineSubstCtx c (scaleUCtx s d) dv)
combineSubstScaleU c s d dv bfs ldv bfd bfv =
    let bfRem = removeAtBF c bfd
        bfSc = scaleUCtxBF (usageAt c d) (usageAtBF c bfd) bfv
        step1 = subCtxScaleUAddDistRBF s bfs (scaleUCtxLen (usageAt c d) ldv) bfRem bfSc
        step2 =
            subCtxAdd
                (subCtxRefl (scaleUCtx s (removeAt c d)))
                (subCtxScaleUScaleAssocBF s (usageAt c d) bfs (usageAtBF c bfd) bfv)
     in case removeAtScaleUCtx c s d of
            Refl -> case usageAtScaleUCtx c s d bfs of
                Refl -> subCtxTrans step1 step2

-- | Combine rule for 'supCtx': @combine c d1 dv ⊔ combine c d2 dv <= combine c (d1 ⊔ d2) dv@.
combineSubstSup ::
    foreach (c :: Nat) (d1 :: UsageCtx) (d2 :: UsageCtx) (dv :: UsageCtx) ->
    SameLen d1 d2 ->
    BotFreeCtx d1 ->
    BotFreeCtx d2 ->
    BotFreeCtx dv ->
    SubCtx (supCtx (combineSubstCtx c d1 dv) (combineSubstCtx c d2 dv)) (combineSubstCtx c (supCtx d1 d2) dv)
combineSubstSup c d1 d2 dv l12 bf1 bf2 bfv =
    subCtxSupLub
        (subCtxCombineL c d1 (supCtx d1 d2) dv bf1 bfv (subCtxSupL l12))
        (subCtxCombineL c d2 (supCtx d1 d2) dv bf2 bfv (subCtxSupR l12))

-- | Combine rule under one binder when @dv@ is weakened by @UZero@.
combineSubstBinder ::
    foreach (c :: Nat) (u0 :: Usage) (d :: UsageCtx) (dv :: UsageCtx) ->
    BotFreeCtx d ->
    combineSubstCtx (Succ c) (u0 : d) (UZero : dv) :~: (u0 : combineSubstCtx c d dv)
combineSubstBinder c u0 d _ bfd = case uScaleUZeroREq (usageAt c d) (usageAtBF c bfd) of
    Refl -> case uAddZeroR u0 of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 1. Weakening (usageShift)
-- ---------------------------------------------------------------------------

-- | Weakening for 'FieldsUsageOk'.
fieldsUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    FieldsUsageOk lsig env ord xs kos fs es delta ->
    FieldsUsageOk lsig (insertAt c ent env) ord (shiftTys c xs) (shiftRArgs c kos) fs (shiftEs c es) (insertAt c UZero delta)
fieldsUsageShift c ent (FUsNil (Is env)) = case insertAtZeroCtx c ent env of
    Refl -> FUsNil (Is (insertAt c ent env))
fieldsUsageShift c ent (FUsTy dr) = FUsTy (fieldsUsageShift c ent dr)
fieldsUsageShift c ent (FUsTyK dr) = FUsTyK (fieldsUsageShift c ent dr)
fieldsUsageShift c ent (FUsTyArr dr) = FUsTyArr (fieldsUsageShift c ent dr)
fieldsUsageShift c ent (FUsCo dr) = FUsCo (fieldsUsageShift c ent dr)
fieldsUsageShift c ent (FUsTm (Is m) de dr) =
    let lde = usageOkLen de
        l = sameLenTrans (sameLenSym (scaleCtxLen m lde)) (fieldsUsageOkLen dr)
     in case sameLenR lde of
            Is deltaE -> case uScaleZeroEq m of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c m UZero deltaE of
                        Refl -> FUsTm (Is m) (usageShift c ent de) (fieldsUsageShift c ent dr)
fieldsUsageShift c ent (FUsPrim (Is m) de dr) =
    let lde = usageOkLen de
        l = sameLenTrans (sameLenSym (scaleCtxLen m lde)) (fieldsUsageOkLen dr)
     in case sameLenR lde of
            Is deltaE -> case uScaleZeroEq m of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c m UZero deltaE of
                        Refl -> FUsPrim (Is m) (usageShift c ent de) (fieldsUsageShift c ent dr)

-- | Weakening for 'AltsUsageOk'.
altsUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    AltsUsageOk lsig env q cs alts r delta ->
    AltsUsageOk lsig (insertAt c ent env) q cs (shiftEs c alts) r (insertAt c UZero delta)
altsUsageShift c ent (AUsEmpty bf l) =
    AUsEmpty (insertAtBF c UZero BFZero bf) (insertAtLen c ent UZero l)
altsUsageShift c ent (AUsOne d) = AUsOne (usageShift c ent d)
altsUsageShift c ent (AUsCons d dr) =
    let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsUsageOkLen dr)
     in case insertAtSupCtx c UZero UZero l of
            Refl -> AUsCons (usageShift c ent d) (altsUsageShift c ent dr)

-- | Weakening for 'AltsRUsageOk'.
altsRUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    AltsRUsageOk lsig env q cs alts r delta ->
    AltsRUsageOk lsig (insertAt c ent env) q cs (shiftEs c alts) r (insertAt c UZero delta)
altsRUsageShift c ent (ARUsEmpty bf l) =
    ARUsEmpty (insertAtBF c UZero BFZero bf) (insertAtLen c ent UZero l)
altsRUsageShift c ent (ARUsOne d) = ARUsOne (usageShift c ent d)
altsRUsageShift c ent (ARUsCons d dr) =
    let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsRUsageOkLen dr)
     in case insertAtSupCtx c UZero UZero l of
            Refl -> ARUsCons (usageShift c ent d) (altsRUsageShift c ent dr)

-- | Weakening for 'LitAltsUsageOk'.
litAltsUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    LitAltsUsageOk lsig env q arms r delta ->
    LitAltsUsageOk lsig (insertAt c ent env) q (shiftEs (Succ c) arms) r (insertAt c UZero delta)
litAltsUsageShift c ent (LUsNil d sub) = LUsNil (usageShift (Succ c) ent d) sub
litAltsUsageShift c ent (LUsCons d sub dr) = case usageOkLen d of
    SameLenCons _ _ ld ->
        let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
         in case insertAtSupCtx c UZero UZero l of
                Refl -> LUsCons (usageShift (Succ c) ent d) sub (litAltsUsageShift c ent dr)

-- | 'insertAt' preserves 'BotFreeCtx'.
insertAtBF ::
    foreach (c :: Nat) (u :: Usage) ->
    BotFree u ->
    BotFreeCtx d ->
    BotFreeCtx (insertAt c u d)
insertAtBF Zero u bfu bf = BFCCons u bfu bf
insertAtBF (Succ _) u bfu BFCNil = BFCCons u bfu BFCNil
insertAtBF (Succ c) u bfu (BFCCons h bh r) = BFCCons h bh (insertAtBF c u bfu r)

-- | Weakening for 'UsageOk': inserting an entry at @c@ inserts 'UZero' at @c@.
usageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    UsageOk lsig env e a delta ->
    UsageOk lsig (insertAt c ent env) (shiftE c e) a (insertAt c UZero delta)
usageShift c ent (UVar (Is env) (Is x) l) = case insertAtSingleCtx c ent env x l of
    Refl -> UVar (Is (insertAt c ent env)) (Is (shiftVar c x)) (lookupInsertAt c ent l)
usageShift c ent (UMatch (Is env)) = case insertAtZeroCtx c ent env of
    Refl -> UMatch (Is (insertAt c ent env))
usageShift c ent (UMultOne (Is env)) = case insertAtZeroCtx c ent env of
    Refl -> UMultOne (Is (insertAt c ent env))
usageShift c ent (UMultMany (Is env)) = case insertAtZeroCtx c ent env of
    Refl -> UMultMany (Is (insertAt c ent env))
usageShift c ent (UMultMul dp dq) =
    let l = sameLenTrans (sameLenSym (usageOkLen dp)) (usageOkLen dq)
     in case insertAtAddCtx c UZero UZero l of
            Refl -> UMultMul (usageShift c ent dp) (usageShift c ent dq)
usageShift c ent (ULit (Is env)) = case insertAtZeroCtx c ent env of
    Refl -> ULit (Is (insertAt c ent env))
usageShift c ent (ULam d sub) = ULam (usageShift (Succ c) ent d) sub
usageShift c ent (ULamR d sub) = ULamR (usageShift (Succ c) ent d) sub
usageShift c ent (UApp (Is pm) df da) =
    let lda = usageOkLen da
        l = sameLenTrans (sameLenSym (usageOkLen df)) (scaleCtxLen pm lda)
     in case sameLenR lda of
            Is deltaA -> case uScaleZeroEq pm of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c pm UZero deltaA of
                        Refl -> UApp (Is pm) (usageShift c ent df) (usageShift c ent da)
usageShift c ent (UTLam d sub) = UTLam (usageShift (Succ c) ent d) sub
usageShift c ent (UTApp d) = UTApp (usageShift c ent d)
usageShift c ent (UCoLam d sub) = UCoLam (usageShift (Succ c) ent d) sub
usageShift c ent (UCoLamR d sub) = UCoLamR (usageShift (Succ c) ent d) sub
usageShift c ent (UCoApp d) = UCoApp (usageShift c ent d)
usageShift c ent (UCoAppR d) = UCoAppR (usageShift c ent d)
usageShift c ent (USizeOrdApp d) = USizeOrdApp (usageShift c ent d)
usageShift c ent (USizeSubApp d) = USizeSubApp (usageShift c ent d)
usageShift c ent (UCast d) = UCast (usageShift c ent d)
usageShift c ent (UCastR d) = UCastR (usageShift c ent d)
usageShift c ent (USubMult s d) = USubMult (subLTyShift c s) (usageShift c ent d)
usageShift c ent (UCon ld li dfs) = UCon ld li (fieldsUsageShift c ent dfs)
usageShift c ent (UCase (Is q) ld ds da) =
    let lds = usageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (altsUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case uScaleZeroEq q of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c q UZero deltaS of
                        Refl -> UCase (Is q) ld (usageShift c ent ds) (altsUsageShift c ent da)
usageShift c ent (UCaseR (Is q) ld ds da) =
    let lds = usageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (altsRUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case uScaleZeroEq q of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c q UZero deltaS of
                        Refl -> UCaseR (Is q) ld (usageShift c ent ds) (altsRUsageShift c ent da)
usageShift c ent (UCaseMatch (Is q) ds dm du) =
    let lds = usageOkLen ds
        ldm = usageOkLen dm
        ldu = usageOkLen du
        lmu = sameLenTrans (sameLenSym ldm) ldu
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (supCtxLen ldm ldu)
     in case sameLenR lds of
            Is deltaS -> case uScaleZeroEq q of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c q UZero deltaS of
                        Refl -> case insertAtSupCtx c UZero UZero lmu of
                            Refl -> UCaseMatch (Is q) (usageShift c ent ds) (usageShift c ent dm) (usageShift c ent du)
usageShift c ent (UCaseLit (Is q) (Is arms) (Is def) ds da) =
    let lds = usageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (litAltsUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case uScaleZeroEq q of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c q UZero deltaS of
                        Refl -> case shiftAppendDef (Succ c) arms def of
                            Refl -> UCaseLit (Is q) (Is (shiftEs (Succ c) arms)) (Is (shiftE (Succ c) def)) (usageShift c ent ds) (litAltsUsageShift c ent da)
usageShift c ent (ULet (Is pm) (Is b) de db sub ltv) = case usageOkLen db of
    SameLenCons _ _ lb ->
        let lde = usageOkLen de
            l = sameLenTrans (sameLenSym lb) (scaleCtxLen pm lde)
            ltv' = case ltv of
                LTVMany dm -> LTVMany dm
                LTVUnused tue -> LTVUnused (typeUnusedEShift (Succ c) tue)
         in case sameLenR lde of
                Is deltaE -> case uScaleZeroEq pm of
                    Refl -> case insertAtAddCtx c UZero UZero l of
                        Refl -> case insertAtScaleCtx c pm UZero deltaE of
                            Refl -> ULet (Is pm) (Is (shiftE (Succ c) b)) (usageShift c ent de) (usageShift (Succ c) ent db) sub ltv'
usageShift c ent (UFix de) = case usageOkLen de of
    SameLenCons _ _ l -> case sameLenR l of
        Is deltaE -> case insertAtScaleCtx c MMany UZero deltaE of
            Refl -> UFix (usageShift (Succ c) ent de)
usageShift c ent (UPack d) = UPack (usageShift c ent d)
usageShift c ent (UUnpack (Is q) dp db sub0 sub1) = case usageOkLen db of
    SameLenCons _ _ (SameLenCons _ _ lb) ->
        let ldp = usageOkLen dp
            l = sameLenTrans (sameLenSym lb) (scaleCtxLen q ldp)
         in case sameLenR ldp of
                Is deltaP -> case uScaleZeroEq q of
                    Refl -> case insertAtAddCtx c UZero UZero l of
                        Refl -> case insertAtScaleCtx c q UZero deltaP of
                            Refl -> UUnpack (Is q) (usageShift c ent dp) (usageShift (Succ (Succ c)) ent db) sub0 sub1
usageShift c ent (UUnpackPack (Is q) dp db sub0 sub1) = case usageOkLen db of
    SameLenCons _ _ (SameLenCons _ _ lb) ->
        let ldp = usageOkLen dp
            l = sameLenTrans (sameLenSym lb) (scaleCtxLen q ldp)
         in case sameLenR ldp of
                Is deltaP -> case uScaleZeroEq q of
                    Refl -> case insertAtAddCtx c UZero UZero l of
                        Refl -> case insertAtScaleCtx c q UZero deltaP of
                            Refl -> UUnpackPack (Is q) (usageShift c ent dp) (usageShift (Succ (Succ c)) ent db) sub0 sub1
usageShift c ent (UUnpackCase (Is q) ld dp da sub0) = case altsUsageOkLen da of
    SameLenCons _ _ la ->
        let ldp = usageOkLen dp
            l = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) la
         in case sameLenR ldp of
                Is deltaP -> case uScaleZeroEq q of
                    Refl -> case insertAtAddCtx c UZero UZero l of
                        Refl -> case insertAtScaleCtx c q UZero deltaP of
                            Refl -> UUnpackCase (Is q) ld (usageShift c ent dp) (altsUsageShift (Succ c) ent da) sub0
usageShift c ent (UUnpackNested (Is q) ld dp da sub0 sub1) = case altsUsageOkLen da of
    SameLenCons _ _ (SameLenCons _ _ la) ->
        let ldp = usageOkLen dp
            l = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) la
         in case sameLenR ldp of
                Is deltaP -> case uScaleZeroEq q of
                    Refl -> case insertAtAddCtx c UZero UZero l of
                        Refl -> case insertAtScaleCtx c q UZero deltaP of
                            Refl -> UUnpackNested (Is q) ld (usageShift c ent dp) (altsUsageShift (Succ (Succ c)) ent da) sub0 sub1
usageShift c ent (UPrivateField d) = UPrivateField (usageShift c ent d)
usageShift c ent (UObservedField d) = UObservedField (usageShift c ent d)
usageShift c ent (UObservedCase (Is q) (Is d0) ld dorig dp da sub1) = case (altsUsageOkLen da, altsUsageOkBF da) of
    (SameLenCons _ _ (SameLenCons _ _ la), BFCCons _ b0 _) ->
        let ldp = usageOkLen dp
            ldorig = usageOkLen dorig
            lScOrig = scaleUCtxLen d0 ldorig
            lTail = addCtxLen la lScOrig
            l1 = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) lTail
            l2 = sameLenTrans (sameLenSym la) lScOrig
         in case (sameLenR ldp, sameLenR ldorig) of
                (Is deltaP, Is deltaOrig) -> case uScaleZeroEq q of
                    Refl -> case uScaleUZeroREq d0 b0 of
                        Refl -> case insertAtAddCtx c UZero UZero l1 of
                            Refl -> case insertAtScaleCtx c q UZero deltaP of
                                Refl -> case insertAtAddCtx c UZero UZero l2 of
                                    Refl -> case insertAtScaleUCtx c d0 UZero deltaOrig of
                                        Refl -> UObservedCase (Is q) (Is d0) ld (usageShift c ent dorig) (usageShift c ent dp) (altsUsageShift (Succ (Succ c)) ent da) sub1
usageShift c ent (UAbsurd bf l) =
    UAbsurd (insertAtBF c UZero BFZero bf) (insertAtLen c ent UZero l)

-- ---------------------------------------------------------------------------
-- 2. Graded substitution (irrelevant and runtime)
-- ---------------------------------------------------------------------------

-- | Result of graded substitution on an expression: a new 'UsageOk' bounded by @bound@.
data UsageSubstResult lsig env e a bound where
    UsageSubstResult ::
        foreach (delta :: UsageCtx) ->
        UsageOk lsig env e a delta ->
        SubCtx delta bound ->
        UsageSubstResult lsig env e a bound

-- | Result of graded substitution on constructor fields.
data FieldsSubstResult lsig env ord xs kos fs es bound where
    FieldsSubstResult ::
        foreach (delta :: UsageCtx) ->
        FieldsUsageOk lsig env ord xs kos fs es delta ->
        SubCtx delta bound ->
        FieldsSubstResult lsig env ord xs kos fs es bound

-- | Result of graded substitution on case alternatives.
data AltsSubstResult lsig env q cs alts r bound where
    AltsSubstResult ::
        foreach (delta :: UsageCtx) ->
        AltsUsageOk lsig env q cs alts r delta ->
        SubCtx delta bound ->
        AltsSubstResult lsig env q cs alts r bound

-- | Result of graded substitution on retained case alternatives.
data AltsRSubstResult lsig env q cs alts r bound where
    AltsRSubstResult ::
        foreach (delta :: UsageCtx) ->
        AltsRUsageOk lsig env q cs alts r delta ->
        SubCtx delta bound ->
        AltsRSubstResult lsig env q cs alts r bound

-- | Result of graded substitution on literal case branches.
data LitAltsSubstResult lsig env q arms r bound where
    LitAltsSubstResult ::
        foreach (delta :: UsageCtx) ->
        LitAltsUsageOk lsig env q arms r delta ->
        SubCtx delta bound ->
        LitAltsSubstResult lsig env q arms r bound

-- | Helper: substitute a shifted replacement through 'LetTermVarOk' under one binder.
letTermVarSubst ::
    foreach (c :: Nat) (s :: Repl) (b :: Expr) ->
    LetTermVarOk pm b ->
    LetTermVarOk pm (substE (Succ c) (shiftRepl Zero s) b)
letTermVarSubst _ _ _ (LTVMany dm) = LTVMany dm
letTermVarSubst c s@(Repl _ _ e) b (LTVUnused tue) =
    LTVUnused (typeUnusedESubst (Succ c) (shiftRepl Zero s) b (LESucc LEZero) (freshShiftedRepl s) (typeUnusedShiftedE Zero e) tue)

-- | Irrelevant substitution for 'FieldsUsageOk'.
fieldsUsageSubstIrrel ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c LEIrrel ->
    FieldsUsageOk lsig env ord xs kos fs es delta ->
    FieldsSubstResult lsig (removeAt c env) ord (substTys c s xs) (substRArgs c s kos) fs (substEs c s es) (removeAt c delta)
fieldsUsageSubstIrrel c _ _ (FUsNil (Is env)) = case removeAtZeroCtx c env of
    Refl -> FieldsSubstResult (zeroCtx (removeAt c env)) (FUsNil (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
fieldsUsageSubstIrrel c s lc (FUsTy dr) = case fieldsUsageSubstIrrel c s lc dr of
    FieldsSubstResult d dr' sub -> FieldsSubstResult d (FUsTy dr') sub
fieldsUsageSubstIrrel c s lc (FUsTyK dr) = case fieldsUsageSubstIrrel c s lc dr of
    FieldsSubstResult d dr' sub -> FieldsSubstResult d (FUsTyK dr') sub
fieldsUsageSubstIrrel c s lc (FUsTyArr dr) = case fieldsUsageSubstIrrel c s lc dr of
    FieldsSubstResult d dr' sub -> FieldsSubstResult d (FUsTyArr dr') sub
fieldsUsageSubstIrrel c s lc (FUsCo dr) = case fieldsUsageSubstIrrel c s lc dr of
    FieldsSubstResult d dr' sub -> FieldsSubstResult d (FUsCo dr') sub
fieldsUsageSubstIrrel c s lc (FUsTm (Is m) de dr) =
    let lde = usageOkLen de
        l = sameLenTrans (sameLenSym (scaleCtxLen m lde)) (fieldsUsageOkLen dr)
     in case sameLenR lde of
            Is deltaE -> case (usageSubstIrrel c s lc de, fieldsUsageSubstIrrel c s lc dr) of
                (UsageSubstResult dE' de' subE, FieldsSubstResult dR' dr' subR) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c m deltaE of
                            Refl ->
                                FieldsSubstResult
                                    (addCtx (scaleCtx m dE') dR')
                                    (FUsTm (Is m) de' dr')
                                    (subCtxAdd (subCtxScaleBF m m (usageOkBF de') SMRefl subE) subR)
fieldsUsageSubstIrrel c s lc (FUsPrim (Is m) de dr) =
    let lde = usageOkLen de
        l = sameLenTrans (sameLenSym (scaleCtxLen m lde)) (fieldsUsageOkLen dr)
     in case sameLenR lde of
            Is deltaE -> case (usageSubstIrrel c s lc de, fieldsUsageSubstIrrel c s lc dr) of
                (UsageSubstResult dE' de' subE, FieldsSubstResult dR' dr' subR) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c m deltaE of
                            Refl ->
                                FieldsSubstResult
                                    (addCtx (scaleCtx m dE') dR')
                                    (FUsPrim (Is m) de' dr')
                                    (subCtxAdd (subCtxScaleBF m m (usageOkBF de') SMRefl subE) subR)

-- | Irrelevant substitution for 'AltsUsageOk'.
altsUsageSubstIrrel ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c LEIrrel ->
    AltsUsageOk lsig env q cs alts r delta ->
    AltsSubstResult lsig (removeAt c env) q cs (substEs c s alts) r (removeAt c delta)
altsUsageSubstIrrel c _ _ (AUsEmpty bf l) =
    case sameLenR (removeAtLen c l) of
        Is dRem -> AltsSubstResult dRem (AUsEmpty (removeAtBF c bf) (removeAtLen c l)) (subCtxRefl dRem)
altsUsageSubstIrrel c s lc (AUsOne d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> AltsSubstResult d' (AUsOne de') sub
altsUsageSubstIrrel c s lc (AUsCons d dr) =
    let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsUsageOkLen dr)
     in case (usageSubstIrrel c s lc d, altsUsageSubstIrrel c s lc dr) of
            (UsageSubstResult d1' d' sub1, AltsSubstResult d2' dr' sub2) ->
                case removeAtSupCtx c l of
                    Refl ->
                        let lRem = removeAtLen c l
                         in AltsSubstResult
                                (supCtx d1' d2')
                                (AUsCons d' dr')
                                (subCtxSupLub (subCtxTrans sub1 (subCtxSupL lRem)) (subCtxTrans sub2 (subCtxSupR lRem)))

-- | Irrelevant substitution for 'AltsRUsageOk'.
altsRUsageSubstIrrel ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c LEIrrel ->
    AltsRUsageOk lsig env q cs alts r delta ->
    AltsRSubstResult lsig (removeAt c env) q cs (substEs c s alts) r (removeAt c delta)
altsRUsageSubstIrrel c _ _ (ARUsEmpty bf l) =
    case sameLenR (removeAtLen c l) of
        Is dRem -> AltsRSubstResult dRem (ARUsEmpty (removeAtBF c bf) (removeAtLen c l)) (subCtxRefl dRem)
altsRUsageSubstIrrel c s lc (ARUsOne d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> AltsRSubstResult d' (ARUsOne de') sub
altsRUsageSubstIrrel c s lc (ARUsCons d dr) =
    let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsRUsageOkLen dr)
     in case (usageSubstIrrel c s lc d, altsRUsageSubstIrrel c s lc dr) of
            (UsageSubstResult d1' d' sub1, AltsRSubstResult d2' dr' sub2) ->
                case removeAtSupCtx c l of
                    Refl ->
                        let lRem = removeAtLen c l
                         in AltsRSubstResult
                                (supCtx d1' d2')
                                (ARUsCons d' dr')
                                (subCtxSupLub (subCtxTrans sub1 (subCtxSupL lRem)) (subCtxTrans sub2 (subCtxSupR lRem)))

-- | Irrelevant substitution for 'LitAltsUsageOk'.
litAltsUsageSubstIrrel ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c LEIrrel ->
    LitAltsUsageOk lsig env q arms r delta ->
    LitAltsSubstResult lsig (removeAt c env) q (substEs (Succ c) (shiftRepl Zero s) arms) r (removeAt c delta)
litAltsUsageSubstIrrel c s lc (LUsNil d sub0) = case usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) d of
    UsageSubstResult dRes_ d'Der (SCCons _ u0 subH subT) -> case dRes_ of
        _ : d' ->
            LitAltsSubstResult d' (LUsNil d'Der (subUsageTrans u0 subH sub0)) subT
litAltsUsageSubstIrrel c s lc (LUsCons d sub0 dr) = case usageOkLen d of
    SameLenCons _ _ ld ->
        let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
         in case (usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) d, litAltsUsageSubstIrrel c s lc dr) of
                (UsageSubstResult dRes_ d' (SCCons _ u0 subH sub1), LitAltsSubstResult d2' dr' sub2) -> case dRes_ of
                    _ : d1' ->
                        case removeAtSupCtx c l of
                            Refl ->
                                let lRem = removeAtLen c l
                                 in LitAltsSubstResult
                                        (supCtx d1' d2')
                                        (LUsCons d' (subUsageTrans u0 subH sub0) dr')
                                        (subCtxSupLub (subCtxTrans sub1 (subCtxSupL lRem)) (subCtxTrans sub2 (subCtxSupR lRem)))

-- | Substituting an irrelevant variable ('LEIrrel') drops position @c@ monotonically.
usageSubstIrrel ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c LEIrrel ->
    UsageOk lsig env e a delta ->
    UsageSubstResult lsig (removeAt c env) (substE c s e) a (removeAt c delta)
usageSubstIrrel c _ lc (UVar (Is env) (Is x) lx) = case thickLookup env c x lx of
    TLHit _ lxAtC _ _ -> case lookupUnique lc lxAtC of {}
    TLMiss y eq ly eqRem _ -> case eq of
        Refl -> case eqRem of
            Refl -> UsageSubstResult (singleCtx (removeAt c env) y) (UVar (Is (removeAt c env)) (Is y) ly) (subCtxRefl (singleCtx (removeAt c env) y))
usageSubstIrrel c _ _ (UMatch (Is env)) = case removeAtZeroCtx c env of
    Refl -> UsageSubstResult (zeroCtx (removeAt c env)) (UMatch (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
usageSubstIrrel c _ _ (UMultOne (Is env)) = case removeAtZeroCtx c env of
    Refl -> UsageSubstResult (zeroCtx (removeAt c env)) (UMultOne (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
usageSubstIrrel c _ _ (UMultMany (Is env)) = case removeAtZeroCtx c env of
    Refl -> UsageSubstResult (zeroCtx (removeAt c env)) (UMultMany (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
usageSubstIrrel c s lc (UMultMul dp dq) =
    let l = sameLenTrans (sameLenSym (usageOkLen dp)) (usageOkLen dq)
     in case (usageSubstIrrel c s lc dp, usageSubstIrrel c s lc dq) of
            (UsageSubstResult dp' dpD subP, UsageSubstResult dq' dqD subQ) ->
                case removeAtAddCtx c l of
                    Refl -> UsageSubstResult (addCtx dp' dq') (UMultMul dpD dqD) (subCtxAdd subP subQ)
usageSubstIrrel c _ _ (ULit (Is env)) = case removeAtZeroCtx c env of
    Refl -> UsageSubstResult (zeroCtx (removeAt c env)) (ULit (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
usageSubstIrrel c s lc (ULam d sub0) = case usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) d of
    UsageSubstResult dRes_ d' (SCCons _ u0 subH subT) -> case dRes_ of
        _ : db' ->
            UsageSubstResult db' (ULam d' (subUsageTrans u0 subH sub0)) subT
usageSubstIrrel c s lc (ULamR d sub0) = case usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) d of
    UsageSubstResult dRes_ d' (SCCons _ u0 subH subT) -> case dRes_ of
        _ : db' ->
            UsageSubstResult db' (ULamR d' (subUsageTrans u0 subH sub0)) subT
usageSubstIrrel c s lc (UApp (Is pm) df da) =
    let lda = usageOkLen da
        l = sameLenTrans (sameLenSym (usageOkLen df)) (scaleCtxLen pm lda)
     in case sameLenR lda of
            Is deltaA -> case (usageSubstIrrel c s lc df, usageSubstIrrel c s lc da) of
                (UsageSubstResult df' dfD subF, UsageSubstResult da' daD subA) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c pm deltaA of
                            Refl ->
                                UsageSubstResult
                                    (addCtx df' (scaleCtx pm da'))
                                    (UApp (Is pm) dfD daD)
                                    (subCtxAdd subF (subCtxScaleBF pm pm (usageOkBF daD) SMRefl subA))
usageSubstIrrel c s lc (UTLam d sub0) = case usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) d of
    UsageSubstResult dRes_ d' (SCCons _ u0 subH subT) -> case dRes_ of
        _ : db' ->
            UsageSubstResult db' (UTLam d' (subUsageTrans u0 subH sub0)) subT
usageSubstIrrel c s lc (UTApp d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UTApp de') sub
usageSubstIrrel c s lc (UCoLam d sub0) = case usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) d of
    UsageSubstResult dRes_ d' (SCCons _ u0 subH subT) -> case dRes_ of
        _ : db' ->
            UsageSubstResult db' (UCoLam d' (subUsageTrans u0 subH sub0)) subT
usageSubstIrrel c s lc (UCoLamR d sub0) = case usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) d of
    UsageSubstResult dRes_ d' (SCCons _ u0 subH subT) -> case dRes_ of
        _ : db' ->
            UsageSubstResult db' (UCoLamR d' (subUsageTrans u0 subH sub0)) subT
usageSubstIrrel c s lc (UCoApp d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UCoApp de') sub
usageSubstIrrel c s lc (UCoAppR d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UCoAppR de') sub
usageSubstIrrel c s lc (USizeOrdApp d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (USizeOrdApp de') sub
usageSubstIrrel c s lc (USizeSubApp d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (USizeSubApp de') sub
usageSubstIrrel c s lc (UCast d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UCast de') sub
usageSubstIrrel c s lc (UCastR d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UCastR de') sub
usageSubstIrrel c s lc (USubMult subS d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (USubMult (subLTySubst c s subS) de') sub
usageSubstIrrel c s lc (UCon ld li dfs) = case fieldsUsageSubstIrrel c s lc dfs of
    FieldsSubstResult d' dfs' sub -> UsageSubstResult d' (UCon ld li dfs') sub
usageSubstIrrel c s lc (UCase (Is q) ld ds da) =
    let lds = usageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (altsUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case (usageSubstIrrel c s lc ds, altsUsageSubstIrrel c s lc da) of
                (UsageSubstResult ds' dsD subS, AltsSubstResult da' daD subA) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c q deltaS of
                            Refl ->
                                UsageSubstResult
                                    (addCtx (scaleCtx q ds') da')
                                    (UCase (Is q) ld dsD daD)
                                    (subCtxAdd (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) subA)
usageSubstIrrel c s lc (UCaseR (Is q) ld ds da) =
    let lds = usageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (altsRUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case (usageSubstIrrel c s lc ds, altsRUsageSubstIrrel c s lc da) of
                (UsageSubstResult ds' dsD subS, AltsRSubstResult da' daD subA) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c q deltaS of
                            Refl ->
                                UsageSubstResult
                                    (addCtx (scaleCtx q ds') da')
                                    (UCaseR (Is q) ld dsD daD)
                                    (subCtxAdd (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) subA)
usageSubstIrrel c s lc (UCaseMatch (Is q) ds dm du) =
    let lds = usageOkLen ds
        ldm = usageOkLen dm
        ldu = usageOkLen du
        lmu = sameLenTrans (sameLenSym ldm) ldu
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (supCtxLen ldm ldu)
     in case sameLenR lds of
            Is deltaS -> case (usageSubstIrrel c s lc ds, usageSubstIrrel c s lc dm, usageSubstIrrel c s lc du) of
                (UsageSubstResult ds' dsD subS, UsageSubstResult dm' dmD subM, UsageSubstResult du' duD subU) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c q deltaS of
                            Refl -> case removeAtSupCtx c lmu of
                                Refl ->
                                    let lRem = removeAtLen c lmu
                                     in UsageSubstResult
                                            (addCtx (scaleCtx q ds') (supCtx dm' du'))
                                            (UCaseMatch (Is q) dsD dmD duD)
                                            ( subCtxAdd
                                                (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS)
                                                (subCtxSupLub (subCtxTrans subM (subCtxSupL lRem)) (subCtxTrans subU (subCtxSupR lRem)))
                                            )
usageSubstIrrel c s lc (UCaseLit (Is q) (Is arms) (Is def) ds da) =
    let lds = usageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (litAltsUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case (usageSubstIrrel c s lc ds, litAltsUsageSubstIrrel c s lc da) of
                (UsageSubstResult ds' dsD subS, LitAltsSubstResult da' daD subA) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c q deltaS of
                            Refl -> case substAppendDef (Succ c) (shiftRepl Zero s) arms def of
                                Refl ->
                                    UsageSubstResult
                                        (addCtx (scaleCtx q ds') da')
                                        (UCaseLit (Is q) (Is (substEs (Succ c) (shiftRepl Zero s) arms)) (Is (substE (Succ c) (shiftRepl Zero s) def)) dsD daD)
                                        (subCtxAdd (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) subA)
usageSubstIrrel c s lc (ULet (Is pm) (Is b) de db sub0 ltv) = case usageOkLen db of
    SameLenCons _ _ lb ->
        let lde = usageOkLen de
            l = sameLenTrans (sameLenSym lb) (scaleCtxLen pm lde)
         in case sameLenR lde of
                Is deltaE -> case (usageSubstIrrel c s lc de, usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) db) of
                    (UsageSubstResult de' deD subE, UsageSubstResult dRes_ dbD (SCCons _ u0 subH subB)) -> case dRes_ of
                        _ : db' ->
                            case removeAtAddCtx c l of
                                Refl -> case removeAtScaleCtx c pm deltaE of
                                    Refl ->
                                        UsageSubstResult
                                            (addCtx db' (scaleCtx pm de'))
                                            (ULet (Is pm) (Is (substE (Succ c) (shiftRepl Zero s) b)) deD dbD (subUsageTrans u0 subH sub0) (letTermVarSubst c s b ltv))
                                            (subCtxAdd subB (subCtxScaleBF pm pm (usageOkBF deD) SMRefl subE))
usageSubstIrrel c s lc (UFix de) = case usageOkLen de of
    SameLenCons _ _ l -> case sameLenR l of
        Is deltaE -> case usageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) de of
            UsageSubstResult dRes_ deD (SCCons _ _ _ subE) -> case dRes_ of
                _ : de' ->
                    case usageOkBF deD of
                        BFCCons _ _ bfE -> case removeAtScaleCtx c MMany deltaE of
                            Refl ->
                                UsageSubstResult
                                    (scaleCtx MMany de')
                                    (UFix deD)
                                    (subCtxScaleBF MMany MMany bfE SMRefl subE)
usageSubstIrrel c s lc (UPack d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UPack de') sub
usageSubstIrrel c s lc (UUnpack (Is q) dp db sub0 sub1) = case usageOkLen db of
    SameLenCons _ _ (SameLenCons _ _ lb) ->
        let ldp = usageOkLen dp
            l = sameLenTrans (sameLenSym lb) (scaleCtxLen q ldp)
         in case sameLenR ldp of
                Is deltaP ->
                    case (usageSubstIrrel c s lc dp, usageSubstIrrel (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (LThere (LThere lc)) db) of
                        (UsageSubstResult dp' dpD subP, UsageSubstResult dRes_ dbD (SCCons _ u0 h0 (SCCons _ u1 h1 subB))) -> case dRes_ of
                            _ : dRes2_ -> case dRes2_ of
                                _ : db' ->
                                    case removeAtAddCtx c l of
                                        Refl -> case removeAtScaleCtx c q deltaP of
                                            Refl ->
                                                UsageSubstResult
                                                    (addCtx db' (scaleCtx q dp'))
                                                    (UUnpack (Is q) dpD dbD (subUsageTrans u0 h0 sub0) (subUsageTrans u1 h1 sub1))
                                                    (subCtxAdd subB (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP))
usageSubstIrrel c s lc (UUnpackPack (Is q) dp db sub0 sub1) = case usageOkLen db of
    SameLenCons _ _ (SameLenCons _ _ lb) ->
        let ldp = usageOkLen dp
            l = sameLenTrans (sameLenSym lb) (scaleCtxLen q ldp)
         in case sameLenR ldp of
                Is deltaP ->
                    case (usageSubstIrrel c s lc dp, usageSubstIrrel (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (LThere (LThere lc)) db) of
                        (UsageSubstResult dp' dpD subP, UsageSubstResult dRes_ dbD (SCCons _ u0 h0 (SCCons _ u1 h1 subB))) -> case dRes_ of
                            _ : dRes2_ -> case dRes2_ of
                                _ : db' ->
                                    case removeAtAddCtx c l of
                                        Refl -> case removeAtScaleCtx c q deltaP of
                                            Refl ->
                                                UsageSubstResult
                                                    (addCtx db' (scaleCtx q dp'))
                                                    (UUnpackPack (Is q) dpD dbD (subUsageTrans u0 h0 sub0) (subUsageTrans u1 h1 sub1))
                                                    (subCtxAdd subB (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP))
usageSubstIrrel c s lc (UUnpackCase (Is q) ld dp da sub0) = case altsUsageOkLen da of
    SameLenCons _ _ la ->
        let ldp = usageOkLen dp
            l = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) la
         in case sameLenR ldp of
                Is deltaP ->
                    case (usageSubstIrrel c s lc dp, altsUsageSubstIrrel (Succ c) (shiftRepl Zero s) (LThere lc) da) of
                        (UsageSubstResult dp' dpD subP, AltsSubstResult dRes_ daD (SCCons _ u0 h0 subA)) -> case dRes_ of
                            _ : da' ->
                                case removeAtAddCtx c l of
                                    Refl -> case removeAtScaleCtx c q deltaP of
                                        Refl ->
                                            UsageSubstResult
                                                (addCtx (scaleCtx q dp') da')
                                                (UUnpackCase (Is q) ld dpD daD (subUsageTrans u0 h0 sub0))
                                                (subCtxAdd (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) subA)
usageSubstIrrel c s lc (UUnpackNested (Is q) ld dp da sub0 sub1) = case altsUsageOkLen da of
    SameLenCons _ _ (SameLenCons _ _ la) ->
        let ldp = usageOkLen dp
            l = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) la
         in case sameLenR ldp of
                Is deltaP ->
                    case (usageSubstIrrel c s lc dp, altsUsageSubstIrrel (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (LThere (LThere lc)) da) of
                        (UsageSubstResult dp' dpD subP, AltsSubstResult dRes_ daD (SCCons _ u0 h0 (SCCons _ u1 h1 subA))) -> case dRes_ of
                            _ : dRes2_ -> case dRes2_ of
                                _ : da' ->
                                    case removeAtAddCtx c l of
                                        Refl -> case removeAtScaleCtx c q deltaP of
                                            Refl ->
                                                UsageSubstResult
                                                    (addCtx (scaleCtx q dp') da')
                                                    (UUnpackNested (Is q) ld dpD daD (subUsageTrans u0 h0 sub0) (subUsageTrans u1 h1 sub1))
                                                    (subCtxAdd (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) subA)
usageSubstIrrel c s lc (UPrivateField d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UPrivateField de') sub
usageSubstIrrel c s lc (UObservedField d) = case usageSubstIrrel c s lc d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UObservedField de') sub
usageSubstIrrel c s lc (UObservedCase (Is q) (Is d0) ld dorig dp da sub1) = case altsUsageOkLen da of
    SameLenCons _ _ (SameLenCons _ _ la) ->
        let ldp = usageOkLen dp
            ldorig = usageOkLen dorig
            lScOrig = scaleUCtxLen d0 ldorig
            lTail = addCtxLen la lScOrig
            l1 = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) lTail
            l2 = sameLenTrans (sameLenSym la) lScOrig
         in case (sameLenR ldp, sameLenR ldorig) of
                (Is deltaP, Is deltaOrig) ->
                    case (usageSubstIrrel c s lc dorig, usageSubstIrrel c s lc dp, altsUsageSubstIrrel (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) (LThere (LThere lc)) da) of
                        (UsageSubstResult dorig' dorigD subO, UsageSubstResult dp' dpD subP, AltsSubstResult dRes_ daD (SCCons _ _ h0 (SCCons _ u1 h1 subA))) -> case dRes_ of
                            d0' : dRes2_ -> case dRes2_ of
                                _ : da' ->
                                    case altsUsageOkBF daD of
                                        BFCCons _ b0' _ ->
                                            case removeAtAddCtx c l1 of
                                                Refl -> case removeAtScaleCtx c q deltaP of
                                                    Refl -> case removeAtAddCtx c l2 of
                                                        Refl -> case removeAtScaleUCtx c d0 deltaOrig of
                                                            Refl ->
                                                                UsageSubstResult
                                                                    (addCtx (scaleCtx q dp') (addCtx da' (scaleUCtx d0' dorig')))
                                                                    (UObservedCase (Is q) (Is d0') ld dorigD dpD daD (subUsageTrans u1 h1 sub1))
                                                                    ( subCtxAdd
                                                                        (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP)
                                                                        (subCtxAdd subA (subCtxScaleUBF d0' d0 b0' (usageOkBF dorigD) h0 subO))
                                                                    )
usageSubstIrrel c _ _ (UAbsurd bf l) =
    case sameLenR (removeAtLen c l) of
        Is dRem -> UsageSubstResult dRem (UAbsurd (removeAtBF c bf) (removeAtLen c l)) (subCtxRefl dRem)

-- | Runtime term substitution for 'FieldsUsageOk'.
fieldsUsageSubstTerm ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c (LETerm b) ->
    UsageOk lsig (removeAt c env) (replE s) b deltaV ->
    FieldsUsageOk lsig env ord xs kos fs es delta ->
    FieldsSubstResult lsig (removeAt c env) ord (substTys c s xs) (substRArgs c s kos) fs (substEs c s es) (combineSubstCtx c delta deltaV)
fieldsUsageSubstTerm c _ _ dv (FUsNil (Is env)) =
    let ldv = usageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> FieldsSubstResult (zeroCtx (removeAt c env)) (FUsNil (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
fieldsUsageSubstTerm c s lc dv (FUsTy dr) = case fieldsUsageSubstTerm c s lc dv dr of
    FieldsSubstResult d dr' sub -> FieldsSubstResult d (FUsTy dr') sub
fieldsUsageSubstTerm c s lc dv (FUsTyK dr) = case fieldsUsageSubstTerm c s lc dv dr of
    FieldsSubstResult d dr' sub -> FieldsSubstResult d (FUsTyK dr') sub
fieldsUsageSubstTerm c s lc dv (FUsTyArr dr) = case fieldsUsageSubstTerm c s lc dv dr of
    FieldsSubstResult d dr' sub -> FieldsSubstResult d (FUsTyArr dr') sub
fieldsUsageSubstTerm c s lc dv (FUsCo dr) = case fieldsUsageSubstTerm c s lc dv dr of
    FieldsSubstResult d dr' sub -> FieldsSubstResult d (FUsCo dr') sub
fieldsUsageSubstTerm c s lc dv (FUsTm (Is m) de dr) =
    let lde = usageOkLen de
        ldr = fieldsUsageOkLen dr
        ldv = usageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen m lde)) ldr
     in case (sameLenR lde, sameLenR ldr, sameLenR ldv) of
            (Is deltaE, Is deltaR, Is deltaV) ->
                case (usageSubstTerm c s lc dv de, fieldsUsageSubstTerm c s lc dv dr) of
                    (UsageSubstResult dE' de' subE, FieldsSubstResult dR' dr' subR) ->
                        let lRemE = sameLenTrans (sameLenSym (removeAtLen c lde)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen m lde))) ldv
                            bfE = usageOkBF de
                            bfR = fieldsUsageOkBF dr
                            bfV = usageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF m m (usageOkBF de') SMRefl subE) (combineSubstScale c m deltaE deltaV lRemE bfE bfV)
                            subComb = combineSubstAdd c (scaleCtx m deltaE) deltaR deltaV l12 lRemSc (scaleCtxBF m bfE) bfR bfV
                         in FieldsSubstResult (addCtx (scaleCtx m dE') dR') (FUsTm (Is m) de' dr') (subCtxTrans (subCtxAdd subScale subR) subComb)
fieldsUsageSubstTerm c s lc dv (FUsPrim (Is m) de dr) =
    let lde = usageOkLen de
        ldr = fieldsUsageOkLen dr
        ldv = usageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen m lde)) ldr
     in case (sameLenR lde, sameLenR ldr, sameLenR ldv) of
            (Is deltaE, Is deltaR, Is deltaV) ->
                case (usageSubstTerm c s lc dv de, fieldsUsageSubstTerm c s lc dv dr) of
                    (UsageSubstResult dE' de' subE, FieldsSubstResult dR' dr' subR) ->
                        let lRemE = sameLenTrans (sameLenSym (removeAtLen c lde)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen m lde))) ldv
                            bfE = usageOkBF de
                            bfR = fieldsUsageOkBF dr
                            bfV = usageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF m m (usageOkBF de') SMRefl subE) (combineSubstScale c m deltaE deltaV lRemE bfE bfV)
                            subComb = combineSubstAdd c (scaleCtx m deltaE) deltaR deltaV l12 lRemSc (scaleCtxBF m bfE) bfR bfV
                         in FieldsSubstResult (addCtx (scaleCtx m dE') dR') (FUsPrim (Is m) de' dr') (subCtxTrans (subCtxAdd subScale subR) subComb)

-- | Runtime term substitution for 'AltsUsageOk'.
altsUsageSubstTerm ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c (LETerm b) ->
    UsageOk lsig (removeAt c env) (replE s) b deltaV ->
    AltsUsageOk lsig env q cs alts r delta ->
    AltsSubstResult lsig (removeAt c env) q cs (substEs c s alts) r (combineSubstCtx c delta deltaV)
altsUsageSubstTerm c _ _ dv (AUsEmpty bf l) =
    case (sameLenR l, sameLenR (usageOkLen dv)) of
        (Is delta, Is deltaV) ->
            let lComb = combineSubstCtxLen c delta l (usageOkLen dv)
                bfComb = combineSubstCtxBF c delta (sameLenTrans (sameLenSym (removeAtLen c l)) (usageOkLen dv)) bf (usageOkBF dv)
             in AltsSubstResult (combineSubstCtx c delta deltaV) (AUsEmpty bfComb lComb) (subCtxRefl (combineSubstCtx c delta deltaV))
altsUsageSubstTerm c s lc dv (AUsOne d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> AltsSubstResult d' (AUsOne de') sub
altsUsageSubstTerm c s lc dv (AUsCons d dr) =
    let l1 = usageOkLen d
        l2 = altsUsageOkLen dr
        l12 = sameLenTrans (sameLenSym l1) l2
     in case (sameLenR l1, sameLenR l2, sameLenR (usageOkLen dv)) of
            (Is d1, Is d2, Is deltaV) ->
                case (usageSubstTerm c s lc dv d, altsUsageSubstTerm c s lc dv dr) of
                    (UsageSubstResult d1' d' sub1, AltsSubstResult d2' dr' sub2) ->
                        let lC1 = combineSubstCtxLen c d1 l1 (usageOkLen dv)
                            lC2 = combineSubstCtxLen c d2 l2 (usageOkLen dv)
                            lC12 = sameLenTrans (sameLenSym lC1) lC2
                            subSup = subCtxSupLub (subCtxTrans sub1 (subCtxSupL lC12)) (subCtxTrans sub2 (subCtxSupR lC12))
                         in AltsSubstResult
                                (supCtx d1' d2')
                                (AUsCons d' dr')
                                (subCtxTrans subSup (combineSubstSup c d1 d2 deltaV l12 (usageOkBF d) (altsUsageOkBF dr) (usageOkBF dv)))

-- | Runtime term substitution for 'AltsRUsageOk'.
altsRUsageSubstTerm ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c (LETerm b) ->
    UsageOk lsig (removeAt c env) (replE s) b deltaV ->
    AltsRUsageOk lsig env q cs alts r delta ->
    AltsRSubstResult lsig (removeAt c env) q cs (substEs c s alts) r (combineSubstCtx c delta deltaV)
altsRUsageSubstTerm c _ _ dv (ARUsEmpty bf l) =
    case (sameLenR l, sameLenR (usageOkLen dv)) of
        (Is delta, Is deltaV) ->
            let lComb = combineSubstCtxLen c delta l (usageOkLen dv)
                bfComb = combineSubstCtxBF c delta (sameLenTrans (sameLenSym (removeAtLen c l)) (usageOkLen dv)) bf (usageOkBF dv)
             in AltsRSubstResult (combineSubstCtx c delta deltaV) (ARUsEmpty bfComb lComb) (subCtxRefl (combineSubstCtx c delta deltaV))
altsRUsageSubstTerm c s lc dv (ARUsOne d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> AltsRSubstResult d' (ARUsOne de') sub
altsRUsageSubstTerm c s lc dv (ARUsCons d dr) =
    let l1 = usageOkLen d
        l2 = altsRUsageOkLen dr
        l12 = sameLenTrans (sameLenSym l1) l2
     in case (sameLenR l1, sameLenR l2, sameLenR (usageOkLen dv)) of
            (Is d1, Is d2, Is deltaV) ->
                case (usageSubstTerm c s lc dv d, altsRUsageSubstTerm c s lc dv dr) of
                    (UsageSubstResult d1' d' sub1, AltsRSubstResult d2' dr' sub2) ->
                        let lC1 = combineSubstCtxLen c d1 l1 (usageOkLen dv)
                            lC2 = combineSubstCtxLen c d2 l2 (usageOkLen dv)
                            lC12 = sameLenTrans (sameLenSym lC1) lC2
                            subSup = subCtxSupLub (subCtxTrans sub1 (subCtxSupL lC12)) (subCtxTrans sub2 (subCtxSupR lC12))
                         in AltsRSubstResult
                                (supCtx d1' d2')
                                (ARUsCons d' dr')
                                (subCtxTrans subSup (combineSubstSup c d1 d2 deltaV l12 (usageOkBF d) (altsRUsageOkBF dr) (usageOkBF dv)))

-- | Helper: shift a replacement-argument derivation at index 'Zero'.
shiftSubstArg ::
    foreach (s :: Repl) (ent :: LEntry) ->
    UsageOk lsig env (replE s) b delta ->
    UsageOk lsig (ent : env) (replE (shiftRepl Zero s)) b (UZero : delta)
shiftSubstArg s ent dv = case shiftReplE Zero s of
    Refl -> usageShift Zero ent dv

-- | Runtime term substitution for 'LitAltsUsageOk'.
litAltsUsageSubstTerm ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c (LETerm b) ->
    UsageOk lsig (removeAt c env) (replE s) b deltaV ->
    LitAltsUsageOk lsig env q arms r delta ->
    LitAltsSubstResult lsig (removeAt c env) q (substEs (Succ c) (shiftRepl Zero s) arms) r (combineSubstCtx c delta deltaV)
litAltsUsageSubstTerm c s lc dv (LUsNil d sub0) = case (usageOkLen d, usageOkBF d, sameLenR (usageOkLen dv)) of
    (SameLenCons _ u0 ld, BFCCons _ _ bfd, Is deltaV) -> case sameLenR ld of
        Is deltaD ->
            let dv' = shiftSubstArg s (LETerm LBase) dv
             in case combineSubstBinder c u0 deltaD deltaV bfd of
                    Refl -> case usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' d of
                        UsageSubstResult dRes_ d'Der (SCCons _ _ subH subT) -> case dRes_ of
                            _ : d' ->
                                LitAltsSubstResult d' (LUsNil d'Der (subUsageTrans u0 subH sub0)) subT
litAltsUsageSubstTerm c s lc dv (LUsCons d sub0 dr) = case (usageOkLen d, usageOkBF d, sameLenR (usageOkLen dv)) of
    (SameLenCons _ u0 ld, BFCCons _ _ bfd, Is deltaV) ->
        let l2 = litAltsUsageOkLen dr
            l12 = sameLenTrans (sameLenSym ld) l2
         in case (sameLenR ld, sameLenR l2) of
                (Is d1, Is d2) ->
                    let dv' = shiftSubstArg s (LETerm LBase) dv
                     in case combineSubstBinder c u0 d1 deltaV bfd of
                            Refl -> case (usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' d, litAltsUsageSubstTerm c s lc dv dr) of
                                (UsageSubstResult dRes_ d' (SCCons _ _ subH sub1), LitAltsSubstResult d2' dr' sub2) -> case dRes_ of
                                    _ : d1' ->
                                        let lC1 = combineSubstCtxLen c d1 ld (usageOkLen dv)
                                            lC2 = combineSubstCtxLen c d2 l2 (usageOkLen dv)
                                            lC12 = sameLenTrans (sameLenSym lC1) lC2
                                            subSup = subCtxSupLub (subCtxTrans sub1 (subCtxSupL lC12)) (subCtxTrans sub2 (subCtxSupR lC12))
                                         in LitAltsSubstResult
                                                (supCtx d1' d2')
                                                (LUsCons d' (subUsageTrans u0 subH sub0) dr')
                                                (subCtxTrans subSup (combineSubstSup c d1 d2 deltaV l12 bfd (litAltsUsageOkBF dr) (usageOkBF dv)))

-- | Graded substitution lemma (GraD Lemma 3.6) for 'UsageOk'.
usageSubstTerm ::
    foreach (c :: Nat) (s :: Repl) ->
    Lookup env c (LETerm b) ->
    UsageOk lsig (removeAt c env) (replE s) b deltaV ->
    UsageOk lsig env e a delta ->
    UsageSubstResult lsig (removeAt c env) (substE c s e) a (combineSubstCtx c delta deltaV)
usageSubstTerm c _ lc dv (UVar (Is env) (Is x) lx) =
    let ldv = usageOkLen dv
     in case sameLenR ldv of
            Is deltaV -> case thickLookup env c x lx of
                TLHit eq lxAtC eqRem eqAt -> case eq of
                    Refl -> case lookupUnique lc lxAtC of
                        Refl -> case eqRem of
                            Refl -> case eqAt of
                                Refl -> case scaleUOneCtx deltaV of
                                    Refl -> case addCtxZeroL ldv of
                                        Refl -> UsageSubstResult deltaV dv (subCtxRefl deltaV)
                TLMiss y eq ly eqRem eqAt -> case eq of
                    Refl -> case eqRem of
                        Refl -> case eqAt of
                            Refl -> case scaleUZeroCtx ldv of
                                Refl -> case addCtxZeroR (singleCtxLen (removeAt c env) y) of
                                    Refl ->
                                        UsageSubstResult
                                            (singleCtx (removeAt c env) y)
                                            (UVar (Is (removeAt c env)) (Is y) ly)
                                            (subCtxRefl (singleCtx (removeAt c env) y))
usageSubstTerm c _ _ dv (UMatch (Is env)) =
    let ldv = usageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> UsageSubstResult (zeroCtx (removeAt c env)) (UMatch (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
usageSubstTerm c _ _ dv (UMultOne (Is env)) =
    let ldv = usageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> UsageSubstResult (zeroCtx (removeAt c env)) (UMultOne (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
usageSubstTerm c _ _ dv (UMultMany (Is env)) =
    let ldv = usageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> UsageSubstResult (zeroCtx (removeAt c env)) (UMultMany (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
usageSubstTerm c s lc dv (UMultMul dp dq) =
    let ldp = usageOkLen dp
        ldq = usageOkLen dq
        ldv = usageOkLen dv
        l12 = sameLenTrans (sameLenSym ldp) ldq
     in case (sameLenR ldp, sameLenR ldq, sameLenR ldv) of
            (Is deltaP, Is deltaQ, Is deltaV) ->
                case (usageSubstTerm c s lc dv dp, usageSubstTerm c s lc dv dq) of
                    (UsageSubstResult dp' dpD subP, UsageSubstResult dq' dqD subQ) ->
                        let lRemP = sameLenTrans (sameLenSym (removeAtLen c ldp)) ldv
                            subComb = combineSubstAdd c deltaP deltaQ deltaV l12 lRemP (usageOkBF dp) (usageOkBF dq) (usageOkBF dv)
                         in UsageSubstResult (addCtx dp' dq') (UMultMul dpD dqD) (subCtxTrans (subCtxAdd subP subQ) subComb)
usageSubstTerm c _ _ dv (ULit (Is env)) =
    let ldv = usageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> UsageSubstResult (zeroCtx (removeAt c env)) (ULit (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
usageSubstTerm c s lc dv (ULam d sub0) = case (usageOkLen d, usageOkBF d, sameLenR (usageOkLen dv)) of
    (SameLenCons (LETerm a) u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = shiftSubstArg s (LETerm a) dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' d of
                        UsageSubstResult dRes_ d' (SCCons _ _ subH subT) -> case dRes_ of
                            _ : db' ->
                                UsageSubstResult db' (ULam d' (subUsageTrans u0 subH sub0)) subT
usageSubstTerm c s lc dv (ULamR d sub0) = case (usageOkLen d, usageOkBF d, sameLenR (usageOkLen dv)) of
    (SameLenCons (LETerm a) u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = shiftSubstArg s (LETerm a) dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' d of
                        UsageSubstResult dRes_ d' (SCCons _ _ subH subT) -> case dRes_ of
                            _ : db' ->
                                UsageSubstResult db' (ULamR d' (subUsageTrans u0 subH sub0)) subT
usageSubstTerm c s lc dv (UApp (Is pm) df da) =
    let ldf = usageOkLen df
        lda = usageOkLen da
        ldv = usageOkLen dv
        l12 = sameLenTrans (sameLenSym ldf) (scaleCtxLen pm lda)
     in case (sameLenR ldf, sameLenR lda, sameLenR ldv) of
            (Is deltaF, Is deltaA, Is deltaV) ->
                case (usageSubstTerm c s lc dv df, usageSubstTerm c s lc dv da) of
                    (UsageSubstResult df' dfD subF, UsageSubstResult da' daD subA) ->
                        let lRemF = sameLenTrans (sameLenSym (removeAtLen c ldf)) ldv
                            lRemA = sameLenTrans (sameLenSym (removeAtLen c lda)) ldv
                            bfF = usageOkBF df
                            bfA = usageOkBF da
                            bfV = usageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF pm pm (usageOkBF daD) SMRefl subA) (combineSubstScale c pm deltaA deltaV lRemA bfA bfV)
                            subComb = combineSubstAdd c deltaF (scaleCtx pm deltaA) deltaV l12 lRemF bfF (scaleCtxBF pm bfA) bfV
                         in UsageSubstResult (addCtx df' (scaleCtx pm da')) (UApp (Is pm) dfD daD) (subCtxTrans (subCtxAdd subF subScale) subComb)
usageSubstTerm c s lc dv (UTLam d sub0) = case (usageOkLen d, usageOkBF d, sameLenR (usageOkLen dv)) of
    (SameLenCons _ u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = shiftSubstArg s LEIrrel dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' d of
                        UsageSubstResult dRes_ d' (SCCons _ _ subH subT) -> case dRes_ of
                            _ : db' ->
                                UsageSubstResult db' (UTLam d' (subUsageTrans u0 subH sub0)) subT
usageSubstTerm c s lc dv (UTApp d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UTApp de') sub
usageSubstTerm c s lc dv (UCoLam d sub0) = case (usageOkLen d, usageOkBF d, sameLenR (usageOkLen dv)) of
    (SameLenCons _ u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = shiftSubstArg s LEIrrel dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' d of
                        UsageSubstResult dRes_ d' (SCCons _ _ subH subT) -> case dRes_ of
                            _ : db' ->
                                UsageSubstResult db' (UCoLam d' (subUsageTrans u0 subH sub0)) subT
usageSubstTerm c s lc dv (UCoLamR d sub0) = case (usageOkLen d, usageOkBF d, sameLenR (usageOkLen dv)) of
    (SameLenCons _ u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = shiftSubstArg s LEIrrel dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' d of
                        UsageSubstResult dRes_ d' (SCCons _ _ subH subT) -> case dRes_ of
                            _ : db' ->
                                UsageSubstResult db' (UCoLamR d' (subUsageTrans u0 subH sub0)) subT
usageSubstTerm c s lc dv (UCoApp d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UCoApp de') sub
usageSubstTerm c s lc dv (UCoAppR d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UCoAppR de') sub
usageSubstTerm c s lc dv (USizeOrdApp d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (USizeOrdApp de') sub
usageSubstTerm c s lc dv (USizeSubApp d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (USizeSubApp de') sub
usageSubstTerm c s lc dv (UCast d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UCast de') sub
usageSubstTerm c s lc dv (UCastR d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UCastR de') sub
usageSubstTerm c s lc dv (USubMult subS d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (USubMult (subLTySubst c s subS) de') sub
usageSubstTerm c s lc dv (UCon ld li dfs) = case fieldsUsageSubstTerm c s lc dv dfs of
    FieldsSubstResult d' dfs' sub -> UsageSubstResult d' (UCon ld li dfs') sub
usageSubstTerm c s lc dv (UCase (Is q) ld ds da) =
    let lds = usageOkLen ds
        lda = altsUsageOkLen da
        ldv = usageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen q lds)) lda
     in case (sameLenR lds, sameLenR lda, sameLenR ldv) of
            (Is deltaS, Is deltaA, Is deltaV) ->
                case (usageSubstTerm c s lc dv ds, altsUsageSubstTerm c s lc dv da) of
                    (UsageSubstResult ds' dsD subS, AltsSubstResult da' daD subA) ->
                        let lRemS = sameLenTrans (sameLenSym (removeAtLen c lds)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q lds))) ldv
                            bfS = usageOkBF ds
                            bfA = altsUsageOkBF da
                            bfV = usageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) (combineSubstScale c q deltaS deltaV lRemS bfS bfV)
                            subComb = combineSubstAdd c (scaleCtx q deltaS) deltaA deltaV l12 lRemSc (scaleCtxBF q bfS) bfA bfV
                         in UsageSubstResult (addCtx (scaleCtx q ds') da') (UCase (Is q) ld dsD daD) (subCtxTrans (subCtxAdd subScale subA) subComb)
usageSubstTerm c s lc dv (UCaseR (Is q) ld ds da) =
    let lds = usageOkLen ds
        lda = altsRUsageOkLen da
        ldv = usageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen q lds)) lda
     in case (sameLenR lds, sameLenR lda, sameLenR ldv) of
            (Is deltaS, Is deltaA, Is deltaV) ->
                case (usageSubstTerm c s lc dv ds, altsRUsageSubstTerm c s lc dv da) of
                    (UsageSubstResult ds' dsD subS, AltsRSubstResult da' daD subA) ->
                        let lRemS = sameLenTrans (sameLenSym (removeAtLen c lds)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q lds))) ldv
                            bfS = usageOkBF ds
                            bfA = altsRUsageOkBF da
                            bfV = usageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) (combineSubstScale c q deltaS deltaV lRemS bfS bfV)
                            subComb = combineSubstAdd c (scaleCtx q deltaS) deltaA deltaV l12 lRemSc (scaleCtxBF q bfS) bfA bfV
                         in UsageSubstResult (addCtx (scaleCtx q ds') da') (UCaseR (Is q) ld dsD daD) (subCtxTrans (subCtxAdd subScale subA) subComb)
usageSubstTerm c s lc dv (UCaseMatch (Is q) ds dm du) =
    let lds = usageOkLen ds
        ldm = usageOkLen dm
        ldu = usageOkLen du
        ldv = usageOkLen dv
        lmu = sameLenTrans (sameLenSym ldm) ldu
        l12 = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (supCtxLen ldm ldu)
     in case (sameLenR lds, sameLenR ldm, sameLenR ldu, sameLenR ldv) of
            (Is deltaS, Is deltaM, Is deltaU, Is deltaV) ->
                case (usageSubstTerm c s lc dv ds, usageSubstTerm c s lc dv dm, usageSubstTerm c s lc dv du) of
                    (UsageSubstResult ds' dsD subS, UsageSubstResult dm' dmD subM, UsageSubstResult du' duD subU) ->
                        let lRemS = sameLenTrans (sameLenSym (removeAtLen c lds)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q lds))) ldv
                            bfS = usageOkBF ds
                            bfM = usageOkBF dm
                            bfU = usageOkBF du
                            bfV = usageOkBF dv
                            lCM = combineSubstCtxLen c deltaM ldm ldv
                            lCU = combineSubstCtxLen c deltaU ldu ldv
                            lCMU = sameLenTrans (sameLenSym lCM) lCU
                            subScale = subCtxTrans (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) (combineSubstScale c q deltaS deltaV lRemS bfS bfV)
                            subMU =
                                subCtxTrans
                                    (subCtxSupLub (subCtxTrans subM (subCtxSupL lCMU)) (subCtxTrans subU (subCtxSupR lCMU)))
                                    (combineSubstSup c deltaM deltaU deltaV lmu bfM bfU bfV)
                            subComb = combineSubstAdd c (scaleCtx q deltaS) (supCtx deltaM deltaU) deltaV l12 lRemSc (scaleCtxBF q bfS) (supCtxBF lmu bfM bfU) bfV
                         in UsageSubstResult (addCtx (scaleCtx q ds') (supCtx dm' du')) (UCaseMatch (Is q) dsD dmD duD) (subCtxTrans (subCtxAdd subScale subMU) subComb)
usageSubstTerm c s lc dv (UCaseLit (Is q) (Is arms) (Is def) ds da) =
    let lds = usageOkLen ds
        lda = litAltsUsageOkLen da
        ldv = usageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen q lds)) lda
     in case (sameLenR lds, sameLenR lda, sameLenR ldv) of
            (Is deltaS, Is deltaA, Is deltaV) ->
                case (usageSubstTerm c s lc dv ds, litAltsUsageSubstTerm c s lc dv da) of
                    (UsageSubstResult ds' dsD subS, LitAltsSubstResult da' daD subA) ->
                        let lRemS = sameLenTrans (sameLenSym (removeAtLen c lds)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q lds))) ldv
                            bfS = usageOkBF ds
                            bfA = litAltsUsageOkBF da
                            bfV = usageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) (combineSubstScale c q deltaS deltaV lRemS bfS bfV)
                            subComb = combineSubstAdd c (scaleCtx q deltaS) deltaA deltaV l12 lRemSc (scaleCtxBF q bfS) bfA bfV
                         in case substAppendDef (Succ c) (shiftRepl Zero s) arms def of
                                Refl ->
                                    UsageSubstResult
                                        (addCtx (scaleCtx q ds') da')
                                        (UCaseLit (Is q) (Is (substEs (Succ c) (shiftRepl Zero s) arms)) (Is (substE (Succ c) (shiftRepl Zero s) def)) dsD daD)
                                        (subCtxTrans (subCtxAdd subScale subA) subComb)
usageSubstTerm c s lc dv (ULet (Is pm) (Is b) de db sub0 ltv) = case (usageOkLen db, usageOkBF db) of
    (SameLenCons (LETerm a) u0 lb, BFCCons _ _ bfb) ->
        let lde = usageOkLen de
            ldv = usageOkLen dv
            l12 = sameLenTrans (sameLenSym lb) (scaleCtxLen pm lde)
         in case (sameLenR lde, sameLenR lb, sameLenR ldv) of
                (Is deltaE, Is deltaB, Is deltaV) ->
                    let dv' = shiftSubstArg s (LETerm a) dv
                     in case combineSubstBinder c u0 deltaB deltaV bfb of
                            Refl -> case (usageSubstTerm c s lc dv de, usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' db) of
                                (UsageSubstResult de' deD subE, UsageSubstResult dRes_ dbD (SCCons _ _ subH subB)) -> case dRes_ of
                                    _ : db' ->
                                        let lRemE = sameLenTrans (sameLenSym (removeAtLen c lde)) ldv
                                            lRemB = sameLenTrans (sameLenSym (removeAtLen c lb)) ldv
                                            bfE = usageOkBF de
                                            bfV = usageOkBF dv
                                            subScale = subCtxTrans (subCtxScaleBF pm pm (usageOkBF deD) SMRefl subE) (combineSubstScale c pm deltaE deltaV lRemE bfE bfV)
                                            subComb = combineSubstAdd c deltaB (scaleCtx pm deltaE) deltaV l12 lRemB bfb (scaleCtxBF pm bfE) bfV
                                         in UsageSubstResult
                                                (addCtx db' (scaleCtx pm de'))
                                                (ULet (Is pm) (Is (substE (Succ c) (shiftRepl Zero s) b)) deD dbD (subUsageTrans u0 subH sub0) (letTermVarSubst c s b ltv))
                                                (subCtxTrans (subCtxAdd subB subScale) subComb)
usageSubstTerm c s lc dv (UFix de) = case (usageOkLen de, usageOkBF de) of
    (SameLenCons (LETerm a) u0 l, BFCCons _ _ bfe) ->
        let ldv = usageOkLen dv
         in case (sameLenR l, sameLenR ldv) of
                (Is deltaE, Is deltaV) ->
                    let dv' = shiftSubstArg s (LETerm a) dv
                     in case combineSubstBinder c u0 deltaE deltaV bfe of
                            Refl -> case usageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' de of
                                UsageSubstResult dRes_ deD (SCCons _ _ _ subE) -> case dRes_ of
                                    _ : de' ->
                                        case usageOkBF deD of
                                            BFCCons _ _ bfDeD ->
                                                let lRemE = sameLenTrans (sameLenSym (removeAtLen c l)) ldv
                                                 in UsageSubstResult
                                                        (scaleCtx MMany de')
                                                        (UFix deD)
                                                        (subCtxTrans (subCtxScaleBF MMany MMany bfDeD SMRefl subE) (combineSubstScale c MMany deltaE deltaV lRemE bfe (usageOkBF dv)))
usageSubstTerm c s lc dv (UPack d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UPack de') sub
usageSubstTerm c s lc dv (UUnpack (Is q) dp db sub0 sub1) = case (usageOkLen db, usageOkBF db) of
    (SameLenCons (LETerm a) u0 (SameLenCons _ u1 lb), BFCCons _ _ (BFCCons _ b1 bfb)) ->
        let ldp = usageOkLen dp
            ldv = usageOkLen dv
            l12 = sameLenTrans (sameLenSym lb) (scaleCtxLen q ldp)
         in case (sameLenR ldp, sameLenR lb, sameLenR ldv) of
                (Is deltaP, Is deltaB, Is deltaV) ->
                    let s1 = shiftRepl Zero s
                        dv1 = shiftSubstArg s LEIrrel dv
                        dv2 = shiftSubstArg s1 (LETerm a) dv1
                     in case combineSubstBinder c u1 deltaB deltaV bfb of
                            Refl -> case combineSubstBinder (Succ c) u0 (u1 : deltaB) (UZero : deltaV) (BFCCons u1 b1 bfb) of
                                Refl ->
                                    case (usageSubstTerm c s lc dv dp, usageSubstTerm (Succ (Succ c)) (shiftRepl Zero s1) (LThere (LThere lc)) dv2 db) of
                                        (UsageSubstResult dp' dpD subP, UsageSubstResult dRes_ dbD (SCCons _ _ h0 (SCCons _ _ h1 subB))) -> case dRes_ of
                                            _ : dRes2_ -> case dRes2_ of
                                                _ : db' ->
                                                    let lRemP = sameLenTrans (sameLenSym (removeAtLen c ldp)) ldv
                                                        lRemB = sameLenTrans (sameLenSym (removeAtLen c lb)) ldv
                                                        bfP = usageOkBF dp
                                                        bfV = usageOkBF dv
                                                        subScale = subCtxTrans (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) (combineSubstScale c q deltaP deltaV lRemP bfP bfV)
                                                        subComb = combineSubstAdd c deltaB (scaleCtx q deltaP) deltaV l12 lRemB bfb (scaleCtxBF q bfP) bfV
                                                     in UsageSubstResult
                                                            (addCtx db' (scaleCtx q dp'))
                                                            (UUnpack (Is q) dpD dbD (subUsageTrans u0 h0 sub0) (subUsageTrans u1 h1 sub1))
                                                            (subCtxTrans (subCtxAdd subB subScale) subComb)
usageSubstTerm c s lc dv (UUnpackPack (Is q) dp db sub0 sub1) = case (usageOkLen db, usageOkBF db) of
    (SameLenCons (LETerm a) u0 (SameLenCons _ u1 lb), BFCCons _ _ (BFCCons _ b1 bfb)) ->
        let ldp = usageOkLen dp
            ldv = usageOkLen dv
            l12 = sameLenTrans (sameLenSym lb) (scaleCtxLen q ldp)
         in case (sameLenR ldp, sameLenR lb, sameLenR ldv) of
                (Is deltaP, Is deltaB, Is deltaV) ->
                    let s1 = shiftRepl Zero s
                        dv1 = shiftSubstArg s LEIrrel dv
                        dv2 = shiftSubstArg s1 (LETerm a) dv1
                     in case combineSubstBinder c u1 deltaB deltaV bfb of
                            Refl -> case combineSubstBinder (Succ c) u0 (u1 : deltaB) (UZero : deltaV) (BFCCons u1 b1 bfb) of
                                Refl ->
                                    case (usageSubstTerm c s lc dv dp, usageSubstTerm (Succ (Succ c)) (shiftRepl Zero s1) (LThere (LThere lc)) dv2 db) of
                                        (UsageSubstResult dp' dpD subP, UsageSubstResult dRes_ dbD (SCCons _ _ h0 (SCCons _ _ h1 subB))) -> case dRes_ of
                                            _ : dRes2_ -> case dRes2_ of
                                                _ : db' ->
                                                    let lRemP = sameLenTrans (sameLenSym (removeAtLen c ldp)) ldv
                                                        lRemB = sameLenTrans (sameLenSym (removeAtLen c lb)) ldv
                                                        bfP = usageOkBF dp
                                                        bfV = usageOkBF dv
                                                        subScale = subCtxTrans (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) (combineSubstScale c q deltaP deltaV lRemP bfP bfV)
                                                        subComb = combineSubstAdd c deltaB (scaleCtx q deltaP) deltaV l12 lRemB bfb (scaleCtxBF q bfP) bfV
                                                     in UsageSubstResult
                                                            (addCtx db' (scaleCtx q dp'))
                                                            (UUnpackPack (Is q) dpD dbD (subUsageTrans u0 h0 sub0) (subUsageTrans u1 h1 sub1))
                                                            (subCtxTrans (subCtxAdd subB subScale) subComb)
usageSubstTerm c s lc dv (UUnpackCase (Is q) ld dp da sub0) = case (altsUsageOkLen da, altsUsageOkBF da) of
    (SameLenCons _ u0 la, BFCCons _ _ bfa) ->
        let ldp = usageOkLen dp
            ldv = usageOkLen dv
            l12 = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) la
         in case (sameLenR ldp, sameLenR la, sameLenR ldv) of
                (Is deltaP, Is deltaA, Is deltaV) ->
                    let dv' = shiftSubstArg s LEIrrel dv
                     in case combineSubstBinder c u0 deltaA deltaV bfa of
                            Refl -> case (usageSubstTerm c s lc dv dp, altsUsageSubstTerm (Succ c) (shiftRepl Zero s) (LThere lc) dv' da) of
                                (UsageSubstResult dp' dpD subP, AltsSubstResult dRes_ daD (SCCons _ _ h0 subA)) -> case dRes_ of
                                    _ : da' ->
                                        let lRemP = sameLenTrans (sameLenSym (removeAtLen c ldp)) ldv
                                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q ldp))) ldv
                                            bfP = usageOkBF dp
                                            bfV = usageOkBF dv
                                            subScale = subCtxTrans (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) (combineSubstScale c q deltaP deltaV lRemP bfP bfV)
                                            subComb = combineSubstAdd c (scaleCtx q deltaP) deltaA deltaV l12 lRemSc (scaleCtxBF q bfP) bfa bfV
                                         in UsageSubstResult (addCtx (scaleCtx q dp') da') (UUnpackCase (Is q) ld dpD daD (subUsageTrans u0 h0 sub0)) (subCtxTrans (subCtxAdd subScale subA) subComb)
usageSubstTerm c s lc dv (UUnpackNested (Is q) ld dp da sub0 sub1) = case (altsUsageOkLen da, altsUsageOkBF da) of
    (SameLenCons _ u0 (SameLenCons _ u1 la), BFCCons _ _ (BFCCons _ b1 bfa)) ->
        let ldp = usageOkLen dp
            ldv = usageOkLen dv
            l12 = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) la
         in case (sameLenR ldp, sameLenR la, sameLenR ldv) of
                (Is deltaP, Is deltaA, Is deltaV) ->
                    let s1 = shiftRepl Zero s
                        dv1 = shiftSubstArg s LEIrrel dv
                        dv2 = shiftSubstArg s1 LEIrrel dv1
                     in case combineSubstBinder c u1 deltaA deltaV bfa of
                            Refl -> case combineSubstBinder (Succ c) u0 (u1 : deltaA) (UZero : deltaV) (BFCCons u1 b1 bfa) of
                                Refl -> case (usageSubstTerm c s lc dv dp, altsUsageSubstTerm (Succ (Succ c)) (shiftRepl Zero s1) (LThere (LThere lc)) dv2 da) of
                                    (UsageSubstResult dp' dpD subP, AltsSubstResult dRes_ daD (SCCons _ _ h0 (SCCons _ _ h1 subA))) -> case dRes_ of
                                        _ : dRes2_ -> case dRes2_ of
                                            _ : da' ->
                                                let lRemP = sameLenTrans (sameLenSym (removeAtLen c ldp)) ldv
                                                    lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q ldp))) ldv
                                                    bfP = usageOkBF dp
                                                    bfV = usageOkBF dv
                                                    subScale = subCtxTrans (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) (combineSubstScale c q deltaP deltaV lRemP bfP bfV)
                                                    subComb = combineSubstAdd c (scaleCtx q deltaP) deltaA deltaV l12 lRemSc (scaleCtxBF q bfP) bfa bfV
                                                 in UsageSubstResult (addCtx (scaleCtx q dp') da') (UUnpackNested (Is q) ld dpD daD (subUsageTrans u0 h0 sub0) (subUsageTrans u1 h1 sub1)) (subCtxTrans (subCtxAdd subScale subA) subComb)
usageSubstTerm c s lc dv (UPrivateField d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UPrivateField de') sub
usageSubstTerm c s lc dv (UObservedField d) = case usageSubstTerm c s lc dv d of
    UsageSubstResult d' de' sub -> UsageSubstResult d' (UObservedField de') sub
usageSubstTerm c s lc dv (UObservedCase (Is q) (Is d0) ld dorig dp da sub1) = case (altsUsageOkLen da, altsUsageOkBF da) of
    (SameLenCons (LETerm tCon) _ (SameLenCons _ u1 la), BFCCons _ b0 (BFCCons _ b1 bfa)) ->
        let ldp = usageOkLen dp
            ldorig = usageOkLen dorig
            ldv = usageOkLen dv
            lScOrig = scaleUCtxLen d0 ldorig
            lTail = addCtxLen la lScOrig
            l1 = sameLenTrans (sameLenSym (scaleCtxLen q ldp)) lTail
            l2 = sameLenTrans (sameLenSym la) lScOrig
         in case (sameLenR ldp, sameLenR ldorig, sameLenR la, sameLenR ldv) of
                (Is deltaP, Is deltaOrig, Is deltaA, Is deltaV) ->
                    let s1 = shiftRepl Zero s
                        dv1 = shiftSubstArg s LEIrrel dv
                        dv2 = shiftSubstArg s1 (LETerm tCon) dv1
                     in case combineSubstBinder c u1 deltaA deltaV bfa of
                            Refl -> case combineSubstBinder (Succ c) d0 (u1 : deltaA) (UZero : deltaV) (BFCCons u1 b1 bfa) of
                                Refl ->
                                    case (usageSubstTerm c s lc dv dorig, usageSubstTerm c s lc dv dp, altsUsageSubstTerm (Succ (Succ c)) (shiftRepl Zero s1) (LThere (LThere lc)) dv2 da) of
                                        (UsageSubstResult dorig' dorigD subO, UsageSubstResult dp' dpD subP, AltsSubstResult dRes_ daD (SCCons _ _ h0 (SCCons _ _ h1 subA))) -> case dRes_ of
                                            d0' : dRes2_ -> case dRes2_ of
                                                _ : da' ->
                                                    case altsUsageOkBF daD of
                                                        BFCCons _ b0' _ ->
                                                            let lRemP = sameLenTrans (sameLenSym (removeAtLen c ldp)) ldv
                                                                lRemOrig = sameLenTrans (sameLenSym (removeAtLen c ldorig)) ldv
                                                                lRemA = sameLenTrans (sameLenSym (removeAtLen c la)) ldv
                                                                lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q ldp))) ldv
                                                                bfP = usageOkBF dp
                                                                bfO = usageOkBF dorig
                                                                bfV = usageOkBF dv
                                                                subScaleP = subCtxTrans (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) (combineSubstScale c q deltaP deltaV lRemP bfP bfV)
                                                                subScaleO = subCtxTrans (subCtxScaleUBF d0' d0 b0' (usageOkBF dorigD) h0 subO) (combineSubstScaleU c d0 deltaOrig deltaV b0 lRemOrig bfO bfV)
                                                                subTail = subCtxTrans (subCtxAdd subA subScaleO) (combineSubstAdd c deltaA (scaleUCtx d0 deltaOrig) deltaV l2 lRemA bfa (scaleUCtxBF d0 b0 bfO) bfV)
                                                                bfTail = addCtxBF l2 bfa (scaleUCtxBF d0 b0 bfO)
                                                                subAll = subCtxTrans (subCtxAdd subScaleP subTail) (combineSubstAdd c (scaleCtx q deltaP) (addCtx deltaA (scaleUCtx d0 deltaOrig)) deltaV l1 lRemSc (scaleCtxBF q bfP) bfTail bfV)
                                                             in UsageSubstResult
                                                                    (addCtx (scaleCtx q dp') (addCtx da' (scaleUCtx d0' dorig')))
                                                                    (UObservedCase (Is q) (Is d0') ld dorigD dpD daD (subUsageTrans u1 h1 sub1))
                                                                    subAll
usageSubstTerm c _ _ dv (UAbsurd bf l) =
    case (sameLenR l, sameLenR (usageOkLen dv)) of
        (Is delta, Is deltaV) ->
            let lComb = combineSubstCtxLen c delta l (usageOkLen dv)
                bfComb = combineSubstCtxBF c delta (sameLenTrans (sameLenSym (removeAtLen c l)) (usageOkLen dv)) bf (usageOkBF dv)
             in UsageSubstResult (combineSubstCtx c delta deltaV) (UAbsurd bfComb lComb) (subCtxRefl (combineSubstCtx c delta deltaV))

-- ---------------------------------------------------------------------------
-- 3. Call-by-name usage preservation (usageStep and usageSteps)
-- ---------------------------------------------------------------------------

-- | Result of one call-by-name step: updated 'UsageOk' bounded by @delta@.
data UsageStepResult lsig env e' a delta where
    UsageStepResult ::
        foreach (delta' :: UsageCtx) ->
        UsageOk lsig env e' a delta' ->
        SubCtx delta' delta ->
        UsageStepResult lsig env e' a delta

-- | Helper: apply one evidence argument ('applyEvidence') preserves 'UsageOk'.
applyEvidenceUsage ::
    foreach (c :: RArg) ->
    UsageOk lsig env f (LCoArr r) delta ->
    UsageOk lsig env (applyEvidence f c) r delta
applyEvidenceUsage (RANom _) d = UCoApp d
applyEvidenceUsage (RARep _) d = UCoAppR d
applyEvidenceUsage (RAPhant _ _) d = UCoAppR d
applyEvidenceUsage (RASizeOrd _) d = USizeOrdApp d
applyEvidenceUsage (RASizeSub _) d = USizeSubApp d

-- | Three-way shuffle: @a + (b + c) == (c + a) + b@.
addCtxRearrange3 ::
    SameLen a b ->
    SameLen b c ->
    addCtx a (addCtx b c) :~: addCtx (addCtx c a) b
addCtxRearrange3 SameLenNil SameLenNil = Refl
addCtxRearrange3 (SameLenCons a b r1) (SameLenCons _ c r2) =
    case addCtxRearrange3 r1 r2 of
        Refl -> case uAddComm b c of
            Refl -> case uAddAssoc a c b of
                Refl -> case uAddComm a c of Refl -> Refl

-- | Helper: pin the type argument of 'UTApp'.
utAppAt :: foreach (x :: Ty) -> UsageOk lsig env e (LAll r) delta -> UsageOk lsig env (ETApp e x) r delta
utAppAt _ d = UTApp d

-- | Helper: pin the domain type annotation of 'ULam'.
ulamAt ::
    foreach (t :: Ty) ->
    UsageOk lsig (LETerm a : env) b r (d0 : delta) ->
    SubUsage d0 (UMult pm) ->
    UsageOk lsig env (ELam ModeP TMultMany t b) (LArr pm a r) delta
ulamAt _ d sub = ULam d sub

-- | Helper: applying constructor arguments in telescope order ('applyOrd') preserves 'UsageOk'.
applyOrdUsage ::
    foreach (q :: Mult) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    UsageOk lsig env alt (altLTy q ord fs r) dAlt ->
    FieldsUsageOk lsig env ord xs kos fs es dFields ->
    UsageStepResult lsig env (applyOrd ord alt xs kos es) r (addCtx (scaleCtx q dFields) dAlt)
applyOrdUsage q [] [] [] dAlt (FUsNil (Is env)) =
    case scaleZeroCtx q env of
        Refl -> case addCtxZeroL (usageOkLen dAlt) of
            Refl -> case sameLenR (usageOkLen dAlt) of
                Is da -> UsageStepResult da dAlt (subCtxRefl da)
applyOrdUsage q (x : xs) kos es dAlt (FUsTy dr) = applyOrdUsage q xs kos es (utAppAt x dAlt) dr
applyOrdUsage q (x : xs) kos es dAlt (FUsTyK dr) = applyOrdUsage q xs kos es (utAppAt x dAlt) dr
applyOrdUsage q (x : xs) kos es dAlt (FUsTyArr dr) = applyOrdUsage q xs kos es (utAppAt x dAlt) dr
applyOrdUsage q xs (ko : kos) es dAlt (FUsCo dr) = applyOrdUsage q xs kos es (applyEvidenceUsage ko dAlt) dr
applyOrdUsage q xs kos (_ : es) dAlt (FUsTm (Is m) de dr) =
    let lde = usageOkLen de
        ldr = fieldsUsageOkLen dr
        lalt = usageOkLen dAlt
        lScM = scaleCtxLen m lde
        l12 = sameLenTrans (sameLenSym lScM) ldr
        dNext = UApp (Is (mMul q m)) dAlt de
     in case (sameLenR lde, sameLenR ldr, sameLenR lalt) of
            (Is deltaE, Is deltaR, Is deltaAlt) ->
                case applyOrdUsage q xs kos es dNext dr of
                    UsageStepResult dOut dOutDer subOut ->
                        let lScQdr = scaleCtxLen q ldr
                            lScQScM = scaleCtxLen q lScM
                            bfE = usageOkBF de
                            bfR = fieldsUsageOkBF dr
                            step1 =
                                subCtxAdd
                                    (subCtxRefl (scaleCtx q deltaR))
                                    (subCtxAdd (subCtxRefl deltaAlt) (subCtxScaleUMulAssocBF q m bfE))
                            lA = sameLenTrans (sameLenSym lScQdr) lalt
                            lB = sameLenTrans (sameLenSym lalt) lScQScM
                            subRearrange =
                                case addCtxRearrange3 lA lB of
                                    Refl ->
                                        subCtxAdd
                                            (subCtxScaleAddDistRev q l12 (scaleCtxBF m bfE) bfR)
                                            (subCtxRefl deltaAlt)
                         in UsageStepResult dOut dOutDer (subCtxTrans subOut (subCtxTrans step1 subRearrange))
applyOrdUsage q xs kos (_ : es) dAlt (FUsPrim (Is m) de dr) =
    let lde = usageOkLen de
        ldr = fieldsUsageOkLen dr
        lalt = usageOkLen dAlt
        lScM = scaleCtxLen m lde
        l12 = sameLenTrans (sameLenSym lScM) ldr
        deThunk = ulamAt TMatchability (usageShift Zero (LETerm LBase) de) subUsageZeroMany
        dNext = UApp (Is (mMul q m)) dAlt deThunk
     in case (sameLenR lde, sameLenR ldr, sameLenR lalt) of
            (Is deltaE, Is deltaR, Is deltaAlt) ->
                case applyOrdUsage q xs kos es dNext dr of
                    UsageStepResult dOut dOutDer subOut ->
                        let lScQdr = scaleCtxLen q ldr
                            lScQScM = scaleCtxLen q lScM
                            bfE = usageOkBF de
                            bfR = fieldsUsageOkBF dr
                            step1 =
                                subCtxAdd
                                    (subCtxRefl (scaleCtx q deltaR))
                                    (subCtxAdd (subCtxRefl deltaAlt) (subCtxScaleUMulAssocBF q m bfE))
                            lA = sameLenTrans (sameLenSym lScQdr) lalt
                            lB = sameLenTrans (sameLenSym lalt) lScQScM
                            subRearrange =
                                case addCtxRearrange3 lA lB of
                                    Refl ->
                                        subCtxAdd
                                            (subCtxScaleAddDistRev q l12 (scaleCtxBF m bfE) bfR)
                                            (subCtxRefl deltaAlt)
                         in UsageStepResult dOut dOutDer (subCtxTrans subOut (subCtxTrans step1 subRearrange))

-- | Reverse distributivity for 'BotFreeCtx': @p·d1 + p·d2 <= p·(d1 + d2)@.
subUsageScaleAddDistRevBF ::
    foreach (p :: Mult) (u :: Usage) (v :: Usage) ->
    BotFree u ->
    BotFree v ->
    SubUsage (uAdd (uScale p u) (uScale p v)) (uScale p (uAdd u v))
subUsageScaleAddDistRevBF p _ _ b1 b2 = case b1 of
    BFZero -> case b2 of
        BFZero -> case uScaleZeroEq p of Refl -> SUZero
        BFMult _ -> case uScaleZeroEq p of
            Refl -> case p of
                MOne -> SUMult SMRefl
                MMany -> SUMult SMRefl
                MVar _ -> SUMult SMRefl
                MMul _ _ -> SUMult SMRefl
    BFMult _ -> case b2 of
        BFZero -> case uScaleZeroEq p of
            Refl -> case p of
                MOne -> SUMult SMRefl
                MMany -> SUMult SMRefl
                MVar _ -> SUMult SMRefl
                MMul _ _ -> SUMult SMRefl
        BFMult _ -> case p of
            MOne -> SUMult SMRefl
            MMany -> SUMult SMRefl
            MVar _ -> SUMult SMRefl
            MMul _ _ -> SUMult SMRefl

-- | Pointwise reverse distributivity: @p·d1 + p·d2 <= p·(d1 + d2)@ on 'BotFreeCtx'.
subCtxScaleAddDistRev ::
    foreach (p :: Mult) ->
    SameLen d1 d2 ->
    BotFreeCtx d1 ->
    BotFreeCtx d2 ->
    SubCtx (addCtx (scaleCtx p d1) (scaleCtx p d2)) (scaleCtx p (addCtx d1 d2))
subCtxScaleAddDistRev _ SameLenNil BFCNil BFCNil = SCNil
subCtxScaleAddDistRev p (SameLenCons u v l) (BFCCons _ b1 r1) (BFCCons _ b2 r2) =
    SCCons
        (uAdd (uScale p u) (uScale p v))
        (uScale p (uAdd u v))
        (subUsageScaleAddDistRevBF p u v b1 b2)
        (subCtxScaleAddDistRev p l r1 r2)

-- | Extract the @i@-th alternative from 'AltsUsageOk' with @SubCtx dAlt delta@.
lookupAltUsage ::
    Lookup cs i (MkLinCon ord fs) ->
    Lookup alts i alt ->
    AltsUsageOk lsig env q cs alts r delta ->
    UsageStepResult lsig env alt (altLTy q ord fs r) delta
lookupAltUsage lc la da = case da of
    AUsEmpty _ _ -> case lc of {}
    AUsOne d -> case lc of
        LHere -> case la of
            LHere -> case sameLenR (usageOkLen d) of
                Is da' -> UsageStepResult da' d (subCtxRefl da')
        LThere lc' -> case lc' of {}
    AUsCons d dr -> case lc of
        LHere -> case la of
            LHere -> case sameLenR (usageOkLen d) of
                Is da' ->
                    let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsUsageOkLen dr)
                     in UsageStepResult da' d (subCtxSupL l)
        LThere lc' -> case la of
            LThere la' ->
                let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsUsageOkLen dr)
                 in case lookupAltUsage lc' la' dr of
                        UsageStepResult dAlt dAltDer sub ->
                            UsageStepResult dAlt dAltDer (subCtxTrans sub (subCtxSupR l))

-- | Extract the @i@-th alternative from 'AltsRUsageOk' with @SubCtx dAlt delta@.
lookupAltRUsage ::
    Lookup cs i (MkLinCon ord fs) ->
    Lookup alts i alt ->
    AltsRUsageOk lsig env q cs alts r delta ->
    UsageStepResult lsig env alt (altRLTy q ord fs r) delta
lookupAltRUsage lc la da = case da of
    ARUsEmpty _ _ -> case lc of {}
    ARUsOne d -> case lc of
        LHere -> case la of
            LHere -> case sameLenR (usageOkLen d) of
                Is da' -> UsageStepResult da' d (subCtxRefl da')
        LThere lc' -> case lc' of {}
    ARUsCons d dr -> case lc of
        LHere -> case la of
            LHere -> case sameLenR (usageOkLen d) of
                Is da' ->
                    let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsRUsageOkLen dr)
                     in UsageStepResult da' d (subCtxSupL l)
        LThere lc' -> case la of
            LThere la' ->
                let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsRUsageOkLen dr)
                 in case lookupAltRUsage lc' la' dr of
                        UsageStepResult dAlt dAltDer sub ->
                            UsageStepResult dAlt dAltDer (subCtxTrans sub (subCtxSupR l))

-- | Extract the selected literal branch from 'LitAltsUsageOk'.
data LitBranchPicked lsig env q chosen r delta where
    LitBranchPicked ::
        foreach (d0 :: Usage) (dArm :: UsageCtx) ->
        UsageOk lsig (LETerm LBase : env) chosen r (d0 : dArm) ->
        SubUsage d0 (UMult q) ->
        SubCtx dArm delta ->
        LitBranchPicked lsig env q chosen r delta

-- | Look up @branchAt idx arms def@ inside 'LitAltsUsageOk'.
branchAtLitUsage ::
    foreach (idx :: Maybe Nat) (arms :: List Expr) (def :: Expr) ->
    LitAltsUsageOk lsig env q (appendDef arms def) r delta ->
    LitBranchPicked lsig env q (branchAt idx arms def) r delta
branchAtLitUsage idx arms def da = case idx of
    Nothing -> case arms of
        [] -> case da of
            LUsNil d sub0 -> case usageOkLen d of
                SameLenCons _ u0 ld -> case sameLenR ld of
                    Is dArm -> LitBranchPicked u0 dArm d sub0 (subCtxRefl dArm)
        _ : rest -> case rest of
            [] -> case da of
                LUsCons d _ dr -> case usageOkLen d of
                    SameLenCons _ _ ld ->
                        let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
                         in case branchAtLitUsage Nothing [] def dr of
                                LitBranchPicked u0 dArm dPicked sub0 sub ->
                                    LitBranchPicked u0 dArm dPicked sub0 (subCtxTrans sub (subCtxSupR l))
            _ : _ -> case da of
                LUsCons d _ dr -> case usageOkLen d of
                    SameLenCons _ _ ld ->
                        let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
                         in case branchAtLitUsage Nothing rest def dr of
                                LitBranchPicked u0 dArm dPicked sub0 sub ->
                                    LitBranchPicked u0 dArm dPicked sub0 (subCtxTrans sub (subCtxSupR l))
    Just k -> case arms of
        [] -> case da of
            LUsNil d sub0 -> case usageOkLen d of
                SameLenCons _ u0 ld -> case sameLenR ld of
                    Is dArm -> LitBranchPicked u0 dArm d sub0 (subCtxRefl dArm)
        _ : rest -> case k of
            Zero -> case rest of
                [] -> case da of
                    LUsCons d sub0 dr -> case usageOkLen d of
                        SameLenCons _ u0 ld -> case sameLenR ld of
                            Is dArm ->
                                let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
                                 in LitBranchPicked u0 dArm d sub0 (subCtxSupL l)
                _ : _ -> case da of
                    LUsCons d sub0 dr -> case usageOkLen d of
                        SameLenCons _ u0 ld -> case sameLenR ld of
                            Is dArm ->
                                let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
                                 in LitBranchPicked u0 dArm d sub0 (subCtxSupL l)
            Succ n -> case rest of
                [] -> case da of
                    LUsCons d _ dr -> case usageOkLen d of
                        SameLenCons _ _ ld ->
                            let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
                             in case branchAtLitUsage (Just n) [] def dr of
                                    LitBranchPicked u0 dArm dPicked sub0 sub ->
                                        LitBranchPicked u0 dArm dPicked sub0 (subCtxTrans sub (subCtxSupR l))
                _ : _ -> case da of
                    LUsCons d _ dr -> case usageOkLen d of
                        SameLenCons _ _ ld ->
                            let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
                             in case branchAtLitUsage (Just n) rest def dr of
                                    LitBranchPicked u0 dArm dPicked sub0 sub ->
                                        LitBranchPicked u0 dArm dPicked sub0 (subCtxTrans sub (subCtxSupR l))

-- | Stepping a strict primitive constructor field preserves 'FieldsUsageOk'.
fieldStepUsage ::
    foreach (sig :: Sig) (es :: List Expr) ->
    FieldStep ELit (PrimFieldReduction sig g) ord es fs ->
    FieldsUsageOk lsig env ord xs kos linfs es delta ->
    FieldsSubstResult lsig env ord xs kos linfs fs delta
fieldStepUsage sig es fstp dfs = case fstp of
    FieldHere pfr -> case es of
        e : _ -> case dfs of
            FUsPrim (Is m) de dr -> case sameLenR (fieldsUsageOkLen dr) of
                Is deltaR -> case pfr of
                    FieldReduces st -> case usageStep sig e st de of
                        UsageStepResult dE' de' subE ->
                            FieldsSubstResult
                                (addCtx (scaleCtx m dE') deltaR)
                                (FUsPrim (Is m) de' dr)
                                (subCtxAdd (subCtxScaleBF m m (usageOkBF de') SMRefl subE) (subCtxRefl deltaR))
                    FieldDropsCast _ -> case de of
                        UCastR deInner -> case sameLenR (usageOkLen deInner) of
                            Is deltaE ->
                                FieldsSubstResult
                                    (addCtx (scaleCtx m deltaE) deltaR)
                                    (FUsPrim (Is m) deInner dr)
                                    (subCtxRefl (addCtx (scaleCtx m deltaE) deltaR))
    FieldPastPrim rest -> case es of
        _ : es' -> case dfs of
            FUsPrim (Is m) de dr -> case sameLenR (usageOkLen de) of
                Is deltaE -> case fieldStepUsage sig es' rest dr of
                    FieldsSubstResult dR' dr' subR ->
                        FieldsSubstResult
                            (addCtx (scaleCtx m deltaE) dR')
                            (FUsPrim (Is m) de dr')
                            (subCtxAdd (subCtxRefl (scaleCtx m deltaE)) subR)
    FieldPastLazy LazyTm rest -> case dfs of
        FUsTm (Is m) de dr -> case es of
            _ : es' -> case sameLenR (usageOkLen de) of
                Is deltaE -> case fieldStepUsage sig es' rest dr of
                    FieldsSubstResult dR' dr' subR ->
                        FieldsSubstResult
                            (addCtx (scaleCtx m deltaE) dR')
                            (FUsTm (Is m) de dr')
                            (subCtxAdd (subCtxRefl (scaleCtx m deltaE)) subR)
    FieldPastErased er rest -> case er of
        EraseTy -> case dfs of
            FUsTy dr -> case fieldStepUsage sig es rest dr of
                FieldsSubstResult d' dr' sub -> FieldsSubstResult d' (FUsTy dr') sub
        EraseTyK -> case dfs of
            FUsTyK dr -> case fieldStepUsage sig es rest dr of
                FieldsSubstResult d' dr' sub -> FieldsSubstResult d' (FUsTyK dr') sub
        EraseTyArr -> case dfs of
            FUsTyArr dr -> case fieldStepUsage sig es rest dr of
                FieldsSubstResult d' dr' sub -> FieldsSubstResult d' (FUsTyArr dr') sub
        EraseCo -> case dfs of
            FUsCo dr -> case fieldStepUsage sig es rest dr of
                FieldsSubstResult d' dr' sub -> FieldsSubstResult d' (FUsCo dr') sub

-- | Pushing a nominal cast into constructor fields ('kpushEs') preserves 'FieldsUsageOk' identically.
kpushEsUsage ::
    foreach (slots :: List Slot) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    FieldsUsageOk lsig env (slotOrder slots) xs kos fs es delta ->
    FieldsUsageOk lsig env (slotOrder slots) (kpushXs slots c xs kos es) (kpushKos slots c xs kos es) fs (kpushEs slots c xs kos es) delta
kpushEsUsage slots c xs kos es dfs = case slots of
    [] -> case dfs of
        FUsNil (Is env) -> FUsNil (Is env)
    sl : slots' -> case sl of
        SEx k -> case k of
            KType -> case dfs of
                FUsTy dr -> case xs of
                    x : xs' -> FUsTy (kpushEsUsage slots' (CoInst c (CoRefl x)) xs' kos es dr)
            KUnboxed _ -> case dfs of
                FUsTy dr -> case xs of
                    x : xs' -> FUsTy (kpushEsUsage slots' (CoInst c (CoRefl x)) xs' kos es dr)
            KTy _ -> case dfs of
                FUsTyK dr -> case xs of
                    x : xs' -> FUsTyK (kpushEsUsage slots' (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs' kos es dr)
            KFun _ _ _ -> case dfs of
                FUsTyArr dr -> case xs of
                    x : xs' -> FUsTyArr (kpushEsUsage slots' (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs' kos es dr)
            KCoFun _ _ _ -> case dfs of
                FUsTyArr dr -> case xs of
                    x : xs' -> FUsTyArr (kpushEsUsage slots' (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs' kos es dr)
        SEq _ -> case dfs of
            FUsCo dr -> case kos of
                ko : kos' -> FUsCo (kpushEsUsage slots' (kpushNextEq c ko) xs kos' es dr)
        SEqR _ -> case dfs of
            FUsCo dr -> case kos of
                _ : kos' -> FUsCo (kpushEsUsage slots' (CoCod (CoCod c)) xs kos' es dr)
        SSizeOrd _ _ _ _ -> case dfs of
            FUsCo dr -> case kos of
                _ : kos' -> FUsCo (kpushEsUsage slots' (CoSizeArrCod c) xs kos' es dr)
        SPrimField _ -> case dfs of
            FUsPrim (Is m) de dr -> case es of
                _ : es' -> FUsPrim (Is m) de (kpushEsUsage slots' c xs kos es' dr)
        SField _ _ -> case dfs of
            FUsTm (Is m) de dr -> case es of
                e : es' -> FUsTm (Is m) (UCast de) (kpushEsUsage slots' (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es' dr)

-- | Pushing a representational cast into constructor fields ('pushEsOrdR') preserves 'FieldsUsageOk' identically.
pushEsOrdRUsage ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (xs0 :: List Ty) (kos0 :: List RArg) (es0 :: List Expr) ->
    FieldsUsageOk lsig env ord xs kos fs es delta ->
    FieldsUsageOk lsig env ord (pushXsOrdR ord j rco xs k xs0 kos0 es0) (pushKosOrdR ord j rco xs0 k kos es kos0 es0) fs (pushEsOrdR ord j rco xs0 k kos es kos0 es0) delta
pushEsOrdRUsage ord j rco xs k kos es xs0 kos0 es0 dfs = case dfs of
    FUsNil (Is env) -> FUsNil (Is env)
    FUsTy dr -> case ord of
        TagTy : ord' -> case xs of
            _ : xs' -> FUsTy (pushEsOrdRUsage ord' j rco xs' k kos es xs0 kos0 es0 dr)
    FUsTyK dr -> case ord of
        TagTyK : ord' -> case xs of
            _ : xs' -> FUsTyK (pushEsOrdRUsage ord' j rco xs' (Succ k) kos es xs0 kos0 es0 dr)
    FUsTyArr dr -> case ord of
        TagTyArr : ord' -> case xs of
            _ : xs' -> FUsTyArr (pushEsOrdRUsage ord' j rco xs' (Succ k) kos es xs0 kos0 es0 dr)
    FUsCo dr -> case ord of
        TagCo : ord' -> case kos of
            _ : kos' -> FUsCo (pushEsOrdRUsage ord' j rco xs (Succ (Succ k)) kos' es xs0 kos0 es0 dr)
    FUsTm (Is m) de dr -> case ord of
        TagTm : ord' -> case es of
            _ : es' -> FUsTm (Is m) (UCastR de) (pushEsOrdRUsage ord' j rco xs (Succ k) kos es' xs0 kos0 es0 dr)
    FUsPrim (Is m) de dr -> case ord of
        TagPrim : ord' -> case es of
            _ : es' -> FUsPrim (Is m) de (pushEsOrdRUsage ord' j rco xs (Succ k) kos es' xs0 kos0 es0 dr)

-- | Call-by-name usage preservation across all rules of "DHCore.Dep.Typing.Step".
usageStep ::
    foreach (sig :: Sig) (e :: Expr) ->
    Step sig g e e' ->
    UsageOk lsig env e a delta ->
    UsageStepResult lsig env e' a delta
usageStep sig e st d = case st of
    SConField fstp -> case e of
        ECon _ _ _ _ _ _ es -> case d of
            UCon ld li dfs -> case fieldStepUsage sig es fstp dfs of
                FieldsSubstResult d' dfs' sub -> UsageStepResult d' (UCon ld li dfs') sub
    SBeta -> case e of
        EApp _ arg -> case d of
            UApp (Is pm) (ULam db sub0) da -> case (usageOkLen db, usageOkBF db, sameLenR (usageOkLen da)) of
                (SameLenCons _ d0 lb, BFCCons _ b0 _, Is deltaA) -> case sameLenR lb of
                    Is deltaB -> case usageSubstTerm Zero (termRepl arg) LHere da db of
                        UsageSubstResult d' d'Der sub -> case scaleUCtxMultEq pm deltaA of
                            Refl ->
                                UsageStepResult
                                    d'
                                    d'Der
                                    (subCtxTrans sub (subCtxAdd (subCtxRefl deltaB) (subCtxScaleUBF d0 (UMult pm) b0 (usageOkBF da) sub0 (subCtxRefl deltaA))))
    SBetaR -> case e of
        EApp _ arg -> case d of
            UApp (Is pm) (ULamR db sub0) da -> case (usageOkLen db, usageOkBF db, sameLenR (usageOkLen da)) of
                (SameLenCons _ d0 lb, BFCCons _ b0 _, Is deltaA) -> case sameLenR lb of
                    Is deltaB -> case usageSubstTerm Zero (termRepl arg) LHere da db of
                        UsageSubstResult d' d'Der sub -> case scaleUCtxMultEq pm deltaA of
                            Refl ->
                                UsageStepResult
                                    d'
                                    d'Der
                                    (subCtxTrans sub (subCtxAdd (subCtxRefl deltaB) (subCtxScaleUBF d0 (UMult pm) b0 (usageOkBF da) sub0 (subCtxRefl deltaA))))
    STBeta -> case e of
        ETApp _ t -> case d of
            UTApp (UTLam db _) -> case usageSubstIrrel Zero (typeRepl t) LHere db of
                UsageSubstResult d' d'Der sub -> UsageStepResult d' d'Der sub
    SCoBeta -> case e of
        ECoApp _ co -> case d of
            UCoApp (UCoLam db _) -> case usageSubstIrrel Zero (coerRepl co) LHere db of
                UsageSubstResult d' d'Der sub -> UsageStepResult d' d'Der sub
    SCoBetaR -> case e of
        ECoAppR _ rco -> case d of
            UCoAppR (UCoLamR db _) -> case usageSubstIrrel Zero (repRepl rco) LHere db of
                UsageSubstResult d' d'Der sub -> UsageStepResult d' d'Der sub
    SAppL st' -> case e of
        EApp f _ -> case d of
            UApp (Is pm) df da -> case usageStep sig f st' df of
                UsageStepResult df' dfD subF -> case sameLenR (usageOkLen da) of
                    Is deltaA -> UsageStepResult (addCtx df' (scaleCtx pm deltaA)) (UApp (Is pm) dfD da) (subCtxAdd subF (subCtxRefl (scaleCtx pm deltaA)))
    STAppL st' -> case e of
        ETApp e0 _ -> case d of
            UTApp de -> case usageStep sig e0 st' de of
                UsageStepResult d' de' sub -> UsageStepResult d' (UTApp de') sub
    SCoAppL st' -> case e of
        ECoApp f _ -> case d of
            UCoApp df -> case usageStep sig f st' df of
                UsageStepResult d' df' sub -> UsageStepResult d' (UCoApp df') sub
    SCoAppLR st' -> case e of
        ECoAppR f _ -> case d of
            UCoAppR df -> case usageStep sig f st' df of
                UsageStepResult d' df' sub -> UsageStepResult d' (UCoAppR df') sub
    SUnpack _ -> case e of
        EUnpack _ schema p _ _ -> case d of
            UUnpack (Is q) dp db sub0 _ -> case (usageOkLen db, usageOkBF db) of
                (SameLenCons _ d0 (SameLenCons _ _ lb), BFCCons _ _ _) -> case (sameLenR lb, sameLenR (usageOkLen dp)) of
                    (Is _, Is deltaP) ->
                        let wRepl = typeRepl (THidden p)
                            pRepl = termRepl (EPrivateField schema p p)
                         in case usageSubstIrrel (Succ Zero) (shiftRepl Zero wRepl) (LThere LHere) db of
                                UsageSubstResult dRes_ db1D (SCCons _ _ h0 subB1) -> case dRes_ of
                                    d0' : _ ->
                                        case usageOkBF db1D of
                                            BFCCons _ b0' _ ->
                                                case usageSubstTerm Zero pRepl LHere (UPrivateField dp) db1D of
                                                    UsageSubstResult d' d'Der sub2 -> case scaleUCtxMultEq q deltaP of
                                                        Refl ->
                                                            let subD0 = subUsageTrans d0 h0 sub0
                                                                subAll = subCtxTrans sub2 (subCtxAdd subB1 (subCtxScaleUBF d0' (UMult q) b0' (usageOkBF dp) subD0 (subCtxRefl deltaP)))
                                                             in UsageStepResult d' d'Der subAll
    SSuspendScrut st' -> case e of
        EPrivateField _ _ cur -> case d of
            UPrivateField dc -> case usageStep sig cur st' dc of
                UsageStepResult d' d'Der sub -> UsageStepResult d' (UPrivateField d'Der) sub
    SSuspendPack _ _ -> case d of
        UPrivateField (UPack de) -> case sameLenR (usageOkLen de) of
            Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SSuspendCast _ _ _ -> case d of
        UPrivateField (UCastR (UPack de)) -> case sameLenR (usageOkLen de) of
            Is delta -> UsageStepResult delta (UCastR (UCastR de)) (subCtxRefl delta)
    SObservedScrut st' -> case e of
        EObservedCase _ _ p _ _ -> case d of
            UObservedCase (Is q) (Is d0) ld dorig dp da sub1 -> case (altsUsageOkLen da, sameLenR (usageOkLen dorig)) of
                (SameLenCons _ _ (SameLenCons _ _ la), Is deltaOrig) -> case sameLenR la of
                    Is deltaA -> case usageStep sig p st' dp of
                        UsageStepResult dp' dpD subP ->
                            UsageStepResult
                                (addCtx (scaleCtx q dp') (addCtx deltaA (scaleUCtx d0 deltaOrig)))
                                (UObservedCase (Is q) (Is d0) ld dorig dpD da sub1)
                                (subCtxAdd (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) (subCtxRefl (addCtx deltaA (scaleUCtx d0 deltaOrig))))
    SObservedPack _ -> case e of
        EObservedCase schema orig cur _ _ -> case cur of
            EPack _ w _ -> case d of
                UObservedCase (Is q) (Is d0) ld dorig (UPack de) da _ -> case (altsUsageOkLen da, sameLenR (usageOkLen de), sameLenR (usageOkLen dorig)) of
                    (SameLenCons _ _ (SameLenCons _ _ _), Is deltaE, Is deltaOrig) ->
                        let wRepl = typeRepl w
                            obsRepl = termRepl (EObservedField schema orig cur)
                         in case altsUsageSubstIrrel (Succ Zero) (shiftRepl Zero wRepl) (LThere LHere) da of
                                AltsSubstResult dRes_ da1D (SCCons _ _ h0 subA1) -> case dRes_ of
                                    d0' : _ ->
                                        case altsUsageOkBF da1D of
                                            BFCCons _ b0' _ ->
                                                case altsUsageSubstTerm Zero obsRepl LHere (UObservedField dorig) da1D of
                                                    AltsSubstResult da' daD subA2 ->
                                                        let subTail = subCtxTrans subA2 (subCtxAdd subA1 (subCtxScaleUBF d0' d0 b0' (usageOkBF dorig) h0 (subCtxRefl deltaOrig)))
                                                         in UsageStepResult (addCtx (scaleCtx q deltaE) da') (UCase (Is q) ld de daD) (subCtxAdd (subCtxRefl (scaleCtx q deltaE)) subTail)
    SObservedCast _ _ -> case e of
        EObservedCase schema orig cur _ _ -> case schema of
            TExists _ k2 _ -> case cur of
                ECastR pkg co -> case pkg of
                    EPack inner w _ -> case inner of
                        TExists _ k1 _ -> case d of
                            UObservedCase (Is q) (Is d0) ld dorig (UCastR (UPack de)) da _ -> case (sameLenR (usageOkLen de), sameLenR (usageOkLen dorig)) of
                                (Is deltaE, Is deltaOrig) ->
                                    let w2 = adjustPackWitness k2 w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co)
                                        wRepl = typeRepl w2
                                        obsRepl = termRepl (EObservedField schema orig cur)
                                     in case altsUsageSubstIrrel (Succ Zero) (shiftRepl Zero wRepl) (LThere LHere) da of
                                            AltsSubstResult dRes_ da1D (SCCons _ _ h0 subA1) -> case dRes_ of
                                                d0' : _ ->
                                                    case altsUsageOkBF da1D of
                                                        BFCCons _ b0' _ ->
                                                            case altsUsageSubstTerm Zero obsRepl LHere (UObservedField dorig) da1D of
                                                                AltsSubstResult da' daD subA2 ->
                                                                    let subTail = subCtxTrans subA2 (subCtxAdd subA1 (subCtxScaleUBF d0' d0 b0' (usageOkBF dorig) h0 (subCtxRefl deltaOrig)))
                                                                     in UsageStepResult (addCtx (scaleCtx q deltaE) da') (UCase (Is q) ld (UCastR de) daD) (subCtxAdd (subCtxRefl (scaleCtx q deltaE)) subTail)
    SObservedFieldScrut st' -> case e of
        EObservedField _ cur _ -> case d of
            UObservedField dc -> case usageStep sig cur st' dc of
                UsageStepResult d' d'Der sub -> UsageStepResult d' (UObservedField d'Der) sub
    SObservedFieldPack _ -> case d of
        UObservedField (UPack de) -> case sameLenR (usageOkLen de) of
            Is delta -> UsageStepResult delta de (subCtxRefl delta)
    SObservedFieldCast _ _ -> case d of
        UObservedField (UCastR (UPack de)) -> case sameLenR (usageOkLen de) of
            Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SNestedScrut st' -> case e of
        EUnpackNested _ p _ _ -> case d of
            UUnpackNested (Is q) ld dp da sub0 sub1 -> case altsUsageOkLen da of
                SameLenCons _ _ (SameLenCons _ _ la) -> case sameLenR la of
                    Is deltaA -> case usageStep sig p st' dp of
                        UsageStepResult dp' dpD subP ->
                            UsageStepResult (addCtx (scaleCtx q dp') deltaA) (UUnpackNested (Is q) ld dpD da sub0 sub1) (subCtxAdd (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) (subCtxRefl deltaA))
    SNestedPack _ -> case e of
        EUnpackNested _ pkg _ _ -> case pkg of
            EPack _ w _ -> case d of
                UUnpackNested (Is q) ld (UPack de) da sub0 _ -> case sameLenR (usageOkLen de) of
                    Is deltaE -> case altsUsageSubstIrrel (Succ Zero) (shiftRepl Zero (typeRepl w)) (LThere LHere) da of
                        AltsSubstResult dRes_ daD (SCCons _ u0 h0 subA) -> case dRes_ of
                            _ : da' ->
                                UsageStepResult (addCtx (scaleCtx q deltaE) da') (UUnpackCase (Is q) ld de daD (subUsageTrans u0 h0 sub0)) (subCtxAdd (subCtxRefl (scaleCtx q deltaE)) subA)
    SNestedCast _ _ -> case e of
        EUnpackNested schema cur _ _ -> case schema of
            TExists _ k2 _ -> case cur of
                ECastR pkg co -> case pkg of
                    EPack inner w _ -> case inner of
                        TExists _ k1 _ -> case d of
                            UUnpackNested (Is q) ld (UCastR (UPack de)) da sub0 _ -> case sameLenR (usageOkLen de) of
                                Is deltaE ->
                                    let w2 = adjustPackWitness k2 w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co)
                                     in case altsUsageSubstIrrel (Succ Zero) (shiftRepl Zero (typeRepl w2)) (LThere LHere) da of
                                            AltsSubstResult dRes_ daD (SCCons _ u0 h0 subA) -> case dRes_ of
                                                _ : da' ->
                                                    UsageStepResult (addCtx (scaleCtx q deltaE) da') (UUnpackCase (Is q) ld (UCastR de) daD (subUsageTrans u0 h0 sub0)) (subCtxAdd (subCtxRefl (scaleCtx q deltaE)) subA)
    SOpenCaseScrut st' -> case e of
        EUnpackCase _ p _ _ -> case d of
            UUnpackCase (Is q) ld dp da sub0 -> case altsUsageOkLen da of
                SameLenCons _ _ la -> case sameLenR la of
                    Is deltaA -> case usageStep sig p st' dp of
                        UsageStepResult dp' dpD subP ->
                            UsageStepResult (addCtx (scaleCtx q dp') deltaA) (UUnpackCase (Is q) ld dpD da sub0) (subCtxAdd (subCtxScaleBF q q (usageOkBF dpD) SMRefl subP) (subCtxRefl deltaA))
    SOpenCasePack _ -> case e of
        EUnpackCase _ pkg _ _ -> case pkg of
            EPack _ w _ -> case d of
                UUnpackCase (Is q) ld (UPack de) da _ -> case sameLenR (usageOkLen de) of
                    Is deltaE -> case altsUsageSubstIrrel Zero (typeRepl w) LHere da of
                        AltsSubstResult da' daD subA ->
                            UsageStepResult (addCtx (scaleCtx q deltaE) da') (UCase (Is q) ld de daD) (subCtxAdd (subCtxRefl (scaleCtx q deltaE)) subA)
    SOpenCaseCast _ _ -> case e of
        EUnpackCase schema cur _ _ -> case schema of
            TExists _ k2 _ -> case cur of
                ECastR pkg co -> case pkg of
                    EPack inner w _ -> case inner of
                        TExists _ k1 _ -> case d of
                            UUnpackCase (Is q) ld (UCastR (UPack de)) da _ -> case sameLenR (usageOkLen de) of
                                Is deltaE ->
                                    let w2 = adjustPackWitness k2 w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co)
                                     in case altsUsageSubstIrrel Zero (typeRepl w2) LHere da of
                                            AltsSubstResult da' daD subA ->
                                                UsageStepResult (addCtx (scaleCtx q deltaE) da') (UCase (Is q) ld (UCastR de) daD) (subCtxAdd (subCtxRefl (scaleCtx q deltaE)) subA)
    SUnpackPack -> case e of
        EUnpackPack _ _ w payload _ -> case d of
            UUnpackPack (Is q) dp db sub0 _ -> case (usageOkLen db, usageOkBF db) of
                (SameLenCons _ d0 (SameLenCons _ _ _), BFCCons _ _ _) -> case sameLenR (usageOkLen dp) of
                    Is deltaP -> case usageSubstIrrel (Succ Zero) (shiftRepl Zero (typeRepl w)) (LThere LHere) db of
                        UsageSubstResult dRes_ db1D (SCCons _ _ h0 subB1) -> case dRes_ of
                            d0' : _ ->
                                case usageOkBF db1D of
                                    BFCCons _ b0' _ ->
                                        case usageSubstTerm Zero (termRepl payload) LHere dp db1D of
                                            UsageSubstResult d' d'Der sub2 -> case scaleUCtxMultEq q deltaP of
                                                Refl ->
                                                    let subD0 = subUsageTrans d0 h0 sub0
                                                     in UsageStepResult d' d'Der (subCtxTrans sub2 (subCtxAdd subB1 (subCtxScaleUBF d0' (UMult q) b0' (usageOkBF dp) subD0 (subCtxRefl deltaP))))
    SPackCong st' -> case e of
        EPack _ _ e0 -> case d of
            UPack de -> case usageStep sig e0 st' de of
                UsageStepResult d' de' sub -> UsageStepResult d' (UPack de') sub
    SSubMultRefl -> case d of
        USubMult SLTCRefl de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta de (subCtxRefl delta)
    SSubMultTrans -> case d of
        USubMult (SLTCTrans _ s1 s2) de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (USubMult s2 (USubMult s1 de)) (subCtxRefl delta)
    SSubMultCong _ st' -> case e of
        ESubMult e0 _ -> case d of
            USubMult s de -> case usageStep sig e0 st' de of
                UsageStepResult d' de' sub -> UsageStepResult d' (USubMult s de') sub
    SSubMultAppOne _ -> case d of
        UApp (Is pm) (USubMult (SLTCOne subOnePm) dv) da -> case (sameLenR (usageOkLen dv), sameLenR (usageOkLen da)) of
            (Is deltaV, Is deltaA) ->
                UsageStepResult
                    (addCtx deltaV (scaleCtx MOne deltaA))
                    (UApp (Is MOne) dv da)
                    (subCtxAdd (subCtxRefl deltaV) (subCtxScaleBF MOne pm (usageOkBF da) subOnePm (subCtxRefl deltaA)))
    SSubMultAppArr _ -> case d of
        UApp (Is pm) (USubMult (SLTCArr s1 s2) dv) da -> case sameLenR (usageOkLen d) of
            Is delta -> UsageStepResult delta (USubMult s2 (UApp (Is pm) dv (USubMult s1 da))) (subCtxRefl delta)
    SSubMultTApp _ -> case e of
        ETApp _ t -> case d of
            UTApp (USubMult (SLTCAll s) dv) -> case sameLenR (usageOkLen dv) of
                Is delta -> UsageStepResult delta (USubMult (subLTySubst Zero (typeRepl t) s) (UTApp dv)) (subCtxRefl delta)
    SSubMultAppPi _ -> case e of
        EApp _ arg -> case d of
            UApp (Is pm) (USubMult (SLTCPi s) dv) da -> case sameLenR (usageOkLen (UApp (Is pm) dv da)) of
                Is delta -> UsageStepResult delta (USubMult (subLTySubst Zero (termRepl arg) s) (UApp (Is pm) dv da)) (subCtxRefl delta)
    SCastCong _ st' -> case e of
        ECast e0 _ -> case d of
            UCast de -> case usageStep sig e0 st' de of
                UsageStepResult d' de' sub -> UsageStepResult d' (UCast de') sub
    SCastLam _ -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastMatch -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastMultOne -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastMultMany -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastMultMul -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastSolo -> case d of UCast de -> case de of {}
    SCastLit -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastPack _ -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastSubMult _ _ -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastCon _ _ _ -> case d of
        UCast de -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastTrans -> case d of
        UCast (UCast de) -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCast de) (subCtxRefl delta)
    SCastNomR -> case d of
        UCast (UCastR de) -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SPush (LookupAlg lsigD alg) lcsJ _ _ _ -> case e of
        ECast inner co -> case inner of
            ECon _ _ _ _ xs kos es -> case d of
                UCast (UCon ld li dfs) -> case alg of
                    AlgInd -> case lookupVal sig lsigD of
                        Is (MkDecl ks cs) -> case lookupVal cs lcsJ of
                            Is (MkCon slots) ->
                                let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                    dfs' = kpushEsUsage slots c0 xs kos es dfs
                                 in case sameLenR (fieldsUsageOkLen dfs') of
                                        Is delta -> UsageStepResult delta (UCon ld li dfs') (subCtxRefl delta)
                    AlgCo -> case lookupVal sig lsigD of
                        Is (MkCoDecl ks cs) -> case lookupVal cs lcsJ of
                            Is (MkCon slots) ->
                                let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                    dfs' = kpushEsUsage slots c0 xs kos es dfs
                                 in case sameLenR (fieldsUsageOkLen dfs') of
                                        Is delta -> UsageStepResult delta (UCon ld li dfs') (subCtxRefl delta)
    SCastRCong _ st' -> case e of
        ECastR e0 _ -> case d of
            UCastR de -> case usageStep sig e0 st' de of
                UsageStepResult d' de' sub -> UsageStepResult d' (UCastR de') sub
    SCastRNom -> case d of
        UCastR (UCast de) -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SCastRTrans -> case d of
        UCastR (UCastR de) -> case sameLenR (usageOkLen de) of Is delta -> UsageStepResult delta (UCastR de) (subCtxRefl delta)
    SPushRCon _ _ _ -> case e of
        ECastR inner rco -> case inner of
            ECon _ j _ ord xs kos es -> case d of
                UCastR (UCon ld li dfs) ->
                    let dfs' = pushEsOrdRUsage ord j rco xs Zero kos es xs kos es dfs
                     in case sameLenR (fieldsUsageOkLen dfs') of
                            Is delta -> UsageStepResult delta (UCon ld li dfs') (subCtxRefl delta)
    SPushRApp -> case d of
        UApp (Is pm) (UCastR df) da -> case sameLenR (usageOkLen (UApp (Is pm) df da)) of
            Is delta -> UsageStepResult delta (UCastR (UApp (Is pm) df (UCastR da))) (subCtxRefl delta)
    SPushRAppR -> case d of
        UApp (Is pm) (UCastR df) da -> case sameLenR (usageOkLen (UApp (Is pm) df da)) of
            Is delta -> UsageStepResult delta (UCastR (UApp (Is pm) df (UCastR da))) (subCtxRefl delta)
    SPushRAppSM _ _ -> case d of
        UApp (Is pm) (UCastR df) da -> case sameLenR (usageOkLen (UApp (Is pm) df da)) of
            Is delta -> UsageStepResult delta (UCastR (UApp (Is pm) df (UCastR da))) (subCtxRefl delta)
    SPushRAppCS _ -> case d of
        UApp _ (UCastR df) _ -> case df of {}
    SPushRTApp _ -> case d of
        UTApp (UCastR df) -> case sameLenR (usageOkLen df) of Is delta -> UsageStepResult delta (UCastR (UTApp df)) (subCtxRefl delta)
    SPushRTAppK _ -> case d of
        UTApp (UCastR df) -> case sameLenR (usageOkLen df) of Is delta -> UsageStepResult delta (UCastR (UTApp df)) (subCtxRefl delta)
    SPushRTAppArr _ _ -> case d of
        UTApp (UCastR df) -> case sameLenR (usageOkLen df) of Is delta -> UsageStepResult delta (UCastR (UTApp df)) (subCtxRefl delta)
    SPushRTAppSM _ _ -> case d of
        UTApp (UCastR df) -> case sameLenR (usageOkLen df) of Is delta -> UsageStepResult delta (UCastR (UTApp df)) (subCtxRefl delta)
    SPushRTAppKSM _ _ -> case d of
        UTApp (UCastR df) -> case sameLenR (usageOkLen df) of Is delta -> UsageStepResult delta (UCastR (UTApp df)) (subCtxRefl delta)
    SPushRTAppArrSM _ _ _ -> case d of
        UTApp (UCastR df) -> case sameLenR (usageOkLen df) of Is delta -> UsageStepResult delta (UCastR (UTApp df)) (subCtxRefl delta)
    SPushRCoApp -> case d of
        UCoApp (UCastR df) -> case sameLenR (usageOkLen df) of Is delta -> UsageStepResult delta (UCastR (UCoApp df)) (subCtxRefl delta)
    SPushRCoAppR -> case d of
        UCoAppR (UCastR df) -> case sameLenR (usageOkLen df) of Is delta -> UsageStepResult delta (UCastR (UCoAppR df)) (subCtxRefl delta)
    SCase _ lAlt -> case e of
        ECase _ scrut _ _ -> case scrut of
            ECon _ _ _ _ xs kos es -> case d of
                UCase (Is q) ld1 (UCon ld2 li dfs) da -> case lookupUnique ld1 ld2 of
                    Refl -> case lookupAltUsage li lAlt da of
                        UsageStepResult _ dAltDer subAlt -> case applyOrdUsage q xs kos es dAltDer dfs of
                            UsageStepResult dOut dOutDer subOut -> case sameLenR (fieldsUsageOkLen dfs) of
                                Is dFields -> UsageStepResult dOut dOutDer (subCtxTrans subOut (subCtxAdd (subCtxRefl (scaleCtx q dFields)) subAlt))
    SCaseMatchScrut st' -> case e of
        ECaseMatch scrut _ _ _ -> case d of
            UCaseMatch (Is q) ds dm du -> case (sameLenR (usageOkLen dm), sameLenR (usageOkLen du)) of
                (Is deltaM, Is deltaU) -> case usageStep sig scrut st' ds of
                    UsageStepResult ds' dsD subS ->
                        UsageStepResult (addCtx (scaleCtx q ds') (supCtx deltaM deltaU)) (UCaseMatch (Is q) dsD dm du) (subCtxAdd (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) (subCtxRefl (supCtx deltaM deltaU)))
    SCaseMatchM -> case d of
        UCaseMatch (Is q) (UMatch (Is env)) dm du ->
            let lmu = sameLenTrans (sameLenSym (usageOkLen dm)) (usageOkLen du)
             in case scaleZeroCtx q env of
                    Refl -> case addCtxZeroL (supCtxLen (usageOkLen dm) (usageOkLen du)) of
                        Refl -> case sameLenR (usageOkLen dm) of
                            Is deltaM -> UsageStepResult deltaM dm (subCtxSupL lmu)
    SCaseMatchU -> case d of
        UCaseMatch (Is q) (UMatch (Is env)) dm du ->
            let lmu = sameLenTrans (sameLenSym (usageOkLen dm)) (usageOkLen du)
             in case scaleZeroCtx q env of
                    Refl -> case addCtxZeroL (supCtxLen (usageOkLen dm) (usageOkLen du)) of
                        Refl -> case sameLenR (usageOkLen du) of
                            Is deltaU -> UsageStepResult deltaU du (subCtxSupR lmu)
    SCaseMatchCastM -> case d of
        UCaseMatch (Is q) (UCastR (UMatch (Is env))) dm du ->
            let lmu = sameLenTrans (sameLenSym (usageOkLen dm)) (usageOkLen du)
             in case scaleZeroCtx q env of
                    Refl -> case addCtxZeroL (supCtxLen (usageOkLen dm) (usageOkLen du)) of
                        Refl -> case sameLenR (usageOkLen dm) of
                            Is deltaM -> UsageStepResult deltaM dm (subCtxSupL lmu)
    SCaseMatchCastU -> case d of
        UCaseMatch (Is q) (UCastR (UMatch (Is env))) dm du ->
            let lmu = sameLenTrans (sameLenSym (usageOkLen dm)) (usageOkLen du)
             in case scaleZeroCtx q env of
                    Refl -> case addCtxZeroL (supCtxLen (usageOkLen dm) (usageOkLen du)) of
                        Refl -> case sameLenR (usageOkLen du) of
                            Is deltaU -> UsageStepResult deltaU du (subCtxSupR lmu)
    SCaseSoloScrut _ -> case d of {}
    SCaseSolo -> case d of {}
    SCaseSoloCast _ -> case d of {}
    SIntAddLeft _ -> case d of {}
    SIntAddRight _ -> case d of {}
    SIntAddValues -> case d of {}
    SCaseLitScrut st' -> case e of
        ECaseLit scrut _ _ _ _ -> case d of
            UCaseLit (Is q) (Is arms) (Is def) ds da -> case sameLenR (litAltsUsageOkLen da) of
                Is deltaA -> case usageStep sig scrut st' ds of
                    UsageStepResult ds' dsD subS ->
                        UsageStepResult (addCtx (scaleCtx q ds') deltaA) (UCaseLit (Is q) (Is arms) (Is def) dsD da) (subCtxAdd (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) (subCtxRefl deltaA))
    SLitCase -> case e of
        ECaseLit scrut _ ks arms def -> case scrut of
            ELit l -> case d of
                UCaseLit (Is q) _ _ (ULit (Is env)) da -> case scaleZeroCtx q env of
                    Refl -> case addCtxZeroL (litAltsUsageOkLen da) of
                        Refl -> case branchAtLitUsage (findLit l ks) arms def da of
                            LitBranchPicked d0 _ dPicked _ subArm -> case usageOkBF dPicked of
                                BFCCons _ b0 _ -> case usageOkLen dPicked of
                                    SameLenCons _ _ ld -> case usageSubstTerm Zero (termRepl (ELit l)) LHere (ULit (Is env)) dPicked of
                                        UsageSubstResult d' d'Der subS -> case scaleUZeroRCtx d0 env b0 of
                                            Refl -> case addCtxZeroR ld of
                                                Refl -> UsageStepResult d' d'Der (subCtxTrans subS subArm)
    SLitCaseCast _ -> case e of
        ECaseLit scrut _ ks arms def -> case scrut of
            ECastR inner _ -> case inner of
                ELit l -> case d of
                    UCaseLit (Is q) _ _ (UCastR (ULit (Is env))) da -> case scaleZeroCtx q env of
                        Refl -> case addCtxZeroL (litAltsUsageOkLen da) of
                            Refl -> case branchAtLitUsage (findLit l ks) arms def da of
                                LitBranchPicked d0 _ dPicked _ subArm -> case usageOkBF dPicked of
                                    BFCCons _ b0 _ -> case usageOkLen dPicked of
                                        SameLenCons _ _ ld -> case usageSubstTerm Zero (termRepl (ELit l)) LHere (ULit (Is env)) dPicked of
                                            UsageSubstResult d' d'Der subS -> case scaleUZeroRCtx d0 env b0 of
                                                Refl -> case addCtxZeroR ld of
                                                    Refl -> UsageStepResult d' d'Der (subCtxTrans subS subArm)
    SCaseScrut st' -> case e of
        ECase _ scrut _ _ -> case d of
            UCase (Is q) ld ds da -> case sameLenR (altsUsageOkLen da) of
                Is deltaA -> case usageStep sig scrut st' ds of
                    UsageStepResult ds' dsD subS ->
                        UsageStepResult (addCtx (scaleCtx q ds') deltaA) (UCase (Is q) ld dsD da) (subCtxAdd (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) (subCtxRefl deltaA))
    SCaseR _ lAlt -> case e of
        ECaseR _ _ scrut _ _ _ -> case scrut of
            ECon _ _ _ _ xs kos es -> case d of
                UCaseR (Is q) ld1 (UCon ld2 li dfs) da -> case lookupUnique ld1 ld2 of
                    Refl -> case lookupAltRUsage li lAlt da of
                        UsageStepResult _ dAltDer subAlt -> case applyOrdUsage q xs kos es dAltDer dfs of
                            UsageStepResult dOut dOutDer subOut -> case sameLenR (fieldsUsageOkLen dfs) of
                                Is dFields -> UsageStepResult dOut (UCoApp dOutDer) (subCtxTrans subOut (subCtxAdd (subCtxRefl (scaleCtx q dFields)) subAlt))
    SCaseRScrut st' -> case e of
        ECaseR _ _ scrut _ _ _ -> case d of
            UCaseR (Is q) ld ds da -> case sameLenR (altsRUsageOkLen da) of
                Is deltaA -> case usageStep sig scrut st' ds of
                    UsageStepResult ds' dsD subS ->
                        UsageStepResult (addCtx (scaleCtx q ds') deltaA) (UCaseR (Is q) ld dsD da) (subCtxAdd (subCtxScaleBF q q (usageOkBF dsD) SMRefl subS) (subCtxRefl deltaA))
    SLet -> case e of
        ELet _ _ e0 _ -> case d of
            ULet (Is pm) _ de db sub0 _ -> case (usageOkLen db, usageOkBF db, sameLenR (usageOkLen de)) of
                (SameLenCons _ d0 lb, BFCCons _ b0 _, Is deltaE) -> case sameLenR lb of
                    Is deltaB -> case usageSubstTerm Zero (termRepl e0) LHere de db of
                        UsageSubstResult d' d'Der sub -> case scaleUCtxMultEq pm deltaE of
                            Refl ->
                                UsageStepResult
                                    d'
                                    d'Der
                                    (subCtxTrans sub (subCtxAdd (subCtxRefl deltaB) (subCtxScaleUBF d0 (UMult pm) b0 (usageOkBF de) sub0 (subCtxRefl deltaE))))
    SFix -> case e of
        EFix a e0 -> case d of
            UFix de -> case (usageOkLen de, usageOkBF de) of
                (SameLenCons _ d0 _, BFCCons _ b0 bfe) -> case usageSubstTerm Zero (termRepl (EFix a e0)) LHere d de of
                    UsageSubstResult d' d'Der sub -> UsageStepResult d' d'Der (subCtxTrans sub (subCtxFixAbsorbBF d0 b0 bfe))
    SSizeOrdBeta -> case d of
        USizeOrdApp df -> case df of {}
    SSizeOrdAppL st' -> case e of
        ESizeOrdApp f _ -> case d of
            USizeOrdApp df -> case usageStep sig f st' df of
                UsageStepResult d' df' sub -> UsageStepResult d' (USizeOrdApp df') sub
    SSizeSubBeta -> case d of
        USizeSubApp df -> case df of {}
    SSizeSubAppL st' -> case e of
        ESizeSubApp f _ -> case d of
            USizeSubApp df -> case usageStep sig f st' df of
                UsageStepResult d' df' sub -> UsageStepResult d' (USizeSubApp df') sub
    SForceBeta -> case d of {}
    SForceSubDelay _ -> case d of {}
    SForceCong _ -> case d of {}
    SCoerceSizeRefl -> case d of {}
    SCoerceSizeTrans -> case d of {}
    SCoerceSizeAppFun _ -> case d of
        UApp _ df _ -> case df of {}
    SCoerceSizeCast -> case d of {}
    SCoerceSizeCong _ _ -> case d of {}
    SCastSize0 -> case d of
        UCast de -> case de of {}
    SCastSizeUp -> case d of
        UCast de -> case de of {}
    SCastSizeMax -> case d of
        UCast de -> case de of {}
    SCastSizeFin -> case d of
        UCast de -> case de of {}
    SCastSizeInfty -> case d of
        UCast de -> case de of {}
    SCastDelay -> case d of
        UCast de -> case de of {}
    SCastCoerceSize _ _ -> case d of
        UCast de -> case de of {}
    SPushRSizeOrdAppLt _ -> case d of
        USizeOrdApp (UCastR df) -> case df of {}
    SPushRSizeOrdAppLe _ -> case d of
        USizeOrdApp (UCastR df) -> case df of {}
    SPushRSizeSubApp _ -> case d of
        USizeSubApp (UCastR df) -> case df of {}
    SPushRForce _ _ -> case d of {}

-- | Multi-step call-by-name usage preservation ('StepsTo').
usageSteps ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    StepsTo sig g e e' ->
    UsageOk lsig env e a delta ->
    UsageStepResult lsig env e' a delta
usageSteps _ _ _ StarRefl d =
    case sameLenR (usageOkLen d) of
        Is delta -> UsageStepResult delta d (subCtxRefl delta)
usageSteps sig g e (StarStep st rest) d =
    case usageStep sig e st d of
        UsageStepResult _ dMid sub1 ->
            case stepTarget sig g e st of
                Is eMid -> case usageSteps sig g eMid rest dMid of
                    UsageStepResult dEnd dEndDer sub2 ->
                        UsageStepResult dEnd dEndDer (subCtxTrans sub2 sub1)
