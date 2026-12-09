{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Graded usage contexts, linear constructor signatures, the layered 'UsageOk'
side-judgment over "DHCore.Dep.Syntax", 'CORE.md' §3.2 @let@-bound index
checking, and a sound-by-construction algorithmic usage checker.

See Note [Layered graded usage judgment] and Note [Linear let-bound TermVarTy].
-}
module DHCore.Dep.Linear.Usage (
    -- * Graded type skeletons and linear signatures
    LTy (..),
    eqLTy,
    shiftLTy (..),
    substLTy (..),
    SubLTy (..),
    subLTyShift,
    subLTySubst,
    subLTyConRefl,
    subLTyBaseRefl,
    subLTyCoArrRefl,
    subLTyMatchRefl,
    subLTyMultRefl,
    LEntry (..),
    LEnv,
    LinField (..),
    LinCon (..),
    LinDecl,
    LinSig,
    altLTy (..),
    altRLTy (..),
    appendDef (..),

    -- * Graded usage contexts
    UsageCtx,
    SameLen (..),
    sameLenRefl,
    sameLenSym,
    sameLenTrans,
    BotFreeCtx (..),
    zeroCtx (..),
    botCtx (..),
    singleCtx (..),
    addCtx (..),
    supCtx (..),
    scaleCtx (..),
    scaleUCtx (..),
    SubCtx (..),
    zeroCtxLen,
    zeroCtxBF,
    singleCtxLen,
    singleCtxBF,
    addCtxLen,
    addCtxBF,
    supCtxLen,
    supCtxBF,
    scaleCtxLen,
    scaleCtxBF,
    scaleUCtxLen,
    scaleUCtxBF,
    subCtxRefl,
    subCtxTrans,
    subCtxLenL,
    subCtxLenR,
    subCtxBotFreeR,
    addCtxZeroL,
    addCtxZeroR,
    addCtxComm,
    addCtxAssoc,
    subCtxAdd,
    subCtxSupL,
    subCtxSupR,
    subCtxSupLub,
    subCtxScaleBF,
    subCtxScaleUBF,
    subCtxScaleAddDistBF,
    subCtxScaleUAddDistRBF,
    subCtxScaleUAddDistLBF,
    subCtxScaleUScaleAssocBF,
    subCtxScaleUMulAssocBF,
    subCtxFixAbsorbBF,
    subCtxAddManyAbsorb,
    scaleUCtxMultEq,

    -- * Indexed context operations (shift and substitution)
    insertAt (..),
    removeAt (..),
    usageAt (..),
    combineSubstCtx (..),
    insertAtLen,
    removeAtLen,
    usageAtBF,
    removeAtBF,
    combineSubstCtxLen,
    combineSubstCtxBF,
    insertAtZeroCtx,
    insertAtSingleCtx,
    insertAtAddCtx,
    insertAtSupCtx,
    insertAtScaleCtx,
    insertAtScaleUCtx,

    -- * CORE.md §3.2 let-bound TermVarTy check
    TypeUnusedE (..),
    TypeUnusedEs (..),
    typeUnusedShiftedE,
    typeUnusedEShift,
    shiftReplE,
    typeUnusedESubst,
    checkTypeUnusedE,
    LetTermVarOk (..),

    -- * Layered graded usage side-judgment
    FieldsUsageOk (..),
    AltsUsageOk (..),
    AltsRUsageOk (..),
    LitAltsUsageOk (..),
    UsageOk (..),
    usageOkLen,
    usageOkBF,
    fieldsUsageOkLen,
    fieldsUsageOkBF,
    altsUsageOkLen,
    altsUsageOkBF,
    altsRUsageOkLen,
    altsRUsageOkBF,
    litAltsUsageOkLen,
    litAltsUsageOkBF,

    -- * Sound-by-construction algorithmic usage checker
    CheckedUsage (..),
    CheckedFields (..),
    CheckedAlts (..),
    SynthUsage (..),
    eqSlotTag,
    eqSlotTags,
    checkFields,
    checkAlts,
    checkLetTermVarOk,
    synthUsageOk,
    checkUsageOk,
    checkUsageClosed,
) where

import DHCore.Dep.Fresh (
    FreshRepl,
    TypeUnusedE (..),
    TypeUnusedEs (..),
    freshShiftedE,
    freshToTypeUnusedE,
    typeUnusedEDec,
    typeUnusedShiftE,
    typeUnusedSubstAbove,
 )
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Sig (Found (..), Is (..), LE (..), LTNat, Lookup (..), lookupAt)
import DHCore.Dep.Syntax (
    Expr (..),
    RArg (..),
    Repl (..),
    SlotTag (..),
    SubMultCo (..),
    Ty (..),
    replE (..),
    shiftE (..),
    shiftRepl (..),
    shiftSubMultCo (..),
    substE (..),
    substSubMultCo (..),
 )
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Layered graded usage judgment]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following GraD (Choudhury, Eades, Eisenberg, and Weirich, POPL 2021) and
mirroring "DHCore.Dep.Logical.Typing", 'UsageOk' layers graded resource
checking directly on top of "DHCore.Dep.Syntax.Expr" without changing
'Syntax.hs', 'Typing.hs', 'Step.hs', or 'Preserve.hs'.

In Phase 2a, arrow and field multiplicities live in the compact skeleton
'LTy' and linear constructor signature 'LinSig'. Every type, kind, coercion,
type argument, coercion argument, and existential witness contributes 'UZero'
usage, so a linear binder (such as @foreach (n %1 :: Nat) -> Tag n -> Nat@)
can appear arbitrarily many times in types and coercions while being consumed
linearly at runtime. When Phase 1 adds 'Mult' directly to 'Syntax.Ty',
'Syntax.Expr', and 'Sig.Slot', 'LTy' collapses onto 'Ty' without altering
the core semiring, substitution, or call-by-need theorems.
-}

{- Note [Linear let-bound TermVarTy]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Dependent GHC's @CORE.md@ (§3.2 and §6.4) and @GHC.Core.Lint@ (@markLetVars@)
forbid a local @let@-bound variable with non-'MMany' multiplicity from
appearing as a @TermVarTy@ index inside its body. Under call-by-need, type
reduction ('CoStep') may unfold a type-level reference independently of
runtime sharing, which would duplicate a linear thunk.

'LetTermVarOk' enforces this exact boundary on 'ULet': either @MMany <= pm@
('LTVMany') or index 'Zero' does not occur in any type, kind, or coercion
inside the @let@ body ('LTVUnused', witnessed by 'TypeUnusedE' built over
"DHCore.Dep.Fresh"). By contrast, a retained lambda 'ELamR'
(@foreach (n %1 :: Nat)@) allows @TVar Zero@ in types at zero usage because
lambda parameters are substituted once at the call site.
-}

-- ---------------------------------------------------------------------------
-- Graded type skeletons and linear signatures
-- ---------------------------------------------------------------------------

-- | Graded type skeleton carrying function/binder multiplicities and datatype tags.
data LTy
    = LBase
    | LMatch
    | LMult
    | LCon Nat
    | LArr Mult LTy LTy
    | LAll LTy
    | LAllM LTy
    | LCoArr LTy
    | LExists LTy
    deriving (Eq, Show)

-- | Propositional equality on 'LTy'.
eqLTy :: foreach (a :: LTy) (b :: LTy) -> Maybe (a :~: b)
eqLTy LBase LBase = Just Refl
eqLTy LMatch LMatch = Just Refl
eqLTy LMult LMult = Just Refl
eqLTy (LCon d1) (LCon d2) = case eqNat d1 d2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqLTy (LArr m1 a1 b1) (LArr m2 a2 b2) = case eqMult m1 m2 of
    Just Refl -> case eqLTy a1 a2 of
        Just Refl -> case eqLTy b1 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqLTy (LAll b1) (LAll b2) = case eqLTy b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqLTy (LAllM b1) (LAllM b2) = case eqLTy b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqLTy (LCoArr b1) (LCoArr b2) = case eqLTy b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqLTy (LExists b1) (LExists b2) = case eqLTy b1 b2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqLTy _ _ = Nothing

-- | Shift multiplicity variables in an 'LTy'.
shiftLTy :: Nat -> LTy -> LTy
shiftLTy _ LBase = LBase
shiftLTy _ LMatch = LMatch
shiftLTy _ LMult = LMult
shiftLTy _ (LCon d) = LCon d
shiftLTy c (LArr m a b) = LArr (shiftMult c m) (shiftLTy c a) (shiftLTy c b)
shiftLTy c (LAll b) = LAll (shiftLTy c b)
shiftLTy c (LAllM b) = LAllM (shiftLTy (Succ c) b)
shiftLTy c (LCoArr b) = LCoArr (shiftLTy c b)
shiftLTy c (LExists b) = LExists (shiftLTy c b)

-- | Substitute a multiplicity variable in an 'LTy'.
substLTy :: Nat -> Mult -> LTy -> LTy
substLTy _ _ LBase = LBase
substLTy _ _ LMatch = LMatch
substLTy _ _ LMult = LMult
substLTy _ _ (LCon d) = LCon d
substLTy c s (LArr m a b) = LArr (substMult c s m) (substLTy c s a) (substLTy c s b)
substLTy c s (LAll b) = LAll (substLTy c s b)
substLTy c s (LAllM b) = LAllM (substLTy (Succ c) (shiftMult Zero s) b)
substLTy c s (LCoArr b) = LCoArr (substLTy c s b)
substLTy c s (LExists b) = LExists (substLTy c s b)

{- | Strictly directional, non-symmetric sub-multiplicity relation on 'LTy'
indexed by a kernel 'SubMultCo'. See Note [No symmetry on SubMult].
-}
type SubLTy :: SubMultCo -> LTy -> LTy -> Type
data SubLTy sc a b where
    SLTCRefl :: SubLTy (SMCoRefl t) a a
    SLTCOne :: SubMult MOne w -> SubLTy (SMCoOne tm mf wTy aTy bTy) (LArr MOne a b) (LArr w a b)
    SLTCArr ::
        SubLTy sc1 a2 a1 ->
        SubLTy sc2 b1 b2 ->
        SubLTy (SMCoArr tm mf mp sc1 sc2) (LArr m a1 b1) (LArr m a2 b2)
    SLTCAll ::
        SubLTy sc b1 b2 ->
        SubLTy (SMCoAll tm mf k sc) (LAll b1) (LAll b2)
    SLTCPi ::
        SubLTy sc b1 b2 ->
        SubLTy (SMCoPi tm vis mp aTy sc) (LArr m a b1) (LArr m a b2)
    SLTCTrans ::
        Is mid ->
        SubLTy sc1 a mid ->
        SubLTy sc2 mid b ->
        SubLTy (SMCoTrans sc1 sc2) a b

-- | Shifting preserves 'SubLTy'.
subLTyShift :: foreach (c :: Nat) -> SubLTy sc a b -> SubLTy (shiftSubMultCo c sc) a b
subLTyShift _ SLTCRefl = SLTCRefl
subLTyShift _ (SLTCOne d) = SLTCOne d
subLTyShift c (SLTCArr s1 s2) = SLTCArr (subLTyShift c s1) (subLTyShift c s2)
subLTyShift c (SLTCAll s) = SLTCAll (subLTyShift (Succ c) s)
subLTyShift c (SLTCPi s) = SLTCPi (subLTyShift (Succ c) s)
subLTyShift c (SLTCTrans imid s1 s2) = SLTCTrans imid (subLTyShift c s1) (subLTyShift c s2)

-- | Substitution preserves 'SubLTy'.
subLTySubst :: foreach (c :: Nat) (s :: Repl) -> SubLTy sc a b -> SubLTy (substSubMultCo c s sc) a b
subLTySubst _ _ SLTCRefl = SLTCRefl
subLTySubst _ _ (SLTCOne d) = SLTCOne d
subLTySubst c s (SLTCArr s1 s2) = SLTCArr (subLTySubst c s s1) (subLTySubst c s s2)
subLTySubst c s (SLTCAll s1) = SLTCAll (subLTySubst (Succ c) (shiftRepl Zero s) s1)
subLTySubst c s (SLTCPi s1) = SLTCPi (subLTySubst (Succ c) (shiftRepl Zero s) s1)
subLTySubst c s (SLTCTrans imid s1 s2) = SLTCTrans imid (subLTySubst c s s1) (subLTySubst c s s2)

-- | 'SubLTy' never changes a datatype target.
subLTyConRefl :: SubLTy sc a (LCon d) -> a :~: LCon d
subLTyConRefl SLTCRefl = Refl
subLTyConRefl (SLTCTrans _ s1 s2) = case subLTyConRefl s2 of Refl -> subLTyConRefl s1

-- | 'SubLTy' never changes a primitive/base target.
subLTyBaseRefl :: SubLTy sc a LBase -> a :~: LBase
subLTyBaseRefl SLTCRefl = Refl
subLTyBaseRefl (SLTCTrans _ s1 s2) = case subLTyBaseRefl s2 of Refl -> subLTyBaseRefl s1

-- | 'SubLTy' never changes a coercion-arrow target.
subLTyCoArrRefl :: SubLTy sc a (LCoArr r) -> a :~: LCoArr r
subLTyCoArrRefl SLTCRefl = Refl
subLTyCoArrRefl (SLTCTrans _ s1 s2) = case subLTyCoArrRefl s2 of Refl -> subLTyCoArrRefl s1

-- | 'SubLTy' never changes a 'Matchability' target.
subLTyMatchRefl :: SubLTy sc a LMatch -> a :~: LMatch
subLTyMatchRefl SLTCRefl = Refl
subLTyMatchRefl (SLTCTrans _ s1 s2) = case subLTyMatchRefl s2 of Refl -> subLTyMatchRefl s1

-- | 'SubLTy' never changes a 'Multiplicity' target.
subLTyMultRefl :: SubLTy sc a LMult -> a :~: LMult
subLTyMultRefl SLTCRefl = Refl
subLTyMultRefl (SLTCTrans _ s1 s2) = case subLTyMultRefl s2 of Refl -> subLTyMultRefl s1

-- | One binder entry in the single de Bruijn namespace of 'UsageOk'.
data LEntry
    = LEIrrel
    | LETerm LTy
    deriving (Eq, Show)

-- | Graded typing environment parallel to 'DHCore.Dep.Typing.Entry' lists.
type LEnv = List LEntry

-- | One runtime constructor field specification: multiplicity and graded type.
data LinField = MkLinField Mult LTy
    deriving (Eq, Show)

-- | One constructor's telescope tag order and runtime field specifications.
data LinCon = MkLinCon (List SlotTag) (List LinField)
    deriving (Eq, Show)

-- | Constructor specifications for one datatype.
type LinDecl = List LinCon

-- | Linear constructor signature parallel to 'DHCore.Dep.Sig.Sig'.
type LinSig = List LinDecl

-- | Expected graded type of a 'Case' branch for constructor tags @ord@ and fields @fs@.
altLTy :: Mult -> List SlotTag -> List LinField -> LTy -> LTy
altLTy _ [] _ r = r
altLTy q (TagTy : ord) fs r = LAll (altLTy q ord fs r)
altLTy q (TagTyK : ord) fs r = LAll (altLTy q ord fs r)
altLTy q (TagTyArr : ord) fs r = LAll (altLTy q ord fs r)
altLTy q (TagCo : ord) fs r = LCoArr (altLTy q ord fs r)
altLTy q (TagTm : ord) (MkLinField m a : fs) r = LArr (mMul q m) a (altLTy q ord fs r)
altLTy q (TagPrim : ord) (MkLinField m _ : fs) r = LArr (mMul q m) (LArr MMany LBase LBase) (altLTy q ord fs r)
altLTy _ (TagTm : _) [] r = r
altLTy _ (TagPrim : _) [] r = r

-- | Expected graded type of a retained 'ECaseR' branch (adds the final refinement coercion).
altRLTy :: Mult -> List SlotTag -> List LinField -> LTy -> LTy
altRLTy q ord fs r = altLTy q ord fs (LCoArr r)

-- | Append the default literal branch to the end of the literal arm list.
appendDef :: List Expr -> Expr -> List Expr
appendDef [] def = [def]
appendDef (a : as) def = a : appendDef as def

-- ---------------------------------------------------------------------------
-- Graded usage contexts
-- ---------------------------------------------------------------------------

-- | Pointwise usage context @Δ@ parallel to the lexical scope.
type UsageCtx = List Usage

-- | Proof that two lists have the same length (retaining head elements for lemmas).
type SameLen :: List a -> List b -> Type
data SameLen xs ys where
    SameLenNil :: SameLen [] []
    SameLenCons :: foreach (x :: a) (y :: b) -> (xs' ~ (x : xs), ys' ~ (y : ys)) => SameLen xs ys -> SameLen xs' ys'

-- | Reflexivity of 'SameLen'.
sameLenRefl :: forall a. foreach (xs :: List a) -> SameLen xs xs
sameLenRefl [] = SameLenNil
sameLenRefl (x : xs) = SameLenCons x x (sameLenRefl xs)

-- | Symmetry of 'SameLen'.
sameLenSym :: SameLen xs ys -> SameLen ys xs
sameLenSym SameLenNil = SameLenNil
sameLenSym (SameLenCons x y p) = SameLenCons y x (sameLenSym p)

-- | Transitivity of 'SameLen'.
sameLenTrans :: SameLen xs ys -> SameLen ys zs -> SameLen xs zs
sameLenTrans SameLenNil SameLenNil = SameLenNil
sameLenTrans (SameLenCons x _ p) (SameLenCons _ z q) = SameLenCons x z (sameLenTrans p q)

-- | Proof that every usage in a context is 'BotFree'.
type BotFreeCtx :: UsageCtx -> Type
data BotFreeCtx delta where
    BFCNil :: BotFreeCtx []
    BFCCons :: foreach (u :: Usage) -> BotFree u -> BotFreeCtx us -> BotFreeCtx (u : us)

-- | Zero usage context matching the length of @env@.
zeroCtx :: List a -> UsageCtx
zeroCtx [] = []
zeroCtx (_ : xs) = UZero : zeroCtx xs

-- | Bottom usage context matching the length of @env@ (used by the algorithmic checker).
botCtx :: List a -> UsageCtx
botCtx [] = []
botCtx (_ : xs) = UBot : botCtx xs

-- | Usage context with @1@ at index @x@ and @0@ everywhere else.
singleCtx :: List a -> Nat -> UsageCtx
singleCtx [] _ = []
singleCtx (_ : xs) Zero = UMult MOne : zeroCtx xs
singleCtx (_ : xs) (Succ n) = UZero : singleCtx xs n

-- | Pointwise context addition @Δ₁ + Δ₂@.
addCtx :: UsageCtx -> UsageCtx -> UsageCtx
addCtx [] _ = []
addCtx (u : us) [] = u : us
addCtx (u : us) (v : vs) = uAdd u v : addCtx us vs

-- | Pointwise branch join @Δ₁ ⊔ Δ₂@.
supCtx :: UsageCtx -> UsageCtx -> UsageCtx
supCtx [] _ = []
supCtx (u : us) [] = u : us
supCtx (u : us) (v : vs) = uSup u v : supCtx us vs

-- | Pointwise scaling @p · Δ@.
scaleCtx :: Mult -> UsageCtx -> UsageCtx
scaleCtx _ [] = []
scaleCtx p (u : us) = uScale p u : scaleCtx p us

-- | Pointwise scaling by a usage @u · Δ@.
scaleUCtx :: Usage -> UsageCtx -> UsageCtx
scaleUCtx _ [] = []
scaleUCtx u (v : vs) = uScaleU u v : scaleUCtx u vs

-- | Pointwise sub-usage relation @Δ₁ <= Δ₂@.
type SubCtx :: UsageCtx -> UsageCtx -> Type
data SubCtx us vs where
    SCNil :: SubCtx [] []
    SCCons :: foreach (u :: Usage) (v :: Usage) -> SubUsage u v -> SubCtx us vs -> SubCtx (u : us) (v : vs)

-- | Length of 'zeroCtx'.
zeroCtxLen :: forall a. foreach (xs :: List a) -> SameLen xs (zeroCtx xs)
zeroCtxLen [] = SameLenNil
zeroCtxLen (x : xs) = SameLenCons x UZero (zeroCtxLen xs)

-- | 'zeroCtx' is 'BotFreeCtx'.
zeroCtxBF :: forall a. foreach (xs :: List a) -> BotFreeCtx (zeroCtx xs)
zeroCtxBF [] = BFCNil
zeroCtxBF (_ : xs) = BFCCons UZero BFZero (zeroCtxBF xs)

-- | Length of 'singleCtx'.
singleCtxLen :: forall a. foreach (xs :: List a) (x :: Nat) -> SameLen xs (singleCtx xs x)
singleCtxLen [] _ = SameLenNil
singleCtxLen (h : xs) Zero = SameLenCons h (UMult MOne) (zeroCtxLen xs)
singleCtxLen (h : xs) (Succ n) = SameLenCons h UZero (singleCtxLen xs n)

-- | 'singleCtx' is 'BotFreeCtx'.
singleCtxBF :: forall a. foreach (xs :: List a) (x :: Nat) -> BotFreeCtx (singleCtx xs x)
singleCtxBF [] _ = BFCNil
singleCtxBF (_ : xs) Zero = BFCCons (UMult MOne) (BFMult MOne) (zeroCtxBF xs)
singleCtxBF (_ : xs) (Succ n) = BFCCons UZero BFZero (singleCtxBF xs n)

-- | Length of 'addCtx'.
addCtxLen :: SameLen env d1 -> SameLen env d2 -> SameLen env (addCtx d1 d2)
addCtxLen SameLenNil SameLenNil = SameLenNil
addCtxLen (SameLenCons x u p) (SameLenCons _ v q) = SameLenCons x (uAdd u v) (addCtxLen p q)

-- | 'addCtx' preserves 'BotFreeCtx'.
addCtxBF :: SameLen d1 d2 -> BotFreeCtx d1 -> BotFreeCtx d2 -> BotFreeCtx (addCtx d1 d2)
addCtxBF SameLenNil BFCNil BFCNil = BFCNil
addCtxBF (SameLenCons _ _ p) (BFCCons u b1 r1) (BFCCons v b2 r2) =
    BFCCons (uAdd u v) (botFreeAdd b1 b2) (addCtxBF p r1 r2)

-- | Length of 'supCtx'.
supCtxLen :: SameLen env d1 -> SameLen env d2 -> SameLen env (supCtx d1 d2)
supCtxLen SameLenNil SameLenNil = SameLenNil
supCtxLen (SameLenCons x u p) (SameLenCons _ v q) = SameLenCons x (uSup u v) (supCtxLen p q)

-- | 'supCtx' preserves 'BotFreeCtx'.
supCtxBF :: SameLen d1 d2 -> BotFreeCtx d1 -> BotFreeCtx d2 -> BotFreeCtx (supCtx d1 d2)
supCtxBF SameLenNil BFCNil BFCNil = BFCNil
supCtxBF (SameLenCons _ _ p) (BFCCons u b1 r1) (BFCCons v b2 r2) =
    BFCCons (uSup u v) (botFreeSup b1 b2) (supCtxBF p r1 r2)

-- | Length of 'scaleCtx'.
scaleCtxLen :: foreach (p :: Mult) -> SameLen env d -> SameLen env (scaleCtx p d)
scaleCtxLen _ SameLenNil = SameLenNil
scaleCtxLen p (SameLenCons x u r) = SameLenCons x (uScale p u) (scaleCtxLen p r)

-- | 'scaleCtx' preserves 'BotFreeCtx'.
scaleCtxBF :: foreach (p :: Mult) -> BotFreeCtx d -> BotFreeCtx (scaleCtx p d)
scaleCtxBF _ BFCNil = BFCNil
scaleCtxBF p (BFCCons u b r) = BFCCons (uScale p u) (botFreeScale p b) (scaleCtxBF p r)

-- | Length of 'scaleUCtx'.
scaleUCtxLen :: foreach (s :: Usage) -> SameLen env d -> SameLen env (scaleUCtx s d)
scaleUCtxLen _ SameLenNil = SameLenNil
scaleUCtxLen s (SameLenCons x u r) = SameLenCons x (uScaleU s u) (scaleUCtxLen s r)

-- | 'scaleUCtx' preserves 'BotFreeCtx'.
scaleUCtxBF :: foreach (s :: Usage) -> BotFree s -> BotFreeCtx d -> BotFreeCtx (scaleUCtx s d)
scaleUCtxBF _ _ BFCNil = BFCNil
scaleUCtxBF s bfs (BFCCons u b r) = BFCCons (uScaleU s u) (botFreeScaleU bfs b) (scaleUCtxBF s bfs r)

-- | Reflexivity of 'SubCtx'.
subCtxRefl :: foreach (ds :: UsageCtx) -> SubCtx ds ds
subCtxRefl [] = SCNil
subCtxRefl (u : us) = SCCons u u (subUsageRefl u) (subCtxRefl us)

-- | Transitivity of 'SubCtx'.
subCtxTrans :: SubCtx d1 d2 -> SubCtx d2 d3 -> SubCtx d1 d3
subCtxTrans SCNil SCNil = SCNil
subCtxTrans (SCCons u v d1 r1) (SCCons _ w d2 r2) =
    SCCons u w (subUsageTrans v d1 d2) (subCtxTrans r1 r2)

-- | Left length preservation under 'SubCtx'.
subCtxLenL :: SameLen env d1 -> SubCtx d1 d2 -> SameLen env d2
subCtxLenL SameLenNil SCNil = SameLenNil
subCtxLenL (SameLenCons x _ l) (SCCons _ v _ r) = SameLenCons x v (subCtxLenL l r)

-- | Right length preservation under 'SubCtx'.
subCtxLenR :: SameLen env d2 -> SubCtx d1 d2 -> SameLen env d1
subCtxLenR SameLenNil SCNil = SameLenNil
subCtxLenR (SameLenCons x _ l) (SCCons u _ _ r) = SameLenCons x u (subCtxLenR l r)

-- | 'SubCtx' preserves 'BotFreeCtx' upward.
subCtxBotFreeR :: BotFreeCtx d1 -> SubCtx d1 d2 -> BotFreeCtx d2
subCtxBotFreeR BFCNil SCNil = BFCNil
subCtxBotFreeR (BFCCons _ b r1) (SCCons _ v d r2) =
    BFCCons v (subUsageBotFreeR v b d) (subCtxBotFreeR r1 r2)

-- | Left identity of 'addCtx'.
addCtxZeroL :: SameLen env d -> addCtx (zeroCtx env) d :~: d
addCtxZeroL SameLenNil = Refl
addCtxZeroL (SameLenCons _ u r) = case addCtxZeroL r of
    Refl -> case uAddZeroL u of Refl -> Refl

-- | Right identity of 'addCtx'.
addCtxZeroR :: SameLen env d -> addCtx d (zeroCtx env) :~: d
addCtxZeroR SameLenNil = Refl
addCtxZeroR (SameLenCons _ u r) = case addCtxZeroR r of
    Refl -> case uAddZeroR u of Refl -> Refl

-- | Commutativity of 'addCtx'.
addCtxComm :: SameLen d1 d2 -> addCtx d1 d2 :~: addCtx d2 d1
addCtxComm SameLenNil = Refl
addCtxComm (SameLenCons u v r) = case addCtxComm r of
    Refl -> case uAddComm u v of Refl -> Refl

-- | Associativity of 'addCtx'.
addCtxAssoc :: SameLen d1 d2 -> SameLen d2 d3 -> addCtx (addCtx d1 d2) d3 :~: addCtx d1 (addCtx d2 d3)
addCtxAssoc SameLenNil SameLenNil = Refl
addCtxAssoc (SameLenCons u v r1) (SameLenCons _ w r2) = case addCtxAssoc r1 r2 of
    Refl -> case uAddAssoc u v w of Refl -> Refl

-- | Monotonicity of 'addCtx'.
subCtxAdd :: SubCtx u1 v1 -> SubCtx u2 v2 -> SubCtx (addCtx u1 u2) (addCtx v1 v2)
subCtxAdd SCNil _ = SCNil
subCtxAdd s1@(SCCons _ _ _ _) SCNil = s1
subCtxAdd (SCCons u1 v1 d1 r1) (SCCons u2 v2 d2 r2) =
    SCCons (uAdd u1 u2) (uAdd v1 v2) (subUsageAdd u1 v1 u2 v2 d1 d2) (subCtxAdd r1 r2)

-- | Left injection @d1 <= supCtx d1 d2@.
subCtxSupL :: SameLen d1 d2 -> SubCtx d1 (supCtx d1 d2)
subCtxSupL SameLenNil = SCNil
subCtxSupL (SameLenCons u v r) = SCCons u (uSup u v) (subUsageSupL u v) (subCtxSupL r)

-- | Right injection @d2 <= supCtx d1 d2@.
subCtxSupR :: SameLen d1 d2 -> SubCtx d2 (supCtx d1 d2)
subCtxSupR SameLenNil = SCNil
subCtxSupR (SameLenCons u v r) = SCCons v (uSup u v) (subUsageSupR u v) (subCtxSupR r)

-- | Least upper bound @supCtx d1 d2 <= w@.
subCtxSupLub :: SubCtx d1 w -> SubCtx d2 w -> SubCtx (supCtx d1 d2) w
subCtxSupLub SCNil SCNil = SCNil
subCtxSupLub (SCCons u w d1 r1) (SCCons v _ d2 r2) =
    SCCons (uSup u v) w (subUsageSupLub u v d1 d2) (subCtxSupLub r1 r2)

-- | Monotonicity of 'scaleCtx' on 'BotFreeCtx'.
subCtxScaleBF ::
    foreach (p :: Mult) (q :: Mult) ->
    BotFreeCtx d1 ->
    SubMult p q ->
    SubCtx d1 d2 ->
    SubCtx (scaleCtx p d1) (scaleCtx q d2)
subCtxScaleBF _ _ BFCNil _ SCNil = SCNil
subCtxScaleBF p q (BFCCons u b rb) dp (SCCons _ v du rs) =
    SCCons (uScale p u) (uScale q v) (subUsageScaleBF p q u v b dp du) (subCtxScaleBF p q rb dp rs)

-- | Monotonicity of 'scaleUCtx' on 'BotFreeCtx'.
subCtxScaleUBF ::
    foreach (u1 :: Usage) (v1 :: Usage) ->
    BotFree u1 ->
    BotFreeCtx d1 ->
    SubUsage u1 v1 ->
    SubCtx d1 d2 ->
    SubCtx (scaleUCtx u1 d1) (scaleUCtx v1 d2)
subCtxScaleUBF _ _ _ BFCNil _ SCNil = SCNil
subCtxScaleUBF u1 v1 bfu1 (BFCCons u2 b rb) du (SCCons _ v2 dd rs) =
    SCCons (uScaleU u1 u2) (uScaleU v1 v2) (subUsageScaleUBF u1 v1 u2 v2 bfu1 b du dd) (subCtxScaleUBF u1 v1 bfu1 rb du rs)

-- | Right distributivity of 'scaleCtx' over 'addCtx' on 'BotFreeCtx'.
subCtxScaleAddDistBF ::
    foreach (p :: Mult) ->
    SameLen d1 d2 ->
    BotFreeCtx d1 ->
    BotFreeCtx d2 ->
    SubCtx (scaleCtx p (addCtx d1 d2)) (addCtx (scaleCtx p d1) (scaleCtx p d2))
subCtxScaleAddDistBF _ SameLenNil BFCNil BFCNil = SCNil
subCtxScaleAddDistBF p (SameLenCons u v l) (BFCCons _ b1 r1) (BFCCons _ b2 r2) =
    SCCons
        (uScale p (uAdd u v))
        (uAdd (uScale p u) (uScale p v))
        (subUsageScaleAddDistBF p u v b1 b2)
        (subCtxScaleAddDistBF p l r1 r2)

-- | Right distributivity of 'scaleUCtx' over 'addCtx' on 'BotFreeCtx'.
subCtxScaleUAddDistRBF ::
    foreach (u :: Usage) ->
    BotFree u ->
    SameLen d1 d2 ->
    BotFreeCtx d1 ->
    BotFreeCtx d2 ->
    SubCtx (scaleUCtx u (addCtx d1 d2)) (addCtx (scaleUCtx u d1) (scaleUCtx u d2))
subCtxScaleUAddDistRBF _ _ SameLenNil BFCNil BFCNil = SCNil
subCtxScaleUAddDistRBF u bfu (SameLenCons v1 v2 l) (BFCCons _ b1 r1) (BFCCons _ b2 r2) =
    SCCons
        (uScaleU u (uAdd v1 v2))
        (uAdd (uScaleU u v1) (uScaleU u v2))
        (subUsageScaleUAddDistRBF u v1 v2 bfu b1 b2)
        (subCtxScaleUAddDistRBF u bfu l r1 r2)

-- | Left distributivity of 'scaleUCtx' over 'uAdd' on 'BotFreeCtx'.
subCtxScaleUAddDistLBF ::
    foreach (u1 :: Usage) (u2 :: Usage) ->
    BotFree u1 ->
    BotFree u2 ->
    BotFreeCtx d ->
    SubCtx (addCtx (scaleUCtx u1 d) (scaleUCtx u2 d)) (scaleUCtx (uAdd u1 u2) d)
subCtxScaleUAddDistLBF _ _ _ _ BFCNil = SCNil
subCtxScaleUAddDistLBF u1 u2 b1 b2 (BFCCons v bd rd) =
    SCCons
        (uAdd (uScaleU u1 v) (uScaleU u2 v))
        (uScaleU (uAdd u1 u2) v)
        (subUsageScaleUAddDistLBF u1 u2 v b1 b2 bd)
        (subCtxScaleUAddDistLBF u1 u2 b1 b2 rd)

-- | Associativity of 'scaleUCtx' on 'BotFreeCtx'.
subCtxScaleUScaleAssocBF ::
    foreach (u :: Usage) (v :: Usage) ->
    BotFree u ->
    BotFree v ->
    BotFreeCtx d ->
    SubCtx (scaleUCtx u (scaleUCtx v d)) (scaleUCtx (uScaleU u v) d)
subCtxScaleUScaleAssocBF _ _ _ _ BFCNil = SCNil
subCtxScaleUScaleAssocBF u v bu bv (BFCCons w bd rd) =
    SCCons
        (uScaleU u (uScaleU v w))
        (uScaleU (uScaleU u v) w)
        (subUsageScaleUScaleAssocBF u v w bu bv bd)
        (subCtxScaleUScaleAssocBF u v bu bv rd)

-- | Associativity of 'scaleCtx' with 'mMul' on 'BotFreeCtx'.
subCtxScaleUMulAssocBF ::
    foreach (p :: Mult) (q :: Mult) ->
    BotFreeCtx d ->
    SubCtx (scaleCtx (mMul p q) d) (scaleCtx p (scaleCtx q d))
subCtxScaleUMulAssocBF _ _ BFCNil = SCNil
subCtxScaleUMulAssocBF p q (BFCCons u bd rd) =
    SCCons
        (uScale (mMul p q) u)
        (uScale p (uScale q u))
        (subUsageScaleUMulAssocBF p q u bd)
        (subCtxScaleUMulAssocBF p q rd)

-- | Fixpoint absorption on 'BotFreeCtx'.
subCtxFixAbsorbBF ::
    foreach (d0 :: Usage) ->
    BotFree d0 ->
    BotFreeCtx d ->
    SubCtx (addCtx d (scaleUCtx d0 (scaleCtx MMany d))) (scaleCtx MMany d)
subCtxFixAbsorbBF _ _ BFCNil = SCNil
subCtxFixAbsorbBF d0 b0 (BFCCons u bd rd) =
    SCCons
        (uAdd u (uScaleU d0 (uScale MMany u)))
        (uScale MMany u)
        (subUsageFixAbsorbBF d0 u b0 bd)
        (subCtxFixAbsorbBF d0 b0 rd)

-- | When @MMany <= p@, @addCtx (scaleCtx p d) d <= scaleCtx p d@.
subCtxAddManyAbsorb ::
    foreach (p :: Mult) (d :: UsageCtx) ->
    SubMult MMany p ->
    SubCtx (addCtx (scaleCtx p d) d) (scaleCtx p d)
subCtxAddManyAbsorb _ [] _ = SCNil
subCtxAddManyAbsorb p (u : us) dm =
    SCCons (uAdd (uScale p u) u) (uScale p u) (subUsageAddManyAbsorb p u dm) (subCtxAddManyAbsorb p us dm)

-- | Scaling a context by @UMult p@ equals @scaleCtx p@.
scaleUCtxMultEq :: foreach (p :: Mult) (d :: UsageCtx) -> scaleUCtx (UMult p) d :~: scaleCtx p d
scaleUCtxMultEq _ [] = Refl
scaleUCtxMultEq p (_ : ds) = case scaleUCtxMultEq p ds of Refl -> Refl

-- ---------------------------------------------------------------------------
-- Indexed context operations (shift and substitution)
-- ---------------------------------------------------------------------------

-- | Insert an element at position @c@ of a list.
insertAt :: Nat -> a -> List a -> List a
insertAt Zero x xs = x : xs
insertAt (Succ _) x [] = [x]
insertAt (Succ c) x (y : ys) = y : insertAt c x ys

-- | Remove the element at position @c@ of a list.
removeAt :: Nat -> List a -> List a
removeAt _ [] = []
removeAt Zero (_ : xs) = xs
removeAt (Succ c) (x : xs) = x : removeAt c xs

-- | Read the usage at index @c@ (defaulting to 'UZero' out of range).
usageAt :: Nat -> UsageCtx -> Usage
usageAt _ [] = UZero
usageAt Zero (u : _) = u
usageAt (Succ c) (_ : us) = usageAt c us

-- | Combine usage contexts for graded substitution at position @c@.
combineSubstCtx :: Nat -> UsageCtx -> UsageCtx -> UsageCtx
combineSubstCtx c deltaE deltaV = addCtx (removeAt c deltaE) (scaleUCtx (usageAt c deltaE) deltaV)

-- | 'insertAt' preserves 'SameLen'.
insertAtLen ::
    foreach (c :: Nat) (x :: a) (y :: b) ->
    SameLen xs ys ->
    SameLen (insertAt c x xs) (insertAt c y ys)
insertAtLen Zero x y l = SameLenCons x y l
insertAtLen (Succ _) x y SameLenNil = SameLenCons x y SameLenNil
insertAtLen (Succ c) x y (SameLenCons hx hy l) = SameLenCons hx hy (insertAtLen c x y l)

-- | 'removeAt' preserves 'SameLen'.
removeAtLen ::
    foreach (c :: Nat) ->
    SameLen xs ys ->
    SameLen (removeAt c xs) (removeAt c ys)
removeAtLen _ SameLenNil = SameLenNil
removeAtLen Zero (SameLenCons _ _ l) = l
removeAtLen (Succ c) (SameLenCons hx hy l) = SameLenCons hx hy (removeAtLen c l)

-- | 'usageAt' of a 'BotFreeCtx' is 'BotFree'.
usageAtBF :: foreach (c :: Nat) -> BotFreeCtx d -> BotFree (usageAt c d)
usageAtBF _ BFCNil = BFZero
usageAtBF Zero (BFCCons _ b _) = b
usageAtBF (Succ c) (BFCCons _ _ r) = usageAtBF c r

-- | 'removeAt' preserves 'BotFreeCtx'.
removeAtBF :: foreach (c :: Nat) -> BotFreeCtx d -> BotFreeCtx (removeAt c d)
removeAtBF _ BFCNil = BFCNil
removeAtBF Zero (BFCCons _ _ r) = r
removeAtBF (Succ c) (BFCCons u b r) = BFCCons u b (removeAtBF c r)

-- | Length of 'combineSubstCtx'.
combineSubstCtxLen ::
    foreach (c :: Nat) (deltaE :: UsageCtx) ->
    SameLen env deltaE ->
    SameLen (removeAt c env) deltaV ->
    SameLen (removeAt c env) (combineSubstCtx c deltaE deltaV)
combineSubstCtxLen c deltaE le lv = addCtxLen (removeAtLen c le) (scaleUCtxLen (usageAt c deltaE) lv)

-- | 'combineSubstCtx' preserves 'BotFreeCtx'.
combineSubstCtxBF ::
    foreach (c :: Nat) (deltaE :: UsageCtx) ->
    SameLen (removeAt c deltaE) deltaV ->
    BotFreeCtx deltaE ->
    BotFreeCtx deltaV ->
    BotFreeCtx (combineSubstCtx c deltaE deltaV)
combineSubstCtxBF c deltaE l bfe bfv =
    addCtxBF
        (scaleUCtxLen (usageAt c deltaE) l)
        (removeAtBF c bfe)
        (scaleUCtxBF (usageAt c deltaE) (usageAtBF c bfe) bfv)

-- | 'insertAt' commutes with 'zeroCtx'.
insertAtZeroCtx ::
    forall a.
    foreach (c :: Nat) (x :: a) (xs :: List a) ->
    insertAt c UZero (zeroCtx xs) :~: zeroCtx (insertAt c x xs)
insertAtZeroCtx Zero _ _ = Refl
insertAtZeroCtx (Succ _) _ [] = Refl
insertAtZeroCtx (Succ c) x (_ : xs) = case insertAtZeroCtx c x xs of Refl -> Refl

-- | 'insertAt' commutes with 'singleCtx' via 'shiftVar' for an in-bounds index.
insertAtSingleCtx ::
    forall a b.
    foreach (c :: Nat) (x :: a) (xs :: List a) (v :: Nat) ->
    Lookup xs v b ->
    insertAt c UZero (singleCtx xs v) :~: singleCtx (insertAt c x xs) (shiftVar c v)
insertAtSingleCtx Zero _ _ _ _ = Refl
insertAtSingleCtx (Succ c) x (_ : xs) Zero LHere = case insertAtZeroCtx c x xs of Refl -> Refl
insertAtSingleCtx (Succ c) x (_ : xs) (Succ v) (LThere l) = case insertAtSingleCtx c x xs v l of Refl -> Refl

-- | 'insertAt' commutes with 'addCtx'.
insertAtAddCtx ::
    foreach (c :: Nat) (u :: Usage) (v :: Usage) ->
    SameLen d1 d2 ->
    insertAt c (uAdd u v) (addCtx d1 d2) :~: addCtx (insertAt c u d1) (insertAt c v d2)
insertAtAddCtx Zero _ _ _ = Refl
insertAtAddCtx (Succ _) _ _ SameLenNil = Refl
insertAtAddCtx (Succ c) u v (SameLenCons _ _ l) = case insertAtAddCtx c u v l of Refl -> Refl

-- | 'insertAt' commutes with 'supCtx'.
insertAtSupCtx ::
    foreach (c :: Nat) (u :: Usage) (v :: Usage) ->
    SameLen d1 d2 ->
    insertAt c (uSup u v) (supCtx d1 d2) :~: supCtx (insertAt c u d1) (insertAt c v d2)
insertAtSupCtx Zero _ _ _ = Refl
insertAtSupCtx (Succ _) _ _ SameLenNil = Refl
insertAtSupCtx (Succ c) u v (SameLenCons _ _ l) = case insertAtSupCtx c u v l of Refl -> Refl

-- | 'insertAt' commutes with 'scaleCtx'.
insertAtScaleCtx ::
    foreach (c :: Nat) (p :: Mult) (u :: Usage) (d :: UsageCtx) ->
    insertAt c (uScale p u) (scaleCtx p d) :~: scaleCtx p (insertAt c u d)
insertAtScaleCtx Zero _ _ _ = Refl
insertAtScaleCtx (Succ _) _ _ [] = Refl
insertAtScaleCtx (Succ c) p u (_ : ds) = case insertAtScaleCtx c p u ds of Refl -> Refl

-- | 'insertAt' commutes with 'scaleUCtx'.
insertAtScaleUCtx ::
    foreach (c :: Nat) (s :: Usage) (u :: Usage) (d :: UsageCtx) ->
    insertAt c (uScaleU s u) (scaleUCtx s d) :~: scaleUCtx s (insertAt c u d)
insertAtScaleUCtx Zero _ _ _ = Refl
insertAtScaleUCtx (Succ _) _ _ [] = Refl
insertAtScaleUCtx (Succ c) s u (_ : ds) = case insertAtScaleUCtx c s u ds of Refl -> Refl

-- ---------------------------------------------------------------------------
-- CORE.md §3.2 let-bound TermVarTy check (delegating to DHCore.Dep.Fresh)
-- ---------------------------------------------------------------------------

-- | A shifted expression never mentions the cutoff index in any type, kind, or coercion.
typeUnusedShiftedE :: foreach (c :: Nat) (e :: Expr) -> TypeUnusedE c (shiftE c e)
typeUnusedShiftedE c e = freshToTypeUnusedE (freshShiftedE c e)

-- | Shifting preserves 'TypeUnusedE'.
typeUnusedEShift :: forall x e. foreach (c :: Nat) -> TypeUnusedE x e -> TypeUnusedE (shiftVar c x) (shiftE c e)
typeUnusedEShift = typeUnusedShiftE

-- | Shifting a replacement commutes with 'replE'.
shiftReplE :: foreach (c :: Nat) (s :: Repl) -> shiftE c (replE s) :~: replE (shiftRepl c s)
shiftReplE _ (Repl _ _ _) = Refl

-- | Substitution above @x@ preserves 'TypeUnusedE' when the replacement is fresh at @x@.
typeUnusedESubst ::
    forall x.
    foreach (c :: Nat) (s :: Repl) (e :: Expr) ->
    LTNat x c ->
    FreshRepl x s ->
    TypeUnusedE x (replE s) ->
    TypeUnusedE x e ->
    TypeUnusedE x (substE c s e)
typeUnusedESubst c s e lt fr _ tue = typeUnusedSubstAbove c s e lt fr tue

-- | Decidable check for 'TypeUnusedE'.
checkTypeUnusedE :: foreach (x :: Nat) (e :: Expr) -> Maybe (TypeUnusedE x e)
checkTypeUnusedE = typeUnusedEDec

-- | Witness enforcing CORE.md §3.2 on 'ELet': non-@Many@ binders cannot occur as @TermVarTy@.
type LetTermVarOk :: Mult -> Expr -> Type
data LetTermVarOk pm b where
    LTVMany :: SubMult MMany pm -> LetTermVarOk pm b
    LTVUnused :: TypeUnusedE Zero b -> LetTermVarOk pm b

-- ---------------------------------------------------------------------------
-- Layered graded usage side-judgment
-- ---------------------------------------------------------------------------

-- | Graded usage checking for constructor argument lists aligned with telescope 'SlotTag's.
type FieldsUsageOk :: LinSig -> LEnv -> List SlotTag -> List Ty -> List RArg -> List LinField -> List Expr -> UsageCtx -> Type
data FieldsUsageOk lsig env ord xs kos fs es delta where
    FUsNil :: Is env -> FieldsUsageOk lsig env [] [] [] [] [] (zeroCtx env)
    FUsTy ::
        FieldsUsageOk lsig env ord xs kos fs es delta ->
        FieldsUsageOk lsig env (TagTy : ord) (x : xs) kos fs es delta
    FUsTyK ::
        FieldsUsageOk lsig env ord xs kos fs es delta ->
        FieldsUsageOk lsig env (TagTyK : ord) (x : xs) kos fs es delta
    FUsTyArr ::
        FieldsUsageOk lsig env ord xs kos fs es delta ->
        FieldsUsageOk lsig env (TagTyArr : ord) (x : xs) kos fs es delta
    FUsCo ::
        FieldsUsageOk lsig env ord xs kos fs es delta ->
        FieldsUsageOk lsig env (TagCo : ord) xs (ko : kos) fs es delta
    FUsTm ::
        Is m ->
        UsageOk lsig env e a deltaE ->
        FieldsUsageOk lsig env ord xs kos fs es deltaRest ->
        FieldsUsageOk lsig env (TagTm : ord) xs kos (MkLinField m a : fs) (e : es) (addCtx (scaleCtx m deltaE) deltaRest)
    FUsPrim ::
        Is m ->
        UsageOk lsig env e LBase deltaE ->
        FieldsUsageOk lsig env ord xs kos fs es deltaRest ->
        FieldsUsageOk lsig env (TagPrim : ord) xs kos (MkLinField m LBase : fs) (e : es) (addCtx (scaleCtx m deltaE) deltaRest)

-- | Graded usage checking for ordinary 'ECase' alternatives.
type AltsUsageOk :: LinSig -> LEnv -> Mult -> List LinCon -> List Expr -> LTy -> UsageCtx -> Type
data AltsUsageOk lsig env q cs alts r delta where
    AUsEmpty ::
        BotFreeCtx delta ->
        SameLen env delta ->
        AltsUsageOk lsig env q [] [] r delta
    AUsOne ::
        UsageOk lsig env alt (altLTy q ord fs r) delta ->
        AltsUsageOk lsig env q [MkLinCon ord fs] [alt] r delta
    AUsCons ::
        UsageOk lsig env alt (altLTy q ord fs r) deltaAlt ->
        AltsUsageOk lsig env q (c2 : cs) (a2 : alts) r deltaRest ->
        AltsUsageOk lsig env q (MkLinCon ord fs : c2 : cs) (alt : a2 : alts) r (supCtx deltaAlt deltaRest)

-- | Graded usage checking for retained 'ECaseR' alternatives.
type AltsRUsageOk :: LinSig -> LEnv -> Mult -> List LinCon -> List Expr -> LTy -> UsageCtx -> Type
data AltsRUsageOk lsig env q cs alts r delta where
    ARUsEmpty ::
        BotFreeCtx delta ->
        SameLen env delta ->
        AltsRUsageOk lsig env q [] [] r delta
    ARUsOne ::
        UsageOk lsig env alt (altRLTy q ord fs r) delta ->
        AltsRUsageOk lsig env q [MkLinCon ord fs] [alt] r delta
    ARUsCons ::
        UsageOk lsig env alt (altRLTy q ord fs r) deltaAlt ->
        AltsRUsageOk lsig env q (c2 : cs) (a2 : alts) r deltaRest ->
        AltsRUsageOk lsig env q (MkLinCon ord fs : c2 : cs) (alt : a2 : alts) r (supCtx deltaAlt deltaRest)

-- | Graded usage checking for literal case branches (each binds the matched literal at index 0).
type LitAltsUsageOk :: LinSig -> LEnv -> Mult -> List Expr -> LTy -> UsageCtx -> Type
data LitAltsUsageOk lsig env q arms r delta where
    LUsNil ::
        UsageOk lsig (LETerm LBase : env) def r (d0 : dd) ->
        SubUsage d0 (UMult q) ->
        LitAltsUsageOk lsig env q [def] r dd
    LUsCons ::
        UsageOk lsig (LETerm LBase : env) arm r (d0 : da) ->
        SubUsage d0 (UMult q) ->
        LitAltsUsageOk lsig env q (a2 : rest) r dr ->
        LitAltsUsageOk lsig env q (arm : a2 : rest) r (supCtx da dr)

-- | Graded usage side-judgment @lsig ; env ⊢ e : a | Δ@ over "DHCore.Dep.Syntax.Expr".
type UsageOk :: LinSig -> LEnv -> Expr -> LTy -> UsageCtx -> Type
data UsageOk lsig env e a delta where
    UVar ::
        Is env ->
        Is x ->
        Lookup env x (LETerm a) ->
        UsageOk lsig env (EVar x) a (singleCtx env x)
    UMatch ::
        Is env ->
        UsageOk lsig env (EMatch m) LMatch (zeroCtx env)
    UMultOne ::
        Is env ->
        UsageOk lsig env EMultOne LMult (zeroCtx env)
    UMultMany ::
        Is env ->
        UsageOk lsig env EMultMany LMult (zeroCtx env)
    UMultMul ::
        UsageOk lsig env p LMult dp ->
        UsageOk lsig env q LMult dq ->
        UsageOk lsig env (EMultMul p q) LMult (addCtx dp dq)
    ULit ::
        Is env ->
        UsageOk lsig env (ELit l) LBase (zeroCtx env)
    ULam ::
        UsageOk lsig (LETerm a : env) b r (d0 : delta) ->
        SubUsage d0 (UMult pm) ->
        UsageOk lsig env (ELam tm mp ty b) (LArr pm a r) delta
    ULamR ::
        UsageOk lsig (LETerm a : env) b r (d0 : delta) ->
        SubUsage d0 (UMult pm) ->
        UsageOk lsig env (ELamR tm vis mp ty b) (LArr pm a r) delta
    UApp ::
        Is pm ->
        UsageOk lsig env f (LArr pm a r) df ->
        UsageOk lsig env arg a da ->
        UsageOk lsig env (EApp f arg) r (addCtx df (scaleCtx pm da))
    UTLam ::
        UsageOk lsig (LEIrrel : env) b r (d0 : delta) ->
        SubUsage d0 UZero ->
        UsageOk lsig env (ETLam tm k b) (LAll r) delta
    UTApp ::
        UsageOk lsig env e (LAll r) delta ->
        UsageOk lsig env (ETApp e ty) r delta
    UCoLam ::
        UsageOk lsig (LEIrrel : env) b r (d0 : delta) ->
        SubUsage d0 UZero ->
        UsageOk lsig env (ECoLam t1 t2 b) (LCoArr r) delta
    UCoLamR ::
        UsageOk lsig (LEIrrel : env) b r (d0 : delta) ->
        SubUsage d0 UZero ->
        UsageOk lsig env (ECoLamR t1 t2 b) (LCoArr r) delta
    UCoApp ::
        UsageOk lsig env f (LCoArr r) delta ->
        UsageOk lsig env (ECoApp f co) r delta
    UCoAppR ::
        UsageOk lsig env f (LCoArr r) delta ->
        UsageOk lsig env (ECoAppR f rco) r delta
    USizeOrdApp ::
        UsageOk lsig env f (LCoArr r) delta ->
        UsageOk lsig env (ESizeOrdApp f ev) r delta
    USizeSubApp ::
        UsageOk lsig env f (LCoArr r) delta ->
        UsageOk lsig env (ESizeSubApp f sc) r delta
    UCast ::
        UsageOk lsig env e a delta ->
        UsageOk lsig env (ECast e co) a delta
    UCastR ::
        UsageOk lsig env e a delta ->
        UsageOk lsig env (ECastR e rco) a delta
    USubMult ::
        SubLTy sc a b ->
        UsageOk lsig env e a delta ->
        UsageOk lsig env (ESubMult e sc) b delta
    UCon ::
        Lookup lsig d cs ->
        Lookup cs i (MkLinCon ord fs) ->
        FieldsUsageOk lsig env ord xs kos fs es delta ->
        UsageOk lsig env (ECon d i ts ord xs kos es) (LCon d) delta
    UCase ::
        Is q ->
        Lookup lsig d cs ->
        UsageOk lsig env scrut (LCon d) ds ->
        AltsUsageOk lsig env q cs alts r da ->
        UsageOk lsig env (ECase qm scrut ty alts) r (addCtx (scaleCtx q ds) da)
    UCaseR ::
        Is q ->
        Lookup lsig d cs ->
        UsageOk lsig env scrut (LCon d) ds ->
        AltsRUsageOk lsig env q cs alts r da ->
        UsageOk lsig env (ECaseR qm idx scrut co ty alts) r (addCtx (scaleCtx q ds) da)
    UCaseMatch ::
        Is q ->
        UsageOk lsig env scrut LMatch ds ->
        UsageOk lsig env m r dm ->
        UsageOk lsig env u r du ->
        UsageOk lsig env (ECaseMatch scrut ty m u) r (addCtx (scaleCtx q ds) (supCtx dm du))
    UCaseLit ::
        Is q ->
        Is arms ->
        Is def ->
        UsageOk lsig env scrut LBase ds ->
        LitAltsUsageOk lsig env q (appendDef arms def) r da ->
        UsageOk lsig env (ECaseLit scrut ty ks arms def) r (addCtx (scaleCtx q ds) da)
    ULet ::
        Is pm ->
        Is b ->
        UsageOk lsig env e a de ->
        UsageOk lsig (LETerm a : env) b r (d0 : db) ->
        SubUsage d0 (UMult pm) ->
        LetTermVarOk pm b ->
        UsageOk lsig env (ELet mp ty e b) r (addCtx db (scaleCtx pm de))
    UFix ::
        UsageOk lsig (LETerm a : env) e a (d0 : de) ->
        UsageOk lsig env (EFix ty e) a (scaleCtx MMany de)
    UPack ::
        UsageOk lsig env payload a delta ->
        UsageOk lsig env (EPack schema w payload) (LExists a) delta
    UUnpack ::
        Is q ->
        UsageOk lsig env p (LExists a) dp ->
        UsageOk lsig (LETerm a : LEIrrel : env) body r (d0 : d1 : db) ->
        SubUsage d0 (UMult q) ->
        SubUsage d1 UZero ->
        UsageOk lsig env (EUnpack qm schema p ty body) r (addCtx db (scaleCtx q dp))
    UUnpackPack ::
        Is q ->
        UsageOk lsig env payload a dp ->
        UsageOk lsig (LETerm a : LEIrrel : env) body r (d0 : d1 : db) ->
        SubUsage d0 (UMult q) ->
        SubUsage d1 UZero ->
        UsageOk lsig env (EUnpackPack qm schema w payload body) r (addCtx db (scaleCtx q dp))
    UUnpackCase ::
        Is q ->
        Lookup lsig d cs ->
        UsageOk lsig env p (LExists (LCon d)) dp ->
        AltsUsageOk lsig (LEIrrel : env) q cs arms r (d0 : da) ->
        SubUsage d0 UZero ->
        UsageOk lsig env (EUnpackCase schema p ty arms) r (addCtx (scaleCtx q dp) da)
    UUnpackNested ::
        Is q ->
        Lookup lsig d cs ->
        UsageOk lsig env p (LExists (LExists (LCon d))) dp ->
        AltsUsageOk lsig (LEIrrel : LEIrrel : env) q cs arms r (d0 : d1 : da) ->
        SubUsage d0 UZero ->
        SubUsage d1 UZero ->
        UsageOk lsig env (EUnpackNested schema p ty arms) r (addCtx (scaleCtx q dp) da)
    UPrivateField ::
        UsageOk lsig env cur (LExists a) delta ->
        UsageOk lsig env (EPrivateField schema orig cur) a delta
    UObservedField ::
        UsageOk lsig env cur (LExists a) delta ->
        UsageOk lsig env (EObservedField schema cur terminal) a delta
    UObservedCase ::
        Is q ->
        Is d0 ->
        Lookup lsig d cs ->
        UsageOk lsig env orig (LExists (LCon d)) dorig ->
        UsageOk lsig env p (LExists (LCon d)) dp ->
        AltsUsageOk lsig (LETerm (LCon d) : LEIrrel : env) q cs arms r (d0 : d1 : da) ->
        SubUsage d1 UZero ->
        UsageOk lsig env (EObservedCase schema orig p ty arms) r (addCtx (scaleCtx q dp) (addCtx da (scaleUCtx d0 dorig)))
    UAbsurd ::
        BotFreeCtx delta ->
        SameLen env delta ->
        UsageOk lsig env (EAbsurd ty co) a delta

-- | Length invariant of 'FieldsUsageOk'.
fieldsUsageOkLen :: FieldsUsageOk lsig env ord xs kos fs es delta -> SameLen env delta
fieldsUsageOkLen (FUsNil (Is env)) = zeroCtxLen env
fieldsUsageOkLen (FUsTy dr) = fieldsUsageOkLen dr
fieldsUsageOkLen (FUsTyK dr) = fieldsUsageOkLen dr
fieldsUsageOkLen (FUsTyArr dr) = fieldsUsageOkLen dr
fieldsUsageOkLen (FUsCo dr) = fieldsUsageOkLen dr
fieldsUsageOkLen (FUsTm (Is m) de dr) = addCtxLen (scaleCtxLen m (usageOkLen de)) (fieldsUsageOkLen dr)
fieldsUsageOkLen (FUsPrim (Is m) de dr) = addCtxLen (scaleCtxLen m (usageOkLen de)) (fieldsUsageOkLen dr)

-- | 'BotFreeCtx' invariant of 'FieldsUsageOk'.
fieldsUsageOkBF :: FieldsUsageOk lsig env ord xs kos fs es delta -> BotFreeCtx delta
fieldsUsageOkBF (FUsNil (Is env)) = zeroCtxBF env
fieldsUsageOkBF (FUsTy dr) = fieldsUsageOkBF dr
fieldsUsageOkBF (FUsTyK dr) = fieldsUsageOkBF dr
fieldsUsageOkBF (FUsTyArr dr) = fieldsUsageOkBF dr
fieldsUsageOkBF (FUsCo dr) = fieldsUsageOkBF dr
fieldsUsageOkBF (FUsTm (Is m) de dr) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen m (usageOkLen de))) (fieldsUsageOkLen dr))
        (scaleCtxBF m (usageOkBF de))
        (fieldsUsageOkBF dr)
fieldsUsageOkBF (FUsPrim (Is m) de dr) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen m (usageOkLen de))) (fieldsUsageOkLen dr))
        (scaleCtxBF m (usageOkBF de))
        (fieldsUsageOkBF dr)

-- | Length invariant of 'AltsUsageOk'.
altsUsageOkLen :: AltsUsageOk lsig env q cs alts r delta -> SameLen env delta
altsUsageOkLen (AUsEmpty _ l) = l
altsUsageOkLen (AUsOne d) = usageOkLen d
altsUsageOkLen (AUsCons d r) = supCtxLen (usageOkLen d) (altsUsageOkLen r)

-- | 'BotFreeCtx' invariant of 'AltsUsageOk'.
altsUsageOkBF :: AltsUsageOk lsig env q cs alts r delta -> BotFreeCtx delta
altsUsageOkBF (AUsEmpty bf _) = bf
altsUsageOkBF (AUsOne d) = usageOkBF d
altsUsageOkBF (AUsCons d r) =
    supCtxBF
        (sameLenTrans (sameLenSym (usageOkLen d)) (altsUsageOkLen r))
        (usageOkBF d)
        (altsUsageOkBF r)

-- | Length invariant of 'AltsRUsageOk'.
altsRUsageOkLen :: AltsRUsageOk lsig env q cs alts r delta -> SameLen env delta
altsRUsageOkLen (ARUsEmpty _ l) = l
altsRUsageOkLen (ARUsOne d) = usageOkLen d
altsRUsageOkLen (ARUsCons d r) = supCtxLen (usageOkLen d) (altsRUsageOkLen r)

-- | 'BotFreeCtx' invariant of 'AltsRUsageOk'.
altsRUsageOkBF :: AltsRUsageOk lsig env q cs alts r delta -> BotFreeCtx delta
altsRUsageOkBF (ARUsEmpty bf _) = bf
altsRUsageOkBF (ARUsOne d) = usageOkBF d
altsRUsageOkBF (ARUsCons d r) =
    supCtxBF
        (sameLenTrans (sameLenSym (usageOkLen d)) (altsRUsageOkLen r))
        (usageOkBF d)
        (altsRUsageOkBF r)

-- | Length invariant of 'LitAltsUsageOk'.
litAltsUsageOkLen :: LitAltsUsageOk lsig env q arms r delta -> SameLen env delta
litAltsUsageOkLen (LUsNil d _) = case usageOkLen d of SameLenCons _ _ l -> l
litAltsUsageOkLen (LUsCons d _ r) = case usageOkLen d of
    SameLenCons _ _ l -> supCtxLen l (litAltsUsageOkLen r)

-- | 'BotFreeCtx' invariant of 'LitAltsUsageOk'.
litAltsUsageOkBF :: LitAltsUsageOk lsig env q arms r delta -> BotFreeCtx delta
litAltsUsageOkBF (LUsNil d _) = case usageOkBF d of BFCCons _ _ bf -> bf
litAltsUsageOkBF (LUsCons d _ r) = case (usageOkLen d, usageOkBF d) of
    (SameLenCons _ _ l, BFCCons _ _ bf) ->
        supCtxBF (sameLenTrans (sameLenSym l) (litAltsUsageOkLen r)) bf (litAltsUsageOkBF r)

-- | Length invariant of 'UsageOk': every usage context matches its scope length.
usageOkLen :: UsageOk lsig env e a delta -> SameLen env delta
usageOkLen (UVar (Is env) (Is x) _) = singleCtxLen env x
usageOkLen (UMatch (Is env)) = zeroCtxLen env
usageOkLen (UMultOne (Is env)) = zeroCtxLen env
usageOkLen (UMultMany (Is env)) = zeroCtxLen env
usageOkLen (UMultMul dp dq) = addCtxLen (usageOkLen dp) (usageOkLen dq)
usageOkLen (ULit (Is env)) = zeroCtxLen env
usageOkLen (ULam d _) = case usageOkLen d of SameLenCons _ _ l -> l
usageOkLen (ULamR d _) = case usageOkLen d of SameLenCons _ _ l -> l
usageOkLen (UApp (Is pm) df da) = addCtxLen (usageOkLen df) (scaleCtxLen pm (usageOkLen da))
usageOkLen (UTLam d _) = case usageOkLen d of SameLenCons _ _ l -> l
usageOkLen (UTApp d) = usageOkLen d
usageOkLen (UCoLam d _) = case usageOkLen d of SameLenCons _ _ l -> l
usageOkLen (UCoLamR d _) = case usageOkLen d of SameLenCons _ _ l -> l
usageOkLen (UCoApp d) = usageOkLen d
usageOkLen (UCoAppR d) = usageOkLen d
usageOkLen (USizeOrdApp d) = usageOkLen d
usageOkLen (USizeSubApp d) = usageOkLen d
usageOkLen (UCast d) = usageOkLen d
usageOkLen (UCastR d) = usageOkLen d
usageOkLen (USubMult _ d) = usageOkLen d
usageOkLen (UCon _ _ dfs) = fieldsUsageOkLen dfs
usageOkLen (UCase (Is q) _ ds da) = addCtxLen (scaleCtxLen q (usageOkLen ds)) (altsUsageOkLen da)
usageOkLen (UCaseR (Is q) _ ds da) = addCtxLen (scaleCtxLen q (usageOkLen ds)) (altsRUsageOkLen da)
usageOkLen (UCaseMatch (Is q) ds dm du) = addCtxLen (scaleCtxLen q (usageOkLen ds)) (supCtxLen (usageOkLen dm) (usageOkLen du))
usageOkLen (UCaseLit (Is q) _ _ ds da) = addCtxLen (scaleCtxLen q (usageOkLen ds)) (litAltsUsageOkLen da)
usageOkLen (ULet (Is pm) _ de db _ _) = case usageOkLen db of SameLenCons _ _ lb -> addCtxLen lb (scaleCtxLen pm (usageOkLen de))
usageOkLen (UFix de) = case usageOkLen de of SameLenCons _ _ l -> scaleCtxLen MMany l
usageOkLen (UPack d) = usageOkLen d
usageOkLen (UUnpack (Is q) dp db _ _) = case usageOkLen db of SameLenCons _ _ (SameLenCons _ _ lb) -> addCtxLen lb (scaleCtxLen q (usageOkLen dp))
usageOkLen (UUnpackPack (Is q) dp db _ _) = case usageOkLen db of SameLenCons _ _ (SameLenCons _ _ lb) -> addCtxLen lb (scaleCtxLen q (usageOkLen dp))
usageOkLen (UUnpackCase (Is q) _ dp da _) = case altsUsageOkLen da of SameLenCons _ _ la -> addCtxLen (scaleCtxLen q (usageOkLen dp)) la
usageOkLen (UUnpackNested (Is q) _ dp da _ _) = case altsUsageOkLen da of SameLenCons _ _ (SameLenCons _ _ la) -> addCtxLen (scaleCtxLen q (usageOkLen dp)) la
usageOkLen (UPrivateField d) = usageOkLen d
usageOkLen (UObservedField d) = usageOkLen d
usageOkLen (UObservedCase (Is q) (Is d0) _ dorig dp da _) = case altsUsageOkLen da of
    SameLenCons _ _ (SameLenCons _ _ la) -> addCtxLen (scaleCtxLen q (usageOkLen dp)) (addCtxLen la (scaleUCtxLen d0 (usageOkLen dorig)))
usageOkLen (UAbsurd _ l) = l

-- | 'BotFreeCtx' invariant of 'UsageOk': declarative usage contexts never contain 'UBot'.
usageOkBF :: UsageOk lsig env e a delta -> BotFreeCtx delta
usageOkBF (UVar (Is env) (Is x) _) = singleCtxBF env x
usageOkBF (UMatch (Is env)) = zeroCtxBF env
usageOkBF (UMultOne (Is env)) = zeroCtxBF env
usageOkBF (UMultMany (Is env)) = zeroCtxBF env
usageOkBF (UMultMul dp dq) =
    addCtxBF
        (sameLenTrans (sameLenSym (usageOkLen dp)) (usageOkLen dq))
        (usageOkBF dp)
        (usageOkBF dq)
usageOkBF (ULit (Is env)) = zeroCtxBF env
usageOkBF (ULam d _) = case usageOkBF d of BFCCons _ _ bf -> bf
usageOkBF (ULamR d _) = case usageOkBF d of BFCCons _ _ bf -> bf
usageOkBF (UApp (Is pm) df da) =
    addCtxBF
        (sameLenTrans (sameLenSym (usageOkLen df)) (scaleCtxLen pm (usageOkLen da)))
        (usageOkBF df)
        (scaleCtxBF pm (usageOkBF da))
usageOkBF (UTLam d _) = case usageOkBF d of BFCCons _ _ bf -> bf
usageOkBF (UTApp d) = usageOkBF d
usageOkBF (UCoLam d _) = case usageOkBF d of BFCCons _ _ bf -> bf
usageOkBF (UCoLamR d _) = case usageOkBF d of BFCCons _ _ bf -> bf
usageOkBF (UCoApp d) = usageOkBF d
usageOkBF (UCoAppR d) = usageOkBF d
usageOkBF (USizeOrdApp d) = usageOkBF d
usageOkBF (USizeSubApp d) = usageOkBF d
usageOkBF (UCast d) = usageOkBF d
usageOkBF (UCastR d) = usageOkBF d
usageOkBF (USubMult _ d) = usageOkBF d
usageOkBF (UCon _ _ dfs) = fieldsUsageOkBF dfs
usageOkBF (UCase (Is q) _ ds da) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen q (usageOkLen ds))) (altsUsageOkLen da))
        (scaleCtxBF q (usageOkBF ds))
        (altsUsageOkBF da)
usageOkBF (UCaseR (Is q) _ ds da) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen q (usageOkLen ds))) (altsRUsageOkLen da))
        (scaleCtxBF q (usageOkBF ds))
        (altsRUsageOkBF da)
usageOkBF (UCaseMatch (Is q) ds dm du) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen q (usageOkLen ds))) (supCtxLen (usageOkLen dm) (usageOkLen du)))
        (scaleCtxBF q (usageOkBF ds))
        (supCtxBF (sameLenTrans (sameLenSym (usageOkLen dm)) (usageOkLen du)) (usageOkBF dm) (usageOkBF du))
usageOkBF (UCaseLit (Is q) _ _ ds da) =
    addCtxBF
        (sameLenTrans (sameLenSym (scaleCtxLen q (usageOkLen ds))) (litAltsUsageOkLen da))
        (scaleCtxBF q (usageOkBF ds))
        (litAltsUsageOkBF da)
usageOkBF (ULet (Is pm) _ de db _ _) = case (usageOkLen db, usageOkBF db) of
    (SameLenCons _ _ lb, BFCCons _ _ bfb) ->
        addCtxBF (sameLenTrans (sameLenSym lb) (scaleCtxLen pm (usageOkLen de))) bfb (scaleCtxBF pm (usageOkBF de))
usageOkBF (UFix de) = case usageOkBF de of BFCCons _ _ bf -> scaleCtxBF MMany bf
usageOkBF (UPack d) = usageOkBF d
usageOkBF (UUnpack (Is q) dp db _ _) = case (usageOkLen db, usageOkBF db) of
    (SameLenCons _ _ (SameLenCons _ _ lb), BFCCons _ _ (BFCCons _ _ bfb)) ->
        addCtxBF (sameLenTrans (sameLenSym lb) (scaleCtxLen q (usageOkLen dp))) bfb (scaleCtxBF q (usageOkBF dp))
usageOkBF (UUnpackPack (Is q) dp db _ _) = case (usageOkLen db, usageOkBF db) of
    (SameLenCons _ _ (SameLenCons _ _ lb), BFCCons _ _ (BFCCons _ _ bfb)) ->
        addCtxBF (sameLenTrans (sameLenSym lb) (scaleCtxLen q (usageOkLen dp))) bfb (scaleCtxBF q (usageOkBF dp))
usageOkBF (UUnpackCase (Is q) _ dp da _) = case (altsUsageOkLen da, altsUsageOkBF da) of
    (SameLenCons _ _ la, BFCCons _ _ bfa) ->
        addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen q (usageOkLen dp))) la) (scaleCtxBF q (usageOkBF dp)) bfa
usageOkBF (UUnpackNested (Is q) _ dp da _ _) = case (altsUsageOkLen da, altsUsageOkBF da) of
    (SameLenCons _ _ (SameLenCons _ _ la), BFCCons _ _ (BFCCons _ _ bfa)) ->
        addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen q (usageOkLen dp))) la) (scaleCtxBF q (usageOkBF dp)) bfa
usageOkBF (UPrivateField d) = usageOkBF d
usageOkBF (UObservedField d) = usageOkBF d
usageOkBF (UObservedCase (Is q) (Is d0) _ dorig dp da _) = case (altsUsageOkLen da, altsUsageOkBF da) of
    (SameLenCons _ _ (SameLenCons _ _ la), BFCCons _ b0 (BFCCons _ _ bfa)) ->
        let lOrig = scaleUCtxLen d0 (usageOkLen dorig)
            lTail = addCtxLen la lOrig
            bfTail = addCtxBF (sameLenTrans (sameLenSym la) lOrig) bfa (scaleUCtxBF d0 b0 (usageOkBF dorig))
         in addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen q (usageOkLen dp))) lTail) (scaleCtxBF q (usageOkBF dp)) bfTail
usageOkBF (UAbsurd bf _) = bf

-- ---------------------------------------------------------------------------
-- Sound-by-construction algorithmic usage checker
-- ---------------------------------------------------------------------------

-- | Verified output of 'checkUsageOk': an inferred usage context and 'UsageOk' witness.
data CheckedUsage (lsig :: LinSig) (env :: LEnv) (e :: Expr) (a :: LTy) where
    CheckedUsage :: foreach (delta :: UsageCtx) -> UsageOk lsig env e a delta -> CheckedUsage lsig env e a

-- | Verified output of checking constructor fields.
data CheckedFields (lsig :: LinSig) (env :: LEnv) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (fs :: List LinField) (es :: List Expr) where
    CheckedFields ::
        foreach (delta :: UsageCtx) ->
        FieldsUsageOk lsig env ord xs kos fs es delta ->
        CheckedFields lsig env ord xs kos fs es

-- | Check a list of constructor fields against their linear field specifications.
checkFields ::
    foreach (lsig :: LinSig) (env :: LEnv) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (fs :: List LinField) (es :: List Expr) ->
    Maybe (CheckedFields lsig env ord xs kos fs es)
checkFields lsig env ord xs kos fs es = case ord of
    [] -> case xs of
        [] -> case kos of
            [] -> case fs of
                [] -> case es of
                    [] -> Just (CheckedFields (zeroCtx env) (FUsNil (Is env)))
                    _ -> Nothing
                _ -> Nothing
            _ -> Nothing
        _ -> Nothing
    TagTy : ord' -> case xs of
        _ : xs' -> case checkFields lsig env ord' xs' kos fs es of
            Just (CheckedFields d dr) -> Just (CheckedFields d (FUsTy dr))
            Nothing -> Nothing
        [] -> Nothing
    TagTyK : ord' -> case xs of
        _ : xs' -> case checkFields lsig env ord' xs' kos fs es of
            Just (CheckedFields d dr) -> Just (CheckedFields d (FUsTyK dr))
            Nothing -> Nothing
        [] -> Nothing
    TagTyArr : ord' -> case xs of
        _ : xs' -> case checkFields lsig env ord' xs' kos fs es of
            Just (CheckedFields d dr) -> Just (CheckedFields d (FUsTyArr dr))
            Nothing -> Nothing
        [] -> Nothing
    TagCo : ord' -> case kos of
        _ : kos' -> case checkFields lsig env ord' xs kos' fs es of
            Just (CheckedFields d dr) -> Just (CheckedFields d (FUsCo dr))
            Nothing -> Nothing
        [] -> Nothing
    TagTm : ord' -> case fs of
        MkLinField m a : fs' -> case es of
            e : es' -> case checkUsageOk lsig env e a of
                Just (CheckedUsage de d) -> case checkFields lsig env ord' xs kos fs' es' of
                    Just (CheckedFields dr drs) -> Just (CheckedFields (addCtx (scaleCtx m de) dr) (FUsTm (Is m) d drs))
                    Nothing -> Nothing
                Nothing -> Nothing
            [] -> Nothing
        [] -> Nothing
    TagPrim : ord' -> case fs of
        MkLinField m a : fs' -> case a of
            LBase -> case es of
                e : es' -> case checkUsageOk lsig env e LBase of
                    Just (CheckedUsage de d) -> case checkFields lsig env ord' xs kos fs' es' of
                        Just (CheckedFields dr drs) -> Just (CheckedFields (addCtx (scaleCtx m de) dr) (FUsPrim (Is m) d drs))
                        Nothing -> Nothing
                    Nothing -> Nothing
                [] -> Nothing
            _ -> Nothing
        [] -> Nothing

-- | Decidable check for CORE.md §3.2 'LetTermVarOk'.
checkLetTermVarOk :: foreach (pm :: Mult) (b :: Expr) -> Maybe (LetTermVarOk pm b)
checkLetTermVarOk pm b = case checkSubMult MMany pm of
    Just dm -> Just (LTVMany dm)
    Nothing -> case checkTypeUnusedE Zero b of
        Just tue -> Just (LTVUnused tue)
        Nothing -> Nothing

-- | Propositional equality on 'SlotTag'.
eqSlotTag :: foreach (a :: SlotTag) (b :: SlotTag) -> Maybe (a :~: b)
eqSlotTag TagTy TagTy = Just Refl
eqSlotTag TagTyK TagTyK = Just Refl
eqSlotTag TagTyArr TagTyArr = Just Refl
eqSlotTag TagCo TagCo = Just Refl
eqSlotTag TagTm TagTm = Just Refl
eqSlotTag TagPrim TagPrim = Just Refl
eqSlotTag _ _ = Nothing

-- | Propositional equality on lists of 'SlotTag'.
eqSlotTags :: foreach (xs :: List SlotTag) (ys :: List SlotTag) -> Maybe (xs :~: ys)
eqSlotTags [] [] = Just Refl
eqSlotTags (x : xs) (y : ys) = case eqSlotTag x y of
    Just Refl -> case eqSlotTags xs ys of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqSlotTags _ _ = Nothing

-- | Verified output of checking case alternatives.
data CheckedAlts (lsig :: LinSig) (env :: LEnv) (q :: Mult) (cs :: List LinCon) (alts :: List Expr) (r :: LTy) where
    CheckedAlts ::
        foreach (delta :: UsageCtx) ->
        AltsUsageOk lsig env q cs alts r delta ->
        CheckedAlts lsig env q cs alts r

-- | Check a list of case alternatives against constructor specifications at grade @q@.
checkAlts ::
    foreach (lsig :: LinSig) (env :: LEnv) (q :: Mult) (cs :: List LinCon) (alts :: List Expr) (r :: LTy) ->
    Maybe (CheckedAlts lsig env q cs alts r)
checkAlts lsig env q cs alts r = case cs of
    [] -> case alts of
        [] -> Just (CheckedAlts (zeroCtx env) (AUsEmpty (zeroCtxBF env) (zeroCtxLen env)))
        _ -> Nothing
    c1 : csRest -> case c1 of
        MkLinCon ord fs -> case csRest of
            [] -> case alts of
                alt : altsRest -> case altsRest of
                    [] -> case checkUsageOk lsig env alt (altLTy q ord fs r) of
                        Just (CheckedUsage d da) -> Just (CheckedAlts d (AUsOne da))
                        Nothing -> Nothing
                    _ -> Nothing
                [] -> Nothing
            c2 : cs2 -> case alts of
                alt : altsRest -> case altsRest of
                    a2 : alts2 -> case checkUsageOk lsig env alt (altLTy q ord fs r) of
                        Just (CheckedUsage d1 da1) -> case checkAlts lsig env q (c2 : cs2) (a2 : alts2) r of
                            Just (CheckedAlts d2 dar) -> Just (CheckedAlts (supCtx d1 d2) (AUsCons da1 dar))
                            Nothing -> Nothing
                        Nothing -> Nothing
                    [] -> Nothing
                [] -> Nothing

-- | Synthesized graded type and 'UsageOk' derivation for elimination heads.
data SynthUsage (lsig :: LinSig) (env :: LEnv) (e :: Expr) where
    SynthUsage ::
        foreach (a :: LTy) (delta :: UsageCtx) ->
        UsageOk lsig env e a delta ->
        SynthUsage lsig env e

-- | Bidirectional synthesis for variables, constructors, and eliminations.
synthUsageOk ::
    foreach (lsig :: LinSig) (env :: LEnv) (e :: Expr) ->
    Maybe (SynthUsage lsig env e)
synthUsageOk lsig env e = case e of
    EVar x -> case lookupAt env x of
        Just (Found (LETerm a) l) -> Just (SynthUsage a (singleCtx env x) (UVar (Is env) (Is x) l))
        _ -> Nothing
    EMatch _ -> Just (SynthUsage LMatch (zeroCtx env) (UMatch (Is env)))
    EMultOne -> Just (SynthUsage LMult (zeroCtx env) (UMultOne (Is env)))
    EMultMany -> Just (SynthUsage LMult (zeroCtx env) (UMultMany (Is env)))
    EMultMul p q -> case checkUsageOk lsig env p LMult of
        Just (CheckedUsage dp dP) -> case checkUsageOk lsig env q LMult of
            Just (CheckedUsage dq dQ) -> Just (SynthUsage LMult (addCtx dp dq) (UMultMul dP dQ))
            Nothing -> Nothing
        Nothing -> Nothing
    ELit _ -> Just (SynthUsage LBase (zeroCtx env) (ULit (Is env)))
    EApp f arg -> case synthUsageOk lsig env f of
        Just (SynthUsage (LArr pm a r) df dF) -> case checkUsageOk lsig env arg a of
            Just (CheckedUsage da dA) -> Just (SynthUsage r (addCtx df (scaleCtx pm da)) (UApp (Is pm) dF dA))
            Nothing -> Nothing
        _ -> Nothing
    ETApp e0 _ -> case synthUsageOk lsig env e0 of
        Just (SynthUsage (LAll r) d dE) -> Just (SynthUsage r d (UTApp dE))
        _ -> Nothing
    ECoApp e0 _ -> case synthUsageOk lsig env e0 of
        Just (SynthUsage (LCoArr r) d dE) -> Just (SynthUsage r d (UCoApp dE))
        _ -> Nothing
    ECoAppR e0 _ -> case synthUsageOk lsig env e0 of
        Just (SynthUsage (LCoArr r) d dE) -> Just (SynthUsage r d (UCoAppR dE))
        _ -> Nothing
    ECon d i _ ord xs kos es -> case lookupAt lsig d of
        Just (Found cs ld) -> case lookupAt cs i of
            Just (Found (MkLinCon ord' fs) li) -> case eqSlotTags ord' ord of
                Just Refl -> case checkFields lsig env ord xs kos fs es of
                    Just (CheckedFields delta dfs) -> Just (SynthUsage (LCon d) delta (UCon ld li dfs))
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    _ -> Nothing

-- | Sound-by-construction usage checker returning a verified 'UsageOk' derivation.
checkUsageOk ::
    foreach (lsig :: LinSig) (env :: LEnv) (e :: Expr) (a :: LTy) ->
    Maybe (CheckedUsage lsig env e a)
checkUsageOk lsig env e a = case e of
    EVar x -> case lookupAt env x of
        Just (Found (LETerm a') l) -> case eqLTy a' a of
            Just Refl -> Just (CheckedUsage (singleCtx env x) (UVar (Is env) (Is x) l))
            Nothing -> Nothing
        _ -> Nothing
    EMatch _ -> case a of
        LMatch -> Just (CheckedUsage (zeroCtx env) (UMatch (Is env)))
        _ -> Nothing
    EMultOne -> case a of
        LMult -> Just (CheckedUsage (zeroCtx env) (UMultOne (Is env)))
        _ -> Nothing
    EMultMany -> case a of
        LMult -> Just (CheckedUsage (zeroCtx env) (UMultMany (Is env)))
        _ -> Nothing
    EMultMul p q -> case a of
        LMult -> case checkUsageOk lsig env p LMult of
            Just (CheckedUsage dp dP) -> case checkUsageOk lsig env q LMult of
                Just (CheckedUsage dq dQ) -> Just (CheckedUsage (addCtx dp dq) (UMultMul dP dQ))
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    ELit _ -> case a of
        LBase -> Just (CheckedUsage (zeroCtx env) (ULit (Is env)))
        _ -> Nothing
    ELam _ _ _ b -> case a of
        LArr pm dom r -> case checkUsageOk lsig (LETerm dom : env) b r of
            Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 (UMult pm) of
                Just sub -> Just (CheckedUsage db (ULam d sub))
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ELamR _ _ _ _ b -> case a of
        LArr pm dom r -> case checkUsageOk lsig (LETerm dom : env) b r of
            Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 (UMult pm) of
                Just sub -> Just (CheckedUsage db (ULamR d sub))
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    EApp f arg -> case synthUsageOk lsig env f of
        Just (SynthUsage (LArr pm dom r') df dF) -> case eqLTy r' a of
            Just Refl -> case checkUsageOk lsig env arg dom of
                Just (CheckedUsage da dA) -> Just (CheckedUsage (addCtx df (scaleCtx pm da)) (UApp (Is pm) dF dA))
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    ETLam _ _ b -> case a of
        LAll r -> case checkUsageOk lsig (LEIrrel : env) b r of
            Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 UZero of
                Just sub -> Just (CheckedUsage db (UTLam d sub))
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ETApp e0 _ -> case synthUsageOk lsig env e0 of
        Just (SynthUsage (LAll r') d dE) -> case eqLTy r' a of
            Just Refl -> Just (CheckedUsage d (UTApp dE))
            Nothing -> Nothing
        _ -> Nothing
    ECoLam _ _ b -> case a of
        LCoArr r -> case checkUsageOk lsig (LEIrrel : env) b r of
            Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 UZero of
                Just sub -> Just (CheckedUsage db (UCoLam d sub))
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ECoLamR _ _ b -> case a of
        LCoArr r -> case checkUsageOk lsig (LEIrrel : env) b r of
            Just (CheckedUsage (d0 : db) d) -> case checkSubUsage d0 UZero of
                Just sub -> Just (CheckedUsage db (UCoLamR d sub))
                Nothing -> Nothing
            _ -> Nothing
        _ -> Nothing
    ECoApp e0 _ -> case synthUsageOk lsig env e0 of
        Just (SynthUsage (LCoArr r') d dE) -> case eqLTy r' a of
            Just Refl -> Just (CheckedUsage d (UCoApp dE))
            Nothing -> Nothing
        _ -> Nothing
    ECoAppR e0 _ -> case synthUsageOk lsig env e0 of
        Just (SynthUsage (LCoArr r') d dE) -> case eqLTy r' a of
            Just Refl -> Just (CheckedUsage d (UCoAppR dE))
            Nothing -> Nothing
        _ -> Nothing
    ECast e0 _ -> case checkUsageOk lsig env e0 a of
        Just (CheckedUsage d de) -> Just (CheckedUsage d (UCast de))
        Nothing -> Nothing
    ECastR e0 _ -> case checkUsageOk lsig env e0 a of
        Just (CheckedUsage d de) -> Just (CheckedUsage d (UCastR de))
        Nothing -> Nothing
    ECon d i _ ord xs kos es -> case a of
        LCon d' -> case eqNat d d' of
            Just Refl -> case lookupAt lsig d of
                Just (Found cs ld) -> case lookupAt cs i of
                    Just (Found (MkLinCon ord' fs) li) -> case eqSlotTags ord' ord of
                        Just Refl -> case checkFields lsig env ord xs kos fs es of
                            Just (CheckedFields delta dfs) -> Just (CheckedUsage delta (UCon ld li dfs))
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    ECase _ scrut _ alts -> case synthUsageOk lsig env scrut of
        Just (SynthUsage (LCon d) ds dS) -> case lookupAt lsig d of
            Just (Found cs ld) -> case checkAlts lsig env MOne cs alts a of
                Just (CheckedAlts da dA) -> Just (CheckedUsage (addCtx (scaleCtx MOne ds) da) (UCase (Is MOne) ld dS dA))
                Nothing -> case checkAlts lsig env MMany cs alts a of
                    Just (CheckedAlts da dA) -> Just (CheckedUsage (addCtx (scaleCtx MMany ds) da) (UCase (Is MMany) ld dS dA))
                    Nothing -> Nothing
            Nothing -> Nothing
        _ -> Nothing
    EFix _ e0 -> case checkUsageOk lsig (LETerm a : env) e0 a of
        Just (CheckedUsage (_ : de) d) -> Just (CheckedUsage (scaleCtx MMany de) (UFix d))
        _ -> Nothing
    EPack _ _ payload -> case a of
        LExists inner -> case checkUsageOk lsig env payload inner of
            Just (CheckedUsage d dp) -> Just (CheckedUsage d (UPack dp))
            Nothing -> Nothing
        _ -> Nothing
    EAbsurd _ _ -> Just (CheckedUsage (zeroCtx env) (UAbsurd (zeroCtxBF env) (zeroCtxLen env)))
    _ -> Nothing

-- | Check a closed expression against a graded type skeleton.
checkUsageClosed :: foreach (lsig :: LinSig) (e :: Expr) (a :: LTy) -> Maybe (UsageOk lsig [] e a [])
checkUsageClosed lsig e a = case checkUsageOk lsig [] e a of
    Just (CheckedUsage [] d) -> Just d
    _ -> Nothing
