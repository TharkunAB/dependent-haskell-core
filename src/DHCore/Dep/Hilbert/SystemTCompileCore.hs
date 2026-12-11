{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Core metatheory for the typed System T fragment compiler:

  * Open System T combinator typing ('HasTOpen'), verified typed bracket
    abstraction ('absTOTyped'), and closing into 'HasSysT' ('closeTOTyped').
  * Determinism of System T weak-head reduction ('tWhnfStepUnique',
    'isNumeralUnique').
  * Wrapper-free binary Tait reducibility ('TRel') yielding fuel-free
    operational strong normalization ('sysTNormalizes' :: 'HasSysT' e 'TNat' ->
    'HaltsNat' e) and bracket abstraction adequacy ('tRelAbsTO').
  * Runtime 'RTerm' adequacy lemmas and the strictly positive logical relation
    'RAdeq' linking erased Dependent Core evaluation ('RStepsTo') to compiled
    System T combinators ('IsNumeral').

See Note [Wrapper-free binary Tait reducibility] and
Note [Strictly positive RAdeq via deterministic wrapper unwrapping].
-}
module DHCore.Dep.Hilbert.SystemTCompileCore (
    -- * Open System T combinators and derived typing rules
    HasTOpen (..),
    hasTOpenType,
    inspectVal,
    dropZeroTOTyped,
    substTODropZero,
    tIOpenTyped,
    absTOTyped,
    closeTOTyped,
    substTOClosedEq,
    natToTOpenTyped,
    zeroOfTOTyped,
    recStepTOTyped,
    appZOptTyped,
    drop2ZTyped,
    recStepOptTyped,
    tKConstOpen,
    tSKKOpen,
    tSArgZOpen,

    -- * Weak-head determinism and numeral uniqueness
    TWhnfNF (..),
    tWhnfNFNoStep,
    tWhnfStepUnique,
    tWhnfStepsNFEq,
    isNumeralUnique,
    whnfStepTarget,
    whnfStepsTarget,
    numeralIs,
    numeralPrependStep,
    numeralPrependSteps,

    -- * Wrapper-free binary Tait reducibility and operational strong normalization
    EqNat (..),
    TRel,
    tRelStepL,
    tRelStepR,
    tRelStepsL,
    tRelStepsR,
    tRelS,
    tRelK,
    tRelZ,
    tRelSucc,
    tRelRec,
    tRelSysT,
    sysTNormalizes,
    EnvTRel (..),
    lookupEnvTRel,
    tRelAbsTO,
    tRelAppZOpt,
    fundTRelOpen,
    tRelCloseTO,

    -- * Slot-order predicates and runtime RTerm lemmas
    AllErasedTags (..),
    OneFieldTags (..),
    allErasedReady,
    oneFieldReady,
    natRConReady,
    rStepsAppL,
    rStepsUnbox,
    rStepsCoApp,
    rStepsCaseScrut,
    rStepsCaseRScrut,
    rApplyOrdSteps,
    rStepFwd,
    rStepsToValFwd,
    shiftRTermNStep,
    closeRLam,
    closeRBox,
    closeRCoLam,
    closeRApp,
    closeRUnbox,
    closeRCoApp,
    closeRCon,
    closeRCase,
    closeRCaseR,
    closeRLet,
    closeRFix,
    closeRTermsAt (..),
    closeRTerms,
    closeRVar,
    closeRAtAbove,
    unwrapRConSteps,

    -- * Strictly positive runtime adequacy logical relation (RAdeq)
    Both (..),
    RIsNumeral (..),
    rIsNumeralStepBwd,
    rIsNumeralStepFwd,
    NatAdeq (..),
    EnumAdeq (..),
    MatchAdeq (..),
    WrapVal (..),
    RAdeq,
    tRelTransfer,
    rAdeqRStepBwd,
    rAdeqRStepsBwd,
    rAdeqRStepFwd,
    rAdeqRStepsFwd,
    rAdeqTStepBwd,
    rAdeqTStepsBwd,
    rAdeqUnwrapField,
    rAdeqWrapIntro,
    rAdeqNatIntroZero,
    rAdeqNatIntroSucc,
    rAdeqEnumIntro,
    rAdeqMatchIntro,
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..), shiftRTerm (..), substRTerm (..), substRTerms (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, substShiftRTerm, substSubstRTerm)
import DHCore.Dep.EraseThm.Step (RStep (..), RStepsTo, RValue (..), rApplyOrd (..), rStepUnique, rValueNoStep)
import DHCore.Dep.Hilbert.BetaSyntax (TTerm (..), TTy (..))
import DHCore.Dep.Hilbert.SystemT (HaltsNat (..), HasSysT (..), IsNumeral (..), TWhnfStep (..), TWhnfStepsTo (..))
import DHCore.Dep.Hilbert.SystemTCompileSyntax (SysTTyDesc (..), TOpen (..), closeRAt (..), closeTO (..), descToTTy (..), natToRCon (..), natToTOpen (..), shiftRTermN (..), unwrapR (..), wrapFinishAlt (..), wrapUnwrapAlt (..))
import DHCore.Dep.Prim (PrimLit (LInt))
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldStep (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (MatchFlag (..), SlotTag (..), matchFlagTag (..))
import Data.Kind (Type)
import Data.List.Dependent.All (Lookup (..))
import Data.List.Thinning.Dependent (thick (..))
import Data.Logic.SystemT.Relation.Dependent
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (LE (..), LTNat, leRefl, leSuccR, ltZeroSucc)
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

{- Note [Strictly positive RAdeq via deterministic wrapper unwrapping]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The adequacy logical relation @RAdeq desc u r@ connects a compiled System T
term @u :: TTerm@ to an erased Dependent Core runtime term @r :: RTerm@ by
structural recursion on the finite descriptor @desc :: SysTTyDesc@.

For an acyclic wrapper @TDWrap d ord inner@, an existential wrapper datatype
holding @RAdeq inner u x@ would create mutual recursion between a datatype and
a closed type family, which GHC's syntactic positivity checker rejects. Instead,
@RAdeq (TDWrap d ord inner) u r@ is a plain non-recursive pair ('Both') of:

  1. @WrapVal d ord r@: a non-recursive witness that @r@ steps to
     @RCon (Succ d) Zero ord [x]@ for some field @x@.
  2. @RAdeq inner u (unwrapR ord r)@: adequacy at the strictly smaller
     descriptor @inner@ applied to the deterministic runtime unwrapper
     @unwrapR ord r = RCase r [wrapUnwrapAlt ord]@.

Because erased call-by-name reduction ('RStep') is deterministic ('rStepUnique'
and 'rValueNoStep'), 'RAdeq' is preserved both backward and forward along
'RStepsTo' ('rAdeqRStepsBwd', 'rAdeqRStepsFwd'). Forward preservation along
@unwrapR ord r ->* unwrapR ord (RCon (Succ d) Zero ord [x]) ->* x@ recovers
@RAdeq inner u x@ at every wrapper match ('rAdeqUnwrapField').
-}

--------------------------------------------------------------------------------
-- Section 4: Slot-order predicates and runtime RTerm lemmas
--------------------------------------------------------------------------------

-- | Witness that every tag in @ord@ is erased (no 'TagTm' and no 'TagPrim').
type AllErasedTags :: List SlotTag -> Type
data AllErasedTags ord where
    AETNil :: AllErasedTags []
    AETCons :: ErasedSlot t -> AllErasedTags ord -> AllErasedTags (t : ord)

-- | Witness that @ord@ has erased tags before and after exactly one 'TagTm'.
type OneFieldTags :: List SlotTag -> Type
data OneFieldTags ord where
    OFTField :: AllErasedTags post -> OneFieldTags (TagTm : post)
    OFTErased :: ErasedSlot t -> OneFieldTags rest -> OneFieldTags (t : rest)

-- | An erased-only slot order is immediately 'FieldsReady' with zero runtime fields.
allErasedReady :: AllErasedTags ord -> FieldsReady RLit ord []
allErasedReady AETNil = ReadyEnd
allErasedReady (AETCons es rest) = ReadyErased es (allErasedReady rest)

-- | A single-field wrapper slot order is immediately 'FieldsReady' with one lazy field.
oneFieldReady :: OneFieldTags ord -> FieldsReady RLit ord [x]
oneFieldReady (OFTField post) = ReadyLazy LazyTm (allErasedReady post)
oneFieldReady (OFTErased es rest) = ReadyErased es (oneFieldReady rest)

-- | Every canonical Peano runtime numeral @natToRCon d n@ is a ready 'RValue'.
natRConReady :: foreach (d :: Nat) (n :: Nat) -> RValue (natToRCon d n)
natRConReady _ Zero = RVCon ReadyEnd
natRConReady _ (Succ _) = RVCon (ReadyLazy LazyTm ReadyEnd)

-- | Left-application congruence for multi-step erased reduction.
rStepsAppL :: foreach (e :: RTerm) -> RStepsTo f f' -> RStepsTo (RApp f e) (RApp f' e)
rStepsAppL _ StarRefl = StarRefl
rStepsAppL e (StarStep st rest) = StarStep (RSAppL st) (rStepsAppL e rest)

-- | Unbox congruence for multi-step erased reduction.
rStepsUnbox :: RStepsTo e e' -> RStepsTo (RUnbox e) (RUnbox e')
rStepsUnbox StarRefl = StarRefl
rStepsUnbox (StarStep st rest) = StarStep (RSUnboxCong st) (rStepsUnbox rest)

-- | Coercion-application congruence for multi-step erased reduction.
rStepsCoApp :: RStepsTo e e' -> RStepsTo (RCoApp e) (RCoApp e')
rStepsCoApp StarRefl = StarRefl
rStepsCoApp (StarStep st rest) = StarStep (RSCoAppCong st) (rStepsCoApp rest)

-- | Case-scrutinee congruence for multi-step erased reduction.
rStepsCaseScrut :: RStepsTo e e' -> RStepsTo (RCase e alts) (RCase e' alts)
rStepsCaseScrut StarRefl = StarRefl
rStepsCaseScrut (StarStep st rest) = StarStep (RSCaseScrut st) (rStepsCaseScrut rest)

-- | Retained-case-scrutinee congruence for multi-step erased reduction.
rStepsCaseRScrut :: RStepsTo e e' -> RStepsTo (RCaseR e alts) (RCaseR e' alts)
rStepsCaseRScrut StarRefl = StarRefl
rStepsCaseRScrut (StarStep st rest) = StarStep (RSCaseRScrut st) (rStepsCaseRScrut rest)

-- | Congruence of 'rApplyOrd' in its alternative position.
rApplyOrdSteps ::
    foreach (ord :: List SlotTag) (a :: RTerm) (a' :: RTerm) (es :: List RTerm) ->
    RStepsTo a a' ->
    RStepsTo (rApplyOrd ord a es) (rApplyOrd ord a' es)
rApplyOrdSteps [] _ _ _ st = st
rApplyOrdSteps (TagTy : ord) a a' es st = rApplyOrdSteps ord (RUnbox a) (RUnbox a') es (rStepsUnbox st)
rApplyOrdSteps (TagTyK : ord) a a' es st = rApplyOrdSteps ord (RUnbox a) (RUnbox a') es (rStepsUnbox st)
rApplyOrdSteps (TagTyArr : ord) a a' es st = rApplyOrdSteps ord (RUnbox a) (RUnbox a') es (rStepsUnbox st)
rApplyOrdSteps (TagCo : ord) a a' es st = rApplyOrdSteps ord (RCoApp a) (RCoApp a') es (rStepsCoApp st)
rApplyOrdSteps (TagPrim : _) _ _ [] st = st
rApplyOrdSteps (TagPrim : ord) a a' (e : es) st =
    rApplyOrdSteps ord (RApp a (RLam (shiftRTerm Zero e))) (RApp a' (RLam (shiftRTerm Zero e))) es (rStepsAppL (RLam (shiftRTerm Zero e)) st)
rApplyOrdSteps (TagTm : _) _ _ [] st = st
rApplyOrdSteps (TagTm : ord) a a' (e : es) st =
    rApplyOrdSteps ord (RApp a e) (RApp a' e) es (rStepsAppL e st)

-- | Forward preservation of reaching an 'RValue' along one deterministic 'RStep'.
rStepFwd :: RStep r1 r2 -> RStepsTo r1 rv -> RValue rv -> RStepsTo r2 rv
rStepFwd st StarRefl val = case rValueNoStep val st of {}
rStepFwd st (StarStep st' rest) _ = case rStepUnique st st' of
    Refl -> rest

-- | Forward preservation of reaching an 'RValue' along multi-step 'RStepsTo'.
rStepsToValFwd :: RStepsTo r1 r2 -> RStepsTo r1 rv -> RValue rv -> RStepsTo r2 rv
rStepsToValFwd StarRefl toV _ = toV
rStepsToValFwd (StarStep st rest) toV val = rStepsToValFwd rest (rStepFwd st toV val) val

-- | Shifting @c + 1@ times at @Zero@ equals shifting once at @c@ after @c@ shifts at @Zero@.
shiftRTermNStep :: foreach (c :: Nat) (r :: RTerm) -> shiftRTermN (Succ c) r :~: shiftRTerm c (shiftRTermN c r)
shiftRTermNStep Zero _ = Refl
shiftRTermNStep (Succ c) r = case shiftRTermNStep c r of
    Refl -> case shiftShiftRTerm (LEZero :: LE Zero c) (shiftRTermN c r) of
        Refl -> Refl

-- | Arithmetic helpers for 'closeRVar'.
plusZeroR :: foreach (c :: Nat) -> plus c Zero :~: c
plusZeroR Zero = Refl
plusZeroR (Succ c) = case plusZeroR c of Refl -> Refl

plusSuccR :: foreach (c :: Nat) (x :: Nat) -> plus c (Succ x) :~: plus (Succ c) x
plusSuccR Zero _ = Refl
plusSuccR (Succ c) x = case plusSuccR c x of Refl -> Refl

thickEqNat :: foreach (c :: Nat) -> thick c c :~: Nothing
thickEqNat Zero = Refl
thickEqNat (Succ c) = case thickEqNat c of Refl -> Refl

thickLtNat :: foreach (k :: Nat) (c :: Nat) -> LTNat k c -> thick c k :~: Just k
thickLtNat Zero (Succ _) _ = Refl
thickLtNat (Succ k) (Succ c) (LESucc lt) = case thickLtNat k c lt of
    Refl -> Refl
thickLtNat _ Zero lt = case lt of {}

closeRAtAbove ::
    foreach (c :: Nat) (rs :: List RTerm) (k :: Nat) ->
    LTNat k c ->
    closeRAt c rs (RVar k) :~: RVar k
closeRAtAbove _ [] _ _ = Refl
closeRAtAbove c (_ : rest) k lt =
    case closeRAtAbove (Succ c) rest k (leSuccR lt) of
        Refl -> case thickLtNat k c lt of
            Refl -> Refl

-- | 'closeRAt' commutes with 'RLam'.
closeRLam :: foreach (c :: Nat) (rs :: List RTerm) (b :: RTerm) -> closeRAt c rs (RLam b) :~: RLam (closeRAt (Succ c) rs b)
closeRLam _ [] _ = Refl
closeRLam c (_ : rest) b = case closeRLam (Succ c) rest b of Refl -> Refl

-- | 'closeRAt' commutes with 'RBox'.
closeRBox :: foreach (c :: Nat) (rs :: List RTerm) (b :: RTerm) -> closeRAt c rs (RBox b) :~: RBox (closeRAt (Succ c) rs b)
closeRBox _ [] _ = Refl
closeRBox c (_ : rest) b = case closeRBox (Succ c) rest b of Refl -> Refl

-- | 'closeRAt' commutes with 'RCoLam'.
closeRCoLam :: foreach (c :: Nat) (rs :: List RTerm) (b :: RTerm) -> closeRAt c rs (RCoLam b) :~: RCoLam (closeRAt (Succ c) rs b)
closeRCoLam _ [] _ = Refl
closeRCoLam c (_ : rest) b = case closeRCoLam (Succ c) rest b of Refl -> Refl

-- | 'closeRAt' commutes with 'RApp'.
closeRApp ::
    foreach (c :: Nat) (rs :: List RTerm) (f :: RTerm) (e :: RTerm) ->
    closeRAt c rs (RApp f e) :~: RApp (closeRAt c rs f) (closeRAt c rs e)
closeRApp _ [] _ _ = Refl
closeRApp c (_ : rest) f e = case closeRApp (Succ c) rest f e of Refl -> Refl

-- | 'closeRAt' commutes with 'RUnbox'.
closeRUnbox :: foreach (c :: Nat) (rs :: List RTerm) (e :: RTerm) -> closeRAt c rs (RUnbox e) :~: RUnbox (closeRAt c rs e)
closeRUnbox _ [] _ = Refl
closeRUnbox c (_ : rest) e = case closeRUnbox (Succ c) rest e of Refl -> Refl

-- | 'closeRAt' commutes with 'RCoApp'.
closeRCoApp :: foreach (c :: Nat) (rs :: List RTerm) (e :: RTerm) -> closeRAt c rs (RCoApp e) :~: RCoApp (closeRAt c rs e)
closeRCoApp _ [] _ = Refl
closeRCoApp c (_ : rest) e = case closeRCoApp (Succ c) rest e of Refl -> Refl

-- | 'closeRAt' commutes with 'RLet'.
closeRLet ::
    foreach (c :: Nat) (rs :: List RTerm) (e :: RTerm) (b :: RTerm) ->
    closeRAt c rs (RLet e b) :~: RLet (closeRAt c rs e) (closeRAt (Succ c) rs b)
closeRLet _ [] _ _ = Refl
closeRLet c (_ : rest) e b = case closeRLet (Succ c) rest e b of Refl -> Refl

-- | 'closeRAt' commutes with 'RFix'.
closeRFix :: foreach (c :: Nat) (rs :: List RTerm) (e :: RTerm) -> closeRAt c rs (RFix e) :~: RFix (closeRAt (Succ c) rs e)
closeRFix _ [] _ = Refl
closeRFix c (_ : rest) e = case closeRFix (Succ c) rest e of Refl -> Refl

-- | Helper distributing 'closeRAt' over a list of runtime terms.
closeRTermsAt :: Nat -> List RTerm -> List RTerm -> List RTerm
closeRTermsAt _ _ [] = []
closeRTermsAt c rs (e : es) = closeRAt c rs e : closeRTermsAt c rs es

-- | Sequential 'substRTerms' corresponding to 'closeRAt'.
substRTermsAt :: Nat -> List RTerm -> List RTerm -> List RTerm
substRTermsAt _ [] es = es
substRTermsAt c (rx : rs) es = substRTerms c (shiftRTermN c rx) (substRTermsAt (Succ c) rs es)

closeRConArgs ::
    foreach (c :: Nat) (rs :: List RTerm) (d :: Nat) (i :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    closeRAt c rs (RCon d i ord es) :~: RCon d i ord (substRTermsAt c rs es)
closeRConArgs _ [] _ _ _ _ = Refl
closeRConArgs c (_ : rest) d i ord es = case closeRConArgs (Succ c) rest d i ord es of Refl -> Refl

substRTermsAtNil :: foreach (c :: Nat) (rs :: List RTerm) -> substRTermsAt c rs [] :~: []
substRTermsAtNil _ [] = Refl
substRTermsAtNil c (_ : rest) = case substRTermsAtNil (Succ c) rest of Refl -> Refl

substRTermsAtCons ::
    foreach (c :: Nat) (rs :: List RTerm) (e :: RTerm) (es :: List RTerm) ->
    substRTermsAt c rs (e : es) :~: (closeRAt c rs e : substRTermsAt c rs es)
substRTermsAtCons _ [] _ _ = Refl
substRTermsAtCons c (_ : rest) e es = case substRTermsAtCons (Succ c) rest e es of Refl -> Refl

-- | 'closeRAt' distributes over a list of runtime terms (for 'RCon', 'RCase', 'RCaseR').
closeRTerms ::
    foreach (c :: Nat) (rs :: List RTerm) (es :: List RTerm) ->
    substRTermsAt c rs es :~: closeRTermsAt c rs es
closeRTerms c rs [] = substRTermsAtNil c rs
closeRTerms c rs (e : es) = case substRTermsAtCons c rs e es of
    Refl -> case closeRTerms c rs es of Refl -> Refl

-- | 'closeRAt' commutes with 'RCon'.
closeRCon ::
    foreach (c :: Nat) (rs :: List RTerm) (d :: Nat) (i :: Nat) (ord :: List SlotTag) (es :: List RTerm) ->
    closeRAt c rs (RCon d i ord es) :~: RCon d i ord (closeRTermsAt c rs es)
closeRCon c rs d i ord es = case closeRConArgs c rs d i ord es of
    Refl -> case closeRTerms c rs es of Refl -> Refl

-- | 'closeRAt' commutes with 'RCase'.
closeRCase ::
    foreach (c :: Nat) (rs :: List RTerm) (e :: RTerm) (alts :: List RTerm) ->
    closeRAt c rs (RCase e alts) :~: RCase (closeRAt c rs e) (closeRTermsAt c rs alts)
closeRCase c rs e alts = case go c rs e alts of
    Refl -> case closeRTerms c rs alts of Refl -> Refl
  where
    go ::
        foreach (k :: Nat) (xs :: List RTerm) (s :: RTerm) (as :: List RTerm) ->
        closeRAt k xs (RCase s as) :~: RCase (closeRAt k xs s) (substRTermsAt k xs as)
    go _ [] _ _ = Refl
    go k (_ : rest) s as = case go (Succ k) rest s as of Refl -> Refl

-- | 'closeRAt' commutes with 'RCaseR'.
closeRCaseR ::
    foreach (c :: Nat) (rs :: List RTerm) (e :: RTerm) (alts :: List RTerm) ->
    closeRAt c rs (RCaseR e alts) :~: RCaseR (closeRAt c rs e) (closeRTermsAt c rs alts)
closeRCaseR c rs e alts = case go c rs e alts of
    Refl -> case closeRTerms c rs alts of Refl -> Refl
  where
    go ::
        foreach (k :: Nat) (xs :: List RTerm) (s :: RTerm) (as :: List RTerm) ->
        closeRAt k xs (RCaseR s as) :~: RCaseR (closeRAt k xs s) (substRTermsAt k xs as)
    go _ [] _ _ = Refl
    go k (_ : rest) s as = case go (Succ k) rest s as of Refl -> Refl

-- | Closing a variable @RVar (plus c x)@ yields the @x@-th closing term shifted @c@ times.
closeRVar ::
    foreach (c :: Nat) (rs :: List RTerm) (x :: Nat) (rx :: RTerm) ->
    Lookup rs x rx ->
    closeRAt c rs (RVar (plus c x)) :~: shiftRTermN c rx
closeRVar c (rx : rest) Zero _ LHere =
    case plusZeroR c of
        Refl -> case closeRAtAbove (Succ c) rest c (leRefl (Succ c)) of
            Refl -> case thickEqNat c of Refl -> Refl
closeRVar c (r0 : rest) (Succ y) rx (LThere l) =
    case plusSuccR c y of
        Refl -> case closeRVar (Succ c) rest y rx l of
            Refl -> case shiftRTermNStep c rx of
                Refl -> substShiftRTerm c (shiftRTermN c r0) (shiftRTermN c rx)
closeRVar _ [] _ _ l = case l of {}

thickGtNat :: foreach (c :: Nat) (k :: Nat) -> LE c k -> thick c (Succ k) :~: Just k
thickGtNat Zero _ LEZero = Refl
thickGtNat (Succ c) (Succ k) (LESucc le) = case thickGtNat c k le of Refl -> Refl

-- | Post-field wrapper unwrapper alternative shifts cleanly under substituting at or below @k@.
substWrapFinishBelow ::
    foreach (c :: Nat) (k :: Nat) (ord :: List SlotTag) (s :: RTerm) ->
    AllErasedTags ord ->
    LE c k ->
    substRTerm c s (wrapFinishAlt (Succ k) ord) :~: wrapFinishAlt k ord
substWrapFinishBelow c k [] _ AETNil le = case thickGtNat c k le of Refl -> Refl
substWrapFinishBelow c k (t : ord) s (AETCons es rest) le = case es of
    EraseTy -> case substWrapFinishBelow (Succ c) (Succ k) ord (shiftRTerm Zero s) rest (LESucc le) of Refl -> Refl
    EraseTyK -> case substWrapFinishBelow (Succ c) (Succ k) ord (shiftRTerm Zero s) rest (LESucc le) of Refl -> Refl
    EraseTyArr -> case substWrapFinishBelow (Succ c) (Succ k) ord (shiftRTerm Zero s) rest (LESucc le) of Refl -> Refl
    EraseCo -> case substWrapFinishBelow (Succ c) (Succ k) ord (shiftRTerm Zero s) rest (LESucc le) of Refl -> Refl

-- | 'wrapFinishAlt' under @c@ binders ignores substitutions above its bound variable @k@.
substWrapFinishAbove ::
    foreach (c :: Nat) (k :: Nat) (ord :: List SlotTag) (s :: RTerm) ->
    AllErasedTags ord ->
    LTNat k c ->
    substRTerm c s (wrapFinishAlt k ord) :~: wrapFinishAlt k ord
substWrapFinishAbove c k [] _ AETNil lt = case thickLtNat k c lt of Refl -> Refl
substWrapFinishAbove c k (t : ord) s (AETCons es rest) lt = case es of
    EraseTy -> case substWrapFinishAbove (Succ c) (Succ k) ord (shiftRTerm Zero s) rest (LESucc lt) of Refl -> Refl
    EraseTyK -> case substWrapFinishAbove (Succ c) (Succ k) ord (shiftRTerm Zero s) rest (LESucc lt) of Refl -> Refl
    EraseTyArr -> case substWrapFinishAbove (Succ c) (Succ k) ord (shiftRTerm Zero s) rest (LESucc lt) of Refl -> Refl
    EraseCo -> case substWrapFinishAbove (Succ c) (Succ k) ord (shiftRTerm Zero s) rest (LESucc lt) of Refl -> Refl

-- | 'wrapUnwrapAlt' is closed: any substitution leaves it unchanged.
substWrapUnwrapClosed ::
    foreach (c :: Nat) (ord :: List SlotTag) (s :: RTerm) ->
    OneFieldTags ord ->
    substRTerm c s (wrapUnwrapAlt ord) :~: wrapUnwrapAlt ord
substWrapUnwrapClosed c (TagTm : post) s (OFTField aet) =
    case substWrapFinishAbove (Succ c) Zero post (shiftRTerm Zero s) aet ltZeroSucc of Refl -> Refl
substWrapUnwrapClosed c (t : rest) s (OFTErased es oft) = case es of
    EraseTy -> case substWrapUnwrapClosed (Succ c) rest (shiftRTerm Zero s) oft of Refl -> Refl
    EraseTyK -> case substWrapUnwrapClosed (Succ c) rest (shiftRTerm Zero s) oft of Refl -> Refl
    EraseTyArr -> case substWrapUnwrapClosed (Succ c) rest (shiftRTerm Zero s) oft of Refl -> Refl
    EraseCo -> case substWrapUnwrapClosed (Succ c) rest (shiftRTerm Zero s) oft of Refl -> Refl

-- | Step the post-field erased slots of 'wrapUnwrapAlt' down to @shiftRTermN k x@.
rApplyWrapFinish ::
    foreach (k :: Nat) (ord :: List SlotTag) (x :: RTerm) ->
    AllErasedTags ord ->
    RStepsTo (rApplyOrd ord (substRTerm k (shiftRTermN k x) (wrapFinishAlt k ord)) []) (shiftRTermN k x)
rApplyWrapFinish k [] x AETNil = case thickEqNat k of Refl -> StarRefl
rApplyWrapFinish k (t : ord) x (AETCons es rest) =
    let target = substRTerm k (shiftRTermN k x) (wrapFinishAlt k ord)
        stepEq ::
            substRTerm Zero RAbsurd (substRTerm (Succ k) (shiftRTerm Zero (shiftRTermN k x)) (wrapFinishAlt (Succ k) ord))
                :~: substRTerm k (shiftRTermN k x) (wrapFinishAlt k ord)
        stepEq =
            case substSubstRTerm Zero k LEZero (shiftRTermN k x) RAbsurd (wrapFinishAlt (Succ k) ord) of
                Refl -> case substWrapFinishBelow Zero k ord RAbsurd rest LEZero of
                    Refl -> Refl
        inner = substRTerm (Succ k) (shiftRTerm Zero (shiftRTermN k x)) (wrapFinishAlt (Succ k) ord)
     in case es of
            EraseTy ->
                case stepEq of
                    Refl ->
                        starTrans
                            (rApplyOrdSteps ord (RUnbox (RBox inner)) target [] (starSingle RSUnbox))
                            (rApplyWrapFinish k ord x rest)
            EraseTyK ->
                case stepEq of
                    Refl ->
                        starTrans
                            (rApplyOrdSteps ord (RUnbox (RBox inner)) target [] (starSingle RSUnbox))
                            (rApplyWrapFinish k ord x rest)
            EraseTyArr ->
                case stepEq of
                    Refl ->
                        starTrans
                            (rApplyOrdSteps ord (RUnbox (RBox inner)) target [] (starSingle RSUnbox))
                            (rApplyWrapFinish k ord x rest)
            EraseCo ->
                case stepEq of
                    Refl ->
                        starTrans
                            (rApplyOrdSteps ord (RCoApp (RCoLam inner)) target [] (starSingle RSCoBeta))
                            (rApplyWrapFinish k ord x rest)

-- | Step 'rApplyOrd' on 'wrapUnwrapAlt' with one field @[x]@ directly to @x@.
rApplyWrapUnwrap ::
    foreach (ord :: List SlotTag) (x :: RTerm) ->
    OneFieldTags ord ->
    RStepsTo (rApplyOrd ord (wrapUnwrapAlt ord) [x]) x
rApplyWrapUnwrap (TagTm : post) x (OFTField aet) =
    starTrans
        (rApplyOrdSteps post (RApp (RLam (wrapFinishAlt Zero post)) x) (substRTerm Zero x (wrapFinishAlt Zero post)) [] (starSingle RSBeta))
        (rApplyWrapFinish Zero post x aet)
rApplyWrapUnwrap (t : rest) x (OFTErased es oft) = case es of
    EraseTy ->
        case substWrapUnwrapClosed Zero rest RAbsurd oft of
            Refl ->
                starTrans
                    (rApplyOrdSteps rest (RUnbox (RBox (wrapUnwrapAlt rest))) (wrapUnwrapAlt rest) [x] (starSingle RSUnbox))
                    (rApplyWrapUnwrap rest x oft)
    EraseTyK ->
        case substWrapUnwrapClosed Zero rest RAbsurd oft of
            Refl ->
                starTrans
                    (rApplyOrdSteps rest (RUnbox (RBox (wrapUnwrapAlt rest))) (wrapUnwrapAlt rest) [x] (starSingle RSUnbox))
                    (rApplyWrapUnwrap rest x oft)
    EraseTyArr ->
        case substWrapUnwrapClosed Zero rest RAbsurd oft of
            Refl ->
                starTrans
                    (rApplyOrdSteps rest (RUnbox (RBox (wrapUnwrapAlt rest))) (wrapUnwrapAlt rest) [x] (starSingle RSUnbox))
                    (rApplyWrapUnwrap rest x oft)
    EraseCo ->
        case substWrapUnwrapClosed Zero rest RAbsurd oft of
            Refl ->
                starTrans
                    (rApplyOrdSteps rest (RCoApp (RCoLam (wrapUnwrapAlt rest))) (wrapUnwrapAlt rest) [x] (starSingle RSCoBeta))
                    (rApplyWrapUnwrap rest x oft)

-- | Deterministic unwrapping lemma: @unwrapR ord (RCon (Succ d) Zero ord [x]) ->* x@.
unwrapRConSteps ::
    foreach (d :: Nat) (ord :: List SlotTag) (x :: RTerm) ->
    OneFieldTags ord ->
    RStepsTo (unwrapR ord (RCon (Succ d) Zero ord [x])) x
unwrapRConSteps d ord x oft =
    StarStep (RSCase (oneFieldReady oft) LHere) (rApplyWrapUnwrap ord x oft)

--------------------------------------------------------------------------------
-- Section 5: Strictly positive runtime adequacy logical relation (RAdeq)
--------------------------------------------------------------------------------

-- | Plain non-recursive product type for 'TDWrap' adequacy.
type Both :: Type -> Type -> Type
data Both a b where
    MkBoth :: a -> b -> Both a b

-- | Canonical weak-head call-by-name runtime Peano numeral witness for declaration @d@.
type RIsNumeral :: Nat -> RTerm -> Nat -> Type
data RIsNumeral d r n where
    RNumZero :: RStepsTo r (RCon (Succ d) Zero [] []) -> RIsNumeral d r Zero
    RNumSucc ::
        Is (rm :: RTerm) ->
        RStepsTo r (RCon (Succ d) (Succ Zero) [TagTm] [rm]) ->
        RIsNumeral d rm k ->
        RIsNumeral d r (Succ k)

-- | Prepend one 'RStep' to a runtime Peano numeral witness.
rIsNumeralStepBwd :: RStep r1 r2 -> RIsNumeral d r2 n -> RIsNumeral d r1 n
rIsNumeralStepBwd st (RNumZero steps) = RNumZero (StarStep st steps)
rIsNumeralStepBwd st (RNumSucc rm steps rnum) = RNumSucc rm (StarStep st steps) rnum

-- | Advance a runtime Peano numeral witness forward along one deterministic 'RStep'.
rIsNumeralStepFwd :: RStep r1 r2 -> RIsNumeral d r1 n -> RIsNumeral d r2 n
rIsNumeralStepFwd st (RNumZero steps) = RNumZero (rStepFwd st steps (RVCon ReadyEnd))
rIsNumeralStepFwd st (RNumSucc rm steps rnum) =
    RNumSucc rm (rStepFwd st steps (RVCon (ReadyLazy LazyTm ReadyEnd))) rnum

-- | Adequacy at 'TDNat': @u@ and @r@ both evaluate weakly to the same Peano numeral @n@.
type NatAdeq :: Nat -> TTerm -> RTerm -> Type
data NatAdeq d u r where
    MkNatAdeq ::
        Is (n :: Nat) ->
        IsNumeral u n ->
        RIsNumeral d r n ->
        NatAdeq d u r

-- | Adequacy at 'TDEnum': @u@ evaluates to @n < k@ and @r@ reduces to nullary constructor @n@.
type EnumAdeq :: Nat -> Nat -> List (List SlotTag) -> TTerm -> RTerm -> Type
data EnumAdeq d k ords u r where
    MkEnumAdeq ::
        Is (n :: Nat) ->
        Is (ord :: List SlotTag) ->
        LTNat n k ->
        Lookup ords n ord ->
        AllErasedTags ord ->
        IsNumeral u n ->
        RStepsTo r (RCon (Succ d) n ord []) ->
        EnumAdeq d k ords u r

-- | Adequacy at 'TDMatch': @u@ evaluates to @matchFlagTag m@ and @r@ reduces to @RCon Zero (matchFlagTag m) [] []@.
type MatchAdeq :: TTerm -> RTerm -> Type
data MatchAdeq u r where
    MkMatchAdeq ::
        Is (m :: MatchFlag) ->
        IsNumeral u (matchFlagTag m) ->
        RStepsTo r (RCon Zero (matchFlagTag m) [] []) ->
        MatchAdeq u r

-- | Non-recursive witness that @r@ reduces to a ready wrapper constructor @RCon (Succ d) Zero ord [x]@.
type WrapVal :: Nat -> List SlotTag -> RTerm -> Type
data WrapVal d ord r where
    MkWrapVal ::
        Is (x :: RTerm) ->
        OneFieldTags ord ->
        RStepsTo r (RCon (Succ d) Zero ord [x]) ->
        WrapVal d ord r

-- | Strictly positive runtime adequacy relation. See Note [Strictly positive RAdeq via deterministic wrapper unwrapping].
type family RAdeq (desc :: SysTTyDesc) (u :: TTerm) (r :: RTerm) :: Type where
    RAdeq (TDNat d) u r = NatAdeq d u r
    RAdeq (TDEnum d k ords) u r = EnumAdeq d k ords u r
    RAdeq TDMatch u r = MatchAdeq u r
    RAdeq (TDWrap d ord inner) u r = Both (WrapVal d ord r) (RAdeq inner u (unwrapR ord r))
    RAdeq (TDArr a b) f r =
        foreach (ux :: TTerm) (rx :: RTerm) ->
        TRel (descToTTy a) ux ux ->
        RAdeq a ux rx ->
        RAdeq b (TApp f ux) (RApp r rx)
    RAdeq (TDBox b) f r = RAdeq b (TApp f TZ) (RUnbox r)
    RAdeq (TDCoArr b) f r = RAdeq b (TApp f TZ) (RCoApp r)
    RAdeq (TDCoArrR b) f r = RAdeq b (TApp f TZ) (RCoApp r)

-- | Transport 'RAdeq' across 'TRel'-equivalent System T terms.
tRelTransfer ::
    foreach (desc :: SysTTyDesc) (u1 :: TTerm) (u2 :: TTerm) (r :: RTerm) ->
    TRel (descToTTy desc) u1 u2 ->
    RAdeq desc u2 r ->
    RAdeq desc u1 r
tRelTransfer (TDNat _) _ _ _ (MkEqNat _ num1 num2) (MkNatAdeq n num2' steps) =
    case isNumeralUnique num2 num2' of
        Refl -> MkNatAdeq n num1 steps
tRelTransfer (TDEnum _ _ _) _ _ _ (MkEqNat _ num1 num2) (MkEnumAdeq n ord lt lk aet num2' steps) =
    case isNumeralUnique num2 num2' of
        Refl -> MkEnumAdeq n ord lt lk aet num1 steps
tRelTransfer TDMatch _ _ _ (MkEqNat _ num1 num2) (MkMatchAdeq m num2' steps) =
    case isNumeralUnique num2 num2' of
        Refl -> MkMatchAdeq m num1 steps
tRelTransfer (TDWrap _ ord inner) u1 u2 r rel (MkBoth wv adInner) =
    MkBoth wv (tRelTransfer inner u1 u2 (unwrapR ord r) rel adInner)
tRelTransfer (TDArr a b) u1 u2 r rel ad = \ux rx tru adx ->
    tRelTransfer b (TApp u1 ux) (TApp u2 ux) (RApp r rx) (rel ux ux tru) (ad ux rx tru adx)
tRelTransfer (TDBox b) u1 u2 r rel ad =
    tRelTransfer b (TApp u1 TZ) (TApp u2 TZ) (RUnbox r) (rel TZ TZ tRelZ) ad
tRelTransfer (TDCoArr b) u1 u2 r rel ad =
    tRelTransfer b (TApp u1 TZ) (TApp u2 TZ) (RCoApp r) (rel TZ TZ tRelZ) ad
tRelTransfer (TDCoArrR b) u1 u2 r rel ad =
    tRelTransfer b (TApp u1 TZ) (TApp u2 TZ) (RCoApp r) (rel TZ TZ tRelZ) ad

-- | Backward closure of 'RAdeq' under one erased 'RStep'.
rAdeqRStepBwd ::
    foreach (desc :: SysTTyDesc) (u :: TTerm) (r1 :: RTerm) (r2 :: RTerm) ->
    RStep r1 r2 ->
    RAdeq desc u r2 ->
    RAdeq desc u r1
rAdeqRStepBwd (TDNat _) _ _ _ st (MkNatAdeq n num rnum) = MkNatAdeq n num (rIsNumeralStepBwd st rnum)
rAdeqRStepBwd (TDEnum _ _ _) _ _ _ st (MkEnumAdeq n ord lt lk aet num steps) =
    MkEnumAdeq n ord lt lk aet num (StarStep st steps)
rAdeqRStepBwd TDMatch _ _ _ st (MkMatchAdeq m num steps) = MkMatchAdeq m num (StarStep st steps)
rAdeqRStepBwd (TDWrap _ ord inner) u r1 r2 st (MkBoth (MkWrapVal x oft steps) adInner) =
    MkBoth
        (MkWrapVal x oft (StarStep st steps))
        (rAdeqRStepBwd inner u (unwrapR ord r1) (unwrapR ord r2) (RSCaseScrut st) adInner)
rAdeqRStepBwd (TDArr a b) f r1 r2 st ad = \ux rx tru adx ->
    rAdeqRStepBwd b (TApp f ux) (RApp r1 rx) (RApp r2 rx) (RSAppL st) (ad ux rx tru adx)
rAdeqRStepBwd (TDBox b) f r1 r2 st ad =
    rAdeqRStepBwd b (TApp f TZ) (RUnbox r1) (RUnbox r2) (RSUnboxCong st) ad
rAdeqRStepBwd (TDCoArr b) f r1 r2 st ad =
    rAdeqRStepBwd b (TApp f TZ) (RCoApp r1) (RCoApp r2) (RSCoAppCong st) ad
rAdeqRStepBwd (TDCoArrR b) f r1 r2 st ad =
    rAdeqRStepBwd b (TApp f TZ) (RCoApp r1) (RCoApp r2) (RSCoAppCong st) ad

-- | Backward closure of 'RAdeq' under multi-step 'RStepsTo'.
rAdeqRStepsBwd ::
    foreach (desc :: SysTTyDesc) (u :: TTerm) (r1 :: RTerm) (r2 :: RTerm) ->
    RStepsTo r1 r2 ->
    RAdeq desc u r2 ->
    RAdeq desc u r1
rAdeqRStepsBwd _ _ _ _ StarRefl ad = ad
rAdeqRStepsBwd desc u r1 r2 (StarStep st rest) ad =
    case rStepTarget r1 st of
        Reveal mid Refl -> rAdeqRStepBwd desc u r1 mid st (rAdeqRStepsBwd desc u mid r2 rest ad)

-- | Forward preservation of 'RAdeq' under one deterministic 'RStep'.
rAdeqRStepFwd ::
    foreach (desc :: SysTTyDesc) (u :: TTerm) (r1 :: RTerm) (r2 :: RTerm) ->
    RStep r1 r2 ->
    RAdeq desc u r1 ->
    RAdeq desc u r2
rAdeqRStepFwd (TDNat _) _ _ _ st (MkNatAdeq n num rnum) =
    MkNatAdeq n num (rIsNumeralStepFwd st rnum)
rAdeqRStepFwd (TDEnum _ _ _) _ _ _ st (MkEnumAdeq n ord lt lk aet num steps) =
    MkEnumAdeq n ord lt lk aet num (rStepFwd st steps (RVCon (allErasedReady aet)))
rAdeqRStepFwd TDMatch _ _ _ st (MkMatchAdeq m num steps) =
    MkMatchAdeq m num (rStepFwd st steps (RVCon ReadyEnd))
rAdeqRStepFwd (TDWrap _ ord inner) u r1 r2 st (MkBoth (MkWrapVal x oft steps) adInner) =
    MkBoth
        (MkWrapVal x oft (rStepFwd st steps (RVCon (oneFieldReady oft))))
        (rAdeqRStepFwd inner u (unwrapR ord r1) (unwrapR ord r2) (RSCaseScrut st) adInner)
rAdeqRStepFwd (TDArr a b) f r1 r2 st ad = \ux rx tru adx ->
    rAdeqRStepFwd b (TApp f ux) (RApp r1 rx) (RApp r2 rx) (RSAppL st) (ad ux rx tru adx)
rAdeqRStepFwd (TDBox b) f r1 r2 st ad =
    rAdeqRStepFwd b (TApp f TZ) (RUnbox r1) (RUnbox r2) (RSUnboxCong st) ad
rAdeqRStepFwd (TDCoArr b) f r1 r2 st ad =
    rAdeqRStepFwd b (TApp f TZ) (RCoApp r1) (RCoApp r2) (RSCoAppCong st) ad
rAdeqRStepFwd (TDCoArrR b) f r1 r2 st ad =
    rAdeqRStepFwd b (TApp f TZ) (RCoApp r1) (RCoApp r2) (RSCoAppCong st) ad

-- | Forward preservation of 'RAdeq' under multi-step 'RStepsTo'.
rAdeqRStepsFwd ::
    foreach (desc :: SysTTyDesc) (u :: TTerm) (r1 :: RTerm) (r2 :: RTerm) ->
    RStepsTo r1 r2 ->
    RAdeq desc u r1 ->
    RAdeq desc u r2
rAdeqRStepsFwd _ _ _ _ StarRefl ad = ad
rAdeqRStepsFwd desc u r1 r2 (StarStep st rest) ad =
    case rStepTarget r1 st of
        Reveal mid Refl -> rAdeqRStepsFwd desc u mid r2 rest (rAdeqRStepFwd desc u r1 mid st ad)

-- | Recover the retained right endpoint of a single 'RStep'.
rStepTarget :: forall {b :: RTerm}. foreach (a :: RTerm) -> RStep a b -> Inspect b
rStepTarget (RApp (RLam b) e) RSBeta = Reveal (substRTerm Zero e b) Refl
rStepTarget (RUnbox (RBox b)) RSUnbox = Reveal (substRTerm Zero RAbsurd b) Refl
rStepTarget (RCoApp (RCoLam b)) RSCoBeta = Reveal (substRTerm Zero RAbsurd b) Refl
rStepTarget (RApp f e) (RSAppL st) = case rStepTarget f st of Reveal f' Refl -> Reveal (RApp f' e) Refl
rStepTarget (RUnbox e) (RSUnboxCong st) = case rStepTarget e st of Reveal e' Refl -> Reveal (RUnbox e') Refl
rStepTarget (RCoApp f) (RSCoAppCong st) = case rStepTarget f st of Reveal f' Refl -> Reveal (RCoApp f') Refl
rStepTarget (RIntAdd w a b) (RSIntAddLeft st) =
    case rStepTarget a st of Reveal a' Refl -> Reveal (RIntAdd w a' b) Refl
rStepTarget (RIntAdd w a b) (RSIntAddRight st) =
    case rStepTarget b st of Reveal b' Refl -> Reveal (RIntAdd w a b') Refl
rStepTarget (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) RSIntAddValues =
    Reveal (RLit (LInt (addMachineInt w a b))) Refl
rStepTarget (RCaseLit e ks arms def) (RSCaseLitScrut st) =
    case rStepTarget e st of Reveal e' Refl -> Reveal (RCaseLit e' ks arms def) Refl
rStepTarget (RCaseLit (RLit l) ks arms def) RSLitCase =
    Reveal (substRTerm Zero (RLit l) (branchAt (findLit l ks) arms def)) Refl
rStepTarget (RCase e alts) (RSCaseScrut st) = case rStepTarget e st of Reveal e' Refl -> Reveal (RCase e' alts) Refl
rStepTarget (RCase (RCon _ _ ord es) alts) (RSCase _ lk) = case lookupRTerm alts lk of
    Is alt -> Reveal (rApplyOrd ord alt es) Refl
rStepTarget (RCaseR e alts) (RSCaseRScrut st) = case rStepTarget e st of Reveal e' Refl -> Reveal (RCaseR e' alts) Refl
rStepTarget (RCaseR (RCon _ _ ord es) alts) (RSCaseR _ lk) = case lookupRTerm alts lk of
    Is alt -> Reveal (RCoApp (rApplyOrd ord alt es)) Refl
rStepTarget (RLet e b) RSLet = Reveal (substRTerm Zero e b) Refl
rStepTarget (RFix e) RSFix = Reveal (substRTerm Zero (RFix e) e) Refl
rStepTarget (RCon d i ord es) (RSConField fs) = case fieldStepTarget es fs of
    Reveal es' Refl -> Reveal (RCon d i ord es') Refl

fieldStepTarget ::
    forall {ord :: List SlotTag} {es' :: List RTerm}.
    foreach (es :: List RTerm) ->
    FieldStep RLit RStep ord es es' ->
    Inspect es'
fieldStepTarget (x : xs) (FieldHere st) = case rStepTarget x st of
    Reveal x' Refl -> Reveal (x' : xs) Refl
fieldStepTarget (x : xs) (FieldPastPrim fs) = case fieldStepTarget xs fs of
    Reveal ys Refl -> Reveal (x : ys) Refl
fieldStepTarget (x : xs) (FieldPastLazy _ fs) = case fieldStepTarget xs fs of
    Reveal ys Refl -> Reveal (x : ys) Refl
fieldStepTarget xs (FieldPastErased _ fs) = fieldStepTarget xs fs

lookupRTerm :: forall i (x :: RTerm). foreach (xs :: List RTerm) -> Lookup xs i x -> Is x
lookupRTerm (y : _) LHere = Is y
lookupRTerm (_ : ys) (LThere l) = lookupRTerm ys l
lookupRTerm [] l = case l of {}

-- | Backward closure of 'RAdeq' under one System T weak-head step.
rAdeqTStepBwd ::
    foreach (desc :: SysTTyDesc) (u1 :: TTerm) (u2 :: TTerm) (r :: RTerm) ->
    TWhnfStep u1 u2 ->
    RAdeq desc u2 r ->
    RAdeq desc u1 r
rAdeqTStepBwd (TDNat _) _ _ _ st (MkNatAdeq n num steps) =
    MkNatAdeq n (numeralPrependStep st num) steps
rAdeqTStepBwd (TDEnum _ _ _) _ _ _ st (MkEnumAdeq n ord lt lk aet num steps) =
    MkEnumAdeq n ord lt lk aet (numeralPrependStep st num) steps
rAdeqTStepBwd TDMatch _ _ _ st (MkMatchAdeq m num steps) =
    MkMatchAdeq m (numeralPrependStep st num) steps
rAdeqTStepBwd (TDWrap _ ord inner) u1 u2 r st (MkBoth wv adInner) =
    MkBoth wv (rAdeqTStepBwd inner u1 u2 (unwrapR ord r) st adInner)
rAdeqTStepBwd (TDArr a b) f1 f2 r st ad = \ux rx tru adx ->
    rAdeqTStepBwd b (TApp f1 ux) (TApp f2 ux) (RApp r rx) (TWStepAppL st) (ad ux rx tru adx)
rAdeqTStepBwd (TDBox b) f1 f2 r st ad =
    rAdeqTStepBwd b (TApp f1 TZ) (TApp f2 TZ) (RUnbox r) (TWStepAppL st) ad
rAdeqTStepBwd (TDCoArr b) f1 f2 r st ad =
    rAdeqTStepBwd b (TApp f1 TZ) (TApp f2 TZ) (RCoApp r) (TWStepAppL st) ad
rAdeqTStepBwd (TDCoArrR b) f1 f2 r st ad =
    rAdeqTStepBwd b (TApp f1 TZ) (TApp f2 TZ) (RCoApp r) (TWStepAppL st) ad

-- | Backward closure of 'RAdeq' under multi-step System T weak-head reduction.
rAdeqTStepsBwd ::
    foreach (desc :: SysTTyDesc) (u1 :: TTerm) (u2 :: TTerm) (r :: RTerm) ->
    TWhnfStepsTo u1 u2 ->
    RAdeq desc u2 r ->
    RAdeq desc u1 r
rAdeqTStepsBwd _ _ _ _ TWStepsRefl ad = ad
rAdeqTStepsBwd desc u1 u2 r (TWStepsCons st rest) ad =
    case whnfStepTarget u1 st of
        Reveal mid Refl -> rAdeqTStepBwd desc u1 mid r st (rAdeqTStepsBwd desc mid u2 r rest ad)

-- | Extract adequacy of the wrapped field @x@ from a 'TDWrap' adequacy witness.
rAdeqUnwrapField ::
    foreach (d :: Nat) (ord :: List SlotTag) (inner :: SysTTyDesc) (u :: TTerm) (r :: RTerm) (x :: RTerm) ->
    OneFieldTags ord ->
    RStepsTo r (RCon (Succ d) Zero ord [x]) ->
    RAdeq inner u (unwrapR ord r) ->
    RAdeq inner u x
rAdeqUnwrapField d ord inner u r x oft stepsCon adUnwrapped =
    rAdeqRStepsFwd
        inner
        u
        (unwrapR ord r)
        x
        (starTrans (rStepsCaseScrut stepsCon) (unwrapRConSteps d ord x oft))
        adUnwrapped

-- | Introduce adequacy at 'TDWrap' from adequacy of its single runtime field @x@.
rAdeqWrapIntro ::
    foreach (d :: Nat) (ord :: List SlotTag) (inner :: SysTTyDesc) (u :: TTerm) (x :: RTerm) ->
    OneFieldTags ord ->
    RAdeq inner u x ->
    RAdeq (TDWrap d ord inner) u (RCon (Succ d) Zero ord [x])
rAdeqWrapIntro d ord inner u x oft adX =
    MkBoth
        (MkWrapVal (Is x) oft StarRefl)
        (rAdeqRStepsBwd inner u (unwrapR ord (RCon (Succ d) Zero ord [x])) x (unwrapRConSteps d ord x oft) adX)

-- | Introduce adequacy for Peano zero @Z@.
rAdeqNatIntroZero :: foreach (d :: Nat) -> RAdeq (TDNat d) TZ (RCon (Succ d) Zero [] [])
rAdeqNatIntroZero _ = MkNatAdeq (Is Zero) (NumZero TWStepsRefl) (RNumZero StarRefl)

-- | Introduce adequacy for Peano successor @S n@.
rAdeqNatIntroSucc ::
    foreach (d :: Nat) (u :: TTerm) (r :: RTerm) ->
    RAdeq (TDNat d) u r ->
    RAdeq (TDNat d) (TApp TSucc u) (RCon (Succ d) (Succ Zero) [TagTm] [r])
rAdeqNatIntroSucc _ _ r (MkNatAdeq (Is k) num rnum) =
    MkNatAdeq
        (Is (Succ k))
        (NumSucc TWStepsRefl num)
        (RNumSucc (Is r) StarRefl rnum)

-- | Introduce adequacy for a nullary enumeration constructor @i < k@.
rAdeqEnumIntro ::
    foreach (d :: Nat) (k :: Nat) (ords :: List (List SlotTag)) (i :: Nat) (ord :: List SlotTag) ->
    LTNat i k ->
    Lookup ords i ord ->
    AllErasedTags ord ->
    RAdeq (TDEnum d k ords) (closeTO (natToTOpen i)) (RCon (Succ d) i ord [])
rAdeqEnumIntro _ _ _ i ord lt lk aet =
    MkEnumAdeq (Is i) (Is ord) lt lk aet (natToTOpenNum i) StarRefl

natToTOpenNum :: foreach (n :: Nat) -> IsNumeral (closeTO (natToTOpen n)) n
natToTOpenNum Zero = NumZero TWStepsRefl
natToTOpenNum (Succ n) = NumSucc TWStepsRefl (natToTOpenNum n)

-- | Introduce adequacy for built-in 'EMatch'.
rAdeqMatchIntro :: foreach (m :: MatchFlag) -> RAdeq TDMatch (closeTO (natToTOpen (matchFlagTag m))) (RCon Zero (matchFlagTag m) [] [])
rAdeqMatchIntro Matchable = MkMatchAdeq (Is Matchable) (NumZero TWStepsRefl) StarRefl
rAdeqMatchIntro Unmatchable = MkMatchAdeq (Is Unmatchable) (NumSucc TWStepsRefl (NumZero TWStepsRefl)) StarRefl
