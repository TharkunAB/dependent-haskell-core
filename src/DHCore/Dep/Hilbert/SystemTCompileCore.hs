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

import DHCore.Dep.EraseThm.Runtime (
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
 )
import DHCore.Dep.EraseThm.RuntimeLemmas (
    shiftShiftRTerm,
    substShiftRTerm,
    substSubstRTerm,
 )
import DHCore.Dep.EraseThm.Step (
    RStep (..),
    RStepsTo,
    RValue (..),
    rApplyOrd (..),
    rStepUnique,
    rValueNoStep,
 )
import DHCore.Dep.Hilbert.BetaSyntax (TTerm (..), TTy (..))
import DHCore.Dep.Hilbert.SystemT (
    HaltsNat (..),
    HasSysT (..),
    IsNumeral (..),
    TWhnfStep (..),
    TWhnfStepsTo (..),
    tWhnfStepsAppL,
    tWhnfStepsTrans,
 )
import DHCore.Dep.Hilbert.SystemTCompileSyntax (
    SysTTyDesc (..),
    TIOpen,
    TOpen (..),
    absTO (..),
    absTOApp (..),
    absTOAppPick (..),
    absTOAppVar (..),
    absTOPick (..),
    absTOVar (..),
    appZOpt (..),
    appZOptApp (..),
    closeR (..),
    closeRAt (..),
    closeTO (..),
    descToTTy (..),
    drop2ZPick1 (..),
    drop2ZPick2 (..),
    drop2ZTO (..),
    dropZeroTO (..),
    dropZeroTOApp (..),
    dropZeroTOAppJust (..),
    dropZeroTOVar (..),
    natToRCon (..),
    natToTOpen (..),
    nthTTerm (..),
    recStepOptPick1 (..),
    recStepOptPick2 (..),
    recStepOptTO (..),
    recStepTO (..),
    shiftRTermN (..),
    substTO (..),
    unwrapR (..),
    wrapFinishAlt (..),
    wrapFinishTag (..),
    wrapUnwrapAlt (..),
    wrapUnwrapTag (..),
    zeroOfTOpen (..),
 )
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldStep (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (MatchFlag (..), SlotTag (..), matchFlagTag (..))
import Data.Kind (Type)
import Data.List.Dependent.All (Lookup (..))
import Data.List.Thinning.Dependent (thick (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (
    LE (..),
    LTNat,
    leRefl,
    leSuccR,
    ltZeroSucc,
 )
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import Data.Void (Void)
import GHC.List (List)

{- Note [Wrapper-free binary Tait reducibility]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'TRel' is a closed type family structurally recursive on @ty :: TTy@ with
no recursive wrapper datatype:

  * @TRel TNat u1 u2 = EqNat u1 u2@ (both @u1@ and @u2@ operationally evaluate
    via 'IsNumeral' to the same Peano numeral @n@).
  * @TRel (TArr a b) f1 f2 = foreach (x1 :: TTerm) (x2 :: TTerm) -> TRel a x1 x2 -> TRel b (TApp f1 x1) (TApp f2 x2)@.

Because 'EqNat' is non-recursive and 'TRel' decreases strictly on 'TTy', GHC's
positivity and totality checkers accept 'TRel' with zero warnings. Binary
reducibility proves two theorems at once:

  1. Fuel-free operational strong normalization ('sysTNormalizes'): every
     closed @HasSysT e TNat@ satisfies @TRel TNat e e@, yielding 'HaltsNat e'.
  2. Verified bracket abstraction ('tRelAbsTO'): for any well-typed open
     combinator @o@ in @a : g@, @TApp (substTO us1 (absTO o)) x1@ and
     @substTO (x2 : us2) o@ are related in 'TRel'.

Primary reference: William W. Tait, "Intensional Interpretations of Functionals
of Finite Type I", Journal of Symbolic Logic 32(2):198-212, 1967.
-}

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
-- Section 1: Open System T typing and verified bracket abstraction
--------------------------------------------------------------------------------

-- | Typing judgment for open System T combinator terms ('TOpen').
type HasTOpen :: List TTy -> TOpen -> TTy -> Type
data HasTOpen g o ty where
    HTOVar :: Is (ty :: TTy) -> Lookup g x ty -> HasTOpen g (TOVar x) ty
    HTOS ::
        Is (a :: TTy) ->
        Is (b :: TTy) ->
        Is (c :: TTy) ->
        HasTOpen g TOS (TArr (TArr a (TArr b c)) (TArr (TArr a b) (TArr a c)))
    HTOK ::
        Is (a :: TTy) ->
        Is (b :: TTy) ->
        HasTOpen g TOK (TArr a (TArr b a))
    HTOZ :: HasTOpen g TOZ TNat
    HTOSucc :: HasTOpen g TOSucc (TArr TNat TNat)
    HTORec ::
        Is (a :: TTy) ->
        HasTOpen g TORec (TArr a (TArr (TArr TNat (TArr a a)) (TArr TNat a)))
    HTOApp ::
        Is (a :: TTy) ->
        Is (b :: TTy) ->
        HasTOpen g f (TArr a b) ->
        HasTOpen g e a ->
        HasTOpen g (TOApp f e) b

-- | Recover the retained target type of any 'HasTOpen' derivation in O(1).
hasTOpenType :: HasTOpen g o ty -> Is ty
hasTOpenType (HTOVar it _) = it
hasTOpenType (HTOS (Is a) (Is b) (Is c)) = Is (TArr (TArr a (TArr b c)) (TArr (TArr a b) (TArr a c)))
hasTOpenType (HTOK (Is a) (Is b)) = Is (TArr a (TArr b a))
hasTOpenType HTOZ = Is TNat
hasTOpenType HTOSucc = Is (TArr TNat TNat)
hasTOpenType (HTORec (Is a)) = Is (TArr a (TArr (TArr TNat (TArr a a)) (TArr TNat a)))
hasTOpenType (HTOApp _ ib _ _) = ib

-- | Typed open identity combinator @I = S K K : a -> a@.
tIOpenTyped :: foreach (a :: TTy) -> HasTOpen g TIOpen (TArr a a)
tIOpenTyped a =
    HTOApp
        (Is (TArr a (TArr a a)))
        (Is (TArr a a))
        ( HTOApp
            (Is (TArr a (TArr (TArr a a) a)))
            (Is (TArr (TArr a (TArr a a)) (TArr a a)))
            (HTOS (Is a) (Is (TArr a a)) (Is a))
            (HTOK (Is a) (Is (TArr a a)))
        )
        (HTOK (Is a) (Is a))

-- | Constant combinator @K e : b -> a@ for any open term @e : a@.
tKConstOpen :: Is (b :: TTy) -> HasTOpen g e a -> HasTOpen g (TOApp TOK e) (TArr b a)
tKConstOpen ib@(Is b) he = case hasTOpenType he of
    ia@(Is a) -> HTOApp ia (Is (TArr b a)) (HTOK ia ib) he

-- | Wrapper @S (K K) f : a -> b -> c@ discarding the second argument of a function @f : a -> c@.
tSKKOpen ::
    foreach (a :: TTy) (b :: TTy) (c :: TTy) ->
    HasTOpen g f (TArr a c) ->
    HasTOpen g (TOApp (TOApp TOS (TOApp TOK TOK)) f) (TArr a (TArr b c))
tSKKOpen a b c hf =
    HTOApp
        (Is (TArr a c))
        (Is (TArr a (TArr b c)))
        ( HTOApp
            (Is (TArr a (TArr c (TArr b c))))
            (Is (TArr (TArr a c) (TArr a (TArr b c))))
            (HTOS (Is a) (Is c) (Is (TArr b c)))
            (tKConstOpen (Is a) (HTOK (Is c) (Is b)))
        )
        hf

-- | Wrapper @S f (K Z) : a -> c@ passing 'TOZ' as the second argument of @f : a -> TNat -> c@.
tSArgZOpen ::
    foreach (a :: TTy) (c :: TTy) ->
    HasTOpen g f (TArr a (TArr TNat c)) ->
    HasTOpen g (TOApp (TOApp TOS f) (TOApp TOK TOZ)) (TArr a c)
tSArgZOpen a c hf =
    HTOApp
        (Is (TArr a TNat))
        (Is (TArr a c))
        ( HTOApp
            (Is (TArr a (TArr TNat c)))
            (Is (TArr (TArr a TNat) (TArr a c)))
            (HTOS (Is a) (Is TNat) (Is c))
            hf
        )
        (tKConstOpen (Is a) HTOZ)

-- | Inspect a retained value while preserving its type-level equality.
inspectVal :: forall a. foreach (x :: a) -> Inspect x
inspectVal x = Reveal x Refl

-- | Type preservation for 'dropZeroTO' when de Bruijn variable @Zero@ is unused.
dropZeroTOTyped ::
    forall g a b.
    foreach (o :: TOpen) (o' :: TOpen) ->
    dropZeroTO o :~: Just o' ->
    HasTOpen (a : g) o b ->
    HasTOpen g o' b
dropZeroTOTyped (TOVar Zero) _ eq _ = case eq of {}
dropZeroTOTyped (TOVar (Succ _)) _ Refl (HTOVar ib (LThere l)) = HTOVar ib l
dropZeroTOTyped TOS _ Refl (HTOS ix iy iz) = HTOS ix iy iz
dropZeroTOTyped TOK _ Refl (HTOK ix iy) = HTOK ix iy
dropZeroTOTyped TOZ _ Refl HTOZ = HTOZ
dropZeroTOTyped TOSucc _ Refl HTOSucc = HTOSucc
dropZeroTOTyped TORec _ Refl (HTORec ix) = HTORec ix
dropZeroTOTyped (TOApp f e) _ eq (HTOApp ic ib hf he) =
    case inspectVal (dropZeroTO f) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just f') Refl ->
            case inspectVal (dropZeroTO e) of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just e') Refl -> case eq of
                    Refl -> HTOApp ic ib (dropZeroTOTyped f f' Refl hf) (dropZeroTOTyped e e' Refl he)

-- | Build an @S af ae@ typing derivation for 'absTOTyped'.
mkSTyped ::
    Is (a :: TTy) ->
    Is (c :: TTy) ->
    Is (b :: TTy) ->
    HasTOpen g af (TArr a (TArr c b)) ->
    HasTOpen g ae (TArr a c) ->
    HasTOpen g (TOApp (TOApp TOS af) ae) (TArr a b)
mkSTyped ia@(Is a) ic@(Is c) ib@(Is b) haf hae =
    HTOApp
        (Is (TArr a c))
        (Is (TArr a b))
        ( HTOApp
            (Is (TArr a (TArr c b)))
            (Is (TArr (TArr a c) (TArr a b)))
            (HTOS ia ic ib)
            haf
        )
        hae

-- | Typed bracket abstraction eliminating variable @Zero@ from an open System T term.
absTOTyped ::
    forall g a b.
    foreach (o :: TOpen) ->
    Is (a :: TTy) ->
    HasTOpen (a : g) o b ->
    HasTOpen g (absTO o) (TArr a b)
absTOTyped (TOVar Zero) (Is a) (HTOVar _ LHere) = tIOpenTyped a
absTOTyped (TOVar (Succ _)) ia (HTOVar ib (LThere l)) = tKConstOpen ia (HTOVar ib l)
absTOTyped TOS ia (HTOS ix iy iz) = tKConstOpen ia (HTOS ix iy iz)
absTOTyped TOK ia (HTOK ix iy) = tKConstOpen ia (HTOK ix iy)
absTOTyped TOZ ia HTOZ = tKConstOpen ia HTOZ
absTOTyped TOSucc ia HTOSucc = tKConstOpen ia HTOSucc
absTOTyped TORec ia (HTORec ix) = tKConstOpen ia (HTORec ix)
absTOTyped (TOApp f e) ia (HTOApp ic ib hf he) =
    case inspectVal (dropZeroTO (TOApp f e)) of
        Reveal (Just o') Refl ->
            tKConstOpen ia (dropZeroTOTyped (TOApp f e) o' Refl (HTOApp ic ib hf he))
        Reveal Nothing Refl ->
            let sCase = mkSTyped ia ic ib (absTOTyped f ia hf) (absTOTyped e ia he)
             in case e of
                    TOVar n -> case n of
                        Zero -> case inspectVal (dropZeroTO f) of
                            Reveal (Just f') Refl -> case he of
                                HTOVar _ LHere -> dropZeroTOTyped f f' Refl hf
                            Reveal Nothing Refl -> sCase
                        Succ _ -> sCase
                    TOS -> sCase
                    TOK -> sCase
                    TOZ -> sCase
                    TOSucc -> sCase
                    TORec -> sCase
                    TOApp _ _ -> sCase

-- | Convert a closed 'HasTOpen' derivation into a closed 'HasSysT' derivation.
closeTOTyped :: HasTOpen [] o ty -> HasSysT (closeTO o) ty
closeTOTyped (HTOVar _ l) = case l of {}
closeTOTyped (HTOS a b c) = HTS a b c
closeTOTyped (HTOK a b) = HTK a b
closeTOTyped HTOZ = HTZ
closeTOTyped HTOSucc = HTSucc
closeTOTyped (HTORec a) = HTRec a
closeTOTyped (HTOApp a _ hf he) = HTApp a (closeTOTyped hf) (closeTOTyped he)

-- | On a closed open combinator, @substTO [] o@ equals @closeTO o@.
substTOClosedEq :: HasTOpen [] o ty -> substTO [] o :~: closeTO o
substTOClosedEq (HTOVar _ l) = case l of {}
substTOClosedEq (HTOS _ _ _) = Refl
substTOClosedEq (HTOK _ _) = Refl
substTOClosedEq HTOZ = Refl
substTOClosedEq HTOSucc = Refl
substTOClosedEq (HTORec _) = Refl
substTOClosedEq (HTOApp _ _ hf he) = case substTOClosedEq hf of
    Refl -> case substTOClosedEq he of
        Refl -> Refl

-- | Every encoded Peano numeral is well-typed at 'TNat' in any open context.
natToTOpenTyped :: foreach (n :: Nat) -> HasTOpen g (natToTOpen n) TNat
natToTOpenTyped Zero = HTOZ
natToTOpenTyped (Succ n) = HTOApp (Is TNat) (Is TNat) HTOSucc (natToTOpenTyped n)

-- | The canonical closed dummy term 'zeroOfTOpen' inhabits every 'TTy' in any context.
zeroOfTOTyped :: foreach (ty :: TTy) -> HasTOpen g (zeroOfTOpen ty) ty
zeroOfTOTyped TNat = HTOZ
zeroOfTOTyped (TArr a b) = tKConstOpen (Is a) (zeroOfTOTyped b)

-- | Typing derivation for 'recStepTO' adapting @h :: res -> arg -> m -> res@ into @m -> res -> res@.
recStepTOTyped ::
    foreach (tRes :: TTy) ->
    HasTOpen g oH (TArr tRes (TArr TNat (TArr TNat tRes))) ->
    HasTOpen g (recStepTO oH) (TArr TNat (TArr tRes tRes))
recStepTOTyped tRes hH =
    let tH = TArr tRes (TArr TNat (TArr TNat tRes))
        tRN = TArr tRes TNat
        tRNR = TArr tRes (TArr TNat tRes)
        tRR = TArr tRes tRes
        h1 = HTOApp (Is tH) (Is (TArr tRN tRNR)) (HTOS (Is tRes) (Is TNat) (Is (TArr TNat tRes))) hH
        h2 = HTOApp (Is (TArr tRN tRNR)) (Is (TArr TNat (TArr tRN tRNR))) (HTOK (Is (TArr tRN tRNR)) (Is TNat)) h1
        hKK = HTOApp (Is (TArr TNat tRN)) (Is (TArr TNat (TArr TNat tRN))) (HTOK (Is (TArr TNat tRN)) (Is TNat)) (HTOK (Is TNat) (Is tRes))
        h3 =
            HTOApp
                (Is (TArr TNat TNat))
                (Is (TArr TNat tRN))
                (HTOApp (Is (TArr TNat (TArr TNat tRN))) (Is (TArr (TArr TNat TNat) (TArr TNat tRN))) (HTOS (Is TNat) (Is TNat) (Is tRN)) hKK)
                HTOSucc
        h4 =
            HTOApp
                (Is (TArr TNat tRN))
                (Is (TArr TNat tRNR))
                (HTOApp (Is (TArr TNat (TArr tRN tRNR))) (Is (TArr (TArr TNat tRN) (TArr TNat tRNR))) (HTOS (Is TNat) (Is tRN) (Is tRNR)) h2)
                h3
        hKS =
            HTOApp
                (Is (TArr tRNR (TArr tRN tRR)))
                (Is (TArr TNat (TArr tRNR (TArr tRN tRR))))
                (HTOK (Is (TArr tRNR (TArr tRN tRR))) (Is TNat))
                (HTOS (Is tRes) (Is TNat) (Is tRes))
        h5 =
            HTOApp
                (Is (TArr TNat tRNR))
                (Is (TArr TNat (TArr tRN tRR)))
                (HTOApp (Is (TArr TNat (TArr tRNR (TArr tRN tRR)))) (Is (TArr (TArr TNat tRNR) (TArr TNat (TArr tRN tRR)))) (HTOS (Is TNat) (Is tRNR) (Is (TArr tRN tRR))) hKS)
                h4
     in HTOApp
            (Is (TArr TNat tRN))
            (Is (TArr TNat tRR))
            (HTOApp (Is (TArr TNat (TArr tRN tRR))) (Is (TArr (TArr TNat tRN) (TArr TNat tRR))) (HTOS (Is TNat) (Is tRN) (Is tRR)) h5)
            (HTOK (Is TNat) (Is tRes))

-- | Typing derivation for 'appZOpt' collapsing @(K body) Z@ directly to @body@.
appZOptTyped ::
    forall g b.
    foreach (o :: TOpen) ->
    Is (b :: TTy) ->
    HasTOpen g o (TArr TNat b) ->
    HasTOpen g (appZOpt o) b
appZOptTyped (TOApp f e) ib h@(HTOApp _ _ hf he) = case f of
    TOK -> case hf of
        HTOK _ _ -> he
    TOVar _ -> HTOApp (Is TNat) ib h HTOZ
    TOS -> HTOApp (Is TNat) ib h HTOZ
    TOZ -> HTOApp (Is TNat) ib h HTOZ
    TOSucc -> HTOApp (Is TNat) ib h HTOZ
    TORec -> HTOApp (Is TNat) ib h HTOZ
    TOApp _ _ -> HTOApp (Is TNat) ib h HTOZ
appZOptTyped (TOVar _) ib h = HTOApp (Is TNat) ib h HTOZ
appZOptTyped TOS ib h = HTOApp (Is TNat) ib h HTOZ
appZOptTyped TOK ib h = HTOApp (Is TNat) ib h HTOZ
appZOptTyped TOZ ib h = HTOApp (Is TNat) ib h HTOZ
appZOptTyped TOSucc ib h = HTOApp (Is TNat) ib h HTOZ
appZOptTyped TORec ib h = HTOApp (Is TNat) ib h HTOZ

-- | Typing derivation for 'drop2ZTO' closing two dummy leading 'TNat' variables.
drop2ZTyped ::
    forall g b.
    foreach (oZ :: TOpen) ->
    Is (b :: TTy) ->
    HasTOpen (TNat : TNat : g) oZ b ->
    HasTOpen g (drop2ZTO oZ) b
drop2ZTyped oZ ib@(Is b) hZ =
    let fallback =
            HTOApp
                (Is TNat)
                ib
                (HTOApp (Is TNat) (Is (TArr TNat b)) (absTOTyped (absTO oZ) (Is TNat) (absTOTyped oZ (Is TNat) hZ)) HTOZ)
                HTOZ
     in case inspectVal (dropZeroTO oZ) of
            Reveal Nothing Refl -> fallback
            Reveal (Just o1) Refl -> case inspectVal (dropZeroTO o1) of
                Reveal Nothing Refl -> fallback
                Reveal (Just o2) Refl ->
                    dropZeroTOTyped o1 o2 Refl (dropZeroTOTyped oZ o1 Refl hZ)

-- | Typing derivation for 'recStepOptTO' compiling a primitive-recursion step body.
recStepOptTyped ::
    forall g tRes.
    foreach (oStep :: TOpen) ->
    Is (tRes :: TTy) ->
    HasTOpen (TNat : TNat : tRes : g) oStep tRes ->
    HasTOpen g (recStepOptTO oStep) (TArr TNat (TArr tRes tRes))
recStepOptTyped oStep itRes@(Is tRes) hStep =
    let fallback =
            recStepTOTyped
                tRes
                (absTOTyped (absTO (absTO oStep)) itRes (absTOTyped (absTO oStep) (Is TNat) (absTOTyped oStep (Is TNat) hStep)))
     in case inspectVal (dropZeroTO oStep) of
            Reveal Nothing Refl -> fallback
            Reveal (Just o1) Refl -> case inspectVal (dropZeroTO o1) of
                Reveal Nothing Refl -> fallback
                Reveal (Just o2) Refl ->
                    tKConstOpen (Is TNat) (absTOTyped o2 itRes (dropZeroTOTyped o1 o2 Refl (dropZeroTOTyped oStep o1 Refl hStep)))

--------------------------------------------------------------------------------
-- Section 2: Weak-head determinism and numeral uniqueness
--------------------------------------------------------------------------------

-- | Canonical weak-head numeral forms ('TZ' and @TApp TSucc m@) that cannot step.
type TWhnfNF :: TTerm -> Type
data TWhnfNF e where
    TNFZ :: TWhnfNF TZ
    TNFSuccApp :: TWhnfNF (TApp TSucc m)

-- | No 'TWhnfNF' can take a 'TWhnfStep'.
tWhnfNFNoStep :: TWhnfNF a -> TWhnfStep a b -> Void
tWhnfNFNoStep TNFZ st = case st of {}
tWhnfNFNoStep TNFSuccApp (TWStepAppL st) = case st of {}

noStepApp1S :: TWhnfStep (TApp TS x) b -> Void
noStepApp1S (TWStepAppL st) = case st of {}

noStepApp2S :: TWhnfStep (TApp (TApp TS x) y) b -> Void
noStepApp2S (TWStepAppL st) = noStepApp1S st

noStepApp1K :: TWhnfStep (TApp TK x) b -> Void
noStepApp1K (TWStepAppL st) = case st of {}

noStepApp1Rec :: TWhnfStep (TApp TRec z) b -> Void
noStepApp1Rec (TWStepAppL st) = case st of {}

noStepApp2Rec :: TWhnfStep (TApp (TApp TRec z) s) b -> Void
noStepApp2Rec (TWStepAppL st) = noStepApp1Rec st

-- | System T weak-head single-step reduction is deterministic.
tWhnfStepUnique :: TWhnfStep a b -> TWhnfStep a c -> b :~: c
tWhnfStepUnique TWStepS TWStepS = Refl
tWhnfStepUnique TWStepS (TWStepAppL st) = case noStepApp2S st of {}
tWhnfStepUnique (TWStepAppL st) TWStepS = case noStepApp2S st of {}
tWhnfStepUnique TWStepK TWStepK = Refl
tWhnfStepUnique TWStepK (TWStepAppL st) = case noStepApp1K st of {}
tWhnfStepUnique (TWStepAppL st) TWStepK = case noStepApp1K st of {}
tWhnfStepUnique (TWStepRecZ _) (TWStepRecZ _) = Refl
tWhnfStepUnique (TWStepRecZ p) (TWStepRecS q) = case tWhnfStepsNFEq p TNFZ q TNFSuccApp of {}
tWhnfStepUnique (TWStepRecS p) (TWStepRecZ q) = case tWhnfStepsNFEq p TNFSuccApp q TNFZ of {}
tWhnfStepUnique (TWStepRecS p) (TWStepRecS q) = case tWhnfStepsNFEq p TNFSuccApp q TNFSuccApp of
    Refl -> Refl
tWhnfStepUnique (TWStepRecZ _) (TWStepAppL st) = case noStepApp2Rec st of {}
tWhnfStepUnique (TWStepAppL st) (TWStepRecZ _) = case noStepApp2Rec st of {}
tWhnfStepUnique (TWStepRecS _) (TWStepAppL st) = case noStepApp2Rec st of {}
tWhnfStepUnique (TWStepAppL st) (TWStepRecS _) = case noStepApp2Rec st of {}
tWhnfStepUnique (TWStepAppL st1) (TWStepAppL st2) = case tWhnfStepUnique st1 st2 of
    Refl -> Refl

-- | Two weak-head reductions from the same term to canonical numeral forms reach the same form.
tWhnfStepsNFEq :: TWhnfStepsTo a b -> TWhnfNF b -> TWhnfStepsTo a c -> TWhnfNF c -> b :~: c
tWhnfStepsNFEq TWStepsRefl _ TWStepsRefl _ = Refl
tWhnfStepsNFEq TWStepsRefl nf1 (TWStepsCons st2 _) _ = case tWhnfNFNoStep nf1 st2 of {}
tWhnfStepsNFEq (TWStepsCons st1 _) _ TWStepsRefl nf2 = case tWhnfNFNoStep nf2 st1 of {}
tWhnfStepsNFEq (TWStepsCons st1 r1) nf1 (TWStepsCons st2 r2) nf2 =
    case tWhnfStepUnique st1 st2 of
        Refl -> tWhnfStepsNFEq r1 nf1 r2 nf2

-- | A System T term evaluates to at most one Peano numeral.
isNumeralUnique :: IsNumeral u n -> IsNumeral u m -> n :~: m
isNumeralUnique (NumZero _) (NumZero _) = Refl
isNumeralUnique (NumZero p) (NumSucc q _) = case tWhnfStepsNFEq p TNFZ q TNFSuccApp of {}
isNumeralUnique (NumSucc p _) (NumZero q) = case tWhnfStepsNFEq p TNFSuccApp q TNFZ of {}
isNumeralUnique (NumSucc p nm1) (NumSucc q nm2) =
    case tWhnfStepsNFEq p TNFSuccApp q TNFSuccApp of
        Refl -> case isNumeralUnique nm1 nm2 of
            Refl -> Refl

-- | Recover the retained target term from a 'TWhnfStep'.
whnfStepTarget :: forall {b :: TTerm}. foreach (a :: TTerm) -> TWhnfStep a b -> Inspect b
whnfStepTarget (TApp (TApp (TApp TS x) y) z) TWStepS = Reveal (TApp (TApp x z) (TApp y z)) Refl
whnfStepTarget (TApp (TApp TK x) _) TWStepK = Reveal x Refl
whnfStepTarget (TApp (TApp (TApp TRec z) _) _) (TWStepRecZ _) = Reveal z Refl
whnfStepTarget (TApp (TApp (TApp TRec z) s) n) (TWStepRecS stepsN) = case whnfStepsTarget n stepsN of
    Reveal (TApp TSucc m) Refl -> Reveal (TApp (TApp s m) (TApp (TApp (TApp TRec z) s) m)) Refl
    Reveal _ eq -> case eq of {}
whnfStepTarget (TApp f a) (TWStepAppL st) = case whnfStepTarget f st of
    Reveal f' Refl -> Reveal (TApp f' a) Refl

-- | Recover the retained right endpoint of a 'TWhnfStepsTo' derivation.
whnfStepsTarget :: forall {b :: TTerm}. foreach (a :: TTerm) -> TWhnfStepsTo a b -> Inspect b
whnfStepsTarget a TWStepsRefl = Reveal a Refl
whnfStepsTarget a (TWStepsCons st rest) = case whnfStepTarget a st of
    Reveal mid Refl -> whnfStepsTarget mid rest

-- | Recover the retained Peano numeral index from an 'IsNumeral' witness.
numeralIs :: IsNumeral e n -> Is n
numeralIs (NumZero _) = Is Zero
numeralIs (NumSucc _ numM) = case numeralIs numM of
    Is k -> Is (Succ k)

-- | Prepend one weak-head step to an 'IsNumeral' witness.
numeralPrependStep :: TWhnfStep a b -> IsNumeral b n -> IsNumeral a n
numeralPrependStep st (NumZero rest) = NumZero (TWStepsCons st rest)
numeralPrependStep st (NumSucc rest numM) = NumSucc (TWStepsCons st rest) numM

-- | Prepend multi-step weak-head reduction to an 'IsNumeral' witness.
numeralPrependSteps :: TWhnfStepsTo a b -> IsNumeral b n -> IsNumeral a n
numeralPrependSteps p (NumZero rest) = NumZero (tWhnfStepsTrans p rest)
numeralPrependSteps p (NumSucc rest numM) = NumSucc (tWhnfStepsTrans p rest) numM

--------------------------------------------------------------------------------
-- Section 3: Wrapper-free binary Tait reducibility and strong normalization
--------------------------------------------------------------------------------

-- | Witness that two System T terms evaluate to the same Peano numeral.
type EqNat :: TTerm -> TTerm -> Type
data EqNat u1 u2 where
    MkEqNat :: Is (n :: Nat) -> IsNumeral u1 n -> IsNumeral u2 n -> EqNat u1 u2

-- | Wrapper-free binary Tait reducibility. See Note [Wrapper-free binary Tait reducibility].
type family TRel (ty :: TTy) (u1 :: TTerm) (u2 :: TTerm) :: Type where
    TRel TNat u1 u2 = EqNat u1 u2
    TRel (TArr a b) f1 f2 =
        foreach (x1 :: TTerm) (x2 :: TTerm) ->
        TRel a x1 x2 ->
        TRel b (TApp f1 x1) (TApp f2 x2)

-- | Backward closure of 'TRel' under one weak-head step on the left.
tRelStepL ::
    foreach (ty :: TTy) (u1 :: TTerm) (u1' :: TTerm) (u2 :: TTerm) ->
    TWhnfStep u1 u1' ->
    TRel ty u1' u2 ->
    TRel ty u1 u2
tRelStepL TNat _ _ _ st (MkEqNat n num1 num2) = MkEqNat n (numeralPrependStep st num1) num2
tRelStepL (TArr a b) f1 f1' f2 st rel = \x1 x2 rx ->
    tRelStepL b (TApp f1 x1) (TApp f1' x1) (TApp f2 x2) (TWStepAppL st) (rel x1 x2 rx)

-- | Backward closure of 'TRel' under one weak-head step on the right.
tRelStepR ::
    foreach (ty :: TTy) (u1 :: TTerm) (u2 :: TTerm) (u2' :: TTerm) ->
    TWhnfStep u2 u2' ->
    TRel ty u1 u2' ->
    TRel ty u1 u2
tRelStepR TNat _ _ _ st (MkEqNat n num1 num2) = MkEqNat n num1 (numeralPrependStep st num2)
tRelStepR (TArr a b) f1 f2 f2' st rel = \x1 x2 rx ->
    tRelStepR b (TApp f1 x1) (TApp f2 x2) (TApp f2' x2) (TWStepAppL st) (rel x1 x2 rx)

-- | Backward closure of 'TRel' under multi-step weak-head reduction on the left.
tRelStepsL ::
    foreach (ty :: TTy) (u1 :: TTerm) (u1' :: TTerm) (u2 :: TTerm) ->
    TWhnfStepsTo u1 u1' ->
    TRel ty u1' u2 ->
    TRel ty u1 u2
tRelStepsL _ _ _ _ TWStepsRefl r = r
tRelStepsL ty u1 u1' u2 (TWStepsCons st rest) r = case whnfStepTarget u1 st of
    Reveal mid Refl -> tRelStepL ty u1 mid u2 st (tRelStepsL ty mid u1' u2 rest r)

-- | Backward closure of 'TRel' under multi-step weak-head reduction on the right.
tRelStepsR ::
    foreach (ty :: TTy) (u1 :: TTerm) (u2 :: TTerm) (u2' :: TTerm) ->
    TWhnfStepsTo u2 u2' ->
    TRel ty u1 u2' ->
    TRel ty u1 u2
tRelStepsR _ _ _ _ TWStepsRefl r = r
tRelStepsR ty u1 u2 u2' (TWStepsCons st rest) r = case whnfStepTarget u2 st of
    Reveal mid Refl -> tRelStepR ty u1 u2 mid st (tRelStepsR ty u1 mid u2' rest r)

-- | Reducibility of the 'TS' combinator.
tRelS ::
    foreach (a :: TTy) (b :: TTy) (c :: TTy) ->
    TRel (TArr (TArr a (TArr b c)) (TArr (TArr a b) (TArr a c))) TS TS
tRelS a b c = \f1 f2 rf g1 g2 rg x1 x2 rx ->
    tRelStepL
        c
        (TApp (TApp (TApp TS f1) g1) x1)
        (TApp (TApp f1 x1) (TApp g1 x1))
        (TApp (TApp (TApp TS f2) g2) x2)
        TWStepS
        ( tRelStepR
            c
            (TApp (TApp f1 x1) (TApp g1 x1))
            (TApp (TApp (TApp TS f2) g2) x2)
            (TApp (TApp f2 x2) (TApp g2 x2))
            TWStepS
            (rf x1 x2 rx (TApp g1 x1) (TApp g2 x2) (rg x1 x2 rx))
        )

-- | Reducibility of the 'TK' combinator.
tRelK :: foreach (a :: TTy) (b :: TTy) -> TRel (TArr a (TArr b a)) TK TK
tRelK a _ = \x1 x2 rx y1 y2 _ ->
    tRelStepL
        a
        (TApp (TApp TK x1) y1)
        x1
        (TApp (TApp TK x2) y2)
        TWStepK
        (tRelStepR a x1 (TApp (TApp TK x2) y2) x2 TWStepK rx)

-- | Reducibility of zero 'TZ'.
tRelZ :: TRel TNat TZ TZ
tRelZ = MkEqNat (Is Zero) (NumZero TWStepsRefl) (NumZero TWStepsRefl)

-- | Reducibility of successor 'TSucc'.
tRelSucc :: TRel (TArr TNat TNat) TSucc TSucc
tRelSucc = \_ _ (MkEqNat (Is k) num1 num2) ->
    MkEqNat (Is (Succ k)) (NumSucc TWStepsRefl num1) (NumSucc TWStepsRefl num2)

-- | Induction loop proving reducibility of 'TRec' over simultaneous 'IsNumeral' derivations.
tRelRecLoop ::
    foreach (a :: TTy) (z1 :: TTerm) (z2 :: TTerm) (s1 :: TTerm) (s2 :: TTerm) (n1 :: TTerm) (n2 :: TTerm) (k :: Nat) ->
    TRel a z1 z2 ->
    TRel (TArr TNat (TArr a a)) s1 s2 ->
    IsNumeral n1 k ->
    IsNumeral n2 k ->
    TRel a (TApp (TApp (TApp TRec z1) s1) n1) (TApp (TApp (TApp TRec z2) s2) n2)
tRelRecLoop a z1 z2 s1 s2 n1 n2 Zero rz _ (NumZero st1) (NumZero st2) =
    tRelStepL
        a
        (TApp (TApp (TApp TRec z1) s1) n1)
        z1
        (TApp (TApp (TApp TRec z2) s2) n2)
        (TWStepRecZ st1)
        (tRelStepR a z1 (TApp (TApp (TApp TRec z2) s2) n2) z2 (TWStepRecZ st2) rz)
tRelRecLoop a z1 z2 s1 s2 n1 n2 (Succ k') rz rs (NumSucc st1 num1') (NumSucc st2 num2') =
    case whnfStepsTarget n1 st1 of
        Reveal (TApp TSucc m1) Refl -> case whnfStepsTarget n2 st2 of
            Reveal (TApp TSucc m2) Refl ->
                let ih = tRelRecLoop a z1 z2 s1 s2 m1 m2 k' rz rs num1' num2'
                    stepRel =
                        rs
                            m1
                            m2
                            (MkEqNat (Is k') num1' num2')
                            (TApp (TApp (TApp TRec z1) s1) m1)
                            (TApp (TApp (TApp TRec z2) s2) m2)
                            ih
                 in tRelStepL
                        a
                        (TApp (TApp (TApp TRec z1) s1) n1)
                        (TApp (TApp s1 m1) (TApp (TApp (TApp TRec z1) s1) m1))
                        (TApp (TApp (TApp TRec z2) s2) n2)
                        (TWStepRecS st1)
                        ( tRelStepR
                            a
                            (TApp (TApp s1 m1) (TApp (TApp (TApp TRec z1) s1) m1))
                            (TApp (TApp (TApp TRec z2) s2) n2)
                            (TApp (TApp s2 m2) (TApp (TApp (TApp TRec z2) s2) m2))
                            (TWStepRecS st2)
                            stepRel
                        )
            Reveal _ eq -> case eq of {}
        Reveal _ eq -> case eq of {}

-- | Reducibility of Gödel's primitive recursor 'TRec' at any finite type @a@.
tRelRec :: foreach (a :: TTy) -> TRel (TArr a (TArr (TArr TNat (TArr a a)) (TArr TNat a))) TRec TRec
tRelRec a = \z1 z2 rz s1 s2 rs n1 n2 (MkEqNat (Is k) num1 num2) ->
    tRelRecLoop a z1 z2 s1 s2 n1 n2 k rz rs num1 num2

-- | Fundamental theorem of Tait reducibility for closed System T combinators.
tRelSysT :: foreach (e :: TTerm) (ty :: TTy) -> HasSysT e ty -> TRel ty e e
tRelSysT TS _ (HTS (Is a) (Is b) (Is c)) = tRelS a b c
tRelSysT TK _ (HTK (Is a) (Is b)) = tRelK a b
tRelSysT TZ _ HTZ = tRelZ
tRelSysT TSucc _ HTSucc = tRelSucc
tRelSysT TRec _ (HTRec (Is a)) = tRelRec a
tRelSysT (TApp f e) b (HTApp (Is a) hf he) = tRelSysT f (TArr a b) hf e e (tRelSysT e a he)

-- | Fuel-free operational strong normalization for every closed @HasSysT e TNat@.
sysTNormalizes :: foreach (e :: TTerm) -> HasSysT e TNat -> HaltsNat e
sysTNormalizes e h = case tRelSysT e TNat h of
    MkEqNat n num _ -> MkHaltsNat n num

-- | Simultaneous closing environment of 'TRel'-related System T terms.
type EnvTRel :: List TTy -> List TTerm -> List TTerm -> Type
data EnvTRel g us1 us2 where
    EnvTRelNil :: EnvTRel [] [] []
    EnvTRelCons ::
        TRel a u1 u2 ->
        EnvTRel g us1 us2 ->
        EnvTRel (a : g) (u1 : us1) (u2 : us2)

-- | Look up a pair of 'TRel'-related closing terms in 'EnvTRel'.
lookupEnvTRel ::
    forall g.
    foreach (us1 :: List TTerm) (us2 :: List TTerm) (x :: Nat) (ty :: TTy) ->
    Lookup g x ty ->
    EnvTRel g us1 us2 ->
    TRel ty (nthTTerm x us1) (nthTTerm x us2)
lookupEnvTRel (_ : _) (_ : _) Zero _ LHere (EnvTRelCons r _) = r
lookupEnvTRel (_ : u1s) (_ : u2s) (Succ x) ty (LThere l) (EnvTRelCons _ rest) =
    lookupEnvTRel u1s u2s x ty l rest
lookupEnvTRel [] _ _ _ l EnvTRelNil = case l of {}

-- | Closing an open term after 'dropZeroTO' drops the unused head substitution entry.
substTODropZero ::
    foreach (o :: TOpen) (o' :: TOpen) (x :: TTerm) (us :: List TTerm) ->
    dropZeroTO o :~: Just o' ->
    substTO (x : us) o :~: substTO us o'
substTODropZero (TOVar Zero) _ _ _ eq = case eq of {}
substTODropZero (TOVar (Succ _)) _ _ _ Refl = Refl
substTODropZero TOS _ _ _ Refl = Refl
substTODropZero TOK _ _ _ Refl = Refl
substTODropZero TOZ _ _ _ Refl = Refl
substTODropZero TOSucc _ _ _ Refl = Refl
substTODropZero TORec _ _ _ Refl = Refl
substTODropZero (TOApp f e) _ x us eq =
    case inspectVal (dropZeroTO f) of
        Reveal Nothing Refl -> case eq of {}
        Reveal (Just f') Refl ->
            case inspectVal (dropZeroTO e) of
                Reveal Nothing Refl -> case eq of {}
                Reveal (Just e') Refl -> case eq of
                    Refl -> case substTODropZero f f' x us Refl of
                        Refl -> case substTODropZero e e' x us Refl of
                            Refl -> Refl

-- | Internal fundamental theorem of 'TRel' without requiring a retained context list.
fundTRelOpen' ::
    forall g.
    foreach (o :: TOpen) (ty :: TTy) (us1 :: List TTerm) (us2 :: List TTerm) ->
    HasTOpen g o ty ->
    EnvTRel g us1 us2 ->
    TRel ty (substTO us1 o) (substTO us2 o)
fundTRelOpen' (TOVar x) ty us1 us2 (HTOVar _ l) env = lookupEnvTRel us1 us2 x ty l env
fundTRelOpen' TOS _ _ _ (HTOS (Is a) (Is b) (Is c)) _ = tRelS a b c
fundTRelOpen' TOK _ _ _ (HTOK (Is a) (Is b)) _ = tRelK a b
fundTRelOpen' TOZ _ _ _ HTOZ _ = tRelZ
fundTRelOpen' TOSucc _ _ _ HTOSucc _ = tRelSucc
fundTRelOpen' TORec _ _ _ (HTORec (Is a)) _ = tRelRec a
fundTRelOpen' (TOApp f e) b us1 us2 (HTOApp (Is a) _ hf he) env =
    fundTRelOpen' f (TArr a b) us1 us2 hf env (substTO us1 e) (substTO us2 e) (fundTRelOpen' e a us1 us2 he env)

-- | Fundamental theorem of 'TRel' for open System T combinators.
fundTRelOpen ::
    foreach (g :: List TTy) (o :: TOpen) (ty :: TTy) (us1 :: List TTerm) (us2 :: List TTerm) ->
    HasTOpen g o ty ->
    EnvTRel g us1 us2 ->
    TRel ty (substTO us1 o) (substTO us2 o)
fundTRelOpen _ = fundTRelOpen'

-- | Prepend one 'TWStepS' step on the left of a 'TRel' witness.
mkSRel ::
    foreach (b :: TTy) (af :: TTerm) (ae :: TTerm) (x1 :: TTerm) (f2 :: TTerm) (e2 :: TTerm) ->
    TRel b (TApp (TApp af x1) (TApp ae x1)) (TApp f2 e2) ->
    TRel b (TApp (TApp (TApp TS af) ae) x1) (TApp f2 e2)
mkSRel b af ae x1 f2 e2 =
    tRelStepL b (TApp (TApp (TApp TS af) ae) x1) (TApp (TApp af x1) (TApp ae x1)) (TApp f2 e2) TWStepS

-- | Verified soundness of typed bracket abstraction 'absTO' under 'TRel'.
tRelAbsTO ::
    forall g a b.
    foreach (o :: TOpen) (us1 :: List TTerm) (us2 :: List TTerm) (x1 :: TTerm) (x2 :: TTerm) ->
    Is (a :: TTy) ->
    HasTOpen (a : g) o b ->
    EnvTRel g us1 us2 ->
    TRel a x1 x2 ->
    TRel b (TApp (substTO us1 (absTO o)) x1) (substTO (x2 : us2) o)
tRelAbsTO (TOVar Zero) _ _ x1 x2 (Is a) (HTOVar _ LHere) _ rx =
    tRelStepL
        a
        (TApp (TApp (TApp TS TK) TK) x1)
        (TApp (TApp TK x1) (TApp TK x1))
        x2
        TWStepS
        (tRelStepL a (TApp (TApp TK x1) (TApp TK x1)) x1 x2 TWStepK rx)
tRelAbsTO (TOVar (Succ n)) us1 us2 x1 _ _ (HTOVar (Is b) (LThere l)) env _ =
    tRelStepL
        b
        (TApp (TApp TK (nthTTerm n us1)) x1)
        (nthTTerm n us1)
        (nthTTerm n us2)
        TWStepK
        (lookupEnvTRel us1 us2 n b l env)
tRelAbsTO TOS _ _ x1 _ _ (HTOS (Is x) (Is y) (Is z)) _ _ =
    tRelStepL
        (TArr (TArr x (TArr y z)) (TArr (TArr x y) (TArr x z)))
        (TApp (TApp TK TS) x1)
        TS
        TS
        TWStepK
        (tRelS x y z)
tRelAbsTO TOK _ _ x1 _ _ (HTOK (Is x) (Is y)) _ _ =
    tRelStepL
        (TArr x (TArr y x))
        (TApp (TApp TK TK) x1)
        TK
        TK
        TWStepK
        (tRelK x y)
tRelAbsTO TOZ _ _ x1 _ _ HTOZ _ _ =
    tRelStepL TNat (TApp (TApp TK TZ) x1) TZ TZ TWStepK tRelZ
tRelAbsTO TOSucc _ _ x1 _ _ HTOSucc _ _ =
    tRelStepL (TArr TNat TNat) (TApp (TApp TK TSucc) x1) TSucc TSucc TWStepK tRelSucc
tRelAbsTO TORec _ _ x1 _ _ (HTORec (Is x)) _ _ =
    tRelStepL
        (TArr x (TArr (TArr TNat (TArr x x)) (TArr TNat x)))
        (TApp (TApp TK TRec) x1)
        TRec
        TRec
        TWStepK
        (tRelRec x)
tRelAbsTO (TOApp f e) us1 us2 x1 x2 ia (HTOApp ic (Is b) hf he) env rx =
    case inspectVal (dropZeroTO (TOApp f e)) of
        Reveal (Just o') Refl ->
            case substTODropZero (TOApp f e) o' x2 us2 Refl of
                Refl ->
                    tRelStepL
                        b
                        (TApp (TApp TK (substTO us1 o')) x1)
                        (substTO us1 o')
                        (substTO us2 o')
                        TWStepK
                        (fundTRelOpen' o' b us1 us2 (dropZeroTOTyped (TOApp f e) o' Refl (HTOApp ic (Is b) hf he)) env)
        Reveal Nothing Refl ->
            let sCase =
                    mkSRel
                        b
                        (substTO us1 (absTO f))
                        (substTO us1 (absTO e))
                        x1
                        (substTO (x2 : us2) f)
                        (substTO (x2 : us2) e)
                        ( tRelAbsTO
                            f
                            us1
                            us2
                            x1
                            x2
                            ia
                            hf
                            env
                            rx
                            (TApp (substTO us1 (absTO e)) x1)
                            (substTO (x2 : us2) e)
                            (tRelAbsTO e us1 us2 x1 x2 ia he env rx)
                        )
             in case e of
                    TOVar n -> case n of
                        Zero -> case inspectVal (dropZeroTO f) of
                            Reveal (Just f') Refl -> case he of
                                HTOVar _ LHere -> case substTODropZero f f' x2 us2 Refl of
                                    Refl -> case ia of
                                        Is a ->
                                            fundTRelOpen'
                                                f'
                                                (TArr a b)
                                                us1
                                                us2
                                                (dropZeroTOTyped f f' Refl hf)
                                                env
                                                x1
                                                x2
                                                rx
                            Reveal Nothing Refl -> sCase
                        Succ _ -> sCase
                    TOS -> sCase
                    TOK -> sCase
                    TOZ -> sCase
                    TOSucc -> sCase
                    TORec -> sCase
                    TOApp _ _ -> sCase

-- | Soundness of 'appZOpt' under 'TRel'.
tRelAppZOpt ::
    forall g b.
    foreach (o :: TOpen) (us1 :: List TTerm) (us2 :: List TTerm) ->
    Is (b :: TTy) ->
    HasTOpen g o (TArr TNat b) ->
    EnvTRel g us1 us2 ->
    TRel b (substTO us1 (appZOpt o)) (TApp (substTO us2 o) TZ)
tRelAppZOpt (TOApp f e) us1 us2 (Is b) h@(HTOApp _ _ hf he) env = case f of
    TOK -> case hf of
        HTOK _ _ ->
            tRelStepR
                b
                (substTO us1 e)
                (TApp (TApp TK (substTO us2 e)) TZ)
                (substTO us2 e)
                TWStepK
                (fundTRelOpen' e b us1 us2 he env)
    TOVar x -> fundTRelOpen' (TOApp (TOVar x) e) (TArr TNat b) us1 us2 h env TZ TZ tRelZ
    TOS -> fundTRelOpen' (TOApp TOS e) (TArr TNat b) us1 us2 h env TZ TZ tRelZ
    TOZ -> fundTRelOpen' (TOApp TOZ e) (TArr TNat b) us1 us2 h env TZ TZ tRelZ
    TOSucc -> fundTRelOpen' (TOApp TOSucc e) (TArr TNat b) us1 us2 h env TZ TZ tRelZ
    TORec -> fundTRelOpen' (TOApp TORec e) (TArr TNat b) us1 us2 h env TZ TZ tRelZ
    TOApp f1 f2 -> fundTRelOpen' (TOApp (TOApp f1 f2) e) (TArr TNat b) us1 us2 h env TZ TZ tRelZ
tRelAppZOpt (TOVar x) us1 us2 (Is b) h env = fundTRelOpen' (TOVar x) (TArr TNat b) us1 us2 h env TZ TZ tRelZ
tRelAppZOpt TOS us1 us2 (Is b) h env = fundTRelOpen' TOS (TArr TNat b) us1 us2 h env TZ TZ tRelZ
tRelAppZOpt TOK us1 us2 (Is b) h env = fundTRelOpen' TOK (TArr TNat b) us1 us2 h env TZ TZ tRelZ
tRelAppZOpt TOZ us1 us2 (Is b) h env = fundTRelOpen' TOZ (TArr TNat b) us1 us2 h env TZ TZ tRelZ
tRelAppZOpt TOSucc us1 us2 (Is b) h env = fundTRelOpen' TOSucc (TArr TNat b) us1 us2 h env TZ TZ tRelZ
tRelAppZOpt TORec us1 us2 (Is b) h env = fundTRelOpen' TORec (TArr TNat b) us1 us2 h env TZ TZ tRelZ

-- | Closed open combinators are self-related in 'TRel' after 'closeTO'.
tRelCloseTO :: foreach (o :: TOpen) (ty :: TTy) -> HasTOpen [] o ty -> TRel ty (closeTO o) (closeTO o)
tRelCloseTO o ty h = case substTOClosedEq h of
    Refl -> fundTRelOpen [] o ty [] [] h EnvTRelNil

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
