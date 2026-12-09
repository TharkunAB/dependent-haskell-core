{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Typing of open System T terms, determinism of weak-head reduction and the
wrapper-free binary Tait relation 'TRel'. The relation gives fuel-free strong
normalization ('sysTNormalizes') and the adequacy of bracket abstraction
('tRelAbsTO').

See Note [Wrapper-free binary Tait reducibility].
-}
module Data.Logic.SystemT.Relation.Dependent (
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
) where

import Data.Kind (Type)
import Data.List.Dependent.All (Lookup (..))
import Data.Logic.Hilbert.OnePoint.Dependent (TTerm (..), TTy (..))
import Data.Logic.SystemT.Dependent (HaltsNat (..), HasSysT (..), IsNumeral (..), TWhnfStep (..), TWhnfStepsTo (..), tWhnfStepsTrans)
import Data.Logic.SystemT.Open.Dependent (TIOpen, TOpen (..), absTO (..), appZOpt (..), closeTO (..), drop2ZTO (..), dropZeroTO (..), natToTOpen (..), nthTTerm (..), recStepOptTO (..), recStepTO (..), substTO (..), zeroOfTOpen (..))
import Data.Nat.Dependent (Nat (..))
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
appZOptTyped (TOApp f _) ib h@(HTOApp _ _ hf he) = case f of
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
tRelStepL (TArr _ b) f1 f1' f2 st rel = \x1 x2 rx ->
    tRelStepL b (TApp f1 x1) (TApp f1' x1) (TApp f2 x2) (TWStepAppL st) (rel x1 x2 rx)

-- | Backward closure of 'TRel' under one weak-head step on the right.
tRelStepR ::
    foreach (ty :: TTy) (u1 :: TTerm) (u2 :: TTerm) (u2' :: TTerm) ->
    TWhnfStep u2 u2' ->
    TRel ty u1 u2' ->
    TRel ty u1 u2
tRelStepR TNat _ _ _ st (MkEqNat n num1 num2) = MkEqNat n num1 (numeralPrependStep st num2)
tRelStepR (TArr _ b) f1 f2 f2' st rel = \x1 x2 rx ->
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
tRelS _ _ c = \f1 f2 rf g1 g2 rg x1 x2 rx ->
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
