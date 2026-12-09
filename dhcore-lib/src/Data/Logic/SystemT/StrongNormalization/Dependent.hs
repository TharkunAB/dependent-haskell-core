{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Full strong normalization ('SNT') for Gödel's System T under full
non-deterministic one-step reduction ('FullTStep') and open combinator
reduction ('FullTOpenStep'), proved via Girard-Tait reducibility candidates
and Urciuoli's constructive successor-peeling induction.

Primary references:

  * Sebastián Urciuoli, "A Formal Proof of the Strong Normalization Theorem
    for System T in Agda", LSFA 2022 / EPTCS 376, 2023, pp. 81-99,
    arXiv:2303.13258.
  * Jean-Yves Girard, Yves Lafont, and Paul Taylor, "Proofs and Types",
    Chapter 7 (Strong Normalisation for System T), Cambridge University
    Press, 1989.
  * Kurt Gödel, "Über eine bisher noch nicht benützte Erweiterung des finiten
    Standpunktes", Dialectica 12(3-4):280-287, 1958.

See Note [Strong normalization for System T].
-}
module Data.Logic.SystemT.StrongNormalization.Dependent (
    -- * Full non-deterministic one-step reduction for System T
    FullTStep (..),
    FullTSteps,
    fullStepTarget,
    fullStepsAppL,
    fullStepsAppR,
    whnfStepToFullSteps,
    whnfStepsToFullSteps,

    -- * Accessibility-based strong normalization
    SNT,
    snStep,
    snSteps,
    snAppL,
    snAppR,
    snZ,
    snSucc,

    -- * Girard-Tait reducibility candidates (CR1-CR3) and Urciuoli's recursor lemma
    NeutralT (..),
    NeutralAppStep (..),
    neutralAppStepInv,
    RedSN,
    RedInhab (..),
    CRProps (..),
    crProps,
    redToSN,
    redStep,
    cr3Neutral,
    StepOrUnSucc (..),
    accSOUFromSteps,
    snToAccSOU,
    accSOUToSN,
    redSucc,
    redK,
    redS,
    redRec,

    -- * Closed strong normalization theorem
    sysTRed,
    sysTStronglyNormalizes,

    -- * Open combinator strong normalization via simultaneous substitution
    FullTOpenStep (..),
    SNTOpen,
    EnvRedSN (..),
    SomeEnvRedSN (..),
    lookupEnvRedSN,
    mkCanonEnv,
    fundRedSNOpen,
    substTOFullStep,
    snPullbackSubstTO,
    openSysTStronglyNormalizes,
) where

import Data.Kind (Type)
import Data.List.Dependent.All (Lookup (..))
import Data.Logic.Hilbert.OnePoint.Dependent (TTerm (..), TTy (..))
import Data.Logic.SystemT.Dependent (HasSysT (..), TWhnfStep (..), TWhnfStepsTo (..))
import Data.Logic.SystemT.Open.Dependent (TOpen (..), nthTTerm (..), substTO (..))
import Data.Logic.SystemT.Relation.Dependent (HasTOpen (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Flip (..), Star (..), starSingle, starTrans)
import Data.Relation.WellFounded.Dependent (Acc (..))
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import Data.Void (Void)
import GHC.List (List)

{- Note [Strong normalization for System T]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module upgrades the System T compiler metatheory from weak-head
normalization ('TWhnfStep' / 'sysTNormalizes' in "Data.Logic.SystemT.Relation.Dependent")
to full strong normalization ('SNT' under 'FullTStep'), following:

  Sebastián Urciuoli, "A Formal Proof of the Strong Normalization Theorem for
  System T in Agda", LSFA 2022 / EPTCS 376, 2023, pp. 81-99, arXiv:2303.13258.

Because Dependent Core lambdas compile via verified bracket abstraction
('absTO') into closed combinatory System T terms ('TTerm'), full
non-deterministic reduction ('FullTStep') contracts S, K, Rec-Zero, and
Rec-Succ redexes in every syntactic position (both function and argument
subterms, including under 'TSucc', inside unused 'TK' arguments, inside
abstracted bodies 'K body' and 'S f g', and inside all three arguments of
'TRec'). 'whnfStepToFullSteps' and 'whnfStepsToFullSteps' embed every weak-head
reduction into 'Star FullTStep'.

Key structural choices that keep the proof 100% total and strictly positive:

  1. Accessibility predicate ('SNT'):
     @SNT t = Acc (Flip FullTStep) t@ reuses 'Acc' from
     "Data.Relation.WellFounded.Dependent" and 'Flip' from
     "Data.Relation.Rewriting.Dependent". Every reduction sequence from a
     strongly normalizing term is finite, with zero fuel parameters.

  2. Wrapper-free reducibility candidates ('RedSN' and 'CRProps'):
     'RedSN' is a closed type family structurally recursive on @TTy@ with no
     recursive wrapper datatype. 'NeutralT' classifies saturated combinator
     applications ('NeutK', 'NeutS', 'NeutRec', and their applications
     'NeutApp'), which cannot form a new top-level redex when applied to an
     extra argument ('neutralAppStepInv'). 'crProps' establishes Girard's
     CR1 ('cr1'), CR2 ('cr2'), CR3 ('cr3'), and a canonical inhabitant
     ('crInhab') by a single structural recursion on @TTy@.

  3. Urciuoli's constructive 'TRec' simplification ('StepOrUnSucc'):
     Girard's original Chapter 7 proof inducts on the normal form of @n@ at
     type @Nat@. Following Urciuoli (2023), we avoid computing normal forms and
     instead combine one-step reduction with syntactic peeling of leading
     'TSucc' constructors into one inductive relation 'StepOrUnSucc'
     ('SOU_Step' and 'SOU_UnSucc'). 'snToAccSOU' proves @SNT n -> Acc StepOrUnSucc n@
     by separating outer structural induction on @SNT n@ from inner structural
     induction on @n :: TTerm@ ('accSOUFromSteps'). Each nested 'Acc' induction
     in 'redK', 'redS', and 'redRec' is factored into an independent
     self-recursive function so GHC certifies 100% totality with zero mutual
     recursion.

  4. Simultaneous substitution for open terms ('HasTOpen'):
     'fundRedSNOpen' proves the fundamental theorem under simultaneous
     substitution 'substTO' into 'RedSN'. Pulling back accessibility along
     'substTOFullStep' with 'mkCanonEnv' proves strong normalization for all
     open System T terms ('openSysTStronglyNormalizes').
-}

--------------------------------------------------------------------------------
-- Section 1: Full non-deterministic one-step reduction for System T
--------------------------------------------------------------------------------

{- | Full non-deterministic one-step reduction for combinatory System T.
Contracts S, K, Rec-Zero, and Rec-Succ redexes in every syntactic position,
including under 'TSucc', inside discarded 'TK' arguments, and inside all
arguments of 'TRec'.
-}
type FullTStep :: TTerm -> TTerm -> Type
data FullTStep a b where
    FTStepS :: FullTStep (TApp (TApp (TApp TS x) y) z) (TApp (TApp x z) (TApp y z))
    FTStepK :: FullTStep (TApp (TApp TK x) y) x
    FTStepRecZ :: FullTStep (TApp (TApp (TApp TRec z) s) TZ) z
    FTStepRecS ::
        FullTStep
            (TApp (TApp (TApp TRec z) s) (TApp TSucc m))
            (TApp (TApp s m) (TApp (TApp (TApp TRec z) s) m))
    FTStepAppL :: FullTStep f f' -> FullTStep (TApp f a) (TApp f' a)
    FTStepAppR :: FullTStep a a' -> FullTStep (TApp f a) (TApp f a')

-- | Reflexive-transitive closure of full System T reduction.
type FullTSteps = Star FullTStep

-- | Recover the retained target term of a 'FullTStep' derivation.
fullStepTarget :: forall {b :: TTerm}. foreach (a :: TTerm) -> FullTStep a b -> Inspect b
fullStepTarget (TApp (TApp (TApp TS x) y) z) FTStepS = Reveal (TApp (TApp x z) (TApp y z)) Refl
fullStepTarget (TApp (TApp TK x) _) FTStepK = Reveal x Refl
fullStepTarget (TApp (TApp (TApp TRec z) _) TZ) FTStepRecZ = Reveal z Refl
fullStepTarget (TApp (TApp (TApp TRec z) s) (TApp TSucc m)) FTStepRecS =
    Reveal (TApp (TApp s m) (TApp (TApp (TApp TRec z) s) m)) Refl
fullStepTarget (TApp f a) (FTStepAppL st) = case fullStepTarget f st of
    Reveal f' Refl -> Reveal (TApp f' a) Refl
fullStepTarget (TApp f a) (FTStepAppR st) = case fullStepTarget a st of
    Reveal a' Refl -> Reveal (TApp f a') Refl

-- | Left application congruence for multi-step full System T reduction.
fullStepsAppL :: FullTSteps f f' -> FullTSteps (TApp f a) (TApp f' a)
fullStepsAppL StarRefl = StarRefl
fullStepsAppL (StarStep st rest) = StarStep (FTStepAppL st) (fullStepsAppL rest)

-- | Right application congruence for multi-step full System T reduction.
fullStepsAppR :: FullTSteps a a' -> FullTSteps (TApp f a) (TApp f a')
fullStepsAppR StarRefl = StarRefl
fullStepsAppR (StarStep st rest) = StarStep (FTStepAppR st) (fullStepsAppR rest)

-- | Embed a single weak-head System T step into multi-step full reduction.
whnfStepToFullSteps :: TWhnfStep a b -> FullTSteps a b
whnfStepToFullSteps TWStepS = starSingle FTStepS
whnfStepToFullSteps TWStepK = starSingle FTStepK
whnfStepToFullSteps (TWStepRecZ stN) =
    starTrans (fullStepsAppR (whnfStepsToFullSteps stN)) (starSingle FTStepRecZ)
whnfStepToFullSteps (TWStepRecS stN) =
    starTrans (fullStepsAppR (whnfStepsToFullSteps stN)) (starSingle FTStepRecS)
whnfStepToFullSteps (TWStepAppL stF) = fullStepsAppL (whnfStepToFullSteps stF)

-- | Embed a multi-step weak-head System T reduction into multi-step full reduction.
whnfStepsToFullSteps :: TWhnfStepsTo a b -> FullTSteps a b
whnfStepsToFullSteps TWStepsRefl = StarRefl
whnfStepsToFullSteps (TWStepsCons st rest) =
    starTrans (whnfStepToFullSteps st) (whnfStepsToFullSteps rest)

--------------------------------------------------------------------------------
-- Section 2: Accessibility-based strong normalization
--------------------------------------------------------------------------------

-- | Strong normalization under full non-deterministic System T reduction.
type SNT t = Acc (Flip FullTStep) t

-- | Advance strong normalization across a single 'FullTStep'.
snStep :: SNT a -> FullTStep a b -> SNT b
snStep (Acc prev) st = prev (MkFlip st)

-- | Advance strong normalization across a multi-step 'FullTSteps' path.
snSteps :: SNT a -> FullTSteps a b -> SNT b
snSteps sn StarRefl = sn
snSteps sn (StarStep st rest) = snSteps (snStep sn st) rest

-- | Strong normalization is preserved when projecting the function of an application.
snAppL :: SNT (TApp f a) -> SNT f
snAppL (Acc prev) = Acc (\(MkFlip st) -> snAppL (prev (MkFlip (FTStepAppL st))))

-- | Strong normalization is preserved when projecting the argument of an application.
snAppR :: SNT (TApp f a) -> SNT a
snAppR (Acc prev) = Acc (\(MkFlip st) -> snAppR (prev (MkFlip (FTStepAppR st))))

-- | 'TZ' is strongly normalizing (no outgoing steps).
snZ :: SNT TZ
snZ = Acc (\(MkFlip st) -> case st of {})

-- | 'TSucc' preserves strong normalization under full reduction.
snSucc :: SNT x -> SNT (TApp TSucc x)
snSucc (Acc prev) =
    Acc
        ( \(MkFlip st) -> case st of
            FTStepAppL stS -> case stS of {}
            FTStepAppR stX -> snSucc (prev (MkFlip stX))
        )

--------------------------------------------------------------------------------
-- Section 3: Neutral terms, wrapper-free RedSN, and CR1-CR3
--------------------------------------------------------------------------------

{- | Neutral combinatory System T terms: saturated combinator redexes and their
applications. Applying an extra argument to a neutral term cannot form a new
top-level redex ('neutralAppStepInv').
-}
type NeutralT :: TTerm -> Type
data NeutralT t where
    NeutK :: NeutralT (TApp (TApp TK x) y)
    NeutS :: NeutralT (TApp (TApp (TApp TS x) y) z)
    NeutRec :: NeutralT (TApp (TApp (TApp TRec z) s) n)
    NeutApp :: NeutralT f -> NeutralT (TApp f a)

-- | Classification of every one-step reduct of @TApp f a@ when @f@ is neutral.
type NeutralAppStep :: TTerm -> TTerm -> TTerm -> Type
data NeutralAppStep f a u where
    NAS_Left :: FullTStep f f' -> NeutralAppStep f a (TApp f' a)
    NAS_Right :: FullTStep a a' -> NeutralAppStep f a (TApp f a')

notNeutralTS :: NeutralT TS -> Void
notNeutralTS nf = case nf of {}

notNeutralTK :: NeutralT TK -> Void
notNeutralTK nf = case nf of {}

notNeutralTRec :: NeutralT TRec -> Void
notNeutralTRec nf = case nf of {}

notNeutralTS1 :: NeutralT (TApp TS x) -> Void
notNeutralTS1 (NeutApp nf) = notNeutralTS nf

notNeutralTS2 :: NeutralT (TApp (TApp TS x) y) -> Void
notNeutralTS2 (NeutApp nf) = notNeutralTS1 nf

notNeutralTK1 :: NeutralT (TApp TK x) -> Void
notNeutralTK1 (NeutApp nf) = notNeutralTK nf

notNeutralTRec1 :: NeutralT (TApp TRec z) -> Void
notNeutralTRec1 (NeutApp nf) = notNeutralTRec nf

notNeutralTRec2 :: NeutralT (TApp (TApp TRec z) s) -> Void
notNeutralTRec2 (NeutApp nf) = notNeutralTRec1 nf

-- | Every full reduction step out of @TApp f a@ with neutral @f@ is a congruence step.
neutralAppStepInv :: NeutralT f -> FullTStep (TApp f a) u -> NeutralAppStep f a u
neutralAppStepInv nf FTStepS = case notNeutralTS2 nf of {}
neutralAppStepInv nf FTStepK = case notNeutralTK1 nf of {}
neutralAppStepInv nf FTStepRecZ = case notNeutralTRec2 nf of {}
neutralAppStepInv nf FTStepRecS = case notNeutralTRec2 nf of {}
neutralAppStepInv _ (FTStepAppL stF) = NAS_Left stF
neutralAppStepInv _ (FTStepAppR stA) = NAS_Right stA

{- | Wrapper-free Girard-Tait reducibility candidate family for full strong
normalization on System T types. Structurally recursive on 'TTy' with no
recursive wrapper datatype.
-}
type RedSN :: TTy -> TTerm -> Type
type family RedSN ty t where
    RedSN TNat t = SNT t
    RedSN (TArr a b) f =
        foreach (x :: TTerm) -> RedSN a x -> RedSN b (TApp f x)

-- | Witness of a canonical reducible inhabitant of a System T type.
type RedInhab :: TTy -> Type
data RedInhab ty where
    MkRedInhab :: foreach (u :: TTerm) -> RedSN ty u -> RedInhab ty

-- | Bundled Girard reducibility candidate properties (CR1, CR2, CR3, and inhabitation) at type @ty@.
type CRProps :: TTy -> Type
data CRProps ty where
    MkCRProps ::
        { cr1 :: foreach (t :: TTerm) -> RedSN ty t -> SNT t
        , cr2 :: forall {t' :: TTerm}. foreach (t :: TTerm) -> RedSN ty t -> FullTStep t t' -> RedSN ty t'
        , cr3 ::
            foreach (t :: TTerm) ->
            NeutralT t ->
            (forall {t' :: TTerm}. FullTStep t t' -> RedSN ty t') ->
            RedSN ty t
        , crInhab :: RedInhab ty
        } ->
        CRProps ty

-- | Inner accessibility induction on @y@ for 'redKFromProps'.
redKY ::
    forall a b.
    CRProps a ->
    CRProps b ->
    foreach (x :: TTerm) ->
    RedSN a x ->
    (forall {x' :: TTerm}. FullTStep x x' -> RedSN a x' -> foreach (y1 :: TTerm) -> SNT y1 -> RedSN b y1 -> RedSN a (TApp (TApp TK x') y1)) ->
    foreach (y :: TTerm) ->
    SNT y ->
    RedSN b y ->
    RedSN a (TApp (TApp TK x) y)
redKY pa pb x rx ihX y (Acc prevY) ry =
    cr3
        pa
        (TApp (TApp TK x) y)
        NeutK
        ( \st -> case st of
            FTStepK -> rx
            FTStepAppL stL -> case stL of
                FTStepAppL stK -> case stK of {}
                FTStepAppR stX -> ihX stX (cr2 pa x rx stX) y (Acc prevY) ry
            FTStepAppR stY -> case fullStepTarget y stY of
                Reveal y' Refl -> redKY pa pb x rx ihX y' (prevY (MkFlip stY)) (cr2 pb y ry stY)
        )

-- | Outer accessibility induction on @x@ for 'redKFromProps'.
redKX ::
    forall a b.
    CRProps a ->
    CRProps b ->
    foreach (x :: TTerm) ->
    SNT x ->
    RedSN a x ->
    foreach (y :: TTerm) ->
    SNT y ->
    RedSN b y ->
    RedSN a (TApp (TApp TK x) y)
redKX pa pb x (Acc prevX) rx y snY ry =
    redKY
        pa
        pb
        x
        rx
        ( \stX rx' y1 snY1 ry1 -> case fullStepTarget x stX of
            Reveal x' Refl -> redKX pa pb x' (prevX (MkFlip stX)) rx' y1 snY1 ry1
        )
        y
        snY
        ry

-- | Reducibility of 'TK' derived solely from 'CRProps' at the component types @a@ and @b@.
redKFromProps ::
    forall a b.
    CRProps a ->
    CRProps b ->
    RedSN (TArr a (TArr b a)) TK
redKFromProps pa pb = \x rx y ry -> redKX pa pb x (cr1 pa x rx) rx y (cr1 pb y ry) ry

-- | CR3 induction on @SNT x@ for arrow types @TArr a b@.
cr3ArrStep ::
    forall a b.
    CRProps a ->
    CRProps b ->
    foreach (f :: TTerm) ->
    NeutralT f ->
    (forall {f' :: TTerm}. FullTStep f f' -> RedSN (TArr a b) f') ->
    foreach (x :: TTerm) ->
    SNT x ->
    RedSN a x ->
    RedSN b (TApp f x)
cr3ArrStep pa pb f nf allF x (Acc prevX) rx =
    cr3
        pb
        (TApp f x)
        (NeutApp nf)
        ( \st -> case neutralAppStepInv nf st of
            NAS_Left stF -> allF stF x rx
            NAS_Right stX -> case fullStepTarget x stX of
                Reveal x' Refl -> cr3ArrStep pa pb f nf allF x' (prevX (MkFlip stX)) (cr2 pa x rx stX)
        )

cr1Arr ::
    forall a b.
    CRProps a ->
    CRProps b ->
    foreach (f :: TTerm) ->
    (foreach (x :: TTerm) -> RedSN a x -> RedSN b (TApp f x)) ->
    SNT f
cr1Arr pa pb f rf = case crInhab pa of
    MkRedInhab u ru -> snAppL (cr1 pb (TApp f u) (rf u ru))

cr2Arr ::
    forall a b {f' :: TTerm}.
    CRProps b ->
    foreach (f :: TTerm) ->
    (foreach (x :: TTerm) -> RedSN a x -> RedSN b (TApp f x)) ->
    FullTStep f f' ->
    foreach (x :: TTerm) ->
    RedSN a x ->
    RedSN b (TApp f' x)
cr2Arr pb f rf st x rx = cr2 pb (TApp f x) (rf x rx) (FTStepAppL st)

cr3Arr ::
    forall a b.
    CRProps a ->
    CRProps b ->
    foreach (f :: TTerm) ->
    NeutralT f ->
    (forall {f' :: TTerm}. FullTStep f f' -> RedSN (TArr a b) f') ->
    foreach (x :: TTerm) ->
    RedSN a x ->
    RedSN b (TApp f x)
cr3Arr pa pb f nf allF x rx = cr3ArrStep pa pb f nf allF x (cr1 pa x rx) rx

-- | Arrow-type step of 'crProps' at an explicit @TArr a b@ signature so 'RedSN' reduces eagerly.
crPropsArr :: forall a b. CRProps a -> CRProps b -> CRProps (TArr a b)
crPropsArr pa pb =
    MkCRProps
        { cr1 = cr1Arr pa pb
        , cr2 = cr2Arr @a pb
        , cr3 = cr3Arr pa pb
        , crInhab = case crInhab pb of
            MkRedInhab v rv -> MkRedInhab (TApp TK v) (redKFromProps pb pa v rv)
        }

-- | Construct Girard's CR1, CR2, CR3, and canonical inhabitant for every System T type @ty@.
crProps :: foreach (ty :: TTy) -> CRProps ty
crProps TNat =
    MkCRProps
        { cr1 = \_ sn -> sn
        , cr2 = \_ -> snStep
        , cr3 = \_ _ allSteps -> Acc (\(MkFlip st) -> allSteps st)
        , crInhab = MkRedInhab TZ snZ
        }
crProps (TArr a b) = crPropsArr (crProps a) (crProps b)

-- | CR1: every reducible term is strongly normalizing under 'FullTStep'.
redToSN :: foreach (ty :: TTy) (t :: TTerm) -> RedSN ty t -> SNT t
redToSN ty t = cr1 (crProps ty) t

-- | CR2: reducibility is preserved forward along every 'FullTStep'.
redStep :: forall {t' :: TTerm}. foreach (ty :: TTy) (t :: TTerm) -> RedSN ty t -> FullTStep t t' -> RedSN ty t'
redStep ty t = cr2 (crProps ty) t

-- | CR3: a neutral term whose one-step reducts are all reducible is itself reducible.
cr3Neutral ::
    foreach (ty :: TTy) (t :: TTerm) ->
    NeutralT t ->
    (forall {t' :: TTerm}. FullTStep t t' -> RedSN ty t') ->
    RedSN ty t
cr3Neutral ty t = cr3 (crProps ty) t

--------------------------------------------------------------------------------
-- Section 4: Combinator reducibility (TSucc, TK, TS) and Urciuoli's TRec lemma
--------------------------------------------------------------------------------

-- | Reducibility of 'TSucc'.
redSucc :: RedSN (TArr TNat TNat) TSucc
redSucc = \_ -> snSucc

-- | Reducibility of 'TK'.
redK :: foreach (a :: TTy) (b :: TTy) -> RedSN (TArr a (TArr b a)) TK
redK a b = redKFromProps (crProps a) (crProps b)

-- | Inner accessibility induction on @z@ for 'redS'.
redSZ ::
    forall a b c.
    CRProps a ->
    CRProps c ->
    foreach (x :: TTerm) ->
    RedSN (TArr a (TArr b c)) x ->
    foreach (y :: TTerm) ->
    RedSN (TArr a b) y ->
    (forall {x' :: TTerm}. FullTStep x x' -> foreach (z1 :: TTerm) -> SNT z1 -> RedSN a z1 -> RedSN c (TApp (TApp (TApp TS x') y) z1)) ->
    (forall {y' :: TTerm}. FullTStep y y' -> foreach (z1 :: TTerm) -> SNT z1 -> RedSN a z1 -> RedSN c (TApp (TApp (TApp TS x) y') z1)) ->
    foreach (z :: TTerm) ->
    SNT z ->
    RedSN a z ->
    RedSN c (TApp (TApp (TApp TS x) y) z)
redSZ pa pc x rx y ry ihX ihY z (Acc prevZ) rz =
    cr3
        pc
        (TApp (TApp (TApp TS x) y) z)
        NeutS
        ( \st -> case st of
            FTStepS -> rx z rz (TApp y z) (ry z rz)
            FTStepAppL st1 -> case st1 of
                FTStepAppL st2 -> case st2 of
                    FTStepAppL stS -> case stS of {}
                    FTStepAppR stX -> ihX stX z (Acc prevZ) rz
                FTStepAppR stY -> ihY stY z (Acc prevZ) rz
            FTStepAppR stZ -> case fullStepTarget z stZ of
                Reveal z' Refl -> redSZ @a @b @c pa pc x rx y ry ihX ihY z' (prevZ (MkFlip stZ)) (cr2 pa z rz stZ)
        )

-- | Middle accessibility induction on @y@ for 'redS'.
redSY ::
    forall a b c.
    CRProps a ->
    CRProps (TArr a b) ->
    CRProps c ->
    foreach (x :: TTerm) ->
    RedSN (TArr a (TArr b c)) x ->
    ( forall {x' :: TTerm}.
      FullTStep x x' ->
      foreach (y1 :: TTerm) ->
      SNT y1 ->
      RedSN (TArr a b) y1 ->
      foreach (z1 :: TTerm) ->
      SNT z1 ->
      RedSN a z1 ->
      RedSN c (TApp (TApp (TApp TS x') y1) z1)
    ) ->
    foreach (y :: TTerm) ->
    SNT y ->
    RedSN (TArr a b) y ->
    foreach (z :: TTerm) ->
    SNT z ->
    RedSN a z ->
    RedSN c (TApp (TApp (TApp TS x) y) z)
redSY pa py pc x rx ihX y (Acc prevY) ry z snZ0 rz =
    redSZ @a @b @c
        pa
        pc
        x
        rx
        y
        ry
        (\stX z1 snZ1 rz1 -> ihX stX y (Acc prevY) ry z1 snZ1 rz1)
        ( \stY z1 snZ1 rz1 -> case fullStepTarget y stY of
            Reveal y' Refl -> redSY pa py pc x rx ihX y' (prevY (MkFlip stY)) (cr2 py y ry stY) z1 snZ1 rz1
        )
        z
        snZ0
        rz

-- | Outer accessibility induction on @x@ for 'redS'.
redSX ::
    forall a b c.
    CRProps a ->
    CRProps (TArr a b) ->
    CRProps (TArr a (TArr b c)) ->
    CRProps c ->
    foreach (x :: TTerm) ->
    SNT x ->
    RedSN (TArr a (TArr b c)) x ->
    foreach (y :: TTerm) ->
    SNT y ->
    RedSN (TArr a b) y ->
    foreach (z :: TTerm) ->
    SNT z ->
    RedSN a z ->
    RedSN c (TApp (TApp (TApp TS x) y) z)
redSX pa py px pc x (Acc prevX) rx y snY ry z snZ0 rz =
    redSY
        pa
        py
        pc
        x
        rx
        ( \stX y1 snY1 ry1 z1 snZ1 rz1 -> case fullStepTarget x stX of
            Reveal x' Refl -> redSX pa py px pc x' (prevX (MkFlip stX)) (cr2 px x rx stX) y1 snY1 ry1 z1 snZ1 rz1
        )
        y
        snY
        ry
        z
        snZ0
        rz

-- | Reducibility of 'TS'.
redS ::
    foreach (a :: TTy) (b :: TTy) (c :: TTy) ->
    RedSN (TArr (TArr a (TArr b c)) (TArr (TArr a b) (TArr a c))) TS
redS a b c =
    let pa = crProps a
        py = crProps (TArr a b)
        px = crProps (TArr a (TArr b c))
        pc = crProps c
     in \x rx y ry z rz ->
            redSX pa py px pc x (cr1 px x rx) rx y (cr1 py y ry) ry z (cr1 pa z rz) rz

{- | Combined relation for Urciuoli's (2023) constructive System T recursor
proof: either a full one-step reduction ('SOU_Step') or syntactic peeling of a
leading 'TSucc' constructor ('SOU_UnSucc').
-}
type StepOrUnSucc :: TTerm -> TTerm -> Type
data StepOrUnSucc m n where
    SOU_Step :: FullTStep n m -> StepOrUnSucc m n
    SOU_UnSucc :: StepOrUnSucc m (TApp TSucc m)

{- | Build @Acc StepOrUnSucc n@ given @Acc StepOrUnSucc n'@ for every one-step
reduct @n'@ of @n@. Structurally recursive on @n :: TTerm@ (only peeling
'TApp TSucc m' to its strict subterm @m@).
-}
accSOUFromSteps ::
    foreach (n :: TTerm) ->
    (forall {n' :: TTerm}. FullTStep n n' -> Acc StepOrUnSucc n') ->
    Acc StepOrUnSucc n
accSOUFromSteps TS ihStep = Acc (\step -> case step of SOU_Step st -> ihStep st)
accSOUFromSteps TK ihStep = Acc (\step -> case step of SOU_Step st -> ihStep st)
accSOUFromSteps TZ ihStep = Acc (\step -> case step of SOU_Step st -> ihStep st)
accSOUFromSteps TSucc ihStep = Acc (\step -> case step of SOU_Step st -> ihStep st)
accSOUFromSteps TRec ihStep = Acc (\step -> case step of SOU_Step st -> ihStep st)
accSOUFromSteps (TApp f m) ihStep = case f of
    TSucc ->
        Acc
            ( \step -> case step of
                SOU_Step st -> ihStep st
                SOU_UnSucc ->
                    accSOUFromSteps
                        m
                        (\stM -> case ihStep (FTStepAppR stM) of Acc g -> g SOU_UnSucc)
            )
    TS -> Acc (\step -> case step of SOU_Step st -> ihStep st)
    TK -> Acc (\step -> case step of SOU_Step st -> ihStep st)
    TZ -> Acc (\step -> case step of SOU_Step st -> ihStep st)
    TRec -> Acc (\step -> case step of SOU_Step st -> ihStep st)
    TApp _ _ -> Acc (\step -> case step of SOU_Step st -> ihStep st)

-- | Every strongly normalizing term is accessible under 'StepOrUnSucc'.
snToAccSOU :: foreach (n :: TTerm) -> SNT n -> Acc StepOrUnSucc n
snToAccSOU n (Acc prev) =
    accSOUFromSteps
        n
        (\st -> case fullStepTarget n st of Reveal n' Refl -> snToAccSOU n' (prev (MkFlip st)))

-- | Project 'StepOrUnSucc' accessibility back to 'SNT'.
accSOUToSN :: Acc StepOrUnSucc n -> SNT n
accSOUToSN (Acc prev) = Acc (\(MkFlip st) -> accSOUToSN (prev (SOU_Step st)))

-- | Recover the retained predecessor term when @t ~ TApp TSucc m@.
unSuccTerm :: forall {m :: TTerm}. foreach (t :: TTerm) -> t :~: TApp TSucc m -> Is m
unSuccTerm (TApp f m) eq = case f of
    TSucc -> case eq of Refl -> Is m
    TS -> case eq of {}
    TK -> case eq of {}
    TZ -> case eq of {}
    TRec -> case eq of {}
    TApp _ _ -> case eq of {}
unSuccTerm TS eq = case eq of {}
unSuccTerm TK eq = case eq of {}
unSuccTerm TZ eq = case eq of {}
unSuccTerm TSucc eq = case eq of {}
unSuccTerm TRec eq = case eq of {}

-- | Inner accessibility induction on @s@ for 'redRec'.
redRecS ::
    forall a.
    CRProps a ->
    CRProps (TArr TNat (TArr a a)) ->
    foreach (n :: TTerm) ->
    ( forall {n' :: TTerm}.
      FullTStep n n' ->
      foreach (z1 :: TTerm) ->
      RedSN a z1 ->
      foreach (s1 :: TTerm) ->
      RedSN (TArr TNat (TArr a a)) s1 ->
      RedSN a (TApp (TApp (TApp TRec z1) s1) n')
    ) ->
    (foreach (m :: TTerm) -> n :~: TApp TSucc m -> SNT m) ->
    ( foreach (m :: TTerm) ->
      n :~: TApp TSucc m ->
      foreach (z1 :: TTerm) ->
      RedSN a z1 ->
      foreach (s1 :: TTerm) ->
      RedSN (TArr TNat (TArr a a)) s1 ->
      RedSN a (TApp (TApp (TApp TRec z1) s1) m)
    ) ->
    foreach (z :: TTerm) ->
    RedSN a z ->
    ( forall {z' :: TTerm}.
      FullTStep z z' ->
      foreach (s1 :: TTerm) ->
      SNT s1 ->
      RedSN (TArr TNat (TArr a a)) s1 ->
      RedSN a (TApp (TApp (TApp TRec z') s1) n)
    ) ->
    foreach (s :: TTerm) ->
    SNT s ->
    RedSN (TArr TNat (TArr a a)) s ->
    RedSN a (TApp (TApp (TApp TRec z) s) n)
redRecS pa ps n ihN snPred ihPred z rz ihZ s (Acc prevS) rs =
    cr3
        pa
        (TApp (TApp (TApp TRec z) s) n)
        NeutRec
        ( \st -> case st of
            FTStepRecZ -> rz
            FTStepRecS -> case unSuccTerm n Refl of
                Is m ->
                    let recSub = ihPred m Refl z rz s rs
                     in rs m (snPred m Refl) (TApp (TApp (TApp TRec z) s) m) recSub
            FTStepAppL st1 -> case st1 of
                FTStepAppL st2 -> case st2 of
                    FTStepAppL stR -> case stR of {}
                    FTStepAppR stZ -> ihZ stZ s (Acc prevS) rs
                FTStepAppR stS -> case fullStepTarget s stS of
                    Reveal s' Refl ->
                        redRecS pa ps n ihN snPred ihPred z rz ihZ s' (prevS (MkFlip stS)) (cr2 ps s rs stS)
            FTStepAppR stN -> ihN stN z rz s rs
        )

-- | Middle accessibility induction on @z@ for 'redRec'.
redRecZ ::
    forall a.
    CRProps a ->
    CRProps (TArr TNat (TArr a a)) ->
    foreach (n :: TTerm) ->
    ( forall {n' :: TTerm}.
      FullTStep n n' ->
      foreach (z1 :: TTerm) ->
      RedSN a z1 ->
      foreach (s1 :: TTerm) ->
      RedSN (TArr TNat (TArr a a)) s1 ->
      RedSN a (TApp (TApp (TApp TRec z1) s1) n')
    ) ->
    (foreach (m :: TTerm) -> n :~: TApp TSucc m -> SNT m) ->
    ( foreach (m :: TTerm) ->
      n :~: TApp TSucc m ->
      foreach (z1 :: TTerm) ->
      RedSN a z1 ->
      foreach (s1 :: TTerm) ->
      RedSN (TArr TNat (TArr a a)) s1 ->
      RedSN a (TApp (TApp (TApp TRec z1) s1) m)
    ) ->
    foreach (z :: TTerm) ->
    SNT z ->
    RedSN a z ->
    foreach (s :: TTerm) ->
    SNT s ->
    RedSN (TArr TNat (TArr a a)) s ->
    RedSN a (TApp (TApp (TApp TRec z) s) n)
redRecZ pa ps n ihN snPred ihPred z (Acc prevZ) rz s snS rs =
    redRecS
        pa
        ps
        n
        ihN
        snPred
        ihPred
        z
        rz
        ( \stZ s1 snS1 rs1 -> case fullStepTarget z stZ of
            Reveal z' Refl ->
                redRecZ pa ps n ihN snPred ihPred z' (prevZ (MkFlip stZ)) (cr2 pa z rz stZ) s1 snS1 rs1
        )
        s
        snS
        rs

-- | Outer accessibility induction on @Acc StepOrUnSucc n@ for 'redRec' (Urciuoli 2023).
redRecN ::
    forall a.
    CRProps a ->
    CRProps (TArr TNat (TArr a a)) ->
    foreach (n :: TTerm) ->
    Acc StepOrUnSucc n ->
    foreach (z :: TTerm) ->
    RedSN a z ->
    foreach (s :: TTerm) ->
    RedSN (TArr TNat (TArr a a)) s ->
    RedSN a (TApp (TApp (TApp TRec z) s) n)
redRecN pa ps n (Acc prevN) z rz s rs =
    redRecZ
        pa
        ps
        n
        ( \stN z1 rz1 s1 rs1 -> case fullStepTarget n stN of
            Reveal n' Refl -> redRecN pa ps n' (prevN (SOU_Step stN)) z1 rz1 s1 rs1
        )
        (\_ Refl -> accSOUToSN (prevN SOU_UnSucc))
        (\m Refl z1 rz1 s1 rs1 -> redRecN pa ps m (prevN SOU_UnSucc) z1 rz1 s1 rs1)
        z
        (cr1 pa z rz)
        rz
        s
        (cr1 ps s rs)
        rs

-- | Reducibility of 'TRec' for every System T result type @a@.
redRec ::
    foreach (a :: TTy) ->
    RedSN (TArr a (TArr (TArr TNat (TArr a a)) (TArr TNat a))) TRec
redRec a =
    let pa = crProps a
        ps = crProps (TArr TNat (TArr a a))
     in \z rz s rs n snN -> redRecN pa ps n (snToAccSOU n snN) z rz s rs

--------------------------------------------------------------------------------
-- Section 5: Closed strong normalization theorem
--------------------------------------------------------------------------------

-- | Fundamental reducibility theorem for closed System T combinators.
sysTRed :: foreach (t :: TTerm) (ty :: TTy) -> HasSysT t ty -> RedSN ty t
sysTRed TS _ (HTS (Is a) (Is b) (Is c)) = redS a b c
sysTRed TK _ (HTK (Is a) (Is b)) = redK a b
sysTRed TZ _ HTZ = snZ
sysTRed TSucc _ HTSucc = redSucc
sysTRed TRec _ (HTRec (Is a)) = redRec a
sysTRed (TApp f e) b (HTApp (Is a) hf he) =
    sysTRed f (TArr a b) hf e (sysTRed e a he)

-- | Strong normalization for all closed well-typed Gödel System T terms under 'FullTStep'.
sysTStronglyNormalizes :: foreach (t :: TTerm) (ty :: TTy) -> HasSysT t ty -> SNT t
sysTStronglyNormalizes t ty h = redToSN ty t (sysTRed t ty h)

--------------------------------------------------------------------------------
-- Section 6: Open combinator strong normalization via simultaneous substitution
--------------------------------------------------------------------------------

-- | Full non-deterministic one-step reduction for open System T combinators ('TOpen').
type FullTOpenStep :: TOpen -> TOpen -> Type
data FullTOpenStep a b where
    FTOStepS :: FullTOpenStep (TOApp (TOApp (TOApp TOS x) y) z) (TOApp (TOApp x z) (TOApp y z))
    FTOStepK :: FullTOpenStep (TOApp (TOApp TOK x) y) x
    FTOStepRecZ :: FullTOpenStep (TOApp (TOApp (TOApp TORec z) s) TOZ) z
    FTOStepRecS ::
        FullTOpenStep
            (TOApp (TOApp (TOApp TORec z) s) (TOApp TOSucc m))
            (TOApp (TOApp s m) (TOApp (TOApp (TOApp TORec z) s) m))
    FTOStepAppL :: FullTOpenStep f f' -> FullTOpenStep (TOApp f a) (TOApp f' a)
    FTOStepAppR :: FullTOpenStep a a' -> FullTOpenStep (TOApp f a) (TOApp f a')

-- | Strong normalization under full non-deterministic reduction on open System T terms.
type SNTOpen o = Acc (Flip FullTOpenStep) o

-- | Environment of reducible closing substitutions matching context @g@.
type EnvRedSN :: List TTy -> List TTerm -> Type
data EnvRedSN g us where
    EnvRedSNNil :: EnvRedSN [] []
    EnvRedSNCons :: RedSN a u -> EnvRedSN g us -> EnvRedSN (a : g) (u : us)

-- | Existential closing substitution of reducible canonical inhabitants for context @g@.
type SomeEnvRedSN :: List TTy -> Type
data SomeEnvRedSN g where
    MkSomeEnvRedSN :: foreach (us :: List TTerm) -> EnvRedSN g us -> SomeEnvRedSN g

-- | Look up a reducible closing term at de Bruijn index @x@.
lookupEnvRedSN ::
    foreach (us :: List TTerm) (x :: Nat) (ty :: TTy) ->
    Lookup g x ty ->
    EnvRedSN g us ->
    RedSN ty (nthTTerm x us)
lookupEnvRedSN (_ : _) Zero _ LHere (EnvRedSNCons r _) = r
lookupEnvRedSN (_ : us) (Succ x) ty (LThere l) (EnvRedSNCons _ rest) =
    lookupEnvRedSN us x ty l rest
lookupEnvRedSN [] _ _ l EnvRedSNNil = case l of {}

-- | Build a canonical reducible closing substitution for any System T typing context @g@.
mkCanonEnv :: foreach (g :: List TTy) -> SomeEnvRedSN g
mkCanonEnv [] = MkSomeEnvRedSN [] EnvRedSNNil
mkCanonEnv (a : g) = case crInhab (crProps a) of
    MkRedInhab u ru -> case mkCanonEnv g of
        MkSomeEnvRedSN us env -> MkSomeEnvRedSN (u : us) (EnvRedSNCons ru env)

-- | Fundamental reducibility theorem for open System T terms under simultaneous substitution.
fundRedSNOpen ::
    foreach (g :: List TTy) (o :: TOpen) (ty :: TTy) (us :: List TTerm) ->
    HasTOpen g o ty ->
    EnvRedSN g us ->
    RedSN ty (substTO us o)
fundRedSNOpen _ (TOVar x) ty us (HTOVar _ l) env = lookupEnvRedSN us x ty l env
fundRedSNOpen _ TOS _ _ (HTOS (Is a) (Is b) (Is c)) _ = redS a b c
fundRedSNOpen _ TOK _ _ (HTOK (Is a) (Is b)) _ = redK a b
fundRedSNOpen _ TOZ _ _ HTOZ _ = snZ
fundRedSNOpen _ TOSucc _ _ HTOSucc _ = redSucc
fundRedSNOpen _ TORec _ _ (HTORec (Is a)) _ = redRec a
fundRedSNOpen g (TOApp f e) b us (HTOApp (Is a) _ hf he) env =
    fundRedSNOpen g f (TArr a b) us hf env (substTO us e) (fundRedSNOpen g e a us he env)

-- | Simultaneous substitution preserves every full one-step reduction on 'TOpen'.
substTOFullStep ::
    foreach (us :: List TTerm) ->
    FullTOpenStep o1 o2 ->
    FullTStep (substTO us o1) (substTO us o2)
substTOFullStep _ FTOStepS = FTStepS
substTOFullStep _ FTOStepK = FTStepK
substTOFullStep _ FTOStepRecZ = FTStepRecZ
substTOFullStep _ FTOStepRecS = FTStepRecS
substTOFullStep us (FTOStepAppL st) = FTStepAppL (substTOFullStep us st)
substTOFullStep us (FTOStepAppR st) = FTStepAppR (substTOFullStep us st)

-- | Pull back 'SNT' along simultaneous substitution 'substTO' to obtain 'SNTOpen'.
snPullbackSubstTO ::
    forall o.
    foreach (us :: List TTerm) ->
    SNT (substTO us o) ->
    SNTOpen o
snPullbackSubstTO us (Acc prev) =
    Acc (\(MkFlip st) -> snPullbackSubstTO us (prev (MkFlip (substTOFullStep us st))))

-- | Strong normalization for all open well-typed Gödel System T combinator terms under 'FullTOpenStep'.
openSysTStronglyNormalizes ::
    foreach (g :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen g o ty ->
    SNTOpen o
openSysTStronglyNormalizes g o ty h = case mkCanonEnv g of
    MkSomeEnvRedSN us env ->
        snPullbackSubstTO us (redToSN ty (substTO us o) (fundRedSNOpen g o ty us h env))
