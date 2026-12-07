{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Hindley-Meredith Condensed Detachment (Rule D) and total Robinson
unification for implicational formulas ("DHCore.Dep.Hilbert.Syntax").

Proves:

  * Substitution algebra ('applyFSNil', 'applyCompFSubst', 'applyNoOccurs').
  * Unification soundness ('unifyFormSound', 'unifyMGUSound').
  * Idempotent MGU principality ('unifyFormMGU', 'unifyMGUPrincipal'): every
    unifier @s'@ of @(a, b)@ satisfies @s' (mgu f) == s' f@ for every formula @f@.
  * Occurs-check impossibility ('occursNotUnifiable') and variable-elimination
    completeness ('unifyFormComplete', 'unifyMGUComplete'): every unifiable
    pair @(a, b)@ succeeds under 'unifyMGU'.
  * Condensed Detachment soundness ('condensedDetachSound') and completeness /
    principality ('condensedDetachPrincipal') across all four Hilbert tiers
    (@BCI@, @BCK@, @BCIW@, @SK@), following Hindley & Meredith (1990, JSL 55(1):90-105).

See Note [Idempotent MGU principality and variable-elimination completeness].
-}
module DHCore.Dep.Hilbert.Detachment (
    -- * Equality and substitution algebra
    eqNatTrue,
    eqNatFalseNeq,
    eqFormSound,
    eqFormRefl,
    applyFSNil,
    lookupCompFSubst,
    applyCompFSubst,
    applyNoOccurs,
    occursShiftAbove,
    applyCombLeft,
    applyCombRight,

    -- * Unification soundness, idempotent MGU principality, and completeness
    unifyFormSound,
    unifyMGUSound,
    unifyFormMGU,
    unifyMGUPrincipal,
    occursNotUnifiable,
    UnifyResult (..),
    unifyFormComplete,
    unifyMGUComplete,

    -- * Hindley-Meredith Condensed Detachment (Rule D)
    hilbertApp,
    condensedDetachSound,
    DetachResult (..),
    condensedDetachPrincipal,
) where

import DHCore.Dep.Hilbert.Bracket (
    Hilbert (..),
    HilbertBCI (..),
    HilbertBCIW (..),
    HilbertBCK (..),
    HilbertSK (..),
    SplitLin (..),
    SplitRel (..),
    shiftHilbert,
    substHilbert,
 )
import DHCore.Dep.Hilbert.Syntax (
    FSubst (..),
    Form (..),
    HTerm (..),
    Mismatch (..),
    Tier (..),
    addAtom (..),
    andBool (..),
    appendFSubst (..),
    applyFSubst (..),
    bindBelow (..),
    bindShifted (..),
    collectAtoms (..),
    combSubst (..),
    compFSubst (..),
    condensedDetach (..),
    detachApply (..),
    eqForm (..),
    findMismatch (..),
    lenNats (..),
    lookupFSubst (..),
    mapFSubst (..),
    maxAtomForm (..),
    memNat (..),
    mismatchArr (..),
    mismatchAtoms (..),
    mismatchVarArr (..),
    occursForm (..),
    orBool (..),
    shiftForm (..),
    sizeForm (..),
    unifyCompose (..),
    unifyForm (..),
    unifyMGU (..),
    unifyStep (..),
 )
import DHCore.Dep.Sig (Is (..))
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), eqNat (..), maxNat (..), plus (..))
import Data.Nat.Dependent.Properties (eqNatRefl, invLESucc, leRefl, leSuccR, leTrans)
import Data.Type.Equality (sym, trans, (:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), cong)
import Data.Void (Void, absurd)
import GHC.List (List)

{- Note [Idempotent MGU principality and variable-elimination completeness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Robinson disagreement-set unification (Robinson 1965, JACM 12(1):23-41) splits
into two single-argument structurally total functions: 'findMismatch' recurses
on the left formula to locate the leftmost disagreement, and 'unifyForm'
recurses strictly on @fuel :: Nat@, applying one single-binding substitution
@FSCons x t FSNil@ per step.

Every substitution returned by 'unifyForm' is idempotent: whenever
@unifyForm fuel a b == Just mgu@ and @s'@ is any unifier of @(a, b)@, @s'@
itself factors through @mgu@ via @applyFSubst s' (applyFSubst mgu f) ==
applyFSubst s' f@ for every formula @f@.

Completeness ('unifyMGUComplete') uses 'findMismatchBind' and finite subset
cardinality ('subListStrictLT' on deduplicated atom lists): every 'MMBind'
binding @x := t@ eliminates @x@ from both formulas ('singleElimHead') without
introducing fresh atoms ('singleSubAtoms'), so the distinct-atom count drops
strictly by at least one at each step. Thus @fuel = lenNats (collectAtoms a
(collectAtoms b []))@ never runs out on any unifiable pair.
-}

reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

--------------------------------------------------------------------------------
-- Part 1: Natural-number, boolean, and formula equality helpers
--------------------------------------------------------------------------------

-- | @eqNat x y == True@ implies @x == y@.
eqNatTrue :: foreach (x :: Nat) (y :: Nat) -> eqNat x y :~: True -> x :~: y
eqNatTrue Zero Zero Refl = Refl
eqNatTrue (Succ x) (Succ y) eq = cong Succ (eqNatTrue x y eq)

-- | @eqNat x y == False@ refutes @x == y@.
eqNatFalseNeq :: foreach (x :: Nat) (y :: Nat) -> eqNat x y :~: False -> x :~: y -> Void
eqNatFalseNeq x _ eqF Refl = case trans (sym (eqNatRefl x)) eqF of {}

-- | 'eqForm' is sound with respect to propositional equality.
eqFormSound :: foreach (a :: Form) (b :: Form) -> eqForm a b :~: True -> a :~: b
eqFormSound (FAtom x) (FAtom y) eq = cong FAtom (eqNatTrue x y eq)
eqFormSound (FAtom _) (FArr _ _) eq = case eq of {}
eqFormSound (FArr _ _) (FAtom _) eq = case eq of {}
eqFormSound (FArr a1 a2) (FArr b1 b2) eq = case reveal (eqForm a1 b1) of
    Reveal True eq1 -> case eqFormSound a1 b1 eq1 of
        Refl -> case eq1 of
            Refl -> case eqFormSound a2 b2 eq of
                Refl -> Refl
    Reveal False eq1 -> case eq1 of
        Refl -> case eq of {}

-- | 'eqForm' is reflexive on every formula.
eqFormRefl :: foreach (a :: Form) -> eqForm a a :~: True
eqFormRefl (FAtom x) = eqNatRefl x
eqFormRefl (FArr a1 a2) = case eqFormRefl a1 of
    Refl -> eqFormRefl a2

--------------------------------------------------------------------------------
-- Part 2: Simultaneous substitution algebra
--------------------------------------------------------------------------------

-- | Applying the empty substitution 'FSNil' is the identity on formulas.
applyFSNil :: foreach (f :: Form) -> applyFSubst FSNil f :~: f
applyFSNil (FAtom _) = Refl
applyFSNil (FArr a b) = case applyFSNil a of
    Refl -> case applyFSNil b of
        Refl -> Refl

-- | Lookup in a composed substitution applies @s1@ then @s2@.
lookupCompFSubst ::
    foreach (s2 :: FSubst) (s1 :: FSubst) (x :: Nat) ->
    lookupFSubst (compFSubst s2 s1) x :~: applyFSubst s2 (lookupFSubst s1 x)
lookupCompFSubst _ FSNil _ = Refl
lookupCompFSubst s2 (FSCons y t rest) x = case reveal (eqNat y x) of
    Reveal True eq -> case eq of Refl -> Refl
    Reveal False eq -> case eq of Refl -> lookupCompFSubst s2 rest x

-- | Formula substitution respects 'compFSubst'.
applyCompFSubst ::
    foreach (s2 :: FSubst) (s1 :: FSubst) (f :: Form) ->
    applyFSubst (compFSubst s2 s1) f :~: applyFSubst s2 (applyFSubst s1 f)
applyCompFSubst s2 s1 (FAtom x) = lookupCompFSubst s2 s1 x
applyCompFSubst s2 s1 (FArr a b) =
    case applyCompFSubst s2 s1 a of
        Refl -> case applyCompFSubst s2 s1 b of
            Refl -> Refl

-- | Substituting for an atom that does not occur in @f@ leaves @f@ unchanged.
applyNoOccurs ::
    foreach (x :: Nat) (t :: Form) (f :: Form) ->
    occursForm x f :~: False ->
    applyFSubst (FSCons x t FSNil) f :~: f
applyNoOccurs _ _ (FAtom _) eq = case eq of Refl -> Refl
applyNoOccurs x t (FArr a b) eq = case reveal (occursForm x a) of
    Reveal True eqA -> case eqA of Refl -> case eq of {}
    Reveal False eqA -> case eqA of
        Refl -> case applyNoOccurs x t a eqA of
            Refl -> case applyNoOccurs x t b eq of
                Refl -> Refl

--------------------------------------------------------------------------------
-- Part 3: Occurs-check impossibility and leftmost disagreement properties
--------------------------------------------------------------------------------

ltIrrefl :: foreach (n :: Nat) -> LTNat n n -> Void
ltIrrefl (Succ n) (LESucc lt) = ltIrrefl n lt

lePlusL :: foreach (m :: Nat) (n :: Nat) -> LE m (plus m n)
lePlusL Zero _ = LEZero
lePlusL (Succ m) n = LESucc (lePlusL m n)

lePlusR :: foreach (m :: Nat) (n :: Nat) -> LE n (plus m n)
lePlusR Zero n = leRefl n
lePlusR (Succ m) n = leSuccR (lePlusR m n)

occursArrL :: foreach (z :: Nat) (a1 :: Form) (a2 :: Form) -> occursForm z a1 :~: True -> occursForm z (FArr a1 a2) :~: True
occursArrL _ _ _ eq = case eq of Refl -> Refl

occursArrR :: foreach (z :: Nat) (a1 :: Form) (a2 :: Form) -> occursForm z a2 :~: True -> occursForm z (FArr a1 a2) :~: True
occursArrR z a1 _ eq = case reveal (occursForm z a1) of
    Reveal True eq1 -> case eq1 of Refl -> Refl
    Reveal False eq1 -> case eq1 of Refl -> eq

-- | If @x@ occurs in @f@, then @sizeForm (s(x)) <= sizeForm (s(f))@.
occursSizeLE ::
    foreach (s :: FSubst) (x :: Nat) (f :: Form) ->
    occursForm x f :~: True ->
    LE (sizeForm (applyFSubst s (FAtom x))) (sizeForm (applyFSubst s f))
occursSizeLE s x (FAtom y) eq = case eqNatTrue x y eq of
    Refl -> leRefl (sizeForm (lookupFSubst s x))
occursSizeLE s x (FArr a b) eq = case reveal (occursForm x a) of
    Reveal True eqA ->
        leSuccR (leTrans (occursSizeLE s x a eqA) (lePlusL (sizeForm (applyFSubst s a)) (sizeForm (applyFSubst s b))))
    Reveal False eqA -> case eqA of
        Refl ->
            leSuccR (leTrans (occursSizeLE s x b eq) (lePlusR (sizeForm (applyFSubst s a)) (sizeForm (applyFSubst s b))))

-- | Occurs-check impossibility: no substitution can unify @x@ with a compound arrow containing @x@.
occursNotUnifiable ::
    foreach (s :: FSubst) (x :: Nat) (b1 :: Form) (b2 :: Form) ->
    occursForm x (FArr b1 b2) :~: True ->
    applyFSubst s (FAtom x) :~: applyFSubst s (FArr b1 b2) ->
    Void
occursNotUnifiable s x b1 b2 eqOcc eqU =
    let lt :: LTNat (sizeForm (applyFSubst s (FAtom x))) (sizeForm (applyFSubst s (FArr b1 b2)))
        lt = case reveal (occursForm x b1) of
            Reveal True eq1 ->
                LESucc (leTrans (occursSizeLE s x b1 eq1) (lePlusL (sizeForm (applyFSubst s b1)) (sizeForm (applyFSubst s b2))))
            Reveal False eq1 -> case eq1 of
                Refl ->
                    LESucc (leTrans (occursSizeLE s x b2 eqOcc) (lePlusR (sizeForm (applyFSubst s b1)) (sizeForm (applyFSubst s b2))))
     in case cong sizeForm eqU of
            Refl -> ltIrrefl (sizeForm (applyFSubst s (FAtom x))) lt

-- | Zero mismatches implies syntactic equality of formulas.
findMismatchMatch ::
    foreach (a :: Form) (b :: Form) ->
    findMismatch a b :~: MMatch ->
    a :~: b
findMismatchMatch (FAtom x) (FAtom y) eq = case reveal (eqNat x y) of
    Reveal True eqXY -> cong FAtom (eqNatTrue x y eqXY)
    Reveal False eqXY -> case eqXY of Refl -> case eq of {}
findMismatchMatch (FAtom x) (FArr b1 b2) eq = case reveal (occursForm x (FArr b1 b2)) of
    Reveal True eqOcc -> case eqOcc of Refl -> case eq of {}
    Reveal False eqOcc -> case eqOcc of Refl -> case eq of {}
findMismatchMatch (FArr a1 a2) (FAtom y) eq = case reveal (occursForm y (FArr a1 a2)) of
    Reveal True eqOcc -> case eqOcc of Refl -> case eq of {}
    Reveal False eqOcc -> case eqOcc of Refl -> case eq of {}
findMismatchMatch (FArr a1 a2) (FArr b1 b2) eq = case reveal (findMismatch a1 b1) of
    Reveal MMatch eq1 -> case eq1 of
        Refl -> case findMismatchMatch a1 b1 eq1 of
            Refl -> case findMismatchMatch a2 b2 eq of
                Refl -> Refl
    Reveal MMFail eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (MMBind _ _) eq1 -> case eq1 of Refl -> case eq of {}

-- | Structural properties of a leftmost disagreement binding @MMBind x t@.
type MismatchBindProps :: Form -> Form -> Nat -> Form -> Type
data MismatchBindProps a b x t where
    MkMismatchBindProps ::
        occursForm x t :~: False ->
        Either (occursForm x a :~: True) (occursForm x b :~: True) ->
        (foreach (z :: Nat) -> occursForm z t :~: True -> Either (occursForm z a :~: True) (occursForm z b :~: True)) ->
        (foreach (s' :: FSubst) -> applyFSubst s' a :~: applyFSubst s' b -> lookupFSubst s' x :~: applyFSubst s' t) ->
        MismatchBindProps a b x t

findMismatchBind ::
    foreach (a :: Form) (b :: Form) (x :: Nat) (t :: Form) ->
    findMismatch a b :~: MMBind x t ->
    MismatchBindProps a b x t
findMismatchBind (FAtom u) (FAtom v) _ _ eq = case reveal (eqNat u v) of
    Reveal True eqUV -> case eqUV of Refl -> case eq of {}
    Reveal False eqUV -> case eqUV of
        Refl -> case eq of
            Refl ->
                MkMismatchBindProps
                    eqUV
                    (Left (eqNatRefl u))
                    (\_ oz -> Right oz)
                    (\_ eqS -> eqS)
findMismatchBind (FAtom u) (FArr b1 b2) _ _ eq = case reveal (occursForm u (FArr b1 b2)) of
    Reveal True eqOcc -> case eqOcc of Refl -> case eq of {}
    Reveal False eqOcc -> case eqOcc of
        Refl -> case eq of
            Refl ->
                MkMismatchBindProps
                    eqOcc
                    (Left (eqNatRefl u))
                    (\_ oz -> Right oz)
                    (\_ eqS -> eqS)
findMismatchBind (FArr a1 a2) (FAtom v) _ _ eq = case reveal (occursForm v (FArr a1 a2)) of
    Reveal True eqOcc -> case eqOcc of Refl -> case eq of {}
    Reveal False eqOcc -> case eqOcc of
        Refl -> case eq of
            Refl ->
                MkMismatchBindProps
                    eqOcc
                    (Right (eqNatRefl v))
                    (\_ oz -> Left oz)
                    (\_ eqS -> sym eqS)
findMismatchBind (FArr a1 a2) (FArr b1 b2) x t eq = case reveal (findMismatch a1 b1) of
    Reveal MMatch eq1 -> case eq1 of
        Refl -> case findMismatchBind a2 b2 x t eq of
            MkMismatchBindProps noOcc occX subT unif2 ->
                MkMismatchBindProps
                    noOcc
                    ( case occX of
                        Left oa2 -> Left (occursArrR x a1 a2 oa2)
                        Right ob2 -> Right (occursArrR x b1 b2 ob2)
                    )
                    ( \z oz -> case subT z oz of
                        Left oa2 -> Left (occursArrR z a1 a2 oa2)
                        Right ob2 -> Right (occursArrR z b1 b2 ob2)
                    )
                    (\s' eqS -> case eqS of Refl -> unif2 s' Refl)
    Reveal MMFail eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (MMBind _ _) eq1 -> case eq1 of
        Refl -> case eq of
            Refl -> case findMismatchBind a1 b1 x t eq1 of
                MkMismatchBindProps noOcc occX subT unif1 ->
                    MkMismatchBindProps
                        noOcc
                        ( case occX of
                            Left oa1 -> Left (occursArrL x a1 a2 oa1)
                            Right ob1 -> Right (occursArrL x b1 b2 ob1)
                        )
                        ( \z oz -> case subT z oz of
                            Left oa1 -> Left (occursArrL z a1 a2 oa1)
                            Right ob1 -> Right (occursArrL z b1 b2 ob1)
                        )
                        (\s' eqS -> case eqS of Refl -> unif1 s' Refl)

-- | A unifiable pair never fails the occurs check in 'findMismatch'.
findMismatchNotFail ::
    foreach (a :: Form) (b :: Form) (s' :: FSubst) ->
    applyFSubst s' a :~: applyFSubst s' b ->
    findMismatch a b :~: MMFail ->
    Void
findMismatchNotFail (FAtom x) (FAtom y) _ _ eq = case reveal (eqNat x y) of
    Reveal True eqXY -> case eqXY of Refl -> case eq of {}
    Reveal False eqXY -> case eqXY of Refl -> case eq of {}
findMismatchNotFail (FAtom x) (FArr b1 b2) s' eqS eq = case reveal (occursForm x (FArr b1 b2)) of
    Reveal True eqOcc -> occursNotUnifiable s' x b1 b2 eqOcc eqS
    Reveal False eqOcc -> case eqOcc of Refl -> case eq of {}
findMismatchNotFail (FArr a1 a2) (FAtom y) s' eqS eq = case reveal (occursForm y (FArr a1 a2)) of
    Reveal True eqOcc -> occursNotUnifiable s' y a1 a2 eqOcc (sym eqS)
    Reveal False eqOcc -> case eqOcc of Refl -> case eq of {}
findMismatchNotFail (FArr a1 a2) (FArr b1 b2) s' eqS eq = case eqS of
    Refl -> case reveal (findMismatch a1 b1) of
        Reveal MMatch eq1 -> case eq1 of Refl -> findMismatchNotFail a2 b2 s' Refl eq
        Reveal MMFail eq1 -> findMismatchNotFail a1 b1 s' Refl eq1
        Reveal (MMBind _ _) eq1 -> case eq1 of Refl -> case eq of {}

--------------------------------------------------------------------------------
-- Part 4: Unification soundness, idempotent MGU principality, and completeness
--------------------------------------------------------------------------------

-- | Every substitution returned by 'unifyForm' unifies its two input formulas.
unifyFormSound ::
    foreach (fuel :: Nat) (a :: Form) (b :: Form) (s :: FSubst) ->
    unifyForm fuel a b :~: Just s ->
    applyFSubst s a :~: applyFSubst s b
unifyFormSound Zero a b _ eq = case reveal (findMismatch a b) of
    Reveal MMatch eqM -> case eqM of
        Refl -> case eq of
            Refl -> case findMismatchMatch a b eqM of
                Refl -> Refl
    Reveal MMFail eqM -> case eqM of Refl -> case eq of {}
    Reveal (MMBind _ _) eqM -> case eqM of Refl -> case eq of {}
unifyFormSound (Succ k) a b _ eq = case reveal (findMismatch a b) of
    Reveal MMatch eqM -> case eqM of
        Refl -> case eq of
            Refl -> case findMismatchMatch a b eqM of
                Refl -> Refl
    Reveal MMFail eqM -> case eqM of Refl -> case eq of {}
    Reveal (MMBind x t) eqM -> case eqM of
        Refl -> case reveal (unifyForm k (applyFSubst (FSCons x t FSNil) a) (applyFSubst (FSCons x t FSNil) b)) of
            Reveal Nothing eq2 -> case eq2 of Refl -> case eq of {}
            Reveal (Just s2) eq2 -> case eq2 of
                Refl -> case eq of
                    Refl ->
                        trans
                            (applyCompFSubst s2 (FSCons x t FSNil) a)
                            ( trans
                                (unifyFormSound k (applyFSubst (FSCons x t FSNil) a) (applyFSubst (FSCons x t FSNil) b) s2 eq2)
                                (sym (applyCompFSubst s2 (FSCons x t FSNil) b))
                            )

-- | Soundness of 'unifyMGU'.
unifyMGUSound ::
    foreach (a :: Form) (b :: Form) (s :: FSubst) ->
    unifyMGU a b :~: Just s ->
    applyFSubst s a :~: applyFSubst s b
unifyMGUSound a b s = unifyFormSound (lenNats (collectAtoms a (collectAtoms b []))) a b s

-- | Single-binding idempotent factoring helper: if @s'(x) == s'(t)@, then @s' ((x := t) f) == s'(f)@.
factorSingle ::
    foreach (s' :: FSubst) (x :: Nat) (t :: Form) (f :: Form) ->
    lookupFSubst s' x :~: applyFSubst s' t ->
    applyFSubst s' (applyFSubst (FSCons x t FSNil) f) :~: applyFSubst s' f
factorSingle s' x _ (FAtom y) eqXT = case reveal (eqNat x y) of
    Reveal True eqXY -> case eqXY of
        Refl -> case eqNatTrue x y eqXY of
            Refl -> sym eqXT
    Reveal False eqXY -> case eqXY of Refl -> Refl
factorSingle s' x t (FArr f1 f2) eqXT =
    case factorSingle s' x t f1 eqXT of
        Refl -> case factorSingle s' x t f2 eqXT of
            Refl -> Refl

-- | Every substitution returned by 'unifyForm' is an idempotent MGU.
unifyFormMGU ::
    foreach (fuel :: Nat) (a :: Form) (b :: Form) (mgu :: FSubst) (s' :: FSubst) ->
    unifyForm fuel a b :~: Just mgu ->
    applyFSubst s' a :~: applyFSubst s' b ->
    foreach (f :: Form) ->
    applyFSubst s' (applyFSubst mgu f) :~: applyFSubst s' f
unifyFormMGU Zero a b _ s' eq _ f = case reveal (findMismatch a b) of
    Reveal MMatch eqM -> case eqM of
        Refl -> case eq of
            Refl -> cong (applyFSubst s') (applyFSNil f)
    Reveal MMFail eqM -> case eqM of Refl -> case eq of {}
    Reveal (MMBind _ _) eqM -> case eqM of Refl -> case eq of {}
unifyFormMGU (Succ k) a b _ s' eq eqS f = case reveal (findMismatch a b) of
    Reveal MMatch eqM -> case eqM of
        Refl -> case eq of
            Refl -> cong (applyFSubst s') (applyFSNil f)
    Reveal MMFail eqM -> case eqM of Refl -> case eq of {}
    Reveal (MMBind x t) eqM -> case eqM of
        Refl -> case findMismatchBind a b x t eqM of
            MkMismatchBindProps _ _ _ unif ->
                case reveal (unifyForm k (applyFSubst (FSCons x t FSNil) a) (applyFSubst (FSCons x t FSNil) b)) of
                    Reveal Nothing eq2 -> case eq2 of Refl -> case eq of {}
                    Reveal (Just s2) eq2 -> case eq2 of
                        Refl -> case eq of
                            Refl ->
                                let eqXT = unif s' eqS
                                    eqS2 =
                                        trans
                                            (factorSingle s' x t a eqXT)
                                            (trans eqS (sym (factorSingle s' x t b eqXT)))
                                    fac2 =
                                        unifyFormMGU
                                            k
                                            (applyFSubst (FSCons x t FSNil) a)
                                            (applyFSubst (FSCons x t FSNil) b)
                                            s2
                                            s'
                                            eq2
                                            eqS2
                                            (applyFSubst (FSCons x t FSNil) f)
                                 in trans
                                        (cong (applyFSubst s') (applyCompFSubst s2 (FSCons x t FSNil) f))
                                        (trans fac2 (factorSingle s' x t f eqXT))

-- | Principality of 'unifyMGU': every unifier @s'@ factors through @mgu@.
unifyMGUPrincipal ::
    foreach (a :: Form) (b :: Form) (mgu :: FSubst) (s' :: FSubst) ->
    unifyMGU a b :~: Just mgu ->
    applyFSubst s' a :~: applyFSubst s' b ->
    foreach (f :: Form) ->
    applyFSubst s' (applyFSubst mgu f) :~: applyFSubst s' f
unifyMGUPrincipal a b mgu s' =
    unifyFormMGU (lenNats (collectAtoms a (collectAtoms b []))) a b mgu s'

-- | Deduplicated list predicate.
type NoDup :: List Nat -> Type
data NoDup xs where
    NDNil :: NoDup []
    NDCons :: memNat x xs :~: False -> NoDup xs -> NoDup (x : xs)

-- | Single-element removal witness for finite set cardinality.
type DelMem :: Nat -> List Nat -> List Nat -> Type
data DelMem x xs ys where
    DelHere :: DelMem x (x : xs) xs
    DelThere :: DelMem x xs ys -> DelMem x (y : xs) (y : ys)

-- | Existential result of removing a member @x@ from a list @xs@.
type ExistsDel :: Nat -> List Nat -> Type
data ExistsDel x xs where
    MkExistsDel :: Is (ys :: List Nat) -> DelMem x xs ys -> lenNats xs :~: Succ (lenNats ys) -> ExistsDel x xs

memToDel :: foreach (x :: Nat) (xs :: List Nat) -> memNat x xs :~: True -> ExistsDel x xs
memToDel _ [] eq = case eq of {}
memToDel x (y : ys) eq = case reveal (eqNat x y) of
    Reveal True eqXY -> case eqNatTrue x y eqXY of
        Refl -> MkExistsDel (Is ys) DelHere Refl
    Reveal False eqXY -> case eqXY of
        Refl -> case memToDel x ys eq of
            MkExistsDel (Is zs) dm eqLen ->
                MkExistsDel (Is (y : zs)) (DelThere dm) (cong Succ eqLen)

delMemPreserves ::
    foreach (x :: Nat) (y :: Nat) (xs :: List Nat) (ys :: List Nat) ->
    DelMem x xs ys ->
    memNat y xs :~: True ->
    eqNat y x :~: False ->
    memNat y ys :~: True
delMemPreserves _ y (x : _) _ DelHere memY neq = case reveal (eqNat y x) of
    Reveal True eqYX -> case trans (sym eqYX) neq of {}
    Reveal False eqYX -> case eqYX of Refl -> memY
delMemPreserves x y (z : xs) (z' : ys) (DelThere dm) memY neq = case reveal (eqNat y z) of
    Reveal True eqYZ -> case eqYZ of Refl -> Refl
    Reveal False eqYZ -> case eqYZ of Refl -> delMemPreserves x y xs ys dm memY neq

-- | Subset relation on atom lists.
type SubList :: List Nat -> List Nat -> Type
newtype SubList ys xs = MkSubList (foreach (z :: Nat) -> memNat z ys :~: True -> memNat z xs :~: True)

subListLE ::
    foreach (ys :: List Nat) (xs :: List Nat) ->
    NoDup ys ->
    SubList ys xs ->
    LE (lenNats ys) (lenNats xs)
subListLE [] _ NDNil _ = LEZero
subListLE (y : ys) xs (NDCons notIn nd) (MkSubList sub) =
    let memY = sub y (case eqNatRefl y of Refl -> Refl)
     in case memToDel y xs memY of
            MkExistsDel (Is xs') dm eqLen ->
                let sub' :: SubList ys xs'
                    sub' =
                        MkSubList
                            ( \z memZ ->
                                let memZInXs =
                                        sub
                                            z
                                            ( case reveal (eqNat z y) of
                                                Reveal True eqZY -> case eqZY of Refl -> Refl
                                                Reveal False eqZY -> case eqZY of Refl -> memZ
                                            )
                                    neqZY = case reveal (eqNat z y) of
                                        Reveal True eqZY -> case eqNatTrue z y eqZY of
                                            Refl -> absurd (case trans (sym memZ) notIn of {})
                                        Reveal False eqZY -> eqZY
                                 in delMemPreserves y z xs xs' dm memZInXs neqZY
                            )
                 in case eqLen of
                        Refl -> LESucc (subListLE ys xs' nd sub')

subListStrictLT ::
    foreach (ys :: List Nat) (xs :: List Nat) (z :: Nat) ->
    NoDup ys ->
    SubList ys xs ->
    memNat z xs :~: True ->
    memNat z ys :~: False ->
    LTNat (lenNats ys) (lenNats xs)
subListStrictLT ys xs z nd (MkSubList sub) memZ notInZ =
    case memToDel z xs memZ of
        MkExistsDel (Is xs') dm eqLen ->
            let sub' :: SubList ys xs'
                sub' =
                    MkSubList
                        ( \w memW ->
                            let neqWZ = case reveal (eqNat w z) of
                                    Reveal True eqWZ -> case eqNatTrue w z eqWZ of
                                        Refl -> absurd (case trans (sym memW) notInZ of {})
                                    Reveal False eqWZ -> eqWZ
                             in delMemPreserves z w xs xs' dm (sub w memW) neqWZ
                        )
             in case eqLen of
                    Refl -> LESucc (subListLE ys xs' nd sub')

memAddSelf :: foreach (x :: Nat) (xs :: List Nat) -> memNat x (addAtom x xs) :~: True
memAddSelf x xs = case reveal (memNat x xs) of
    Reveal True eq -> case eq of Refl -> eq
    Reveal False eq -> case eq of Refl -> case eqNatRefl x of Refl -> Refl

memAddOther ::
    foreach (z :: Nat) (x :: Nat) (xs :: List Nat) ->
    memNat z xs :~: True ->
    memNat z (addAtom x xs) :~: True
memAddOther z x xs memZ = case reveal (memNat x xs) of
    Reveal True eq -> case eq of Refl -> memZ
    Reveal False eq -> case eq of
        Refl -> case reveal (eqNat z x) of
            Reveal True eqZX -> case eqZX of Refl -> Refl
            Reveal False eqZX -> case eqZX of Refl -> memZ

memAddElim ::
    foreach (z :: Nat) (x :: Nat) (xs :: List Nat) ->
    memNat z (addAtom x xs) :~: True ->
    Either (z :~: x) (memNat z xs :~: True)
memAddElim z x xs memZ = case reveal (memNat x xs) of
    Reveal True eq -> case eq of Refl -> Right memZ
    Reveal False eq -> case eq of
        Refl -> case reveal (eqNat z x) of
            Reveal True eqZX -> Left (eqNatTrue z x eqZX)
            Reveal False eqZX -> case eqZX of Refl -> Right memZ

addAtomNoDup :: foreach (x :: Nat) (xs :: List Nat) -> NoDup xs -> NoDup (addAtom x xs)
addAtomNoDup x xs nd = case reveal (memNat x xs) of
    Reveal True eq -> case eq of Refl -> nd
    Reveal False eq -> case eq of Refl -> NDCons eq nd

collectAtomsNoDup :: foreach (f :: Form) (acc :: List Nat) -> NoDup acc -> NoDup (collectAtoms f acc)
collectAtomsNoDup (FAtom x) acc nd = addAtomNoDup x acc nd
collectAtomsNoDup (FArr a b) acc nd = collectAtomsNoDup a (collectAtoms b acc) (collectAtomsNoDup b acc nd)

memCollectAcc ::
    foreach (z :: Nat) (f :: Form) (acc :: List Nat) ->
    memNat z acc :~: True ->
    memNat z (collectAtoms f acc) :~: True
memCollectAcc z (FAtom x) acc memZ = memAddOther z x acc memZ
memCollectAcc z (FArr a b) acc memZ = memCollectAcc z a (collectAtoms b acc) (memCollectAcc z b acc memZ)

memCollectOcc ::
    foreach (z :: Nat) (f :: Form) (acc :: List Nat) ->
    occursForm z f :~: True ->
    memNat z (collectAtoms f acc) :~: True
memCollectOcc z (FAtom x) acc eq = case eqNatTrue z x eq of
    Refl -> memAddSelf z acc
memCollectOcc z (FArr a b) acc eq = case reveal (occursForm z a) of
    Reveal True eqA -> memCollectOcc z a (collectAtoms b acc) eqA
    Reveal False eqA -> case eqA of
        Refl -> memCollectAcc z a (collectAtoms b acc) (memCollectOcc z b acc eq)

memCollectElim ::
    foreach (z :: Nat) (f :: Form) (acc :: List Nat) ->
    memNat z (collectAtoms f acc) :~: True ->
    Either (occursForm z f :~: True) (memNat z acc :~: True)
memCollectElim z (FAtom x) acc memZ = case memAddElim z x acc memZ of
    Left Refl -> Left (eqNatRefl z)
    Right m -> Right m
memCollectElim z (FArr a b) acc memZ = case memCollectElim z a (collectAtoms b acc) memZ of
    Left occA -> Left (occursArrL z a b occA)
    Right memB -> case memCollectElim z b acc memB of
        Left occB -> Left (occursArrR z a b occB)
        Right memA -> Right memA

singleSubAtoms ::
    foreach (x :: Nat) (t :: Form) (z :: Nat) (f :: Form) ->
    occursForm z (applyFSubst (FSCons x t FSNil) f) :~: True ->
    Either (occursForm z f :~: True) (occursForm z t :~: True)
singleSubAtoms x t z (FAtom y) occ = case reveal (eqNat x y) of
    Reveal True eqXY -> case eqXY of Refl -> Right occ
    Reveal False eqXY -> case eqXY of Refl -> Left occ
singleSubAtoms x t z (FArr f1 f2) occ = case reveal (occursForm z (applyFSubst (FSCons x t FSNil) f1)) of
    Reveal True eq1 -> case singleSubAtoms x t z f1 eq1 of
        Left o1 -> Left (occursArrL z f1 f2 o1)
        Right ot -> Right ot
    Reveal False eq1 -> case eq1 of
        Refl -> case singleSubAtoms x t z f2 occ of
            Left o2 -> Left (occursArrR z f1 f2 o2)
            Right ot -> Right ot

singleElimHead ::
    foreach (x :: Nat) (t :: Form) (f :: Form) ->
    occursForm x t :~: False ->
    occursForm x (applyFSubst (FSCons x t FSNil) f) :~: False
singleElimHead x t (FAtom y) noOcc = case reveal (eqNat x y) of
    Reveal True eqXY -> case eqXY of Refl -> noOcc
    Reveal False eqXY -> case eqXY of Refl -> eqXY
singleElimHead x t (FArr f1 f2) noOcc =
    case singleElimHead x t f1 noOcc of
        Refl -> singleElimHead x t f2 noOcc

-- | Witness that 'unifyForm' succeeds with a substitution @mgu@.
type UnifyResult :: Nat -> Form -> Form -> Type
data UnifyResult fuel a b where
    MkUnifyResult :: Is (mgu :: FSubst) -> unifyForm fuel a b :~: Just mgu -> UnifyResult fuel a b

-- | Completeness of 'unifyForm': whenever @(a, b)@ has a unifier @s'@ and sufficient fuel, unification succeeds.
unifyFormComplete ::
    foreach (fuel :: Nat) (a :: Form) (b :: Form) (s' :: FSubst) ->
    LE (lenNats (collectAtoms a (collectAtoms b []))) fuel ->
    applyFSubst s' a :~: applyFSubst s' b ->
    UnifyResult fuel a b
unifyFormComplete fuel a b s' leFuel eqU = case reveal (findMismatch a b) of
    Reveal MMatch eqM -> case eqM of
        Refl -> case fuel of
            Zero -> MkUnifyResult (Is FSNil) Refl
            Succ _ -> MkUnifyResult (Is FSNil) Refl
    Reveal MMFail eqM -> absurd (findMismatchNotFail a b s' eqU eqM)
    Reveal (MMBind x t) eqM -> case eqM of
        Refl -> case findMismatchBind a b x t eqM of
            MkMismatchBindProps noOcc occX subT unif ->
                let ndYs =
                        collectAtomsNoDup
                            (applyFSubst (FSCons x t FSNil) a)
                            (collectAtoms (applyFSubst (FSCons x t FSNil) b) [])
                            (collectAtomsNoDup (applyFSubst (FSCons x t FSNil) b) [] NDNil)
                    subYs :: SubList (collectAtoms (applyFSubst (FSCons x t FSNil) a) (collectAtoms (applyFSubst (FSCons x t FSNil) b) [])) (collectAtoms a (collectAtoms b []))
                    subYs =
                        MkSubList
                            ( \z memZ -> case memCollectElim z (applyFSubst (FSCons x t FSNil) a) (collectAtoms (applyFSubst (FSCons x t FSNil) b) []) memZ of
                                Left oa' -> case singleSubAtoms x t z a oa' of
                                    Left oa -> memCollectOcc z a (collectAtoms b []) oa
                                    Right ot -> case subT z ot of
                                        Left oa -> memCollectOcc z a (collectAtoms b []) oa
                                        Right ob -> memCollectAcc z a (collectAtoms b []) (memCollectOcc z b [] ob)
                                Right mb' -> case memCollectElim z (applyFSubst (FSCons x t FSNil) b) [] mb' of
                                    Left ob' -> case singleSubAtoms x t z b ob' of
                                        Left ob -> memCollectAcc z a (collectAtoms b []) (memCollectOcc z b [] ob)
                                        Right ot -> case subT z ot of
                                            Left oa -> memCollectOcc z a (collectAtoms b []) oa
                                            Right ob -> memCollectAcc z a (collectAtoms b []) (memCollectOcc z b [] ob)
                                    Right mNil -> case mNil of {}
                            )
                    memXAll = case occX of
                        Left oa -> memCollectOcc x a (collectAtoms b []) oa
                        Right ob -> memCollectAcc x a (collectAtoms b []) (memCollectOcc x b [] ob)
                    notInX = case reveal (memNat x (collectAtoms (applyFSubst (FSCons x t FSNil) a) (collectAtoms (applyFSubst (FSCons x t FSNil) b) []))) of
                        Reveal False eqF -> eqF
                        Reveal True eqT -> case memCollectElim x (applyFSubst (FSCons x t FSNil) a) (collectAtoms (applyFSubst (FSCons x t FSNil) b) []) eqT of
                            Left oa' -> absurd (case trans (sym oa') (singleElimHead x t a noOcc) of {})
                            Right mb' -> case memCollectElim x (applyFSubst (FSCons x t FSNil) b) [] mb' of
                                Left ob' -> absurd (case trans (sym ob') (singleElimHead x t b noOcc) of {})
                                Right mNil -> case mNil of {}
                    ltYs =
                        subListStrictLT
                            (collectAtoms (applyFSubst (FSCons x t FSNil) a) (collectAtoms (applyFSubst (FSCons x t FSNil) b) []))
                            (collectAtoms a (collectAtoms b []))
                            x
                            ndYs
                            subYs
                            memXAll
                            notInX
                 in case fuel of
                        Zero -> case leTrans ltYs leFuel of {}
                        Succ k ->
                            let leK = invLESucc (leTrans ltYs leFuel)
                                eqXT = unif s' eqU
                                eqS2 =
                                    trans
                                        (factorSingle s' x t a eqXT)
                                        (trans eqU (sym (factorSingle s' x t b eqXT)))
                             in case unifyFormComplete k (applyFSubst (FSCons x t FSNil) a) (applyFSubst (FSCons x t FSNil) b) s' leK eqS2 of
                                    MkUnifyResult (Is s2) eq2 -> case eq2 of
                                        Refl -> MkUnifyResult (Is (compFSubst s2 (FSCons x t FSNil))) Refl

-- | Completeness of 'unifyMGU': every unifiable pair @(a, b)@ has a computed MGU.
unifyMGUComplete ::
    foreach (a :: Form) (b :: Form) (s' :: FSubst) ->
    applyFSubst s' a :~: applyFSubst s' b ->
    UnifyResult (lenNats (collectAtoms a (collectAtoms b []))) a b
unifyMGUComplete a b s' eqU =
    unifyFormComplete
        (lenNats (collectAtoms a (collectAtoms b [])))
        a
        b
        s'
        (leRefl (lenNats (collectAtoms a (collectAtoms b []))))
        eqU

--------------------------------------------------------------------------------
-- Part 5: Disjoint substitution combination and Condensed Detachment (Rule D)
--------------------------------------------------------------------------------

ltNatNeq :: foreach (x :: Nat) (y :: Nat) -> LTNat x y -> eqNat x y :~: False
ltNatNeq Zero (Succ _) (LESucc LEZero) = Refl
ltNatNeq (Succ x) (Succ y) (LESucc lt) = ltNatNeq x y lt

leMaxL :: foreach (m :: Nat) (n :: Nat) -> LE m (maxNat m n)
leMaxL Zero _ = LEZero
leMaxL (Succ m) Zero = leRefl (Succ m)
leMaxL (Succ m) (Succ n) = LESucc (leMaxL m n)

leMaxR :: foreach (m :: Nat) (n :: Nat) -> LE n (maxNat m n)
leMaxR Zero n = leRefl n
leMaxR (Succ _) Zero = LEZero
leMaxR (Succ m) (Succ n) = LESucc (leMaxR m n)

lookupBindBelowHit ::
    foreach (k :: Nat) (x :: Nat) (s1 :: FSubst) (tailS :: FSubst) ->
    LTNat x k ->
    lookupFSubst (bindBelow k s1 tailS) x :~: lookupFSubst s1 x
lookupBindBelowHit Zero _ _ _ lt = case lt of {}
lookupBindBelowHit (Succ i) x s1 tailS lt = case reveal (eqNat i x) of
    Reveal True eqIX -> case eqIX of
        Refl -> case eqNatTrue i x eqIX of
            Refl -> Refl
    Reveal False eqIX -> case eqIX of
        Refl ->
            let ltI :: LTNat x i
                ltI = ltPrev x i lt eqIX
             in lookupBindBelowHit i x s1 tailS ltI
  where
    ltPrev :: foreach (a :: Nat) (b :: Nat) -> LTNat a (Succ b) -> eqNat b a :~: False -> LTNat a b
    ltPrev Zero Zero (LESucc LEZero) eq0 = case eq0 of {}
    ltPrev Zero (Succ _) (LESucc LEZero) _ = LESucc LEZero
    ltPrev (Succ a) Zero (LESucc lt') _ = case lt' of {}
    ltPrev (Succ a) (Succ b) (LESucc lt') eqAB = LESucc (ltPrev a b lt' eqAB)

lookupBindBelowMiss ::
    foreach (k :: Nat) (x :: Nat) (s1 :: FSubst) (tailS :: FSubst) ->
    LE k x ->
    lookupFSubst (bindBelow k s1 tailS) x :~: lookupFSubst tailS x
lookupBindBelowMiss Zero _ _ _ LEZero = Refl
lookupBindBelowMiss (Succ i) x s1 tailS le =
    case ltNatNeq i x le of
        eqF -> case eqF of
            Refl -> lookupBindBelowMiss i x s1 tailS (leTrans (leSuccR (leRefl i)) le)

eqNatPlusL :: foreach (k :: Nat) (a :: Nat) (b :: Nat) -> eqNat (plus k a) (plus k b) :~: eqNat a b
eqNatPlusL Zero _ _ = Refl
eqNatPlusL (Succ k) a b = eqNatPlusL k a b

lookupBindShiftedHit ::
    foreach (k :: Nat) (m :: Nat) (j :: Nat) (s2 :: FSubst) ->
    LTNat j m ->
    lookupFSubst (bindShifted k m s2) (plus k j) :~: lookupFSubst s2 j
lookupBindShiftedHit _ Zero _ _ lt = case lt of {}
lookupBindShiftedHit k (Succ m) j s2 lt =
    case eqNatPlusL k m j of
        Refl -> case reveal (eqNat m j) of
            Reveal True eqMJ -> case eqMJ of
                Refl -> case eqNatTrue m j eqMJ of
                    Refl -> Refl
            Reveal False eqMJ -> case eqMJ of
                Refl -> lookupBindShiftedHit k m j s2 (ltPrev j m lt eqMJ)
  where
    ltPrev :: foreach (a :: Nat) (b :: Nat) -> LTNat a (Succ b) -> eqNat b a :~: False -> LTNat a b
    ltPrev Zero Zero (LESucc LEZero) eq0 = case eq0 of {}
    ltPrev Zero (Succ _) (LESucc LEZero) _ = LESucc LEZero
    ltPrev (Succ a) Zero (LESucc lt') _ = case lt' of {}
    ltPrev (Succ a) (Succ b) (LESucc lt') eqAB = LESucc (ltPrev a b lt' eqAB)

-- | Every atom occurring in @f@ is strictly below @maxAtomForm f@, so @combSubst@ acts as @s1@ on @f@.
applyCombLeft ::
    foreach (k :: Nat) (m :: Nat) (s1 :: FSubst) (s2 :: FSubst) (f :: Form) ->
    LE (maxAtomForm f) k ->
    applyFSubst (combSubst k m s1 s2) f :~: applyFSubst s1 f
applyCombLeft k m s1 s2 (FAtom x) le = lookupBindBelowHit k x s1 (bindShifted k m s2) le
applyCombLeft k m s1 s2 (FArr a b) le =
    let eqA = applyCombLeft k m s1 s2 a (leTrans (leMaxL (maxAtomForm a) (maxAtomForm b)) le)
        eqB = applyCombLeft k m s1 s2 b (leTrans (leMaxR (maxAtomForm a) (maxAtomForm b)) le)
     in case eqA of
            Refl -> case eqB of
                Refl -> Refl

-- | Every atom in @shiftForm k f@ is @k + j@ with @j < m@, so @combSubst@ acts as @s2@ on @shiftForm k f@.
applyCombRight ::
    foreach (k :: Nat) (m :: Nat) (s1 :: FSubst) (s2 :: FSubst) (f :: Form) ->
    LE (maxAtomForm f) m ->
    applyFSubst (combSubst k m s1 s2) (shiftForm k f) :~: applyFSubst s2 f
applyCombRight k m s1 s2 (FAtom x) le =
    trans
        (lookupBindBelowMiss k (plus k x) s1 (bindShifted k m s2) (lePlusL k x))
        (lookupBindShiftedHit k m x s2 le)
applyCombRight k m s1 s2 (FArr a b) le =
    let eqA = applyCombRight k m s1 s2 a (leTrans (leMaxL (maxAtomForm a) (maxAtomForm b)) le)
        eqB = applyCombRight k m s1 s2 b (leTrans (leMaxR (maxAtomForm a) (maxAtomForm b)) le)
     in case eqA of
            Refl -> case eqB of
                Refl -> Refl

-- | Every atom below @k@ is absent from @shiftForm k f@.
occursShiftAbove ::
    foreach (k :: Nat) (x :: Nat) (f :: Form) ->
    LTNat x k ->
    occursForm x (shiftForm k f) :~: False
occursShiftAbove k x (FAtom y) lt = ltNatNeq x (plus k y) (leTrans lt (lePlusL k y))
occursShiftAbove k x (FArr a b) lt =
    case occursShiftAbove k x a lt of
        Refl -> occursShiftAbove k x b lt

-- | Closed Modus Ponens across all four Hilbert tiers (@BCI@, @BCK@, @BCIW@, @SK@).
hilbertApp ::
    forall (t :: Tier) (e1 :: HTerm) (e2 :: HTerm) (a :: Form) (b :: Form).
    Hilbert t e1 (FArr a b) ->
    Hilbert t e2 a ->
    Hilbert t (HApp e1 e2) b
hilbertApp (MkHilbertBCI h1) (MkHilbertBCI h2) = MkHilbertBCI (HAppBCI SLNil h1 h2)
hilbertApp (MkHilbertBCK h1) (MkHilbertBCK h2) = MkHilbertBCK (HAppBCK SLNil h1 h2)
hilbertApp (MkHilbertBCIW h1) (MkHilbertBCIW h2) = MkHilbertBCIW (HAppBCIW SRNil h1 h2)
hilbertApp (MkHilbertSK h1) (MkHilbertSK h2) = MkHilbertSK (HAppSK h1 h2)

{- | Soundness of Hindley-Meredith Condensed Detachment (Rule D) across @BCI@,
@BCK@, and @SK@: whenever @condensedDetach maj min == Just res@, applying the
proof term of @maj@ to the proof term of @min@ proves @res@.
-}
condensedDetachSound ::
    forall (t :: Tier) (e1 :: HTerm) (e2 :: HTerm).
    foreach (maj :: Form) (min :: Form) (res :: Form) ->
    Hilbert t e1 maj ->
    Hilbert t e2 min ->
    condensedDetach maj min :~: Just res ->
    Hilbert t (HApp e1 e2) res
condensedDetachSound (FAtom _) _ _ _ _ eq = case eq of {}
condensedDetachSound (FArr a b) minF res h1 h2 eq =
    case reveal (unifyMGU a (shiftForm (maxAtomForm (FArr a b)) minF)) of
        Reveal Nothing eqU -> case eqU of Refl -> case eq of {}
        Reveal (Just s) eqU -> case eqU of
            Refl -> case eq of
                Refl ->
                    let h1' = substHilbert s h1
                        h2' = substHilbert s (shiftHilbert (maxAtomForm (FArr a b)) h2)
                        eqAB = unifyMGUSound a (shiftForm (maxAtomForm (FArr a b)) minF) s eqU
                     in case eqAB of
                            Refl -> hilbertApp h1' h2'

-- | Witness that Condensed Detachment succeeds and its conclusion is principal.
type DetachResult :: Form -> Form -> Form -> Type
data DetachResult maj minF instanceConcl where
    MkDetachResult ::
        Is (res :: Form) ->
        Is (factor :: FSubst) ->
        condensedDetach maj minF :~: Just res ->
        applyFSubst factor res :~: instanceConcl ->
        DetachResult maj minF instanceConcl

{- | Completeness and principality of Hindley-Meredith Condensed Detachment
(Hindley & Meredith 1990): every Modus Ponens consequence @s1(b)@ obtainable
from substitution instances @s1(a -> b)@ and @s2(min)@ (with @s1(a) == s2(min)@)
is a substitution instance of @condensedDetach (a -> b) min@.
-}
condensedDetachPrincipal ::
    foreach (a :: Form) (b :: Form) (minF :: Form) (s1 :: FSubst) (s2 :: FSubst) ->
    applyFSubst s1 a :~: applyFSubst s2 minF ->
    DetachResult (FArr a b) minF (applyFSubst s1 b)
condensedDetachPrincipal a b minF s1 s2 eqInst =
    let eqLeftA = applyCombLeft (maxAtomForm (FArr a b)) (maxAtomForm minF) s1 s2 a (leMaxL (maxAtomForm a) (maxAtomForm b))
        eqLeftB = applyCombLeft (maxAtomForm (FArr a b)) (maxAtomForm minF) s1 s2 b (leMaxR (maxAtomForm a) (maxAtomForm b))
        eqRightMin = applyCombRight (maxAtomForm (FArr a b)) (maxAtomForm minF) s1 s2 minF (leRefl (maxAtomForm minF))
        eqUnify = trans eqLeftA (trans eqInst (sym eqRightMin))
     in case unifyMGUComplete a (shiftForm (maxAtomForm (FArr a b)) minF) (combSubst (maxAtomForm (FArr a b)) (maxAtomForm minF) s1 s2) eqUnify of
            MkUnifyResult (Is mgu) eqU ->
                let eqPrincipal =
                        trans
                            (unifyMGUPrincipal a (shiftForm (maxAtomForm (FArr a b)) minF) mgu (combSubst (maxAtomForm (FArr a b)) (maxAtomForm minF) s1 s2) eqU eqUnify b)
                            eqLeftB
                 in case eqU of
                        Refl -> MkDetachResult (Is (applyFSubst mgu b)) (Is (combSubst (maxAtomForm (FArr a b)) (maxAtomForm minF) s1 s2)) Refl eqPrincipal
