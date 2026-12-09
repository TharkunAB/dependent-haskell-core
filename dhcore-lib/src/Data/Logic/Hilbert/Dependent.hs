{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and source-table functions for implicational Hilbert
calculi (@BCI@, @BCK@, @SK@), simply-typed / affine / linear natural deduction,
and Hindley-Meredith Condensed Detachment (Rule D).

Kept in a dedicated plain-ADT module so every formula, substitution,
unification, and erasure helper exports compiled source tables before
"Data.Logic.Hilbert.Bracket.Dependent", "Data.Logic.Hilbert.Detachment.Dependent",
"Data.Logic.Hilbert.OnePoint.LinearBasis.Dependent", and "Data.Logic.Hilbert.Certificate.Properties.Dependent" use them in
types.
-}
module Data.Logic.Hilbert.Dependent (
    -- * Implicational formulas and structural measures
    Form (..),
    andBool (..),
    orBool (..),
    eqForm (..),
    sizeForm (..),
    maxAtomForm (..),
    shiftForm (..),
    occursForm (..),

    -- * Simultaneous formula substitutions and unification
    FSubst (..),
    lookupFSubst (..),
    applyFSubst (..),
    mapFSubst (..),
    appendFSubst (..),
    compFSubst (..),
    memNat (..),
    addAtom (..),
    collectAtoms (..),
    lenNats (..),
    Mismatch (..),
    mismatchAtoms (..),
    mismatchVarArr (..),
    mismatchArr (..),
    findMismatch (..),
    unifyCompose (..),
    unifyStep (..),
    unifyForm (..),
    unifyMGU (..),
    detachApply (..),
    condensedDetach (..),
    bindBelow (..),
    bindShifted (..),
    combSubst (..),

    -- * Resource tiers, pure lambda terms, and Hilbert proof terms
    Tier (..),
    PTerm (..),
    shiftP (..),
    substPVar (..),
    substP (..),
    ptermToLTerm (..),
    pI,
    pK,
    pKStar,
    pB,
    pC,
    pW,
    pJ,
    pS,
    HTerm (..),
    shiftH (..),
    unshiftHVar (..),
    unshiftH (..),
    eraseHTerm (..),
    htermToPTerm (..),
    hI_BCK,
    hI_SK,
    hB_SK,
    hC_SK,
    hW_SK,
) where

import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Lambda.Dependent (LTerm (..))
import Data.List.Thinning.Dependent (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..), eqNat (..), maxNat (..), plus (..))
import GHC.List (List)

{- Note [Plain-ADT separation for Hilbert proof calculi]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every function used inside type indices of "Data.Logic.Hilbert.Bracket.Dependent",
"Data.Logic.Hilbert.Detachment.Dependent", and "Data.Logic.Hilbert.OnePoint.LinearBasis.Dependent" lives in
this plain-ADT module so GHC generates compiled 'SourceTable' entries for all
of them. Following Hindley (1989, JSL 54(2):443-453) and Hindley & Meredith
(1990, JSL 55(1):90-105), formulas are purely implicational ('Form'), and
'unifyForm' performs structurally total Robinson disagreement-set unification
(Robinson 1965, JACM 12(1):23-41) decreasing strictly on @fuel@, with
'findMismatch' structurally recursive on the left formula.
-}

-- | Implicational formula (propositional atom or arrow).
data Form
    = FAtom Nat
    | FArr Form Form
    deriving (Eq, Show)

-- | Boolean conjunction with a simple 1-level source table.
andBool :: Bool -> Bool -> Bool
andBool True b = b
andBool False _ = False

-- | Boolean disjunction with a simple 1-level source table.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Boolean structural equality on 'Form'.
eqForm :: Form -> Form -> Bool
eqForm (FAtom x) (FAtom y) = eqNat x y
eqForm (FArr a1 a2) (FArr b1 b2) = andBool (eqForm a1 b1) (eqForm a2 b2)
eqForm (FAtom _) (FArr _ _) = False
eqForm (FArr _ _) (FAtom _) = False

-- | Node count of a formula (strictly positive for every formula).
sizeForm :: Form -> Nat
sizeForm (FAtom _) = Succ Zero
sizeForm (FArr a b) = Succ (plus (sizeForm a) (sizeForm b))

-- | Strict upper bound on all atom indices occurring in a formula.
maxAtomForm :: Form -> Nat
maxAtomForm (FAtom x) = Succ x
maxAtomForm (FArr a b) = maxNat (maxAtomForm a) (maxAtomForm b)

-- | Shift every atom index in a formula upward by @k@.
shiftForm :: Nat -> Form -> Form
shiftForm k (FAtom x) = FAtom (plus k x)
shiftForm k (FArr a b) = FArr (shiftForm k a) (shiftForm k b)

-- | Test whether atom @x@ occurs anywhere inside a formula.
occursForm :: Nat -> Form -> Bool
occursForm x (FAtom y) = eqNat x y
occursForm x (FArr a b) = orBool (occursForm x a) (occursForm x b)

-- | Finite association-list representation of a simultaneous formula substitution.
data FSubst
    = FSNil
    | FSCons Nat Form FSubst
    deriving (Eq, Show)

-- | Look up atom @x@ in a substitution, returning @FAtom x@ when unbound.
lookupFSubst :: FSubst -> Nat -> Form
lookupFSubst FSNil x = FAtom x
lookupFSubst (FSCons y t rest) x = case eqNat y x of
    True -> t
    False -> lookupFSubst rest x

-- | Apply a simultaneous formula substitution to a formula.
applyFSubst :: FSubst -> Form -> Form
applyFSubst s (FAtom x) = lookupFSubst s x
applyFSubst s (FArr a b) = FArr (applyFSubst s a) (applyFSubst s b)

-- | Apply @s2@ to every right-hand side stored in @s1@.
mapFSubst :: FSubst -> FSubst -> FSubst
mapFSubst _ FSNil = FSNil
mapFSubst s2 (FSCons x t rest) = FSCons x (applyFSubst s2 t) (mapFSubst s2 rest)

-- | Concatenate two substitution association lists.
appendFSubst :: FSubst -> FSubst -> FSubst
appendFSubst FSNil s2 = s2
appendFSubst (FSCons x t rest) s2 = FSCons x t (appendFSubst rest s2)

-- | Compose substitutions so @applyFSubst (compFSubst s2 s1) f == applyFSubst s2 (applyFSubst s1 f)@.
compFSubst :: FSubst -> FSubst -> FSubst
compFSubst s2 s1 = appendFSubst (mapFSubst s2 s1) s2

-- | Test membership of a natural number in a list.
memNat :: Nat -> List Nat -> Bool
memNat _ [] = False
memNat x (y : ys) = case eqNat x y of
    True -> True
    False -> memNat x ys

-- | Insert atom @x@ into a deduplicated list of atoms.
addAtom :: Nat -> List Nat -> List Nat
addAtom x xs = case memNat x xs of
    True -> xs
    False -> x : xs

-- | Collect all distinct atom indices occurring in a formula into an accumulator.
collectAtoms :: Form -> List Nat -> List Nat
collectAtoms (FAtom x) acc = addAtom x acc
collectAtoms (FArr a b) acc = collectAtoms a (collectAtoms b acc)

-- | Length of a list of natural numbers.
lenNats :: List Nat -> Nat
lenNats [] = Zero
lenNats (_ : xs) = Succ (lenNats xs)

-- | Result of locating the leftmost disagreement between two formulas.
data Mismatch
    = MMatch
    | MMFail
    | MMBind Nat Form
    deriving (Eq, Show)

-- | Compare two atoms into a mismatch result using their boolean equality.
mismatchAtoms :: Nat -> Nat -> Bool -> Mismatch
mismatchAtoms _ _ True = MMatch
mismatchAtoms x y False = MMBind x (FAtom y)

-- | Compare an atom against an arrow formula using its occurs-check result.
mismatchVarArr :: Nat -> Form -> Bool -> Mismatch
mismatchVarArr _ _ True = MMFail
mismatchVarArr x t False = MMBind x t

-- | Combine domain and codomain mismatch results for arrow formulas.
mismatchArr :: Mismatch -> Mismatch -> Mismatch
mismatchArr MMatch r2 = r2
mismatchArr MMFail _ = MMFail
mismatchArr (MMBind x t) _ = MMBind x t

{- | Locate the leftmost disagreement between two formulas (Robinson 1965).
Structurally recursive on the first formula.
-}
findMismatch :: Form -> Form -> Mismatch
findMismatch (FAtom x) (FAtom y) = mismatchAtoms x y (eqNat x y)
findMismatch (FAtom x) (FArr b1 b2) = mismatchVarArr x (FArr b1 b2) (occursForm x (FArr b1 b2))
findMismatch (FArr a1 a2) (FAtom y) = mismatchVarArr y (FArr a1 a2) (occursForm y (FArr a1 a2))
findMismatch (FArr a1 a2) (FArr b1 b2) = mismatchArr (findMismatch a1 b1) (findMismatch a2 b2)

-- | Compose a second unification result with a single-binding substitution.
unifyCompose :: FSubst -> Maybe FSubst -> Maybe FSubst
unifyCompose _ Nothing = Nothing
unifyCompose s1 (Just s2) = Just (compFSubst s2 s1)

-- | Single step of Robinson unification after computing the leftmost mismatch.
unifyStep :: Nat -> Form -> Form -> Mismatch -> Maybe FSubst
unifyStep _ _ _ MMatch = Just FSNil
unifyStep _ _ _ MMFail = Nothing
unifyStep Zero _ _ (MMBind _ _) = Nothing
unifyStep (Succ k) a b (MMBind x t) =
    unifyCompose
        (FSCons x t FSNil)
        (unifyForm k (applyFSubst (FSCons x t FSNil) a) (applyFSubst (FSCons x t FSNil) b))

{- | Structurally total Robinson unification decreasing strictly on @fuel@.
Each 'MMBind' step eliminates one distinct atom across both formulas, so
@fuel = lenNats (collectAtoms a (collectAtoms b []))@ never exhausts fuel
on any unifiable pair.
-}
unifyForm :: Nat -> Form -> Form -> Maybe FSubst
unifyForm fuel a b = unifyStep fuel a b (findMismatch a b)

-- | Compute the most general unifier of two formulas with sufficient elimination fuel.
unifyMGU :: Form -> Form -> Maybe FSubst
unifyMGU a b = unifyForm (lenNats (collectAtoms a (collectAtoms b []))) a b

-- | Apply an optional MGU to the codomain formula of a major premise.
detachApply :: Form -> Maybe FSubst -> Maybe Form
detachApply _ Nothing = Nothing
detachApply b (Just s) = Just (applyFSubst s b)

{- | Hindley-Meredith Condensed Detachment (Rule D): shift the minor premise
disjointly above the major premise @A -> B@, unify @A@ with the shifted minor
premise, and return the substituted conclusion @s(B)@.
-}
condensedDetach :: Form -> Form -> Maybe Form
condensedDetach (FAtom _) _ = Nothing
condensedDetach (FArr a b) c =
    detachApply b (unifyMGU a (shiftForm (maxAtomForm (FArr a b)) c))

-- | Materialize @s1@ on all atoms strictly below @k@ followed by @tailS@.
bindBelow :: Nat -> FSubst -> FSubst -> FSubst
bindBelow Zero _ tailS = tailS
bindBelow (Succ i) s1 tailS = FSCons i (lookupFSubst s1 i) (bindBelow i s1 tailS)

-- | Materialize @s2@ on shifted atoms @k + j@ for all @j < m@.
bindShifted :: Nat -> Nat -> FSubst -> FSubst
bindShifted _ Zero _ = FSNil
bindShifted k (Succ j) s2 = FSCons (plus k j) (lookupFSubst s2 j) (bindShifted k j s2)

{- | Combine two independent substitutions @s1@ (on atoms @< k@) and @s2@ (on
atoms @< m@, shifted by @k@) into one finite 'FSubst'.
-}
combSubst :: Nat -> Nat -> FSubst -> FSubst -> FSubst
combSubst k m s1 s2 = bindBelow k s1 (bindShifted k m s2)

-- | Structural resource tier across the 4-corner substructural lattice (@BCI@, @BCK@, @BCIW@, @SK@).
data Tier
    = TierBCI
    | TierBCK
    | TierBCIW
    | TierSK
    deriving (Eq, Show)

-- | Pure untyped de Bruijn lambda term (no fixpoint constant or probes).
data PTerm
    = PVar Nat
    | PLam PTerm
    | PApp PTerm PTerm
    deriving (Eq, Show)

-- | Shift free de Bruijn variables in a 'PTerm' at or above cutoff @c@ by one.
shiftP :: Nat -> PTerm -> PTerm
shiftP c (PVar x) = PVar (shiftVar c x)
shiftP c (PLam b) = PLam (shiftP (Succ c) b)
shiftP c (PApp f a) = PApp (shiftP c f) (shiftP c a)

-- | Variable substitution helper for 'PTerm'.
substPVar :: PTerm -> Maybe Nat -> PTerm
substPVar s Nothing = s
substPVar _ (Just y) = PVar y

-- | Capture-avoiding substitution of @s@ for de Bruijn variable @c@ in a 'PTerm'.
substP :: Nat -> PTerm -> PTerm -> PTerm
substP c s (PVar x) = substPVar s (thick c x)
substP c s (PLam b) = PLam (substP (Succ c) (shiftP Zero s) b)
substP c s (PApp f a) = PApp (substP c s f) (substP c s a)

-- | Embed a pure 'PTerm' directly into "Data.Lambda.Dependent.LTerm".
ptermToLTerm :: PTerm -> LTerm
ptermToLTerm (PVar x) = LVar x
ptermToLTerm (PLam b) = LLam (ptermToLTerm b)
ptermToLTerm (PApp f a) = LApp (ptermToLTerm f) (ptermToLTerm a)

-- | Standard pure lambda term @I = \x. x@.
pI :: PTerm
pI = PLam (PVar Zero)

-- | Standard pure lambda term @K = \x y. x@.
pK :: PTerm
pK = PLam (PLam (PVar (Succ Zero)))

-- | Standard pure lambda term @K* = \x y. y@.
pKStar :: PTerm
pKStar = PLam (PLam (PVar Zero))

-- | Standard pure lambda term @B = \f g x. f (g x)@.
pB :: PTerm
pB = PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))

-- | Standard pure lambda term @C = \f x y. f y x@.
pC :: PTerm
pC = PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))

-- | Standard pure lambda term @W = \f x. f x x@ (relevant duplication).
pW :: PTerm
pW = PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))

-- | Rosser's @J = \a b c d. a b (a d c)@ (relevant @\lambda I@ basis).
pJ :: PTerm
pJ =
    PLam
        ( PLam
            ( PLam
                ( PLam
                    ( PApp
                        (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar (Succ (Succ Zero))))
                        (PApp (PApp (PVar (Succ (Succ (Succ Zero)))) (PVar Zero)) (PVar (Succ Zero)))
                    )
                )
            )
        )

-- | Standard pure lambda term @S = \x y z. x z (y z)@.
pS :: PTerm
pS =
    PLam
        ( PLam
            ( PLam
                ( PApp
                    (PApp (PVar (Succ (Succ Zero))) (PVar Zero))
                    (PApp (PVar (Succ Zero)) (PVar Zero))
                )
            )
        )

-- | Hilbert proof / combinator term over the @BCI@, @BCK@, @BCIW@, and @SK@ bases.
data HTerm
    = HVar Nat
    | HB
    | HC
    | HI
    | HK
    | HW
    | HS
    | HApp HTerm HTerm
    deriving (Eq, Show)

-- | Shift free hypothesis variables in an 'HTerm' at or above cutoff @c@ by one.
shiftH :: Nat -> HTerm -> HTerm
shiftH c (HVar x) = HVar (shiftVar c x)
shiftH _ HB = HB
shiftH _ HC = HC
shiftH _ HI = HI
shiftH _ HK = HK
shiftH _ HW = HW
shiftH _ HS = HS
shiftH c (HApp f a) = HApp (shiftH c f) (shiftH c a)

-- | Helper for unshifting one de Bruijn variable after 'thick'.
unshiftHVar :: Maybe Nat -> HTerm
unshiftHVar Nothing = HVar Zero
unshiftHVar (Just y) = HVar y

-- | Decrement free hypothesis variables strictly above cutoff @c@ by one.
unshiftH :: Nat -> HTerm -> HTerm
unshiftH c (HVar x) = unshiftHVar (thick c x)
unshiftH _ HB = HB
unshiftH _ HC = HC
unshiftH _ HI = HI
unshiftH _ HK = HK
unshiftH _ HW = HW
unshiftH _ HS = HS
unshiftH c (HApp f a) = HApp (unshiftH c f) (unshiftH c a)

-- | Erase a Hilbert proof term directly into "Data.Combinator.Dependent.CombTerm".
eraseHTerm :: HTerm -> CombTerm
eraseHTerm (HVar x) = CVar x
eraseHTerm HB = CComb CB
eraseHTerm HC = CComb CC
eraseHTerm HI = CComb CI
eraseHTerm HK = CComb CK
eraseHTerm HW = CApp (CApp (CComb CC) (CComb CS)) (CComb CI)
eraseHTerm HS = CComb CS
eraseHTerm (HApp f a) = CApp (eraseHTerm f) (eraseHTerm a)

-- | Expand a Hilbert proof term into its pure lambda term representation.
htermToPTerm :: HTerm -> PTerm
htermToPTerm (HVar x) = PVar x
htermToPTerm HB = PLam (PLam (PLam (PApp (PVar (Succ (Succ Zero))) (PApp (PVar (Succ Zero)) (PVar Zero)))))
htermToPTerm HC = PLam (PLam (PLam (PApp (PApp (PVar (Succ (Succ Zero))) (PVar Zero)) (PVar (Succ Zero)))))
htermToPTerm HI = PLam (PVar Zero)
htermToPTerm HK = PLam (PLam (PVar (Succ Zero)))
htermToPTerm HW = PLam (PLam (PApp (PApp (PVar (Succ Zero)) (PVar Zero)) (PVar Zero)))
htermToPTerm HS =
    PLam
        ( PLam
            ( PLam
                ( PApp
                    (PApp (PVar (Succ (Succ Zero))) (PVar Zero))
                    (PApp (PVar (Succ Zero)) (PVar Zero))
                )
            )
        )
htermToPTerm (HApp f a) = PApp (htermToPTerm f) (htermToPTerm a)

-- | Derived affine identity @I = C K K@ in @BCK@.
hI_BCK :: HTerm
hI_BCK = HApp (HApp HC HK) HK

-- | Derived intuitionistic identity @I = S K K@ in @SK@.
hI_SK :: HTerm
hI_SK = HApp (HApp HS HK) HK

-- | Derived composition @B = S (K S) K@ in @SK@.
hB_SK :: HTerm
hB_SK = HApp (HApp HS (HApp HK HS)) HK

-- | Derived flip @C = S (B B S) (K K)@ in @SK@.
hC_SK :: HTerm
hC_SK = HApp (HApp HS (HApp (HApp hB_SK hB_SK) HS)) (HApp HK HK)

-- | Derived relevant duplication @W = S S (K (S K K))@ in @SK@.
hW_SK :: HTerm
hW_SK = HApp (HApp HS HS) (HApp HK hI_SK)
