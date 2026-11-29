{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Order facts on natural numbers, and the behaviour of 'thick' and
'shiftVar' on each side of a cutoff.

See Note [Variable lemmas by comparison].
-}
module DHCore.Arith (
    Le (..),
    ltSuccR (..),
    leSuccR (..),
    leTrans (..),
    ltLeTrans (..),
    leLtTrans (..),
    ltToLe (..),
    leToLtSucc (..),
    leShiftVar (..),
    Tri (..),
    tri (..),
    Dich (..),
    dich (..),
    thickLt (..),
    thickEq (..),
    thickGt (..),
    shiftVarLt (..),
    shiftVarGe (..),
) where

import DHCore.Type (shiftVar, thick)
import DHCore.Typing (Lt (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- Note [Variable lemmas by comparison]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lemmas about 'DHCore.Type.shiftTy' and 'DHCore.Type.substTy' reduce, at
a type variable, to facts about 'thick' and 'shiftVar'. A direct induction on
the variable and the cutoff does not work well, because the results are
wrapped in 'thickSucc' at each step. Instead, each variable case compares the
variable with the cutoffs ('tri' and 'dich'), and rewrites 'thick' and
'shiftVar' with one lemma for each side of a cutoff ('thickLt', 'thickEq',
'thickGt', 'shiftVarLt' and 'shiftVarGe'). This is the usual proof by cases
of the de Bruijn lemmas in TAPL, chapter 6.
-}

-- | @Le i c@ is evidence that @i <= c@.
type Le :: Nat -> Nat -> Type
data Le i c where
    LeZero :: Le Zero c
    LeSucc :: Le i c -> Le (Succ i) (Succ c)

-- | @x < n@ gives @x < n + 1@.
ltSuccR :: Lt x n -> Lt x (Succ n)
ltSuccR LtZero = LtZero
ltSuccR (LtSucc p) = LtSucc (ltSuccR p)

-- | @x <= y@ gives @x <= y + 1@.
leSuccR :: Le x y -> Le x (Succ y)
leSuccR LeZero = LeZero
leSuccR (LeSucc p) = LeSucc (leSuccR p)

-- | Transitivity of @<=@.
leTrans :: Le a b -> Le b c -> Le a c
leTrans LeZero _ = LeZero
leTrans (LeSucc p) (LeSucc q) = LeSucc (leTrans p q)

-- | @x < j@ and @j <= c@ give @x < c@.
ltLeTrans :: Lt x j -> Le j c -> Lt x c
ltLeTrans LtZero (LeSucc _) = LtZero
ltLeTrans (LtSucc p) (LeSucc q) = LtSucc (ltLeTrans p q)

-- | @x <= y@ and @y < z@ give @x < z@.
leLtTrans :: Le x y -> Lt y z -> Lt x z
leLtTrans LeZero LtZero = LtZero
leLtTrans LeZero (LtSucc _) = LtZero
leLtTrans (LeSucc p) (LtSucc q) = LtSucc (leLtTrans p q)

-- | @x < y@ gives @x <= y@.
ltToLe :: Lt x y -> Le x y
ltToLe LtZero = LeZero
ltToLe (LtSucc p) = LeSucc (ltToLe p)

-- | @x <= y@ gives @x < y + 1@.
leToLtSucc :: Le x y -> Lt x (Succ y)
leToLtSucc LeZero = LtZero
leToLtSucc (LeSucc p) = LtSucc (leToLtSucc p)

-- | A shift never moves a variable down.
leShiftVar :: foreach (c :: Nat) (x :: Nat) -> Le x (shiftVar c x)
leShiftVar Zero Zero = LeZero
leShiftVar Zero (Succ x) = LeSucc (leShiftVar Zero x)
leShiftVar (Succ _) Zero = LeZero
leShiftVar (Succ c) (Succ x) = LeSucc (leShiftVar c x)

{- | The comparison of a variable @x@ with a cutoff @c@ in three cases. The
third case gives the predecessor of @x@, which 'thick' returns, as a
retained field.
-}
type Tri :: Nat -> Nat -> Type
data Tri x c where
    TriLt :: Lt x c -> Tri x c
    TriEq :: Tri c c
    TriGt :: foreach (y :: Nat) -> Le c y -> Tri (Succ y) c

-- | Compare a variable with a cutoff.
tri :: foreach (x :: Nat) (c :: Nat) -> Tri x c
tri Zero Zero = TriEq
tri Zero (Succ _) = TriLt LtZero
tri (Succ y) Zero = TriGt y LeZero
tri (Succ x) (Succ c) = case tri x c of
    TriLt p -> TriLt (LtSucc p)
    TriEq -> TriEq
    TriGt y p -> TriGt (Succ y) (LeSucc p)

-- | The comparison of a variable @x@ with a cutoff @c@ in two cases.
type Dich :: Nat -> Nat -> Type
data Dich x c where
    Below :: Lt x c -> Dich x c
    AtOrAbove :: Le c x -> Dich x c

-- | Compare a variable with a cutoff.
dich :: foreach (x :: Nat) (c :: Nat) -> Dich x c
dich _ Zero = AtOrAbove LeZero
dich Zero (Succ _) = Below LtZero
dich (Succ x) (Succ c) = case dich x c of
    Below p -> Below (LtSucc p)
    AtOrAbove p -> AtOrAbove (LeSucc p)

-- | Below the cutoff, 'thick' keeps the variable.
thickLt :: Lt x c -> thick c x :~: Just x
thickLt LtZero = Refl
thickLt (LtSucc p) = case thickLt p of
    Refl -> Refl

-- | At the cutoff, 'thick' removes the variable.
thickEq :: foreach (c :: Nat) -> thick c c :~: Nothing
thickEq Zero = Refl
thickEq (Succ c) = case thickEq c of
    Refl -> Refl

-- | Above the cutoff, 'thick' moves the variable down.
thickGt :: Le c y -> thick c (Succ y) :~: Just y
thickGt LeZero = Refl
thickGt (LeSucc p) = case thickGt p of
    Refl -> Refl

-- | Below the cutoff, 'shiftVar' keeps the variable.
shiftVarLt :: Lt x c -> shiftVar c x :~: x
shiftVarLt LtZero = Refl
shiftVarLt (LtSucc p) = case shiftVarLt p of
    Refl -> Refl

-- | At or above the cutoff, 'shiftVar' moves the variable up.
shiftVarGe :: Le c x -> shiftVar c x :~: Succ x
shiftVarGe LeZero = Refl
shiftVarGe (LeSucc p) = case shiftVarGe p of
    Refl -> Refl
