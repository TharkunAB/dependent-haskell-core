{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Generic single-sorted de Bruijn syntax and structural commutation laws.

See Note [Single-sorted Desc1 transport].
-}
module DHCore.Dep.Desc1 (
    -- * Generic single-sorted term spine
    Tm1 (..),
    Arg1 (..),

    -- * Shifting and single-variable substitution
    shiftTm1 (..),
    shiftTms1 (..),
    shiftArg1 (..),
    shiftArgs1 (..),
    substVar1 (..),
    substTm1 (..),
    substTms1 (..),
    substArg1 (..),
    substArgs1 (..),

    -- * Simultaneous parameter substitution
    nth1 (..),
    substParams1 (..),
    substParamsList1 (..),
    substParamsArg1 (..),
    substParamsArgs1 (..),

    -- * Five commutation laws
    substShift1,
    substShiftList1,
    shiftShift1,
    shiftShiftList1,
    shiftSubst1,
    shiftSubstList1,
    shiftInst1,
    shiftInstList1,
    substSubst1,
    substSubstList1,

    -- * Parameter substitution laws
    shiftNth1,
    substNth1,
    shiftParams1,
    shiftParamsList1,
    substSubstParams1,
    substSubstParamsList1,
) where

import DHCore.Arith (
    Dich (..),
    LE (..),
    Tri (..),
    dich,
    leShiftVar,
    leSuccR,
    leToLtSucc,
    leTrans,
    ltLeTrans,
    ltSuccR,
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVarE,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
    tri,
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Single-sorted Desc1 transport]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Single-sorted term syntaxes such as "DHCore.Dep.Untyped" ('U') and
"DHCore.Dep.EraseThm.Runtime" ('RTerm') share the same de Bruijn binder
structure: variables, static-payload constructor tags, direct term fields,
lists of terms, and fields under one or more binders.

'Tm1' encodes that structure as a plain first-order algebraic datatype with no
arrow-kinded type variables (avoiding the @TyVarTrap@ interface constraint).
Each concrete syntax keeps its public datatype, constructors, and derived
instances unchanged, and transports all seven commutation law families through
three small structural homomorphisms ('fromTo', 'toShift', 'toSubst', plus
'toSubstParams' when needed). This retires @scripts/GenDep/Untyped.hs@ with
zero downstream source churn.
-}

-- | A generic single-sorted term with constructor tags of type @tag@.
data Tm1 tag
    = DVar Nat
    | DCon tag (List (Arg1 tag))
    deriving (Eq, Show)

-- | A single constructor field: direct term, list of terms, or under one binder.
data Arg1 tag
    = AOne (Tm1 tag)
    | AMany (List (Tm1 tag))
    | AUnder (Arg1 tag)
    deriving (Eq, Show)

-- | Shift variables at or above cutoff @c@ by one.
shiftTm1 :: forall {tag}. Nat -> Tm1 tag -> Tm1 tag
shiftTm1 c (DVar x) = DVar (shiftVar c x)
shiftTm1 c (DCon tag args) = DCon tag (shiftArgs1 c args)

-- | 'shiftTm1' on each term of a list.
shiftTms1 :: forall {tag}. Nat -> List (Tm1 tag) -> List (Tm1 tag)
shiftTms1 _ [] = []
shiftTms1 c (t : ts) = shiftTm1 c t : shiftTms1 c ts

-- | 'shiftTm1' on one constructor field.
shiftArg1 :: forall {tag}. Nat -> Arg1 tag -> Arg1 tag
shiftArg1 c (AOne t) = AOne (shiftTm1 c t)
shiftArg1 c (AMany ts) = AMany (shiftTms1 c ts)
shiftArg1 c (AUnder a) = AUnder (shiftArg1 (Succ c) a)

-- | 'shiftArg1' on each constructor field of a list.
shiftArgs1 :: forall {tag}. Nat -> List (Arg1 tag) -> List (Arg1 tag)
shiftArgs1 _ [] = []
shiftArgs1 c (a : as) = shiftArg1 c a : shiftArgs1 c as

-- | Substitute at one variable occurrence.
substVar1 :: forall {tag}. Tm1 tag -> Maybe Nat -> Tm1 tag
substVar1 s Nothing = s
substVar1 _ (Just y) = DVar y

-- | Substitute @s@ for index @c@ and close the gap at @c@.
substTm1 :: forall {tag}. Nat -> Tm1 tag -> Tm1 tag -> Tm1 tag
substTm1 c s (DVar x) = substVar1 s (thick c x)
substTm1 c s (DCon tag args) = DCon tag (substArgs1 c s args)

-- | 'substTm1' on each term of a list.
substTms1 :: forall {tag}. Nat -> Tm1 tag -> List (Tm1 tag) -> List (Tm1 tag)
substTms1 _ _ [] = []
substTms1 c s (t : ts) = substTm1 c s t : substTms1 c s ts

-- | 'substTm1' on one constructor field.
substArg1 :: forall {tag}. Nat -> Tm1 tag -> Arg1 tag -> Arg1 tag
substArg1 c s (AOne t) = AOne (substTm1 c s t)
substArg1 c s (AMany ts) = AMany (substTms1 c s ts)
substArg1 c s (AUnder a) = AUnder (substArg1 (Succ c) (shiftTm1 Zero s) a)

-- | 'substArg1' on each constructor field of a list.
substArgs1 :: forall {tag}. Nat -> Tm1 tag -> List (Arg1 tag) -> List (Arg1 tag)
substArgs1 _ _ [] = []
substArgs1 c s (a : as) = substArg1 c s a : substArgs1 c s as

-- | The element at position @i@, or the fallback term @def@ when out of range.
nth1 :: forall {tag}. Tm1 tag -> List (Tm1 tag) -> Nat -> Tm1 tag
nth1 def [] _ = def
nth1 _ (a : _) Zero = a
nth1 def (_ : as) (Succ i) = nth1 def as i

-- | Simultaneous parameter substitution with out-of-range fallback @def@.
substParams1 :: forall {tag}. Tm1 tag -> List (Tm1 tag) -> Tm1 tag -> Tm1 tag
substParams1 def us (DVar x) = nth1 def us x
substParams1 def us (DCon tag args) = DCon tag (substParamsArgs1 def us args)

-- | 'substParams1' on each term of a list.
substParamsList1 :: forall {tag}. Tm1 tag -> List (Tm1 tag) -> List (Tm1 tag) -> List (Tm1 tag)
substParamsList1 _ _ [] = []
substParamsList1 def us (t : ts) = substParams1 def us t : substParamsList1 def us ts

-- | 'substParams1' on one constructor field.
substParamsArg1 :: forall {tag}. Tm1 tag -> List (Tm1 tag) -> Arg1 tag -> Arg1 tag
substParamsArg1 def us (AOne t) = AOne (substParams1 def us t)
substParamsArg1 def us (AMany ts) = AMany (substParamsList1 def us ts)
substParamsArg1 def us (AUnder a) = AUnder (substParamsArg1 def (DVar Zero : shiftTms1 Zero us) a)

-- | 'substParamsArg1' on each constructor field of a list.
substParamsArgs1 :: forall {tag}. Tm1 tag -> List (Tm1 tag) -> List (Arg1 tag) -> List (Arg1 tag)
substParamsArgs1 _ _ [] = []
substParamsArgs1 def us (a : as) = substParamsArg1 def us a : substParamsArgs1 def us as

-- ---------------------------------------------------------------------------
-- 1. substShift
-- ---------------------------------------------------------------------------

-- | A substitution at a fresh variable cancels a shift.
substShift1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (t :: Tm1 tag) ->
    substTm1 c s (shiftTm1 c t) :~: t
substShift1 c _ (DVar x) = case thickShiftVar c x of Refl -> Refl
substShift1 c s (DCon _ args) = case substShiftArgs1 c s args of Refl -> Refl

-- | 'substShift1' on each term of a list.
substShiftList1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (ts :: List (Tm1 tag)) ->
    substTms1 c s (shiftTms1 c ts) :~: ts
substShiftList1 _ _ [] = Refl
substShiftList1 c s (t : ts) = case substShift1 c s t of
    Refl -> case substShiftList1 c s ts of Refl -> Refl

substShiftArg1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (a :: Arg1 tag) ->
    substArg1 c s (shiftArg1 c a) :~: a
substShiftArg1 c s (AOne t) = case substShift1 c s t of Refl -> Refl
substShiftArg1 c s (AMany ts) = case substShiftList1 c s ts of Refl -> Refl
substShiftArg1 c s (AUnder a) = case substShiftArg1 (Succ c) (shiftTm1 Zero s) a of Refl -> Refl

substShiftArgs1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (as :: List (Arg1 tag)) ->
    substArgs1 c s (shiftArgs1 c as) :~: as
substShiftArgs1 _ _ [] = Refl
substShiftArgs1 c s (a : as) = case substShiftArg1 c s a of
    Refl -> case substShiftArgs1 c s as of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 2. shiftShift
-- ---------------------------------------------------------------------------

-- | Two shifts commute: for @i <= c@.
shiftShift1 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: Tm1 tag) ->
    shiftTm1 (Succ c) (shiftTm1 i t) :~: shiftTm1 i (shiftTm1 c t)
shiftShift1 le (DVar x) = case shiftVarShiftVarE le x of Refl -> Refl
shiftShift1 le (DCon _ args) = case shiftShiftArgs1 le args of Refl -> Refl

-- | 'shiftShift1' on each term of a list.
shiftShiftList1 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (ts :: List (Tm1 tag)) ->
    shiftTms1 (Succ c) (shiftTms1 i ts) :~: shiftTms1 i (shiftTms1 c ts)
shiftShiftList1 _ [] = Refl
shiftShiftList1 le (t : ts) = case shiftShift1 le t of
    Refl -> case shiftShiftList1 le ts of Refl -> Refl

shiftShiftArg1 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (a :: Arg1 tag) ->
    shiftArg1 (Succ c) (shiftArg1 i a) :~: shiftArg1 i (shiftArg1 c a)
shiftShiftArg1 le (AOne t) = case shiftShift1 le t of Refl -> Refl
shiftShiftArg1 le (AMany ts) = case shiftShiftList1 le ts of Refl -> Refl
shiftShiftArg1 le (AUnder a) = case shiftShiftArg1 (LESucc le) a of Refl -> Refl

shiftShiftArgs1 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (as :: List (Arg1 tag)) ->
    shiftArgs1 (Succ c) (shiftArgs1 i as) :~: shiftArgs1 i (shiftArgs1 c as)
shiftShiftArgs1 _ [] = Refl
shiftShiftArgs1 le (a : as) = case shiftShiftArg1 le a of
    Refl -> case shiftShiftArgs1 le as of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 3. shiftSubst
-- ---------------------------------------------------------------------------

shiftSubstVar1 ::
    forall {tag}.
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Tm1 tag) ->
    Tri x c ->
    Dich i x ->
    substVar1 (shiftTm1 i s) (thick (Succ c) (shiftVar i x)) :~: shiftTm1 i (substVar1 s (thick c x))
shiftSubstVar1 x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of Refl -> Refl
shiftSubstVar1 x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of Refl -> Refl
shiftSubstVar1 _ i c le _ (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of Refl -> Refl
shiftSubstVar1 _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubst1 ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) ->
    substTm1 (Succ c) (shiftTm1 i s) (shiftTm1 i t) :~: shiftTm1 i (substTm1 c s t)
shiftSubst1 i c le s (DVar x) = shiftSubstVar1 x i c le s (tri x c) (dich i x)
shiftSubst1 i c le s (DCon _ args) = case shiftSubstArgs1 i c le s args of Refl -> Refl

-- | 'shiftSubst1' on each term of a list.
shiftSubstList1 ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Tm1 tag) (ts :: List (Tm1 tag)) ->
    substTms1 (Succ c) (shiftTm1 i s) (shiftTms1 i ts) :~: shiftTms1 i (substTms1 c s ts)
shiftSubstList1 _ _ _ _ [] = Refl
shiftSubstList1 i c le s (t : ts) = case shiftSubst1 i c le s t of
    Refl -> case shiftSubstList1 i c le s ts of Refl -> Refl

shiftSubstArg1 ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Tm1 tag) (a :: Arg1 tag) ->
    substArg1 (Succ c) (shiftTm1 i s) (shiftArg1 i a) :~: shiftArg1 i (substArg1 c s a)
shiftSubstArg1 i c le s (AOne t) = case shiftSubst1 i c le s t of Refl -> Refl
shiftSubstArg1 i c le s (AMany ts) = case shiftSubstList1 i c le s ts of Refl -> Refl
shiftSubstArg1 i c le s (AUnder a) = case shiftShift1 (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstArg1 (Succ i) (Succ c) (LESucc le) (shiftTm1 Zero s) a of Refl -> Refl

shiftSubstArgs1 ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Tm1 tag) (as :: List (Arg1 tag)) ->
    substArgs1 (Succ c) (shiftTm1 i s) (shiftArgs1 i as) :~: shiftArgs1 i (substArgs1 c s as)
shiftSubstArgs1 _ _ _ _ [] = Refl
shiftSubstArgs1 i c le s (a : as) = case shiftSubstArg1 i c le s a of
    Refl -> case shiftSubstArgs1 i c le s as of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 4. shiftInst
-- ---------------------------------------------------------------------------

shiftInstVar1 ::
    forall {tag}.
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Tm1 tag) ->
    Tri x j ->
    shiftTm1 c (substVar1 t (thick j x)) :~: substVar1 (shiftTm1 c t) (thick j (shiftVar (Succ c) x))
shiftInstVar1 x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of Refl -> Refl
shiftInstVar1 _ j c le _ (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of Refl -> Refl
shiftInstVar1 _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInst1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Tm1 tag) (b :: Tm1 tag) ->
    shiftTm1 c (substTm1 j t b) :~: substTm1 j (shiftTm1 c t) (shiftTm1 (Succ c) b)
shiftInst1 j c le t (DVar x) = shiftInstVar1 x j c le t (tri x j)
shiftInst1 j c le t (DCon _ args) = case shiftInstArgs1 j c le t args of Refl -> Refl

-- | 'shiftInst1' on each term of a list.
shiftInstList1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Tm1 tag) (bs :: List (Tm1 tag)) ->
    shiftTms1 c (substTms1 j t bs) :~: substTms1 j (shiftTm1 c t) (shiftTms1 (Succ c) bs)
shiftInstList1 _ _ _ _ [] = Refl
shiftInstList1 j c le t (b : bs) = case shiftInst1 j c le t b of
    Refl -> case shiftInstList1 j c le t bs of Refl -> Refl

shiftInstArg1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Tm1 tag) (a :: Arg1 tag) ->
    shiftArg1 c (substArg1 j t a) :~: substArg1 j (shiftTm1 c t) (shiftArg1 (Succ c) a)
shiftInstArg1 j c le t (AOne b) = case shiftInst1 j c le t b of Refl -> Refl
shiftInstArg1 j c le t (AMany bs) = case shiftInstList1 j c le t bs of Refl -> Refl
shiftInstArg1 j c le t (AUnder a) = case shiftShift1 (LEZero :: LE Zero c) t of
    Refl -> case shiftInstArg1 (Succ j) (Succ c) (LESucc le) (shiftTm1 Zero t) a of Refl -> Refl

shiftInstArgs1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Tm1 tag) (as :: List (Arg1 tag)) ->
    shiftArgs1 c (substArgs1 j t as) :~: substArgs1 j (shiftTm1 c t) (shiftArgs1 (Succ c) as)
shiftInstArgs1 _ _ _ _ [] = Refl
shiftInstArgs1 j c le t (a : as) = case shiftInstArg1 j c le t a of
    Refl -> case shiftInstArgs1 j c le t as of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 5. substSubst
-- ---------------------------------------------------------------------------

substSubstAbove1 ::
    forall {tag}.
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) ->
    LE j y ->
    Tri y c ->
    substTm1 c s (DVar y)
        :~: substTm1 j (substTm1 c s t) (substVar1 (shiftTm1 j s) (thick (Succ c) (Succ y)))
substSubstAbove1 y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of Refl -> Refl
substSubstAbove1 _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case substShift1 j (substTm1 c s t) s of Refl -> Refl
substSubstAbove1 _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of Refl -> Refl

substSubstVar1 ::
    forall {tag}.
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) ->
    Tri x j ->
    substTm1 c s (substVar1 t (thick j x))
        :~: substTm1 j (substTm1 c s t) (substVar1 (shiftTm1 j s) (thick (Succ c) x))
substSubstVar1 x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of Refl -> Refl
substSubstVar1 _ j c le _ _ (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of Refl -> Refl
substSubstVar1 _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAbove1 y j c le s t jy (tri y c)

-- | Two substitutions commute: for @j <= c@.
substSubst1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) (b :: Tm1 tag) ->
    substTm1 c s (substTm1 j t b)
        :~: substTm1 j (substTm1 c s t) (substTm1 (Succ c) (shiftTm1 j s) b)
substSubst1 j c le s t (DVar x) = substSubstVar1 x j c le s t (tri x j)
substSubst1 j c le s t (DCon _ args) = case substSubstArgs1 j c le s t args of Refl -> Refl

-- | 'substSubst1' on each term of a list.
substSubstList1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) (bs :: List (Tm1 tag)) ->
    substTms1 c s (substTms1 j t bs)
        :~: substTms1 j (substTm1 c s t) (substTms1 (Succ c) (shiftTm1 j s) bs)
substSubstList1 _ _ _ _ _ [] = Refl
substSubstList1 j c le s t (b : bs) = case substSubst1 j c le s t b of
    Refl -> case substSubstList1 j c le s t bs of Refl -> Refl

substSubstArg1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) (a :: Arg1 tag) ->
    substArg1 c s (substArg1 j t a)
        :~: substArg1 j (substTm1 c s t) (substArg1 (Succ c) (shiftTm1 j s) a)
substSubstArg1 j c le s t (AOne b) = case substSubst1 j c le s t b of Refl -> Refl
substSubstArg1 j c le s t (AMany bs) = case substSubstList1 j c le s t bs of Refl -> Refl
substSubstArg1 j c le s t (AUnder a) = case shiftSubst1 Zero c LEZero s t of
    Refl -> case shiftShift1 (LEZero :: LE Zero j) s of
        Refl -> case substSubstArg1 (Succ j) (Succ c) (LESucc le) (shiftTm1 Zero s) (shiftTm1 Zero t) a of
            Refl -> Refl

substSubstArgs1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) (as :: List (Arg1 tag)) ->
    substArgs1 c s (substArgs1 j t as)
        :~: substArgs1 j (substTm1 c s t) (substArgs1 (Succ c) (shiftTm1 j s) as)
substSubstArgs1 _ _ _ _ _ [] = Refl
substSubstArgs1 j c le s t (a : as) = case substSubstArg1 j c le s t a of
    Refl -> case substSubstArgs1 j c le s t as of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 6. Parameter substitution laws (for closed fallback @def@)
-- ---------------------------------------------------------------------------

-- | A shift moves into 'nth1' when the fallback @def@ is closed.
shiftNth1 ::
    forall {tag} (def :: Tm1 tag).
    foreach (c :: Nat) ->
    shiftTm1 c def :~: def ->
    foreach (as :: List (Tm1 tag)) (i :: Nat) ->
    shiftTm1 c (nth1 def as i) :~: nth1 def (shiftTms1 c as) i
shiftNth1 _ shDef [] _ = shDef
shiftNth1 _ _ (_ : _) Zero = Refl
shiftNth1 c shDef (_ : as) (Succ i) = shiftNth1 c shDef as i

-- | A substitution moves into 'nth1' when the fallback @def@ is closed.
substNth1 ::
    forall {tag} (def :: Tm1 tag).
    foreach (c :: Nat) (s :: Tm1 tag) ->
    substTm1 c s def :~: def ->
    foreach (as :: List (Tm1 tag)) (i :: Nat) ->
    substTm1 c s (nth1 def as i) :~: nth1 def (substTms1 c s as) i
substNth1 _ _ suDef [] _ = suDef
substNth1 _ _ _ (_ : _) Zero = Refl
substNth1 c s suDef (_ : as) (Succ i) = substNth1 c s suDef as i

-- | A shift moves into simultaneous parameter substitution.
shiftParams1 ::
    forall {tag} (def :: Tm1 tag).
    (foreach (k :: Nat) -> shiftTm1 k def :~: def) ->
    foreach (c :: Nat) (us :: List (Tm1 tag)) (t :: Tm1 tag) ->
    shiftTm1 c (substParams1 def us t) :~: substParams1 def (shiftTms1 c us) t
shiftParams1 shDef c us (DVar x) = shiftNth1 c (shDef c) us x
shiftParams1 shDef c us (DCon _ args) = case shiftParamsArgs1 shDef c us args of Refl -> Refl

-- | 'shiftParams1' on each term of a list.
shiftParamsList1 ::
    forall {tag} (def :: Tm1 tag).
    (foreach (k :: Nat) -> shiftTm1 k def :~: def) ->
    foreach (c :: Nat) (us :: List (Tm1 tag)) (ts :: List (Tm1 tag)) ->
    shiftTms1 c (substParamsList1 def us ts) :~: substParamsList1 def (shiftTms1 c us) ts
shiftParamsList1 _ _ _ [] = Refl
shiftParamsList1 shDef c us (t : ts) = case shiftParams1 shDef c us t of
    Refl -> case shiftParamsList1 shDef c us ts of Refl -> Refl

shiftParamsArg1 ::
    forall {tag} (def :: Tm1 tag).
    (foreach (k :: Nat) -> shiftTm1 k def :~: def) ->
    foreach (c :: Nat) (us :: List (Tm1 tag)) (a :: Arg1 tag) ->
    shiftArg1 c (substParamsArg1 def us a) :~: substParamsArg1 def (shiftTms1 c us) a
shiftParamsArg1 shDef c us (AOne t) = case shiftParams1 shDef c us t of Refl -> Refl
shiftParamsArg1 shDef c us (AMany ts) = case shiftParamsList1 shDef c us ts of Refl -> Refl
shiftParamsArg1 shDef c us (AUnder a) = case shiftShiftList1 (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsArg1 shDef (Succ c) (DVar Zero : shiftTms1 Zero us) a of Refl -> Refl

shiftParamsArgs1 ::
    forall {tag} (def :: Tm1 tag).
    (foreach (k :: Nat) -> shiftTm1 k def :~: def) ->
    foreach (c :: Nat) (us :: List (Tm1 tag)) (as :: List (Arg1 tag)) ->
    shiftArgs1 c (substParamsArgs1 def us as) :~: substParamsArgs1 def (shiftTms1 c us) as
shiftParamsArgs1 _ _ _ [] = Refl
shiftParamsArgs1 shDef c us (a : as) = case shiftParamsArg1 shDef c us a of
    Refl -> case shiftParamsArgs1 shDef c us as of Refl -> Refl

-- | A substitution moves into simultaneous parameter substitution.
substSubstParams1 ::
    forall {tag} (def :: Tm1 tag).
    (foreach (k :: Nat) (r :: Tm1 tag) -> substTm1 k r def :~: def) ->
    foreach (c :: Nat) (s :: Tm1 tag) (us :: List (Tm1 tag)) (t :: Tm1 tag) ->
    substTm1 c s (substParams1 def us t) :~: substParams1 def (substTms1 c s us) t
substSubstParams1 suDef c s us (DVar x) = substNth1 c s (suDef c s) us x
substSubstParams1 suDef c s us (DCon _ args) = case substSubstParamsArgs1 suDef c s us args of Refl -> Refl

-- | 'substSubstParams1' on each term of a list.
substSubstParamsList1 ::
    forall {tag} (def :: Tm1 tag).
    (foreach (k :: Nat) (r :: Tm1 tag) -> substTm1 k r def :~: def) ->
    foreach (c :: Nat) (s :: Tm1 tag) (us :: List (Tm1 tag)) (ts :: List (Tm1 tag)) ->
    substTms1 c s (substParamsList1 def us ts) :~: substParamsList1 def (substTms1 c s us) ts
substSubstParamsList1 _ _ _ _ [] = Refl
substSubstParamsList1 suDef c s us (t : ts) = case substSubstParams1 suDef c s us t of
    Refl -> case substSubstParamsList1 suDef c s us ts of Refl -> Refl

substSubstParamsArg1 ::
    forall {tag} (def :: Tm1 tag).
    (foreach (k :: Nat) (r :: Tm1 tag) -> substTm1 k r def :~: def) ->
    foreach (c :: Nat) (s :: Tm1 tag) (us :: List (Tm1 tag)) (a :: Arg1 tag) ->
    substArg1 c s (substParamsArg1 def us a) :~: substParamsArg1 def (substTms1 c s us) a
substSubstParamsArg1 suDef c s us (AOne t) = case substSubstParams1 suDef c s us t of Refl -> Refl
substSubstParamsArg1 suDef c s us (AMany ts) = case substSubstParamsList1 suDef c s us ts of Refl -> Refl
substSubstParamsArg1 suDef c s us (AUnder a) = case shiftSubstList1 Zero c LEZero s us of
    Refl -> case substSubstParamsArg1 suDef (Succ c) (shiftTm1 Zero s) (DVar Zero : shiftTms1 Zero us) a of
        Refl -> Refl

substSubstParamsArgs1 ::
    forall {tag} (def :: Tm1 tag).
    (foreach (k :: Nat) (r :: Tm1 tag) -> substTm1 k r def :~: def) ->
    foreach (c :: Nat) (s :: Tm1 tag) (us :: List (Tm1 tag)) (as :: List (Arg1 tag)) ->
    substArgs1 c s (substParamsArgs1 def us as) :~: substParamsArgs1 def (substTms1 c s us) as
substSubstParamsArgs1 _ _ _ _ [] = Refl
substSubstParamsArgs1 suDef c s us (a : as) = case substSubstParamsArg1 suDef c s us a of
    Refl -> case substSubstParamsArgs1 suDef c s us as of Refl -> Refl
