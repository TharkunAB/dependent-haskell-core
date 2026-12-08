{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Generic four-variable-sort de Bruijn syntax, commutation laws, freshness,
and decidable syntactic equality for "DHCore.Dep.Syntax".

See Note [Multi-sorted Desc transport].
-}
module DHCore.Dep.Desc (
    -- * Generic four-variable-sort term spine
    VarSort (..),
    Tm4 (..),
    Arg4 (..),
    Repl4 (..),
    pick4 (..),

    -- * Shifting and single-variable substitution
    shiftTm4 (..),
    shiftTms4 (..),
    shiftArg4 (..),
    shiftArgs4 (..),
    shiftRepl4 (..),
    substVar4 (..),
    substTm4 (..),
    substTms4 (..),
    substArg4 (..),
    substArgs4 (..),
    substRepl4 (..),

    -- * Five commutation laws
    pickShift4,
    pickSubst4,
    substShift4,
    substShiftList4,
    substShiftRepl4,
    shiftShift4,
    shiftShiftList4,
    shiftShiftRepl4,
    shiftSubst4,
    shiftSubstList4,
    shiftSubstRepl4,
    shiftInst4,
    shiftInstList4,
    shiftInstRepl4,
    substSubst4,
    substSubstList4,
    substSubstRepl4,

    -- * Decidable syntactic equality
    eqVarSort,
    eqTm4,
    eqTms4,
    eqArg4,
    eqArgs4,

    -- * Generic freshness judgment and lemmas
    Thicked4 (..),
    ThickNeq4 (..),
    FreshTm4 (..),
    FreshArgs4 (..),
    FreshArg4 (..),
    FreshTms4 (..),
    FreshRepl4 (..),
    FreshDecision4 (..),
    neqShift4,
    neqShifted4,
    neqThick4,
    neqPred4,
    thickNeqZero4,
    thickNeqSucc4,
    thickNeq4,
    adjacentShiftVar4,
    adjacentShift4,
    adjacentShiftList4,
    freshShift4,
    freshShiftList4,
    freshShiftRepl4,
    freshIndep4,
    freshIndepList4,
    freshShifted4,
    freshShiftedList4,
    freshSubst4,
    freshSubstList4,
    freshIndex4 (..),
    freshBoth4 (..),
    freshFlag4 (..),
    freshFlagList4 (..),
    freshFlagArg4 (..),
    freshFlagArgs4 (..),
    indexDecision4,
    freshDecision4,
    freshDecisionList4,
    unsubstFresh4,
    unsubstFreshList4,
    freshTm4Size,
    freshTms4Size,
    freshArg4Size,
    freshArgs4Size,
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
import DHCore.Type (decEqNat, maybeSucc (..), shiftVar (..), thick (..))
import Data.Decision (Dec (..), absurd)
import Data.Kind (Type)
import Data.List.Thinning.Dependent (shiftVarMonoLtE, thickLtE)
import Data.Nat.Dependent (LTNat, Nat (..))
import Data.Nat.Order.Dependent (Neq (..), invLTSucc, ltZeroSucc)
import qualified Data.Nat.Order.Dependent as Ord
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Multi-sorted Desc transport]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The six mutually recursive sorts of "DHCore.Dep.Syntax" ('Kind', 'Ty', 'Co',
'RCo', 'RArg', 'Expr') share one de Bruijn namespace with four variable-bearing
sorts ('VTy', 'VCo', 'VRCo', 'VEx'). 'Tm4' and 'Arg4' encode all six sorts in
one plain first-order algebraic datatype with no arrow-kinded type variables
(preserving 0 hits in the exact @TyVarTrap@ interface audit).

Because Haskell pattern synonyms cannot appear at the type level (GHC-10969),
cannot bundle in @Ty (..)@ imports (GHC-76037), and cannot sit on retained
@foreach@ LHS equations (GHC-83605), "DHCore.Dep.Syntax" keeps its concrete
datatypes and operations unchanged. All structural proofs in "DHCore.Dep.Lemmas",
"DHCore.Dep.Eq", "DHCore.Dep.Fresh", and "DHCore.Dep.Params" prove once here on
'Tm4' and transport through small view homomorphisms in "DHCore.Dep.Syntax.Desc",
retiring @scripts/GenDep/{Lemmas,Fresh,Params}.hs@ with zero downstream proof
churn.
-}

-- | The variable-bearing sorts in "DHCore.Dep.Syntax".
data VarSort = VTy | VCo | VRCo | VEx | VSizeOrd | VSizeSub
    deriving (Eq, Show)

-- | A generic four-variable-sort term with static-payload constructor tags @tag@.
data Tm4 tag
    = DVar VarSort Nat
    | DCon tag (List (Arg4 tag))

-- | One constructor field: direct term, list of terms, or under one binder.
data Arg4 tag
    = AOne (Tm4 tag)
    | AMany (List (Tm4 tag))
    | AUnder (Arg4 tag)

-- | Simultaneous replacement record across all variable sorts.
data Repl4 tag = Repl4 (Tm4 tag) (Tm4 tag) (Tm4 tag) (Tm4 tag) (Tm4 tag) (Tm4 tag)

-- | Select the replacement for one variable sort.
pick4 :: forall {tag}. VarSort -> Repl4 tag -> Tm4 tag
pick4 VTy (Repl4 t _ _ _ _ _) = t
pick4 VCo (Repl4 _ co _ _ _ _) = co
pick4 VRCo (Repl4 _ _ rco _ _ _) = rco
pick4 VEx (Repl4 _ _ _ e _ _) = e
pick4 VSizeOrd (Repl4 _ _ _ _ so _) = so
pick4 VSizeSub (Repl4 _ _ _ _ _ ss) = ss

-- | Shift variables at or above cutoff @c@ by one.
shiftTm4 :: forall {tag}. Nat -> Tm4 tag -> Tm4 tag
shiftTm4 c (DVar v x) = DVar v (shiftVar c x)
shiftTm4 c (DCon tag args) = DCon tag (shiftArgs4 c args)

-- | 'shiftTm4' on each term of a list.
shiftTms4 :: forall {tag}. Nat -> List (Tm4 tag) -> List (Tm4 tag)
shiftTms4 _ [] = []
shiftTms4 c (t : ts) = shiftTm4 c t : shiftTms4 c ts

-- | 'shiftTm4' on one constructor field.
shiftArg4 :: forall {tag}. Nat -> Arg4 tag -> Arg4 tag
shiftArg4 c (AOne t) = AOne (shiftTm4 c t)
shiftArg4 c (AMany ts) = AMany (shiftTms4 c ts)
shiftArg4 c (AUnder a) = AUnder (shiftArg4 (Succ c) a)

-- | 'shiftArg4' on each constructor field of a list.
shiftArgs4 :: forall {tag}. Nat -> List (Arg4 tag) -> List (Arg4 tag)
shiftArgs4 _ [] = []
shiftArgs4 c (a : as) = shiftArg4 c a : shiftArgs4 c as

-- | 'shiftTm4' on each replacement slot.
shiftRepl4 :: forall {tag}. Nat -> Repl4 tag -> Repl4 tag
shiftRepl4 c (Repl4 t co rco e so ss) = Repl4 (shiftTm4 c t) (shiftTm4 c co) (shiftTm4 c rco) (shiftTm4 c e) (shiftTm4 c so) (shiftTm4 c ss)

{- | Substitute at one variable occurrence. Matches the thickened index before
the replacement so substitution at a fresh variable reduces for an unknown
replacement.
-}
substVar4 :: forall {tag}. VarSort -> Repl4 tag -> Maybe Nat -> Tm4 tag
substVar4 v _ (Just y) = DVar v y
substVar4 v r Nothing = pick4 v r

-- | Substitute @r@ for index @c@ and close the gap at @c@.
substTm4 :: forall {tag}. Nat -> Repl4 tag -> Tm4 tag -> Tm4 tag
substTm4 c r (DVar v x) = substVar4 v r (thick c x)
substTm4 c r (DCon tag args) = DCon tag (substArgs4 c r args)

-- | 'substTm4' on each term of a list.
substTms4 :: forall {tag}. Nat -> Repl4 tag -> List (Tm4 tag) -> List (Tm4 tag)
substTms4 _ _ [] = []
substTms4 c r (t : ts) = substTm4 c r t : substTms4 c r ts

-- | 'substTm4' on one constructor field.
substArg4 :: forall {tag}. Nat -> Repl4 tag -> Arg4 tag -> Arg4 tag
substArg4 c r (AOne t) = AOne (substTm4 c r t)
substArg4 c r (AMany ts) = AMany (substTms4 c r ts)
substArg4 c r (AUnder a) = AUnder (substArg4 (Succ c) (shiftRepl4 Zero r) a)

-- | 'substArg4' on each constructor field of a list.
substArgs4 :: forall {tag}. Nat -> Repl4 tag -> List (Arg4 tag) -> List (Arg4 tag)
substArgs4 _ _ [] = []
substArgs4 c r (a : as) = substArg4 c r a : substArgs4 c r as

-- | 'substTm4' on each replacement slot.
substRepl4 :: forall {tag}. Nat -> Repl4 tag -> Repl4 tag -> Repl4 tag
substRepl4 c s (Repl4 t co rco e so ss) = Repl4 (substTm4 c s t) (substTm4 c s co) (substTm4 c s rco) (substTm4 c s e) (substTm4 c s so) (substTm4 c s ss)

-- ---------------------------------------------------------------------------
-- 1. Commutation laws
-- ---------------------------------------------------------------------------

-- | Shifting a replacement selects the shifted slot.
pickShift4 ::
    forall {tag}.
    foreach (v :: VarSort) (c :: Nat) (r :: Repl4 tag) ->
    pick4 v (shiftRepl4 c r) :~: shiftTm4 c (pick4 v r)
pickShift4 v _ (Repl4 _ _ _ _ _ _) = case v of
    VTy -> Refl
    VCo -> Refl
    VRCo -> Refl
    VEx -> Refl
    VSizeOrd -> Refl
    VSizeSub -> Refl

-- | Substituting into a replacement selects the substituted slot.
pickSubst4 ::
    forall {tag}.
    foreach (v :: VarSort) (c :: Nat) (s :: Repl4 tag) (r :: Repl4 tag) ->
    pick4 v (substRepl4 c s r) :~: substTm4 c s (pick4 v r)
pickSubst4 v _ _ (Repl4 _ _ _ _ _ _) = case v of
    VTy -> Refl
    VCo -> Refl
    VRCo -> Refl
    VEx -> Refl
    VSizeOrd -> Refl
    VSizeSub -> Refl

-- | Law 1: substituting at a fresh variable cancels a shift.
substShift4 ::
    forall {tag}.
    foreach (c :: Nat) (r :: Repl4 tag) (t :: Tm4 tag) ->
    substTm4 c r (shiftTm4 c t) :~: t
substShift4 c _ (DVar _ x) = case thickShiftVar c x of Refl -> Refl
substShift4 c r (DCon _ args) = case substShiftArgs4 c r args of Refl -> Refl

-- | 'substShift4' on each term of a list.
substShiftList4 ::
    forall {tag}.
    foreach (c :: Nat) (r :: Repl4 tag) (ts :: List (Tm4 tag)) ->
    substTms4 c r (shiftTms4 c ts) :~: ts
substShiftList4 _ _ [] = Refl
substShiftList4 c r (t : ts) = case substShift4 c r t of
    Refl -> case substShiftList4 c r ts of Refl -> Refl

substShiftArg4 ::
    forall {tag}.
    foreach (c :: Nat) (r :: Repl4 tag) (a :: Arg4 tag) ->
    substArg4 c r (shiftArg4 c a) :~: a
substShiftArg4 c r (AOne t) = case substShift4 c r t of Refl -> Refl
substShiftArg4 c r (AMany ts) = case substShiftList4 c r ts of Refl -> Refl
substShiftArg4 c r (AUnder a) = case substShiftArg4 (Succ c) (shiftRepl4 Zero r) a of Refl -> Refl

substShiftArgs4 ::
    forall {tag}.
    foreach (c :: Nat) (r :: Repl4 tag) (as :: List (Arg4 tag)) ->
    substArgs4 c r (shiftArgs4 c as) :~: as
substShiftArgs4 _ _ [] = Refl
substShiftArgs4 c r (a : as) = case substShiftArg4 c r a of
    Refl -> case substShiftArgs4 c r as of Refl -> Refl

-- | 'substShift4' on replacements.
substShiftRepl4 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Repl4 tag) (r :: Repl4 tag) ->
    substRepl4 c s (shiftRepl4 c r) :~: r
substShiftRepl4 c s (Repl4 t co rco e so ss) = case substShift4 c s t of
    Refl -> case substShift4 c s co of
        Refl -> case substShift4 c s rco of
            Refl -> case substShift4 c s e of
                Refl -> case substShift4 c s so of
                    Refl -> case substShift4 c s ss of Refl -> Refl

-- | Law 2: two shifts commute for @i <= c@.
shiftShift4 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: Tm4 tag) ->
    shiftTm4 (Succ c) (shiftTm4 i t) :~: shiftTm4 i (shiftTm4 c t)
shiftShift4 le (DVar _ x) = case shiftVarShiftVarE le x of Refl -> Refl
shiftShift4 le (DCon _ args) = case shiftShiftArgs4 le args of Refl -> Refl

-- | 'shiftShift4' on each term of a list.
shiftShiftList4 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (ts :: List (Tm4 tag)) ->
    shiftTms4 (Succ c) (shiftTms4 i ts) :~: shiftTms4 i (shiftTms4 c ts)
shiftShiftList4 _ [] = Refl
shiftShiftList4 le (t : ts) = case shiftShift4 le t of
    Refl -> case shiftShiftList4 le ts of Refl -> Refl

shiftShiftArg4 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (a :: Arg4 tag) ->
    shiftArg4 (Succ c) (shiftArg4 i a) :~: shiftArg4 i (shiftArg4 c a)
shiftShiftArg4 le (AOne t) = case shiftShift4 le t of Refl -> Refl
shiftShiftArg4 le (AMany ts) = case shiftShiftList4 le ts of Refl -> Refl
shiftShiftArg4 le (AUnder a) = case shiftShiftArg4 (LESucc le) a of Refl -> Refl

shiftShiftArgs4 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (as :: List (Arg4 tag)) ->
    shiftArgs4 (Succ c) (shiftArgs4 i as) :~: shiftArgs4 i (shiftArgs4 c as)
shiftShiftArgs4 _ [] = Refl
shiftShiftArgs4 le (a : as) = case shiftShiftArg4 le a of
    Refl -> case shiftShiftArgs4 le as of Refl -> Refl

-- | 'shiftShift4' on replacements.
shiftShiftRepl4 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (r :: Repl4 tag) ->
    shiftRepl4 (Succ c) (shiftRepl4 i r) :~: shiftRepl4 i (shiftRepl4 c r)
shiftShiftRepl4 le (Repl4 t co rco e so ss) = case shiftShift4 le t of
    Refl -> case shiftShift4 le co of
        Refl -> case shiftShift4 le rco of
            Refl -> case shiftShift4 le e of
                Refl -> case shiftShift4 le so of
                    Refl -> case shiftShift4 le ss of Refl -> Refl

shiftSubstVar4With ::
    forall {tag}.
    foreach (v :: VarSort) (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: Repl4 tag) (ri :: Repl4 tag) ->
    (shiftRepl4 i r :~: ri) ->
    Tri x c ->
    Dich i x ->
    substVar4 v ri (thick (Succ c) (shiftVar i x)) :~: shiftTm4 i (substVar4 v r (thick c x))
shiftSubstVar4With _ x i c _ _ _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of Refl -> Refl
shiftSubstVar4With _ x i c _ _ _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of Refl -> Refl
shiftSubstVar4With v _ i c le r _ eq (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> case eq of Refl -> pickShift4 v i r
shiftSubstVar4With _ _ i c le _ _ _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of Refl -> Refl

shiftSubst4With ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: Repl4 tag) (ri :: Repl4 tag) ->
    (shiftRepl4 i r :~: ri) ->
    foreach (t :: Tm4 tag) ->
    substTm4 (Succ c) ri (shiftTm4 i t) :~: shiftTm4 i (substTm4 c r t)
shiftSubst4With i c le r ri eq (DVar v x) = shiftSubstVar4With v x i c le r ri eq (tri x c) (dich i x)
shiftSubst4With i c le r ri eq (DCon _ args) = case shiftSubstArgs4With i c le r ri eq args of Refl -> Refl

shiftSubstList4With ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: Repl4 tag) (ri :: Repl4 tag) ->
    (shiftRepl4 i r :~: ri) ->
    foreach (ts :: List (Tm4 tag)) ->
    substTms4 (Succ c) ri (shiftTms4 i ts) :~: shiftTms4 i (substTms4 c r ts)
shiftSubstList4With _ _ _ _ _ _ [] = Refl
shiftSubstList4With i c le r ri eq (t : ts) = case shiftSubst4With i c le r ri eq t of
    Refl -> case shiftSubstList4With i c le r ri eq ts of Refl -> Refl

shiftSubstArg4With ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: Repl4 tag) (ri :: Repl4 tag) ->
    (shiftRepl4 i r :~: ri) ->
    foreach (a :: Arg4 tag) ->
    substArg4 (Succ c) ri (shiftArg4 i a) :~: shiftArg4 i (substArg4 c r a)
shiftSubstArg4With i c le r ri eq (AOne t) = case shiftSubst4With i c le r ri eq t of Refl -> Refl
shiftSubstArg4With i c le r ri eq (AMany ts) = case shiftSubstList4With i c le r ri eq ts of Refl -> Refl
shiftSubstArg4With i c le r ri eq (AUnder a) =
    let eq' = case shiftShiftRepl4 (LEZero :: LE Zero i) r of
            Refl -> case eq of Refl -> Refl
     in case shiftSubstArg4With (Succ i) (Succ c) (LESucc le) (shiftRepl4 Zero r) (shiftRepl4 Zero ri) eq' a of
            Refl -> Refl

shiftSubstArgs4With ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: Repl4 tag) (ri :: Repl4 tag) ->
    (shiftRepl4 i r :~: ri) ->
    foreach (as :: List (Arg4 tag)) ->
    substArgs4 (Succ c) ri (shiftArgs4 i as) :~: shiftArgs4 i (substArgs4 c r as)
shiftSubstArgs4With _ _ _ _ _ _ [] = Refl
shiftSubstArgs4With i c le r ri eq (a : as) = case shiftSubstArg4With i c le r ri eq a of
    Refl -> case shiftSubstArgs4With i c le r ri eq as of Refl -> Refl

-- | Law 3: shifting commutes with substitution above it for @i <= c@.
shiftSubst4 ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: Repl4 tag) (t :: Tm4 tag) ->
    substTm4 (Succ c) (shiftRepl4 i r) (shiftTm4 i t) :~: shiftTm4 i (substTm4 c r t)
shiftSubst4 i c le r t = shiftSubst4With i c le r (shiftRepl4 i r) Refl t

-- | 'shiftSubst4' on each term of a list.
shiftSubstList4 ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: Repl4 tag) (ts :: List (Tm4 tag)) ->
    substTms4 (Succ c) (shiftRepl4 i r) (shiftTms4 i ts) :~: shiftTms4 i (substTms4 c r ts)
shiftSubstList4 i c le r ts = shiftSubstList4With i c le r (shiftRepl4 i r) Refl ts

-- | 'shiftSubst4' on replacements.
shiftSubstRepl4 ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl4 tag) (r :: Repl4 tag) ->
    substRepl4 (Succ c) (shiftRepl4 i s) (shiftRepl4 i r) :~: shiftRepl4 i (substRepl4 c s r)
shiftSubstRepl4 i c le s (Repl4 t co rco e so ss) = case shiftSubst4 i c le s t of
    Refl -> case shiftSubst4 i c le s co of
        Refl -> case shiftSubst4 i c le s rco of
            Refl -> case shiftSubst4 i c le s e of
                Refl -> case shiftSubst4 i c le s so of
                    Refl -> case shiftSubst4 i c le s ss of Refl -> Refl

shiftInstVar4With ::
    forall {tag}.
    foreach (v :: VarSort) (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (r :: Repl4 tag) (rc :: Repl4 tag) ->
    (shiftRepl4 c r :~: rc) ->
    Tri x j ->
    shiftTm4 c (substVar4 v r (thick j x)) :~: substVar4 v rc (thick j (shiftVar (Succ c) x))
shiftInstVar4With _ x j c le _ _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of Refl -> Refl
shiftInstVar4With v _ j c le r _ eq (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> case eq of Refl -> case pickShift4 v c r of Refl -> Refl
shiftInstVar4With _ _ j c _ _ _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of Refl -> Refl

shiftInst4With ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (r :: Repl4 tag) (rc :: Repl4 tag) ->
    (shiftRepl4 c r :~: rc) ->
    foreach (b :: Tm4 tag) ->
    shiftTm4 c (substTm4 j r b) :~: substTm4 j rc (shiftTm4 (Succ c) b)
shiftInst4With j c le r rc eq (DVar v x) = shiftInstVar4With v x j c le r rc eq (tri x j)
shiftInst4With j c le r rc eq (DCon _ args) = case shiftInstArgs4With j c le r rc eq args of Refl -> Refl

shiftInstList4With ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (r :: Repl4 tag) (rc :: Repl4 tag) ->
    (shiftRepl4 c r :~: rc) ->
    foreach (bs :: List (Tm4 tag)) ->
    shiftTms4 c (substTms4 j r bs) :~: substTms4 j rc (shiftTms4 (Succ c) bs)
shiftInstList4With _ _ _ _ _ _ [] = Refl
shiftInstList4With j c le r rc eq (b : bs) = case shiftInst4With j c le r rc eq b of
    Refl -> case shiftInstList4With j c le r rc eq bs of Refl -> Refl

shiftInstArg4With ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (r :: Repl4 tag) (rc :: Repl4 tag) ->
    (shiftRepl4 c r :~: rc) ->
    foreach (a :: Arg4 tag) ->
    shiftArg4 c (substArg4 j r a) :~: substArg4 j rc (shiftArg4 (Succ c) a)
shiftInstArg4With j c le r rc eq (AOne b) = case shiftInst4With j c le r rc eq b of Refl -> Refl
shiftInstArg4With j c le r rc eq (AMany bs) = case shiftInstList4With j c le r rc eq bs of Refl -> Refl
shiftInstArg4With j c le r rc eq (AUnder a) =
    let eq' = case shiftShiftRepl4 (LEZero :: LE Zero c) r of
            Refl -> case eq of Refl -> Refl
     in case shiftInstArg4With (Succ j) (Succ c) (LESucc le) (shiftRepl4 Zero r) (shiftRepl4 Zero rc) eq' a of
            Refl -> Refl

shiftInstArgs4With ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (r :: Repl4 tag) (rc :: Repl4 tag) ->
    (shiftRepl4 c r :~: rc) ->
    foreach (as :: List (Arg4 tag)) ->
    shiftArgs4 c (substArgs4 j r as) :~: substArgs4 j rc (shiftArgs4 (Succ c) as)
shiftInstArgs4With _ _ _ _ _ _ [] = Refl
shiftInstArgs4With j c le r rc eq (a : as) = case shiftInstArg4With j c le r rc eq a of
    Refl -> case shiftInstArgs4With j c le r rc eq as of Refl -> Refl

-- | Law 4: shifting above a substitution moves into it for @j <= c@.
shiftInst4 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (r :: Repl4 tag) (b :: Tm4 tag) ->
    shiftTm4 c (substTm4 j r b) :~: substTm4 j (shiftRepl4 c r) (shiftTm4 (Succ c) b)
shiftInst4 j c le r b = shiftInst4With j c le r (shiftRepl4 c r) Refl b

-- | 'shiftInst4' on each term of a list.
shiftInstList4 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (r :: Repl4 tag) (bs :: List (Tm4 tag)) ->
    shiftTms4 c (substTms4 j r bs) :~: substTms4 j (shiftRepl4 c r) (shiftTms4 (Succ c) bs)
shiftInstList4 j c le r bs = shiftInstList4With j c le r (shiftRepl4 c r) Refl bs

-- | 'shiftInst4' on replacements.
shiftInstRepl4 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (r :: Repl4 tag) (b :: Repl4 tag) ->
    shiftRepl4 c (substRepl4 j r b) :~: substRepl4 j (shiftRepl4 c r) (shiftRepl4 (Succ c) b)
shiftInstRepl4 j c le r (Repl4 t co rco e so ss) = case shiftInst4 j c le r t of
    Refl -> case shiftInst4 j c le r co of
        Refl -> case shiftInst4 j c le r rco of
            Refl -> case shiftInst4 j c le r e of
                Refl -> case shiftInst4 j c le r so of
                    Refl -> case shiftInst4 j c le r ss of Refl -> Refl

substSubstAbove4With ::
    forall {tag}.
    foreach (v :: VarSort) (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (st :: Repl4 tag) (sj :: Repl4 tag) ->
    (shiftRepl4 j s :~: sj) ->
    LE j y ->
    Tri y c ->
    substTm4 c s (DVar v y)
        :~: substTm4 j st (substVar4 v sj (thick (Succ c) (Succ y)))
substSubstAbove4With _ y j c _ _ _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of Refl -> Refl
substSubstAbove4With v _ j c _ s st _ eqSJ _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case eqSJ of
            Refl -> case pickShift4 v j s of
                Refl -> case substShift4 j st (pick4 v s) of Refl -> Refl
substSubstAbove4With _ _ j c le _ _ _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of Refl -> Refl

substSubstVar4With ::
    forall {tag}.
    foreach (v :: VarSort) (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (t :: Repl4 tag) (st :: Repl4 tag) (sj :: Repl4 tag) ->
    (substRepl4 c s t :~: st) ->
    (shiftRepl4 j s :~: sj) ->
    Tri x j ->
    substTm4 c s (substVar4 v t (thick j x))
        :~: substTm4 j st (substVar4 v sj (thick (Succ c) x))
substSubstVar4With _ x j c le _ _ _ _ _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of Refl -> Refl
substSubstVar4With v _ j c le s t _ _ eqST _ (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> case eqST of
            Refl -> case pickSubst4 v c s t of Refl -> Refl
substSubstVar4With v _ j c le s _ st sj _ eqSJ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAbove4With v y j c le s st sj eqSJ jy (tri y c)

substSubst4With ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (t :: Repl4 tag) (st :: Repl4 tag) (sj :: Repl4 tag) ->
    (substRepl4 c s t :~: st) ->
    (shiftRepl4 j s :~: sj) ->
    foreach (b :: Tm4 tag) ->
    substTm4 c s (substTm4 j t b)
        :~: substTm4 j st (substTm4 (Succ c) sj b)
substSubst4With j c le s t st sj eqST eqSJ (DVar v x) = substSubstVar4With v x j c le s t st sj eqST eqSJ (tri x j)
substSubst4With j c le s t st sj eqST eqSJ (DCon _ args) = case substSubstArgs4With j c le s t st sj eqST eqSJ args of Refl -> Refl

substSubstList4With ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (t :: Repl4 tag) (st :: Repl4 tag) (sj :: Repl4 tag) ->
    (substRepl4 c s t :~: st) ->
    (shiftRepl4 j s :~: sj) ->
    foreach (bs :: List (Tm4 tag)) ->
    substTms4 c s (substTms4 j t bs)
        :~: substTms4 j st (substTms4 (Succ c) sj bs)
substSubstList4With _ _ _ _ _ _ _ _ _ [] = Refl
substSubstList4With j c le s t st sj eqST eqSJ (b : bs) = case substSubst4With j c le s t st sj eqST eqSJ b of
    Refl -> case substSubstList4With j c le s t st sj eqST eqSJ bs of Refl -> Refl

substSubstArg4With ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (t :: Repl4 tag) (st :: Repl4 tag) (sj :: Repl4 tag) ->
    (substRepl4 c s t :~: st) ->
    (shiftRepl4 j s :~: sj) ->
    foreach (a :: Arg4 tag) ->
    substArg4 c s (substArg4 j t a)
        :~: substArg4 j st (substArg4 (Succ c) sj a)
substSubstArg4With j c le s t st sj eqST eqSJ (AOne b) = case substSubst4With j c le s t st sj eqST eqSJ b of Refl -> Refl
substSubstArg4With j c le s t st sj eqST eqSJ (AMany bs) = case substSubstList4With j c le s t st sj eqST eqSJ bs of Refl -> Refl
substSubstArg4With j c le s t st sj eqST eqSJ (AUnder a) =
    let eqST' = case shiftSubstRepl4 Zero c LEZero s t of
            Refl -> case eqST of Refl -> Refl
        eqSJ' = case shiftShiftRepl4 (LEZero :: LE Zero j) s of
            Refl -> case eqSJ of Refl -> Refl
     in case substSubstArg4With (Succ j) (Succ c) (LESucc le) (shiftRepl4 Zero s) (shiftRepl4 Zero t) (shiftRepl4 Zero st) (shiftRepl4 Zero sj) eqST' eqSJ' a of
            Refl -> Refl

substSubstArgs4With ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (t :: Repl4 tag) (st :: Repl4 tag) (sj :: Repl4 tag) ->
    (substRepl4 c s t :~: st) ->
    (shiftRepl4 j s :~: sj) ->
    foreach (as :: List (Arg4 tag)) ->
    substArgs4 c s (substArgs4 j t as)
        :~: substArgs4 j st (substArgs4 (Succ c) sj as)
substSubstArgs4With _ _ _ _ _ _ _ _ _ [] = Refl
substSubstArgs4With j c le s t st sj eqST eqSJ (a : as) = case substSubstArg4With j c le s t st sj eqST eqSJ a of
    Refl -> case substSubstArgs4With j c le s t st sj eqST eqSJ as of Refl -> Refl

-- | Law 5: two substitutions commute for @j <= c@.
substSubst4 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (t :: Repl4 tag) (b :: Tm4 tag) ->
    substTm4 c s (substTm4 j t b)
        :~: substTm4 j (substRepl4 c s t) (substTm4 (Succ c) (shiftRepl4 j s) b)
substSubst4 j c le s t b = substSubst4With j c le s t (substRepl4 c s t) (shiftRepl4 j s) Refl Refl b

-- | 'substSubst4' on each term of a list.
substSubstList4 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (t :: Repl4 tag) (bs :: List (Tm4 tag)) ->
    substTms4 c s (substTms4 j t bs)
        :~: substTms4 j (substRepl4 c s t) (substTms4 (Succ c) (shiftRepl4 j s) bs)
substSubstList4 j c le s t bs = substSubstList4With j c le s t (substRepl4 c s t) (shiftRepl4 j s) Refl Refl bs

-- | 'substSubst4' on replacements.
substSubstRepl4 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Repl4 tag) (t :: Repl4 tag) (b :: Repl4 tag) ->
    substRepl4 c s (substRepl4 j t b)
        :~: substRepl4 j (substRepl4 c s t) (substRepl4 (Succ c) (shiftRepl4 j s) b)
substSubstRepl4 j c le s t (Repl4 ty co rco e so ss) = case substSubst4 j c le s t ty of
    Refl -> case substSubst4 j c le s t co of
        Refl -> case substSubst4 j c le s t rco of
            Refl -> case substSubst4 j c le s t e of
                Refl -> case substSubst4 j c le s t so of
                    Refl -> case substSubst4 j c le s t ss of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 2. Decidable syntactic equality
-- ---------------------------------------------------------------------------

-- | Decide equality of variable sorts.
eqVarSort :: foreach (a :: VarSort) (b :: VarSort) -> Maybe (a :~: b)
eqVarSort VTy VTy = Just Refl
eqVarSort VCo VCo = Just Refl
eqVarSort VRCo VRCo = Just Refl
eqVarSort VEx VEx = Just Refl
eqVarSort VSizeOrd VSizeOrd = Just Refl
eqVarSort VSizeSub VSizeSub = Just Refl
eqVarSort _ _ = Nothing

-- | Decide syntactic equality of generic terms given a tag equality decision.
eqTm4 ::
    forall {tag}.
    (foreach (x :: tag) (y :: tag) -> Maybe (x :~: y)) ->
    foreach (a :: Tm4 tag) (b :: Tm4 tag) ->
    Maybe (a :~: b)
eqTm4 eqTag a b = case a of
    DVar v1 x -> case b of
        DVar v2 y -> case eqVarSort v1 v2 of
            Just Refl -> case decEqNat x y of
                Yes Refl -> Just Refl
                No _ -> Nothing
            Nothing -> Nothing
        DCon _ _ -> Nothing
    DCon t1 as -> case b of
        DVar _ _ -> Nothing
        DCon t2 bs -> case eqTag t1 t2 of
            Just Refl -> case eqArgs4 eqTag as bs of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing

-- | 'eqTm4' on lists of generic terms.
eqTms4 ::
    forall {tag}.
    (foreach (x :: tag) (y :: tag) -> Maybe (x :~: y)) ->
    foreach (as :: List (Tm4 tag)) (bs :: List (Tm4 tag)) ->
    Maybe (as :~: bs)
eqTms4 eqTag as bs = case as of
    [] -> case bs of
        [] -> Just Refl
        _ : _ -> Nothing
    a : as' -> case bs of
        [] -> Nothing
        b : bs' -> case eqTm4 eqTag a b of
            Just Refl -> case eqTms4 eqTag as' bs' of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing

-- | 'eqTm4' on one constructor field.
eqArg4 ::
    forall {tag}.
    (foreach (x :: tag) (y :: tag) -> Maybe (x :~: y)) ->
    foreach (a :: Arg4 tag) (b :: Arg4 tag) ->
    Maybe (a :~: b)
eqArg4 eqTag a b = case a of
    AOne t1 -> case b of
        AOne t2 -> case eqTm4 eqTag t1 t2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        AMany _ -> Nothing
        AUnder _ -> Nothing
    AMany ts1 -> case b of
        AOne _ -> Nothing
        AMany ts2 -> case eqTms4 eqTag ts1 ts2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        AUnder _ -> Nothing
    AUnder a1 -> case b of
        AOne _ -> Nothing
        AMany _ -> Nothing
        AUnder b1 -> case eqArg4 eqTag a1 b1 of
            Just Refl -> Just Refl
            Nothing -> Nothing

-- | 'eqArg4' on lists of constructor fields.
eqArgs4 ::
    forall {tag}.
    (foreach (x :: tag) (y :: tag) -> Maybe (x :~: y)) ->
    foreach (as :: List (Arg4 tag)) (bs :: List (Arg4 tag)) ->
    Maybe (as :~: bs)
eqArgs4 eqTag as bs = case as of
    [] -> case bs of
        [] -> Just Refl
        _ : _ -> Nothing
    a : as' -> case bs of
        [] -> Nothing
        b : bs' -> case eqArg4 eqTag a b of
            Just Refl -> case eqArgs4 eqTag as' bs' of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing

-- ---------------------------------------------------------------------------
-- 3. Generic freshness judgment and lemmas
-- ---------------------------------------------------------------------------

-- | Witness that 'thick' keeps a variable other than the cutoff.
type Thicked4 :: Nat -> Nat -> Type
data Thicked4 c y where
    Thicked4 :: thick c y :~: Just z -> Thicked4 c y

-- | Witness for 'thick' on a variable different from @x@.
type ThickNeq4 :: Nat -> Maybe Nat -> Type
data ThickNeq4 x r where
    TN4Nothing :: ThickNeq4 x Nothing
    TN4Just :: Neq x z -> ThickNeq4 x (Just z)

-- | Proof that variable @x@ does not occur free in a generic term.
type FreshTm4 :: forall {tag}. Nat -> Tm4 tag -> Type
data FreshTm4 x t where
    FrVar4 :: Neq x y -> FreshTm4 x (DVar v y)
    FrCon4 :: FreshArgs4 x as -> FreshTm4 x (DCon tag as)

-- | 'FreshTm4' on a list of constructor fields.
type FreshArgs4 :: forall {tag}. Nat -> List (Arg4 tag) -> Type
data FreshArgs4 x as where
    FrArgsNil4 :: FreshArgs4 x []
    FrArgsCons4 :: FreshArg4 x a -> FreshArgs4 x as -> FreshArgs4 x (a : as)

-- | 'FreshTm4' on one constructor field.
type FreshArg4 :: forall {tag}. Nat -> Arg4 tag -> Type
data FreshArg4 x a where
    FrOne4 :: FreshTm4 x t -> FreshArg4 x (AOne t)
    FrMany4 :: FreshTms4 x ts -> FreshArg4 x (AMany ts)
    FrUnder4 :: FreshArg4 (Succ x) a -> FreshArg4 x (AUnder a)

-- | 'FreshTm4' on a list of generic terms.
type FreshTms4 :: forall {tag}. Nat -> List (Tm4 tag) -> Type
data FreshTms4 x ts where
    FrTmsNil4 :: FreshTms4 x []
    FrTmsCons4 :: FreshTm4 x t -> FreshTms4 x ts -> FreshTms4 x (t : ts)

-- | 'FreshTm4' on the slots of a replacement record.
data FreshRepl4 (x :: Nat) (t :: Tm4 tag) (co :: Tm4 tag) (rco :: Tm4 tag) (e :: Tm4 tag) (so :: Tm4 tag) (ss :: Tm4 tag)
    = FreshRepl4 (FreshTm4 x t) (FreshTm4 x co) (FreshTm4 x rco) (FreshTm4 x e) (FreshTm4 x so) (FreshTm4 x ss)

-- | A boolean freshness flag tied to its proof or refutation.
type FreshDecision4 :: Bool -> Type -> Type
data FreshDecision4 b p where
    FreshYes4 :: p -> FreshDecision4 True p
    FreshNo4 :: (p -> Void) -> FreshDecision4 False p

-- | Shifting preserves inequality of variables.
neqShift4 :: foreach (c :: Nat) -> Neq x y -> Neq (shiftVar c x) (shiftVar c y)
neqShift4 c (NeqLt p) = NeqLt (shiftVarMonoLtE c p)
neqShift4 c (NeqGt p) = NeqGt (shiftVarMonoLtE c p)

-- | A shift at @c@ moves every variable away from @c@.
neqShifted4 :: foreach (c :: Nat) (y :: Nat) -> Neq c (shiftVar c y)
neqShifted4 Zero _ = NeqLt ltZeroSucc
neqShifted4 (Succ _) Zero = NeqGt ltZeroSucc
neqShifted4 (Succ c) (Succ y) = case neqShifted4 c y of
    NeqLt p -> NeqLt (LESucc p)
    NeqGt p -> NeqGt (LESucc p)

-- | 'thick' keeps a variable other than the cutoff.
neqThick4 :: Neq c y -> Thicked4 c y
neqThick4 (NeqLt (LESucc LEZero)) = Thicked4 Refl
neqThick4 (NeqLt (LESucc (LESucc p))) = case neqThick4 (NeqLt (LESucc p)) of Thicked4 Refl -> Thicked4 Refl
neqThick4 (NeqGt (LESucc LEZero)) = Thicked4 Refl
neqThick4 (NeqGt (LESucc (LESucc p))) = case neqThick4 (NeqGt (LESucc p)) of Thicked4 Refl -> Thicked4 Refl

-- | Two different successor variables differ one level down.
neqPred4 :: Neq (Succ x) (Succ y) -> Neq x y
neqPred4 (NeqLt p) = NeqLt (invLTSucc p)
neqPred4 (NeqGt p) = NeqGt (invLTSucc p)

-- | 'maybeSucc' never returns @Zero@.
thickNeqZero4 :: foreach (r :: Maybe Nat) -> ThickNeq4 Zero (maybeSucc r)
thickNeqZero4 Nothing = TN4Nothing
thickNeqZero4 (Just _) = TN4Just (NeqLt ltZeroSucc)

-- | Lift 'ThickNeq4' one level up.
thickNeqSucc4 :: ThickNeq4 x r -> ThickNeq4 (Succ x) (maybeSucc r)
thickNeqSucc4 TN4Nothing = TN4Nothing
thickNeqSucc4 (TN4Just (NeqLt p)) = TN4Just (NeqLt (LESucc p))
thickNeqSucc4 (TN4Just (NeqGt p)) = TN4Just (NeqGt (LESucc p))

-- | Substitution at @c > x@ keeps a variable different from @x@.
thickNeq4 :: forall x. foreach (c :: Nat) (y :: Nat) -> LTNat x c -> Neq x y -> ThickNeq4 x (thick c y)
thickNeq4 Zero _ lt _ = case lt of {}
thickNeq4 (Succ _) Zero _ n = TN4Just n
thickNeq4 (Succ c) (Succ y) (LESucc LEZero) _ = thickNeqZero4 (thick c y)
thickNeq4 (Succ c) (Succ y) (LESucc (LESucc lt)) n = thickNeqSucc4 (thickNeq4 c y (LESucc lt) (neqPred4 n))

-- | Adjacent shifts agree on any variable other than @c@.
adjacentShiftVar4 :: Neq c y -> shiftVar (Succ c) y :~: shiftVar c y
adjacentShiftVar4 (NeqLt (LESucc LEZero)) = Refl
adjacentShiftVar4 (NeqLt (LESucc (LESucc p))) = case adjacentShiftVar4 (NeqLt (LESucc p)) of Refl -> Refl
adjacentShiftVar4 (NeqGt (LESucc LEZero)) = Refl
adjacentShiftVar4 (NeqGt (LESucc (LESucc p))) = case adjacentShiftVar4 (NeqGt (LESucc p)) of Refl -> Refl

-- | Adjacent shifts agree when @c@ is fresh.
adjacentShift4 :: forall {tag} c (t :: Tm4 tag). FreshTm4 c t -> shiftTm4 (Succ c) t :~: shiftTm4 c t
adjacentShift4 (FrVar4 n) = case adjacentShiftVar4 n of Refl -> Refl
adjacentShift4 (FrCon4 as) = case adjacentShiftArgs4 as of Refl -> Refl

-- | 'adjacentShift4' on a list of generic terms.
adjacentShiftList4 :: forall {tag} c (ts :: List (Tm4 tag)). FreshTms4 c ts -> shiftTms4 (Succ c) ts :~: shiftTms4 c ts
adjacentShiftList4 FrTmsNil4 = Refl
adjacentShiftList4 (FrTmsCons4 p q) = case adjacentShift4 p of
    Refl -> case adjacentShiftList4 q of Refl -> Refl

adjacentShiftArg4 :: forall {tag} c (a :: Arg4 tag). FreshArg4 c a -> shiftArg4 (Succ c) a :~: shiftArg4 c a
adjacentShiftArg4 (FrOne4 p) = case adjacentShift4 p of Refl -> Refl
adjacentShiftArg4 (FrMany4 p) = case adjacentShiftList4 p of Refl -> Refl
adjacentShiftArg4 (FrUnder4 p) = case adjacentShiftArg4 p of Refl -> Refl

adjacentShiftArgs4 :: forall {tag} c (as :: List (Arg4 tag)). FreshArgs4 c as -> shiftArgs4 (Succ c) as :~: shiftArgs4 c as
adjacentShiftArgs4 FrArgsNil4 = Refl
adjacentShiftArgs4 (FrArgsCons4 p q) = case adjacentShiftArg4 p of
    Refl -> case adjacentShiftArgs4 q of Refl -> Refl

-- | Shifting preserves freshness.
freshShift4 :: forall {tag} x (t :: Tm4 tag). foreach (c :: Nat) -> FreshTm4 x t -> FreshTm4 (shiftVar c x) (shiftTm4 c t)
freshShift4 c (FrVar4 n) = FrVar4 (neqShift4 c n)
freshShift4 c (FrCon4 as) = FrCon4 (freshShiftArgs4 c as)

-- | 'freshShift4' on a list of generic terms.
freshShiftList4 :: forall {tag} x (ts :: List (Tm4 tag)). foreach (c :: Nat) -> FreshTms4 x ts -> FreshTms4 (shiftVar c x) (shiftTms4 c ts)
freshShiftList4 _ FrTmsNil4 = FrTmsNil4
freshShiftList4 c (FrTmsCons4 p q) = FrTmsCons4 (freshShift4 c p) (freshShiftList4 c q)

freshShiftArg4 :: forall {tag} x (a :: Arg4 tag). foreach (c :: Nat) -> FreshArg4 x a -> FreshArg4 (shiftVar c x) (shiftArg4 c a)
freshShiftArg4 c (FrOne4 p) = FrOne4 (freshShift4 c p)
freshShiftArg4 c (FrMany4 p) = FrMany4 (freshShiftList4 c p)
freshShiftArg4 c (FrUnder4 p) = FrUnder4 (freshShiftArg4 (Succ c) p)

freshShiftArgs4 :: forall {tag} x (as :: List (Arg4 tag)). foreach (c :: Nat) -> FreshArgs4 x as -> FreshArgs4 (shiftVar c x) (shiftArgs4 c as)
freshShiftArgs4 _ FrArgsNil4 = FrArgsNil4
freshShiftArgs4 c (FrArgsCons4 p q) = FrArgsCons4 (freshShiftArg4 c p) (freshShiftArgs4 c q)

-- | 'freshShift4' on replacements at cutoff @Zero@.
freshShiftRepl4 ::
    forall {tag} x (t :: Tm4 tag) (co :: Tm4 tag) (rco :: Tm4 tag) (e :: Tm4 tag) (so :: Tm4 tag) (ss :: Tm4 tag).
    FreshRepl4 x t co rco e so ss ->
    FreshRepl4 (Succ x) (shiftTm4 Zero t) (shiftTm4 Zero co) (shiftTm4 Zero rco) (shiftTm4 Zero e) (shiftTm4 Zero so) (shiftTm4 Zero ss)
freshShiftRepl4 (FreshRepl4 t co rco e so ss) =
    FreshRepl4 (freshShift4 Zero t) (freshShift4 Zero co) (freshShift4 Zero rco) (freshShift4 Zero e) (freshShift4 Zero so) (freshShift4 Zero ss)

-- | Substituting for a fresh variable is independent of the replacement.
freshIndep4 :: forall {tag} (s :: Repl4 tag) (s' :: Repl4 tag) c (t :: Tm4 tag). FreshTm4 c t -> substTm4 c s t :~: substTm4 c s' t
freshIndep4 (FrVar4 n) = case neqThick4 n of Thicked4 Refl -> Refl
freshIndep4 (FrCon4 as) = case freshIndepArgs4 @s @s' as of Refl -> Refl

-- | 'freshIndep4' on a list of generic terms.
freshIndepList4 :: forall {tag} (s :: Repl4 tag) (s' :: Repl4 tag) c (ts :: List (Tm4 tag)). FreshTms4 c ts -> substTms4 c s ts :~: substTms4 c s' ts
freshIndepList4 FrTmsNil4 = Refl
freshIndepList4 (FrTmsCons4 p q) = case freshIndep4 @s @s' p of
    Refl -> case freshIndepList4 @s @s' q of Refl -> Refl

freshIndepArg4 :: forall {tag} (s :: Repl4 tag) (s' :: Repl4 tag) c (a :: Arg4 tag). FreshArg4 c a -> substArg4 c s a :~: substArg4 c s' a
freshIndepArg4 (FrOne4 p) = case freshIndep4 @s @s' p of Refl -> Refl
freshIndepArg4 (FrMany4 p) = case freshIndepList4 @s @s' p of Refl -> Refl
freshIndepArg4 (FrUnder4 p) = case freshIndepArg4 @(shiftRepl4 Zero s) @(shiftRepl4 Zero s') p of Refl -> Refl

freshIndepArgs4 :: forall {tag} (s :: Repl4 tag) (s' :: Repl4 tag) c (as :: List (Arg4 tag)). FreshArgs4 c as -> substArgs4 c s as :~: substArgs4 c s' as
freshIndepArgs4 FrArgsNil4 = Refl
freshIndepArgs4 (FrArgsCons4 p q) = case freshIndepArg4 @s @s' p of
    Refl -> case freshIndepArgs4 @s @s' q of Refl -> Refl

-- | A shifted term is fresh at its cutoff.
freshShifted4 :: forall {tag}. foreach (c :: Nat) (t :: Tm4 tag) -> FreshTm4 c (shiftTm4 c t)
freshShifted4 c (DVar _ y) = FrVar4 (neqShifted4 c y)
freshShifted4 c (DCon _ as) = FrCon4 (freshShiftedArgs4 c as)

-- | 'freshShifted4' on a list of generic terms.
freshShiftedList4 :: forall {tag}. foreach (c :: Nat) (ts :: List (Tm4 tag)) -> FreshTms4 c (shiftTms4 c ts)
freshShiftedList4 _ [] = FrTmsNil4
freshShiftedList4 c (t : ts) = FrTmsCons4 (freshShifted4 c t) (freshShiftedList4 c ts)

freshShiftedArg4 :: forall {tag}. foreach (c :: Nat) (a :: Arg4 tag) -> FreshArg4 c (shiftArg4 c a)
freshShiftedArg4 c (AOne t) = FrOne4 (freshShifted4 c t)
freshShiftedArg4 c (AMany ts) = FrMany4 (freshShiftedList4 c ts)
freshShiftedArg4 c (AUnder a) = FrUnder4 (freshShiftedArg4 (Succ c) a)

freshShiftedArgs4 :: forall {tag}. foreach (c :: Nat) (as :: List (Arg4 tag)) -> FreshArgs4 c (shiftArgs4 c as)
freshShiftedArgs4 _ [] = FrArgsNil4
freshShiftedArgs4 c (a : as) = FrArgsCons4 (freshShiftedArg4 c a) (freshShiftedArgs4 c as)

freshPick4 ::
    forall {tag} x (rt :: Tm4 tag) (rco :: Tm4 tag) (rrco :: Tm4 tag) (re :: Tm4 tag) (rso :: Tm4 tag) (rss :: Tm4 tag).
    foreach (v :: VarSort) ->
    FreshRepl4 x rt rco rrco re rso rss ->
    FreshTm4 x (pick4 v ('Repl4 rt rco rrco re rso rss))
freshPick4 VTy (FreshRepl4 t _ _ _ _ _) = t
freshPick4 VCo (FreshRepl4 _ co _ _ _ _) = co
freshPick4 VRCo (FreshRepl4 _ _ rco _ _ _) = rco
freshPick4 VEx (FreshRepl4 _ _ _ e _ _) = e
freshPick4 VSizeOrd (FreshRepl4 _ _ _ _ so _) = so
freshPick4 VSizeSub (FreshRepl4 _ _ _ _ _ ss) = ss

freshVar4 ::
    forall {tag} x (rt :: Tm4 tag) (rco :: Tm4 tag) (rrco :: Tm4 tag) (re :: Tm4 tag) (rso :: Tm4 tag) (rss :: Tm4 tag) m.
    foreach (v :: VarSort) ->
    FreshRepl4 x rt rco rrco re rso rss ->
    ThickNeq4 x m ->
    FreshTm4 x (substVar4 v ('Repl4 rt rco rrco re rso rss) m)
freshVar4 v fr TN4Nothing = freshPick4 v fr
freshVar4 _ _ (TN4Just n) = FrVar4 n

-- | Substitution above @x@ preserves freshness of @x@.
freshSubst4 ::
    forall {tag} x (rt :: Tm4 tag) (rco :: Tm4 tag) (rrco :: Tm4 tag) (re :: Tm4 tag) (rso :: Tm4 tag) (rss :: Tm4 tag).
    foreach (c :: Nat) (t :: Tm4 tag) ->
    LTNat x c ->
    FreshRepl4 x rt rco rrco re rso rss ->
    FreshTm4 x t ->
    FreshTm4 x (substTm4 c ('Repl4 rt rco rrco re rso rss) t)
freshSubst4 c (DVar v y) lt fr (FrVar4 n) = freshVar4 v fr (thickNeq4 c y lt n)
freshSubst4 c (DCon _ as) lt fr (FrCon4 p) = FrCon4 (freshSubstArgs4 c as lt fr p)

-- | 'freshSubst4' on a list of generic terms.
freshSubstList4 ::
    forall {tag} x (rt :: Tm4 tag) (rco :: Tm4 tag) (rrco :: Tm4 tag) (re :: Tm4 tag) (rso :: Tm4 tag) (rss :: Tm4 tag).
    foreach (c :: Nat) (ts :: List (Tm4 tag)) ->
    LTNat x c ->
    FreshRepl4 x rt rco rrco re rso rss ->
    FreshTms4 x ts ->
    FreshTms4 x (substTms4 c ('Repl4 rt rco rrco re rso rss) ts)
freshSubstList4 _ [] _ _ FrTmsNil4 = FrTmsNil4
freshSubstList4 c (t : ts) lt fr (FrTmsCons4 p q) =
    FrTmsCons4 (freshSubst4 c t lt fr p) (freshSubstList4 c ts lt fr q)

freshSubstArg4 ::
    forall {tag} x (rt :: Tm4 tag) (rco :: Tm4 tag) (rrco :: Tm4 tag) (re :: Tm4 tag) (rso :: Tm4 tag) (rss :: Tm4 tag).
    foreach (c :: Nat) (a :: Arg4 tag) ->
    LTNat x c ->
    FreshRepl4 x rt rco rrco re rso rss ->
    FreshArg4 x a ->
    FreshArg4 x (substArg4 c ('Repl4 rt rco rrco re rso rss) a)
freshSubstArg4 c (AOne t) lt fr (FrOne4 p) = FrOne4 (freshSubst4 c t lt fr p)
freshSubstArg4 c (AMany ts) lt fr (FrMany4 p) = FrMany4 (freshSubstList4 c ts lt fr p)
freshSubstArg4 c (AUnder a) lt fr (FrUnder4 p) = FrUnder4 (freshSubstArg4 (Succ c) a (LESucc lt) (freshShiftRepl4 fr) p)

freshSubstArgs4 ::
    forall {tag} x (rt :: Tm4 tag) (rco :: Tm4 tag) (rrco :: Tm4 tag) (re :: Tm4 tag) (rso :: Tm4 tag) (rss :: Tm4 tag).
    foreach (c :: Nat) (as :: List (Arg4 tag)) ->
    LTNat x c ->
    FreshRepl4 x rt rco rrco re rso rss ->
    FreshArgs4 x as ->
    FreshArgs4 x (substArgs4 c ('Repl4 rt rco rrco re rso rss) as)
freshSubstArgs4 _ [] _ _ FrArgsNil4 = FrArgsNil4
freshSubstArgs4 c (a : as) lt fr (FrArgsCons4 p q) =
    FrArgsCons4 (freshSubstArg4 c a lt fr p) (freshSubstArgs4 c as lt fr q)

-- | Boolean variable inequality for freshness checks.
freshIndex4 :: Nat -> Nat -> Bool
freshIndex4 Zero Zero = False
freshIndex4 Zero (Succ _) = True
freshIndex4 (Succ _) Zero = True
freshIndex4 (Succ x) (Succ y) = freshIndex4 x y

-- | Boolean conjunction without short-circuiting typeclass dictionaries.
freshBoth4 :: Bool -> Bool -> Bool
freshBoth4 True b = b
freshBoth4 False _ = False

-- | Boolean freshness check on a generic term.
freshFlag4 :: forall {tag}. Nat -> Tm4 tag -> Bool
freshFlag4 x (DVar _ y) = freshIndex4 x y
freshFlag4 x (DCon _ as) = freshFlagArgs4 x as

-- | 'freshFlag4' on a list of generic terms.
freshFlagList4 :: forall {tag}. Nat -> List (Tm4 tag) -> Bool
freshFlagList4 _ [] = True
freshFlagList4 x (t : ts) = freshBoth4 (freshFlag4 x t) (freshFlagList4 x ts)

-- | 'freshFlag4' on one constructor field.
freshFlagArg4 :: forall {tag}. Nat -> Arg4 tag -> Bool
freshFlagArg4 x (AOne t) = freshFlag4 x t
freshFlagArg4 x (AMany ts) = freshFlagList4 x ts
freshFlagArg4 x (AUnder a) = freshFlagArg4 (Succ x) a

-- | 'freshFlag4' on a list of constructor fields.
freshFlagArgs4 :: forall {tag}. Nat -> List (Arg4 tag) -> Bool
freshFlagArgs4 _ [] = True
freshFlagArgs4 x (a : as) = freshBoth4 (freshFlagArg4 x a) (freshFlagArgs4 x as)

-- | Decide variable inequality with boolean reflection.
indexDecision4 :: foreach (x :: Nat) (y :: Nat) -> FreshDecision4 (freshIndex4 x y) (Neq x y)
indexDecision4 Zero Zero = FreshNo4 Ord.neqIrrefl
indexDecision4 Zero (Succ _) = FreshYes4 (NeqLt ltZeroSucc)
indexDecision4 (Succ _) Zero = FreshYes4 (NeqGt ltZeroSucc)
indexDecision4 (Succ x) (Succ y) = case indexDecision4 x y of
    FreshYes4 (NeqLt p) -> FreshYes4 (NeqLt (LESucc p))
    FreshYes4 (NeqGt p) -> FreshYes4 (NeqGt (LESucc p))
    FreshNo4 f -> FreshNo4 (\n -> f (neqPred4 n))

-- | Decide freshness on a generic term with boolean reflection.
freshDecision4 :: forall {tag}. foreach (x :: Nat) (t :: Tm4 tag) -> FreshDecision4 (freshFlag4 x t) (FreshTm4 x t)
freshDecision4 x (DVar _ y) = case indexDecision4 x y of
    FreshYes4 n -> FreshYes4 (FrVar4 n)
    FreshNo4 f -> FreshNo4 (\(FrVar4 n) -> f n)
freshDecision4 x (DCon _ as) = case freshDecisionArgs4 x as of
    FreshYes4 p -> FreshYes4 (FrCon4 p)
    FreshNo4 f -> FreshNo4 (\(FrCon4 p) -> f p)

-- | 'freshDecision4' on a list of generic terms.
freshDecisionList4 :: forall {tag}. foreach (x :: Nat) (ts :: List (Tm4 tag)) -> FreshDecision4 (freshFlagList4 x ts) (FreshTms4 x ts)
freshDecisionList4 _ [] = FreshYes4 FrTmsNil4
freshDecisionList4 x (t : ts) = case freshDecision4 x t of
    FreshYes4 p -> case freshDecisionList4 x ts of
        FreshYes4 q -> FreshYes4 (FrTmsCons4 p q)
        FreshNo4 f -> FreshNo4 (\(FrTmsCons4 _ q) -> f q)
    FreshNo4 f -> FreshNo4 (\(FrTmsCons4 p _) -> f p)

freshDecisionArg4 :: forall {tag}. foreach (x :: Nat) (a :: Arg4 tag) -> FreshDecision4 (freshFlagArg4 x a) (FreshArg4 x a)
freshDecisionArg4 x (AOne t) = case freshDecision4 x t of
    FreshYes4 p -> FreshYes4 (FrOne4 p)
    FreshNo4 f -> FreshNo4 (\(FrOne4 p) -> f p)
freshDecisionArg4 x (AMany ts) = case freshDecisionList4 x ts of
    FreshYes4 p -> FreshYes4 (FrMany4 p)
    FreshNo4 f -> FreshNo4 (\(FrMany4 p) -> f p)
freshDecisionArg4 x (AUnder a) = case freshDecisionArg4 (Succ x) a of
    FreshYes4 p -> FreshYes4 (FrUnder4 p)
    FreshNo4 f -> FreshNo4 (\(FrUnder4 p) -> f p)

freshDecisionArgs4 :: forall {tag}. foreach (x :: Nat) (as :: List (Arg4 tag)) -> FreshDecision4 (freshFlagArgs4 x as) (FreshArgs4 x as)
freshDecisionArgs4 _ [] = FreshYes4 FrArgsNil4
freshDecisionArgs4 x (a : as) = case freshDecisionArg4 x a of
    FreshYes4 p -> case freshDecisionArgs4 x as of
        FreshYes4 q -> FreshYes4 (FrArgsCons4 p q)
        FreshNo4 f -> FreshNo4 (\(FrArgsCons4 _ q) -> f q)
    FreshNo4 f -> FreshNo4 (\(FrArgsCons4 p _) -> f p)

unsubstVar4 ::
    forall {tag} (r :: Repl4 tag).
    foreach (v :: VarSort) (x :: Nat) (c :: Nat) (y :: Nat) ->
    LTNat x c ->
    FreshTm4 x (substVar4 v r (thick c y)) ->
    Neq x y
unsubstVar4 _ x _ y lt p = case tri x y of
    TriLt xy -> NeqLt xy
    TriGt _ Refl yz -> NeqGt (LESucc yz)
    TriEq Refl -> case thickLtE lt of
        Refl -> case p of
            FrVar4 n -> absurd (Ord.neqIrrefl n)

-- | Recover freshness of @x < c@ before substitution at @c@.
unsubstFresh4 ::
    forall {tag}.
    foreach (x :: Nat) (c :: Nat) (r :: Repl4 tag) (t :: Tm4 tag) ->
    LTNat x c ->
    FreshTm4 x (substTm4 c r t) ->
    FreshTm4 x t
unsubstFresh4 x c _ (DVar v y) lt p = FrVar4 (unsubstVar4 v x c y lt p)
unsubstFresh4 x c r (DCon _ as) lt (FrCon4 p) = FrCon4 (unsubstFreshArgs4 x c r as lt p)

-- | 'unsubstFresh4' on a list of generic terms.
unsubstFreshList4 ::
    forall {tag}.
    foreach (x :: Nat) (c :: Nat) (r :: Repl4 tag) (ts :: List (Tm4 tag)) ->
    LTNat x c ->
    FreshTms4 x (substTms4 c r ts) ->
    FreshTms4 x ts
unsubstFreshList4 _ _ _ [] _ FrTmsNil4 = FrTmsNil4
unsubstFreshList4 x c r (t : ts) lt (FrTmsCons4 p q) =
    FrTmsCons4 (unsubstFresh4 x c r t lt p) (unsubstFreshList4 x c r ts lt q)

unsubstFreshArg4 ::
    forall {tag}.
    foreach (x :: Nat) (c :: Nat) (r :: Repl4 tag) (a :: Arg4 tag) ->
    LTNat x c ->
    FreshArg4 x (substArg4 c r a) ->
    FreshArg4 x a
unsubstFreshArg4 x c r (AOne t) lt (FrOne4 p) = FrOne4 (unsubstFresh4 x c r t lt p)
unsubstFreshArg4 x c r (AMany ts) lt (FrMany4 p) = FrMany4 (unsubstFreshList4 x c r ts lt p)
unsubstFreshArg4 x c r (AUnder a) lt (FrUnder4 p) =
    FrUnder4 (unsubstFreshArg4 (Succ x) (Succ c) (shiftRepl4 Zero r) a (LESucc lt) p)

unsubstFreshArgs4 ::
    forall {tag}.
    foreach (x :: Nat) (c :: Nat) (r :: Repl4 tag) (as :: List (Arg4 tag)) ->
    LTNat x c ->
    FreshArgs4 x (substArgs4 c r as) ->
    FreshArgs4 x as
unsubstFreshArgs4 _ _ _ [] _ FrArgsNil4 = FrArgsNil4
unsubstFreshArgs4 x c r (a : as) lt (FrArgsCons4 p q) =
    FrArgsCons4 (unsubstFreshArg4 x c r a lt p) (unsubstFreshArgs4 x c r as lt q)

leSize4 :: LE m n -> Int
leSize4 LEZero = 1
leSize4 (LESucc p) = 1 + leSize4 p

neqSize4 :: Neq x y -> Int
neqSize4 (NeqLt p) = 1 + leSize4 p
neqSize4 (NeqGt p) = 1 + leSize4 p

-- | Force a 'FreshTm4' derivation to its size.
freshTm4Size :: FreshTm4 x t -> Int
freshTm4Size (FrVar4 n) = 1 + neqSize4 n
freshTm4Size (FrCon4 as) = 1 + freshArgs4Size as

-- | Force a 'FreshTms4' derivation to its size.
freshTms4Size :: FreshTms4 x ts -> Int
freshTms4Size FrTmsNil4 = 1
freshTms4Size (FrTmsCons4 p q) = 1 + freshTm4Size p + freshTms4Size q

-- | Force a 'FreshArg4' derivation to its size.
freshArg4Size :: FreshArg4 x a -> Int
freshArg4Size (FrOne4 p) = 1 + freshTm4Size p
freshArg4Size (FrMany4 p) = 1 + freshTms4Size p
freshArg4Size (FrUnder4 p) = 1 + freshArg4Size p

-- | Force a 'FreshArgs4' derivation to its size.
freshArgs4Size :: FreshArgs4 x as -> Int
freshArgs4Size FrArgsNil4 = 1
freshArgs4Size (FrArgsCons4 p q) = 1 + freshArg4Size p + freshArgs4Size q
