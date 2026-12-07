{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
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

import DHCore.Arith (LE (..), shiftVarShiftVarE)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import qualified Data.Syntax.DeBruijn.Dependent as DB
import Data.Type.Equality (sym, (:~:) (Refl))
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
-- Isomorphism to Data.Syntax.DeBruijn.Dependent.Tm1
-- ---------------------------------------------------------------------------

embedTm1 :: forall {tag}. Tm1 tag -> DB.Tm1 tag
embedTm1 (DVar x) = DB.DVar FZ x
embedTm1 (DCon tag args) = DB.DCon tag (embedArgs1 args)

embedTms1 :: forall {tag}. List (Tm1 tag) -> List (DB.Tm1 tag)
embedTms1 [] = []
embedTms1 (t : ts) = embedTm1 t : embedTms1 ts

embedArg1 :: forall {tag}. Arg1 tag -> DB.Arg (Succ Zero) tag
embedArg1 (AOne t) = DB.AOne (embedTm1 t)
embedArg1 (AMany ts) = DB.AMany (embedTms1 ts)
embedArg1 (AUnder a) = DB.AUnder (embedArg1 a)

embedArgs1 :: forall {tag}. List (Arg1 tag) -> List (DB.Arg (Succ Zero) tag)
embedArgs1 [] = []
embedArgs1 (a : as) = embedArg1 a : embedArgs1 as

projTm1 :: forall {tag}. DB.Tm1 tag -> Tm1 tag
projTm1 (DB.DVar FZ x) = DVar x
projTm1 (DB.DVar (FS i) _) = case i of {}
projTm1 (DB.DCon tag args) = DCon tag (projArgs1 args)

projTms1 :: forall {tag}. List (DB.Tm1 tag) -> List (Tm1 tag)
projTms1 [] = []
projTms1 (t : ts) = projTm1 t : projTms1 ts

projArg1 :: forall {tag}. DB.Arg (Succ Zero) tag -> Arg1 tag
projArg1 (DB.AOne t) = AOne (projTm1 t)
projArg1 (DB.AMany ts) = AMany (projTms1 ts)
projArg1 (DB.AUnder a) = AUnder (projArg1 a)

projArgs1 :: forall {tag}. List (DB.Arg (Succ Zero) tag) -> List (Arg1 tag)
projArgs1 [] = []
projArgs1 (a : as) = projArg1 a : projArgs1 as

projEmbedTm1 :: forall {tag}. foreach (t :: Tm1 tag) -> projTm1 (embedTm1 t) :~: t
projEmbedTm1 (DVar _) = Refl
projEmbedTm1 (DCon _ args) = case projEmbedArgs1 args of Refl -> Refl

projEmbedTms1 :: forall {tag}. foreach (ts :: List (Tm1 tag)) -> projTms1 (embedTms1 ts) :~: ts
projEmbedTms1 [] = Refl
projEmbedTms1 (t : ts) = case projEmbedTm1 t of
    Refl -> case projEmbedTms1 ts of Refl -> Refl

projEmbedArg1 :: forall {tag}. foreach (a :: Arg1 tag) -> projArg1 (embedArg1 a) :~: a
projEmbedArg1 (AOne t) = case projEmbedTm1 t of Refl -> Refl
projEmbedArg1 (AMany ts) = case projEmbedTms1 ts of Refl -> Refl
projEmbedArg1 (AUnder a) = case projEmbedArg1 a of Refl -> Refl

projEmbedArgs1 :: forall {tag}. foreach (as :: List (Arg1 tag)) -> projArgs1 (embedArgs1 as) :~: as
projEmbedArgs1 [] = Refl
projEmbedArgs1 (a : as) = case projEmbedArg1 a of
    Refl -> case projEmbedArgs1 as of Refl -> Refl

embedTm1Inj :: forall {tag}. foreach (a :: Tm1 tag) (b :: Tm1 tag) -> embedTm1 a :~: embedTm1 b -> a :~: b
embedTm1Inj a b eq = case projEmbedTm1 a of
    Refl -> case projEmbedTm1 b of
        Refl -> case eq of Refl -> Refl

embedShiftTm1 :: forall {tag}. foreach (c :: Nat) (t :: Tm1 tag) -> embedTm1 (shiftTm1 c t) :~: DB.shiftTm c (embedTm1 t)
embedShiftTm1 _ (DVar _) = Refl
embedShiftTm1 c (DCon _ args) = case embedShiftArgs1 c args of Refl -> Refl

embedShiftTms1 :: forall {tag}. foreach (c :: Nat) (ts :: List (Tm1 tag)) -> embedTms1 (shiftTms1 c ts) :~: DB.shiftTms c (embedTms1 ts)
embedShiftTms1 _ [] = Refl
embedShiftTms1 c (t : ts) = case embedShiftTm1 c t of
    Refl -> case embedShiftTms1 c ts of Refl -> Refl

embedShiftArg1 :: forall {tag}. foreach (c :: Nat) (a :: Arg1 tag) -> embedArg1 (shiftArg1 c a) :~: DB.shiftArg c (embedArg1 a)
embedShiftArg1 c (AOne t) = case embedShiftTm1 c t of Refl -> Refl
embedShiftArg1 c (AMany ts) = case embedShiftTms1 c ts of Refl -> Refl
embedShiftArg1 c (AUnder a) = case embedShiftArg1 (Succ c) a of Refl -> Refl

embedShiftArgs1 :: forall {tag}. foreach (c :: Nat) (as :: List (Arg1 tag)) -> embedArgs1 (shiftArgs1 c as) :~: DB.shiftArgs c (embedArgs1 as)
embedShiftArgs1 _ [] = Refl
embedShiftArgs1 c (a : as) = case embedShiftArg1 c a of
    Refl -> case embedShiftArgs1 c as of Refl -> Refl

embedSubstVar1 ::
    forall {tag}.
    foreach (s :: Tm1 tag) (m :: Maybe Nat) ->
    embedTm1 (substVar1 s m) :~: DB.substVar FZ (DB.singleRepl (embedTm1 s)) m
embedSubstVar1 _ Nothing = Refl
embedSubstVar1 _ (Just _) = Refl

embedSubstTm1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (t :: Tm1 tag) ->
    embedTm1 (substTm1 c s t) :~: DB.substTm c (DB.singleRepl (embedTm1 s)) (embedTm1 t)
embedSubstTm1 c s (DVar x) = embedSubstVar1 s (thick c x)
embedSubstTm1 c s (DCon _ args) = case embedSubstArgs1 c s args of Refl -> Refl

embedSubstTms1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (ts :: List (Tm1 tag)) ->
    embedTms1 (substTms1 c s ts) :~: DB.substTms c (DB.singleRepl (embedTm1 s)) (embedTms1 ts)
embedSubstTms1 _ _ [] = Refl
embedSubstTms1 c s (t : ts) = case embedSubstTm1 c s t of
    Refl -> case embedSubstTms1 c s ts of Refl -> Refl

embedSubstArg1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (a :: Arg1 tag) ->
    embedArg1 (substArg1 c s a) :~: DB.substArg c (DB.singleRepl (embedTm1 s)) (embedArg1 a)
embedSubstArg1 c s (AOne t) = case embedSubstTm1 c s t of Refl -> Refl
embedSubstArg1 c s (AMany ts) = case embedSubstTms1 c s ts of Refl -> Refl
embedSubstArg1 c s (AUnder a) = case embedShiftTm1 Zero s of
    Refl -> case embedSubstArg1 (Succ c) (shiftTm1 Zero s) a of Refl -> Refl

embedSubstArgs1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (as :: List (Arg1 tag)) ->
    embedArgs1 (substArgs1 c s as) :~: DB.substArgs c (DB.singleRepl (embedTm1 s)) (embedArgs1 as)
embedSubstArgs1 _ _ [] = Refl
embedSubstArgs1 c s (a : as) = case embedSubstArg1 c s a of
    Refl -> case embedSubstArgs1 c s as of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 1. substShift
-- ---------------------------------------------------------------------------

-- | A substitution at a fresh variable cancels a shift.
substShift1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (t :: Tm1 tag) ->
    substTm1 c s (shiftTm1 c t) :~: t
substShift1 c s t =
    embedTm1Inj (substTm1 c s (shiftTm1 c t)) t $
        case embedSubstTm1 c s (shiftTm1 c t) of
            Refl -> case embedShiftTm1 c t of
                Refl -> DB.substShiftTm c (DB.singleRepl (embedTm1 s)) (embedTm1 t)

-- | 'substShift1' on each term of a list.
substShiftList1 ::
    forall {tag}.
    foreach (c :: Nat) (s :: Tm1 tag) (ts :: List (Tm1 tag)) ->
    substTms1 c s (shiftTms1 c ts) :~: ts
substShiftList1 _ _ [] = Refl
substShiftList1 c s (t : ts) = case substShift1 c s t of
    Refl -> case substShiftList1 c s ts of Refl -> Refl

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

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubst1 ::
    forall {tag}.
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) ->
    substTm1 (Succ c) (shiftTm1 i s) (shiftTm1 i t) :~: shiftTm1 i (substTm1 c s t)
shiftSubst1 i c le s t =
    embedTm1Inj (substTm1 (Succ c) (shiftTm1 i s) (shiftTm1 i t)) (shiftTm1 i (substTm1 c s t)) $
        case embedSubstTm1 (Succ c) (shiftTm1 i s) (shiftTm1 i t) of
            Refl -> case embedShiftTm1 i s of
                Refl -> case embedShiftTm1 i t of
                    Refl -> case embedShiftTm1 i (substTm1 c s t) of
                        Refl -> case embedSubstTm1 c s t of
                            Refl -> sym (DB.shiftSubstTm i c le (DB.singleRepl (embedTm1 s)) (embedTm1 t))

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

-- ---------------------------------------------------------------------------
-- 4. shiftInst
-- ---------------------------------------------------------------------------

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInst1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Tm1 tag) (b :: Tm1 tag) ->
    shiftTm1 c (substTm1 j t b) :~: substTm1 j (shiftTm1 c t) (shiftTm1 (Succ c) b)
shiftInst1 j c le t b =
    embedTm1Inj (shiftTm1 c (substTm1 j t b)) (substTm1 j (shiftTm1 c t) (shiftTm1 (Succ c) b)) $
        case embedShiftTm1 c (substTm1 j t b) of
            Refl -> case embedSubstTm1 j t b of
                Refl -> case embedSubstTm1 j (shiftTm1 c t) (shiftTm1 (Succ c) b) of
                    Refl -> case embedShiftTm1 c t of
                        Refl -> case embedShiftTm1 (Succ c) b of
                            Refl -> DB.shiftInstTm j c le (DB.singleRepl (embedTm1 t)) (embedTm1 b)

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

-- ---------------------------------------------------------------------------
-- 5. substSubst
-- ---------------------------------------------------------------------------

-- | Two substitutions commute: for @j <= c@.
substSubst1 ::
    forall {tag}.
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Tm1 tag) (t :: Tm1 tag) (b :: Tm1 tag) ->
    substTm1 c s (substTm1 j t b)
        :~: substTm1 j (substTm1 c s t) (substTm1 (Succ c) (shiftTm1 j s) b)
substSubst1 j c le s t b =
    embedTm1Inj
        (substTm1 c s (substTm1 j t b))
        (substTm1 j (substTm1 c s t) (substTm1 (Succ c) (shiftTm1 j s) b))
        $ case embedSubstTm1 c s (substTm1 j t b) of
            Refl -> case embedSubstTm1 j t b of
                Refl -> case embedSubstTm1 j (substTm1 c s t) (substTm1 (Succ c) (shiftTm1 j s) b) of
                    Refl -> case embedSubstTm1 c s t of
                        Refl -> case embedSubstTm1 (Succ c) (shiftTm1 j s) b of
                            Refl -> case embedShiftTm1 j s of
                                Refl -> DB.substSubstTm j c le (DB.singleRepl (embedTm1 t)) (DB.singleRepl (embedTm1 s)) (embedTm1 b)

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
