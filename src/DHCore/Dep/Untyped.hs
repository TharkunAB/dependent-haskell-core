{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The erased terms of the consistency proof of the second kernel (Note
[Erased terms] in "DHCore.Dep.Erase"): one syntax for types and
expressions, without type annotations, casts and coercions. The shift and
substitution functions have the lemmas of "DHCore.Lemmas". See Note
[Variable lemmas by comparison] in "DHCore.Arith".

scripts/gen-dep-untyped.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Untyped (
    U (..),
    shiftU (..),
    shiftUs (..),
    substVarU (..),
    substU (..),
    substUs (..),
    instU (..),
    bullet (..),
    appendU (..),
    applyU (..),
    nthU (..),
    shiftApplyU (..),
    substApplyU (..),
    shiftNthU (..),
    substNthU (..),
    shiftAppendU (..),
    substAppendU (..),
    applyAppendU (..),
    substParamsU (..),
    substParamsUs (..),
    shiftParamsU (..),
    shiftParamsUs (..),
    substSubstParamsU (..),
    substSubstParamsUs (..),
    substShiftU (..),
    substShiftUs (..),
    shiftShiftU (..),
    shiftShiftUs (..),
    shiftSubstU (..),
    shiftSubstUs (..),
    shiftInstU (..),
    shiftInstUs (..),
    substSubstU (..),
    substSubstUs (..),
) where

import DHCore.Arith
import DHCore.Lemmas (shiftVarShiftVar, thickShiftVar)
import DHCore.Type (shiftVar, thick)
import DHCore.Typing (Lt (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Erased terms. See Note [Erased terms] in "DHCore.Dep.Erase".
data U
    = -- | A variable.
      UVar Nat
    | -- | A lambda: a term, type or coercion lambda. The body binds index 0.
      ULam U
    | -- | An application to a term, a type or a coercion.
      UApp U U
    | {- | A constructor: the datatype, the constructor and the arguments
      (existential types, a constant for each equation, and fields).
      -}
      UCon Nat Nat (List U)
    | {- | A former that is not a redex: a tag, a datatype and the arguments.
      See Note [Erased terms] in "DHCore.Dep.Erase".
      -}
      UNode Nat Nat (List U)
    | -- | A binder that is not a lambda (the body of a type former).
      UBind U
    | -- | An ordinary match.
      UCase U (List U)
    | -- | A retained match: an alternative also gets a constant.
      UCaseR U (List U)
    | -- | A fixed point. The body binds index 0.
      UFix U
    deriving (Eq, Show)

-- | Make a gap for a new variable at position @c@.
shiftU :: Nat -> U -> U
shiftU c (UVar x) = UVar (shiftVar c x)
shiftU c (ULam a0) = ULam (shiftU (Succ c) a0)
shiftU c (UApp a0 a1) = UApp (shiftU c a0) (shiftU c a1)
shiftU c (UCon a0 a1 a2) = UCon a0 a1 (shiftUs c a2)
shiftU c (UNode a0 a1 a2) = UNode a0 a1 (shiftUs c a2)
shiftU c (UBind a0) = UBind (shiftU (Succ c) a0)
shiftU c (UCase a0 a1) = UCase (shiftU c a0) (shiftUs c a1)
shiftU c (UCaseR a0 a1) = UCaseR (shiftU c a0) (shiftUs c a1)
shiftU c (UFix a0) = UFix (shiftU (Succ c) a0)

-- | 'shiftU' on each term of a list.
shiftUs :: Nat -> List U -> List U
shiftUs _ [] = []
shiftUs c (t : ts) = shiftU c t : shiftUs c ts

-- | The result of a substitution at one variable occurrence.
substVarU :: U -> Maybe Nat -> U
substVarU s Nothing = s
substVarU _ (Just y) = UVar y

{- | Substitute @s@ for the variable at position @c@, and remove @c@ from the
scope.
-}
substU :: Nat -> U -> U -> U
substU c s (UVar x) = substVarU s (thick c x)
substU c s (ULam a0) = ULam (substU (Succ c) (shiftU Zero s) a0)
substU c s (UApp a0 a1) = UApp (substU c s a0) (substU c s a1)
substU c s (UCon a0 a1 a2) = UCon a0 a1 (substUs c s a2)
substU c s (UNode a0 a1 a2) = UNode a0 a1 (substUs c s a2)
substU c s (UBind a0) = UBind (substU (Succ c) (shiftU Zero s) a0)
substU c s (UCase a0 a1) = UCase (substU c s a0) (substUs c s a1)
substU c s (UCaseR a0 a1) = UCaseR (substU c s a0) (substUs c s a1)
substU c s (UFix a0) = UFix (substU (Succ c) (shiftU Zero s) a0)

-- | 'substU' on each term of a list.
substUs :: Nat -> U -> List U -> List U
substUs _ _ [] = []
substUs c s (t : ts) = substU c s t : substUs c s ts

{- | Instantiate the bound variable of a body. A caller of 'substU' and
'substUs' in this module, so that GHC certifies them
(repros/UncalledNotCertified).
-}
instU :: U -> U -> U
instU b a = substU Zero a b

-- | The constant for an erased coercion: the erasure of 'junkTy'.
bullet :: U
bullet = UNode Zero Zero []

-- | Two lists, one after the other.
appendU :: List U -> List U -> List U
appendU [] bs = bs
appendU (a : as) bs = a : appendU as bs

-- | An application to many arguments.
applyU :: U -> List U -> U
applyU f [] = f
applyU f (a : as) = applyU (UApp f a) as

-- | The term at a position of a list, or 'bullet' (written out) when the list is too short.
nthU :: List U -> Nat -> U
nthU [] _ = UNode Zero Zero []
nthU (a : _) Zero = a
nthU (_ : as) (Succ i) = nthU as i

-- | A shift moves into an application to many arguments.
shiftApplyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyU f as) :~: applyU (shiftU c f) (shiftUs c as)
shiftApplyU _ _ [] = Refl
shiftApplyU c f (a : as) = case shiftApplyU c (UApp f a) as of
    Refl -> Refl

-- | A substitution moves into an application to many arguments.
substApplyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyU f as) :~: applyU (substU c s f) (substUs c s as)
substApplyU _ _ _ [] = Refl
substApplyU c s f (a : as) = case substApplyU c s (UApp f a) as of
    Refl -> Refl

-- | A shift moves into a position of a list.
shiftNthU :: foreach (c :: Nat) (as :: List U) (i :: Nat) -> shiftU c (nthU as i) :~: nthU (shiftUs c as) i
shiftNthU _ [] _ = Refl
shiftNthU _ (_ : _) Zero = Refl
shiftNthU c (_ : as) (Succ i) = shiftNthU c as i

-- | A substitution moves into a position of a list.
substNthU :: foreach (c :: Nat) (s :: U) (as :: List U) (i :: Nat) -> substU c s (nthU as i) :~: nthU (substUs c s as) i
substNthU _ _ [] _ = Refl
substNthU _ _ (_ : _) Zero = Refl
substNthU c s (_ : as) (Succ i) = substNthU c s as i

-- | A shift moves into two lists.
shiftAppendU :: foreach (c :: Nat) (as :: List U) (bs :: List U) -> shiftUs c (appendU as bs) :~: appendU (shiftUs c as) (shiftUs c bs)
shiftAppendU _ [] _ = Refl
shiftAppendU c (_ : as) bs = case shiftAppendU c as bs of
    Refl -> Refl

-- | A substitution moves into two lists.
substAppendU :: foreach (c :: Nat) (s :: U) (as :: List U) (bs :: List U) -> substUs c s (appendU as bs) :~: appendU (substUs c s as) (substUs c s bs)
substAppendU _ _ [] _ = Refl
substAppendU c s (_ : as) bs = case substAppendU c s as bs of
    Refl -> Refl

-- | An application to two lists of arguments.
applyAppendU :: foreach (f :: U) (as :: List U) (bs :: List U) -> applyU f (appendU as bs) :~: applyU (applyU f as) bs
applyAppendU _ [] _ = Refl
applyAppendU f (a : as) bs = applyAppendU (UApp f a) as bs

-- | Simultaneous parameter substitution on erased terms, for newtype unfolding.
substParamsU :: List U -> U -> U
substParamsU us (UVar x) = nthU us x
substParamsU us (ULam b) = ULam (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UApp f a) = UApp (substParamsU us f) (substParamsU us a)
substParamsU us (UCon d i as) = UCon d i (substParamsUs us as)
substParamsU us (UNode t d as) = UNode t d (substParamsUs us as)
substParamsU us (UBind b) = UBind (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UCase s alts) = UCase (substParamsU us s) (substParamsUs us alts)
substParamsU us (UCaseR s alts) = UCaseR (substParamsU us s) (substParamsUs us alts)
substParamsU us (UFix b) = UFix (substParamsU (UVar Zero : shiftUs Zero us) b)

-- | 'substParamsU' on each term of a list.
substParamsUs :: List U -> List U -> List U
substParamsUs _ [] = []
substParamsUs us (a : as) = substParamsU us a : substParamsUs us as

-- | A shift moves into parameter substitution on erased terms.
shiftParamsU :: foreach (c :: Nat) (us :: List U) (u :: U) -> shiftU c (substParamsU us u) :~: substParamsU (shiftUs c us) u
shiftParamsU c us (UVar x) = shiftNthU c us x
shiftParamsU c us (ULam b) = case shiftShiftUs (LeZero :: Le Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
shiftParamsU c us (UApp f a) = case shiftParamsU c us f of
    Refl -> case shiftParamsU c us a of
        Refl -> Refl
shiftParamsU c us (UCon _ _ as) = case shiftParamsUs c us as of
    Refl -> Refl
shiftParamsU c us (UNode _ _ as) = case shiftParamsUs c us as of
    Refl -> Refl
shiftParamsU c us (UBind b) = case shiftShiftUs (LeZero :: Le Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
shiftParamsU c us (UCase s alts) = case shiftParamsU c us s of
    Refl -> case shiftParamsUs c us alts of
        Refl -> Refl
shiftParamsU c us (UCaseR s alts) = case shiftParamsU c us s of
    Refl -> case shiftParamsUs c us alts of
        Refl -> Refl
shiftParamsU c us (UFix b) = case shiftShiftUs (LeZero :: Le Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl

-- | 'shiftParamsU' on each term of a list.
shiftParamsUs :: foreach (c :: Nat) (us :: List U) (as :: List U) -> shiftUs c (substParamsUs us as) :~: substParamsUs (shiftUs c us) as
shiftParamsUs _ _ [] = Refl
shiftParamsUs c us (a : as) = case shiftParamsU c us a of
    Refl -> case shiftParamsUs c us as of
        Refl -> Refl

-- | A substitution moves into parameter substitution on erased terms.
substSubstParamsU :: foreach (c :: Nat) (s :: U) (us :: List U) (u :: U) -> substU c s (substParamsU us u) :~: substParamsU (substUs c s us) u
substSubstParamsU c s us (UVar x) = substNthU c s us x
substSubstParamsU c s us (ULam b) = case shiftSubstUs Zero c LeZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
substSubstParamsU c s us (UApp f a) = case substSubstParamsU c s us f of
    Refl -> case substSubstParamsU c s us a of
        Refl -> Refl
substSubstParamsU c s us (UCon _ _ as) = case substSubstParamsUs c s us as of
    Refl -> Refl
substSubstParamsU c s us (UNode _ _ as) = case substSubstParamsUs c s us as of
    Refl -> Refl
substSubstParamsU c s us (UBind b) = case shiftSubstUs Zero c LeZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
substSubstParamsU c s us (UCase s0 alts) = case substSubstParamsU c s us s0 of
    Refl -> case substSubstParamsUs c s us alts of
        Refl -> Refl
substSubstParamsU c s us (UCaseR s0 alts) = case substSubstParamsU c s us s0 of
    Refl -> case substSubstParamsUs c s us alts of
        Refl -> Refl
substSubstParamsU c s us (UFix b) = case shiftSubstUs Zero c LeZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl

-- | 'substSubstParamsU' on each term of a list.
substSubstParamsUs :: foreach (c :: Nat) (s :: U) (us :: List U) (as :: List U) -> substUs c s (substParamsUs us as) :~: substParamsUs (substUs c s us) as
substSubstParamsUs _ _ _ [] = Refl
substSubstParamsUs c s us (a : as) = case substSubstParamsU c s us a of
    Refl -> case substSubstParamsUs c s us as of
        Refl -> Refl

-- | A substitution at a fresh variable cancels a shift.
substShiftU :: foreach (c :: Nat) (s :: U) (t :: U) -> substU c s (shiftU c t) :~: t
substShiftU c _ (UVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftU c s (ULam a0) = case substShiftU (Succ c) (shiftU Zero s) a0 of
    Refl -> Refl
substShiftU c s (UApp a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftU c s a1 of
        Refl -> Refl
substShiftU c s (UCon _ _ a2) = case substShiftUs c s a2 of
    Refl -> Refl
substShiftU c s (UNode _ _ a2) = case substShiftUs c s a2 of
    Refl -> Refl
substShiftU c s (UBind a0) = case substShiftU (Succ c) (shiftU Zero s) a0 of
    Refl -> Refl
substShiftU c s (UCase a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftUs c s a1 of
        Refl -> Refl
substShiftU c s (UCaseR a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftUs c s a1 of
        Refl -> Refl
substShiftU c s (UFix a0) = case substShiftU (Succ c) (shiftU Zero s) a0 of
    Refl -> Refl

-- | 'substShiftU' on each term of a list.
substShiftUs :: foreach (c :: Nat) (s :: U) (t :: List U) -> substUs c s (shiftUs c t) :~: t
substShiftUs _ _ [] = Refl
substShiftUs c s (x : xs) = case substShiftU c s x of
    Refl -> case substShiftUs c s xs of
        Refl -> Refl

-- | Two shifts commute: for @i <= c@.
shiftShiftU ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: U) ->
    shiftU (Succ c) (shiftU i t) :~: shiftU i (shiftU c t)
shiftShiftU le (UVar x) = case shiftVarShiftVar le x of
    Refl -> Refl
shiftShiftU le (ULam a0) = case shiftShiftU (LeSucc le) a0 of
    Refl -> Refl
shiftShiftU le (UApp a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftU le a1 of
        Refl -> Refl
shiftShiftU le (UCon _ _ a2) = case shiftShiftUs le a2 of
    Refl -> Refl
shiftShiftU le (UNode _ _ a2) = case shiftShiftUs le a2 of
    Refl -> Refl
shiftShiftU le (UBind a0) = case shiftShiftU (LeSucc le) a0 of
    Refl -> Refl
shiftShiftU le (UCase a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftUs le a1 of
        Refl -> Refl
shiftShiftU le (UCaseR a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftUs le a1 of
        Refl -> Refl
shiftShiftU le (UFix a0) = case shiftShiftU (LeSucc le) a0 of
    Refl -> Refl

-- | 'shiftShiftU' on each term of a list.
shiftShiftUs ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: List U) ->
    shiftUs (Succ c) (shiftUs i t) :~: shiftUs i (shiftUs c t)
shiftShiftUs _ [] = Refl
shiftShiftUs le (x : xs) = case shiftShiftU le x of
    Refl -> case shiftShiftUs le xs of
        Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubstU ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: U) (t :: U) ->
    substU (Succ c) (shiftU i s) (shiftU i t) :~: shiftU i (substU c s t)
shiftSubstU i c le s (UVar x) = shiftSubstVarU i c le s (tri x c) (dich x i)
shiftSubstU i c le s (ULam a0) = case shiftShiftU (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstU (Succ i) (Succ c) (LeSucc le) (shiftU Zero s) a0 of
        Refl -> Refl
shiftSubstU i c le s (UApp a0 a1) = case shiftSubstU i c le s a0 of
    Refl -> case shiftSubstU i c le s a1 of
        Refl -> Refl
shiftSubstU i c le s (UCon _ _ a2) = case shiftSubstUs i c le s a2 of
    Refl -> Refl
shiftSubstU i c le s (UNode _ _ a2) = case shiftSubstUs i c le s a2 of
    Refl -> Refl
shiftSubstU i c le s (UBind a0) = case shiftShiftU (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstU (Succ i) (Succ c) (LeSucc le) (shiftU Zero s) a0 of
        Refl -> Refl
shiftSubstU i c le s (UCase a0 a1) = case shiftSubstU i c le s a0 of
    Refl -> case shiftSubstUs i c le s a1 of
        Refl -> Refl
shiftSubstU i c le s (UCaseR a0 a1) = case shiftSubstU i c le s a0 of
    Refl -> case shiftSubstUs i c le s a1 of
        Refl -> Refl
shiftSubstU i c le s (UFix a0) = case shiftShiftU (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstU (Succ i) (Succ c) (LeSucc le) (shiftU Zero s) a0 of
        Refl -> Refl

-- | 'shiftSubstU' on each term of a list.
shiftSubstUs ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: U) (t :: List U) ->
    substUs (Succ c) (shiftU i s) (shiftUs i t) :~: shiftUs i (substUs c s t)
shiftSubstUs _ _ _ _ [] = Refl
shiftSubstUs i c le s (x : xs) = case shiftSubstU i c le s x of
    Refl -> case shiftSubstUs i c le s xs of
        Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInstU ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: U) (b :: U) ->
    shiftU c (substU j t b) :~: substU j (shiftU c t) (shiftU (Succ c) b)
shiftInstU j c le t (UVar x) = shiftInstVarU j c le t (tri x j)
shiftInstU j c le t (ULam a0) = case shiftShiftU (LeZero :: Le Zero c) t of
    Refl -> case shiftInstU (Succ j) (Succ c) (LeSucc le) (shiftU Zero t) a0 of
        Refl -> Refl
shiftInstU j c le t (UApp a0 a1) = case shiftInstU j c le t a0 of
    Refl -> case shiftInstU j c le t a1 of
        Refl -> Refl
shiftInstU j c le t (UCon _ _ a2) = case shiftInstUs j c le t a2 of
    Refl -> Refl
shiftInstU j c le t (UNode _ _ a2) = case shiftInstUs j c le t a2 of
    Refl -> Refl
shiftInstU j c le t (UBind a0) = case shiftShiftU (LeZero :: Le Zero c) t of
    Refl -> case shiftInstU (Succ j) (Succ c) (LeSucc le) (shiftU Zero t) a0 of
        Refl -> Refl
shiftInstU j c le t (UCase a0 a1) = case shiftInstU j c le t a0 of
    Refl -> case shiftInstUs j c le t a1 of
        Refl -> Refl
shiftInstU j c le t (UCaseR a0 a1) = case shiftInstU j c le t a0 of
    Refl -> case shiftInstUs j c le t a1 of
        Refl -> Refl
shiftInstU j c le t (UFix a0) = case shiftShiftU (LeZero :: Le Zero c) t of
    Refl -> case shiftInstU (Succ j) (Succ c) (LeSucc le) (shiftU Zero t) a0 of
        Refl -> Refl

-- | 'shiftInstU' on each term of a list.
shiftInstUs ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: U) (b :: List U) ->
    shiftUs c (substUs j t b) :~: substUs j (shiftU c t) (shiftUs (Succ c) b)
shiftInstUs _ _ _ _ [] = Refl
shiftInstUs j c le t (x : xs) = case shiftInstU j c le t x of
    Refl -> case shiftInstUs j c le t xs of
        Refl -> Refl

-- | Two substitutions commute: for @j <= c@.
substSubstU ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: U) (t :: U) (b :: U) ->
    substU c s (substU j t b) :~: substU j (substU c s t) (substU (Succ c) (shiftU j s) b)
substSubstU j c le s t (UVar x) = substSubstVarU j c le s t (tri x j)
substSubstU j c le s t (ULam a0) = case shiftSubstU Zero c LeZero s t of
    Refl -> case shiftShiftU (LeZero :: Le Zero j) s of
        Refl -> case substSubstU (Succ j) (Succ c) (LeSucc le) (shiftU Zero s) (shiftU Zero t) a0 of
            Refl -> Refl
substSubstU j c le s t (UApp a0 a1) = case substSubstU j c le s t a0 of
    Refl -> case substSubstU j c le s t a1 of
        Refl -> Refl
substSubstU j c le s t (UCon _ _ a2) = case substSubstUs j c le s t a2 of
    Refl -> Refl
substSubstU j c le s t (UNode _ _ a2) = case substSubstUs j c le s t a2 of
    Refl -> Refl
substSubstU j c le s t (UBind a0) = case shiftSubstU Zero c LeZero s t of
    Refl -> case shiftShiftU (LeZero :: Le Zero j) s of
        Refl -> case substSubstU (Succ j) (Succ c) (LeSucc le) (shiftU Zero s) (shiftU Zero t) a0 of
            Refl -> Refl
substSubstU j c le s t (UCase a0 a1) = case substSubstU j c le s t a0 of
    Refl -> case substSubstUs j c le s t a1 of
        Refl -> Refl
substSubstU j c le s t (UCaseR a0 a1) = case substSubstU j c le s t a0 of
    Refl -> case substSubstUs j c le s t a1 of
        Refl -> Refl
substSubstU j c le s t (UFix a0) = case shiftSubstU Zero c LeZero s t of
    Refl -> case shiftShiftU (LeZero :: Le Zero j) s of
        Refl -> case substSubstU (Succ j) (Succ c) (LeSucc le) (shiftU Zero s) (shiftU Zero t) a0 of
            Refl -> Refl

-- | 'substSubstU' on each term of a list.
substSubstUs ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: U) (t :: U) (b :: List U) ->
    substUs c s (substUs j t b) :~: substUs j (substU c s t) (substUs (Succ c) (shiftU j s) b)
substSubstUs _ _ _ _ _ [] = Refl
substSubstUs j c le s t (x : xs) = case substSubstU j c le s t x of
    Refl -> case substSubstUs j c le s t xs of
        Refl -> Refl

{- | The variable case of 'shiftSubstU'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftSubstVarU ::
    forall (x :: Nat).
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: U) ->
    Tri x c ->
    Dich x i ->
    substVarU (shiftU i s) (thick (Succ c) (shiftVar i x)) :~: shiftU i (substVarU s (thick c x))
shiftSubstVarU _ _ _ _ (TriLt xc) (Below xi) = case thickLt xc of
    Refl -> case shiftVarLt xi of
        Refl -> case thickLt (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarU _ _ _ _ (TriLt xc) (AtOrAbove ix) = case thickLt xc of
    Refl -> case shiftVarGe ix of
        Refl -> case thickLt (LtSucc xc) of
            Refl -> Refl
shiftSubstVarU _ c le _ TriEq _ = case thickEq c of
    Refl -> case shiftVarGe le of
        Refl -> case thickEq (Succ c) of
            Refl -> Refl
shiftSubstVarU _ _ le _ (TriGt _ cy) _ = case thickGt cy of
    Refl -> case shiftVarGe (leTrans le cy) of
        Refl -> case shiftVarGe (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (LeSucc cy) of
                Refl -> Refl

{- | The variable case of 'shiftInstU'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
shiftInstVarU ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: U) ->
    Tri x j ->
    shiftU c (substVarU t (thick j x)) :~: substVarU (shiftU c t) (thick j (shiftVar (Succ c) x))
shiftInstVarU _ _ le _ (TriLt xj) = case thickLt xj of
    Refl -> case shiftVarLt (ltLeTrans xj le) of
        Refl -> case shiftVarLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarU j _ le _ TriEq = case thickEq j of
    Refl -> case shiftVarLt (leToLtSucc le) of
        Refl -> Refl
shiftInstVarU _ c _ _ (TriGt y jy) = case thickGt jy of
    Refl -> case thickGt (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

{- | The variable case of 'substSubstU'. See Note [Erased variables in
variable lemmas] in "DHCore.Lemmas".
-}
substSubstVarU ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: U) (t :: U) ->
    Tri x j ->
    substU c s (substVarU t (thick j x))
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) x))
substSubstVarU _ _ le _ _ (TriLt xj) = case thickLt xj of
    Refl -> case thickLt (ltLeTrans xj le) of
        Refl -> case thickLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarU j _ le _ _ TriEq = case thickEq j of
    Refl -> case thickLt (leToLtSucc le) of
        Refl -> Refl
substSubstVarU j c le s t (TriGt y jy) = case thickGt jy of
    Refl -> substSubstAboveU j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarU'. The variable @y@
is erased here.
-}
substSubstAboveU ::
    forall (y :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: U) (t :: U) ->
    Le j y ->
    Tri y c ->
    substU c s (UVar y)
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) (Succ y)))
substSubstAboveU _ _ _ _ _ jy (TriLt yc) = case thickLt yc of
    Refl -> case thickLt (LtSucc yc) of
        Refl -> case thickGt jy of
            Refl -> Refl
substSubstAboveU j c _ s t _ TriEq = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case substShiftU j (substU c s t) s of
            Refl -> Refl
substSubstAboveU _ _ le _ _ _ (TriGt _ cz) = case thickGt cz of
    Refl -> case thickGt (LeSucc cz) of
        Refl -> case thickGt (leTrans le cz) of
            Refl -> Refl
