{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Type an opening beneath a lexical existential and preserve its runtime erasure.
module DHCore.Dep.ScopedSelector.Nesting (
    Frames (..),
    Nested (..),
    enter,
    nestOpening,
    CloseRTerm,
    composeScope,
    nestErasure,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Insert (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, substShiftRTerms, substSubstRTerm)
import DHCore.Dep.EraseThm.Step (RTerm (..), eraseShift, eraseTerm (..), shiftRTerm (..), substRTerm (..))
import DHCore.Dep.Lemmas (shiftShiftTy)
import DHCore.Dep.ScopedSelector.Scope (ClosedR, Scope (..))
import DHCore.Dep.Syntax (ExistsFlag, Expr, Kind, Ty (..), shiftE (..), shiftKind (..), shiftTy (..))
import DHCore.Dep.Typing (Entry (..), HasType, Is (..), Sig)
import DHCore.Dep.Weaken (tyWk)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Opening a scoped package]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A lexical producer can return a package whose witness refers to the
producer's local binders. Keep the producer in its context and move
the caller beneath the producer's witness and field. The caller has two
binders of its own. Insert each producer binder below those two binders.

At runtime, close the inner package in the outer environment before
substituting it for the caller's field. Each field occurrence then
receives the original expression at its own position.
-}

-- | Store each actual package in the context in which it was typed. The newest package is first.
data Frames (sig :: Sig) (outer :: List Entry) (r :: Ty) (packages :: List Expr) (local :: List Entry) (t :: Ty) where
    Base :: Frames sig g r [] g r
    Push ::
        HasType sig local p (TExists f k a) ->
        Frames sig g r ps local t ->
        Frames sig g r (p : ps) (ETerm a : EType k : local) (shiftTy Zero (shiftTy Zero t))

-- | The body remains typed in the innermost scope.
data Nested sig g r ps e where
    Nested :: Frames sig g r ps local t -> HasType sig local e t -> Nested sig g r ps e

-- | An existing Scope can be the innermost frame, even when its schema mentions an outer witness.
enter :: Frames sig g r ps local t -> Scope sig local p e t -> Nested sig g r (p : ps) e
enter frames (Scope _ _ dp db) = Nested (Push dp frames) db

-- | Close an erased body with its original field and erased witness.
type CloseRTerm p b = substRTerm Zero p (substRTerm (Succ Zero) RAbsurd b)

type One = Succ Zero
type Two = Succ One
type Three = Succ Two
type Beneath p b = substRTerm Two (shiftRTerm One (shiftRTerm Zero p)) (substRTerm Three RAbsurd b)

-- | Closing the inner scope first agrees with closing the outer original beneath its two binders.
compose ::
    foreach (p :: RTerm) (q :: RTerm) (b :: RTerm) ->
    CloseRTerm p (CloseRTerm q b) :~: CloseRTerm (CloseRTerm p q) (Beneath p b)
compose p q b = case substSubstRTerm Zero (Succ Zero) LEZero RAbsurd q (substRTerm (Succ Zero) RAbsurd b) of
    Refl -> case substSubstRTerm (Succ Zero) (Succ (Succ Zero)) (LESucc LEZero) RAbsurd RAbsurd b of
        Refl -> case substSubstRTerm
            Zero
            Zero
            LEZero
            p
            (substRTerm (Succ Zero) RAbsurd q)
            (substRTerm (Succ Zero) RAbsurd (substRTerm (Succ (Succ (Succ Zero))) RAbsurd b)) of
            Refl -> case substSubstRTerm
                (Succ Zero)
                (Succ Zero)
                (LESucc LEZero)
                (shiftRTerm Zero p)
                RAbsurd
                (substRTerm (Succ (Succ (Succ Zero))) RAbsurd b) of
                Refl -> Refl

-- | Compose the existing runtime erasure with an inner package typed under the outer field and witness.
composeScope ::
    foreach (p :: Expr) (q :: Expr) (e :: Expr) ->
    CloseRTerm (eraseTerm p) (ClosedR q e) :~: CloseRTerm (ClosedR p q) (Beneath (eraseTerm p) (eraseTerm e))
composeScope p q e = compose (eraseTerm p) (eraseTerm q) (eraseTerm e)

type Raise t = shiftTy Zero t

-- | Moving an outer type below two fresh binders increases its ordinary lift once.
pastTwo :: foreach (t :: Ty) -> shiftTy Two (Raise (Raise t)) :~: Raise (Raise (Raise t))
pastTwo t = case shiftShiftTy @Zero @Zero LEZero t of
    Refl -> case shiftShiftTy @Zero @(Succ Zero) LEZero (shiftTy Zero t) of
        Refl -> Refl

-- | Place the caller below the producer's binders. See Note [Opening a scoped package].
nestOpening ::
    foreach (sig :: Sig) (g :: List Entry) (f :: ExistsFlag) (k :: Kind) (a :: Ty) (r :: Ty) (body :: Expr) ->
    Scope sig g p producer (TExists f k a) ->
    HasType sig (ETerm a : EType k : g) body (Raise (Raise r)) ->
    Nested sig g r [producer, p] (shiftE Two (shiftE Two body))
nestOpening sig g _ k a r body (Scope (Is outerK) (Is outerA) original produced) consumer =
    let one = Succ Zero
        two = Succ one
        first = tyWk @(EType outerK) sig two (ETerm a : EType k : g) body (InsS (InsS InsZ)) consumer
        second =
            tyWk @(ETerm outerA)
                sig
                two
                (ETerm (shiftTy one a) : EType (shiftKind Zero k) : EType outerK : g)
                (shiftE two body)
                (InsS (InsS InsZ))
                first
     in case pastTwo r of
            Refl -> case pastTwo (shiftTy Zero r) of
                Refl -> Nested (Push produced (Push original Base)) second

-- | A substitution at a freshly inserted slot cancels that insertion.
cancelR :: foreach (c :: Nat) (s :: RTerm) (e :: RTerm) -> substRTerm c s (shiftRTerm c e) :~: e
cancelR c s e = case substShiftRTerms c s [e] of Refl -> Refl

-- | Moving the caller beneath the producer's witness and field preserves its exact closed runtime term.
nestErasure ::
    foreach (p :: Expr) (producer :: Expr) (body :: Expr) ->
    CloseRTerm (eraseTerm p) (ClosedR producer (shiftE Two (shiftE Two body))) :~: CloseRTerm (ClosedR p producer) (eraseTerm body)
nestErasure p producer body =
    let one = Succ Zero
        two = Succ one
        three = Succ two
        shifted = shiftE two body
        b = eraseTerm body
     in case composeScope p producer (shiftE two shifted) of
            Refl -> case eraseShift two shifted of
                Refl -> case eraseShift two body of
                    Refl -> case shiftShiftRTerm @Two @Two (LESucc (LESucc LEZero)) b of
                        Refl -> case cancelR three RAbsurd (shiftRTerm two b) of
                            Refl -> case cancelR two (shiftRTerm one (shiftRTerm Zero (eraseTerm p))) b of
                                Refl -> Refl
