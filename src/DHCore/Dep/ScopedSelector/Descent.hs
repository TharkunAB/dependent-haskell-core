{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Accessibility of silent exits, authentic releases, and silent local steps.
module DHCore.Dep.ScopedSelector.Descent (State (..), Quiet, exit, release, inside, runtime (..), unchanged, accessible) where

import DHCore.Arith (LE (..), LTNat, ltLeTrans)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Preserve.Open (openVisible)
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..))
import DHCore.Dep.ScopedSelector.Nesting (Frames, Nested (..), enter)
import DHCore.Dep.ScopedSelector.Scope (ClosedR, Scope (..))
import qualified DHCore.Dep.ScopedSelector.Suffix as S
import DHCore.Dep.Step (PackedWitness, Step, StepsTo)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl, ltSuccToLe, notLtZero)
import Data.Relation.WellFounded.Dependent (Acc (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The newest package is at the head of the frame stack.
data State = At (List Expr) Expr

-- | Interpret the body after closing every lexical frame.
runtime :: State -> RTerm
runtime (At ps e) = closeFrames ps (eraseTerm e)

-- | The successor comes first, as required by accessibility.
data Quiet (sig :: Sig) (g :: List Entry) (r :: Ty) (next :: State) (current :: State) where
    Pop ::
        Is u ->
        Nested sig g r (p : ps) e ->
        Nested sig g r ps u ->
        ClosedR p e :~: eraseTerm u ->
        Quiet sig g r (At ps u) (At (p : ps) e)
    Body ::
        Is u ->
        Nested sig g r ps e ->
        Nested sig g r ps u ->
        Step sig e u ->
        eraseTerm e :~: eraseTerm u ->
        LTNat (headCastWeight u) (headCastWeight e) ->
        Quiet sig g r (At ps u) (At ps e)

-- | Discharge an existing suffix exit checked in the parent scope.
exit ::
    foreach (u :: Expr) ->
    Frames sig g r ps local t ->
    Scope sig local p e t ->
    HasType sig local u t ->
    S.Suffix sig local p e t u ->
    Maybe (Quiet sig g r (At ps u) (At (p : ps) e))
exit u frames frame d (S.Exit Refl same _) = Just (Pop (Is u) (enter frames frame) (Nested frames d) same)
exit _ _ _ _ S.More{} = Nothing

-- | Return the body to its parent scope after authenticating the actual package cursor.
release ::
    foreach
        (sig :: Sig)
        (local :: List Entry)
        (f :: ExistsFlag)
        (k :: Kind)
        (a :: Ty)
        (p :: Expr)
        (terminal :: Expr)
        (w :: Ty)
        (e :: Expr)
        (t :: Ty) ->
    Frames sig g r ps local t ->
    PackedWitness sig terminal (TExists f k a) w ->
    StepsTo sig p terminal ->
    HasType sig local p (TExists f k a) ->
    HasType sig local terminal (TExists f k a) ->
    HasKind sig local w k ->
    HasType sig (ETerm a : EType k : local) e (shiftTy Zero (shiftTy Zero t)) ->
    Quiet sig g r (At ps (openPackBody w (EObservedField (TExists f k a) p terminal) e)) (At (p : ps) e)
release sig local f k a p terminal w e t frames observed steps dp dt kw de =
    Pop
        (Is (openPackBody w (EObservedField (TExists f k a) p terminal) e))
        (enter frames (Scope (Is k) (Is a) dp de))
        (Nested frames (openVisible sig local k a w (EObservedField (TExists f k a) p terminal) e t kw (TyObservedField observed dp dt steps) de))
        (rStepUnique RSLet (eraseOpenPack w (EObservedField (TExists f k a) p terminal) e de))

-- | Retain only the zero-step branch of the existing weighted erasure theorem.
inside ::
    foreach (sig :: Sig) (e :: Expr) (u :: Expr) ->
    Frames sig g r ps local t ->
    HasType sig local e t ->
    HasType sig local u t ->
    Step sig e u ->
    Maybe (Quiet sig g r (At ps u) (At ps e))
inside sig e u frames de du st = case eraseStepW sig e de st of
    SimZeroW same smaller -> Just (Body (Is u) (Nested frames de) (Nested frames du) st same smaller)
    SimOneW _ -> Nothing

-- | The complete nested runtime interpretation is unchanged.
unchanged :: foreach (next :: State) (cur :: State) -> Quiet sig g r next cur -> runtime cur :~: runtime next
unchanged (At _ _) (At (_ : _) _) (Pop _ _ _ Refl) = Refl
unchanged (At _ _) (At _ _) (Body _ _ _ _ Refl _) = Refl

{- Note [Silent lexical transitions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Order configurations first by the number of frames and then by headCastWeight.
A local SimZeroW step reduces the weight. An exit or an authenticated release
removes the innermost frame. Release can increase the weight of the body.
The induction on the frame stack therefore allows every weight in the parent.

The relation contains no rule that pushes a frame or advances a witness cursor.
A real erased step can return to the same runtime expression. Its SimOneW
derivation excludes it from this relation even when its endpoints are equal.
-}

-- | After the newest frame is removed, all body weights are accessible in its parent.
data Parent sig g r ps where
    Root :: Parent sig g r []
    Above :: (foreach (u :: Expr) -> Acc (Quiet sig g r) (At ps u)) -> Parent sig g r (p : ps)

-- | A body step reduces the computed upper bound. Popping a frame resets it.
atWeight :: Parent sig g r ps -> foreach (n :: Nat) -> LE (headCastWeight e) n -> Acc (Quiet sig g r) (At ps e)
atWeight parent n bound = Acc $ \case
    Pop (Is u) _ _ _ -> case parent of Above lower -> lower u
    Body _ _ _ _ _ smaller -> case n of
        Zero -> case notLtZero (ltLeTrans smaller bound) of {}
        Succ m -> atWeight parent m (ltSuccToLe (ltLeTrans smaller bound))

-- | Closing one frame can expose a body of any weight in the smaller stack.
parents :: foreach (ps :: List Expr) -> Parent sig g r ps
parents [] = Root
parents (_ : ps) = let previous = parents ps in Above (\u -> atWeight previous (headCastWeight u) (leRefl (headCastWeight u)))

-- | The primary induction is on the actual frame stack. The secondary induction uses the body's weight.
accessible :: foreach (ps :: List Expr) (e :: Expr) -> Acc (Quiet sig g r) (At ps e)
accessible ps e = atWeight (parents ps) (headCastWeight e) (leRefl (headCastWeight e))
