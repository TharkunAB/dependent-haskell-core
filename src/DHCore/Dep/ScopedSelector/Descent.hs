{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Accessibility of silent exits, authentic releases, and silent local steps.
module DHCore.Dep.ScopedSelector.Descent (
    State (..),
    Quiet (..),
    QuietStep (..),
    exit,
    release,
    releaseFrame,
    inside,
    runtime (..),
    unchanged,
    accessible,
) where

import DHCore.Arith (LE (..), LTNat, ltLeTrans)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Preserve.Open (openVisible)
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..))
import DHCore.Dep.ScopedSelector.Nesting (Frames, Nested (..), enter)
import DHCore.Dep.ScopedSelector.Release (ReleasedFrame (..), Removed (..))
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

{- Note [Well-founded silent descent under erased existentials]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In System DC (Weirich et al. 2017, ICFP; DOI: 10.1145/3110275) and Pico
(Eisenberg 2016, Ch. 5; arXiv:1610.07978), coercion-pushing steps and
existential frame releases erase to zero runtime steps ('RStep'). To prove
converse erasure simulation without losing termination, every silent step
('Pop', 'PopAt', 'Body') must strictly decrease a well-founded measure.

'accessible' proves well-foundedness ('Data.Relation.WellFounded.Dependent.Acc')
under the lexicographic measure @(length ps, headCastWeight e)@: frame exits
and arbitrary-depth releases ('PopAt') strictly shorten the frame stack @ps@,
while silent local steps ('Body') keep @ps@ fixed and strictly decrease
'headCastWeight'.
-}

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
    PopAt ::
        Is ps' ->
        Is u ->
        Removed ps ps' ->
        Nested sig g r ps e ->
        Nested sig g r ps' u ->
        closeFrames ps (eraseTerm e) :~: closeFrames ps' (eraseTerm u) ->
        Quiet sig g r (At ps' u) (At ps e)
    Body ::
        Is u ->
        Nested sig g r ps e ->
        Nested sig g r ps u ->
        Step sig local e u ->
        eraseTerm e :~: eraseTerm u ->
        LTNat (headCastWeight u) (headCastWeight e) ->
        Quiet sig g r (At ps u) (At ps e)

-- | Existentially packaged silent transition out of a configuration.
data QuietStep sig g r cur where
    QuietStep :: Is next -> Quiet sig g r next cur -> QuietStep sig g r cur

-- | Lift an arbitrary-depth 'ReleasedFrame' into a well-founded 'Quiet' transition.
releaseFrame ::
    Nested sig g r ps e ->
    ReleasedFrame sig g r ps e ->
    QuietStep sig g r (At ps e)
releaseFrame cur (ReleasedFrame (Is ps') (Is e') rem' next eq) =
    QuietStep (Is (At ps' e')) (PopAt (Is ps') (Is e') rem' cur next eq)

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
    PackedWitness sig local terminal (TExists f k a) w ->
    StepsTo sig local p terminal ->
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
    Step sig local e u ->
    Maybe (Quiet sig g r (At ps u) (At ps e))
inside sig e u frames de du st = case eraseStepW sig e de st of
    SimZeroW same smaller -> Just (Body (Is u) (Nested frames de) (Nested frames du) st same smaller)
    SimOneW _ -> Nothing

-- | The complete nested runtime interpretation is unchanged.
unchanged :: foreach (next :: State) (cur :: State) -> Quiet sig g r next cur -> runtime cur :~: runtime next
unchanged (At _ _) (At (_ : _) _) (Pop _ _ _ Refl) = Refl
unchanged (At _ _) (At _ _) (PopAt _ _ _ _ _ eq) = eq
unchanged (At _ _) (At _ _) (Body _ _ _ _ Refl _) = Refl

{- Note [Silent lexical transitions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Order configurations first by the number of frames and then by headCastWeight.
A local SimZeroW step reduces the weight. An exit or an authenticated release
at any stack depth removes one frame ('Pop' or 'PopAt'). Release can increase
the weight of the body. The primary induction on the frame count therefore
allows every weight in the shorter stack.

The relation contains no rule that pushes a frame or advances a witness cursor.
A real erased step can return to the same runtime expression. Its SimOneW
derivation excludes it from this relation even when its endpoints are equal.
-}

-- | Number of suspended package frames on the stack.
stackLen :: List Expr -> Nat
stackLen [] = Zero
stackLen (_ : ps) = Succ (stackLen ps)

-- | Removing a frame at any depth strictly reduces 'stackLen' by one.
removedLen :: foreach (ps :: List Expr) (ps' :: List Expr) -> Removed ps ps' -> Succ (stackLen ps') :~: stackLen ps
removedLen (_ : _) _ DropHere = Refl
removedLen (_ : ps) (_ : ps') (DropThere rem') = case removedLen ps ps' rem' of Refl -> Refl

-- | All states whose frame count is at most @d@ and body weight is at most @n@ are accessible.
atDepthWeight ::
    foreach (d :: Nat) (ps :: List Expr) ->
    LE (stackLen ps) d ->
    foreach (n :: Nat) (e :: Expr) ->
    LE (headCastWeight e) n ->
    Acc (Quiet sig g r) (At ps e)
atDepthWeight d ps dBound n e wBound =
    Acc
        ( \step -> case step of
            Pop (Is u) _ _ _ -> case ps of
                _ : ps0 -> case d of
                    Zero -> case dBound of {}
                    Succ d' -> case dBound of
                        LESucc dBound' -> atDepthWeight d' ps0 dBound' (headCastWeight u) u (leRefl (headCastWeight u))
            PopAt (Is ps') (Is u) rem' _ _ _ -> case removedLen ps ps' rem' of
                Refl -> case d of
                    Zero -> case dBound of {}
                    Succ d' -> case dBound of
                        LESucc dBound' -> atDepthWeight d' ps' dBound' (headCastWeight u) u (leRefl (headCastWeight u))
            Body (Is u) _ _ _ _ smaller -> case n of
                Zero -> case notLtZero (ltLeTrans smaller wBound) of {}
                Succ n' -> atDepthWeight d ps dBound n' u (ltSuccToLe (ltLeTrans smaller wBound))
        )

-- | The primary induction is on the frame count. The secondary induction uses the body's weight.
accessible :: foreach (ps :: List Expr) (e :: Expr) -> Acc (Quiet sig g r) (At ps e)
accessible ps e = atDepthWeight (stackLen ps) ps (leRefl (stackLen ps)) (headCastWeight e) e (leRefl (headCastWeight e))
