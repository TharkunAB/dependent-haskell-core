{-# LANGUAGE DependentTypes, NoListTuplePuns #-}

{- | Negative control for a Kripke function predicate.

'RedArrK' has the shape of the function predicate of a context-indexed
Kripke logical relation: a field that quantifies over a weakening @w@, a
context @g'@, a typed weakening @WkOk w g' g@ and a well-formed-context
premise. The domain predicate @pa@ is to the left of the arrow, and the
codomain predicate @pb@ is to the right.

  * 'SelfLeft' passes itself as @pa@ (control).
  * 'DirectLeft' has the same occurrence without the parameter (control).
  * 'SelfRight' passes itself as @pb@ only (twin).

Expected: GHC-92841 (-Wnon-positive-datatypes) for 'SelfLeft' and for
'DirectLeft', and no warning for 'SelfRight'.

Compiler: dependent-haskell f70e121ca1 (GHC 10.1.20261206).
Command: ghc -O0 -fno-code -ddump-totality -Wnon-positive-datatypes KripkeNonPositive.hs
-}
module KripkeNonPositive where

import Data.Kind (Type)
import GHC.List (List)

data N = Z | S N

data Entry = EA | EB

data Expr = EVar N | EApp Expr Expr

data Wk = WkId | WkStep Wk | WkLift Wk

-- | A typed weakening (without the action on entries).
type WkOk :: Wk -> List Entry -> List Entry -> Type
data WkOk w g' g where
    WkOkId :: WkOk WkId g g
    WkOkStep :: WkOk w g' g -> WkOk (WkStep w) (en : g') g
    WkOkLift :: WkOk w g' g -> WkOk (WkLift w) (en : g') (en : g)

-- | A well-formed-context premise.
type WfCtx :: List Entry -> Type
data WfCtx g where
    WfNil :: WfCtx []
    WfCons :: WfCtx g -> WfCtx (en : g)

-- | A base predicate.
type Base :: List Entry -> Expr -> Type
data Base g e where
    Base :: Base g e

-- | The function predicate with a Kripke field.
type RedArrK :: (List Entry -> Expr -> Type) -> (List Entry -> Expr -> Type) -> List Entry -> Expr -> Type
data RedArrK pa pb g e where
    RedArrK ::
        (forall w g' u. WkOk w g' g -> WfCtx g' -> pa g' u -> pb g' (EApp e u)) ->
        RedArrK pa pb g e

-- | Control: the datatype is the domain predicate of its Kripke field.
type SelfLeft :: List Entry -> Expr -> Type
data SelfLeft g e where
    SelfLeftBase :: Base g e -> SelfLeft g e
    SelfLeftArr :: RedArrK SelfLeft Base g e -> SelfLeft g e

-- | Control: the same occurrence without the parameter.
type DirectLeft :: List Entry -> Expr -> Type
data DirectLeft g e where
    DirectLeftBase :: Base g e -> DirectLeft g e
    DirectLeftArr ::
        (forall w g' u. WkOk w g' g -> WfCtx g' -> DirectLeft g' u -> Base g' (EApp e u)) ->
        DirectLeft g e

-- | Twin: the datatype is the codomain predicate only.
type SelfRight :: List Entry -> Expr -> Type
data SelfRight g e where
    SelfRightBase :: Base g e -> SelfRight g e
    SelfRightArr :: RedArrK Base SelfRight g e -> SelfRight g e
