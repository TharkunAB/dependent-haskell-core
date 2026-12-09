{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
-- A data type whose kind quantifies over a matchability ('{m}') rejects a
-- constructor with an existential retained binder: the existential sets
-- the matchability to 'Unmatchable'. The same constructor with an erased
-- existential is accepted.
--
-- Expected: 'Retained' and 'Erased' compile.
-- Actual:   'Erased' compiles. 'Retained' fails with GHC-25897:
--           "Couldn't match kind 'm' with 'Unmatchable'. Expected kind
--           'a %Unmatchable -> a %Unmatchable -> a', but 'op' has kind
--           'a %m -> a %m -> a'", at the argument 'op' of the result type.
--           The constructor does not apply 'op', so the application is not
--           the cause. The carrier as a visible binder
--           ('forall (a :: Type) -> forall {m :: Matchability}. ...') gives
--           the same error.
-- Workaround: put the retained existential in a wrapper whose kind has no
--           matchability, for example 'Exists (p :: b -> Type)' with
--           'MkExists :: foreach (y :: b) -> p y -> Exists p', and state
--           the law as a data type indexed by the element. The erased form
--           ('Erased') compiles, but the totality checker reports a data
--           type non-positive when such an existential of a type-holding
--           kind occurs in a field with universal parameters (Note [Sealed
--           equational-law existentials in positivity] in
--           GHC.Core.Positivity).
module ExistentialForeachMatchability where

import Data.Kind (Type)
import Data.Type.Equality ((:~:))
import GHC.Matchability (Matchability)

type Retained :: forall {a :: Type} {m :: Matchability}. (a %m -> a %m -> a) -> Type
data Retained op where
  MkRetained ::
    forall (a :: Type) {m :: Matchability} (op :: a %m -> a %m -> a).
    foreach (i :: a) -> (i :~: i) -> Retained op

type Erased :: forall {a :: Type} {m :: Matchability}. (a %m -> a %m -> a) -> Type
data Erased op where
  MkErased ::
    forall (a :: Type) {m :: Matchability} (op :: a %m -> a %m -> a) (i :: a).
    (i :~: i) -> Erased op
