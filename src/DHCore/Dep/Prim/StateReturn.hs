{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | State and payload for a native worker that returns both arguments.
module DHCore.Dep.Prim.StateReturn (
    ReturnLane (..),
    ReturnPair (..),
    StateReturn (..),
    checkStateReturn,
    StateReturnRun (..),
    stateReturnResult,
    stateReturnPayloadValue,
    selectStateReturnPayload,
) where

import DHCore.Dep.EraseThm.Step (RStepsTo, RTerm (RApp), eraseTerm (..))
import DHCore.Dep.Logical.SoloWorker (selectNativeSolo)
import DHCore.Dep.Step (Star (StarRefl))
import DHCore.Dep.Syntax (Expr (..), Kind (KType), Ty (..), substE (..), termRepl (..))
import DHCore.Dep.Typing (Entry (..), HasKind (..), HasType (..), LookupEntry (..), Value (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Tuple (Tuple2)

-- | A term slot in the native telescope, or an unboxed unit field.
data ReturnLane = StateSlot Nat | LiftedSlot Nat | UnitField
    deriving (Eq, Show)

-- | The ordered lanes of the native result.
data ReturnPair = ReturnPair ReturnLane ReturnLane
    deriving (Eq, Show)

{- Note [State return and its lifted field]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The native worker binds a type, a lifted argument and a State# RealWorld
argument, in that order. The pair returns the state from slot zero and
the lifted argument from slot one. In the existing term context for the
lifted field, only the type and lifted argument remain. This places the
lifted argument at slot zero in its ordinary typing proof.

This separate state judgment retains the token in the abstract result.
The ordinary one-field result describes its physical payload after the
zero-bit state field is removed. An unboxed unit has no state identity.
-}

-- | The native pair returns the original state and a typed lifted field.
type StateReturn :: ReturnPair -> Type
data StateReturn pair where
    CheckedStateReturn ::
        HasType [] [ETerm (TVar Zero), EType KType] (ESolo (EVar Zero)) (TSolo (TVar (Succ Zero))) ->
        StateReturn ('ReturnPair (StateSlot Zero) (LiftedSlot (Succ Zero)))

-- | Check both lanes against the native binder order.
checkStateReturn :: foreach (pair :: ReturnPair) -> Maybe (StateReturn pair)
checkStateReturn (ReturnPair (StateSlot Zero) (LiftedSlot (Succ Zero))) =
    Just (CheckedStateReturn (TySolo (KVarT (EThere EHere)) (TyVar EHere)))
checkStateReturn _ = Nothing

-- | The successful return keeps the state and substitutes the lifted argument.
type StateReturnRun :: ReturnPair -> Nat -> Expr -> Nat -> Expr -> Type
data StateReturnRun pair token arg next result where
    ReturnStep ::
        StateReturn pair ->
        StateReturnRun pair token arg token (substE Zero (termRepl arg) (ESolo (EVar Zero)))

-- | Read the outgoing token and the substituted payload from a successful return.
stateReturnResult :: StateReturnRun pair token arg next result -> Tuple2 (next :~: token) (result :~: ESolo arg)
stateReturnResult (ReturnStep _) = (Refl, Refl)

-- | Reaching the payload result does not demand the lifted argument.
stateReturnPayloadValue :: StateReturnRun pair token arg next result -> Value sig g result
stateReturnPayloadValue (ReturnStep _) = VSolo

-- | The projected result passes the original payload to its arm without reducing it.
selectStateReturnPayload ::
    foreach (arg :: Expr) (arm :: RTerm) ->
    StateReturnRun pair token arg next result ->
    RStepsTo (RApp (eraseTerm result) arm) (RApp arm (eraseTerm arg))
selectStateReturnPayload arg arm (ReturnStep _) =
    selectNativeSolo (eraseTerm arg) arm StarRefl
