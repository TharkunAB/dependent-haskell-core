{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Structural laws for the retained trace of a suspended package occurrence.
module DHCore.Dep.Trace (
    observedValue (..),
    remainingTrace (..),
    observedTerminal (..),
    traceWk (..),
    witnessWk (..),
    traceSubst (..),
    witnessSubst (..),
) where

import DHCore.Dep.Step (CastRValue (..), PackedWitness (..), Step, StepsTo, Value (..), stepUnique, valueNoStep)
import DHCore.Dep.Subst (traceSubst (..), witnessSubst (..))
import DHCore.Dep.Weaken (traceWk (..), witnessWk (..))
import Data.Relation.Rewriting.Dependent (Star (..), detStarPrefix, detStarToNF)
import Data.Type.Equality ((:~:))

-- | A recorded terminal is a bare or representationally cast package value.
observedValue :: PackedWitness sig g p schema w -> Value sig g p
observedValue (BareWitness v) = VPack v
observedValue (CastWitness v _) = VCastR (CRVPack v)

-- | Advance one occurrence while retaining its trace to the same terminal.
remainingTrace :: Step sig g p q -> StepsTo sig g p end -> PackedWitness sig g end schema w -> StepsTo sig g q end
remainingTrace st remaining obs = detStarPrefix stepUnique (StarStep st StarRefl) remaining (valueNoStep (observedValue obs))

-- | A second value reached from the same package is the recorded terminal.
observedTerminal :: StepsTo sig g p end -> PackedWitness sig g end schema w -> Value sig g p -> end :~: p
observedTerminal remaining obs v = detStarToNF stepUnique remaining StarRefl (valueNoStep (observedValue obs)) (valueNoStep v)
