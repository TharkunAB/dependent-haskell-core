{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Open an erased existential package and discard its witness and payload.
module DepExistsDiscard where

import Data.Kind (Type)
import qualified GHC.Exists as Exists

data Box a = Box a

type Hidden = exists (a :: Type) | Box a

type Implicit = exists (a :: Type). Box a

type Closure = exists (a :: Type) | (a -> a) -> Bool

-- | Introduce an explicit existential with a visible type witness.
packExplicit :: Bool -> Hidden
packExplicit b = Exists.Pack (type Bool) (Box b)

-- | Introduce an implicit existential with the same witness and payload.
packImplicit :: Bool -> Implicit
packImplicit b = Exists.Pack @Implicit @Bool (Box b)

-- | Open the package and give its closure the identity at the hidden type.
visibleClosure :: Bool -> Bool
visibleClosure outer = case (Exists.Pack (type Bool) (\f -> f outer) :: Closure) of
    Exists.Pack (type a) k -> k (\(x :: a) -> x)

-- | Returning an outer binder checks weakening under the lazy let.
{-# NOINLINE discardOuter #-}
discardOuter :: Bool -> Hidden -> Bool
discardOuter outer pkg = case pkg of
    Exists.Pack (type _) _ -> outer

-- | A package that diverges when forced.
{-# NOINLINE loop #-}
loop :: Hidden
loop = loop

-- | The discard returns True without forcing the looping package.
ignoreLoop :: Bool
ignoreLoop = discardOuter True loop

-- | The continuation uses the witness as a type argument.
useWitness :: (forall (a :: Type). Bool -> Bool) -> Hidden -> Bool
useWitness f pkg = case pkg of
    Exists.Pack (type a) _ -> f @a True

-- | The pattern demands a payload from an unknown package.
usePayload :: Hidden -> Bool
usePayload pkg = case pkg of
    Exists.Pack _ (Box _) -> True

-- | Repacking the original explicit witness and payload preserves the package.
repackExplicit :: Hidden -> Hidden
repackExplicit pkg = case pkg of
    Exists.Pack (type a) payload -> Exists.Pack (type a) payload

-- | A lambda can capture the unopened package without evaluating it.
delayRepack :: Hidden -> Bool -> Hidden
delayRepack pkg = case pkg of
    Exists.Pack (type a) payload -> \_ -> Exists.Pack (type a) payload

-- | Both constructor fields keep independent occurrences of the same package.
duplicateRepack :: Hidden -> (Hidden, Hidden)
duplicateRepack pkg = case pkg of
    Exists.Pack (type a) payload -> (Exists.Pack (type a) payload, Exists.Pack (type a) payload)

-- | Use the implicit existential at both the pattern and the repack.
repackImplicit :: Implicit -> Implicit
repackImplicit pkg = case pkg of
    Exists.Pack @a payload -> Exists.Pack @Implicit @a payload

-- | Keep the demand of an opaque package inside the result lambda.
delayDemand :: Hidden -> Bool -> Bool
delayDemand pkg = case pkg of
    Exists.Pack (type _) payload -> \_ -> case payload of
        Box _ -> True

-- | Returning the pair does not force either package occurrence.
twoDemands :: Hidden -> (Bool, Bool)
twoDemands pkg = case pkg of
    Exists.Pack (type _) payload ->
        (case payload of Box _ -> True, case payload of Box _ -> False)

-- | The private payload is still free in the alternative.
useAgain :: (forall a. Box a -> Bool) -> Hidden -> Bool
useAgain k pkg = case pkg of
    Exists.Pack (type a) payload -> case payload of
        Box _ -> k @a payload

data Mark a = Mark

type Token = exists (a :: Type) | Mark a

-- | A different package retains the same private witness without using the payload.
repackWitness :: Hidden -> Token
repackWitness pkg = case pkg of
    Exists.Pack (type a) _ -> Exists.Pack (type a) Mark

-- | The polymorphic continuation ignores its type argument.
witnessOnLoop :: Bool
witnessOnLoop = useWitness (\b -> b) loop
