{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Signatures of the second kernel: datatype declarations, list lookups,
and first-order field types.

See Note [First-order field types].
-}
module DHCore.Dep.Sig (
    Decl (..),
    Sig,
    Lookup (..),
    lookupUnique (..),
    Lt (..),
    FoField (..),
    FoFields (..),
    IsNat (..),
) where

import DHCore.Dep.Syntax
import DHCore.Typing (Lt (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [First-order field types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In slice 1b, a field type of a constructor is first order: a parameter, or
a datatype or a promoted constructor applied to first-order types. A
parameter then occurs only at a position that the congruence coercions
'CoCon' and 'CoPro' reach, so a coercion between two applications of a
datatype lifts to its field types ('CoField'), and the consistency proof
covers the lifting. The kinding of the field type in the parameters scopes
it.
-}

{- | A datatype declaration: the kinds of the parameters, and for each
constructor the types of its fields. Parameter @j@ is @TVar j@ in the field
types.
-}
data Decl = MkDecl (List Kind) (List (List Ty))
    deriving (Eq, Show)

-- | A signature: the datatype declarations.
type Sig = List Decl

-- | @Lookup xs i x@ is evidence that @x@ is at position @i@ of @xs@.
type Lookup :: forall a. List a -> Nat -> a -> Type
data Lookup xs i x where
    Here :: Lookup (x : xs) Zero x
    There :: Lookup xs i x -> Lookup (y : xs) (Succ i) x

-- | A retained copy of an erased number.
type IsNat :: Nat -> Type
data IsNat n where
    IsNat :: foreach (m :: Nat) -> IsNat m

-- | A position of a list holds at most one element.
lookupUnique :: Lookup xs i x -> Lookup xs i y -> x :~: y
lookupUnique Here Here = Refl
lookupUnique (There p) (There q) = lookupUnique p q

{- | @FoField f@: @f@ is a first-order field type. See Note [First-order
field types].
-}
type FoField :: Ty -> Type
data FoField f where
    FoVar :: IsNat p -> FoField (TVar p)
    FoCon :: FoFields us -> FoField (TCon d us)
    FoPro :: FoFields us -> FoField (TPro d i us)

-- | 'FoField' on each type of a list.
type FoFields :: List Ty -> Type
data FoFields us where
    FoNil :: FoFields []
    FoCons :: FoField u -> FoFields us -> FoFields (u : us)
