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
    lookupUnique,
    Lt (..),
    FoField (..),
    FoFields (..),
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
covers the lifting. The parameters are 'TVar' @0@ to @n - 1@, so the field
type is also scoped.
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

-- | A position of a list holds at most one element.
lookupUnique :: Lookup xs i x -> Lookup xs i y -> x :~: y
lookupUnique Here Here = Refl
lookupUnique (There p) (There q) = lookupUnique p q

{- | @FoField n f@: @f@ is a first-order field type with parameters below
@n@. See Note [First-order field types].
-}
type FoField :: Nat -> Ty -> Type
data FoField n f where
    FoVar :: Lt p n -> FoField n (TVar p)
    FoCon :: FoFields n us -> FoField n (TCon d us)
    FoPro :: FoFields n us -> FoField n (TPro d i us)

-- | 'FoField' on each type of a list.
type FoFields :: Nat -> List Ty -> Type
data FoFields n us where
    FoNil :: FoFields n []
    FoCons :: FoField n u -> FoFields n us -> FoFields n (u : us)
