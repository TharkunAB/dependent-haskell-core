{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Signatures of the second kernel: datatype declarations, list lookups,
and first-order field types.

See Note [First-order field types].
-}
module DHCore.Dep.Sig (
    Eqn (..),
    Con (..),
    Decl (..),
    eqSides (..),
    conSlots (..),
    appendKinds (..),
    galtTy (..),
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

In slice 2 a constructor is a telescope (Note [Constructor telescopes]). The
sides of its equations and its fields are first-order types over the
parameters and then the existential types.
-}

{- Note [Constructor telescopes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A constructor of a GADT has existential type variables, equations and
fields: @VCons :: forall a n m. (n ~ S m) => a -> Vec a m -> Vec a n@ has
the existential @m@, the equation @n ~ S m@ and two fields. In the types of
a constructor, parameter @p@ is @TVar p@, and existential @i@ is
@TVar (n + i)@ for @n@ parameters. A vanilla constructor has no
existentials and no equations.

The slots of a constructor ('conSlots') are the sides of its equations and
then its fields. The coercion 'CoField' and the push of a cast into a
constructor address the slots by position.
-}

-- | An equation @l ~ r@ of a constructor.
data Eqn = MkEqn Ty Ty
    deriving (Eq, Show)

{- | A constructor: the kinds of its existential types, its equations and its
field types. See Note [Constructor telescopes].
-}
data Con = MkCon (List Kind) (List Eqn) (List Ty)
    deriving (Eq, Show)

-- | A datatype declaration: the kinds of the parameters, and the constructors.
data Decl = MkDecl (List Kind) (List Con)
    deriving (Eq, Show)

-- | The sides of the equations, in order.
eqSides :: List Eqn -> List Ty
eqSides [] = []
eqSides (MkEqn l r : eqs) = l : r : eqSides eqs

-- | The slots of a constructor. See Note [Constructor telescopes].
conSlots :: Con -> List Ty
conSlots (MkCon _ eqs fs) = appendTys (eqSides eqs) fs

-- | Append two lists of kinds.
appendKinds :: List Kind -> List Kind -> List Kind
appendKinds [] ks = ks
appendKinds (k : ks) ks' = k : appendKinds ks ks'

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

{- | The type of an alternative of an ordinary match on a constructor with
the existential kinds @xks@, the equations @eqs@ and the field types @fs@,
when the scrutinee has the type arguments @env@ and the match has the result
type @r@: a function of the existential types, then of the equations, then
of the fields. Each existential binder adds a variable to @env@. For a
vanilla constructor it is @arrows (substParamsList env fs) r@.
-}
galtTy :: List Kind -> List Eqn -> List Ty -> List Ty -> Ty -> Ty
galtTy (k : xks) eqs fs env r = TAll k (galtTy xks eqs fs (snocTy (shiftTys Zero env) (TVar Zero)) (shiftTy Zero r))
galtTy [] (MkEqn l rt : eqs) fs env r =
    TCoArr (substParams env l) (substParams env rt) (galtTy [] eqs fs (shiftTys Zero env) (shiftTy Zero r))
galtTy [] [] fs env r = arrows (substParamsList env fs) r
