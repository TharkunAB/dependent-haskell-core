{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | System F types with de Bruijn type variables, and the first-order
operations that the typing rules use in their indices.

See Note [Plain de Bruijn syntax].
-}
module DHCore.Type (
    Ty (..),
    thick (..),
    thickSucc (..),
    shiftVar (..),
    shiftTy (..),
    shiftTys (..),
    substVar (..),
    substTy (..),
    substTys (..),
    instTy (..),
    nthTy (..),
    substParams (..),
    substParamsList (..),
    decEqNat (..),
    decEqTy (..),
    decEqTys (..),
) where

import Data.Decision (Dec (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Plain de Bruijn syntax]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Types and expressions are plain algebraic datatypes. A variable is a 'Nat'
de Bruijn index. The datatypes have no scope index: the typing rules in
"DHCore.Typing" check scope.

An intrinsically scoped type @Ty (n :: Nat)@ with @TAll :: Ty (Succ n) -> Ty n@
was the first design. It does not work well with the compiler:

  * The typing rules apply 'shiftTy' and 'substTy' in their indices, so GHC
    must certify these functions as source equations.
  * On a scope-indexed type, the recursive call under 'TAll' changes the type
    index and also changes the cutoff argument. GHC does not certify such a
    function. See repros/PolyRecAccumNotCertified.hs.
  * GHC also does not certify a non-recursive function on a scope-indexed
    type for use in other modules. See repros/NestedNonRecNotCertified.

The plain design is also the design of the Lean 4 kernel, which uses "loose"
de Bruijn indices in its expressions and checks scope separately.

All operations here are first-order and structurally recursive, so GHC
certifies them. A cutoff @c@ counts the type binders that a traversal has
passed. 'shiftTy' and 'substTy' increase the cutoff under 'TAll'.
-}

-- | Types: System F with applications of datatype constructors.
data Ty
    = -- | A type variable, as a de Bruijn index.
      TVar Nat
    | -- | A function type.
      TArr Ty Ty
    | -- | A universal type. The body binds index 0.
      TAll Ty
    | {- | A datatype, as an index into the signature, applied to its type
      arguments.
      -}
      TCon Nat (List Ty)
    deriving (Eq, Show)

-- | Move a successful 'thick' result past one more variable.
thickSucc :: Maybe Nat -> Maybe Nat
thickSucc Nothing = Nothing
thickSucc (Just y) = Just (Succ y)

{- | Remove variable @c@ from the scope. The result is 'Nothing' when
@x == c@. Otherwise it is the new index of @x@: @x@ when @x < c@, and
@x - 1@ when @x > c@.
-}
thick :: Nat -> Nat -> Maybe Nat
thick Zero Zero = Nothing
thick Zero (Succ x) = Just x
thick (Succ _) Zero = Just Zero
thick (Succ c) (Succ x) = thickSucc (thick c x)

-- | Make a gap at position @c@: @x@ when @x < c@, and @x + 1@ otherwise.
shiftVar :: Nat -> Nat -> Nat
shiftVar Zero x = Succ x
shiftVar (Succ _) Zero = Zero
shiftVar (Succ c) (Succ x) = Succ (shiftVar c x)

-- | Make a gap for a new type variable at position @c@.
shiftTy :: Nat -> Ty -> Ty
shiftTy c (TVar x) = TVar (shiftVar c x)
shiftTy c (TArr a b) = TArr (shiftTy c a) (shiftTy c b)
shiftTy c (TAll b) = TAll (shiftTy (Succ c) b)
shiftTy c (TCon d ts) = TCon d (shiftTys c ts)

-- | 'shiftTy' on each type of a list.
shiftTys :: Nat -> List Ty -> List Ty
shiftTys _ [] = []
shiftTys c (t : ts) = shiftTy c t : shiftTys c ts

-- | The result of a substitution at one variable occurrence.
substVar :: Ty -> Maybe Nat -> Ty
substVar s Nothing = s
substVar _ (Just y) = TVar y

{- | Substitute @s@ for the type variable at position @c@, and remove @c@
from the scope.
-}
substTy :: Nat -> Ty -> Ty -> Ty
substTy c s (TVar x) = substVar s (thick c x)
substTy c s (TArr a b) = TArr (substTy c s a) (substTy c s b)
substTy c s (TAll b) = TAll (substTy (Succ c) (shiftTy Zero s) b)
substTy c s (TCon d ts) = TCon d (substTys c s ts)

-- | 'substTy' on each type of a list.
substTys :: Nat -> Ty -> List Ty -> List Ty
substTys _ _ [] = []
substTys c s (t : ts) = substTy c s t : substTys c s ts

{- | Instantiate the bound variable of a universal body: @instTy b t@ is the
body @b@ with @t@ for index 0.
-}
instTy :: Ty -> Ty -> Ty
instTy b t = substTy Zero t b

{- | The type at position @x@ of a list. A position out of range gives
@TVar x@; the typing rules use 'nthTy' only on lists of the right length.
-}
nthTy :: List Ty -> Nat -> Ty
nthTy [] x = TVar x
nthTy (t : _) Zero = t
nthTy (_ : ts) (Succ x) = nthTy ts x

{- | Substitute the type arguments of a datatype for its parameters in the
type of a constructor field. Parameter @j@ of a datatype is @TVar j@ in
its field types. Under a binder, index 0 is the bound variable and the
arguments move up by one.
-}
substParams :: List Ty -> Ty -> Ty
substParams ts (TVar x) = nthTy ts x
substParams ts (TArr a b) = TArr (substParams ts a) (substParams ts b)
substParams ts (TAll b) = TAll (substParams (TVar Zero : shiftTys Zero ts) b)
substParams ts (TCon d us) = TCon d (substParamsList ts us)

-- | 'substParams' on each type of a list.
substParamsList :: List Ty -> List Ty -> List Ty
substParamsList _ [] = []
substParamsList ts (u : us) = substParams ts u : substParamsList ts us

-- | Decide equality of natural numbers.
decEqNat :: foreach (x :: Nat) (y :: Nat) -> Dec (x :~: y)
decEqNat Zero Zero = Yes Refl
decEqNat Zero (Succ _) = No (\case {})
decEqNat (Succ _) Zero = No (\case {})
decEqNat (Succ x) (Succ y) = case decEqNat x y of
    Yes Refl -> Yes Refl
    No ne -> No (\case Refl -> ne Refl)

{- | Decide syntactic equality of types. De Bruijn indices make this
equality the same as alpha-equivalence.
-}
decEqTy :: foreach (a :: Ty) (b :: Ty) -> Dec (a :~: b)
decEqTy (TVar x) (TVar y) = case decEqNat x y of
    Yes Refl -> Yes Refl
    No ne -> No (\case Refl -> ne Refl)
decEqTy (TArr a1 b1) (TArr a2 b2) = case decEqTy a1 a2 of
    No ne -> No (\case Refl -> ne Refl)
    Yes Refl -> case decEqTy b1 b2 of
        No ne -> No (\case Refl -> ne Refl)
        Yes Refl -> Yes Refl
decEqTy (TAll b1) (TAll b2) = case decEqTy b1 b2 of
    No ne -> No (\case Refl -> ne Refl)
    Yes Refl -> Yes Refl
decEqTy (TCon d1 ts1) (TCon d2 ts2) = case decEqNat d1 d2 of
    No ne -> No (\case Refl -> ne Refl)
    Yes Refl -> case decEqTys ts1 ts2 of
        No ne -> No (\case Refl -> ne Refl)
        Yes Refl -> Yes Refl
decEqTy (TVar _) (TArr _ _) = No (\case {})
decEqTy (TVar _) (TAll _) = No (\case {})
decEqTy (TVar _) (TCon _ _) = No (\case {})
decEqTy (TArr _ _) (TVar _) = No (\case {})
decEqTy (TArr _ _) (TAll _) = No (\case {})
decEqTy (TArr _ _) (TCon _ _) = No (\case {})
decEqTy (TAll _) (TVar _) = No (\case {})
decEqTy (TAll _) (TArr _ _) = No (\case {})
decEqTy (TAll _) (TCon _ _) = No (\case {})
decEqTy (TCon _ _) (TVar _) = No (\case {})
decEqTy (TCon _ _) (TArr _ _) = No (\case {})
decEqTy (TCon _ _) (TAll _) = No (\case {})

-- | Decide equality of lists of types.
decEqTys :: foreach (as :: List Ty) (bs :: List Ty) -> Dec (as :~: bs)
decEqTys [] [] = Yes Refl
decEqTys [] (_ : _) = No (\case {})
decEqTys (_ : _) [] = No (\case {})
decEqTys (a : as) (b : bs) = case decEqTy a b of
    No ne -> No (\case Refl -> ne Refl)
    Yes Refl -> case decEqTys as bs of
        No ne -> No (\case Refl -> ne Refl)
        Yes Refl -> Yes Refl
