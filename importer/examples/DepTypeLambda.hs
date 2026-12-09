{-# LANGUAGE DependentTypes #-}

{- | Type lambdas with an index codomain. The compiler lowers each lambda to
a family. The importer translates the family to a term lambda, and the
family equation to reduction steps. See Note [Type-level lambdas] in
"DHCore.DepImport".
-}
module DepTypeLambda where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Types (Matchability (Unmatchable))

data Nat = Z | S Nat

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

idN :: Nat -> Nat
idN x = x

-- | A datatype parameter of an arrow kind.
data Box (f :: Nat %Unmatchable -> Nat) = Box

-- | A datatype parameter of a kind with two arrows.
data Box2 (f :: Nat %Unmatchable -> Nat %Unmatchable -> Nat) = Box2

data P (n :: Nat) = P

-- | A lambda without arguments.
boxed :: Box (\y -> plus y Z)
boxed = Box

-- | Two lambdas with the same body.
reflLam :: (\y -> plus y Z) :~: (\y -> plus y Z)
reflLam = Refl

-- | Consume an equation between two lambdas.
useEq :: ((\y -> plus y Z) :~: (\y -> plus y Z)) -> Nat
useEq Refl = Z

-- | A type variable of an arrow kind, applied.
applyVar :: forall (f :: Nat %Unmatchable -> Nat). Box f -> P (f Z)
applyVar Box = P

-- | A lambda applied to its argument: a cast by the family equation.
betaApp :: P ((\y -> plus y Z) (S Z)) -> P (S Z)
betaApp x = x

-- | A type variable of an arrow kind, instantiated at a lambda.
inst :: P (S Z)
inst = applyVar @(\y -> S y) Box

-- | A lambda that captures a retained term variable.
captured :: foreach (n :: Nat) -> Box (\y -> plus y n)
captured n = Box

-- | A congruence on a captured argument.
congCap :: foreach (n :: Nat) -> foreach (m :: Nat) -> n :~: m -> Box (\y -> plus y n) -> Box (\y -> plus y m)
congCap _ _ Refl b = b

-- | A lambda that captures an erased type variable.
capTy :: forall (m :: Nat). P m -> Box (\y -> plus y m)
capTy P = Box

-- | The compiler reduces the body of a lambda before it lowers the lambda.
betaUnder :: (\y -> S (idN y)) :~: (\y -> S y)
betaUnder = Refl

-- | A lambda with two binders.
two :: Box2 (\x y -> plus x y)
two = Box2

-- | A lambda with two binders, applied to one argument.
twoPartial :: Box ((\x y -> plus x y) Z)
twoPartial = Box

-- | A lambda with two binders, applied to two arguments.
twoBeta :: P ((\x y -> plus x y) Z (S Z)) -> P (S Z)
twoBeta p = p

-- | A datatype parameter whose kind depends on an earlier parameter.
data KBox (a :: Type) (f :: a %Unmatchable -> Nat) = KBox

-- | A lambda that captures a type variable of kind Type.
constZ :: forall (a :: Type). KBox a (\(y :: a) -> Z)
constZ = KBox

-- | A named function at the kind of a lambda, for comparison.
lamF :: Nat -> Nat
lamF y = plus y Z

-- | The named function as a datatype argument.
namedBox :: Box lamF
namedBox = Box

-- | The named function applied: a cast by its definition.
namedBeta :: P (lamF (S Z)) -> P (S Z)
namedBeta x = x

-- | A lambda in a datatype field.
data T = MkT (Box (\y -> plus y Z))

-- | The declaration of T depends on plus through the lambda.
mkT :: T
mkT = MkT Box

-- | A lambda in a datatype field that captures an index parameter.
data V (n :: Nat) = MkV (Box (\y -> plus y n))

mkV :: V Z
mkV = MkV Box

-- | A lambda in a datatype field that captures a type parameter.
data K (a :: Type) = MkK (KBox a (\(y :: a) -> Z))

mkK :: K Nat
mkK = MkK KBox

data Color = Red | Green

fromC :: Color -> Nat -> Nat
fromC Red y = y
fromC Green _ = Z

-- | The datatype Color and the function fromC occur only in the lambda.
colorBox :: Box (\y -> fromC Red y)
colorBox = Box

-- | A lambda that uses a function defined after it.
laterBox :: Box (\y -> later y)
laterBox = Box

later :: Nat -> Nat
later y = S y
