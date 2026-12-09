{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Type-level case expressions with an index codomain. The compiler lowers
each case to scoped families. A case with a wildcard row, a variable row or
a nested pattern becomes a decision tree of families. The importer
translates each family to a term lambda whose body is a case on the
scrutinee binder. See Note [Type-level lambdas] in "DHCore.DepImport".
-}
module DepTypeLambdaCase where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Types (Matchability (Unmatchable))

data Nat = Z | S Nat

plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

-- | A datatype parameter of an arrow kind.
data Box (f :: Nat %Unmatchable -> Nat) = Box

-- | A datatype parameter of a kind with two arrows.
data Box2 (f :: Nat %Unmatchable -> Nat %Unmatchable -> Nat) = Box2

-- | A datatype parameter of an arrow kind on a parameterised datatype.
data MB (f :: Maybe Nat %Unmatchable -> Nat) = MB

data P (n :: Nat) = P

-- | One equation for each constructor.
predBox :: Box (\y -> case y of {Z -> Z; S k -> k})
predBox = Box

-- | A function call in an alternative.
fieldFun :: Box (\y -> case y of {Z -> Z; S k -> plus k k})
fieldFun = Box

-- | A capture in the alternatives.
capCase :: foreach (n :: Nat) -> Box (\y -> case y of {Z -> n; S k -> plus k n})
capCase _ = Box

-- | A case lambda applied to a constructor: a cast.
predBeta :: P ((\y -> case y of {Z -> Z; S k -> k}) (S Z)) -> P Z
predBeta p = p

-- | A scrutinee that is not a binder gives a separate case family.
exprScrut :: Box (\y -> case plus y Z of {Z -> Z; S k -> k})
exprScrut = Box

-- | The scrutinee is the second binder.
secondCol :: Box2 (\x y -> case y of {Z -> x; S k -> S x})
secondCol = Box2

-- | A case on a parameterised datatype.
maybeCase :: MB (\m -> case m of {Nothing -> Z; Just k -> k})
maybeCase = MB

-- | A wildcard row after a constructor row gives a decision tree.
defaultRow :: Box (\y -> case y of {Z -> Z; _ -> S Z})
defaultRow = Box

defaultBeta :: P ((\y -> case y of {Z -> Z; _ -> S Z}) (S (S Z))) -> P (S Z)
defaultBeta p = p

-- | A wildcard row only.
defaultFirst :: Box (\y -> case y of {_ -> S Z})
defaultFirst = Box

-- | A nested pattern gives a node that matches a field.
nested :: Box (\y -> case y of {S (S k) -> k; _ -> Z})
nested = Box

nestedBeta :: P ((\y -> case y of {S (S k) -> k; _ -> Z}) (S (S (S Z)))) -> P (S Z)
nestedBeta p = p

-- | Two rows for one constructor. The first row wins.
overlap :: Box (\y -> case y of {S k -> k; S _ -> Z; Z -> Z})
overlap = Box

overlapBeta :: P ((\y -> case y of {S k -> k; S _ -> Z; Z -> Z}) (S (S Z))) -> P (S Z)
overlapBeta p = p

-- | A variable row after a constructor row.
varRow :: Box (\y -> case y of {Z -> Z; k -> plus k k})
varRow = Box

varRowBeta :: P ((\y -> case y of {Z -> Z; k -> S k}) (S Z)) -> P (S (S Z))
varRowBeta p = p

-- | Two case lambdas with the same body.
reflCase :: (\y -> case y of {Z -> Z; S k -> k}) :~: (\y -> case y of {Z -> Z; S k -> k})
reflCase = Refl

reflNested :: (\y -> case y of {S (S k) -> k; _ -> Z}) :~: (\y -> case y of {S (S k) -> k; _ -> Z})
reflNested = Refl

-- | The scrutinee is the second binder, and the result names the first.
secondZ :: P ((\x y -> case y of {Z -> x; S k -> S x}) (S Z) Z) -> P (S Z)
secondZ p = p

secondS :: P ((\x y -> case y of {Z -> x; S k -> S x}) (S Z) (S Z)) -> P (S (S Z))
secondS p = p

-- | A capture in a case alternative.
capBeta :: foreach (n :: Nat) -> P ((\y -> case y of {Z -> n; S k -> plus k n}) (S Z)) -> P n
capBeta _ p = p

-- | A case on a parameterised datatype, applied to a constructor.
maybeBeta :: P ((\m -> case m of {Nothing -> Z; Just k -> k}) (Just (S Z))) -> P (S Z)
maybeBeta p = p

-- | A case on a scrutinee that is not a binder, applied to a constructor.
exprBeta :: P ((\y -> case plus y Z of {Z -> Z; S k -> k}) (S (S Z))) -> P (S Z)
exprBeta p = p

-- | A constructor with an open field.
openBeta :: forall (m :: Nat). P m -> P ((\y -> case y of {Z -> Z; S k -> k}) (S m)) -> P m
openBeta _ p = p

-- | A decision tree with a capture and two binders.
orderedCap :: foreach (n :: Nat) -> P ((\x y -> case y of {S (S k) -> plus k n; _ -> x}) Z (S (S (S Z)))) -> P (S n)
orderedCap _ p = p

orderedCapDefault :: foreach (n :: Nat) -> P ((\x y -> case y of {S (S k) -> plus k n; _ -> x}) (S Z) Z) -> P (S Z)
orderedCapDefault _ p = p

-- | A case in a signature, on a retained variable.
sigOpen :: foreach (n :: Nat) -> P (case n of {Z -> Z; S k -> k}) -> Bool
sigOpen _ _ = True

-- | A case in a signature, on a constructor: a cast.
sigBeta :: foreach (n :: Nat) -> P (case S n of {Z -> Z; S k -> k}) -> P n
sigBeta _ p = p

-- | A case in a signature with a wildcard row.
sigDefault :: foreach (n :: Nat) -> P (case n of {Z -> S Z; _ -> Z}) -> Bool
sigDefault _ _ = True

sigDefaultBeta :: P (case S Z of {Z -> S Z; _ -> Z}) -> P Z
sigDefaultBeta p = p
