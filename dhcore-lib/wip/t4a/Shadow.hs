{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The natural numbers inside the rationals, and the vector operations on
them.

See Note [Natural shadow].
-}
module Data.Transformer.Shadow.Dependent (
    nQ (..),
    mapN (..),
    mapRowsN (..),
    dotN (..),
    addVN (..),
    matVN (..),
    addNQ (..),
    mulNQ (..),
    dotShadow (..),
    addVecShadow (..),
    matVecShadow (..),
) where

import Data.Nat.Dependent (Nat (..), mul (..), plus (..))
import Data.Nat.Dependent.Properties (mulOneR, mulZero, plusZero)
import Data.Transformer.Number.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import GHC.List (List)

{- Note [Natural shadow]
~~~~~~~~~~~~~~~~~~~~~~~~
The weights of a compiled model have the entries 0 and 1. Such a rational
has the form @MkQ (MkZ n Zero) Zero@, written 'nQ' @n@. The rationals have
no normal form, and the sum of two such numbers is not a literal. But
'addQ' and 'mulQ' of two such numbers are again such numbers, with the sum
and the product of the natural numbers. This is 'addNQ' and 'mulNQ'. Their
proofs use only the equations of 'plus' and 'mul' of dependent-base. So the
dot product, the sum of vectors and the product of a matrix and a vector
on lists of 'nQ' equal 'nQ' of the same operation on natural numbers. This
is the shadow. A proof about the scores of a compiled model needs no law of
the order or of the field of the rationals.
-}

-- | The rational that is the natural number @n@.
nQ :: Nat -> Q
nQ n = MkQ (MkZ n Zero) Zero

-- | A list of natural numbers as a vector of rationals.
mapN :: List Nat -> List Q
mapN [] = []
mapN (x : xs) = nQ x : mapN xs

-- | A matrix of natural numbers as a matrix of rationals.
mapRowsN :: List (List Nat) -> List (List Q)
mapRowsN [] = []
mapRowsN (r : rs) = mapN r : mapRowsN rs

-- | The dot product of natural vectors. The shorter vector decides the length.
dotN :: List Nat -> List Nat -> Nat
dotN [] _ = Zero
dotN (_ : _) [] = Zero
dotN (x : xs) (y : ys) = plus (mul x y) (dotN xs ys)

-- | The sum of natural vectors. The shorter vector is padded with zeros.
addVN :: List Nat -> List Nat -> List Nat
addVN [] ys = ys
addVN (x : xs) [] = x : xs
addVN (x : xs) (y : ys) = plus x y : addVN xs ys

-- | The product of a natural matrix and a vector.
matVN :: List (List Nat) -> List Nat -> List Nat
matVN [] _ = []
matVN (r : rs) v = dotN r v : matVN rs v

congZ :: forall {a :: Nat} {a' :: Nat} {b :: Nat} {b' :: Nat}. a :~: a' -> b :~: b' -> MkZ a b :~: MkZ a' b'
congZ Refl Refl = Refl

congQ :: forall {a :: Z} {a' :: Z} {b :: Nat} {b' :: Nat}. a :~: a' -> b :~: b' -> MkQ a b :~: MkQ a' b'
congQ Refl Refl = Refl

-- | The denominator of the sum and of the product of two unit denominators.
denUnit :: forall (m :: Nat) (n :: Nat). m :~: Zero -> n :~: Zero -> denMinusOne m n :~: Zero
denUnit Refl Refl = Refl

-- | Transitivity of equality.
trans :: forall {k} {a :: k} {b :: k} {c :: k}. a :~: b -> b :~: c -> a :~: c
trans Refl Refl = Refl

-- | Equal summands give equal sums.
addCong :: forall {a :: Q} {a' :: Q} {b :: Q} {b' :: Q}. a :~: a' -> b :~: b' -> addQ a b :~: addQ a' b'
addCong Refl Refl = Refl

-- | Numerator of the sum of natural rationals, positive part.
addPos :: foreach (a :: Nat) -> foreach (b :: Nat) -> plus (plus (mul a (Succ Zero)) Zero) (plus (mul b (Succ Zero)) Zero) :~: plus a b
addPos a b = case mulOneR a of
    Refl -> case mulOneR b of
        Refl -> case plusZero a of
            Refl -> case plusZero b of
                Refl -> Refl

-- | Numerator of the sum of natural rationals, negative part.
addNeg :: foreach (a :: Nat) -> foreach (b :: Nat) -> plus (plus (mul a Zero) Zero) (plus (mul b Zero) Zero) :~: Zero
addNeg a b = case mulZero a of
    Refl -> case mulZero b of
        Refl -> Refl

-- | The sum of two natural rationals.
addNQ :: foreach (a :: Nat) -> foreach (b :: Nat) -> addQ (nQ a) (nQ b) :~: nQ (plus a b)
addNQ a b = case denUnit @Zero @Zero Refl Refl of
    Refl -> congQ (congZ (addPos a b) (addNeg a b)) Refl

-- | Positive part of the product of natural rationals.
mulPos :: foreach (a :: Nat) -> foreach (b :: Nat) -> plus (mul a b) Zero :~: mul a b
mulPos a b = plusZero (mul a b)

-- | Negative part of the product of natural rationals.
mulNeg :: foreach (a :: Nat) -> plus (mul a Zero) Zero :~: Zero
mulNeg a = case mulZero a of
    Refl -> Refl

-- | The product of two natural rationals.
mulNQ :: foreach (a :: Nat) -> foreach (b :: Nat) -> mulQ (nQ a) (nQ b) :~: nQ (mul a b)
mulNQ a b = case denUnit @Zero @Zero Refl Refl of
    Refl -> congQ (congZ (mulPos a b) (mulNeg a)) Refl

-- | The dot product of natural vectors.
dotShadow :: foreach (xs :: List Nat) -> foreach (ys :: List Nat) -> dotQ (mapN xs) (mapN ys) :~: nQ (dotN xs ys)
dotShadow [] [] = nilNil
dotShadow [] (y : ys) = nilCons y ys
dotShadow (x : xs) [] = consNil x xs
dotShadow (x : xs) (y : ys) =
    trans (consCons x y xs ys) (trans (addCong (mulNQ x y) (dotShadow xs ys)) (addNQ (mul x y) (dotN xs ys)))

nilNil :: dotQ (mapN []) (mapN []) :~: nQ (dotN [] [])
nilNil = Refl

nilCons :: foreach (y :: Nat) -> foreach (ys :: List Nat) -> dotQ (mapN []) (mapN (y : ys)) :~: nQ (dotN [] (y : ys))
nilCons _ _ = Refl

consNil :: foreach (x :: Nat) -> foreach (xs :: List Nat) -> dotQ (mapN (x : xs)) (mapN []) :~: nQ (dotN (x : xs) [])
consNil _ _ = Refl

consCons ::
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    foreach (xs :: List Nat) ->
    foreach (ys :: List Nat) ->
    dotQ (mapN (x : xs)) (mapN (y : ys)) :~: addQ (mulQ (nQ x) (nQ y)) (dotQ (mapN xs) (mapN ys))
consCons _ _ _ _ = Refl

-- | Two equal rationals give equal lists.
consQ ::
    forall {a :: Q} {a' :: Q} {as :: List Q} {as' :: List Q}.
    a :~: a' ->
    as :~: as' ->
    (a : as) :~: (a' : as')
consQ Refl Refl = Refl

-- | The sum of natural vectors.
addVecShadow :: foreach (xs :: List Nat) -> foreach (ys :: List Nat) -> addVecQ (mapN xs) (mapN ys) :~: mapN (addVN xs ys)
addVecShadow [] _ = Refl
addVecShadow (_ : _) [] = Refl
addVecShadow (x : xs) (y : ys) = consQ (addNQ x y) (addVecShadow xs ys)

-- | The product of a natural matrix and a vector.
matVecShadow :: foreach (rs :: List (List Nat)) -> foreach (v :: List Nat) -> matVecQ (mapRowsN rs) (mapN v) :~: mapN (matVN rs v)
matVecShadow [] _ = Refl
matVecShadow (r : rs) v = consQ (dotShadow r v) (matVecShadow rs v)
