{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and source-table functions for Cantor's pairing
bijection (@Nat x Nat <-> Nat@), exact parity decomposition, and bijective
Gödel/Cantor numbering of binary trees ('BetaTree'), implicational formulas
('Form'), and natural-number lists ('List Nat').

Kept in a dedicated plain-ADT module so every pairing, unpairing, and coding
function exports compiled source tables before "DHCore.Dep.Hilbert.Cantor"
proves all two-sided bijection theorems ('unpairPair', 'pairUnpair',
'decodeEncodeTree', 'encodeDecodeTree', 'decodeEncodeForm', 'encodeDecodeForm',
'decodeEncodeListNat', 'encodeDecodeListNat').
-}
module DHCore.Dep.Hilbert.CantorSyntax (
    -- * Tuple projections (1-level for SourceTable)
    fst2 (..),
    snd2 (..),

    -- * Cantor pairing and diagonal-stepper unpairing
    triNum (..),
    pair (..),
    nextPair (..),
    iterNext (..),
    unpair (..),

    -- * Parity / halving bijection (Nat <-> Nat x Bool)
    doubleNat (..),
    divMod2Val (..),
    stepDivMod2 (..),
    divMod2 (..),

    -- * Bijective Cantor coding of BetaTree, Form, and List Nat
    decodeTreePair (..),
    decodeTreeNatAt (..),
    decodeTreeNat (..),
    encodeTreeNat (..),
    decodeFormPair (..),
    decodeFormSplit (..),
    decodeFormNatAt (..),
    decodeFormNat (..),
    encodeFormNat (..),
    decodeListPair (..),
    decodeListNatAt (..),
    decodeListNat (..),
    encodeListNat (..),
) where

import DHCore.Dep.Hilbert.BetaSyntax (BetaTree (..))
import DHCore.Dep.Hilbert.Syntax (Form (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Diagonal-stepper Cantor pairing bijection]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Cantor's pairing polynomial @pair m n = triNum (m + n) + m = (m+n)(m+n+1)/2 + m@
enumerates @Nat x Nat@ along successive antidiagonals @(0,0), (0,1), (1,0),
(0,2), (1,1), (2,0), ...@.

Defining the inverse 'unpair' via the 1-step antidiagonal advance 'nextPair'
(@(m, 0) -> (0, m+1)@, @(m, n+1) -> (m+1, n)@) avoids division and integer
square roots completely:

  * 'pairNext' proves @pair (nextPair p) == Succ (pair p)@ in 4 lines, giving
    @pair (unpair k) == k@ ('pairUnpair') by direct induction on @k@.
  * 'iterNextSlide' proves @iterNext m (0, m + n) == (m, n)@, giving
    @unpair (triNum d) == (0, d)@ and @unpair (pair m n) == (m, n)@
    ('unpairPair') without any search or arithmetic division.
  * Because @fst (unpair k) <= k@ and @snd (unpair k) <= k@ for every @k@,
    fuel-bounded decoding of 'BetaTree', 'Form', and 'List Nat' decreases
    strictly on @fuel :: Nat@ and yields exact two-sided bijections onto @Nat@.
-}

-- | First projection of 'Tuple2'.
fst2 :: Tuple2 a b -> a
fst2 (x, _) = x

-- | Second projection of 'Tuple2'.
snd2 :: Tuple2 a b -> b
snd2 (_, y) = y

-- | Triangular number @triNum n = n * (n + 1) / 2@.
triNum :: Nat -> Nat
triNum Zero = Zero
triNum (Succ n) = plus (Succ n) (triNum n)

-- | Cantor pairing function @pair m n = triNum (m + n) + m@.
pair :: Nat -> Nat -> Nat
pair m n = plus (triNum (plus m n)) m

-- | Advance one step along Cantor's antidiagonal enumeration of @Nat x Nat@.
nextPair :: Tuple2 Nat Nat -> Tuple2 Nat Nat
nextPair (m, Zero) = (Zero, Succ m)
nextPair (m, Succ n) = (Succ m, n)

-- | Apply 'nextPair' @k@ times.
iterNext :: Nat -> Tuple2 Nat Nat -> Tuple2 Nat Nat
iterNext Zero p = p
iterNext (Succ k) p = nextPair (iterNext k p)

-- | Exact inverse of 'pair': @unpair k@ is the @k@-th pair along Cantor's diagonals.
unpair :: Nat -> Tuple2 Nat Nat
unpair Zero = (Zero, Zero)
unpair (Succ k) = nextPair (unpair k)

-- | Exact doubling @doubleNat n = 2 * n@.
doubleNat :: Nat -> Nat
doubleNat Zero = Zero
doubleNat (Succ n) = Succ (Succ (doubleNat n))

-- | Reconstruct @2 * q@ (@False@) or @2 * q + 1@ (@True@).
divMod2Val :: Nat -> Bool -> Nat
divMod2Val q False = doubleNat q
divMod2Val q True = Succ (doubleNat q)

-- | Increment a quotient/parity pair @(q, odd)@ by 1.
stepDivMod2 :: Tuple2 Nat Bool -> Tuple2 Nat Bool
stepDivMod2 (q, False) = (q, True)
stepDivMod2 (q, True) = (Succ q, False)

-- | Exact division by 2 with parity bit: @divMod2 (2q) = (q, False)@, @divMod2 (2q+1) = (q, True)@.
divMod2 :: Nat -> Tuple2 Nat Bool
divMod2 Zero = (Zero, False)
divMod2 (Succ n) = stepDivMod2 (divMod2 n)

--------------------------------------------------------------------------------
-- Bijective Cantor coding of BetaTree, Form, and List Nat
--------------------------------------------------------------------------------

-- | Decode an application node from an unpaired code pair under fuel @k@.
decodeTreePair :: Nat -> Tuple2 Nat Nat -> BetaTree
decodeTreePair k (l, r) = BApp (decodeTreeNatAt k l) (decodeTreeNatAt k r)

-- | Fuel-bounded decoder from 'Nat' to 'BetaTree'.
decodeTreeNatAt :: Nat -> Nat -> BetaTree
decodeTreeNatAt Zero _ = BLeaf
decodeTreeNatAt (Succ _) Zero = BLeaf
decodeTreeNatAt (Succ k) (Succ n) = decodeTreePair k (unpair n)

-- | Bijective decoder from 'Nat' to 'BetaTree'.
decodeTreeNat :: Nat -> BetaTree
decodeTreeNat n = decodeTreeNatAt n n

-- | Bijective encoder from 'BetaTree' to 'Nat'.
encodeTreeNat :: BetaTree -> Nat
encodeTreeNat BLeaf = Zero
encodeTreeNat (BApp l r) = Succ (pair (encodeTreeNat l) (encodeTreeNat r))

-- | Decode an implication formula from an unpaired code pair under fuel @k@.
decodeFormPair :: Nat -> Tuple2 Nat Nat -> Form
decodeFormPair k (a, b) = FArr (decodeFormNatAt k a) (decodeFormNatAt k b)

-- | Dispatch parity bit for 'Form' decoding (@False@ = 'FAtom', @True@ = 'FArr').
decodeFormSplit :: Nat -> Tuple2 Nat Bool -> Form
decodeFormSplit _ (q, False) = FAtom q
decodeFormSplit k (q, True) = decodeFormPair k (unpair q)

-- | Fuel-bounded decoder from 'Nat' to 'Form'.
decodeFormNatAt :: Nat -> Nat -> Form
decodeFormNatAt Zero _ = FAtom Zero
decodeFormNatAt (Succ k) n = decodeFormSplit k (divMod2 n)

-- | Bijective decoder from 'Nat' to 'Form'.
decodeFormNat :: Nat -> Form
decodeFormNat n = decodeFormNatAt (Succ n) n

-- | Bijective encoder from 'Form' to 'Nat' (even = 'FAtom', odd = 'FArr').
encodeFormNat :: Form -> Nat
encodeFormNat (FAtom n) = doubleNat n
encodeFormNat (FArr a b) = Succ (doubleNat (pair (encodeFormNat a) (encodeFormNat b)))

-- | Decode a list cons cell from an unpaired code pair under fuel @k@.
decodeListPair :: Nat -> Tuple2 Nat Nat -> List Nat
decodeListPair k (x, xs) = x : decodeListNatAt k xs

-- | Fuel-bounded decoder from 'Nat' to 'List Nat'.
decodeListNatAt :: Nat -> Nat -> List Nat
decodeListNatAt Zero _ = []
decodeListNatAt (Succ _) Zero = []
decodeListNatAt (Succ k) (Succ n) = decodeListPair k (unpair n)

-- | Bijective decoder from 'Nat' to 'List Nat'.
decodeListNat :: Nat -> List Nat
decodeListNat n = decodeListNatAt n n

-- | Bijective encoder from 'List Nat' to 'Nat'.
encodeListNat :: List Nat -> Nat
encodeListNat [] = Zero
encodeListNat (x : xs) = Succ (pair x (encodeListNat xs))
