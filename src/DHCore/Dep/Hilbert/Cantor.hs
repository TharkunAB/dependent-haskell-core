{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Machine-checked two-sided bijections for Cantor pairing and Gödel/Cantor
coding of syntax trees ("DHCore.Dep.Hilbert.CantorSyntax"):

  * Exact Cantor pairing bijection ('unpairPair', 'pairUnpair') and strict
    bounding inequalities ('lePairL', 'lePairR', 'leUnpairL', 'leUnpairR').
  * Exact parity / halving bijection ('divMod2Double', 'divMod2SuccDouble',
    'reconstructDivMod2', 'leDouble').
  * Exact two-sided bijections into 'Nat' for:
      - binary combinator trees ('BetaTree'): 'decodeEncodeTree', 'encodeDecodeTree'
      - implicational formulas ('Form'): 'decodeEncodeForm', 'encodeDecodeForm'
      - natural-number lists ('List Nat'): 'decodeEncodeListNat', 'encodeDecodeListNat'

See Note [Two-sided Cantor bijections without division].
-}
module DHCore.Dep.Hilbert.Cantor (
    -- * Cantor pairing bijection (Nat x Nat <-> Nat)
    pairNext,
    pairUnpair,
    unpairPlus,
    iterNextSlide,
    unpairTri,
    unpairPair,
    leTriNum,
    lePairL,
    lePairR,
    leUnpairL,
    leUnpairR,

    -- * Parity / halving bijection (Nat <-> Nat x Bool)
    divMod2Double,
    divMod2SuccDouble,
    reconstructDivMod2,
    leDouble,

    -- * Bijection BetaTree <-> Nat
    decodeTreeNatAtFuel,
    decodeEncodeTree,
    encodeDecodeTreeAt,
    encodeDecodeTree,

    -- * Bijection Form <-> Nat
    decodeFormNatAtFuel,
    decodeEncodeForm,
    encodeDecodeFormAt,
    encodeDecodeForm,

    -- * Bijection List Nat <-> Nat
    decodeListNatAtFuel,
    decodeEncodeListNat,
    encodeDecodeListNatAt,
    encodeDecodeListNat,
) where

import DHCore.Arith (LE (..), leSuccR, leTrans)
import DHCore.Dep.EraseThm.CallByNeed (plusSuccR, plusZeroR)
import DHCore.Dep.Hilbert.BetaSyntax (BetaTree (..))
import DHCore.Dep.Hilbert.CantorSyntax (
    decodeFormNat (..),
    decodeFormNatAt (..),
    decodeFormPair (..),
    decodeFormSplit (..),
    decodeListNat (..),
    decodeListNatAt (..),
    decodeListPair (..),
    decodeTreeNat (..),
    decodeTreeNatAt (..),
    decodeTreePair (..),
    divMod2 (..),
    divMod2Val (..),
    doubleNat (..),
    encodeFormNat (..),
    encodeListNat (..),
    encodeTreeNat (..),
    fst2 (..),
    iterNext (..),
    nextPair (..),
    pair (..),
    snd2 (..),
    stepDivMod2 (..),
    triNum (..),
    unpair (..),
 )
import DHCore.Dep.Hilbert.Syntax (Form (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Two-sided Cantor bijections without division]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Cantor's pairing bijection @pair m n = triNum (m + n) + m@ and its
antidiagonal stepper inverse 'unpair' satisfy both round-trip laws
('unpairPair' and 'pairUnpair') using only structural induction on 'Nat' and
commutativity/associativity of addition.

To lift 'pair'/'unpair' to exact two-sided bijections for recursive algebraic
datatypes ('BetaTree', 'Form', 'List Nat'), we prove the monotonic bounds
@fst2 (unpair k) <= k@ ('leUnpairL') and @snd2 (unpair k) <= k@ ('leUnpairR').
Because every recursive constructor adds at least @Succ@ on top of 'pair', both
subterm codes are strictly smaller than the parent code, so fuel-bounded
decoders ('decodeTreeNatAt', 'decodeFormNatAt', 'decodeListNatAt') terminate
structurally on 'fuel :: Nat' and invert their encoders in both directions.
-}

reveal :: foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

plusComm :: foreach (a :: Nat) (b :: Nat) -> plus a b :~: plus b a
plusComm Zero b = case plusZeroR b of Refl -> Refl
plusComm (Succ a) b = case plusComm a b of
    Refl -> case plusSuccR b a of Refl -> Refl

leAddL :: foreach (a :: Nat) (b :: Nat) -> LE b (plus a b)
leAddL Zero b = leRefl b
leAddL (Succ a) b = leSuccR (leAddL a b)

leAddR :: foreach (a :: Nat) (b :: Nat) -> LE a (plus a b)
leAddR Zero _ = LEZero
leAddR (Succ a) b = LESucc (leAddR a b)

--------------------------------------------------------------------------------
-- Part 1: Cantor pairing bijection (Nat x Nat <-> Nat)
--------------------------------------------------------------------------------

-- | Advancing one step along Cantor's antidiagonal increments 'pair' by exactly 1.
pairNext ::
    foreach (m :: Nat) (n :: Nat) ->
    pair (fst2 (nextPair (m, n))) (snd2 (nextPair (m, n))) :~: Succ (pair m n)
pairNext m Zero =
    case plusZeroR m of
        Refl -> case plusZeroR (plus m (triNum m)) of
            Refl -> case plusComm m (triNum m) of Refl -> Refl
pairNext m (Succ n) =
    case plusSuccR m n of
        Refl -> case plusSuccR (triNum (Succ (plus m n))) m of Refl -> Refl

-- | Right inverse: @pair (fst2 (unpair k)) (snd2 (unpair k)) == k@ for every @k :: Nat@.
pairUnpair :: foreach (k :: Nat) -> pair (fst2 (unpair k)) (snd2 (unpair k)) :~: k
pairUnpair Zero = Refl
pairUnpair (Succ k) = case reveal (unpair k) of
    Reveal (m, n) eq -> case eq of
        Refl -> case pairNext m n of
            Refl -> case pairUnpair k of Refl -> Refl

-- | Adding @a@ to a Cantor index iterates 'nextPair' @a@ times.
unpairPlus :: foreach (a :: Nat) (b :: Nat) -> unpair (plus a b) :~: iterNext a (unpair b)
unpairPlus Zero _ = Refl
unpairPlus (Succ a) b = case unpairPlus a b of Refl -> Refl

-- | Sliding @m@ steps down diagonal @m + n@ from @(0, m + n)@ lands at @(m, n)@.
iterNextSlide :: foreach (m :: Nat) (n :: Nat) -> iterNext m (Zero, plus m n) :~: (m, n)
iterNextSlide Zero _ = Refl
iterNextSlide (Succ m) n = case plusSuccR m n of
    Refl -> case iterNextSlide m (Succ n) of Refl -> Refl

-- | The @d@-th triangular number unpairs to the top of diagonal @d@: @(0, d)@.
unpairTri :: foreach (d :: Nat) -> unpair (triNum d) :~: (Zero, d)
unpairTri Zero = Refl
unpairTri (Succ d) =
    case unpairPlus (Succ d) (triNum d) of
        Refl -> case unpairTri d of
            Refl -> case plusZeroR d of
                Refl -> case iterNextSlide d Zero of Refl -> Refl

-- | Left inverse: @unpair (pair m n) == (m, n)@ for all @m, n :: Nat@.
unpairPair :: foreach (m :: Nat) (n :: Nat) -> unpair (pair m n) :~: (m, n)
unpairPair m n =
    case plusComm (triNum (plus m n)) m of
        Refl -> case unpairPlus m (triNum (plus m n)) of
            Refl -> case unpairTri (plus m n) of
                Refl -> iterNextSlide m n

-- | Every natural number satisfies @d <= triNum d@.
leTriNum :: foreach (d :: Nat) -> LE d (triNum d)
leTriNum Zero = LEZero
leTriNum (Succ d) = leAddR (Succ d) (triNum d)

-- | First coordinate bound: @m <= pair m n@.
lePairL :: foreach (m :: Nat) (n :: Nat) -> LE m (pair m n)
lePairL m n = leAddL (triNum (plus m n)) m

-- | Second coordinate bound: @n <= pair m n@.
lePairR :: foreach (m :: Nat) (n :: Nat) -> LE n (pair m n)
lePairR m n =
    leTrans
        (leAddL m n)
        (leTrans (leTriNum (plus m n)) (leAddR (triNum (plus m n)) m))

-- | Left projection of 'unpair' never exceeds its input: @fst2 (unpair k) <= k@.
leUnpairL :: foreach (k :: Nat) -> LE (fst2 (unpair k)) k
leUnpairL k = case reveal (unpair k) of
    Reveal (m, n) eq -> case eq of
        Refl -> case pairUnpair k of
            Refl -> lePairL m n

-- | Right projection of 'unpair' never exceeds its input: @snd2 (unpair k) <= k@.
leUnpairR :: foreach (k :: Nat) -> LE (snd2 (unpair k)) k
leUnpairR k = case reveal (unpair k) of
    Reveal (m, n) eq -> case eq of
        Refl -> case pairUnpair k of
            Refl -> lePairR m n

--------------------------------------------------------------------------------
-- Part 2: Parity / halving bijection (Nat <-> Nat x Bool)
--------------------------------------------------------------------------------

-- | Even inverse: @divMod2 (2 * q) == (q, False)@.
divMod2Double :: foreach (q :: Nat) -> divMod2 (doubleNat q) :~: (q, False)
divMod2Double Zero = Refl
divMod2Double (Succ q) = case divMod2Double q of Refl -> Refl

-- | Odd inverse: @divMod2 (2 * q + 1) == (q, True)@.
divMod2SuccDouble :: foreach (q :: Nat) -> divMod2 (Succ (doubleNat q)) :~: (q, True)
divMod2SuccDouble q = case divMod2Double q of Refl -> Refl

-- | Reconstruct @n@ from @divMod2 n@.
reconstructDivMod2 ::
    foreach (n :: Nat) (q :: Nat) (odd :: Bool) ->
    divMod2 n :~: (q, odd) ->
    divMod2Val q odd :~: n
reconstructDivMod2 Zero _ _ Refl = Refl
reconstructDivMod2 (Succ n) _ _ eq = case reveal (divMod2 n) of
    Reveal (q0, False) eq0 -> case eq0 of
        Refl -> case eq of
            Refl -> case reconstructDivMod2 n q0 False eq0 of Refl -> Refl
    Reveal (q0, True) eq0 -> case eq0 of
        Refl -> case eq of
            Refl -> case reconstructDivMod2 n q0 True eq0 of Refl -> Refl

-- | Monotonic bound @q <= 2 * q@.
leDouble :: foreach (q :: Nat) -> LE q (doubleNat q)
leDouble Zero = LEZero
leDouble (Succ q) = LESucc (leSuccR (leDouble q))

--------------------------------------------------------------------------------
-- Part 3: Bijection BetaTree <-> Nat
--------------------------------------------------------------------------------

-- | Fuel-bounded decoding inverts 'encodeTreeNat' whenever @encodeTreeNat t <= fuel@.
decodeTreeNatAtFuel ::
    foreach (t :: BetaTree) (fuel :: Nat) ->
    LE (encodeTreeNat t) fuel ->
    decodeTreeNatAt fuel (encodeTreeNat t) :~: t
decodeTreeNatAtFuel BLeaf Zero _ = Refl
decodeTreeNatAtFuel BLeaf (Succ _) _ = Refl
decodeTreeNatAtFuel (BApp _ _) Zero le = case le of {}
decodeTreeNatAtFuel (BApp l r) (Succ k) (LESucc le) =
    let leL = leTrans (lePairL (encodeTreeNat l) (encodeTreeNat r)) le
        leR = leTrans (lePairR (encodeTreeNat l) (encodeTreeNat r)) le
     in case unpairPair (encodeTreeNat l) (encodeTreeNat r) of
            Refl -> case decodeTreeNatAtFuel l k leL of
                Refl -> case decodeTreeNatAtFuel r k leR of Refl -> Refl

-- | Left inverse of 'BetaTree' Cantor coding: @decodeTreeNat (encodeTreeNat t) == t@.
decodeEncodeTree :: foreach (t :: BetaTree) -> decodeTreeNat (encodeTreeNat t) :~: t
decodeEncodeTree t = decodeTreeNatAtFuel t (encodeTreeNat t) (leRefl (encodeTreeNat t))

-- | Fuel-bounded right inverse for 'BetaTree' coding.
encodeDecodeTreeAt ::
    foreach (fuel :: Nat) (n :: Nat) ->
    LE n fuel ->
    encodeTreeNat (decodeTreeNatAt fuel n) :~: n
encodeDecodeTreeAt Zero Zero _ = Refl
encodeDecodeTreeAt Zero (Succ _) le = case le of {}
encodeDecodeTreeAt (Succ _) Zero _ = Refl
encodeDecodeTreeAt (Succ k) (Succ n) (LESucc le) = case reveal (unpair n) of
    Reveal (l, r) eq -> case eq of
        Refl ->
            let leL = leTrans (leUnpairL n) le
                leR = leTrans (leUnpairR n) le
             in case encodeDecodeTreeAt k l leL of
                    Refl -> case encodeDecodeTreeAt k r leR of
                        Refl -> case pairUnpair n of Refl -> Refl

-- | Right inverse of 'BetaTree' Cantor coding: @encodeTreeNat (decodeTreeNat n) == n@.
encodeDecodeTree :: foreach (n :: Nat) -> encodeTreeNat (decodeTreeNat n) :~: n
encodeDecodeTree n = encodeDecodeTreeAt n n (leRefl n)

--------------------------------------------------------------------------------
-- Part 4: Bijection Form <-> Nat
--------------------------------------------------------------------------------

-- | Fuel-bounded decoding inverts 'encodeFormNat' whenever @Succ (encodeFormNat f) <= fuel@.
decodeFormNatAtFuel ::
    foreach (f :: Form) (fuel :: Nat) ->
    LE (Succ (encodeFormNat f)) fuel ->
    decodeFormNatAt fuel (encodeFormNat f) :~: f
decodeFormNatAtFuel _ Zero le = case le of {}
decodeFormNatAtFuel (FAtom n) (Succ _) _ = case divMod2Double n of Refl -> Refl
decodeFormNatAtFuel (FArr a b) (Succ k) (LESucc le) =
    let p = pair (encodeFormNat a) (encodeFormNat b)
        leP = leTrans (LESucc (leDouble p)) le
        leA = leTrans (LESucc (lePairL (encodeFormNat a) (encodeFormNat b))) leP
        leB = leTrans (LESucc (lePairR (encodeFormNat a) (encodeFormNat b))) leP
     in case divMod2SuccDouble p of
            Refl -> case unpairPair (encodeFormNat a) (encodeFormNat b) of
                Refl -> case decodeFormNatAtFuel a k leA of
                    Refl -> case decodeFormNatAtFuel b k leB of Refl -> Refl

-- | Left inverse of 'Form' Cantor coding: @decodeFormNat (encodeFormNat f) == f@.
decodeEncodeForm :: foreach (f :: Form) -> decodeFormNat (encodeFormNat f) :~: f
decodeEncodeForm f = decodeFormNatAtFuel f (Succ (encodeFormNat f)) (leRefl (Succ (encodeFormNat f)))

-- | Fuel-bounded right inverse for 'Form' coding.
encodeDecodeFormAt ::
    foreach (fuel :: Nat) (n :: Nat) ->
    LE (Succ n) fuel ->
    encodeFormNat (decodeFormNatAt fuel n) :~: n
encodeDecodeFormAt Zero _ le = case le of {}
encodeDecodeFormAt (Succ k) n (LESucc le) = case reveal (divMod2 n) of
    Reveal (q, False) eq -> case eq of
        Refl -> reconstructDivMod2 n q False eq
    Reveal (q, True) eq -> case eq of
        Refl -> case reconstructDivMod2 n q True eq of
            Refl -> case reveal (unpair q) of
                Reveal (a, b) eqU -> case eqU of
                    Refl ->
                        let leQ = leTrans (LESucc (leDouble q)) le
                            leA = leTrans (LESucc (leUnpairL q)) leQ
                            leB = leTrans (LESucc (leUnpairR q)) leQ
                         in case encodeDecodeFormAt k a leA of
                                Refl -> case encodeDecodeFormAt k b leB of
                                    Refl -> case pairUnpair q of Refl -> Refl

-- | Right inverse of 'Form' Cantor coding: @encodeFormNat (decodeFormNat n) == n@.
encodeDecodeForm :: foreach (n :: Nat) -> encodeFormNat (decodeFormNat n) :~: n
encodeDecodeForm n = encodeDecodeFormAt (Succ n) n (leRefl (Succ n))

--------------------------------------------------------------------------------
-- Part 5: Bijection List Nat <-> Nat
--------------------------------------------------------------------------------

-- | Fuel-bounded decoding inverts 'encodeListNat' whenever @encodeListNat xs <= fuel@.
decodeListNatAtFuel ::
    foreach (xs :: List Nat) (fuel :: Nat) ->
    LE (encodeListNat xs) fuel ->
    decodeListNatAt fuel (encodeListNat xs) :~: xs
decodeListNatAtFuel [] Zero _ = Refl
decodeListNatAtFuel [] (Succ _) _ = Refl
decodeListNatAtFuel (_ : _) Zero le = case le of {}
decodeListNatAtFuel (x : xs) (Succ k) (LESucc le) =
    let leXs = leTrans (lePairR x (encodeListNat xs)) le
     in case unpairPair x (encodeListNat xs) of
            Refl -> case decodeListNatAtFuel xs k leXs of Refl -> Refl

-- | Left inverse of 'List Nat' Cantor coding: @decodeListNat (encodeListNat xs) == xs@.
decodeEncodeListNat :: foreach (xs :: List Nat) -> decodeListNat (encodeListNat xs) :~: xs
decodeEncodeListNat xs = decodeListNatAtFuel xs (encodeListNat xs) (leRefl (encodeListNat xs))

-- | Fuel-bounded right inverse for 'List Nat' coding.
encodeDecodeListNatAt ::
    foreach (fuel :: Nat) (n :: Nat) ->
    LE n fuel ->
    encodeListNat (decodeListNatAt fuel n) :~: n
encodeDecodeListNatAt Zero Zero _ = Refl
encodeDecodeListNatAt Zero (Succ _) le = case le of {}
encodeDecodeListNatAt (Succ _) Zero _ = Refl
encodeDecodeListNatAt (Succ k) (Succ n) (LESucc le) = case reveal (unpair n) of
    Reveal (x, xsCode) eq -> case eq of
        Refl ->
            let leXs = leTrans (leUnpairR n) le
             in case encodeDecodeListNatAt k xsCode leXs of
                    Refl -> case pairUnpair n of Refl -> Refl

-- | Right inverse of 'List Nat' Cantor coding: @encodeListNat (decodeListNat n) == n@.
encodeDecodeListNat :: foreach (n :: Nat) -> encodeListNat (decodeListNat n) :~: n
encodeDecodeListNat n = encodeDecodeListNatAt n n (leRefl n)
