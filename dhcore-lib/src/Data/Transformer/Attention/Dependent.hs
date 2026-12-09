{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Average-hard attention with a table selector, and the exactness check
that relates a computed head to its table.

See Note [Decision traces].
-}
module Data.Transformer.Attention.Dependent (
    -- * Decision traces
    Dec (..),
    Acc (..),
    decisions (..),
    traceOf (..),
    eqTrace (..),

    -- * Table selectors
    Table,
    tableScores (..),
    nthMask (..),
    exactRow (..),
    exactFrom (..),
    attendTableFrom (..),

    -- * Theorems
    consCong2 (..),
    andBL (..),
    andBR (..),
    traceInv (..),
    exactRowSound (..),
    attendFromTable (..),
) where

import Data.Nat.Dependent (Nat (..))
import Data.Transformer.Forward.Dependent
import Data.Transformer.Number.Dependent
import Data.Type.Equality.Dependent (sym, trans, (:~:) (Refl))
import GHC.List (List)
import Prelude (Bool (..), Maybe (..))

{- Note [Decision traces]
~~~~~~~~~~~~~~~~~~~~~~~~~
The average-hard scan of 'averageHardVec' compares each new score @s@ with
the best score @b@ so far. It makes two tests, @s <= b@ and @b <= s@. A
smaller score keeps the sum. An equal score adds the vector. A larger
score restarts the sum. So the result depends on the vectors and on the
list of pairs of test results, and not on the scores themselves. We call
this list the decision trace of the scores.

Two score lists with the same decision trace give the same result, as an
equality of terms (':~:'), for all vectors. The proof by induction does not
use any law of the rationals. This is the soundness of the exactness check.

A table selector is a list of masks. Row @i@ says which positions of the
prefix @0 .. i@ the head selects. The canonical scores of a mask are 1 for
a selected position and 0 for the others. A head is exact for a table
when the decision trace of its computed scores equals the trace of the
canonical scores of the mask. Then the maximal positions of the computed
scores are the selected positions, in the sense of the scan. That the scan
finds the positions of maximal score is a separate order-theoretic fact
(T4).
-}

-- | The two test results of one step: @s <= b@ and @b <= s@.
data Dec = MkDec Bool Bool

-- | The sum of the selected vectors, and the count of them minus one.
data Acc = MkAcc Nat (List Q)

-- | Equality of two decisions.
eqDec :: Dec -> Dec -> Bool
eqDec (MkDec a b) (MkDec c d) = andB (eqBool a c) (eqBool b d)

-- | Equality of booleans, by clauses.
eqBool :: Bool -> Bool -> Bool
eqBool True True = True
eqBool True False = False
eqBool False True = False
eqBool False False = True

-- | The best score after one step: the old best if the new score is not larger.
nextBest :: Bool -> Q -> Q -> Q
nextBest True b _ = b
nextBest False _ s = s

-- | The decisions of the scan. The first argument is the best score so far.
decisions :: Q -> List Q -> List Dec
decisions _ [] = []
decisions b (s : ss) = MkDec (leQ s b) (leQ b s) : decisions (nextBest (leQ s b) b s) ss

-- | The trace of a list of scores. No scores give 'Nothing'.
traceOf :: List Q -> Maybe (List Dec)
traceOf [] = Nothing
traceOf (s : ss) = Just (decisions s ss)

-- | Equality of lists of decisions.
eqDecs :: List Dec -> List Dec -> Bool
eqDecs [] [] = True
eqDecs [] (_ : _) = False
eqDecs (_ : _) [] = False
eqDecs (d : ds) (e : es) = andB (eqDec d e) (eqDecs ds es)

-- | Equality of traces.
eqTrace :: Maybe (List Dec) -> Maybe (List Dec) -> Bool
eqTrace Nothing Nothing = True
eqTrace Nothing (Just _) = False
eqTrace (Just _) Nothing = False
eqTrace (Just a) (Just b) = eqDecs a b

-- | One step of the sum, given the decision and the next vector.
stepAcc :: Dec -> Acc -> List Q -> Acc
stepAcc (MkDec False _) _ v = MkAcc Zero v
stepAcc (MkDec True True) (MkAcc c t) v = MkAcc (Succ c) (addVecQ t v)
stepAcc (MkDec True False) a _ = a

-- | Run the steps on the decisions and the vectors.
foldDec :: Acc -> List Dec -> List (List Q) -> Acc
foldDec a [] _ = a
foldDec a (_ : _) [] = a
foldDec a (d : ds) (v : vs) = foldDec (stepAcc d a v) ds vs

-- | Divide the sum by the count.
finishAcc :: Acc -> List Q
finishAcc (MkAcc c t) = scaleVecQ (MkQ (MkZ (Succ Zero) Zero) c) t

-- | The mean of the vectors by the decisions, as 'averageHardVec' computes it.
meanByTrace :: Maybe (List Dec) -> List (List Q) -> List Q
meanByTrace Nothing _ = []
meanByTrace (Just _) [] = []
meanByTrace (Just ds) (v : vs) = finishAcc (foldDec (MkAcc Zero v) ds vs)

-- | A selector table. Row @i@ is a mask over the positions @0 .. i@.
type Table = List (List Bool)

-- | The canonical score of a selected position is 1, and of any other it is 0.
maskScore :: Bool -> Q
maskScore True = fromNatQ (Succ Zero)
maskScore False = zeroQ

-- | The canonical scores of a mask.
tableScores :: List Bool -> List Q
tableScores [] = []
tableScores (b : bs) = maskScore b : tableScores bs

-- | Row @i@ of a table. A missing row is the empty mask.
nthMask :: Table -> Nat -> List Bool
nthMask [] _ = []
nthMask (r : _) Zero = r
nthMask (_ : rs) (Succ n) = nthMask rs n

-- | A list of computed scores is exact for a mask when the traces agree.
exactRow :: List Q -> List Bool -> Bool
exactRow s row = eqTrace (traceOf s) (traceOf (tableScores row))

-- | Check every position of a head against a table. The last argument is the index of the first query.
exactFrom :: Table -> List (List Q) -> List (List Q) -> Nat -> Bool
exactFrom _ [] _ _ = True
exactFrom tbl (q : qs) ks i =
    andB (exactRow (scores q (takeN (Succ i) ks)) (nthMask tbl i)) (exactFrom tbl qs ks (Succ i))

-- | The output of a head with a table selector: the same as 'attendFrom', with the canonical scores.
attendTableFrom :: Table -> List (List Q) -> List (List Q) -> List (List Q) -> List (List Q) -> Nat -> List (List Q)
attendTableFrom _ _ [] _ _ _ = []
attendTableFrom tbl wo (_ : qs) ks vs i =
    matVecQ wo (averageHardVec (tableScores (nthMask tbl i)) (takeN (Succ i) vs))
        : attendTableFrom tbl wo qs ks vs (Succ i)

-- | The scan on the first score and the rest equals the sum by the trace.
scanFold ::
    foreach (b :: Q) ->
    foreach (c :: Nat) ->
    foreach (t :: List Q) ->
    foreach (ss :: List Q) ->
    foreach (vs :: List (List Q)) ->
    finishAccV (scanAccV (MkAccV b c t) ss vs) :~: finishAcc (foldDec (MkAcc c t) (decisions b ss) vs)
scanFold _ _ _ [] _ = Refl
scanFold _ _ _ (_ : _) [] = Refl
scanFold b c t (s : ss) (v : vs) = scanFoldStep (leQ s b) (leQ b s) b c t s ss v vs

-- | One step of 'scanFold', for given results of the two tests.
scanFoldStep ::
    foreach (x :: Bool) ->
    foreach (y :: Bool) ->
    foreach (b :: Q) ->
    foreach (c :: Nat) ->
    foreach (t :: List Q) ->
    foreach (s :: Q) ->
    foreach (ss :: List Q) ->
    foreach (v :: List Q) ->
    foreach (vs :: List (List Q)) ->
    finishAccV (scanAccV (stepAccV x y b c t s v) ss vs)
        :~: finishAcc (foldDec (stepAcc (MkDec x y) (MkAcc c t) v) (decisions (nextBest x b s) ss) vs)
scanFoldStep False _ _ _ _ s ss v vs = scanFold s Zero v ss vs
scanFoldStep True True b c t _ ss v vs = scanFold b (Succ c) (addVecQ t v) ss vs
scanFoldStep True False b c t _ ss _ vs = scanFold b c t ss vs

-- | 'averageHardVec' equals the mean by the trace of its scores.
avgMean :: foreach (s :: List Q) -> foreach (vals :: List (List Q)) -> averageHardVec s vals :~: meanByTrace (traceOf s) vals
avgMean [] _ = Refl
avgMean (_ : _) [] = Refl
avgMean (s : ss) (v : vs) = scanFold s Zero v ss vs

-- | Equal traces give equal means.
meanCong ::
    foreach (vals :: List (List Q)) ->
    forall {a :: Maybe (List Dec)} {b :: Maybe (List Dec)}.
    a :~: b ->
    meanByTrace a vals :~: meanByTrace b vals
meanCong _ Refl = Refl

-- | Two lists of scores with the same trace give the same mean, for all vectors.
traceInv ::
    foreach (s :: List Q) ->
    foreach (s' :: List Q) ->
    foreach (vals :: List (List Q)) ->
    traceOf s :~: traceOf s' ->
    averageHardVec s vals :~: averageHardVec s' vals
traceInv s s' vals eq =
    trans (avgMean s vals) (trans (meanCong vals eq) (sym (avgMean s' vals)))

-- | The first part of a true conjunction is true.
andBL :: foreach (x :: Bool) -> foreach (y :: Bool) -> andB x y :~: True -> x :~: True
andBL True _ _ = Refl
andBL False _ eq = case eq of {}

-- | The second part of a true conjunction is true.
andBR :: foreach (x :: Bool) -> foreach (y :: Bool) -> andB x y :~: True -> y :~: True
andBR True _ eq = eq
andBR False _ eq = case eq of {}

-- | Soundness of 'eqBool'.
eqBoolSound :: foreach (a :: Bool) -> foreach (b :: Bool) -> eqBool a b :~: True -> a :~: b
eqBoolSound True True _ = Refl
eqBoolSound True False eq = case eq of {}
eqBoolSound False True eq = case eq of {}
eqBoolSound False False _ = Refl

-- | Soundness of 'eqDec'.
eqDecSound :: foreach (d :: Dec) -> foreach (e :: Dec) -> eqDec d e :~: True -> d :~: e
eqDecSound (MkDec a b) (MkDec c d) eq =
    case eqBoolSound a c (andBL (eqBool a c) (eqBool b d) eq) of
        Refl -> case eqBoolSound b d (andBR (eqBool a c) (eqBool b d) eq) of
            Refl -> Refl

-- | Two equal lists have equal conses.
consCong2 ::
    forall {a} {x :: a} {y :: a} {xs :: List a} {ys :: List a}.
    x :~: y ->
    xs :~: ys ->
    (x : xs) :~: (y : ys)
consCong2 Refl Refl = Refl

-- | Soundness of 'eqDecs'.
eqDecsSound :: foreach (a :: List Dec) -> foreach (b :: List Dec) -> eqDecs a b :~: True -> a :~: b
eqDecsSound [] [] _ = Refl
eqDecsSound [] (_ : _) eq = case eq of {}
eqDecsSound (_ : _) [] eq = case eq of {}
eqDecsSound (d : ds) (e : es) eq =
    consCong2
        (eqDecSound d e (andBL (eqDec d e) (eqDecs ds es) eq))
        (eqDecsSound ds es (andBR (eqDec d e) (eqDecs ds es) eq))

-- | Equal lists give equal 'Just' values.
justCong ::
    forall {a :: List Dec} {b :: List Dec}.
    a :~: b ->
    Just a :~: Just b
justCong Refl = Refl

-- | Soundness of 'eqTrace'.
eqTraceSound ::
    foreach (a :: Maybe (List Dec)) ->
    foreach (b :: Maybe (List Dec)) ->
    eqTrace a b :~: True ->
    a :~: b
eqTraceSound Nothing Nothing _ = Refl
eqTraceSound Nothing (Just _) eq = case eq of {}
eqTraceSound (Just _) Nothing eq = case eq of {}
eqTraceSound (Just a) (Just b) eq = justCong (eqDecsSound a b eq)

-- | An exact row has the same mean as its canonical scores, for all vectors.
exactRowSound ::
    foreach (s :: List Q) ->
    foreach (row :: List Bool) ->
    foreach (vals :: List (List Q)) ->
    exactRow s row :~: True ->
    averageHardVec s vals :~: averageHardVec (tableScores row) vals
exactRowSound s row vals eq = traceInv s (tableScores row) vals (eqTraceSound (traceOf s) (traceOf (tableScores row)) eq)

-- | Applying a matrix to equal vectors gives equal results.
matVecCong ::
    foreach (w :: List (List Q)) ->
    forall {a :: List Q} {b :: List Q}.
    a :~: b ->
    matVecQ w a :~: matVecQ w b
matVecCong _ Refl = Refl

-- | A head that is exact for a table has the output of the table selector.
attendFromTable ::
    foreach (tbl :: Table) ->
    foreach (wo :: List (List Q)) ->
    foreach (qs :: List (List Q)) ->
    foreach (ks :: List (List Q)) ->
    foreach (vs :: List (List Q)) ->
    foreach (i :: Nat) ->
    exactFrom tbl qs ks i :~: True ->
    attendFrom wo qs ks vs i :~: attendTableFrom tbl wo qs ks vs i
attendFromTable _ _ [] _ _ _ _ = Refl
attendFromTable tbl wo (q : qs) ks vs i eq =
    consCong2
        ( matVecCong
            wo
            ( exactRowSound
                (scores q (takeN (Succ i) ks))
                (nthMask tbl i)
                (takeN (Succ i) vs)
                (andBL (exactRow (scores q (takeN (Succ i) ks)) (nthMask tbl i)) (exactFrom tbl qs ks (Succ i)) eq)
            )
        )
        ( attendFromTable
            tbl
            wo
            qs
            ks
            vs
            (Succ i)
            (andBR (exactRow (scores q (takeN (Succ i) ks)) (nthMask tbl i)) (exactFrom tbl qs ks (Succ i)) eq)
        )
