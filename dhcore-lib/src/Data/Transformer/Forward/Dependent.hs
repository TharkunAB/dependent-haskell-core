{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The weights and the forward pass of a decoder-only transformer with
causal average-hard attention over the rationals.

See Note [Forward pass over the rationals].
-}
module Data.Transformer.Forward.Dependent (
    -- * Weights
    Head (..),
    Layer (..),
    Model (..),

    -- * Forward pass
    embed (..),
    attend (..),
    layer (..),
    forward (..),
    logits (..),
    predict (..),

    -- * Parts of the forward pass (used by the decompile proofs)
    embedFrom (..),
    addSeq (..),
    mapMatVec (..),
    attendHeads (..),
    mlpSeq (..),
    nthRow (..),
    takeN (..),
    scores (..),
    attendFrom (..),
) where

import Data.Nat.Dependent (Nat (..))
import Data.Transformer.Number.Dependent (
    Q,
    addVecQ (..),
    argmaxFirstQ (..),
    averageHardVec (..),
    dotQ (..),
    matVecQ (..),
    reluQ (..),
 )
import GHC.List (List)
import Prelude (Maybe (..))

{- Note [Forward pass over the rationals]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A model is plain first-order data: lists of rows of rationals. A matrix is
a list of rows, row-major, and the number of rows is the output dimension.
The dimensions are not in the types. A later well-formedness predicate
@WfModel m@ will state them. So the record has no existential, no function
field and no law field, and the positivity check has nothing to reject. See
Note [Sealed equational-law existentials in positivity] in the fork
(GHC/Core/Positivity.hs).

A missing row or a missing element is the zero vector or zero. A shorter
vector is extended with zeros when it is added. This keeps every function
total with no length argument.

The residual stream at a position is a vector @x@. One layer computes this:

  * Each head computes @q = Wq x@, @k = Wk x@ and @v = Wv x@ at every
    position. At position @i@ it looks at the positions @j <= i@ (the
    causal prefix). It scores each position by @q_i . k_j@ and returns
    @Wo@ applied to the mean of the vectors @v_j@ at all positions of
    maximal score. This is average-hard attention.
  * The residual stream becomes @x@ plus the outputs of all heads.
  * The ReLU block adds @W2 (relu (W1 x))@ with no biases.

The read-out multiplies the final residual stream by one matrix. 'predict'
takes the leftmost largest element of each logit vector.

Every function that a Refl check reduces recurses structurally, with
clauses on constructors and no @case@ on the result of a call. The
compiler leaves a @case@ on a computed argument stuck when the function is
imported (repros/CaseOnOrderingComputedArg).
-}

-- | The matrices Wq, Wk, Wv and Wo of one attention head.
data Head = MkHead (List (List Q)) (List (List Q)) (List (List Q)) (List (List Q))

-- | The heads of a layer, and the matrices W1 and W2 of its ReLU block.
data Layer = MkLayer (List Head) (List (List Q)) (List (List Q))

{- | The rows of the token embedding, the rows of the position embedding,
the layers, and the read-out matrix.
-}
data Model = MkModel (List (List Q)) (List (List Q)) (List Layer) (List (List Q))

-- | The row with a given index. A missing row is the empty vector.
nthRow :: List (List Q) -> Nat -> List Q
nthRow [] _ = []
nthRow (r : _) Zero = r
nthRow (_ : rs) (Succ n) = nthRow rs n

-- | The first @n@ elements of a list.
takeN :: forall a. Nat -> List a -> List a
takeN _ [] = []
takeN Zero (_ : _) = []
takeN (Succ n) (x : xs) = x : takeN n xs

-- | Apply a matrix to each vector of a sequence.
mapMatVec :: List (List Q) -> List (List Q) -> List (List Q)
mapMatVec _ [] = []
mapMatVec w (x : xs) = matVecQ w x : mapMatVec w xs

-- | Add two sequences of vectors position by position.
addSeq :: List (List Q) -> List (List Q) -> List (List Q)
addSeq [] ys = ys
addSeq (x : xs) [] = x : xs
addSeq (x : xs) (y : ys) = addVecQ x y : addSeq xs ys

-- | Embed the tokens. The next argument is the index of the first position.
embedFrom :: List (List Q) -> List (List Q) -> Nat -> List Nat -> List (List Q)
embedFrom _ _ _ [] = []
embedFrom te pe i (t : ts) = addVecQ (nthRow te t) (nthRow pe i) : embedFrom te pe (Succ i) ts

-- | Embed the tokens: the token row plus the position row at each position.
embed :: Model -> List Nat -> List (List Q)
embed (MkModel te pe _ _) ts = embedFrom te pe Zero ts

-- | The scores of a query against each key.
scores :: List Q -> List (List Q) -> List Q
scores _ [] = []
scores q (k : ks) = dotQ q k : scores q ks

-- | The output of a head at each position. The last argument is the index of the first query.
attendFrom :: List (List Q) -> List (List Q) -> List (List Q) -> List (List Q) -> Nat -> List (List Q)
attendFrom _ [] _ _ _ = []
attendFrom wo (q : qs) ks vs i =
    matVecQ wo (averageHardVec (scores q (takeN (Succ i) ks)) (takeN (Succ i) vs))
        : attendFrom wo qs ks vs (Succ i)

-- | One attention head with a causal prefix and average-hard attention.
attend :: Head -> List (List Q) -> List (List Q)
attend (MkHead wq wk wv wo) xs = attendFrom wo (mapMatVec wq xs) (mapMatVec wk xs) (mapMatVec wv xs) Zero

-- | Add the outputs of all heads to the residual stream.
attendHeads :: List Head -> List (List Q) -> List (List Q) -> List (List Q)
attendHeads [] _ acc = acc
attendHeads (h : hs) xs acc = attendHeads hs xs (addSeq acc (attend h xs))

-- | The ReLU block on one vector: @W2 (relu (W1 x))@.
mlp :: List (List Q) -> List (List Q) -> List Q -> List Q
mlp w1 w2 x = matVecQ w2 (mapRelu (matVecQ w1 x))

-- | The rectifier on each element.
mapRelu :: List Q -> List Q
mapRelu [] = []
mapRelu (x : xs) = reluQ x : mapRelu xs

-- | The ReLU block on each position.
mlpSeq :: List (List Q) -> List (List Q) -> List (List Q) -> List (List Q)
mlpSeq _ _ [] = []
mlpSeq w1 w2 (x : xs) = mlp w1 w2 x : mlpSeq w1 w2 xs

-- | One layer: the heads, then the ReLU block, each added to the residual stream.
layer :: Layer -> List (List Q) -> List (List Q)
layer (MkLayer hs w1 w2) xs = mlpResidual w1 w2 (attendHeads hs xs xs)

-- | Add the ReLU block to the residual stream.
mlpResidual :: List (List Q) -> List (List Q) -> List (List Q) -> List (List Q)
mlpResidual w1 w2 xs = addSeq xs (mlpSeq w1 w2 xs)

-- | Run the layers in order.
layers :: List Layer -> List (List Q) -> List (List Q)
layers [] xs = xs
layers (l : ls) xs = layers ls (layer l xs)

-- | The residual stream after all layers.
forward :: Model -> List Nat -> List (List Q)
forward m@(MkModel _ _ ls _) ts = layers ls (embed m ts)

-- | The logit vector at each position.
logits :: Model -> List Nat -> List (List Q)
logits m@(MkModel _ _ _ ro) ts = mapMatVec ro (forward m ts)

-- | The index in a logit vector that has the largest element. The empty vector gives 0.
argmaxOrZero :: List Q -> Nat
argmaxOrZero xs = fromMaybeZero (argmaxFirstQ xs)

-- | Replace 'Nothing' by 0.
fromMaybeZero :: Maybe Nat -> Nat
fromMaybeZero Nothing = Zero
fromMaybeZero (Just n) = n

-- | The predicted token at each position, as the leftmost largest logit.
predict :: Model -> List Nat -> List Nat
predict m ts = argmaxSeq (logits m ts)

-- | The index of the largest element of each vector.
argmaxSeq :: List (List Q) -> List Nat
argmaxSeq [] = []
argmaxSeq (x : xs) = argmaxOrZero x : argmaxSeq xs
