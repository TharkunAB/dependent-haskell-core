{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Decompile the weights of a one-layer transformer into a vector term,
and prove that the term has the same meaning as the forward pass.

See Note [Decompile, step one].
-}
module Data.Transformer.Decompile.Dependent (
    -- * Vector terms
    SOpV (..),
    denV (..),
    headsTerm (..),

    -- * Decompile
    decompile (..),
    decompileSound (..),

    -- * Lemmas
    addNil (..),
    emptyBlock (..),
    oneLayer (..),
    addVecNil (..),
    headsTermDen (..),
    mlpEmptyResidual (..),
    mapMatVecCong (..),
    oneLayerDen (..),
) where

import Data.Nat.Dependent (Nat (..))
import Data.Transformer.Forward.Dependent
import Data.Transformer.Number.Dependent
import Data.Type.Equality.Dependent (sym, trans, (:~:) (Refl))
import GHC.List (List)
import Prelude (Maybe (..))

{- Note [Decompile, step one]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Step one of the decompile (T2a) turns the weights into a term of vectors,
'SOpV'. The term has the structure of the model: the embedding, the sum of
a stream and the outputs of heads, and a linear read-out. 'denV' is its
meaning, and it uses the functions of "Data.Transformer.Forward.Dependent".

'decompile' accepts exactly one layer with an empty ReLU block, with any
number of heads. All other models give 'Nothing'. The theorem
'decompileSound' says that 'logits' of the model equals 'denV' of the term,
for every token list of every length. It has no domain premise. A missing
row of the embedding tables is the zero vector on both sides.

The equality is propositional (':~:'). The proof needs no law of the
rationals: it unfolds the definitions and uses induction on the heads and
on the stream.

Step two (T2b) rewrites a head into a selector of the basis of
"Data.Transformer.Rasp.Dependent". It accepts only heads whose queries and
keys read the position block (position-only heads). A head whose scores
depend on the tokens gives 'Nothing' and belongs to T4.
-}

-- | A term of vectors. 'EmbedV' has the token and position tables of the model.
data SOpV
    = EmbedV (List (List Q)) (List (List Q))
    | AddV SOpV SOpV
    | LinV (List (List Q)) SOpV
    | AttendV Head SOpV

-- | The meaning of a term on a token list: one vector for each position.
denV :: SOpV -> List Nat -> List (List Q)
denV (EmbedV te pe) ts = embedFrom te pe Zero ts
denV (AddV a b) ts = addSeq (denV a ts) (denV b ts)
denV (LinV w s) ts = mapMatVec w (denV s ts)
denV (AttendV h s) ts = attend h (denV s ts)

{- | Add the outputs of the heads to an accumulator term. All heads read the
same stream term. The first argument is the stream.
-}
headsTerm :: SOpV -> SOpV -> List Head -> SOpV
headsTerm _ acc [] = acc
headsTerm e acc (h : hs) = headsTerm e (AddV acc (AttendV h e)) hs

-- | Decompile a model with one layer, an empty ReLU block and any heads.
decompile :: Model -> Maybe SOpV
decompile (MkModel te pe [] ro) = Nothing
decompile (MkModel te pe [MkLayer hs [] []] ro) = Just (LinV ro (headsTerm (EmbedV te pe) (EmbedV te pe) hs))
decompile (MkModel te pe [MkLayer hs [] (_ : _)] ro) = Nothing
decompile (MkModel te pe [MkLayer hs (_ : _) _] ro) = Nothing
decompile (MkModel te pe (_ : _ : _) ro) = Nothing

-- | Add the empty vector on the right.
addNil :: List Q -> List Q
addNil x = addVecQ x []

-- | The ReLU block with empty weights, on each position.
emptyBlock :: List (List Q) -> List (List Q)
emptyBlock y = mlpSeq [] [] y

-- | The model with one layer, the given heads and an empty ReLU block.
oneLayer :: List (List Q) -> List (List Q) -> List Head -> List (List Q) -> Model
oneLayer te pe hs ro = MkModel te pe [MkLayer hs [] []] ro

-- | Adding the empty vector on the right changes nothing.
addVecNil :: foreach (x :: List Q) -> addNil x :~: x
addVecNil [] = Refl
addVecNil (_ : _) = Refl

-- | The terms of the heads mean the heads, applied one after the other to the accumulator.
headsTermDen ::
    foreach (hs :: List Head) ->
    foreach (e :: SOpV) ->
    foreach (acc :: SOpV) ->
    foreach (ts :: List Nat) ->
    denV (headsTerm e acc hs) ts :~: attendHeads hs (denV e ts) (denV acc ts)
headsTermDen [] _ _ _ = Refl
headsTermDen (h : hs) e acc ts = headsTermDen hs e (AddV acc (AttendV h e)) ts

-- | An empty ReLU block adds nothing to the residual stream.
mlpEmptyResidual :: foreach (y :: List (List Q)) -> addSeq y (emptyBlock y) :~: y
mlpEmptyResidual [] = Refl
mlpEmptyResidual (x : xs) = case addVecNil x of
    Refl -> case mlpEmptyResidual xs of
        Refl -> Refl

-- | Applying a matrix to the vectors of two equal sequences gives equal results.
mapMatVecCong ::
    foreach (w :: List (List Q)) ->
    forall {a :: List (List Q)} {b :: List (List Q)}.
    a :~: b ->
    mapMatVec w a :~: mapMatVec w b
mapMatVecCong _ Refl = Refl

-- | The theorem for the accepted shape, with the weights in the arguments.
oneLayerDen ::
    foreach (te :: List (List Q)) ->
    foreach (pe :: List (List Q)) ->
    foreach (hs :: List Head) ->
    foreach (ro :: List (List Q)) ->
    foreach (ts :: List Nat) ->
    logits (oneLayer te pe hs ro) ts
        :~: denV (LinV ro (headsTerm (EmbedV te pe) (EmbedV te pe) hs)) ts
oneLayerDen te pe hs ro ts =
    mapMatVecCong
        ro
        ( trans
            (mlpEmptyResidual (attendHeads hs (embedFrom te pe Zero ts) (embedFrom te pe Zero ts)))
            (sym (headsTermDen hs (EmbedV te pe) (EmbedV te pe) ts))
        )

{- | A decompiled term has the same meaning as the forward pass, for every
token list of every length.
-}
decompileSound ::
    foreach (m :: Model) ->
    foreach (t :: SOpV) ->
    foreach (ts :: List Nat) ->
    decompile m :~: Just t ->
    logits m ts :~: denV t ts
decompileSound (MkModel te pe [] ro) t ts eq = case eq of {}
decompileSound (MkModel te pe [MkLayer hs [] []] ro) t ts Refl = oneLayerDen te pe hs ro ts
decompileSound (MkModel te pe [MkLayer hs [] (_ : _)] ro) t ts eq = case eq of {}
decompileSound (MkModel te pe [MkLayer hs (_ : _) _] ro) t ts eq = case eq of {}
decompileSound (MkModel te pe (_ : _ : _) ro) t ts eq = case eq of {}
