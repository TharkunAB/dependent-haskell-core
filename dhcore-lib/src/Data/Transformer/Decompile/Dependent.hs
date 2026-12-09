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
    headsTermT (..),
    attendTable (..),

    -- * Decompile
    decompile (..),
    decompileSound (..),
    decompileExact (..),
    decompileExactSound (..),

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

import Data.List.Dependent (size (..))
import Data.Nat.Dependent (
    LE (..),
    Nat (..),
 )
import Data.Transformer.Attention.Dependent
import Data.Transformer.Classes.Dependent
import Data.Transformer.Forward.Dependent
import Data.Transformer.Number.Dependent
import Data.Type.Equality.Dependent (sym, trans, (:~:) (Refl))
import GHC.List (List)
import Prelude (Bool (..), Maybe (..))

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
    | AttendTableV Table Head SOpV

-- | The meaning of a term on a token list: one vector for each position.
denV :: SOpV -> List Nat -> List (List Q)
denV (EmbedV te pe) ts = embedFrom te pe Zero ts
denV (AddV a b) ts = addSeq (denV a ts) (denV b ts)
denV (LinV w s) ts = mapMatVec w (denV s ts)
denV (AttendV h s) ts = attend h (denV s ts)
denV (AttendTableV tbl h s) ts = attendTable tbl h (denV s ts)

-- | The output of a head whose selector is a table, on a stream.
attendTable :: Table -> Head -> List (List Q) -> List (List Q)
attendTable tbl (MkHead wq wk wv wo) xs = attendTableFrom tbl wo (mapMatVec wq xs) (mapMatVec wk xs) (mapMatVec wv xs) Zero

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

-- | Like 'headsTerm', with a table selector for each head. A missing table keeps the plain head.
headsTermT :: List Table -> SOpV -> SOpV -> List Head -> SOpV
headsTermT _ _ acc [] = acc
headsTermT [] e acc (h : hs) = headsTermT [] e (AddV acc (AttendV h e)) hs
headsTermT (t : ts) e acc (h : hs) = headsTermT ts e (AddV acc (AttendTableV t h e)) hs

-- | Keep the term if the check passed.
exactResult :: Bool -> SOpV -> Maybe SOpV
exactResult True t = Just t
exactResult False _ = Nothing

{- | Decompile a model with one layer, an empty ReLU block and any heads, with
a table selector for each head. The result is 'Just' only if every head is
exact for its table at every token list of length at most the number of
position rows. See Note [Token classes].
-}
decompileExact :: Model -> List Table -> Maybe SOpV
decompileExact (MkModel te pe [] ro) _ = Nothing
decompileExact (MkModel te pe [MkLayer hs [] []] ro) tbls =
    exactResult
        (forallLens (MkCheck te pe hs tbls) (rowCount te) (rowCount pe))
        (LinV ro (headsTermT tbls (EmbedV te pe) (EmbedV te pe) hs))
decompileExact (MkModel te pe [MkLayer hs [] (_ : _)] ro) _ = Nothing
decompileExact (MkModel te pe [MkLayer hs (_ : _) _] ro) _ = Nothing
decompileExact (MkModel te pe (_ : _ : _) ro) _ = Nothing

-- | A kept term means the check passed.
exactResultTrue :: foreach (b :: Bool) -> foreach (x :: SOpV) -> foreach (t :: SOpV) -> exactResult b x :~: Just t -> b :~: True
exactResultTrue True _ _ _ = Refl
exactResultTrue False _ _ eq = case eq of {}

-- | A kept term is the given term.
exactResultVal :: foreach (b :: Bool) -> foreach (x :: SOpV) -> foreach (t :: SOpV) -> exactResult b x :~: Just t -> x :~: t
exactResultVal True _ _ Refl = Refl
exactResultVal False _ _ eq = case eq of {}

-- | Adding equal sequences on the right gives equal sums.
addSeqCong ::
    foreach (a :: List (List Q)) ->
    forall {x :: List (List Q)} {y :: List (List Q)}.
    x :~: y ->
    addSeq a x :~: addSeq a y
addSeqCong _ Refl = Refl

-- | Heads applied to equal accumulators give equal results.
attendHeadsCong ::
    foreach (hs :: List Head) ->
    foreach (xs :: List (List Q)) ->
    forall {a :: List (List Q)} {b :: List (List Q)}.
    a :~: b ->
    attendHeads hs xs a :~: attendHeads hs xs b
attendHeadsCong _ _ Refl = Refl

-- | A head that is exact for a table has the output of the table selector.
attendExact ::
    foreach (h :: Head) ->
    foreach (tbl :: Table) ->
    foreach (xs :: List (List Q)) ->
    exactHeadAt h tbl xs :~: True ->
    attend h xs :~: attendTable tbl h xs
attendExact (MkHead wq wk wv wo) tbl xs eq =
    attendFromTable tbl wo (mapMatVec wq xs) (mapMatVec wk xs) (mapMatVec wv xs) Zero eq

-- | The terms with tables mean the heads, if all heads are exact.
headsTermTDen ::
    foreach (hs :: List Head) ->
    foreach (tbls :: List Table) ->
    foreach (te :: List (List Q)) ->
    foreach (pe :: List (List Q)) ->
    foreach (acc :: SOpV) ->
    foreach (ts :: List Nat) ->
    exactAll hs tbls (embedFrom te pe Zero ts) :~: True ->
    denV (headsTermT tbls (EmbedV te pe) acc hs) ts
        :~: attendHeads hs (embedFrom te pe Zero ts) (denV acc ts)
headsTermTDen [] _ _ _ _ _ _ = Refl
headsTermTDen (h : hs) [] _ _ _ _ eq = case eq of {}
headsTermTDen (h : hs) (t : tbls) te pe acc ts eq =
    trans
        (headsTermTDen hs tbls te pe (AddV acc (AttendTableV t h (EmbedV te pe))) ts (andBR (exactHeadAt h t (embedFrom te pe Zero ts)) (exactAll hs tbls (embedFrom te pe Zero ts)) eq))
        ( attendHeadsCong
            hs
            (embedFrom te pe Zero ts)
            (addSeqCong (denV acc ts) (sym (attendExact h t (embedFrom te pe Zero ts) (andBL (exactHeadAt h t (embedFrom te pe Zero ts)) (exactAll hs tbls (embedFrom te pe Zero ts)) eq))))
        )

{- | A decompiled exact term has the same meaning as the forward pass, for
every token list that fits in the position table.
-}
decompileExactSound ::
    foreach (m :: Model) ->
    foreach (tbls :: List Table) ->
    foreach (t :: SOpV) ->
    foreach (ts :: List Nat) ->
    decompileExact m tbls :~: Just t ->
    LE (size ts) (rowCount (posRows m)) ->
    logits m ts :~: denV t ts
decompileExactSound (MkModel te pe [] ro) _ t ts eq _ = case eq of {}
decompileExactSound (MkModel te pe [MkLayer hs [] []] ro) tbls t ts eq q =
    case exactResultVal (forallLens (MkCheck te pe hs tbls) (rowCount te) (rowCount pe)) (LinV ro (headsTermT tbls (EmbedV te pe) (EmbedV te pe) hs)) t eq of
        Refl ->
            mapMatVecCong
                ro
                ( trans
                    (mlpEmptyResidual (attendHeads hs (embedFrom te pe Zero ts) (embedFrom te pe Zero ts)))
                    ( sym
                        ( headsTermTDen
                            hs
                            tbls
                            te
                            pe
                            (EmbedV te pe)
                            ts
                            (checkSound te pe hs tbls ts q (exactResultTrue (forallLens (MkCheck te pe hs tbls) (rowCount te) (rowCount pe)) (LinV ro (headsTermT tbls (EmbedV te pe) (EmbedV te pe) hs)) t eq))
                        )
                    )
                )
decompileExactSound (MkModel te pe [MkLayer hs [] (_ : _)] ro) _ t ts eq _ = case eq of {}
decompileExactSound (MkModel te pe [MkLayer hs (_ : _) _] ro) _ t ts eq _ = case eq of {}
decompileExactSound (MkModel te pe (_ : _ : _) ro) _ t ts eq _ = case eq of {}

-- | The position table of a model.
posRows :: Model -> List (List Q)
posRows (MkModel _ pe _ _) = pe
