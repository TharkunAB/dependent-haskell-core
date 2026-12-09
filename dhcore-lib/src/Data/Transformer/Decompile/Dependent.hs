{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- See Note [Rewrite rules and type-level reduction].
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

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
    exactTerm (..),
    exactPasses (..),
    posRows (..),
    exactTermSound (..),
    modelOf (..),
    tablesOf (..),
    checkRows (..),
    exactTermC (..),
    exactCheckSound (..),
    exactCheckAccepts (..),
    checkOfModel (..),
    checkPasses (..),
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

{- Note [Rewrite rules and type-level reduction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module switches off rewrite rules. The flag '-fenable-rewrite-rules'
is on at -O1, and Cabal builds at -O1. With the flag on, the type checker
does not reduce the functions of this module in the types of
'exactCheckAccepts', 'exactCheckSound' and 'decompileExactSound'. At -O0, and
with '-fno-code', it reduces them. The cause is a difference of the
compiler. The flag is off for this module only. Check a change of this
module with '-O1 -fno-code' as well as '-O0'.
-}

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

Step two (T2b, part 1) is 'decompileExact'. It takes one selector table for
each head. It accepts the model only if every head is exact for its table
on every token list of length at most the number of position rows. The
check is a finite computation (see Note [Token classes] in
"Data.Transformer.Classes.Dependent"). A head whose scores depend on the
tokens in a way that changes the selected positions fails the check and
gives 'Nothing'. So the accepted heads are the position-only heads, and the
tables name their selectors. 'exactCheckSound' is the soundness theorem. It
is generic in the check data. See Note [Check data as a constant].

The link of the exact term to a term of the basis of
"Data.Transformer.Rasp.Dependent" is in "Data.Transformer.Agree.Dependent"
(T2c, 'linkSound'). It is a finite check, not a proof about the order of
the rationals. The order-theory reading of exact match, and the basis
additions for table selectors, belong to T4.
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
decompile (MkModel _ _ [] _) = Nothing
decompile (MkModel te pe [MkLayer hs [] []] ro) = Just (LinV ro (headsTerm (EmbedV te pe) (EmbedV te pe) hs))
decompile (MkModel _ _ [MkLayer _ [] (_ : _)] _) = Nothing
decompile (MkModel _ _ [MkLayer _ (_ : _) _] _) = Nothing
decompile (MkModel _ _ (_ : _ : _) _) = Nothing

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
decompileSound (MkModel _ _ [] _) _ _ eq = case eq of {}
decompileSound (MkModel te pe [MkLayer hs [] []] ro) _ ts Refl = oneLayerDen te pe hs ro ts
decompileSound (MkModel _ _ [MkLayer _ [] (_ : _)] _) _ _ eq = case eq of {}
decompileSound (MkModel _ _ [MkLayer _ (_ : _) _] _) _ _ eq = case eq of {}
decompileSound (MkModel _ _ (_ : _ : _) _) _ _ eq = case eq of {}

-- | Like 'headsTerm', with a table selector for each head. A missing table keeps the plain head.
headsTermT :: List Table -> SOpV -> SOpV -> List Head -> SOpV
headsTermT _ _ acc [] = acc
headsTermT [] e acc (h : hs) = headsTermT [] e (AddV acc (AttendV h e)) hs
headsTermT (t : ts) e acc (h : hs) = headsTermT ts e (AddV acc (AttendTableV t h e)) hs

-- | The term of 'decompileExact' for a model of the accepted shape. Other shapes give the embedding.
exactTerm :: Model -> List Table -> SOpV
exactTerm (MkModel te pe [MkLayer hs [] []] ro) tbls = LinV ro (headsTermT tbls (EmbedV te pe) (EmbedV te pe) hs)
exactTerm (MkModel te pe _ _) _ = EmbedV te pe

-- | The check data of a model of the accepted shape. Other shapes give 'Nothing'.
checkOfModel :: Model -> List Table -> Maybe Check
checkOfModel (MkModel _ _ [] _) _ = Nothing
checkOfModel (MkModel te pe [MkLayer hs [] []] _) tbls = Just (MkCheck te pe hs tbls)
checkOfModel (MkModel _ _ [MkLayer _ [] (_ : _)] _) _ = Nothing
checkOfModel (MkModel _ _ [MkLayer _ (_ : _) _] _) _ = Nothing
checkOfModel (MkModel _ _ (_ : _ : _) _) _ = Nothing

-- | Run the check, if there is one.
checkPasses :: Maybe Check -> Bool
checkPasses Nothing = False
checkPasses (Just c) = checkLens c

-- | The check of 'decompileExact': every head is exact on every token list that fits.
exactPasses :: Model -> List Table -> Bool
exactPasses m tbls = checkPasses (checkOfModel m tbls)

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
decompileExact m tbls = exactResult (exactPasses m tbls) (exactTerm m tbls)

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
headsTermTDen (_ : _) [] _ _ _ _ eq = case eq of {}
headsTermTDen (h : hs) (t : tbls) te pe acc ts eq =
    trans
        (headsTermTDen hs tbls te pe (AddV acc (AttendTableV t h (EmbedV te pe))) ts (andBR (exactHeadAt h t (embedFrom te pe Zero ts)) (exactAll hs tbls (embedFrom te pe Zero ts)) eq))
        ( attendHeadsCong
            hs
            (embedFrom te pe Zero ts)
            (addSeqCong (denV acc ts) (sym (attendExact h t (embedFrom te pe Zero ts) (andBL (exactHeadAt h t (embedFrom te pe Zero ts)) (exactAll hs tbls (embedFrom te pe Zero ts)) eq))))
        )

{- | The term of an exact model has the meaning of the model, for every token
list that fits in the position table, if the check passed.
-}
exactTermSound ::
    foreach (te :: List (List Q)) ->
    foreach (pe :: List (List Q)) ->
    foreach (hs :: List Head) ->
    foreach (ro :: List (List Q)) ->
    foreach (tbls :: List Table) ->
    foreach (ts :: List Nat) ->
    LE (size ts) (rowCount pe) ->
    checkLens (MkCheck te pe hs tbls) :~: True ->
    logits (MkModel te pe [MkLayer hs [] []] ro) ts
        :~: denV (exactTerm (MkModel te pe [MkLayer hs [] []] ro) tbls) ts
exactTermSound te pe hs ro tbls ts q ok =
    mapMatVecCong
        ro
        ( trans
            (mlpEmptyResidual (attendHeads hs (embedFrom te pe Zero ts) (embedFrom te pe Zero ts)))
            (sym (headsTermTDen hs tbls te pe (EmbedV te pe) ts (checkSound te pe hs tbls ts q ok)))
        )

{- Note [Check data as a constant]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A closed evaluation of 'checkLens' on a check that the evaluator builds from
the pieces of a model takes more than ten minutes. The same evaluation on
a top-level constant of type 'Check' takes one second. The evaluator
computes a constant once. Also, a constant does not unfold in a type
equation (see TopLevelConstantTypeMismatch in repros). So an example states
its theorem about 'modelOf' applied to the constant. The theorem
'exactCheckSound' is generic in the check, and the constant is never
unfolded by the type checker. Only 'checkLens' of the constant is evaluated.
-}

-- | The model with one layer, the heads and tables of a check, and a read-out.
modelOf :: Check -> List (List Q) -> Model
modelOf (MkCheck te pe hs _) ro = MkModel te pe [MkLayer hs [] []] ro

-- | The tables of a check.
tablesOf :: Check -> List Table
tablesOf (MkCheck _ _ _ tbls) = tbls

-- | The number of position rows of a check.
checkRows :: Check -> Nat
checkRows (MkCheck _ pe _ _) = rowCount pe

-- | The term of the decompile for the model of a check.
exactTermC :: Check -> List (List Q) -> SOpV
exactTermC c ro = exactTerm (modelOf c ro) (tablesOf c)

-- | The theorem of 'exactTermSound' for the model of a check.
exactCheckSound ::
    foreach (c :: Check) ->
    foreach (ro :: List (List Q)) ->
    foreach (ts :: List Nat) ->
    LE (size ts) (checkRows c) ->
    checkLens c :~: True ->
    logits (modelOf c ro) ts :~: denV (exactTermC c ro) ts
exactCheckSound (MkCheck te pe hs tbls) ro ts q ok = exactTermSound te pe hs ro tbls ts q ok

-- | With a passed check, the decompile of the model of a check gives its term.
exactCheckAccepts ::
    foreach (c :: Check) ->
    foreach (ro :: List (List Q)) ->
    checkLens c :~: True ->
    decompileExact (modelOf c ro) (tablesOf c) :~: Just (exactTermC c ro)
exactCheckAccepts (MkCheck _ _ _ _) _ ok = case ok of Refl -> Refl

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
decompileExactSound (MkModel _ _ [] _) _ _ _ eq _ = case eq of {}
decompileExactSound (MkModel te pe [MkLayer hs [] []] ro) tbls t ts eq q =
    case exactResultVal (exactPasses (MkModel te pe [MkLayer hs [] []] ro) tbls) (exactTerm (MkModel te pe [MkLayer hs [] []] ro) tbls) t eq of
        Refl -> exactTermSound te pe hs ro tbls ts q (exactResultTrue (exactPasses (MkModel te pe [MkLayer hs [] []] ro) tbls) (exactTerm (MkModel te pe [MkLayer hs [] []] ro) tbls) t eq)
decompileExactSound (MkModel _ _ [MkLayer _ [] (_ : _)] _) _ _ _ eq _ = case eq of {}
decompileExactSound (MkModel _ _ [MkLayer _ (_ : _) _] _) _ _ _ eq _ = case eq of {}
decompileExactSound (MkModel _ _ (_ : _ : _) _) _ _ _ eq _ = case eq of {}

-- | The position table of a model.
posRows :: Model -> List (List Q)
posRows (MkModel _ pe _ _) = pe
