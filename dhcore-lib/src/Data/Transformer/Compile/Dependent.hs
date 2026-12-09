{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Compile the lag selector of the basis to the weights of a one-layer
transformer, for any vocabulary, number of positions and lag.

See Note [Compile the lag selector].
-}
module Data.Transformer.Compile.Dependent (
    compileLag (..),
    lagCheck (..),
    lagSpec (..),
    lagSpecVs (..),
    lagTable (..),
    lagLinkSound (..),
    lagModelSound (..),
    rowCountPosRows (..),
) where

import Data.List.Dependent (size (..))
import Data.Nat.Dependent (LE (..), Nat (..), plus (..))

import Data.Transformer.Agree.Dependent
import Data.Transformer.Attention.Dependent
import Data.Transformer.Classes.Dependent
import Data.Transformer.Decompile.Dependent
import Data.Transformer.Example.Dependent (lagTokens (..))
import Data.Transformer.Forward.Dependent
import Data.Transformer.Number.Dependent
import Data.Transformer.Rasp.Dependent
import Data.Type.Equality.Dependent (cong, (:~:) (Refl))
import GHC.List (List)
import Prelude (Bool (..))

{- Note [Compile the lag selector]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
@lagTokens c@ is the term of the basis that gives, at each position, the
token @c@ positions before, or the default 0 if there is none. 'compileLag'
builds the weights of a model with this meaning. The vocabulary has @V@
tokens, and the input has at most @P@ positions. The residual stream has
@V + P + V@ dimensions, in three blocks: the one-hot token, the one-hot
position, and the one-hot output.

* The query at position @i@ has @P + 1@ coordinates. Coordinate @r < P@ is
  1 if @i = r + c@. So it is the one-hot of @i - c@ if @i >= c@. The last
  coordinate is 1 if @i < c@.
* The key at position @j@ has the one-hot of @j@ in the first @P@
  coordinates. Its last coordinate is 1 if @j = 0@.
* So the score is 1 at the position @i - c@ if @i >= c@, and 1 at the BOS
  position 0 if @i < c@. The other scores are 0.
* The value is the one-hot token. The output matrix writes it to the output
  block. The read-out reads the output block.

The table of the head, 'lagTable', has this selection as a mask for each
row. The proofs are the generic theorems 'lagLinkSound' and
'lagModelSound': if two checks pass, the compiled model agrees with the
term. The checks are finite computations for a given @V@, @P@ and @c@. A
proof for all @V@, @P@ and @c@ needs the order reading of exact match (T4).

The models for the checks are given as arguments, not as constants, so
that the theorems apply to them. A closed evaluation of a check that is
built in an application can be slow. See Note [Check data as a constant] in
"Data.Transformer.Decompile.Dependent".
-}

-- | The zero vector of a given length.
zeroV :: Nat -> List Q
zeroV Zero = []
zeroV (Succ n) = zeroQ : zeroV n

-- | The vector of a given length with 1 at a given index. No index in range gives zero.
unitV :: Nat -> Nat -> List Q
unitV Zero _ = []
unitV (Succ n) Zero = fromNatQ (Succ Zero) : zeroV n
unitV (Succ n) (Succ k) = zeroQ : unitV n k

-- | The vector of a given length with 1 at the indices below a bound.
lowV :: Nat -> Nat -> List Q
lowV Zero _ = []
lowV (Succ n) Zero = zeroQ : zeroV n
lowV (Succ n) (Succ k) = fromNatQ (Succ Zero) : lowV n k

-- | Append two vectors.
appV :: List Q -> List Q -> List Q
appV [] ys = ys
appV (x : xs) ys = x : appV xs ys

-- | A row of the blocks: tokens (@V@), positions (@P@) and outputs (@V@).
blocks :: Nat -> Nat -> List Q -> List Q -> List Q -> List Q
blocks _ _ a b c = appV a (appV b c)

-- | The residual row of a token: the one-hot token.
tokRow :: Nat -> Nat -> Nat -> List Q
tokRow v p t = blocks v p (unitV v t) (zeroV p) (zeroV v)

-- | The residual row of a position: the one-hot position.
posRow :: Nat -> Nat -> Nat -> List Q
posRow v p j = blocks v p (zeroV v) (unitV p j) (zeroV v)

-- | The residual row of an output token: the one-hot output.
outRow :: Nat -> Nat -> Nat -> List Q
outRow v p t = blocks v p (zeroV v) (zeroV p) (unitV v t)

-- | The rows of the tokens @j, j + 1, ..@, @n@ rows.
tokRows :: Nat -> Nat -> Nat -> Nat -> List (List Q)
tokRows _ _ _ Zero = []
tokRows v p j (Succ n) = tokRow v p j : tokRows v p (Succ j) n

-- | The rows of the positions @j, j + 1, ..@, @n@ rows.
posBlock :: Nat -> Nat -> Nat -> Nat -> List (List Q)
posBlock _ _ _ Zero = []
posBlock v p j (Succ n) = posRow v p j : posBlock v p (Succ j) n

-- | The rows of the output tokens @j, j + 1, ..@, @n@ rows.
outRows :: Nat -> Nat -> Nat -> Nat -> List (List Q)
outRows _ _ _ Zero = []
outRows v p j (Succ n) = outRow v p j : outRows v p (Succ j) n

-- | The query rows: row @r@ reads position @r + c@, and the last row reads the positions below @c@.
queryRows :: Nat -> Nat -> Nat -> Nat -> Nat -> List (List Q)
queryRows v p c _ Zero = blocks v p (zeroV v) (lowV p c) (zeroV v) : []
queryRows v p c r (Succ n) = posRow v p (plus r c) : queryRows v p c (Succ r) n

-- | The key rows: the position rows, and a last row that reads the BOS position.
keyRows :: Nat -> Nat -> List (List Q)
keyRows v p = appRows (posBlock v p Zero p) (posRow v p Zero : [])

-- | Append two lists of rows.
appRows :: List (List Q) -> List (List Q) -> List (List Q)
appRows [] ys = ys
appRows (x : xs) ys = x : appRows xs ys

-- | The rows of the output matrix of the head: no write to the first @V + P@ coordinates.
zeroRows :: Nat -> Nat -> List (List Q)
zeroRows _ Zero = []
zeroRows v (Succ n) = zeroV v : zeroRows v n

-- | The unit rows @j, j + 1, ..@ of length @v@, @n@ rows.
unitRows :: Nat -> Nat -> Nat -> List (List Q)
unitRows _ _ Zero = []
unitRows v j (Succ n) = unitV v j : unitRows v (Succ j) n

-- | The output matrix of the head.
outMatrix :: Nat -> Nat -> List (List Q)
outMatrix v p = appRows (zeroRows v (plus v p)) (unitRows v Zero v)

-- | The check data of the compiled model: the head, and its table.
lagCheck :: Nat -> Nat -> Nat -> Check
lagCheck v p c =
    MkCheck
        (tokRows v p Zero v)
        (posBlock v p Zero p)
        (MkHead (queryRows v p c Zero p) (keyRows v p) (tokRows v p Zero v) (outMatrix v p) : [])
        (lagTable p c : [])

-- | The compiled model: the model of the check data, with the read-out of the output block.
compileLag :: Nat -> Nat -> Nat -> Model
compileLag v p c = modelOf (lagCheck v p c) (outRows v p Zero v)

-- | The model and the term of the basis.
lagSpec :: Nat -> Nat -> Nat -> Spec
lagSpec v p c = MkSpec (compileLag v p c) (lagTokens c)

-- | The model of lag @c@ and the term of lag @d@. They agree only if @c = d@, in general.
lagSpecVs :: Nat -> Nat -> Nat -> Nat -> Spec
lagSpecVs v p c d = MkSpec (compileLag v p c) (lagTokens d)

-- | Is @a < b@?
ltN :: Nat -> Nat -> Bool
ltN _ Zero = False
ltN Zero (Succ _) = True
ltN (Succ a) (Succ b) = ltN a b

-- | Is @a = b@?
eqN :: Nat -> Nat -> Bool
eqN Zero Zero = True
eqN Zero (Succ _) = False
eqN (Succ _) Zero = False
eqN (Succ a) (Succ b) = eqN a b

-- | Does row @i@ select the position @j@? It selects @i - c@ if @i >= c@, and the BOS position if not.
lagSel :: Nat -> Nat -> Nat -> Bool
lagSel c i j = lagSelIf (ltN i c) c i j

-- | The same, given the result of @i < c@.
lagSelIf :: Bool -> Nat -> Nat -> Nat -> Bool
lagSelIf True _ _ j = eqN j Zero
lagSelIf False c i j = eqN (plus j c) i

-- | The mask of row @i@ over the positions @j, j + 1, ..@, @n@ of them.
lagMask :: Nat -> Nat -> Nat -> Nat -> List Bool
lagMask _ _ _ Zero = []
lagMask c i j (Succ n) = lagSel c i j : lagMask c i (Succ j) n

-- | The rows @i, i + 1, ..@ of the table, @n@ of them. Row @i@ has @i + 1@ entries.
lagRows :: Nat -> Nat -> Nat -> List (List Bool)
lagRows _ _ Zero = []
lagRows c i (Succ n) = lagMask c i Zero (Succ i) : lagRows c (Succ i) n

-- | The table of the head for @P@ positions.
lagTable :: Nat -> Nat -> Table
lagTable p c = lagRows c Zero p

-- | A list of position rows has the given length.
rowCountPosRows ::
    foreach (v :: Nat) ->
    foreach (p :: Nat) ->
    foreach (j :: Nat) ->
    foreach (n :: Nat) ->
    rowCount (posBlock v p j n) :~: n
rowCountPosRows _ _ _ Zero = Refl
rowCountPosRows v p j (Succ n) = cong Succ (rowCountPosRows v p (Succ j) n)

{- | The compiled model, decompiled, agrees with the lag term on every token
list that starts with BOS, has @p@ other tokens at most, and has all other
tokens at most @v@. The vocabulary has @v + 1@ tokens, and the input has at
most @p + 1@ positions. The premises are the two checks.
-}
lagLinkSound ::
    foreach (v :: Nat) ->
    foreach (p :: Nat) ->
    foreach (c :: Nat) ->
    foreach (ts :: List Nat) ->
    Below v ts ->
    LE (size ts) p ->
    checkLens (lagCheck (Succ v) (Succ p) c) :~: True ->
    agreeLens (lagSpec (Succ v) (Succ p) c) v p :~: True ->
    rowsAgree
        (denV (exactTermC (lagCheck (Succ v) (Succ p) c) (outRows (Succ v) (Succ p) Zero (Succ v))) (Zero : ts))
        (den (lagTokens c) (Zero : ts))
        :~: True
lagLinkSound v p c ts b q ok ag =
    linkSound
        (lagCheck (Succ v) (Succ p) c)
        (outRows (Succ v) (Succ p) Zero (Succ v))
        (lagTokens c)
        v
        p
        ts
        b
        q
        (rowCountPosRows (Succ v) (Succ p) Zero (Succ p))
        ok
        ag

-- | The compiled model itself agrees with the lag term, on the same lists.
lagModelSound ::
    foreach (v :: Nat) ->
    foreach (p :: Nat) ->
    foreach (c :: Nat) ->
    foreach (ts :: List Nat) ->
    Below v ts ->
    LE (size ts) p ->
    agreeLens (lagSpec (Succ v) (Succ p) c) v p :~: True ->
    agreeBos (lagSpec (Succ v) (Succ p) c) ts :~: True
lagModelSound v p c ts b q ag = agreeLensSound (lagSpec (Succ v) (Succ p) c) v p ts b q ag
