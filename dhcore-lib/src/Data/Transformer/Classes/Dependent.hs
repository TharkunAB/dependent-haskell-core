{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | A finite check of a head over all token lists of bounded length, and
the proof that it covers every token list.

See Note [Token classes].
-}
module Data.Transformer.Classes.Dependent (
    Check (..),
    rowCount (..),
    clampToks (..),
    exactHeadAt (..),
    exactAll (..),
    okSeq (..),
    forallSeqs (..),
    forallSeqsK (..),
    forallLens (..),
    checkLens (..),
    checkSound (..),

    -- * Lemmas
    snoc (..),
    snocApp (..),
    rowClamp (..),
    embedClamp (..),
    okSeqCong (..),
    exactAllCong (..),
    forallSeqsCong (..),
    addVecLeft (..),
    minLe (..),
    leStrict (..),
    leSuccCases (..),
    forallLeSound (..),
    forallSeqsSound (..),
    forallLensSound (..),
) where

import Data.List.Dependent (size (..), (++) (..))
import Data.List.Dependent.Properties (appendNilR)
import Data.Nat.Dependent (LE (..), Nat (..), minNat (..))
import Data.Transformer.Attention.Dependent
import Data.Transformer.Forward.Dependent
import Data.Transformer.Number.Dependent
import Data.Type.Equality.Dependent (sym, trans, (:~:) (Refl))
import GHC.List (List)
import Prelude (Bool (..), Either (..))

{- Note [Token classes]
~~~~~~~~~~~~~~~~~~~~~~~
The embedding table @te@ has @V@ rows. A token @t >= V@ has no row, so its
embedding row is the empty vector, the same as the row of token @V@. So the
forward pass of a token list equals the forward pass of the list with each
token replaced by @min t V@. This is 'embedClamp'. After the replacement
every token is one of the @V + 1@ classes @0 .. V@.

'forallSeqs' checks a predicate on every sequence of a given length over
the classes. 'forallLens' does this for every length up to a bound. The
check has @(V + 1)^n@ sequences for length @n@. 'checkSound' says that a
passed check covers every token list of every length up to the bound.
This replaces an argument by the laws of the rationals with a finite
computation. The proof is structural.
-}

-- | The data of a check: token table, position table, heads, and one selector table per head.
data Check = MkCheck (List (List Q)) (List (List Q)) (List Head) (List Table)

-- | The number of rows of a table.
rowCount :: List (List Q) -> Nat
rowCount [] = Zero
rowCount (_ : rs) = Succ (rowCount rs)

-- | Replace each token by its class: the token itself, or @v@ if it is larger.
clampToks :: Nat -> List Nat -> List Nat
clampToks _ [] = []
clampToks v (t : ts) = minNat t v : clampToks v ts

-- | Append one token.
snoc :: List Nat -> Nat -> List Nat
snoc [] x = x : []
snoc (y : ys) x = y : snoc ys x

-- | Check one head against a table, on the residual stream.
exactHeadAt :: Head -> Table -> List (List Q) -> Bool
exactHeadAt (MkHead wq wk _ _) tbl xs = exactFrom tbl (mapMatVec wq xs) (mapMatVec wk xs) Zero

-- | Check all heads against their tables. A missing table is a failure.
exactAll :: List Head -> List Table -> List (List Q) -> Bool
exactAll [] _ _ = True
exactAll (_ : _) [] _ = False
exactAll (h : hs) (t : ts) xs = andB (exactHeadAt h t xs) (exactAll hs ts xs)

-- | The check on one token list.
okSeq :: Check -> List Nat -> Bool
okSeq (MkCheck te pe hs tbls) ts = exactAll hs tbls (embedFrom te pe Zero ts)

{- | The check on every extension of a prefix by @n@ tokens over the classes
@0 .. k@ for the next token and @0 .. v@ for the later ones. The recursion is
lexicographic in @n@ and @k@: a call for the next token gets a smaller @n@,
and a call for the next smaller class gets a smaller @k@.
-}
forallSeqsK :: Check -> Nat -> Nat -> List Nat -> Nat -> Bool
forallSeqsK c _ Zero acc _ = okSeq c acc
forallSeqsK c v (Succ n) acc Zero = forallSeqsK c v n (snoc acc Zero) v
forallSeqsK c v (Succ n) acc (Succ k) =
    andB (forallSeqsK c v n (snoc acc (Succ k)) v) (forallSeqsK c v (Succ n) acc k)

-- | The check on every extension of a prefix by @n@ tokens over the classes @0 .. v@.
forallSeqs :: Check -> Nat -> Nat -> List Nat -> Bool
forallSeqs c v n acc = forallSeqsK c v n acc v

-- | The check for every length @p, p - 1, .., 0@.
forallLens :: Check -> Nat -> Nat -> Bool
forallLens c v Zero = forallSeqs c v Zero []
forallLens c v (Succ p) = andB (forallSeqs c v (Succ p) []) (forallLens c v p)

-- | A min is at most its second argument.
minLe :: foreach (t :: Nat) -> foreach (v :: Nat) -> LE (minNat t v) v
minLe Zero _ = LEZero
minLe (Succ _) Zero = LEZero
minLe (Succ t) (Succ v) = LESucc (minLe t v)

-- | If @m <= k@, then @m = k@ or @m + 1 <= k@.
leStrict :: foreach (m :: Nat) -> foreach (k :: Nat) -> LE m k -> Either (m :~: k) (LE (Succ m) k)
leStrict Zero Zero LEZero = Left Refl
leStrict Zero (Succ _) LEZero = Right (LESucc LEZero)
leStrict (Succ m) (Succ k) (LESucc q) = case leStrict m k q of
    Left Refl -> Left Refl
    Right r -> Right (LESucc r)

-- | If @m <= k + 1@, then @m = k + 1@ or @m <= k@.
leSuccCases :: foreach (m :: Nat) -> foreach (k :: Nat) -> LE m (Succ k) -> Either (m :~: Succ k) (LE m k)
leSuccCases Zero _ LEZero = Right LEZero
leSuccCases (Succ m) k (LESucc q) = case leStrict m k q of
    Left Refl -> Left Refl
    Right r -> Right r

-- | The check respects equal token lists.
okSeqCong :: foreach (c :: Check) -> forall {a :: List Nat} {b :: List Nat}. a :~: b -> okSeq c a :~: okSeq c b
okSeqCong _ Refl = Refl

-- | Checking the heads respects equal streams.
exactAllCong ::
    foreach (hs :: List Head) ->
    foreach (tbls :: List Table) ->
    forall {a :: List (List Q)} {b :: List (List Q)}.
    a :~: b ->
    exactAll hs tbls a :~: exactAll hs tbls b
exactAllCong _ _ Refl = Refl

-- | The sequence check respects equal lengths.
forallSeqsCong ::
    foreach (c :: Check) ->
    foreach (v :: Nat) ->
    foreach (acc :: List Nat) ->
    forall {m :: Nat} {n :: Nat}.
    m :~: n ->
    forallSeqs c v m acc :~: forallSeqs c v n acc
forallSeqsCong _ _ _ Refl = Refl

-- | Adding to equal vectors on the left gives equal sums.
addVecLeft ::
    foreach (y :: List Q) ->
    forall {a :: List Q} {b :: List Q}.
    a :~: b ->
    addVecQ a y :~: addVecQ b y
addVecLeft _ Refl = Refl

-- | Appending after a 'snoc' moves the token to the front of the rest.
snocApp ::
    foreach (acc :: List Nat) ->
    foreach (x :: Nat) ->
    foreach (rest :: List Nat) ->
    snoc acc x ++ rest :~: acc ++ (x : rest)
snocApp [] _ _ = Refl
snocApp (_ : ys) x rest = consCong2 Refl (snocApp ys x rest)

-- | A token at or above the number of rows has the same row as the class @V@.
rowClamp :: foreach (te :: List (List Q)) -> foreach (t :: Nat) -> nthRow te t :~: nthRow te (minNat t (rowCount te))
rowClamp [] Zero = Refl
rowClamp [] (Succ _) = Refl
rowClamp (_ : _) Zero = Refl
rowClamp (_ : rs) (Succ t) = rowClamp rs t

-- | The embedding of a token list equals the embedding of its classes.
embedClamp ::
    foreach (te :: List (List Q)) ->
    foreach (pe :: List (List Q)) ->
    foreach (i :: Nat) ->
    foreach (ts :: List Nat) ->
    embedFrom te pe i ts :~: embedFrom te pe i (clampToks (rowCount te) ts)
embedClamp _ _ _ [] = Refl
embedClamp te pe i (t : ts) =
    consCong2 (addVecLeft (nthRow pe i) (rowClamp te t)) (embedClamp te pe (Succ i) ts)

-- | A passed 'forallSeqsK' covers each class @m <= k@ as the next token.
forallLeSound ::
    foreach (c :: Check) ->
    foreach (v :: Nat) ->
    foreach (n :: Nat) ->
    foreach (acc :: List Nat) ->
    foreach (k :: Nat) ->
    foreach (m :: Nat) ->
    LE m k ->
    forallSeqsK c v (Succ n) acc k :~: True ->
    forallSeqs c v n (snoc acc m) :~: True
forallLeSound _ _ _ _ Zero Zero LEZero eq = eq
forallLeSound c v n acc (Succ k) Zero LEZero eq =
    forallLeSound c v n acc k Zero LEZero (andBR (forallSeqsK c v n (snoc acc (Succ k)) v) (forallSeqsK c v (Succ n) acc k) eq)
forallLeSound c v n acc (Succ k) (Succ m) (LESucc q) eq = case leStrict m k q of
    Left Refl -> andBL (forallSeqsK c v n (snoc acc (Succ m)) v) (forallSeqsK c v (Succ n) acc m) eq
    Right r -> forallLeSound c v n acc k (Succ m) r (andBR (forallSeqsK c v n (snoc acc (Succ k)) v) (forallSeqsK c v (Succ n) acc k) eq)

-- | A passed check of the sequences of length @size ts@ covers the classes of @ts@.
forallSeqsSound ::
    foreach (c :: Check) ->
    foreach (v :: Nat) ->
    foreach (ts :: List Nat) ->
    foreach (acc :: List Nat) ->
    forallSeqs c v (size ts) acc :~: True ->
    okSeq c (acc ++ clampToks v ts) :~: True
forallSeqsSound c _ [] acc eq = trans (okSeqCong c (appendNilR acc)) eq
forallSeqsSound c v (t : ts) acc eq =
    trans
        (okSeqCong c (sym (snocApp acc (minNat t v) (clampToks v ts))))
        (forallSeqsSound c v ts (snoc acc (minNat t v)) (forallLeSound c v (size ts) acc v (minNat t v) (minLe t v) eq))

-- | A passed 'forallLens' covers each length @size ts <= p@.
forallLensSound ::
    foreach (c :: Check) ->
    foreach (v :: Nat) ->
    foreach (ts :: List Nat) ->
    foreach (p :: Nat) ->
    LE (size ts) p ->
    forallLens c v p :~: True ->
    forallSeqs c v (size ts) [] :~: True
forallLensSound _ _ [] Zero LEZero eq = eq
forallLensSound _ _ (_ : _) Zero q _ = case q of {}
forallLensSound c v ts (Succ p) q eq = case leSuccCases (size ts) p q of
    Left e -> trans (forallSeqsCong c v [] e) (andBL (forallSeqs c v (Succ p) []) (forallLens c v p) eq)
    Right r -> forallLensSound c v ts p r (andBR (forallSeqs c v (Succ p) []) (forallLens c v p) eq)

-- | The check on every token list of length at most the number of position rows.
checkLens :: Check -> Bool
checkLens (MkCheck te pe hs tbls) = forallLens (MkCheck te pe hs tbls) (rowCount te) (rowCount pe)

-- | A passed check covers every token list of length at most the number of position rows.
checkSound ::
    foreach (te :: List (List Q)) ->
    foreach (pe :: List (List Q)) ->
    foreach (hs :: List Head) ->
    foreach (tbls :: List Table) ->
    foreach (ts :: List Nat) ->
    LE (size ts) (rowCount pe) ->
    checkLens (MkCheck te pe hs tbls) :~: True ->
    exactAll hs tbls (embedFrom te pe Zero ts) :~: True
checkSound te pe hs tbls ts q eq =
    trans
        (exactAllCong hs tbls (embedClamp te pe Zero ts))
        ( forallSeqsSound
            (MkCheck te pe hs tbls)
            (rowCount te)
            ts
            []
            (forallLensSound (MkCheck te pe hs tbls) (rowCount te) ts (rowCount pe) q eq)
        )
