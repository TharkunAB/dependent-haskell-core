{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Agreement of a model with a term of the basis, by a finite check over
all token lists of bounded length and bounded tokens, and the theorem that
joins the check to the exact decompile.

See Note [Agreement by decision].
-}
module Data.Transformer.Agree.Dependent (
    -- * The check
    Spec (..),
    oneHotFrom (..),
    rowsAgree (..),
    agreeOn (..),
    agreeBos (..),
    forallToks (..),
    forallToksK (..),
    agreeLens (..),
    Below (..),

    -- * Theorems
    agreeLensSound (..),
    linkSound (..),
) where

import Data.List.Dependent (size (..), (++) (..))
import Data.List.Dependent.Properties (appendNilR)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Transformer.Attention.Dependent
import Data.Transformer.Classes.Dependent
import Data.Transformer.Decompile.Dependent
import Data.Transformer.Forward.Dependent
import Data.Transformer.Number.Dependent
import Data.Transformer.Rasp.Dependent
import Data.Type.Equality.Dependent (sym, trans, (:~:) (Refl))
import GHC.List (List)
import Prelude (Bool (..), Either (..))

{- Note [Agreement by decision]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
T2c links a model to a term of the basis without a theory of the order of
the rationals. A 'Spec' is a model and a term. 'agreeOn' says that each
output row of the model, on a token list, equals the one-hot vector of the
value of the term, coordinate by coordinate, as 'eqQ' decides it by
computation. 'agreeLens' runs 'agreeOn' on all token lists of every length
up to a bound, over the classes @0 .. v@ of tokens. 'agreeLensSound' says
that a passed check covers every token list of that length with all tokens
at most @v@. The proof is structural, as for 'checkSound'.

The premise "all tokens at most @v@" is the domain of the model, not a
weakness of the proof. A token that is not in the vocabulary has the zero
embedding, and the term gives a value that is not a token.

'linkSound' joins the check to 'exactCheckSound': the decompiled term, not
only the model, agrees with the term of the basis.

An example states the checks only for top-level constants. A signature
that mentions the model of a constant with a symbolic token list hangs the
type checker. See Note [Check data as a constant] in
"Data.Transformer.Decompile.Dependent".
-}

-- | A model and a term of the basis that it should agree with.
data Spec = MkSpec Model SOp

-- | The one-hot vector of a value. The arguments are the first index, the length, and the value.
oneHotFrom :: Nat -> Nat -> Q -> List Q
oneHotFrom _ Zero _ = []
oneHotFrom j (Succ n) d = oneHotCoord (eqQ d (fromNatQ j)) : oneHotFrom (Succ j) n d

-- | One coordinate: 1 if the test holds, and 0 otherwise.
oneHotCoord :: Bool -> Q
oneHotCoord True = fromNatQ (Succ Zero)
oneHotCoord False = zeroQ

-- | Each row of the first list is the one-hot vector of the value at its position.
rowsAgree :: List (List Q) -> List Q -> Bool
rowsAgree [] [] = True
rowsAgree [] (_ : _) = False
rowsAgree (_ : _) [] = False
rowsAgree (r : rs) (d : ds) = andB (eqQs r (oneHotFrom Zero (size r) d)) (rowsAgree rs ds)

-- | The rows of the model on a token list agree with the values of the term.
agreeOn :: Spec -> List Nat -> Bool
agreeOn (MkSpec m u) ts = rowsAgree (logits m ts) (den u ts)

-- | The same on the list that starts with the BOS token 0 and goes on with the given tokens.
agreeBos :: Spec -> List Nat -> Bool
agreeBos s ts = agreeOn s (Zero : ts)

{- | The check on every extension of a prefix by @n@ tokens. The next token
runs over the classes @0 .. k@, the later ones over @0 .. v@. The recursion
is lexicographic in @n@ and @k@ (see 'forallSeqsK' in
"Data.Transformer.Classes.Dependent").
-}
forallToksK :: Spec -> Nat -> Nat -> List Nat -> Nat -> Bool
forallToksK s _ Zero acc _ = agreeBos s acc
forallToksK s v (Succ n) acc Zero = forallToksK s v n (snoc acc Zero) v
forallToksK s v (Succ n) acc (Succ k) =
    andB (forallToksK s v n (snoc acc (Succ k)) v) (forallToksK s v (Succ n) acc k)

-- | The check on every extension of a prefix by @n@ tokens over the classes @0 .. v@.
forallToks :: Spec -> Nat -> Nat -> List Nat -> Bool
forallToks s v n acc = forallToksK s v n acc v

-- | The check for every length @p, p - 1, .., 0@.
agreeLens :: Spec -> Nat -> Nat -> Bool
agreeLens s v Zero = forallToks s v Zero []
agreeLens s v (Succ p) = andB (forallToks s v (Succ p) []) (agreeLens s v p)

-- | All tokens of a list are at most @v@.
data Below (v :: Nat) (ts :: List Nat) where
    BelowNil :: forall {v :: Nat}. Below v []
    BelowCons :: forall {v :: Nat} {t :: Nat} {ts :: List Nat}. LE t v -> Below v ts -> Below v (t : ts)

-- | The check respects equal token lists.
agreeOnCong :: foreach (s :: Spec) -> forall {a :: List Nat} {b :: List Nat}. a :~: b -> agreeBos s a :~: agreeBos s b
agreeOnCong _ Refl = Refl

-- | The sequence check respects equal lengths.
forallToksCong ::
    foreach (s :: Spec) ->
    foreach (v :: Nat) ->
    foreach (acc :: List Nat) ->
    forall {m :: Nat} {n :: Nat}.
    m :~: n ->
    forallToks s v m acc :~: forallToks s v n acc
forallToksCong _ _ _ Refl = Refl

-- | A passed 'forallToksK' covers each class @m <= k@ as the next token.
forallToksLeSound ::
    foreach (s :: Spec) ->
    foreach (v :: Nat) ->
    foreach (n :: Nat) ->
    foreach (acc :: List Nat) ->
    foreach (k :: Nat) ->
    foreach (m :: Nat) ->
    LE m k ->
    forallToksK s v (Succ n) acc k :~: True ->
    forallToks s v n (snoc acc m) :~: True
forallToksLeSound _ _ _ _ Zero Zero LEZero eq = eq
forallToksLeSound s v n acc (Succ k) Zero LEZero eq =
    forallToksLeSound s v n acc k Zero LEZero (andBR (forallToksK s v n (snoc acc (Succ k)) v) (forallToksK s v (Succ n) acc k) eq)
forallToksLeSound s v n acc (Succ k) (Succ m) (LESucc q) eq = case leStrict m k q of
    Left Refl -> andBL (forallToksK s v n (snoc acc (Succ m)) v) (forallToksK s v (Succ n) acc m) eq
    Right r -> forallToksLeSound s v n acc k (Succ m) r (andBR (forallToksK s v n (snoc acc (Succ k)) v) (forallToksK s v (Succ n) acc k) eq)

-- | A passed check of the sequences of length @size ts@ covers the lists with all tokens at most @v@.
forallToksSound ::
    foreach (s :: Spec) ->
    foreach (v :: Nat) ->
    foreach (ts :: List Nat) ->
    foreach (acc :: List Nat) ->
    Below v ts ->
    forallToks s v (size ts) acc :~: True ->
    agreeBos s (acc ++ ts) :~: True
forallToksSound s _ [] acc BelowNil eq = trans (agreeOnCong s (appendNilR acc)) eq
forallToksSound s v (t : ts) acc (BelowCons q b) eq =
    trans
        (agreeOnCong s (sym (snocApp acc t ts)))
        (forallToksSound s v ts (snoc acc t) b (forallToksLeSound s v (size ts) acc v t q eq))

-- | A passed 'agreeLens' covers each length @size ts <= p@.
forallLensToksSound ::
    foreach (s :: Spec) ->
    foreach (v :: Nat) ->
    foreach (ts :: List Nat) ->
    foreach (p :: Nat) ->
    LE (size ts) p ->
    agreeLens s v p :~: True ->
    forallToks s v (size ts) [] :~: True
forallLensToksSound _ _ [] Zero LEZero eq = eq
forallLensToksSound _ _ (_ : _) Zero q _ = case q of {}
forallLensToksSound s v ts (Succ p) q eq = case leSuccCases (size ts) p q of
    Left e -> trans (forallToksCong s v [] e) (andBL (forallToks s v (Succ p) []) (agreeLens s v p) eq)
    Right r -> forallLensToksSound s v ts p r (andBR (forallToks s v (Succ p) []) (agreeLens s v p) eq)

-- | A passed check covers every token list of length at most @p@ with all tokens at most @v@.
agreeLensSound ::
    foreach (s :: Spec) ->
    foreach (v :: Nat) ->
    foreach (p :: Nat) ->
    foreach (ts :: List Nat) ->
    Below v ts ->
    LE (size ts) p ->
    agreeLens s v p :~: True ->
    agreeBos s ts :~: True
agreeLensSound s v p ts b q eq = forallToksSound s v ts [] b (forallLensToksSound s v ts p q eq)

-- | The rows agree on equal rows.
rowsAgreeCong ::
    foreach (d :: List Q) ->
    forall {a :: List (List Q)} {b :: List (List Q)}.
    a :~: b ->
    rowsAgree a d :~: rowsAgree b d
rowsAgreeCong _ Refl = Refl

{- | The decompiled term of a check agrees with the term of the basis, on
every token list that starts with the BOS token 0, fits in the position
rows, and has all other tokens at most @v@. The premises are @checkLens c@,
the check 'agreeLens' on the model of @c@, and @checkRows c = p + 1@.
-}
linkSound ::
    foreach (c :: Check) ->
    foreach (ro :: List (List Q)) ->
    foreach (u :: SOp) ->
    foreach (v :: Nat) ->
    foreach (p :: Nat) ->
    foreach (ts :: List Nat) ->
    Below v ts ->
    LE (size ts) p ->
    checkRows c :~: Succ p ->
    checkLens c :~: True ->
    agreeLens (MkSpec (modelOf c ro) u) v p :~: True ->
    rowsAgree (denV (exactTermC c ro) (Zero : ts)) (den u (Zero : ts)) :~: True
linkSound c ro u v p ts b q Refl ok ag =
    trans
        (sym (rowsAgreeCong (den u (Zero : ts)) (exactCheckSound c ro (Zero : ts) (LESucc q) ok)))
        (agreeLensSound (MkSpec (modelOf c ro) u) v p ts b q ag)
