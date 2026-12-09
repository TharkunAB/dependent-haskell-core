{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | A small RASP-like basis of sequence operations, and its denotation
on the rationals.

See Note [Aggregate, BOS and exact match].
-}
module Data.Transformer.Rasp.Dependent (
    -- * Syntax
    Pred (..),
    Fn1 (..),
    Fn2 (..),
    SOp (..),

    -- * Denotation
    den (..),
) where

import Data.Nat.Dependent (Nat (..))
import Data.Transformer.Number.Dependent (
    Q (..),
    Z (..),
    addQ (..),
    eqQ (..),
    fromNatQ (..),
    leQ (..),
    mulQ (..),
    zeroQ (..),
 )
import GHC.List (List)
import Prelude (Bool (..))

{- Note [Aggregate, BOS and exact match]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The basis has two sorts: sequence operations ('SOp') and the predicates
('Pred') of selectors. A selector is built into 'Aggregate'. Every value
is a rational. A boolean is 0 or 1. A basis typed by the sort of the
elements is deferred to T3.

The denotation is causal, like the forward pass. At position @i@, an
@Aggregate p keys queries values def@ looks at the positions @j <= i@. It
selects the positions where @p (key_j) (query_i)@ holds. The result is the
mean of the values at the selected positions. If no position is selected,
the result is @def_i@.

The default is the value that the BOS position supplies. A model realizes
"no match" by attending to the BOS position: when no key matches, the
query attends there, and the BOS position holds the default. The model
agrees with the denotation only under two conditions:

  * The set of positions of maximal score equals the selected set. This
    is exact match. T2 (decompile) proves it per head.
  * The BOS position supplies the default. T2 checks it per selector.

In the previous-token example (Data.Transformer.Example.Dependent) the
query at position 0 selects nothing, and the causal prefix is only the BOS
position. Both give token 0. This agreement depends on the convention.

Every function here recurses structurally, with clauses and no @case@ on
the result of a call. The compiler leaves such a @case@ stuck on a
computed argument when the function is imported
(repros/CaseOnOrderingComputedArg).
-}

-- | A selector predicate on a key and a query.
data Pred = PEq | PLt | PLe | PKeyPlus Nat

-- | A function of one argument, applied to each element.
data Fn1 = FConst Nat | FAdd Nat | FEq Nat | FNot

-- | A function of two arguments, applied to each pair of elements.
data Fn2 = FPlus | FEqual | FMin

-- | A sequence operation. 'Aggregate' takes the predicate, keys, queries, values and the default.
data SOp
    = Tokens
    | Indices
    | MapS Fn1 SOp
    | ZipS Fn2 SOp SOp
    | Aggregate Pred SOp SOp SOp SOp

-- | The negation of a boolean.
notB :: Bool -> Bool
notB True = False
notB False = True

-- | The rational 1 for 'True' and 0 for 'False'.
boolQ :: Bool -> Q
boolQ True = fromNatQ (Succ Zero)
boolQ False = zeroQ

-- | The strict order on rationals.
ltQ :: Q -> Q -> Bool
ltQ x y = notB (leQ y x)

-- | The smaller of two rationals, chosen by a test.
pickMin :: Bool -> Q -> Q -> Q
pickMin True x _ = x
pickMin False _ y = y

-- | Test a selector predicate on a key and a query.
holds :: Pred -> Q -> Q -> Bool
holds PEq k q = eqQ k q
holds PLt k q = ltQ k q
holds PLe k q = leQ k q
holds (PKeyPlus c) k q = eqQ (addQ k (fromNatQ c)) q

-- | Apply a function of one argument.
appFn1 :: Fn1 -> Q -> Q
appFn1 (FConst n) _ = fromNatQ n
appFn1 (FAdd n) x = addQ x (fromNatQ n)
appFn1 (FEq n) x = boolQ (eqQ x (fromNatQ n))
appFn1 FNot x = boolQ (eqQ x zeroQ)

-- | Apply a function of two arguments.
appFn2 :: Fn2 -> Q -> Q -> Q
appFn2 FPlus x y = addQ x y
appFn2 FEqual x y = boolQ (eqQ x y)
appFn2 FMin x y = pickMin (leQ x y) x y

-- | Apply a function of one argument to each element.
mapFn1 :: Fn1 -> List Q -> List Q
mapFn1 _ [] = []
mapFn1 f (x : xs) = appFn1 f x : mapFn1 f xs

-- | Apply a function of two arguments to each pair. The extra elements of the longer list are ignored.
zipFn2 :: Fn2 -> List Q -> List Q -> List Q
zipFn2 _ [] _ = []
zipFn2 _ (_ : _) [] = []
zipFn2 f (x : xs) (y : ys) = appFn2 f x y : zipFn2 f xs ys

-- | The rationals of the tokens.
tokensQ :: List Nat -> List Q
tokensQ [] = []
tokensQ (t : ts) = fromNatQ t : tokensQ ts

-- | The positions of a list, counting from the given index.
indicesFrom :: Nat -> List Nat -> List Q
indicesFrom _ [] = []
indicesFrom i (_ : xs) = fromNatQ i : indicesFrom (Succ i) xs

-- | The sum of the selected values and the count of them minus one, or nothing selected.
data Sel = NoSel | MkSel Q Nat

-- | Add a value to the selection when the test holds.
stepSel :: Bool -> Sel -> Q -> Sel
stepSel False s _ = s
stepSel True NoSel v = MkSel v Zero
stepSel True (MkSel t c) v = MkSel (addQ t v) (Succ c)

-- | Select among the first @n@ positions: keys and values in step.
selectUpTo :: Pred -> Q -> Nat -> List Q -> List Q -> Sel -> Sel
selectUpTo _ _ Zero _ _ acc = acc
selectUpTo _ _ (Succ _) [] _ acc = acc
selectUpTo _ _ (Succ _) (_ : _) [] acc = acc
selectUpTo p q (Succ n) (k : ks) (v : vs) acc = selectUpTo p q n ks vs (stepSel (holds p k q) acc v)

-- | The mean of the selected values, or the default when nothing is selected.
finishSel :: Q -> Sel -> Q
finishSel d NoSel = d
finishSel _ (MkSel t c) = mulQ t (MkQ (MkZ (Succ Zero) Zero) c)

-- | The aggregate at each query position. The last argument is the index of the first query.
aggFrom :: Pred -> List Q -> List Q -> List Q -> List Q -> Nat -> List Q
aggFrom _ _ [] _ _ _ = []
aggFrom _ _ (_ : _) _ [] _ = []
aggFrom p ks (q : qs) vs (d : ds) i =
    finishSel d (selectUpTo p q (Succ i) ks vs NoSel) : aggFrom p ks qs vs ds (Succ i)

-- | The denotation of a sequence operation on a list of tokens.
den :: SOp -> List Nat -> List Q
den Tokens ts = tokensQ ts
den Indices ts = indicesFrom Zero ts
den (MapS f s) ts = mapFn1 f (den s ts)
den (ZipS f a b) ts = zipFn2 f (den a ts) (den b ts)
den (Aggregate p ks qs vs d) ts = aggFrom p (den ks ts) (den qs ts) (den vs ts) (den d ts) Zero
