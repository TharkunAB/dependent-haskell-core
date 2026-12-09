{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# OPTIONS_GHC -freduction-depth=30000 #-}

{- | A hand-built one-layer transformer for "previous token", its term in
the basis, and checks by reduction that the forward pass equals the
denotation.

See Note [Previous token by hand].
-}
module Data.Transformer.Example.Dependent (
    prevTokenModel (..),
    lagTokens (..),
    prevTokenTerm (..),
    prevForward1,
    prevForward2,
    prevForward3,
    prevDenote1,
    prevDenote2,
    prevDenote3,
    prevTable (..),
    prevCheck,
    prevRows,
    prevExact,
    prevSpec,
    prevAgree,
) where

import Data.Nat.Dependent (
    Nat (..),
 )
import Data.Transformer.Agree.Dependent
import Data.Transformer.Attention.Dependent
import Data.Transformer.Classes.Dependent
import Data.Transformer.Decompile.Dependent
import Data.Transformer.Forward.Dependent
import Data.Transformer.Number.Dependent
import Data.Transformer.Rasp.Dependent

import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import Prelude (Bool (..))

{- Note [Previous token by hand]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The task: each position copies the token at the position before it. The
input starts with the BOS token 0. The vocabulary is {0, 1, 2}, and an
input has at most 4 positions.

The residual stream has 10 dimensions, in three blocks:

  * 0 to 2: one-hot token (embedding of the token),
  * 3 to 6: one-hot position (embedding of the position),
  * 7 to 9: one-hot output (written by the head).

The model has one layer with one head and an empty ReLU block.

  * @Wq@ shifts the position block: row @r@ reads position @r + 1@. So the
    query at position @i@ is the one-hot of @i - 1@.
  * @Wk@ is the identity on the position block. So the key at position @j@
    is the one-hot of @j@.
  * The score @q_i . k_j@ is 1 if @j = i - 1@ and 0 otherwise. For @i > 0@
    the unique maximum is at @i - 1@. At @i = 0@ the query is the zero
    vector. The causal prefix is only the BOS position, so the head
    attends there.
  * @Wv@ reads the token block. @Wo@ writes the mean into the output block.
  * The read-out reads the output block.

The term in the basis is
@lagTokens 1@, that is
@Aggregate (PKeyPlus 1) Indices Indices Tokens (MapS (FConst 0) Tokens)@. The
position 0 selects nothing, and the default 0 is the token of the BOS
position. See Note [Aggregate, BOS and exact match] in
Data.Transformer.Rasp.Dependent for the conditions of the agreement.

The checks use two facts about the closed evaluator of the compiler:

  * It needs the called functions in scope. So this module imports the
    modules of the library without import lists.
  * The forward pass takes many steps. So the module raises
    @-freduction-depth@.

A check does not use @round@ or division. The forward pass is compared with
the literal output tokens, and the denotation is compared with the same
literal output in the rationals, by 'eqQs'. So the forward pass equals the
denotation on each input.
-}

-- | The zero vector of a given length.
zeroVec :: Nat -> List Q
zeroVec Zero = []
zeroVec (Succ n) = MkQ (MkZ Zero Zero) Zero : zeroVec n

-- | The unit vector of a given length with 1 at a given index.
unitVec :: Nat -> Nat -> List Q
unitVec Zero _ = []
unitVec (Succ n) Zero = MkQ (MkZ (Succ Zero) Zero) Zero : zeroVec n
unitVec (Succ n) (Succ k) = MkQ (MkZ Zero Zero) Zero : unitVec n k

-- | Append two vectors.
appendQ :: List Q -> List Q -> List Q
appendQ [] ys = ys
appendQ (x : xs) ys = x : appendQ xs ys

-- | A row of the three blocks: tokens (3), positions (4) and outputs (3).
row :: List Q -> List Q -> List Q -> List Q
row a b c = appendQ a (appendQ b c)

-- | The block sizes.
n3 :: Nat
n3 = Succ (Succ (Succ Zero))

-- | The size of the position block.
n4 :: Nat
n4 = Succ n3

-- | A row that is zero in all three blocks.
zeroRow :: List Q
zeroRow = row (zeroVec n3) (zeroVec n4) (zeroVec n3)

-- | A row with a unit vector in the token block.
tokRow :: Nat -> List Q
tokRow t = row (unitVec n3 t) (zeroVec n4) (zeroVec n3)

-- | A row with a unit vector in the position block.
posRow :: Nat -> List Q
posRow p = row (zeroVec n3) (unitVec n4 p) (zeroVec n3)

-- | A row with a unit vector in the output block.
outRow :: Nat -> List Q
outRow t = row (zeroVec n3) (zeroVec n4) (unitVec n3 t)

-- | The model: one layer, one head, an empty ReLU block.
prevTokenModel :: Model
prevTokenModel = modelOf prevCheck prevRo

-- | The token embedding of the previous-token model.
prevTe :: List (List Q)
prevTe = [tokRow Zero, tokRow (Succ Zero), tokRow (Succ (Succ Zero))]

-- | The position embedding of the previous-token model.
prevPe :: List (List Q)
prevPe = [posRow Zero, posRow (Succ Zero), posRow (Succ (Succ Zero)), posRow n3]

-- | The read-out of the previous-token model.
prevRo :: List (List Q)
prevRo = [outRow Zero, outRow (Succ Zero), outRow (Succ (Succ Zero))]

-- | The query matrix of the previous-token model.
prevWq :: List (List Q)
prevWq = [posRow (Succ Zero), posRow (Succ (Succ Zero)), posRow n3, zeroRow]

-- | The key matrix of the previous-token model.
prevWk :: List (List Q)
prevWk = [posRow Zero, posRow (Succ Zero), posRow (Succ (Succ Zero)), posRow n3]

-- | The value matrix of the previous-token model.
prevWv :: List (List Q)
prevWv = [tokRow Zero, tokRow (Succ Zero), tokRow (Succ (Succ Zero))]

-- | The output matrix of the previous-token model.
prevWo :: List (List Q)
prevWo =
    [ zeroVec n3
    , zeroVec n3
    , zeroVec n3
    , zeroVec n3
    , zeroVec n3
    , zeroVec n3
    , zeroVec n3
    , unitVec n3 Zero
    , unitVec n3 (Succ Zero)
    , unitVec n3 (Succ (Succ Zero))
    ]

-- | The token @c@ positions before, or the default 0 if there is none.
lagTokens :: Nat -> SOp
lagTokens c = Aggregate (PKeyPlus c) Indices Indices Tokens (MapS (FConst Zero) Tokens)

{- | The term in the basis: the token at the position before. It calls
'lagTokens'. A top-level constant made only of constructors does not
reduce in a type of this compiler (see TopLevelConstantTypeMismatch in
repros).
-}
prevTokenTerm :: SOp
prevTokenTerm = lagTokens (Succ Zero)

-- | The forward pass on the input 0 1 2 1 predicts 0 0 1 2.
prevForward1 :: predict prevTokenModel [Zero, Succ Zero, Succ (Succ Zero), Succ Zero] :~: [Zero, Zero, Succ Zero, Succ (Succ Zero)]
prevForward1 = Refl

-- | The forward pass on the input 0 2 2 2 predicts 0 0 2 2.
prevForward2 :: predict prevTokenModel [Zero, Succ (Succ Zero), Succ (Succ Zero), Succ (Succ Zero)] :~: [Zero, Zero, Succ (Succ Zero), Succ (Succ Zero)]
prevForward2 = Refl

-- | The forward pass on the input 0 1 1 2 predicts 0 0 1 1.
prevForward3 :: predict prevTokenModel [Zero, Succ Zero, Succ Zero, Succ (Succ Zero)] :~: [Zero, Zero, Succ Zero, Succ Zero]
prevForward3 = Refl

-- | The denotation of the term on the input 0 1 2 1 is 0 0 1 2.
prevDenote1 :: eqQs (den prevTokenTerm [Zero, Succ Zero, Succ (Succ Zero), Succ Zero]) [MkQ (MkZ Zero Zero) Zero, MkQ (MkZ Zero Zero) Zero, MkQ (MkZ (Succ Zero) Zero) Zero, MkQ (MkZ (Succ (Succ Zero)) Zero) Zero] :~: True
prevDenote1 = Refl

-- | The denotation of the term on the input 0 2 2 2 is 0 0 2 2.
prevDenote2 :: eqQs (den prevTokenTerm [Zero, Succ (Succ Zero), Succ (Succ Zero), Succ (Succ Zero)]) [MkQ (MkZ Zero Zero) Zero, MkQ (MkZ Zero Zero) Zero, MkQ (MkZ (Succ (Succ Zero)) Zero) Zero, MkQ (MkZ (Succ (Succ Zero)) Zero) Zero] :~: True
prevDenote2 = Refl

-- | The denotation of the term on the input 0 1 1 2 is 0 0 1 1.
prevDenote3 :: eqQs (den prevTokenTerm [Zero, Succ Zero, Succ Zero, Succ (Succ Zero)]) [MkQ (MkZ Zero Zero) Zero, MkQ (MkZ Zero Zero) Zero, MkQ (MkZ (Succ Zero) Zero) Zero, MkQ (MkZ (Succ Zero) Zero) Zero] :~: True
prevDenote3 = Refl

{- | The selector table of the head of 'prevTokenModel'. Row @i@ selects
position @i - 1@, and row 0 selects the BOS position.
-}
prevTable :: Table
prevTable =
    [ [True]
    , [True, False]
    , [False, True, False]
    , [False, False, True, False]
    ]

-- | The check data of the previous-token model. See Note [Check data as a constant].
prevCheck :: Check
prevCheck = MkCheck prevTe prevPe [MkHead prevWq prevWk prevWv prevWo] [prevTable]

-- | The check data has 4 position rows.
prevRows :: checkRows prevCheck :~: n4
prevRows = Refl

{- | The head is exact for the table at every token list of length at most 4
over the classes 0 to 3. This is a check by reduction.
-}
prevExact :: checkLens prevCheck :~: True
prevExact = Refl

{- | The previous-token model and its term of the basis. It is a constant,
so that the evaluator computes it once. See Note [Check data as a constant]
in "Data.Transformer.Decompile.Dependent".
-}
prevSpec :: Spec
prevSpec = MkSpec (modelOf prevCheck prevRo) prevTokenTerm

{- | The output rows of the model are the one-hot vectors of the values of
the term, on all token lists that start with the BOS token 0 and have at most 4 tokens, with the later tokens in 0 to 2.
This is a check by reduction. The theorem 'linkSound' turns it, with
'prevExact', into the agreement of the decompiled term. See Note
[Agreement by decision] in "Data.Transformer.Agree.Dependent".
-}
prevAgree :: agreeLens prevSpec (Succ (Succ Zero)) n3 :~: True
prevAgree = Refl
