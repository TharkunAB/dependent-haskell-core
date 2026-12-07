{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and source-table functions for John Tromp's Binary
Lambda Calculus (BLC), 25-bit fixed-point lowering ('elimYLam'), and
semantics-preserving lambda optimization ('optLam', 'hoistDup').

Kept in a dedicated plain-ADT module so every encoder, decoder, bit-length
measure, and optimization pass exports compiled source tables before
"DHCore.Dep.Comb.BLC" uses them in types.
-}
module DHCore.Dep.Comb.BLCSyntax (
    -- * BLC prefix bit-encoding and decoding (Tromp 2006/2008)
    encodeVarAcc (..),
    encodeBLCAcc (..),
    encodeBLC (..),
    blcBitLen (..),
    decodeBLCVar (..),
    decodeBLCLam (..),
    decodeBLCApp2 (..),
    decodeBLCApp (..),
    decodeBLCAt (..),
    decodeBLCFinish (..),
    decodeBLC (..),

    -- * 25-bit Tromp fixed-point combinator and LY elimination
    yTromp (..),
    elimYLam (..),

    -- * Semantics-preserving BLC optimization (dead/linear contraction + duplicate hoisting)
    eqLTerm (..),
    boolToNat (..),
    countFreeL (..),
    optApp (..),
    optLamApp (..),
    optLam (..),
    optLamIter (..),
    hoistDupApp (..),
    hoistDupCheck (..),
    hoistDupApp1 (..),
    hoistDup (..),

    -- * End-to-end BLC compilers from Dependent Core
    compileBLC (..),
    compileBLCOpt (..),
) where

import DHCore.Dep.Comb.Lambda (LTerm (..), rtermToLam (..), shiftL (..), substL (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Hilbert.BetaSyntax (Bit (..), lenBits (..))
import DHCore.Dep.Hilbert.Syntax (andBool (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr)
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Tromp Binary Lambda Calculus and 25-bit Y_Tromp]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following John Tromp ("Binary Lambda Calculus and Combinatory Logic", 2006;
extended 2008, DOI: 10.1142/9789812770837_0014), closed de Bruijn lambda terms
encode prefix-freely into bit strings by:

  * @LLam b@     -> @00 ++ encode b@
  * @LApp f a@   -> @01 ++ encode f ++ encode a@
  * @LVar n@     -> @1^(n+1) ++ 0@

'elimYLam' eliminates the MicroHs fixpoint constant 'LY' using Tromp's 25-bit
fixed-point combinator:

  @Y_Tromp = \f. (\x. x x) (\x. f (x x))@
           @= 00 01 00011010 0001110011010@  (25 bits)

which satisfies exact beta-joinability @Y_Tromp f ->^3 f (w w) <-^2 f (Y_Tromp f)@
('elimYLamStepJoin' in "DHCore.Dep.Comb.BLC").

'optLam' contracts every dead redex (@countFreeL Zero b == Zero@) and every
single-use linear redex (@countFreeL Zero b == Succ Zero@) inside the lambda
term, shrinking BLC bit-size while preserving exact beta-reduction
('optLamSound'). 'hoistDup' additionally hoists identical adjacent arguments
@LApp (LApp e x) x@ into @(\h. e' h h) x@ when @x@ is non-trivial, preserving
exact backward beta-reduction ('hoistDupSound').
-}

-- | Append @1^(n+1) 0@ for de Bruijn index @n@ onto an accumulator bit list.
encodeVarAcc :: Nat -> List Bit -> List Bit
encodeVarAcc Zero acc = B1 : B0 : acc
encodeVarAcc (Succ n) acc = B1 : encodeVarAcc n acc

-- | Prefix-free BLC encoding of a pure 'LTerm' onto an accumulator bit list.
encodeBLCAcc :: LTerm -> List Bit -> List Bit
encodeBLCAcc (LVar n) acc = encodeVarAcc n acc
encodeBLCAcc (LLam b) acc = B0 : B0 : encodeBLCAcc b acc
encodeBLCAcc (LApp f a) acc = B0 : B1 : encodeBLCAcc f (encodeBLCAcc a acc)
encodeBLCAcc LY acc = B0 : B0 : B1 : B0 : acc
encodeBLCAcc (LProbe _) acc = B0 : B0 : B1 : B0 : acc

-- | Encode a pure 'LTerm' to its Tromp BLC bit list.
encodeBLC :: LTerm -> List Bit
encodeBLC t = encodeBLCAcc t []

-- | Exact BLC bit length of a pure 'LTerm'.
blcBitLen :: LTerm -> Nat
blcBitLen (LVar n) = Succ (Succ n)
blcBitLen (LLam b) = Succ (Succ (blcBitLen b))
blcBitLen (LApp f a) = Succ (Succ (plus (blcBitLen f) (blcBitLen a)))
blcBitLen LY = Succ (Succ (Succ (Succ Zero)))
blcBitLen (LProbe _) = Succ (Succ (Succ (Succ Zero)))

-- | Decode the unary de Bruijn index @1^k 0@ after consuming the leading @1@.
decodeBLCVar :: Nat -> List Bit -> Maybe (Tuple2 LTerm (List Bit))
decodeBLCVar _ [] = Nothing
decodeBLCVar n (B0 : bs) = Just (LVar n, bs)
decodeBLCVar n (B1 : bs) = decodeBLCVar (Succ n) bs

-- | Wrap a decoded lambda body in 'LLam'.
decodeBLCLam :: Maybe (Tuple2 LTerm (List Bit)) -> Maybe (Tuple2 LTerm (List Bit))
decodeBLCLam Nothing = Nothing
decodeBLCLam (Just (b, rest)) = Just (LLam b, rest)

-- | Combine a decoded function and argument into 'LApp'.
decodeBLCApp2 :: LTerm -> Maybe (Tuple2 LTerm (List Bit)) -> Maybe (Tuple2 LTerm (List Bit))
decodeBLCApp2 _ Nothing = Nothing
decodeBLCApp2 f (Just (a, rest)) = Just (LApp f a, rest)

-- | Continue decoding an application after decoding its function subterm.
decodeBLCApp :: Nat -> Maybe (Tuple2 LTerm (List Bit)) -> Maybe (Tuple2 LTerm (List Bit))
decodeBLCApp _ Nothing = Nothing
decodeBLCApp k (Just (f, rest)) = decodeBLCApp2 f (decodeBLCAt k rest)

-- | Fuel-bounded prefix decoder for Tromp BLC bit streams (decreases strictly on @fuel@).
decodeBLCAt :: Nat -> List Bit -> Maybe (Tuple2 LTerm (List Bit))
decodeBLCAt Zero _ = Nothing
decodeBLCAt (Succ _) [] = Nothing
decodeBLCAt (Succ _) (B1 : bs) = decodeBLCVar Zero bs
decodeBLCAt (Succ _) (B0 : []) = Nothing
decodeBLCAt (Succ k) (B0 : B0 : bs) = decodeBLCLam (decodeBLCAt k bs)
decodeBLCAt (Succ k) (B0 : B1 : bs) = decodeBLCApp k (decodeBLCAt k bs)

-- | Accept a decoded 'LTerm' only when the entire bit stream is consumed.
decodeBLCFinish :: Maybe (Tuple2 LTerm (List Bit)) -> Maybe LTerm
decodeBLCFinish Nothing = Nothing
decodeBLCFinish (Just (t, [])) = Just t
decodeBLCFinish (Just (_, _ : _)) = Nothing

-- | Decode a complete Tromp BLC bit stream into an 'LTerm'.
decodeBLC :: List Bit -> Maybe LTerm
decodeBLC bs = decodeBLCFinish (decodeBLCAt (lenBits bs) bs)

-- | Tromp's 25-bit fixed-point combinator @\f. (\x. x x) (\x. f (x x))@.
yTromp :: LTerm
yTromp =
    LLam
        ( LApp
            (LLam (LApp (LVar Zero) (LVar Zero)))
            (LLam (LApp (LVar (Succ Zero)) (LApp (LVar Zero) (LVar Zero))))
        )

-- | Replace every 'LY' constant with Tromp's 25-bit fixed-point combinator (inlined for SourceTable).
elimYLam :: LTerm -> LTerm
elimYLam (LVar x) = LVar x
elimYLam (LLam b) = LLam (elimYLam b)
elimYLam (LApp f a) = LApp (elimYLam f) (elimYLam a)
elimYLam LY =
    LLam
        ( LApp
            (LLam (LApp (LVar Zero) (LVar Zero)))
            (LLam (LApp (LVar (Succ Zero)) (LApp (LVar Zero) (LVar Zero))))
        )
elimYLam (LProbe k) = LProbe k

-- | Structural boolean equality on 'LTerm'.
eqLTerm :: LTerm -> LTerm -> Bool
eqLTerm (LVar x) (LVar y) = eqNat x y
eqLTerm (LLam b1) (LLam b2) = eqLTerm b1 b2
eqLTerm (LApp f1 a1) (LApp f2 a2) = andBool (eqLTerm f1 f2) (eqLTerm a1 a2)
eqLTerm LY LY = True
eqLTerm (LProbe k1) (LProbe k2) = eqNat k1 k2
eqLTerm (LVar _) (LLam _) = False
eqLTerm (LVar _) (LApp _ _) = False
eqLTerm (LVar _) LY = False
eqLTerm (LVar _) (LProbe _) = False
eqLTerm (LLam _) (LVar _) = False
eqLTerm (LLam _) (LApp _ _) = False
eqLTerm (LLam _) LY = False
eqLTerm (LLam _) (LProbe _) = False
eqLTerm (LApp _ _) (LVar _) = False
eqLTerm (LApp _ _) (LLam _) = False
eqLTerm (LApp _ _) LY = False
eqLTerm (LApp _ _) (LProbe _) = False
eqLTerm LY (LVar _) = False
eqLTerm LY (LLam _) = False
eqLTerm LY (LApp _ _) = False
eqLTerm LY (LProbe _) = False
eqLTerm (LProbe _) (LVar _) = False
eqLTerm (LProbe _) (LLam _) = False
eqLTerm (LProbe _) (LApp _ _) = False
eqLTerm (LProbe _) LY = False

-- | Map 'True' to @1@ and 'False' to @0@.
boolToNat :: Bool -> Nat
boolToNat True = Succ Zero
boolToNat False = Zero

-- | Count occurrences of free de Bruijn variable @c@ in an 'LTerm'.
countFreeL :: Nat -> LTerm -> Nat
countFreeL c (LVar x) = boolToNat (eqNat c x)
countFreeL c (LLam b) = countFreeL (Succ c) b
countFreeL c (LApp f a) = plus (countFreeL c f) (countFreeL c a)
countFreeL _ LY = Zero
countFreeL _ (LProbe _) = Zero

-- | Contract dead (@0@ uses) or linear (@1@ use) beta-redexes without duplicating work.
optApp :: LTerm -> LTerm -> Nat -> LTerm
optApp b a Zero = substL Zero a b
optApp b a (Succ Zero) = substL Zero a b
optApp b a (Succ (Succ _)) = LApp (LLam b) a

-- | Apply 'optApp' when the optimized function position is a lambda.
optLamApp :: LTerm -> LTerm -> LTerm
optLamApp (LLam b) a = optApp b a (countFreeL Zero b)
optLamApp (LVar x) a = LApp (LVar x) a
optLamApp (LApp f1 f2) a = LApp (LApp f1 f2) a
optLamApp LY a = LApp LY a
optLamApp (LProbe k) a = LApp (LProbe k) a

-- | One bottom-up pass of dead and linear beta-contraction on 'LTerm'.
optLam :: LTerm -> LTerm
optLam (LVar x) = LVar x
optLam (LLam b) = LLam (optLam b)
optLam (LApp f a) = optLamApp (optLam f) (optLam a)
optLam LY = LY
optLam (LProbe k) = LProbe k

-- | Iterate 'optLam' @k@ times to collapse cascaded dead/linear redexes.
optLamIter :: Nat -> LTerm -> LTerm
optLamIter Zero t = t
optLamIter (Succ k) t = optLamIter k (optLam t)

-- | Hoist identical adjacent compound arguments @(e x) x@ into @(\h. e' h h) x@.
hoistDupApp :: LTerm -> LTerm -> LTerm -> Bool -> LTerm
hoistDupApp e x _ True = LApp (LLam (LApp (LApp (shiftL Zero e) (LVar Zero)) (LVar Zero))) x
hoistDupApp e x y False = LApp (LApp e x) y

-- | Only hoist non-variable duplicate arguments (variables are already 2-3 bits).
hoistDupCheck :: LTerm -> LTerm -> LTerm -> LTerm
hoistDupCheck e (LVar x) y = LApp (LApp e (LVar x)) y
hoistDupCheck e (LLam b) y = hoistDupApp e (LLam b) y (eqLTerm (LLam b) y)
hoistDupCheck e (LApp f a) y = hoistDupApp e (LApp f a) y (eqLTerm (LApp f a) y)
hoistDupCheck e LY y = hoistDupApp e LY y (eqLTerm LY y)
hoistDupCheck e (LProbe k) y = hoistDupApp e (LProbe k) y (eqLTerm (LProbe k) y)

-- | Inspect an optimized application head for duplicate adjacent arguments.
hoistDupApp1 :: LTerm -> LTerm -> LTerm
hoistDupApp1 (LApp e x) y = hoistDupCheck e x y
hoistDupApp1 (LVar v) y = LApp (LVar v) y
hoistDupApp1 (LLam b) y = LApp (LLam b) y
hoistDupApp1 LY y = LApp LY y
hoistDupApp1 (LProbe k) y = LApp (LProbe k) y

-- | Bottom-up pass hoisting identical compound duplicate arguments to shrink BLC bit size.
hoistDup :: LTerm -> LTerm
hoistDup (LVar x) = LVar x
hoistDup (LLam b) = LLam (hoistDup b)
hoistDup (LApp f a) = hoistDupApp1 (hoistDup f) (hoistDup a)
hoistDup LY = LY
hoistDup (LProbe k) = LProbe k

-- | End-to-end verified Tromp BLC compiler from Dependent Core 'Expr' (unoptimized).
compileBLC :: Sig -> Expr -> List Bit
compileBLC sig e = encodeBLC (elimYLam (rtermToLam sig (eraseTerm e)))

-- | End-to-end verified Tromp BLC compiler with dead/linear contraction and duplicate hoisting.
compileBLCOpt :: Sig -> Expr -> List Bit
compileBLCOpt sig e =
    encodeBLC (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam (rtermToLam sig (eraseTerm e)))))
