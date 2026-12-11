{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LogicalData #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Untyped de Bruijn lambda calculus ('LTerm') with shifting, substitution,
parallel substitution and Scott constructor selectors.

This module has no dependency on a kernel. It is a plain-ADT module, so
every syntax and substitution helper exports its compiled source table
before other modules use it in types.

See Note [Upstreaming to dependent-math] in
"Data.Algebra.Combinatory.Dependent".
-}
module Data.Lambda.Dependent (
    LTerm (..),
    lId (..),
    shiftL (..),
    shiftLList (..),
    shiftLN (..),
    shiftLNList (..),
    substLVar (..),
    substL (..),
    substLList (..),
    lookupTailL (..),
    lookupAtDepthL (..),
    psubstL (..),
    psubstLList (..),
    subNat (..),
    wrapLams (..),
    appList (..),
    revAccL (..),
    revL (..),
    appendL (..),
    scottCon (..),
    probeListL (..),
    appProbesL (..),
) where

import Data.List.Thinning.Dependent (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)

-- | Untyped de Bruijn lambda term with a primitive fixpoint constant and inert observation probes.
data LTerm
    = LVar Nat
    | LLam LTerm
    | LApp LTerm LTerm
    | LY
    | LProbe Nat
    deriving (Eq, Show)

-- | Identity lambda term @\x. x@.
lId :: LTerm
lId = LLam (LVar Zero)

-- | Shift free de Bruijn variables at or above cutoff @c@ by one.
shiftL :: Nat -> LTerm -> LTerm
shiftL c (LVar x) = LVar (shiftVar c x)
shiftL c (LLam b) = LLam (shiftL (Succ c) b)
shiftL c (LApp f a) = LApp (shiftL c f) (shiftL c a)
shiftL _ LY = LY
shiftL _ (LProbe k) = LProbe k

-- | Shift every lambda term in a list at cutoff @c@.
shiftLList :: Nat -> List LTerm -> List LTerm
shiftLList _ [] = []
shiftLList c (t : ts) = shiftL c t : shiftLList c ts

-- | Shift free de Bruijn variables at cutoff @Zero@ by @k@.
shiftLN :: Nat -> LTerm -> LTerm
shiftLN Zero t = t
shiftLN (Succ k) t = shiftL Zero (shiftLN k t)

-- | Shift every lambda term in a list at cutoff @Zero@ by @k@.
shiftLNList :: Nat -> List LTerm -> List LTerm
shiftLNList _ [] = []
shiftLNList k (t : ts) = shiftLN k t : shiftLNList k ts

-- | Variable substitution helper for 'LTerm'.
substLVar :: LTerm -> Maybe Nat -> LTerm
substLVar s Nothing = s
substLVar _ (Just y) = LVar y

-- | Substitute @s@ for de Bruijn variable @c@ in a lambda term.
substL :: Nat -> LTerm -> LTerm -> LTerm
substL c s (LVar x) = substLVar s (thick c x)
substL c s (LLam b) = LLam (substL (Succ c) (shiftL Zero s) b)
substL c s (LApp f a) = LApp (substL c s f) (substL c s a)
substL _ _ LY = LY
substL _ _ (LProbe k) = LProbe k

-- | Substitute @s@ for variable @c@ across a list of lambda terms.
substLList :: Nat -> LTerm -> List LTerm -> List LTerm
substLList _ _ [] = []
substLList c s (t : ts) = substL c s t : substLList c s ts

-- | Look up offset @j@ in @es@ shifted by @orig@ (or free variable @orig + r@ past the end).
lookupTailL :: Nat -> List LTerm -> Nat -> LTerm
lookupTailL orig [] r = LVar (plus orig r)
lookupTailL orig (e : _) Zero = shiftLN orig e
lookupTailL orig (_ : es) (Succ j) = lookupTailL orig es j

-- | Compare @x@ against binder depth @u@ while preserving original variable @origX@ and depth @origU@.
lookupAtDepthL :: Nat -> Nat -> List LTerm -> Nat -> Nat -> LTerm
lookupAtDepthL origU _ es Zero x = lookupTailL origU es x
lookupAtDepthL _ origX _ (Succ _) Zero = LVar origX
lookupAtDepthL origU origX es (Succ u) (Succ x) = lookupAtDepthL origU origX es u x

-- | Parallel substitution of @es@ starting at de Bruijn depth @u@.
psubstL :: Nat -> List LTerm -> LTerm -> LTerm
psubstL u es (LVar x) = lookupAtDepthL u x es u x
psubstL u es (LLam b) = LLam (psubstL (Succ u) es b)
psubstL u es (LApp f a) = LApp (psubstL u es f) (psubstL u es a)
psubstL _ _ LY = LY
psubstL _ _ (LProbe k) = LProbe k

-- | Parallel substitution across a list of lambda terms.
psubstLList :: Nat -> List LTerm -> List LTerm -> List LTerm
psubstLList _ _ [] = []
psubstLList u es (t : ts) = psubstL u es t : psubstLList u es ts

-- | Truncating Peano subtraction @m - k@.
subNat :: Nat -> Nat -> Nat
subNat m Zero = m
subNat Zero (Succ _) = Zero
subNat (Succ m) (Succ k) = subNat m k

-- | Wrap @n@ lambda abstractions around a body.
wrapLams :: Nat -> LTerm -> LTerm
wrapLams Zero body = body
wrapLams (Succ n) body = LLam (wrapLams n body)

-- | Left-associated application of a function to a list of arguments.
appList :: LTerm -> List LTerm -> LTerm
appList f [] = f
appList f (a : as) = appList (LApp f a) as

-- | Accumulating list reversal for 'LTerm'.
revAccL :: List LTerm -> List LTerm -> List LTerm
revAccL [] acc = acc
revAccL (x : xs) acc = revAccL xs (x : acc)

-- | Reverse a list of 'LTerm'.
revL :: List LTerm -> List LTerm
revL xs = revAccL xs []

-- | Append two lists of 'LTerm'.
appendL :: List LTerm -> List LTerm -> List LTerm
appendL [] ys = ys
appendL (x : xs) ys = x : appendL xs ys

-- | Scott selector for constructor tag @i@ of an @n@-constructor datatype with lowered fields @args@.
scottCon :: Nat -> Nat -> List LTerm -> LTerm
scottCon Zero _ _ = LLam (LVar Zero)
scottCon (Succ n') i args =
    wrapLams (Succ n') (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args))

-- | Construct the probe list @[LProbe k, LProbe (k+1), ..., LProbe (k+n-1)]@.
probeListL :: Nat -> Nat -> List LTerm
probeListL _ Zero = []
probeListL k (Succ n) = LProbe k : probeListL (Succ k) n

-- | Apply a lambda term to @n@ fresh observation probes @LProbe 0 .. LProbe (n-1)@.
appProbesL :: LTerm -> Nat -> LTerm
appProbesL t n = appList t (probeListL Zero n)
