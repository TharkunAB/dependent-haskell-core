{-# LANGUAGE DependentTypes #-}
-- A self-recursive function on a nested datatype gets no source table when
-- the recursive call under the nested binder ('All') also changes another
-- argument. The same function on a plain datatype gets a table, and so does
-- a function that passes the other argument unchanged.
--
-- Expected: 'okPlain', 'okUnchanged' and 'badChanged' compile.
-- Actual:   'okPlain' and 'okUnchanged' compile. 'badChanged' fails with
--           GHC-68947 ("No checked equations are available for
--           'depthAccTy' in a type"). The message says "Bind any other
--           arguments with variables and pass them unchanged in recursive
--           calls", but 'depthAcc' changes its accumulator and is certified.
module PolyRecAccumNotCertified where

import Data.Type.Equality ((:~:) (Refl))

data Nat = Z | S Nat

-- A nested datatype: the body of 'All' has one more variable.
data Ty (n :: Nat) where
  Var :: Ty n
  All :: Ty (S n) -> Ty n

data Plain = PVar | PAll Plain

-- A changed accumulator on a plain type: certified.
depthAcc :: Nat -> Plain -> Nat
depthAcc acc PVar = acc
depthAcc acc (PAll b) = depthAcc (S acc) b

-- An unchanged extra argument on the nested type: certified.
keepAcc :: Nat -> Ty n -> Nat
keepAcc acc Var = acc
keepAcc acc (All b) = keepAcc acc b

-- A changed accumulator on the nested type: not certified.
depthAccTy :: Nat -> Ty n -> Nat
depthAccTy acc Var = acc
depthAccTy acc (All b) = depthAccTy (S acc) b

okPlain :: forall (a :: Nat). depthAcc a (PAll PVar) :~: S a
okPlain = Refl

okUnchanged :: forall (a :: Nat). keepAcc a (All Var :: Ty Z) :~: a
okUnchanged = Refl

badChanged :: forall (a :: Nat). depthAccTy a (All Var :: Ty Z) :~: S a
badChanged = Refl
