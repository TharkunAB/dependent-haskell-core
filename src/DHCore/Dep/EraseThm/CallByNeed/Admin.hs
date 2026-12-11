{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Administrative termination weight and substitution telescopes for full
call-by-need adequacy.

Kept in a dedicated plain-ADT module so every function used in types exports
a compiled source table before "DHCore.Dep.EraseThm.CallByNeed.Adequacy"
references it.
-}
module DHCore.Dep.EraseThm.CallByNeed.Admin (
    adminWeight (..),
    adminWeightPrim (..),
    adminWeightFields (..),
    applyTelAt (..),
    applyTelAtList (..),
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..), substRTerm (..), substRTerms (..))
import DHCore.Dep.EraseThm.Step (doubleNat (..))
import DHCore.Dep.Prim (PrimLit (..))
import DHCore.Dep.Syntax (SlotTag (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)

{- Note [Administrative weight for call-by-need completeness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every administrative call-by-need step ('NDeref' and the eight 'NLift*'
floating rules) leaves 'flatten' unchanged while strictly reducing
'adminWeight'. Doubling the weight of active subexpressions and 'RLet'
right-hand sides ensures that:

  * 'RVar' has weight @1@ while every 'RValue' has weight @0@, so 'NDeref'
    strictly decreases the weight of the enclosing 'NeedCtx'.
  * Floating an 'RLet' out of any frame (@NLiftApp@, ..., @NLiftConField@)
    or out of another 'RLet' right-hand side (@NLiftLet@) drops the outer
    factor of @2@ on the floated binding, strictly decreasing 'adminWeight'
    even when subexpression weights are @0@.
-}

-- | Administrative measure on 'RTerm' that strictly decreases on every 'NDeref' and 'NLift*' step.
adminWeight :: RTerm -> Nat
adminWeight (RVar _) = Succ Zero
adminWeight (RLam _) = Zero
adminWeight (RIntAdd _ a b) = Succ (doubleNat (plus (adminWeight a) (adminWeight b)))
adminWeight (RApp f _) = Succ (doubleNat (adminWeight f))
adminWeight (RBox _) = Zero
adminWeight (RUnbox e) = Succ (doubleNat (adminWeight e))
adminWeight (RCoLam _) = Zero
adminWeight (RCoApp e) = Succ (doubleNat (adminWeight e))
adminWeight (RCon _ _ ord es) = adminWeightFields ord es
adminWeight (RCase e _) = Succ (doubleNat (adminWeight e))
adminWeight (RCaseR e _) = Succ (doubleNat (adminWeight e))
adminWeight (RLet r b) = Succ (plus (doubleNat (adminWeight r)) (adminWeight b))
adminWeight (RFix _) = Zero
adminWeight (RCaseLit e _ _ _) = Succ (doubleNat (adminWeight e))
adminWeight (RLit _) = Zero
adminWeight RAbsurd = Zero

-- | Administrative weight of a strict 'TagPrim' constructor field (zero once it is a literal).
adminWeightPrim :: RTerm -> Nat
adminWeightPrim (RVar x) = Succ (doubleNat (adminWeight (RVar x)))
adminWeightPrim (RLam b) = Succ (doubleNat (adminWeight (RLam b)))
adminWeightPrim (RIntAdd w f a) = Succ (doubleNat (adminWeight (RIntAdd w f a)))
adminWeightPrim (RApp f a) = Succ (doubleNat (adminWeight (RApp f a)))
adminWeightPrim (RBox b) = Succ (doubleNat (adminWeight (RBox b)))
adminWeightPrim (RUnbox e) = Succ (doubleNat (adminWeight (RUnbox e)))
adminWeightPrim (RCoLam b) = Succ (doubleNat (adminWeight (RCoLam b)))
adminWeightPrim (RCoApp e) = Succ (doubleNat (adminWeight (RCoApp e)))
adminWeightPrim (RCon d i ord es) = Succ (doubleNat (adminWeight (RCon d i ord es)))
adminWeightPrim (RCase e alts) = Succ (doubleNat (adminWeight (RCase e alts)))
adminWeightPrim (RCaseR e alts) = Succ (doubleNat (adminWeight (RCaseR e alts)))
adminWeightPrim (RLet r b) = Succ (doubleNat (adminWeight (RLet r b)))
adminWeightPrim (RFix e) = Succ (doubleNat (adminWeight (RFix e)))
adminWeightPrim (RCaseLit e ks arms def) = Succ (doubleNat (adminWeight (RCaseLit e ks arms def)))
adminWeightPrim (RLit _) = Zero
adminWeightPrim RAbsurd = Succ (doubleNat (adminWeight RAbsurd))

-- | Total administrative weight across the strict 'TagPrim' fields of a constructor.
adminWeightFields :: List SlotTag -> List RTerm -> Nat
adminWeightFields [] _ = Zero
adminWeightFields (TagTy : ord) es = adminWeightFields ord es
adminWeightFields (TagTyK : ord) es = adminWeightFields ord es
adminWeightFields (TagTyArr : ord) es = adminWeightFields ord es
adminWeightFields (TagCo : ord) es = adminWeightFields ord es
adminWeightFields (TagTm : _) [] = Zero
adminWeightFields (TagTm : ord) (_ : es) = adminWeightFields ord es
adminWeightFields (TagPrim : _) [] = Zero
adminWeightFields (TagPrim : ord) (e : es) = plus (adminWeightPrim e) (adminWeightFields ord es)

-- | Sequentially substitute a telescope of runtime terms at de Bruijn cutoff @c@.
applyTelAt :: Nat -> List RTerm -> RTerm -> RTerm
applyTelAt _ [] e = e
applyTelAt c (r : rs) e = applyTelAt c rs (substRTerm c r e)

-- | Sequentially substitute a telescope of runtime terms at cutoff @c@ across a list.
applyTelAtList :: Nat -> List RTerm -> List RTerm -> List RTerm
applyTelAtList _ [] es = es
applyTelAtList c (r : rs) es = applyTelAtList c rs (substRTerms c r es)
