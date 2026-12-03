{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime terms and their de Bruijn operations.
module DHCore.Dep.EraseThm.Runtime (
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRVar (..),
    substRTerm (..),
    substRTerms (..),
) where

import DHCore.Dep.Prim (PrimLit)
import DHCore.Dep.Syntax (SlotTag)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Runtime terms of the type-erased calculus (no types, coercions, or casts).
data RTerm
    = RVar Nat
    | RLam RTerm
    | RApp RTerm RTerm
    | RBox RTerm
    | RUnbox RTerm
    | RCoLam RTerm
    | RCoApp RTerm
    | RCon Nat Nat (List SlotTag) (List RTerm)
    | RCase RTerm (List RTerm)
    | RCaseR RTerm (List RTerm)
    | RLet RTerm RTerm
    | RFix RTerm
    | RCaseLit RTerm (List PrimLit) (List RTerm) RTerm
    | RLit PrimLit
    | RAbsurd
    deriving (Eq, Show)

-- | Shift free runtime variables at or above cutoff @c@ by one.
shiftRTerm :: Nat -> RTerm -> RTerm
shiftRTerm c (RVar x) = RVar (shiftVar c x)
shiftRTerm c (RLam b) = RLam (shiftRTerm (Succ c) b)
shiftRTerm c (RApp f e) = RApp (shiftRTerm c f) (shiftRTerm c e)
shiftRTerm c (RBox b) = RBox (shiftRTerm (Succ c) b)
shiftRTerm c (RUnbox e) = RUnbox (shiftRTerm c e)
shiftRTerm c (RCoLam b) = RCoLam (shiftRTerm (Succ c) b)
shiftRTerm c (RCoApp e) = RCoApp (shiftRTerm c e)
shiftRTerm c (RCon d i ord es) = RCon d i ord (shiftRTerms c es)
shiftRTerm c (RCase e alts) = RCase (shiftRTerm c e) (shiftRTerms c alts)
shiftRTerm c (RCaseR e alts) = RCaseR (shiftRTerm c e) (shiftRTerms c alts)
shiftRTerm c (RLet e b) = RLet (shiftRTerm c e) (shiftRTerm (Succ c) b)
shiftRTerm c (RFix e) = RFix (shiftRTerm (Succ c) e)
shiftRTerm c (RCaseLit e keys arms def) = RCaseLit (shiftRTerm c e) keys (shiftRTerms (Succ c) arms) (shiftRTerm (Succ c) def)
shiftRTerm _ (RLit l) = RLit l
shiftRTerm _ RAbsurd = RAbsurd

-- | Shift each runtime term of a list.
shiftRTerms :: Nat -> List RTerm -> List RTerm
shiftRTerms _ [] = []
shiftRTerms c (e : es) = shiftRTerm c e : shiftRTerms c es

-- | Runtime substitution at one variable occurrence.
substRVar :: RTerm -> Maybe Nat -> RTerm
substRVar s Nothing = s
substRVar _ (Just y) = RVar y

-- | Substitute @s@ for de Bruijn index @c@ in a runtime term.
substRTerm :: Nat -> RTerm -> RTerm -> RTerm
substRTerm c s (RVar x) = substRVar s (thick c x)
substRTerm c s (RLam b) = RLam (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RApp f e) = RApp (substRTerm c s f) (substRTerm c s e)
substRTerm c s (RBox b) = RBox (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RUnbox e) = RUnbox (substRTerm c s e)
substRTerm c s (RCoLam b) = RCoLam (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RCoApp e) = RCoApp (substRTerm c s e)
substRTerm c s (RCon d i ord es) = RCon d i ord (substRTerms c s es)
substRTerm c s (RCase e alts) = RCase (substRTerm c s e) (substRTerms c s alts)
substRTerm c s (RCaseR e alts) = RCaseR (substRTerm c s e) (substRTerms c s alts)
substRTerm c s (RLet e b) = RLet (substRTerm c s e) (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RFix e) = RFix (substRTerm (Succ c) (shiftRTerm Zero s) e)
substRTerm c s (RCaseLit e keys arms def) = RCaseLit (substRTerm c s e) keys (substRTerms (Succ c) (shiftRTerm Zero s) arms) (substRTerm (Succ c) (shiftRTerm Zero s) def)
substRTerm _ _ (RLit l) = RLit l
substRTerm _ _ RAbsurd = RAbsurd

-- | Substitute @s@ for index @c@ in each runtime term of a list.
substRTerms :: Nat -> RTerm -> List RTerm -> List RTerm
substRTerms _ _ [] = []
substRTerms c s (e : es) = substRTerm c s e : substRTerms c s es
