{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime terms and their de Bruijn operations.
module DHCore.Dep.EraseThm.Runtime (
    eraseNativeSolo (..),
    RIntSource (..),
    intOfR (..),
    intSourceR,
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRVar (..),
    substRTerm (..),
    substRTerms (..),
) where

import DHCore.Dep.Prim (PrimLit (..), Signed)
import DHCore.Dep.Prim.IntAdd (IntWidth)
import DHCore.Dep.Syntax (SlotTag)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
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
    | RIntAdd IntWidth RTerm RTerm
    | RCaseLit RTerm (List PrimLit) (List RTerm) RTerm
    | RLit PrimLit
    | RAbsurd
    deriving (Eq, Show)

-- | Read an Int literal without evaluating its term.
intOfR :: RTerm -> Maybe Signed
intOfR (RLit (LInt n)) = Just n
intOfR _ = Nothing

-- | Decide whether an operand has already reached its Int literal.
type RIntSource :: RTerm -> Type
data RIntSource u where
    RSourceInt :: RIntSource (RLit (LInt n))
    RSourceOther :: intOfR u :~: Nothing -> RIntSource u

-- | Inspect the operand head before developing its subterms.
intSourceR :: foreach (u :: RTerm) -> RIntSource u
intSourceR (RLit (LInt _)) = RSourceInt
intSourceR (RVar _) = RSourceOther Refl
intSourceR (RLit (LChar _)) = RSourceOther Refl
intSourceR (RLit (LWord _)) = RSourceOther Refl
intSourceR (RLit (LFloat _)) = RSourceOther Refl
intSourceR (RLit (LDouble _)) = RSourceOther Refl
intSourceR (RLit (LBigNat _)) = RSourceOther Refl
intSourceR (RLit LUnit) = RSourceOther Refl
intSourceR (RLam _) = RSourceOther Refl
intSourceR (RApp _ _) = RSourceOther Refl
intSourceR (RBox _) = RSourceOther Refl
intSourceR (RUnbox _) = RSourceOther Refl
intSourceR (RCoLam _) = RSourceOther Refl
intSourceR (RCoApp _) = RSourceOther Refl
intSourceR (RCon _ _ _ _) = RSourceOther Refl
intSourceR (RCase _ _) = RSourceOther Refl
intSourceR (RCaseR _ _) = RSourceOther Refl
intSourceR (RLet _ _) = RSourceOther Refl
intSourceR (RFix _) = RSourceOther Refl
intSourceR (RCaseLit _ _ _ _) = RSourceOther Refl
intSourceR (RIntAdd _ _ _) = RSourceOther Refl
intSourceR RAbsurd = RSourceOther Refl

-- | A ready singleton supplies its lazy field to its selected branch.
eraseNativeSolo :: RTerm -> RTerm
eraseNativeSolo field = RLam (RApp (RVar Zero) (shiftRTerm Zero field))

-- | Shift free runtime variables at or above cutoff @c@ by one.
shiftRTerm :: Nat -> RTerm -> RTerm
shiftRTerm c (RVar x) = RVar (shiftVar c x)
shiftRTerm c (RLam b) = RLam (shiftRTerm (Succ c) b)
shiftRTerm c (RIntAdd w f e) = RIntAdd w (shiftRTerm c f) (shiftRTerm c e)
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
substRTerm c s (RIntAdd w f e) = RIntAdd w (substRTerm c s f) (substRTerm c s e)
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
