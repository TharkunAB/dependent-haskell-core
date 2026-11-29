{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Shifting and substitution on expressions. As in "DHCore.Type", all
operations are first-order, so GHC certifies them and the reduction rules
in "DHCore.Eval" can use them in their indices.
-}
module DHCore.Subst (
    shiftE (..),
    shiftEs (..),
    shiftTE (..),
    shiftTEs (..),
    substEVar (..),
    substE (..),
    substEs (..),
    substTE (..),
    substTEs (..),
    betaE (..),
    tbetaE (..),
    applyArgs (..),
) where

import DHCore.Expr (Expr (..))
import DHCore.Type (Ty, shiftTy, shiftTys, shiftVar, substTy, substTys, thick)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Make a gap for a new term variable at position @c@.
shiftE :: Nat -> Expr -> Expr
shiftE c (EVar x) = EVar (shiftVar c x)
shiftE c (ELam a b) = ELam a (shiftE (Succ c) b)
shiftE c (EApp f e) = EApp (shiftE c f) (shiftE c e)
shiftE c (ETLam b) = ETLam (shiftE c b)
shiftE c (ETApp e t) = ETApp (shiftE c e) t
shiftE c (ECon d i ts es) = ECon d i ts (shiftEs c es)
shiftE c (ECase e r alts) = ECase (shiftE c e) r (shiftEs c alts)
shiftE c (ELet a e b) = ELet a (shiftE c e) (shiftE (Succ c) b)
shiftE c (EFix a e) = EFix a (shiftE (Succ c) e)

-- | 'shiftE' on each expression of a list.
shiftEs :: Nat -> List Expr -> List Expr
shiftEs _ [] = []
shiftEs c (e : es) = shiftE c e : shiftEs c es

{- | Make a gap for a new type variable at position @c@ in the types of an
expression.
-}
shiftTE :: Nat -> Expr -> Expr
shiftTE _ (EVar x) = EVar x
shiftTE c (ELam a b) = ELam (shiftTy c a) (shiftTE c b)
shiftTE c (EApp f e) = EApp (shiftTE c f) (shiftTE c e)
shiftTE c (ETLam b) = ETLam (shiftTE (Succ c) b)
shiftTE c (ETApp e t) = ETApp (shiftTE c e) (shiftTy c t)
shiftTE c (ECon d i ts es) = ECon d i (shiftTys c ts) (shiftTEs c es)
shiftTE c (ECase e r alts) = ECase (shiftTE c e) (shiftTy c r) (shiftTEs c alts)
shiftTE c (ELet a e b) = ELet (shiftTy c a) (shiftTE c e) (shiftTE c b)
shiftTE c (EFix a e) = EFix (shiftTy c a) (shiftTE c e)

-- | 'shiftTE' on each expression of a list.
shiftTEs :: Nat -> List Expr -> List Expr
shiftTEs _ [] = []
shiftTEs c (e : es) = shiftTE c e : shiftTEs c es

-- | The result of a substitution at one term variable occurrence.
substEVar :: Expr -> Maybe Nat -> Expr
substEVar s Nothing = s
substEVar _ (Just y) = EVar y

{- | Substitute @s@ for the term variable at position @c@, and remove @c@
from the scope. Under a type binder, the free type variables of @s@ move
up by one.
-}
substE :: Nat -> Expr -> Expr -> Expr
substE c s (EVar x) = substEVar s (thick c x)
substE c s (ELam a b) = ELam a (substE (Succ c) (shiftE Zero s) b)
substE c s (EApp f e) = EApp (substE c s f) (substE c s e)
substE c s (ETLam b) = ETLam (substE c (shiftTE Zero s) b)
substE c s (ETApp e t) = ETApp (substE c s e) t
substE c s (ECon d i ts es) = ECon d i ts (substEs c s es)
substE c s (ECase e r alts) = ECase (substE c s e) r (substEs c s alts)
substE c s (ELet a e b) = ELet a (substE c s e) (substE (Succ c) (shiftE Zero s) b)
substE c s (EFix a e) = EFix a (substE (Succ c) (shiftE Zero s) e)

-- | 'substE' on each expression of a list.
substEs :: Nat -> Expr -> List Expr -> List Expr
substEs _ _ [] = []
substEs c s (e : es) = substE c s e : substEs c s es

{- | Substitute the type @s@ for the type variable at position @c@ in an
expression, and remove @c@ from the scope.
-}
substTE :: Nat -> Ty -> Expr -> Expr
substTE _ _ (EVar x) = EVar x
substTE c s (ELam a b) = ELam (substTy c s a) (substTE c s b)
substTE c s (EApp f e) = EApp (substTE c s f) (substTE c s e)
substTE c s (ETLam b) = ETLam (substTE (Succ c) (shiftTy Zero s) b)
substTE c s (ETApp e t) = ETApp (substTE c s e) (substTy c s t)
substTE c s (ECon d i ts es) = ECon d i (substTys c s ts) (substTEs c s es)
substTE c s (ECase e r alts) = ECase (substTE c s e) (substTy c s r) (substTEs c s alts)
substTE c s (ELet a e b) = ELet (substTy c s a) (substTE c s e) (substTE c s b)
substTE c s (EFix a e) = EFix (substTy c s a) (substTE c s e)

-- | 'substTE' on each expression of a list.
substTEs :: Nat -> Ty -> List Expr -> List Expr
substTEs _ _ [] = []
substTEs c s (e : es) = substTE c s e : substTEs c s es

{- | The result of a beta step: the body @b@ with @e@ for term index 0.

GHC certifies 'substE' and 'substTE' only because these callers exist in
this module (repros/UncalledNotCertified). GHC does not certify 'betaE'
and 'tbetaE' themselves (repros/WrapperNotCertified), so the rules in
"DHCore.Eval" use 'substE' and 'substTE' directly.
-}
betaE :: Expr -> Expr -> Expr
betaE b e = substE Zero e b

-- | The result of a type beta step: the body @b@ with @t@ for type index 0.
tbetaE :: Expr -> Ty -> Expr
tbetaE b t = substTE Zero t b

-- | Apply a function to a list of arguments, from left to right.
applyArgs :: Expr -> List Expr -> Expr
applyArgs f [] = f
applyArgs f (e : es) = applyArgs (EApp f e) es
