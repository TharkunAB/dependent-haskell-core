{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Bind the recursive results below the branch's outer context.
module DHCore.Dep.Logical.FixDataHypSub (CallArgs (..), callArgLen (..), ihContext (..), closeCallArgs, openCallArgs, lenRecursiveArgs) where

import DHCore.Dep.Logical.FixDataAct (recursiveArgs (..))
import DHCore.Dep.Logical.FixDataApplication (ClosedCall (..), OpenCall (..))
import DHCore.Dep.Logical.FixDataFields (actDropTy)
import DHCore.Dep.Logical.FixDataSyntax (ihContext (..))
import DHCore.Dep.Logical.FixNat (appSL (..), closeTAtAppendShift)
import DHCore.Dep.Logical.NbE (CloseSub (..), LogicalTypeHit (..), Red1 (..), SemHit (..), SubList (..), closeEntryAtTerm, closeT (..), lenEntries (..))
import qualified DHCore.Dep.Logical.Open.Relation as O
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..))
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.SubAction (actTyAt (..), lenSL (..))
import DHCore.Dep.Logical.Typing (Level (L0), LogicalRuntimeType)
import DHCore.Dep.Sig (Is (..), RoleTable, Sig)
import DHCore.Dep.Subst (Hit (HitTerm))
import DHCore.Dep.Syntax (Expr (..), Ty (..), shiftTyN (..))
import DHCore.Dep.Typing (Entry (..), HasType (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The recursive inputs have the domain type and a reducible call result.
type CallArgs :: Sig -> List Entry -> Ty -> (Expr -> Type) -> List Expr -> Type
data CallArgs sig g a p es where
    CallArgsEnd :: CallArgs sig g a p []
    CallArg :: HasType sig g e a -> p e -> CallArgs sig g a p es -> CallArgs sig g a p (e : es)

-- | Number of recursive results bound in the branch.
callArgLen :: List Expr -> Nat
callArgLen [] = Zero
callArgLen (_ : es) = Succ (callArgLen es)

-- | Extending the branch substitution adds one entry per recursive call.
lenRecursiveArgs :: foreach (es :: List Expr) (f :: Expr) (sl :: SubList) -> lenSL (recursiveArgs es f sl) :~: plus (callArgLen es) (lenSL sl)
lenRecursiveArgs [] _ _ = Refl
lenRecursiveArgs (_ : es) f sl = case lenRecursiveArgs es f sl of Refl -> Refl

-- | Add every recursive result to a closed branch's substitution.
closeCallArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (b :: Ty) (pre :: SubList) (ambient :: SubList) (f :: Expr) (es :: List Expr) ->
    HasType sig [] f (TArr m mf mp a (closeT ambient b)) ->
    LogicalRuntimeType sig [] L0 (closeT ambient b) ->
    CallArgs sig [] a (ClosedCall sig rt (skel0 sig rt (closeT ambient b)) f lam) es ->
    CloseSub sig rt g (appSL pre ambient) ->
    CloseSub sig rt (ihContext (lenSL pre) b (callArgLen es) g) (appSL (recursiveArgs es f pre) ambient)
closeCallArgs _ _ _ _ _ _ [] _ _ CallArgsEnd cs = cs
closeCallArgs sig rt b pre ambient f (e : es) df kb (CallArg de (ClosedCall re _) args) cs =
    let pre' = recursiveArgs es f pre
        sl = appSL pre' ambient
     in case lenRecursiveArgs es f pre of
            Refl -> case closeTAtAppendShift pre' ambient b of
                Refl -> case closeEntryAtTerm Zero sl (shiftTyN (lenSL pre') b) of
                    Refl -> CSCons (closeCallArgs sig rt b pre ambient f es df kb args cs) (SHTerm (Is (EApp f e)) (TyApp df de) (R1Base kb re))

-- | Add every recursive result to an open branch's substitution.
openCallArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (b :: Ty) (pre :: SubList) (ambient :: SubList) (f :: Expr) (es :: List Expr) ->
    HasType sig gt f (TArr m mf mp a (actTyAt (lenEntries gt) Zero ambient b)) ->
    LogicalRuntimeType sig gt L0 (actTyAt (lenEntries gt) Zero ambient b) ->
    CallArgs sig gt a (OpenCall sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero ambient b)) gt f lam) es ->
    SemSub sig rt gt (appSL pre ambient) g ->
    SemSub sig rt gt (appSL (recursiveArgs es f pre) ambient) (ihContext (lenSL pre) b (callArgLen es) g)
openCallArgs _ _ _ _ _ _ _ [] _ _ CallArgsEnd ss = ss
openCallArgs sig rt gt b pre ambient f (e : es) df kb (CallArg de (OpenCall re _) args) ss =
    let pre' = recursiveArgs es f pre
     in case lenRecursiveArgs es f pre of
            Refl -> case actDropTy (lenEntries gt) pre' ambient b of
                Refl -> SSCons (openCallArgs sig rt gt b pre ambient f es df kb args ss) (SemHitO (HitTerm (Is (EApp f e)) (TyApp df de)) LTHTerm (SPTerm (O.R1Base kb re)))
