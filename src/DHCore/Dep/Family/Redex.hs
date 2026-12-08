{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Select the same source redex before and after the arguments develop.
module DHCore.Dep.Family.Redex (developAt (..), developAtLaw (..), devFamily (..)) where

import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Family.Equation (FamilyRule)
import DHCore.Dep.Family.Select (ChosenRhs (..), findBranch (..))
import DHCore.Dep.Sig (Decl (..), Sig, familyRules (..))
import DHCore.Dep.Untyped
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import GHC.List (List)

developAt :: Sig -> Nat -> List U -> List U -> U
developAt sig f args full = atIndex sig f args full f

atIndex :: Sig -> Nat -> List U -> List U -> Nat -> U
atIndex [] _ _ full f = UFam f full
atIndex (MkDecl _ _ : _) Zero _ full f = UFam f full
atIndex (MkCoDecl _ _ : _) Zero _ full f = UFam f full
atIndex (MkNewDecl _ _ : _) Zero _ full f = UFam f full
atIndex (MkFamilyDecl _ _ rules : _) Zero args full f = developWith rules args full f
atIndex (_ : rest) (Succ i) args full f = atIndex rest i args full f

-- | The structural dispatch uses the declaration at exactly the requested index.
atIndexLaw ::
    foreach (sig :: Sig) (i :: Nat) (args :: List U) (full :: List U) (f :: Nat) ->
    atIndex sig i args full f :~: devFamily f (familyRules sig i) (findBranch (familyRules sig i) args) full
atIndexLaw [] _ _ _ _ = Refl
atIndexLaw (MkDecl _ _ : _) Zero _ _ _ = Refl
atIndexLaw (MkCoDecl _ _ : _) Zero _ _ _ = Refl
atIndexLaw (MkNewDecl _ _ : _) Zero _ _ _ = Refl
atIndexLaw (MkFamilyDecl _ _ _ : _) Zero _ _ _ = Refl
atIndexLaw (MkDecl _ _ : rest) (Succ i) args full f = atIndexLaw rest i args full f
atIndexLaw (MkCoDecl _ _ : rest) (Succ i) args full f = atIndexLaw rest i args full f
atIndexLaw (MkNewDecl _ _ : rest) (Succ i) args full f = atIndexLaw rest i args full f
atIndexLaw (MkFamilyDecl _ _ _ : rest) (Succ i) args full f = atIndexLaw rest i args full f

developAtLaw ::
    foreach (sig :: Sig) (f :: Nat) (args :: List U) (full :: List U) ->
    developAt sig f args full :~: devFamily f (familyRules sig f) (findBranch (familyRules sig f) args) full
developAtLaw sig f args full = atIndexLaw sig f args full f

developWith :: List FamilyRule -> List U -> List U -> Nat -> U
developWith rules args full f = devFamily f rules (findBranch rules args) full

-- | Contract an original redex after its arguments have developed. A new match waits.
devFamily :: Nat -> List FamilyRule -> Maybe ChosenRhs -> List U -> U
devFamily f _ Nothing args = UFam f args
devFamily f rules (Just _) args = familyResult f args (findBranch rules args)

familyResult :: Nat -> List U -> Maybe ChosenRhs -> U
familyResult f args Nothing = UFam f args
familyResult _ _ (Just chosen) = instantiateChosen chosen

instantiateChosen :: ChosenRhs -> U
instantiateChosen (MkChosenRhs rhs env) = substParamsU env (eraseTy rhs)
