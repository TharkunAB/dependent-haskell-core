{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Compare the computed capture environment with the supplied axiom substitution.
module DHCore.Dep.Family.Equality (sameUs) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Prim.IntAdd (eqIntWidth)
import DHCore.Dep.Prim (eqPrimLit)
import DHCore.Dep.PrimCase (eqPrimKeys)
import DHCore.Dep.Untyped
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Type.Equality.Dependent ((:~:) (Refl))
import GHC.List (List)

sameVisibility :: foreach (a :: VisibilityClass) (b :: VisibilityClass) -> Maybe (a :~: b)
sameVisibility VisibleClass VisibleClass = Just Refl
sameVisibility InvisibleClass InvisibleClass = Just Refl
sameVisibility DictionaryClass DictionaryClass = Just Refl
sameVisibility _ _ = Nothing

sameUs :: foreach (as :: List U) (bs :: List U) -> Maybe (as :~: bs)
sameUs [] [] = Just Refl
sameUs (a : as) (b : bs) = sameU a b >>=? \Refl -> sameUs as bs >>=? \Refl -> Just Refl
sameUs _ _ = Nothing

sameU :: foreach (a :: U) (b :: U) -> Maybe (a :~: b)
sameU (UVar a1) (UVar b1) = eqNatMaybe a1 b1 >>=? \Refl -> Just Refl
sameU (UVisibility a1) (UVisibility b1) = sameVisibility a1 b1 >>=? \Refl -> Just Refl
sameU (ULit a1) (ULit b1) = eqPrimLit a1 b1 >>=? \Refl -> Just Refl
sameU (ULam a1) (ULam b1) = sameU a1 b1 >>=? \Refl -> Just Refl
sameU (UPack a1 a2) (UPack b1 b2) = sameU a1 b1 >>=? \Refl -> sameU a2 b2 >>=? \Refl -> Just Refl
sameU (UOpen a1 a2) (UOpen b1 b2) = sameU a1 b1 >>=? \Refl -> sameU a2 b2 >>=? \Refl -> Just Refl
sameU (UApp a1 a2) (UApp b1 b2) = sameU a1 b1 >>=? \Refl -> sameU a2 b2 >>=? \Refl -> Just Refl
sameU (UCon a1 a2 a3) (UCon b1 b2 b3) = eqNatMaybe a1 b1 >>=? \Refl -> eqNatMaybe a2 b2 >>=? \Refl -> sameUs a3 b3 >>=? \Refl -> Just Refl
sameU (UNode a1 a2 a3) (UNode b1 b2 b3) = eqNatMaybe a1 b1 >>=? \Refl -> eqNatMaybe a2 b2 >>=? \Refl -> sameUs a3 b3 >>=? \Refl -> Just Refl
sameU (UTyApp a1 a2) (UTyApp b1 b2) = sameU a1 b1 >>=? \Refl -> sameU a2 b2 >>=? \Refl -> Just Refl
sameU (UBind a1) (UBind b1) = sameU a1 b1 >>=? \Refl -> Just Refl
sameU (UNom a1) (UNom b1) = sameU a1 b1 >>=? \Refl -> Just Refl
sameU (UCase a1 a2) (UCase b1 b2) = sameU a1 b1 >>=? \Refl -> sameUs a2 b2 >>=? \Refl -> Just Refl
sameU (UIntAdd wa a1 a2) (UIntAdd wb b1 b2) = eqIntWidth wa wb >>=? \Refl -> sameU a1 b1 >>=? \Refl -> sameU a2 b2 >>=? \Refl -> Just Refl
sameU (UCaseLit a1 a2 a3 a4) (UCaseLit b1 b2 b3 b4) = sameU a1 b1 >>=? \Refl -> eqPrimKeys a2 b2 >>=? \Refl -> sameUs a3 b3 >>=? \Refl -> sameU a4 b4 >>=? \Refl -> Just Refl
sameU (UCaseR a1 a2) (UCaseR b1 b2) = sameU a1 b1 >>=? \Refl -> sameUs a2 b2 >>=? \Refl -> Just Refl
sameU (UFam a1 a2) (UFam b1 b2) = eqNatMaybe a1 b1 >>=? \Refl -> sameUs a2 b2 >>=? \Refl -> Just Refl
sameU (UFix a1) (UFix b1) = sameU a1 b1 >>=? \Refl -> Just Refl
sameU _ _ = Nothing
