{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Complete nominal development under the family table of one signature.
module DHCore.Dep.Family.Development (
    devNom (..),
    devsNom (..),
    devNomApp (..),
    devNomCase (..),
    devNomCaseR (..),
    devNomCaseLit (..),
) where

import DHCore.Dep.Family.Equation (FamilyRule)
import DHCore.Dep.Family.Redex (developAt (..))
import DHCore.Dep.Family.Select (ChosenRhs (..), findBranch (..))
import DHCore.Dep.Prim (PrimLit (LInt), Signed)
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Sig, familyRules (..))
import DHCore.Dep.Untyped
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Complete development for 'ParNom'.
devNom :: Sig -> U -> U
devNom sig (UVisibility l) = UVisibility l
devNom sig (ULit l) = ULit l
devNom sig (UVar x) = UVar x
devNom sig (ULam b) = ULam (devNom sig b)
devNom sig (UPack w x) = UPack (devNom sig w) (devNom sig x)
devNom sig (UOpen p b) = openAt (isPackage p) (devNom sig p) (devNom sig b)
devNom sig (UApp f a) = appAt (isLambdaU f) (devNom sig f) (devNom sig a)
devNom sig (UCon d i as) = UCon d i (devsNom sig as)
devNom sig (UNode t d as) = UNode t d (devsNom sig as)
devNom sig (UTyApp f a) = UTyApp (devNom sig f) (devNom sig a)
devNom sig (UBind b) = UBind (devNom sig b)
devNom sig (UNom u) = UNom (devNom sig u)
devNom sig (UCase s alts) = caseAt (isDataU s) (devNom sig s) (devsNom sig alts)
devNom sig (UIntAdd w a b) = intAddAt (intOfU a) (intOfU b) w (devNom sig a) (devNom sig b)
devNom sig (UCaseLit e keys arms def) = litAt (isLiteralU e) (devNom sig e) keys (devsNom sig arms) (devNom sig def)
devNom sig (UCaseR s alts) = caseAtR (isDataU s) (devNom sig s) (devsNom sig alts)
devNom sig (UFam f args) = developAt sig f args (devsNom sig args)
devNom sig (UFix b) = substU Zero (UFix (devNom sig b)) (devNom sig b)

{- | Separate the original head test from development of the child. A newly exposed
redex must wait for the next parallel step.
-}
isLambdaU :: U -> Bool
isLambdaU (ULam _) = True
isLambdaU _ = False

isDataU :: U -> Bool
isDataU (UCon _ _ _) = True
isDataU _ = False

isLiteralU :: U -> Bool
isLiteralU (ULit _) = True
isLiteralU _ = False

-- | Test the head before its fields develop.
isPackage :: U -> Bool
isPackage (UPack _ _) = True
isPackage _ = False

-- | Contract an opening only if its source was a package.
openAt :: Bool -> U -> U -> U
openAt False p b = UOpen p b
openAt True (UPack w x) b = openU w x b
openAt True p b = UOpen p b

appAt :: Bool -> U -> U -> U
appAt False f x = UApp f x
appAt True (ULam b) x = substU Zero x b
appAt True f x = UApp f x

caseAt :: Bool -> U -> List U -> U
caseAt False scrut arms = UCase scrut arms
caseAt True (UCon _ i args) arms = applyU (nthU arms i) args
caseAt True scrut arms = UCase scrut arms

caseAtR :: Bool -> U -> List U -> U
caseAtR False scrut arms = UCaseR scrut arms
caseAtR True (UCon _ i args) arms = UApp (applyU (nthU arms i) args) (nthU [] Zero)
caseAtR True scrut arms = UCaseR scrut arms

-- | Contract addition only when both source operands are Int literals.
intAddAt :: Maybe Signed -> Maybe Signed -> IntWidth -> U -> U -> U
intAddAt (Just a) (Just b) w _ _ = ULit (LInt (addMachineInt w a b))
intAddAt Nothing _ w a b = UIntAdd w a b
intAddAt (Just _) Nothing w a b = UIntAdd w a b

litAt :: Bool -> U -> List PrimLit -> List U -> U -> U
litAt False scrut ks arms def = UCaseLit scrut ks arms def
litAt True (ULit l) ks arms def = substU Zero (ULit l) (branchAt (findLit l ks) arms def)
litAt True scrut ks arms def = UCaseLit scrut ks arms def

-- | Development of the ordinary eliminators, given their developed arguments.
devNomApp :: Sig -> U -> U -> U
devNomApp sig f x = appAt (isLambdaU f) (devNom sig f) x

devNomCase :: Sig -> U -> List U -> U
devNomCase sig s as = caseAt (isDataU s) (devNom sig s) as

devNomCaseR :: Sig -> U -> List U -> U
devNomCaseR sig s as = caseAtR (isDataU s) (devNom sig s) as

devNomCaseLit :: Sig -> U -> List PrimLit -> List U -> U -> U
devNomCaseLit sig s ks as def = litAt (isLiteralU s) (devNom sig s) ks as def

-- | 'devNom' on a list.
devsNom :: Sig -> List U -> List U
devsNom sig [] = []
devsNom sig (a : as) = devNom sig a : devsNom sig as
