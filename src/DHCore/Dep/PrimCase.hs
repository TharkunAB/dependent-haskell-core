{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Select alternatives of a strict primitive case.
module DHCore.Dep.PrimCase (selectLit (..), findLit (..), branchAt (..), validKeys (..), validKeysNil (..), eqPrimKeys (..)) where

import DHCore.Dep.Prim (PrimLit (..), PrimTy (..), eqPrimLit (..), litLT (..), litType (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | Return the first matching branch or the default. The checker verifies
that each key has a branch and that keys are strictly increasing.
-}
selectLit :: forall a. PrimLit -> List PrimLit -> List a -> a -> a
selectLit value keys branches fallback = branchAt (findLit value keys) branches fallback

-- | Find the position of a literal key.
findLit :: PrimLit -> List PrimLit -> Maybe Nat
findLit _ [] = Nothing
findLit value (key : keys) = case sameLit value key of
    True -> Just Zero
    False -> nextIndex (findLit value keys)

-- | Advance a successful lookup by one position.
nextIndex :: Maybe Nat -> Maybe Nat
nextIndex Nothing = Nothing
nextIndex (Just i) = Just (Succ i)

-- | Compare values of one primitive type in its literal order.
sameLit :: PrimLit -> PrimLit -> Bool
sameLit a@(LInt _) b@(LInt _) = sameOrder (litLT a b) (litLT b a)
sameLit a@(LChar _) b@(LChar _) = sameOrder (litLT a b) (litLT b a)
sameLit a@(LWord _) b@(LWord _) = sameOrder (litLT a b) (litLT b a)
sameLit _ _ = False

-- | Two values are equal if neither precedes the other.
sameOrder :: Bool -> Bool -> Bool
sameOrder False False = True
sameOrder _ _ = False

-- | Retrieve the branch for an index or the default branch.
branchAt :: forall a. Maybe Nat -> List a -> a -> a
branchAt Nothing _ fallback = fallback
branchAt (Just _) [] fallback = fallback
branchAt (Just Zero) (b : _) _ = b
branchAt (Just (Succ i)) (_ : bs) fallback = branchAt (Just i) bs fallback

-- | All keys have the scrutinee type and increase in GHC's literal order.
validKeys :: PrimTy -> List PrimLit -> Bool
validKeys _ [] = True
validKeys PFloat (_ : _) = False
validKeys PDouble (_ : _) = False
validKeys PByteArray (_ : _) = False
validKeys PUnit (_ : _) = False
validKeys p (key : keys) = case samePrim p (litType key) of
    True -> orderedAfter key keys
    False -> False

-- | A default-only case is valid for every primitive type.
validKeysNil :: foreach (p :: PrimTy) -> validKeys p [] :~: True
validKeysNil _ = Refl

-- | Compare the primitive tags of a scrutinee and a literal key.
samePrim :: PrimTy -> PrimTy -> Bool
samePrim PInt PInt = True
samePrim PChar PChar = True
samePrim PWord PWord = True
samePrim _ _ = False

-- | Strict ordering also excludes duplicates and keys from different types.
orderedAfter :: PrimLit -> List PrimLit -> Bool
orderedAfter _ [] = True
orderedAfter previous (key : keys) = case litLT previous key of
    False -> False
    True -> orderedAfter key keys

-- | Decide structural equality of the literal keys stored by a case.
eqPrimKeys :: foreach (as :: List PrimLit) (bs :: List PrimLit) -> Maybe (as :~: bs)
eqPrimKeys [] [] = Just Refl
eqPrimKeys (a : as) (b : bs) = case eqPrimLit a b of
    Nothing -> Nothing
    Just Refl -> case eqPrimKeys as bs of
        Nothing -> Nothing
        Just Refl -> Just Refl
eqPrimKeys _ _ = Nothing
