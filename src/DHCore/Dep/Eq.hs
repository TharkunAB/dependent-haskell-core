{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Syntactic equality of the kinds, types, coercions and expressions of the
second kernel, with evidence. The checker of "DHCore.Dep.Check" uses it.

scripts/gen-dep-fresh.py generates this module (argument @eq@) from the
table of the constructors.
-}
module DHCore.Dep.Eq (
    eqKind,
    eqTags,
    eqTy,
    eqTys,
    eqCo,
    eqCos,
    eqE,
    eqEs,
) where

import DHCore.Dep.Syntax
import DHCore.Type (decEqNat)
import Data.Decision (Dec (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Syntactic equality of kinds.
eqKind :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)
eqKind KType KType = Just Refl
eqKind (KIdx d1) (KIdx d2) = case decEqNat d1 d2 of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqKind _ _ = Nothing

-- | Syntactic equality of slot tags.
eqTag :: foreach (a :: SlotTag) (b :: SlotTag) -> Maybe (a :~: b)
eqTag TagTy TagTy = Just Refl
eqTag TagCo TagCo = Just Refl
eqTag TagTm TagTm = Just Refl
eqTag _ _ = Nothing

-- | Syntactic equality of slot tag lists.
eqTags :: foreach (a :: List SlotTag) (b :: List SlotTag) -> Maybe (a :~: b)
eqTags [] [] = Just Refl
eqTags (a : as) (b : bs) = case eqTag a b of
    Just Refl -> case eqTags as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTags _ _ = Nothing

-- | Syntactic equality of types.
eqTy :: foreach (a :: Ty) (b :: Ty) -> Maybe (a :~: b)
eqTy (TVar x) (TVar y) = case decEqNat x y of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqTy (TArr a0 a1) (TArr b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TAll a0 a1) (TAll b0 b1) = case eqKind a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TPi a0 a1) (TPi b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCoArr a0 a1 a2) (TCoArr b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCon a0 a1) (TCon b0 b1) = case decEqNat a0 b0 of
    Yes Refl -> case eqTys a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
eqTy (TPro a0 a1 a2) (TPro b0 b1 b2) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqTy (TTm a0) (TTm b0) = case eqE a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy _ _ = Nothing

-- | 'eqTy' for List Ty.
eqTys :: foreach (a :: List Ty) (b :: List Ty) -> Maybe (a :~: b)
eqTys [] [] = Just Refl
eqTys (a : as) (b : bs) = case eqTy a b of
    Just Refl -> case eqTys as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTys _ _ = Nothing

-- | 'eqTy' for Co.
eqCo :: foreach (a :: Co) (b :: Co) -> Maybe (a :~: b)
eqCo (CoVar x) (CoVar y) = case decEqNat x y of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqCo (CoRefl a0) (CoRefl b0) = case eqTy a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoSym a0) (CoSym b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoTrans a0 a1) (CoTrans b0 b1) = case eqCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoCon a0 a1) (CoCon b0 b1) = case decEqNat a0 b0 of
    Yes Refl -> case eqCos a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
eqCo (CoPro a0 a1 a2) (CoPro b0 b1 b2) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqCos a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqCo (CoStep a0 a1) (CoStep b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoNth a0 a1) (CoNth b0 b1) = case decEqNat a0 b0 of
    Yes Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
eqCo (CoField a0 a1 a2 a3 a4 a5) (CoField b0 b1 b2 b3 b4 b5) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> case eqCos a3 b3 of
                Just Refl -> case eqEs a4 b4 of
                    Just Refl -> case eqCo a5 b5 of
                        Just Refl -> Just Refl
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqCo (CoCall a0 a1) (CoCall b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqCos a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCo _ _ = Nothing

-- | 'eqTy' for List Co.
eqCos :: foreach (a :: List Co) (b :: List Co) -> Maybe (a :~: b)
eqCos [] [] = Just Refl
eqCos (a : as) (b : bs) = case eqCo a b of
    Just Refl -> case eqCos as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCos _ _ = Nothing

-- | 'eqTy' for Expr.
eqE :: foreach (a :: Expr) (b :: Expr) -> Maybe (a :~: b)
eqE (EVar x) (EVar y) = case decEqNat x y of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqE (ELam a0 a1) (ELam b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ELamR a0 a1) (ELamR b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EApp a0 a1) (EApp b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ETLam a0 a1) (ETLam b0 b1) = case eqKind a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ETApp a0 a1) (ETApp b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoLam a0 a1 a2) (ECoLam b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoApp a0 a1) (ECoApp b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECast a0 a1) (ECast b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECon a0 a1 a2 a3 a4 a5 a6) (ECon b0 b1 b2 b3 b4 b5 b6) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> case eqTags a3 b3 of
                Just Refl -> case eqTys a4 b4 of
                    Just Refl -> case eqCos a5 b5 of
                        Just Refl -> case eqEs a6 b6 of
                            Just Refl -> Just Refl
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqE (ECase a0 a1 a2) (ECase b0 b1 b2) = case eqE a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqEs a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECaseR a0 a1 a2 a3 a4) (ECaseR b0 b1 b2 b3 b4) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> case eqCo a2 b2 of
            Just Refl -> case eqTy a3 b3 of
                Just Refl -> case eqEs a4 b4 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ELet a0 a1 a2) (ELet b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EFix a0 a1) (EFix b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ETy a0) (ETy b0) = case eqTy a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE (EAbsurd a0 a1) (EAbsurd b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE _ _ = Nothing

-- | 'eqTy' for List Expr.
eqEs :: foreach (a :: List Expr) (b :: List Expr) -> Maybe (a :~: b)
eqEs [] [] = Just Refl
eqEs (a : as) (b : bs) = case eqE a b of
    Just Refl -> case eqEs as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqEs _ _ = Nothing
