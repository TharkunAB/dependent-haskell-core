{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Syntactic equality of the kinds, types, coercions and expressions of the
second kernel, with evidence. The checker of "DHCore.Dep.Check" uses it.

scripts/gen-dep.hs eq generates this module from the
table of the constructors.
-}
module DHCore.Dep.Eq (
    eqKind,
    eqMatchFlag (..),
    eqRetVis (..),
    eqTags,
    eqTy,
    eqTys,
    eqCo,
    eqCos,
    eqRCo,
    eqRArg,
    eqRArgs,
    eqE,
    eqEs,
) where

import DHCore.Dep.Prim (eqPrimLit, eqPrimTy, eqUnliftedRep)
import DHCore.Dep.PrimCase (eqPrimKeys)
import DHCore.Dep.Syntax
import DHCore.Type (decEqNat)
import Data.Decision (Dec (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Syntactic equality of kinds.
eqKind :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)
eqKind = eqK

-- | Syntactic equality of literal matchability flags.
eqRetVis :: foreach (a :: RetVis) (b :: RetVis) -> Maybe (a :~: b)
eqRetVis Required Required = Just Refl
eqRetVis Specified Specified = Just Refl
eqRetVis Inferred Inferred = Just Refl
eqRetVis Dictionary Dictionary = Just Refl
eqRetVis _ _ = Nothing

eqMatchFlag :: foreach (a :: MatchFlag) (b :: MatchFlag) -> Maybe (a :~: b)
eqMatchFlag Matchable Matchable = Just Refl
eqMatchFlag Unmatchable Unmatchable = Just Refl
eqMatchFlag _ _ = Nothing

-- | Syntactic equality of existential flags.
eqExistsFlag :: foreach (a :: ExistsFlag) (b :: ExistsFlag) -> Maybe (a :~: b)
eqExistsFlag ExplicitExists ExplicitExists = Just Refl
eqExistsFlag ImplicitExists ImplicitExists = Just Refl
eqExistsFlag _ _ = Nothing

-- | Syntactic equality of slot tags.
eqTag :: foreach (a :: SlotTag) (b :: SlotTag) -> Maybe (a :~: b)
eqTag TagTy TagTy = Just Refl
eqTag TagTyK TagTyK = Just Refl
eqTag TagTyArr TagTyArr = Just Refl
eqTag TagCo TagCo = Just Refl
eqTag TagTm TagTm = Just Refl
eqTag TagPrim TagPrim = Just Refl
eqTag TagRet TagRet = Just Refl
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

-- | 'eqTy' for Kind.
eqK :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)
eqK KType KType = Just Refl
eqK (KUnboxed a0) (KUnboxed b0) = case eqUnliftedRep a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqK (KTy a0) (KTy b0) = case eqTy a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqK (KFun a0 a1 a2) (KFun b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqKind a1 b1 of
        Just Refl -> case eqKind a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqK _ _ = Nothing

-- | Syntactic equality of types.
eqTy :: foreach (a :: Ty) (b :: Ty) -> Maybe (a :~: b)
eqTy (TVar x) (TVar y) = case decEqNat x y of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqTy TMatchability TMatchability = Just Refl
eqTy (THidden a0) (THidden b0) = case eqE a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TArr a0 a1 a2) (TArr b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TAll a0 a1 a2) (TAll b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqKind a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TExists a0 a1 a2) (TExists b0 b1 b2) = case eqExistsFlag a0 b0 of
    Just Refl -> case eqKind a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TPi a0 a1 a2) (TPi b0 b1 b2) = case eqRetVis a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCoArr a0 a1 a2) (TCoArr b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCoArrR a0 a1 a2) (TCoArrR b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCon a0) (TCon b0) = case decEqNat a0 b0 of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqTy (TFam a0 a1) (TFam b0 b1) = case decEqNat a0 b0 of
    Yes Refl -> case eqTys a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
eqTy (TPrim a0) (TPrim b0) = case eqPrimTy a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TApp a0 a1) (TApp b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCast a0 a1) (TCast b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqRCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCo a0) (TCo b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TPro a0 a1 a2 a3) (TPro b0 b1 b2 b3) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> case eqTys a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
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
eqCo (CoFamily a0 a1 a2 a3) (CoFamily b0 b1 b2 b3) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> case eqTys a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqCo (CoFamilyCong a0 a1) (CoFamilyCong b0 b1) = case decEqNat a0 b0 of
    Yes Refl -> case eqCos a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
eqCo (CoApp a0 a1) (CoApp b0 b1) = case eqCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoAppL a0) (CoAppL b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoAppR a0) (CoAppR b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoPro a0 a1 a2 a3) (CoPro b0 b1 b2 b3) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> case eqCos a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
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
            Just Refl -> case eqRArgs a3 b3 of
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
eqCo (CoCase a0 a1 a2) (CoCase b0 b1 b2) = case eqCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> case eqCos a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoCaseR a0 a1 a2 a3 a4 a5) (CoCaseR b0 b1 b2 b3 b4 b5) = case eqCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> case eqCo a2 b2 of
            Just Refl -> case eqCo a3 b3 of
                Just Refl -> case eqCo a4 b4 of
                    Just Refl -> case eqCos a5 b5 of
                        Just Refl -> Just Refl
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoFieldR a0 a1 a2 a3 a4 a5) (CoFieldR b0 b1 b2 b3 b4 b5) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> case eqRArgs a3 b3 of
                Just Refl -> case eqEs a4 b4 of
                    Just Refl -> case eqRCo a5 b5 of
                        Just Refl -> Just Refl
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqCo (CoCoArrL a0) (CoCoArrL b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoCoArrR a0) (CoCoArrR b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoAllDom a0) (CoAllDom b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoArr a0 a1 a2) (CoArr b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> case eqCo a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoAllIndexDom a0 a1 a2 a3) (CoAllIndexDom b0 b1 b2 b3) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqCo a2 b2 of
            Just Refl -> case eqTy a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoAllFunFlag a0 a1 a2 a3 a4) (CoAllFunFlag b0 b1 b2 b3 b4) = case eqTy a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> case eqKind a2 b2 of
            Just Refl -> case eqKind a3 b3 of
                Just Refl -> case eqTy a4 b4 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoAllFunBody a0 a1 a2 a3 a4) (CoAllFunBody b0 b1 b2 b3 b4) = case eqTy a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> case eqKind a2 b2 of
            Just Refl -> case eqKind a3 b3 of
                Just Refl -> case eqTy a4 b4 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoAll a0 a1 a2) (CoAll b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqKind a1 b1 of
        Just Refl -> case eqCo a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoExists a0 a1) (CoExists b0 b1) = case eqExistsFlag a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoPi a0 a1 a2 a3) (CoPi b0 b1 b2 b3) = case eqRetVis a0 b0 of
    Just Refl -> case eqRetVis a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> case eqCo a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoPiD a0 a1 a2 a3) (CoPiD b0 b1 b2 b3) = case eqRetVis a0 b0 of
    Just Refl -> case eqRetVis a1 b1 of
        Just Refl -> case eqCo a2 b2 of
            Just Refl -> case eqCo a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoPiDom a0) (CoPiDom b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoDom a0) (CoDom b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoCod a0) (CoCod b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqCo (CoInst a0 a1) (CoInst b0 b1) = case eqCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoInstR a0 a1) (CoInstR b0 b1) = case eqCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoCoInst a0 a1 a2) (CoCoInst b0 b1 b2) = case eqCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> case eqCo a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoGRefl a0 a1) (CoGRefl b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqCo (CoGReflFun a0 a1) (CoGReflFun b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqRCo a1 b1 of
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

-- | 'eqTy' for RCo.
eqRCo :: foreach (a :: RCo) (b :: RCo) -> Maybe (a :~: b)
eqRCo (RCoVar x) (RCoVar y) = case decEqNat x y of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqRCo (RCoRefl a0) (RCoRefl b0) = case eqTy a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoReplay a0 a1 a2 a3) (RCoReplay b0 b1 b2 b3) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> case eqE a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoPackPush a0 a1 a2 a3) (RCoPackPush b0 b1 b2 b3) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> case eqRCo a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoSym a0) (RCoSym b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoTrans a0 a1) (RCoTrans b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqRCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoSub a0) (RCoSub b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoNew a0 a1) (RCoNew b0 b1) = case decEqNat a0 b0 of
    Yes Refl -> case eqTys a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
eqRCo (RCoArr a0 a1 a2) (RCoArr b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqRCo a1 b1 of
        Just Refl -> case eqRCo a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoAll a0 a1 a2) (RCoAll b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqKind a1 b1 of
        Just Refl -> case eqRCo a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoExists a0 a1) (RCoExists b0 b1) = case eqExistsFlag a0 b0 of
    Just Refl -> case eqRCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoPi a0 a1 a2 a3) (RCoPi b0 b1 b2 b3) = case eqRetVis a0 b0 of
    Just Refl -> case eqRetVis a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> case eqRCo a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoPiD a0 a1 a2 a3) (RCoPiD b0 b1 b2 b3) = case eqRetVis a0 b0 of
    Just Refl -> case eqRetVis a1 b1 of
        Just Refl -> case eqCo a2 b2 of
            Just Refl -> case eqRCo a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoCon a0 a1) (RCoCon b0 b1) = case decEqNat a0 b0 of
    Yes Refl -> case eqRArgs a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    No _ -> Nothing
eqRCo (RCoApp a0 a1) (RCoApp b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoDom a0) (RCoDom b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoCod a0) (RCoCod b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoInst a0 a1) (RCoInst b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoInstK a0 a1) (RCoInstK b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoInstArr a0 a1) (RCoInstArr b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoFunDom a0) (RCoFunDom b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoFunInst a0 a1) (RCoFunInst b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoPiDom a0) (RCoPiDom b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoInstR a0 a1) (RCoInstR b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoCoInst a0 a1) (RCoCoInst b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoRCoArrL a0) (RCoRCoArrL b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoRCoArrR a0) (RCoRCoArrR b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRCo (RCoRCoInst a0 a1) (RCoRCoInst b0 b1) = case eqRCo a0 b0 of
    Just Refl -> case eqRCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRCo (RCoField a0 a1 a2 a3 a4 a5) (RCoField b0 b1 b2 b3 b4 b5) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> case eqRArgs a3 b3 of
                Just Refl -> case eqEs a4 b4 of
                    Just Refl -> case eqRCo a5 b5 of
                        Just Refl -> Just Refl
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqRCo _ _ = Nothing

-- | 'eqTy' for RArg.
eqRArg :: foreach (a :: RArg) (b :: RArg) -> Maybe (a :~: b)
eqRArg (RANom a0) (RANom b0) = case eqCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRArg (RARep a0) (RARep b0) = case eqRCo a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqRArg (RAPhant a0 a1) (RAPhant b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRArg _ _ = Nothing

-- | 'eqTy' for List RArg.
eqRArgs :: foreach (a :: List RArg) (b :: List RArg) -> Maybe (a :~: b)
eqRArgs [] [] = Just Refl
eqRArgs (a : as) (b : bs) = case eqRArg a b of
    Just Refl -> case eqRArgs as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqRArgs _ _ = Nothing

-- | 'eqTy' for Expr.
eqE :: foreach (a :: Expr) (b :: Expr) -> Maybe (a :~: b)
eqE (EVar x) (EVar y) = case decEqNat x y of
    Yes Refl -> Just Refl
    No _ -> Nothing
eqE (EMatch a0) (EMatch b0) = case eqMatchFlag a0 b0 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE (ELam a0 a1) (ELam b0 b1) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ELamR a0 a1 a2) (ELamR b0 b1 b2) = case eqRetVis a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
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
eqE (ECoLamR a0 a1 a2) (ECoLamR b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EPack a0 a1 a2) (EPack b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EUnpack a0 a1 a2 a3) (EUnpack b0 b1 b2 b3) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> case eqE a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EObservedCase a0 a1 a2 a3 a4) (EObservedCase b0 b1 b2 b3 b4) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> case eqTy a3 b3 of
                Just Refl -> case eqEs a4 b4 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EObservedField a0 a1 a2) (EObservedField b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EPrivateField a0 a1 a2) (EPrivateField b0 b1 b2) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EUnpackNested a0 a1 a2 a3) (EUnpackNested b0 b1 b2 b3) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> case eqEs a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EUnpackCase a0 a1 a2 a3) (EUnpackCase b0 b1 b2 b3) = case eqTy a0 b0 of
    Just Refl -> case eqE a1 b1 of
        Just Refl -> case eqTy a2 b2 of
            Just Refl -> case eqEs a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EUnpackPack a0 a1 a2 a3) (EUnpackPack b0 b1 b2 b3) = case eqTy a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> case eqE a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoApp a0 a1) (ECoApp b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoAppR a0 a1) (ECoAppR b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqRCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECast a0 a1) (ECast b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECastR a0 a1) (ECastR b0 b1) = case eqE a0 b0 of
    Just Refl -> case eqRCo a1 b1 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECon a0 a1 a2 a3 a4 a5 a6) (ECon b0 b1 b2 b3 b4 b5 b6) = case decEqNat a0 b0 of
    Yes Refl -> case decEqNat a1 b1 of
        Yes Refl -> case eqTys a2 b2 of
            Just Refl -> case eqTags a3 b3 of
                Just Refl -> case eqTys a4 b4 of
                    Just Refl -> case eqRArgs a5 b5 of
                        Just Refl -> case eqEs a6 b6 of
                            Just Refl -> Just Refl
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        No _ -> Nothing
    No _ -> Nothing
eqE (ECaseLit a0 a1 a2 a3 a4) (ECaseLit b0 b1 b2 b3 b4) = case eqE a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqPrimKeys a2 b2 of
            Just Refl -> case eqEs a3 b3 of
                Just Refl -> case eqE a4 b4 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECase a0 a1 a2) (ECase b0 b1 b2) = case eqE a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqEs a2 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECaseMatch a0 a1 a2 a3) (ECaseMatch b0 b1 b2 b3) = case eqE a0 b0 of
    Just Refl -> case eqTy a1 b1 of
        Just Refl -> case eqE a2 b2 of
            Just Refl -> case eqE a3 b3 of
                Just Refl -> Just Refl
                Nothing -> Nothing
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
eqE (ELit a0) (ELit b0) = case eqPrimLit a0 b0 of
    Just Refl -> Just Refl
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
