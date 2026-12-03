{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Scope bounds for the kinds, types, coercions and expressions of the
second kernel. @ScopedTy d n t@ says that every free type or term variable
in @t@ is strictly below @n@ and every free coercion variable is strictly
below @d@.

scripts/gen-dep-fresh.py generates this module (argument @scoped@) from
the table of the constructors.
-}
module DHCore.Dep.Scoped (
    ScopedK (..),
    ScopedTy (..),
    ScopedTys (..),
    ScopedCo (..),
    ScopedCos (..),
    ScopedRCo (..),
    ScopedRArg (..),
    ScopedRArgs (..),
    ScopedE (..),
    ScopedEs (..),
    checkScopedK,
    checkScopedTy,
    checkScopedTys,
    checkScopedCo,
    checkScopedCos,
    checkScopedRCo,
    checkScopedRArg,
    checkScopedRArgs,
    checkScopedE,
    checkScopedEs,
    scopedKSize,
    scopedTySize,
    scopedTysSize,
    scopedCoSize,
    scopedCosSize,
    scopedRCoSize,
    scopedRArgSize,
    scopedRArgsSize,
    scopedESize,
    scopedEsSize,
) where

import DHCore.Arith (LE (..), LTNat, ltZeroSucc)
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Decide @x < n@.
decLtNat :: foreach (x :: Nat) (n :: Nat) -> Maybe (LTNat x n)
decLtNat _ Zero = Nothing
decLtNat Zero (Succ _) = Just ltZeroSucc
decLtNat (Succ x) (Succ n) = case decLtNat x n of
    Just le -> Just (LESucc le)
    Nothing -> Nothing

-- | Force an order proof.
leSize :: LE a b -> Int
leSize LEZero = 1
leSize (LESucc l) = 1 + leSize l

-- | Scope bound for Kind: type/term variables below @n@, coercion variables below @d@.
type ScopedK :: Nat -> Nat -> Kind -> Type
data ScopedK d n t where
    SKKType :: ScopedK d n KType
    SKKTy :: ScopedTy d n a0 -> ScopedK d n (KTy a0)
    SKKFun :: ScopedTy d n a0 -> ScopedK d n a1 -> ScopedK (Succ d) (Succ n) a2 -> ScopedK d n (KFun a0 a1 a2)

-- | Scope bound for Ty: type/term variables below @n@, coercion variables below @d@.
type ScopedTy :: Nat -> Nat -> Ty -> Type
data ScopedTy d n t where
    STyVar :: LTNat x n -> ScopedTy d n (TVar x)
    STyTMatchability :: ScopedTy d n TMatchability
    STyTArr :: ScopedTy d n a0 -> ScopedTy d n a1 -> ScopedTy d n a2 -> ScopedTy d n (TArr a0 a1 a2)
    STyTAll :: ScopedTy d n a0 -> ScopedK d n a1 -> ScopedTy (Succ d) (Succ n) a2 -> ScopedTy d n (TAll a0 a1 a2)
    STyTExists :: ScopedK d n a1 -> ScopedTy (Succ d) (Succ n) a2 -> ScopedTy d n (TExists a0 a1 a2)
    STyTPi :: ScopedTy d n a0 -> ScopedTy (Succ d) (Succ n) a1 -> ScopedTy d n (TPi a0 a1)
    STyTCoArr :: ScopedTy d n a0 -> ScopedTy d n a1 -> ScopedTy (Succ d) (Succ n) a2 -> ScopedTy d n (TCoArr a0 a1 a2)
    STyTCon :: ScopedTy d n (TCon a0)
    STyTApp :: ScopedTy d n a0 -> ScopedTy d n a1 -> ScopedTy d n (TApp a0 a1)
    STyTCast :: ScopedTy d n a0 -> ScopedRCo d n a1 -> ScopedTy d n (TCast a0 a1)
    STyTPro :: ScopedTys d n a2 -> ScopedTys d n a3 -> ScopedTy d n (TPro a0 a1 a2 a3)
    STyTTm :: ScopedE d n a0 -> ScopedTy d n (TTm a0)

-- | Scope bound for List Ty: type/term variables below @n@, coercion variables below @d@.
type ScopedTys :: Nat -> Nat -> List Ty -> Type
data ScopedTys d n t where
    STysNil :: ScopedTys d n []
    STysCons :: ScopedTy d n a -> ScopedTys d n as -> ScopedTys d n (a : as)

-- | Scope bound for Co: type/term variables below @n@, coercion variables below @d@.
type ScopedCo :: Nat -> Nat -> Co -> Type
data ScopedCo d n t where
    SCoVar :: LTNat x d -> ScopedCo d n (CoVar x)
    SCoCoRefl :: ScopedTy d n a0 -> ScopedCo d n (CoRefl a0)
    SCoCoSym :: ScopedCo d n a0 -> ScopedCo d n (CoSym a0)
    SCoCoTrans :: ScopedCo d n a0 -> ScopedCo d n a1 -> ScopedCo d n (CoTrans a0 a1)
    SCoCoCon :: ScopedCos d n a1 -> ScopedCo d n (CoCon a0 a1)
    SCoCoApp :: ScopedCo d n a0 -> ScopedCo d n a1 -> ScopedCo d n (CoApp a0 a1)
    SCoCoAppL :: ScopedCo d n a0 -> ScopedCo d n (CoAppL a0)
    SCoCoAppR :: ScopedCo d n a0 -> ScopedCo d n (CoAppR a0)
    SCoCoPro :: ScopedTys d n a2 -> ScopedCos d n a3 -> ScopedCo d n (CoPro a0 a1 a2 a3)
    SCoCoStep :: ScopedE d n a0 -> ScopedE d n a1 -> ScopedCo d n (CoStep a0 a1)
    SCoCoNth :: ScopedCo d n a1 -> ScopedCo d n (CoNth a0 a1)
    SCoCoField :: ScopedTys d n a2 -> ScopedCos d n a3 -> ScopedEs d n a4 -> ScopedCo d n a5 -> ScopedCo d n (CoField a0 a1 a2 a3 a4 a5)
    SCoCoCall :: ScopedE d n a0 -> ScopedCos d n a1 -> ScopedCo d n (CoCall a0 a1)
    SCoCoFieldR :: ScopedTys d n a2 -> ScopedCos d n a3 -> ScopedEs d n a4 -> ScopedRCo d n a5 -> ScopedCo d n (CoFieldR a0 a1 a2 a3 a4 a5)
    SCoCoCoArrL :: ScopedRCo d n a0 -> ScopedCo d n (CoCoArrL a0)
    SCoCoCoArrR :: ScopedRCo d n a0 -> ScopedCo d n (CoCoArrR a0)
    SCoCoAllDom :: ScopedRCo d n a0 -> ScopedCo d n (CoAllDom a0)
    SCoCoArr :: ScopedTy d n a0 -> ScopedCo d n a1 -> ScopedCo d n a2 -> ScopedCo d n (CoArr a0 a1 a2)
    SCoCoAll :: ScopedTy d n a0 -> ScopedK d n a1 -> ScopedCo (Succ d) (Succ n) a2 -> ScopedCo d n (CoAll a0 a1 a2)
    SCoCoExists :: ScopedCo d n a1 -> ScopedCo d n (CoExists a0 a1)
    SCoCoPi :: ScopedTy d n a0 -> ScopedCo (Succ d) (Succ n) a1 -> ScopedCo d n (CoPi a0 a1)
    SCoCoPiD :: ScopedCo d n a0 -> ScopedCo (Succ d) (Succ n) a1 -> ScopedCo d n (CoPiD a0 a1)
    SCoCoPiDom :: ScopedCo d n a0 -> ScopedCo d n (CoPiDom a0)
    SCoCoDom :: ScopedCo d n a0 -> ScopedCo d n (CoDom a0)
    SCoCoCod :: ScopedCo d n a0 -> ScopedCo d n (CoCod a0)
    SCoCoInst :: ScopedCo d n a0 -> ScopedTy d n a1 -> ScopedCo d n (CoInst a0 a1)
    SCoCoGRefl :: ScopedTy d n a0 -> ScopedCo d n a1 -> ScopedCo d n (CoGRefl a0 a1)

-- | Scope bound for List Co: type/term variables below @n@, coercion variables below @d@.
type ScopedCos :: Nat -> Nat -> List Co -> Type
data ScopedCos d n t where
    SCosNil :: ScopedCos d n []
    SCosCons :: ScopedCo d n a -> ScopedCos d n as -> ScopedCos d n (a : as)

-- | Scope bound for RCo: type/term variables below @n@, coercion variables below @d@.
type ScopedRCo :: Nat -> Nat -> RCo -> Type
data ScopedRCo d n t where
    SRCoRCoRefl :: ScopedTy d n a0 -> ScopedRCo d n (RCoRefl a0)
    SRCoRCoSym :: ScopedRCo d n a0 -> ScopedRCo d n (RCoSym a0)
    SRCoRCoTrans :: ScopedRCo d n a0 -> ScopedRCo d n a1 -> ScopedRCo d n (RCoTrans a0 a1)
    SRCoRCoSub :: ScopedCo d n a0 -> ScopedRCo d n (RCoSub a0)
    SRCoRCoNew :: ScopedTys d n a1 -> ScopedRCo d n (RCoNew a0 a1)
    SRCoRCoArr :: ScopedTy d n a0 -> ScopedRCo d n a1 -> ScopedRCo d n a2 -> ScopedRCo d n (RCoArr a0 a1 a2)
    SRCoRCoAll :: ScopedTy d n a0 -> ScopedK d n a1 -> ScopedRCo (Succ d) (Succ n) a2 -> ScopedRCo d n (RCoAll a0 a1 a2)
    SRCoRCoExists :: ScopedRCo d n a1 -> ScopedRCo d n (RCoExists a0 a1)
    SRCoRCoPi :: ScopedTy d n a0 -> ScopedRCo (Succ d) (Succ n) a1 -> ScopedRCo d n (RCoPi a0 a1)
    SRCoRCoPiD :: ScopedRCo d n a0 -> ScopedRCo (Succ d) (Succ n) a1 -> ScopedRCo d n (RCoPiD a0 a1)
    SRCoRCoCon :: ScopedRArgs d n a1 -> ScopedRCo d n (RCoCon a0 a1)
    SRCoRCoApp :: ScopedRCo d n a0 -> ScopedCo d n a1 -> ScopedRCo d n (RCoApp a0 a1)
    SRCoRCoDom :: ScopedRCo d n a0 -> ScopedRCo d n (RCoDom a0)
    SRCoRCoCod :: ScopedRCo d n a0 -> ScopedRCo d n (RCoCod a0)
    SRCoRCoInst :: ScopedRCo d n a0 -> ScopedTy d n a1 -> ScopedRCo d n (RCoInst a0 a1)
    SRCoRCoInstK :: ScopedRCo d n a0 -> ScopedTy d n a1 -> ScopedRCo d n (RCoInstK a0 a1)
    SRCoRCoInstArr :: ScopedRCo d n a0 -> ScopedTy d n a1 -> ScopedRCo d n (RCoInstArr a0 a1)
    SRCoRCoPiDom :: ScopedRCo d n a0 -> ScopedRCo d n (RCoPiDom a0)
    SRCoRCoInstR :: ScopedRCo d n a0 -> ScopedE d n a1 -> ScopedRCo d n (RCoInstR a0 a1)
    SRCoRCoCoInst :: ScopedRCo d n a0 -> ScopedCo d n a1 -> ScopedRCo d n (RCoCoInst a0 a1)
    SRCoRCoField :: ScopedTys d n a2 -> ScopedCos d n a3 -> ScopedEs d n a4 -> ScopedRCo d n a5 -> ScopedRCo d n (RCoField a0 a1 a2 a3 a4 a5)

-- | Scope bound for RArg: type/term variables below @n@, coercion variables below @d@.
type ScopedRArg :: Nat -> Nat -> RArg -> Type
data ScopedRArg d n t where
    SRArgRANom :: ScopedCo d n a0 -> ScopedRArg d n (RANom a0)
    SRArgRARep :: ScopedRCo d n a0 -> ScopedRArg d n (RARep a0)
    SRArgRAPhant :: ScopedTy d n a0 -> ScopedTy d n a1 -> ScopedRArg d n (RAPhant a0 a1)

-- | Scope bound for List RArg: type/term variables below @n@, coercion variables below @d@.
type ScopedRArgs :: Nat -> Nat -> List RArg -> Type
data ScopedRArgs d n t where
    SRArgsNil :: ScopedRArgs d n []
    SRArgsCons :: ScopedRArg d n a -> ScopedRArgs d n as -> ScopedRArgs d n (a : as)

-- | Scope bound for Expr: type/term variables below @n@, coercion variables below @d@.
type ScopedE :: Nat -> Nat -> Expr -> Type
data ScopedE d n t where
    SEVar :: LTNat x n -> ScopedE d n (EVar x)
    SEEMatch :: ScopedE d n (EMatch a0)
    SEELam :: ScopedTy d n a0 -> ScopedE (Succ d) (Succ n) a1 -> ScopedE d n (ELam a0 a1)
    SEELamR :: ScopedTy d n a0 -> ScopedE (Succ d) (Succ n) a1 -> ScopedE d n (ELamR a0 a1)
    SEEApp :: ScopedE d n a0 -> ScopedE d n a1 -> ScopedE d n (EApp a0 a1)
    SEETLam :: ScopedK d n a0 -> ScopedE (Succ d) (Succ n) a1 -> ScopedE d n (ETLam a0 a1)
    SEETApp :: ScopedE d n a0 -> ScopedTy d n a1 -> ScopedE d n (ETApp a0 a1)
    SEECoLam :: ScopedTy d n a0 -> ScopedTy d n a1 -> ScopedE (Succ d) (Succ n) a2 -> ScopedE d n (ECoLam a0 a1 a2)
    SEEPack :: ScopedTy d n a0 -> ScopedTy d n a1 -> ScopedE d n a2 -> ScopedE d n (EPack a0 a1 a2)
    SEEUnpackPack :: ScopedTy d n a0 -> ScopedTy d n a1 -> ScopedE d n a2 -> ScopedE (Succ (Succ d)) (Succ (Succ n)) a3 -> ScopedE d n (EUnpackPack a0 a1 a2 a3)
    SEECoApp :: ScopedE d n a0 -> ScopedCo d n a1 -> ScopedE d n (ECoApp a0 a1)
    SEECast :: ScopedE d n a0 -> ScopedCo d n a1 -> ScopedE d n (ECast a0 a1)
    SEECastR :: ScopedE d n a0 -> ScopedRCo d n a1 -> ScopedE d n (ECastR a0 a1)
    SEECon :: ScopedTys d n a2 -> ScopedTys d n a4 -> ScopedCos d n a5 -> ScopedEs d n a6 -> ScopedE d n (ECon a0 a1 a2 a3 a4 a5 a6)
    SEECase :: ScopedE d n a0 -> ScopedTy d n a1 -> ScopedEs d n a2 -> ScopedE d n (ECase a0 a1 a2)
    SEECaseMatch :: ScopedE d n a0 -> ScopedTy d n a1 -> ScopedE d n a2 -> ScopedE d n a3 -> ScopedE d n (ECaseMatch a0 a1 a2 a3)
    SEECaseR :: ScopedTy d n a0 -> ScopedE d n a1 -> ScopedCo d n a2 -> ScopedTy d n a3 -> ScopedEs d n a4 -> ScopedE d n (ECaseR a0 a1 a2 a3 a4)
    SEELet :: ScopedTy d n a0 -> ScopedE d n a1 -> ScopedE (Succ d) (Succ n) a2 -> ScopedE d n (ELet a0 a1 a2)
    SEEFix :: ScopedTy d n a0 -> ScopedE (Succ d) (Succ n) a1 -> ScopedE d n (EFix a0 a1)
    SEETy :: ScopedTy d n a0 -> ScopedE d n (ETy a0)
    SEEAbsurd :: ScopedTy d n a0 -> ScopedCo d n a1 -> ScopedE d n (EAbsurd a0 a1)

-- | Scope bound for List Expr: type/term variables below @n@, coercion variables below @d@.
type ScopedEs :: Nat -> Nat -> List Expr -> Type
data ScopedEs d n t where
    SEsNil :: ScopedEs d n []
    SEsCons :: ScopedE d n a -> ScopedEs d n as -> ScopedEs d n (a : as)

-- | Decide 'ScopedK'.
checkScopedK :: foreach (d :: Nat) (n :: Nat) (t :: Kind) -> Maybe (ScopedK d n t)
checkScopedK _ _ KType = Just SKKType
checkScopedK d n (KTy a0) = case checkScopedTy d n a0 of
    Just p0 -> Just (SKKTy p0)
    Nothing -> Nothing
checkScopedK d n (KFun a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedK d n a1 of
        Just p1 -> case checkScopedK (Succ d) (Succ n) a2 of
            Just p2 -> Just (((SKKFun p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'ScopedTy'.
checkScopedTy :: foreach (d :: Nat) (n :: Nat) (t :: Ty) -> Maybe (ScopedTy d n t)
checkScopedTy d n (TVar x) = case decLtNat x n of
    Just lt -> Just (STyVar lt)
    Nothing -> Nothing
checkScopedTy _ _ TMatchability = Just STyTMatchability
checkScopedTy d n (TArr a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> case checkScopedTy d n a2 of
            Just p2 -> Just (((STyTArr p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedTy d n (TAll a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedK d n a1 of
        Just p1 -> case checkScopedTy (Succ d) (Succ n) a2 of
            Just p2 -> Just (((STyTAll p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedTy d n (TExists _ a1 a2) = case checkScopedK d n a1 of
    Just p1 -> case checkScopedTy (Succ d) (Succ n) a2 of
        Just p2 -> Just ((STyTExists p1) p2)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedTy d n (TPi a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedTy (Succ d) (Succ n) a1 of
        Just p1 -> Just ((STyTPi p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedTy d n (TCoArr a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> case checkScopedTy (Succ d) (Succ n) a2 of
            Just p2 -> Just (((STyTCoArr p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedTy _ _ (TCon _) = Just STyTCon
checkScopedTy d n (TApp a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> Just ((STyTApp p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedTy d n (TCast a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedRCo d n a1 of
        Just p1 -> Just ((STyTCast p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedTy d n (TPro _ _ a2 a3) = case checkScopedTys d n a2 of
    Just p2 -> case checkScopedTys d n a3 of
        Just p3 -> Just ((STyTPro p2) p3)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedTy d n (TTm a0) = case checkScopedE d n a0 of
    Just p0 -> Just (STyTTm p0)
    Nothing -> Nothing

-- | Decide 'ScopedTys'.
checkScopedTys :: foreach (d :: Nat) (n :: Nat) (t :: List Ty) -> Maybe (ScopedTys d n t)
checkScopedTys _ _ [] = Just STysNil
checkScopedTys d n (a : as) = case checkScopedTy d n a of
    Just pa -> case checkScopedTys d n as of
        Just pas -> Just ((STysCons pa) pas)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'ScopedCo'.
checkScopedCo :: foreach (d :: Nat) (n :: Nat) (t :: Co) -> Maybe (ScopedCo d n t)
checkScopedCo d n (CoVar x) = case decLtNat x d of
    Just lt -> Just (SCoVar lt)
    Nothing -> Nothing
checkScopedCo d n (CoRefl a0) = case checkScopedTy d n a0 of
    Just p0 -> Just (SCoCoRefl p0)
    Nothing -> Nothing
checkScopedCo d n (CoSym a0) = case checkScopedCo d n a0 of
    Just p0 -> Just (SCoCoSym p0)
    Nothing -> Nothing
checkScopedCo d n (CoTrans a0 a1) = case checkScopedCo d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> Just ((SCoCoTrans p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoCon _ a1) = case checkScopedCos d n a1 of
    Just p1 -> Just (SCoCoCon p1)
    Nothing -> Nothing
checkScopedCo d n (CoApp a0 a1) = case checkScopedCo d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> Just ((SCoCoApp p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoAppL a0) = case checkScopedCo d n a0 of
    Just p0 -> Just (SCoCoAppL p0)
    Nothing -> Nothing
checkScopedCo d n (CoAppR a0) = case checkScopedCo d n a0 of
    Just p0 -> Just (SCoCoAppR p0)
    Nothing -> Nothing
checkScopedCo d n (CoPro _ _ a2 a3) = case checkScopedTys d n a2 of
    Just p2 -> case checkScopedCos d n a3 of
        Just p3 -> Just ((SCoCoPro p2) p3)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoStep a0 a1) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedE d n a1 of
        Just p1 -> Just ((SCoCoStep p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoNth _ a1) = case checkScopedCo d n a1 of
    Just p1 -> Just (SCoCoNth p1)
    Nothing -> Nothing
checkScopedCo d n (CoField _ _ a2 a3 a4 a5) = case checkScopedTys d n a2 of
    Just p2 -> case checkScopedCos d n a3 of
        Just p3 -> case checkScopedEs d n a4 of
            Just p4 -> case checkScopedCo d n a5 of
                Just p5 -> Just ((((SCoCoField p2) p3) p4) p5)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoCall a0 a1) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedCos d n a1 of
        Just p1 -> Just ((SCoCoCall p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoFieldR _ _ a2 a3 a4 a5) = case checkScopedTys d n a2 of
    Just p2 -> case checkScopedCos d n a3 of
        Just p3 -> case checkScopedEs d n a4 of
            Just p4 -> case checkScopedRCo d n a5 of
                Just p5 -> Just ((((SCoCoFieldR p2) p3) p4) p5)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoCoArrL a0) = case checkScopedRCo d n a0 of
    Just p0 -> Just (SCoCoCoArrL p0)
    Nothing -> Nothing
checkScopedCo d n (CoCoArrR a0) = case checkScopedRCo d n a0 of
    Just p0 -> Just (SCoCoCoArrR p0)
    Nothing -> Nothing
checkScopedCo d n (CoAllDom a0) = case checkScopedRCo d n a0 of
    Just p0 -> Just (SCoCoAllDom p0)
    Nothing -> Nothing
checkScopedCo d n (CoArr a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> case checkScopedCo d n a2 of
            Just p2 -> Just (((SCoCoArr p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoAll a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedK d n a1 of
        Just p1 -> case checkScopedCo (Succ d) (Succ n) a2 of
            Just p2 -> Just (((SCoCoAll p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoExists _ a1) = case checkScopedCo d n a1 of
    Just p1 -> Just (SCoCoExists p1)
    Nothing -> Nothing
checkScopedCo d n (CoPi a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedCo (Succ d) (Succ n) a1 of
        Just p1 -> Just ((SCoCoPi p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoPiD a0 a1) = case checkScopedCo d n a0 of
    Just p0 -> case checkScopedCo (Succ d) (Succ n) a1 of
        Just p1 -> Just ((SCoCoPiD p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoPiDom a0) = case checkScopedCo d n a0 of
    Just p0 -> Just (SCoCoPiDom p0)
    Nothing -> Nothing
checkScopedCo d n (CoDom a0) = case checkScopedCo d n a0 of
    Just p0 -> Just (SCoCoDom p0)
    Nothing -> Nothing
checkScopedCo d n (CoCod a0) = case checkScopedCo d n a0 of
    Just p0 -> Just (SCoCoCod p0)
    Nothing -> Nothing
checkScopedCo d n (CoInst a0 a1) = case checkScopedCo d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> Just ((SCoCoInst p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedCo d n (CoGRefl a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> Just ((SCoCoGRefl p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'ScopedCos'.
checkScopedCos :: foreach (d :: Nat) (n :: Nat) (t :: List Co) -> Maybe (ScopedCos d n t)
checkScopedCos _ _ [] = Just SCosNil
checkScopedCos d n (a : as) = case checkScopedCo d n a of
    Just pa -> case checkScopedCos d n as of
        Just pas -> Just ((SCosCons pa) pas)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'ScopedRCo'.
checkScopedRCo :: foreach (d :: Nat) (n :: Nat) (t :: RCo) -> Maybe (ScopedRCo d n t)
checkScopedRCo d n (RCoRefl a0) = case checkScopedTy d n a0 of
    Just p0 -> Just (SRCoRCoRefl p0)
    Nothing -> Nothing
checkScopedRCo d n (RCoSym a0) = case checkScopedRCo d n a0 of
    Just p0 -> Just (SRCoRCoSym p0)
    Nothing -> Nothing
checkScopedRCo d n (RCoTrans a0 a1) = case checkScopedRCo d n a0 of
    Just p0 -> case checkScopedRCo d n a1 of
        Just p1 -> Just ((SRCoRCoTrans p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoSub a0) = case checkScopedCo d n a0 of
    Just p0 -> Just (SRCoRCoSub p0)
    Nothing -> Nothing
checkScopedRCo d n (RCoNew _ a1) = case checkScopedTys d n a1 of
    Just p1 -> Just (SRCoRCoNew p1)
    Nothing -> Nothing
checkScopedRCo d n (RCoArr a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedRCo d n a1 of
        Just p1 -> case checkScopedRCo d n a2 of
            Just p2 -> Just (((SRCoRCoArr p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoAll a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedK d n a1 of
        Just p1 -> case checkScopedRCo (Succ d) (Succ n) a2 of
            Just p2 -> Just (((SRCoRCoAll p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoExists _ a1) = case checkScopedRCo d n a1 of
    Just p1 -> Just (SRCoRCoExists p1)
    Nothing -> Nothing
checkScopedRCo d n (RCoPi a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedRCo (Succ d) (Succ n) a1 of
        Just p1 -> Just ((SRCoRCoPi p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoPiD a0 a1) = case checkScopedRCo d n a0 of
    Just p0 -> case checkScopedRCo (Succ d) (Succ n) a1 of
        Just p1 -> Just ((SRCoRCoPiD p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoCon _ a1) = case checkScopedRArgs d n a1 of
    Just p1 -> Just (SRCoRCoCon p1)
    Nothing -> Nothing
checkScopedRCo d n (RCoApp a0 a1) = case checkScopedRCo d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> Just ((SRCoRCoApp p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoDom a0) = case checkScopedRCo d n a0 of
    Just p0 -> Just (SRCoRCoDom p0)
    Nothing -> Nothing
checkScopedRCo d n (RCoCod a0) = case checkScopedRCo d n a0 of
    Just p0 -> Just (SRCoRCoCod p0)
    Nothing -> Nothing
checkScopedRCo d n (RCoInst a0 a1) = case checkScopedRCo d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> Just ((SRCoRCoInst p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoInstK a0 a1) = case checkScopedRCo d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> Just ((SRCoRCoInstK p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoInstArr a0 a1) = case checkScopedRCo d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> Just ((SRCoRCoInstArr p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoPiDom a0) = case checkScopedRCo d n a0 of
    Just p0 -> Just (SRCoRCoPiDom p0)
    Nothing -> Nothing
checkScopedRCo d n (RCoInstR a0 a1) = case checkScopedRCo d n a0 of
    Just p0 -> case checkScopedE d n a1 of
        Just p1 -> Just ((SRCoRCoInstR p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoCoInst a0 a1) = case checkScopedRCo d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> Just ((SRCoRCoCoInst p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedRCo d n (RCoField _ _ a2 a3 a4 a5) = case checkScopedTys d n a2 of
    Just p2 -> case checkScopedCos d n a3 of
        Just p3 -> case checkScopedEs d n a4 of
            Just p4 -> case checkScopedRCo d n a5 of
                Just p5 -> Just ((((SRCoRCoField p2) p3) p4) p5)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'ScopedRArg'.
checkScopedRArg :: foreach (d :: Nat) (n :: Nat) (t :: RArg) -> Maybe (ScopedRArg d n t)
checkScopedRArg d n (RANom a0) = case checkScopedCo d n a0 of
    Just p0 -> Just (SRArgRANom p0)
    Nothing -> Nothing
checkScopedRArg d n (RARep a0) = case checkScopedRCo d n a0 of
    Just p0 -> Just (SRArgRARep p0)
    Nothing -> Nothing
checkScopedRArg d n (RAPhant a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> Just ((SRArgRAPhant p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'ScopedRArgs'.
checkScopedRArgs :: foreach (d :: Nat) (n :: Nat) (t :: List RArg) -> Maybe (ScopedRArgs d n t)
checkScopedRArgs _ _ [] = Just SRArgsNil
checkScopedRArgs d n (a : as) = case checkScopedRArg d n a of
    Just pa -> case checkScopedRArgs d n as of
        Just pas -> Just ((SRArgsCons pa) pas)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'ScopedE'.
checkScopedE :: foreach (d :: Nat) (n :: Nat) (t :: Expr) -> Maybe (ScopedE d n t)
checkScopedE d n (EVar x) = case decLtNat x n of
    Just lt -> Just (SEVar lt)
    Nothing -> Nothing
checkScopedE _ _ (EMatch _) = Just SEEMatch
checkScopedE d n (ELam a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedE (Succ d) (Succ n) a1 of
        Just p1 -> Just ((SEELam p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ELamR a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedE (Succ d) (Succ n) a1 of
        Just p1 -> Just ((SEELamR p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (EApp a0 a1) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedE d n a1 of
        Just p1 -> Just ((SEEApp p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ETLam a0 a1) = case checkScopedK d n a0 of
    Just p0 -> case checkScopedE (Succ d) (Succ n) a1 of
        Just p1 -> Just ((SEETLam p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ETApp a0 a1) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> Just ((SEETApp p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ECoLam a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> case checkScopedE (Succ d) (Succ n) a2 of
            Just p2 -> Just (((SEECoLam p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (EPack a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> case checkScopedE d n a2 of
            Just p2 -> Just (((SEEPack p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (EUnpackPack a0 a1 a2 a3) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> case checkScopedE d n a2 of
            Just p2 -> case checkScopedE (Succ (Succ d)) (Succ (Succ n)) a3 of
                Just p3 -> Just ((((SEEUnpackPack p0) p1) p2) p3)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ECoApp a0 a1) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> Just ((SEECoApp p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ECast a0 a1) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> Just ((SEECast p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ECastR a0 a1) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedRCo d n a1 of
        Just p1 -> Just ((SEECastR p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ECon _ _ a2 _ a4 a5 a6) = case checkScopedTys d n a2 of
    Just p2 -> case checkScopedTys d n a4 of
        Just p4 -> case checkScopedCos d n a5 of
            Just p5 -> case checkScopedEs d n a6 of
                Just p6 -> Just ((((SEECon p2) p4) p5) p6)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ECase a0 a1 a2) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> case checkScopedEs d n a2 of
            Just p2 -> Just (((SEECase p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ECaseMatch a0 a1 a2 a3) = case checkScopedE d n a0 of
    Just p0 -> case checkScopedTy d n a1 of
        Just p1 -> case checkScopedE d n a2 of
            Just p2 -> case checkScopedE d n a3 of
                Just p3 -> Just ((((SEECaseMatch p0) p1) p2) p3)
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ECaseR a0 a1 a2 a3 a4) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedE d n a1 of
        Just p1 -> case checkScopedCo d n a2 of
            Just p2 -> case checkScopedTy d n a3 of
                Just p3 -> case checkScopedEs d n a4 of
                    Just p4 -> Just (((((SEECaseR p0) p1) p2) p3) p4)
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ELet a0 a1 a2) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedE d n a1 of
        Just p1 -> case checkScopedE (Succ d) (Succ n) a2 of
            Just p2 -> Just (((SEELet p0) p1) p2)
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (EFix a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedE (Succ d) (Succ n) a1 of
        Just p1 -> Just ((SEEFix p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing
checkScopedE d n (ETy a0) = case checkScopedTy d n a0 of
    Just p0 -> Just (SEETy p0)
    Nothing -> Nothing
checkScopedE d n (EAbsurd a0 a1) = case checkScopedTy d n a0 of
    Just p0 -> case checkScopedCo d n a1 of
        Just p1 -> Just ((SEEAbsurd p0) p1)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Decide 'ScopedEs'.
checkScopedEs :: foreach (d :: Nat) (n :: Nat) (t :: List Expr) -> Maybe (ScopedEs d n t)
checkScopedEs _ _ [] = Just SEsNil
checkScopedEs d n (a : as) = case checkScopedE d n a of
    Just pa -> case checkScopedEs d n as of
        Just pas -> Just ((SEsCons pa) pas)
        Nothing -> Nothing
    Nothing -> Nothing

-- | Force a 'ScopedK' derivation.
scopedKSize :: ScopedK d n t -> Int
scopedKSize SKKType = 1
scopedKSize (SKKTy p0) = 1 + scopedTySize p0
scopedKSize (SKKFun p0 p1 p2) = 1 + scopedTySize p0 + scopedKSize p1 + scopedKSize p2

-- | Force a 'ScopedTy' derivation.
scopedTySize :: ScopedTy d n t -> Int
scopedTySize (STyVar lt) = 1 + leSize lt
scopedTySize STyTMatchability = 1
scopedTySize (STyTArr p0 p1 p2) = 1 + scopedTySize p0 + scopedTySize p1 + scopedTySize p2
scopedTySize (STyTAll p0 p1 p2) = 1 + scopedTySize p0 + scopedKSize p1 + scopedTySize p2
scopedTySize (STyTExists p1 p2) = 1 + scopedKSize p1 + scopedTySize p2
scopedTySize (STyTPi p0 p1) = 1 + scopedTySize p0 + scopedTySize p1
scopedTySize (STyTCoArr p0 p1 p2) = 1 + scopedTySize p0 + scopedTySize p1 + scopedTySize p2
scopedTySize STyTCon = 1
scopedTySize (STyTApp p0 p1) = 1 + scopedTySize p0 + scopedTySize p1
scopedTySize (STyTCast p0 p1) = 1 + scopedTySize p0 + scopedRCoSize p1
scopedTySize (STyTPro p2 p3) = 1 + scopedTysSize p2 + scopedTysSize p3
scopedTySize (STyTTm p0) = 1 + scopedESize p0

-- | Force a 'ScopedTys' derivation.
scopedTysSize :: ScopedTys d n t -> Int
scopedTysSize STysNil = 1
scopedTysSize (STysCons p ps) = 1 + scopedTySize p + scopedTysSize ps

-- | Force a 'ScopedCo' derivation.
scopedCoSize :: ScopedCo d n t -> Int
scopedCoSize (SCoVar lt) = 1 + leSize lt
scopedCoSize (SCoCoRefl p0) = 1 + scopedTySize p0
scopedCoSize (SCoCoSym p0) = 1 + scopedCoSize p0
scopedCoSize (SCoCoTrans p0 p1) = 1 + scopedCoSize p0 + scopedCoSize p1
scopedCoSize (SCoCoCon p1) = 1 + scopedCosSize p1
scopedCoSize (SCoCoApp p0 p1) = 1 + scopedCoSize p0 + scopedCoSize p1
scopedCoSize (SCoCoAppL p0) = 1 + scopedCoSize p0
scopedCoSize (SCoCoAppR p0) = 1 + scopedCoSize p0
scopedCoSize (SCoCoPro p2 p3) = 1 + scopedTysSize p2 + scopedCosSize p3
scopedCoSize (SCoCoStep p0 p1) = 1 + scopedESize p0 + scopedESize p1
scopedCoSize (SCoCoNth p1) = 1 + scopedCoSize p1
scopedCoSize (SCoCoField p2 p3 p4 p5) = 1 + scopedTysSize p2 + scopedCosSize p3 + scopedEsSize p4 + scopedCoSize p5
scopedCoSize (SCoCoCall p0 p1) = 1 + scopedESize p0 + scopedCosSize p1
scopedCoSize (SCoCoFieldR p2 p3 p4 p5) = 1 + scopedTysSize p2 + scopedCosSize p3 + scopedEsSize p4 + scopedRCoSize p5
scopedCoSize (SCoCoCoArrL p0) = 1 + scopedRCoSize p0
scopedCoSize (SCoCoCoArrR p0) = 1 + scopedRCoSize p0
scopedCoSize (SCoCoAllDom p0) = 1 + scopedRCoSize p0
scopedCoSize (SCoCoArr p0 p1 p2) = 1 + scopedTySize p0 + scopedCoSize p1 + scopedCoSize p2
scopedCoSize (SCoCoAll p0 p1 p2) = 1 + scopedTySize p0 + scopedKSize p1 + scopedCoSize p2
scopedCoSize (SCoCoExists p1) = 1 + scopedCoSize p1
scopedCoSize (SCoCoPi p0 p1) = 1 + scopedTySize p0 + scopedCoSize p1
scopedCoSize (SCoCoPiD p0 p1) = 1 + scopedCoSize p0 + scopedCoSize p1
scopedCoSize (SCoCoPiDom p0) = 1 + scopedCoSize p0
scopedCoSize (SCoCoDom p0) = 1 + scopedCoSize p0
scopedCoSize (SCoCoCod p0) = 1 + scopedCoSize p0
scopedCoSize (SCoCoInst p0 p1) = 1 + scopedCoSize p0 + scopedTySize p1
scopedCoSize (SCoCoGRefl p0 p1) = 1 + scopedTySize p0 + scopedCoSize p1

-- | Force a 'ScopedCos' derivation.
scopedCosSize :: ScopedCos d n t -> Int
scopedCosSize SCosNil = 1
scopedCosSize (SCosCons p ps) = 1 + scopedCoSize p + scopedCosSize ps

-- | Force a 'ScopedRCo' derivation.
scopedRCoSize :: ScopedRCo d n t -> Int
scopedRCoSize (SRCoRCoRefl p0) = 1 + scopedTySize p0
scopedRCoSize (SRCoRCoSym p0) = 1 + scopedRCoSize p0
scopedRCoSize (SRCoRCoTrans p0 p1) = 1 + scopedRCoSize p0 + scopedRCoSize p1
scopedRCoSize (SRCoRCoSub p0) = 1 + scopedCoSize p0
scopedRCoSize (SRCoRCoNew p1) = 1 + scopedTysSize p1
scopedRCoSize (SRCoRCoArr p0 p1 p2) = 1 + scopedTySize p0 + scopedRCoSize p1 + scopedRCoSize p2
scopedRCoSize (SRCoRCoAll p0 p1 p2) = 1 + scopedTySize p0 + scopedKSize p1 + scopedRCoSize p2
scopedRCoSize (SRCoRCoExists p1) = 1 + scopedRCoSize p1
scopedRCoSize (SRCoRCoPi p0 p1) = 1 + scopedTySize p0 + scopedRCoSize p1
scopedRCoSize (SRCoRCoPiD p0 p1) = 1 + scopedRCoSize p0 + scopedRCoSize p1
scopedRCoSize (SRCoRCoCon p1) = 1 + scopedRArgsSize p1
scopedRCoSize (SRCoRCoApp p0 p1) = 1 + scopedRCoSize p0 + scopedCoSize p1
scopedRCoSize (SRCoRCoDom p0) = 1 + scopedRCoSize p0
scopedRCoSize (SRCoRCoCod p0) = 1 + scopedRCoSize p0
scopedRCoSize (SRCoRCoInst p0 p1) = 1 + scopedRCoSize p0 + scopedTySize p1
scopedRCoSize (SRCoRCoInstK p0 p1) = 1 + scopedRCoSize p0 + scopedTySize p1
scopedRCoSize (SRCoRCoInstArr p0 p1) = 1 + scopedRCoSize p0 + scopedTySize p1
scopedRCoSize (SRCoRCoPiDom p0) = 1 + scopedRCoSize p0
scopedRCoSize (SRCoRCoInstR p0 p1) = 1 + scopedRCoSize p0 + scopedESize p1
scopedRCoSize (SRCoRCoCoInst p0 p1) = 1 + scopedRCoSize p0 + scopedCoSize p1
scopedRCoSize (SRCoRCoField p2 p3 p4 p5) = 1 + scopedTysSize p2 + scopedCosSize p3 + scopedEsSize p4 + scopedRCoSize p5

-- | Force a 'ScopedRArg' derivation.
scopedRArgSize :: ScopedRArg d n t -> Int
scopedRArgSize (SRArgRANom p0) = 1 + scopedCoSize p0
scopedRArgSize (SRArgRARep p0) = 1 + scopedRCoSize p0
scopedRArgSize (SRArgRAPhant p0 p1) = 1 + scopedTySize p0 + scopedTySize p1

-- | Force a 'ScopedRArgs' derivation.
scopedRArgsSize :: ScopedRArgs d n t -> Int
scopedRArgsSize SRArgsNil = 1
scopedRArgsSize (SRArgsCons p ps) = 1 + scopedRArgSize p + scopedRArgsSize ps

-- | Force a 'ScopedE' derivation.
scopedESize :: ScopedE d n t -> Int
scopedESize (SEVar lt) = 1 + leSize lt
scopedESize SEEMatch = 1
scopedESize (SEELam p0 p1) = 1 + scopedTySize p0 + scopedESize p1
scopedESize (SEELamR p0 p1) = 1 + scopedTySize p0 + scopedESize p1
scopedESize (SEEApp p0 p1) = 1 + scopedESize p0 + scopedESize p1
scopedESize (SEETLam p0 p1) = 1 + scopedKSize p0 + scopedESize p1
scopedESize (SEETApp p0 p1) = 1 + scopedESize p0 + scopedTySize p1
scopedESize (SEECoLam p0 p1 p2) = 1 + scopedTySize p0 + scopedTySize p1 + scopedESize p2
scopedESize (SEEPack p0 p1 p2) = 1 + scopedTySize p0 + scopedTySize p1 + scopedESize p2
scopedESize (SEEUnpackPack p0 p1 p2 p3) = 1 + scopedTySize p0 + scopedTySize p1 + scopedESize p2 + scopedESize p3
scopedESize (SEECoApp p0 p1) = 1 + scopedESize p0 + scopedCoSize p1
scopedESize (SEECast p0 p1) = 1 + scopedESize p0 + scopedCoSize p1
scopedESize (SEECastR p0 p1) = 1 + scopedESize p0 + scopedRCoSize p1
scopedESize (SEECon p2 p4 p5 p6) = 1 + scopedTysSize p2 + scopedTysSize p4 + scopedCosSize p5 + scopedEsSize p6
scopedESize (SEECase p0 p1 p2) = 1 + scopedESize p0 + scopedTySize p1 + scopedEsSize p2
scopedESize (SEECaseMatch p0 p1 p2 p3) = 1 + scopedESize p0 + scopedTySize p1 + scopedESize p2 + scopedESize p3
scopedESize (SEECaseR p0 p1 p2 p3 p4) = 1 + scopedTySize p0 + scopedESize p1 + scopedCoSize p2 + scopedTySize p3 + scopedEsSize p4
scopedESize (SEELet p0 p1 p2) = 1 + scopedTySize p0 + scopedESize p1 + scopedESize p2
scopedESize (SEEFix p0 p1) = 1 + scopedTySize p0 + scopedESize p1
scopedESize (SEETy p0) = 1 + scopedTySize p0
scopedESize (SEEAbsurd p0 p1) = 1 + scopedTySize p0 + scopedCoSize p1

-- | Force a 'ScopedEs' derivation.
scopedEsSize :: ScopedEs d n t -> Int
scopedEsSize SEsNil = 1
scopedEsSize (SEsCons p ps) = 1 + scopedESize p + scopedEsSize ps
