{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Syntactic equality of the kinds, types, coercions and expressions of the
second kernel.

'eqKind', 'eqTy', 'eqTys', 'eqE', and 'eqEs' recurse directly on syntax to
avoid allocating intermediate @Desc4@ trees during type checking. Coercion
equalities delegate to "DHCore.Dep.Desc".
-}
module DHCore.Dep.Eq (
    eqKind,
    eqMatchFlag (..),
    eqRetVis (..),
    eqTermMode (..),
    eqSizeSort (..),
    eqSizeOrdRel (..),
    eqTags,
    eqTy,
    eqTys,
    eqCo,
    eqCos,
    eqKCo,
    eqRCo,
    eqRArg,
    eqRArgs,
    eqSubMultCo,
    eqSizeOrdEv,
    eqSizeSubEv,
    eqE,
    eqEs,
) where

import DHCore.Dep.Desc (eqTm4, eqTms4)
import DHCore.Dep.Prim (PrimLit, eqPrimLit, eqPrimTy, eqUnliftedRep)
import DHCore.Dep.Prim.IntAdd (eqIntWidth)
import DHCore.Dep.Syntax (Co, ExistsFlag (..), Expr (..), KCo, Kind (..), RArg, RCo, SizeOrdEv, SizeSubEv, SubMultCo, Ty (..))
import DHCore.Dep.Syntax.Desc (
    eqMatchFlag (..),
    eqRetVis (..),
    eqSizeOrdRel (..),
    eqSizeSort (..),
    eqSynTag,
    eqTags (..),
    eqTermMode (..),
    toDescCo (..),
    toDescCoInj,
    toDescCos (..),
    toDescCosInj,
    toDescKCo (..),
    toDescKCoInj,
    toDescRArg (..),
    toDescRArgInj,
    toDescRArgs (..),
    toDescRArgsInj,
    toDescRCo (..),
    toDescRCoInj,
    toDescSizeOrd (..),
    toDescSizeOrdInj,
    toDescSizeSub (..),
    toDescSizeSubInj,
    toDescSubMultCo (..),
    toDescSubMultCoInj,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Direct structural equality on hot sorts]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Type checking calls 'eqKind', 'eqTy', and 'eqE' at every application, cast,
and match check. Routing those checks through 'toDescTy' and 'toDescE' builds
two @Tm4@ trees and walks both terms again in 'fromToTy'/'fromToE'. Recursing
directly on 'Kind', 'Ty', and 'Expr' with boolean-reflected 'eqNatMaybe'
eliminates that allocation while keeping coercion equality on the generic
"DHCore.Dep.Desc" path.
-}

-- | Syntactic equality of existential visibility flags.
eqExistsFlag :: foreach (a :: ExistsFlag) (b :: ExistsFlag) -> Maybe (a :~: b)
eqExistsFlag ExplicitExists ExplicitExists = Just Refl
eqExistsFlag ImplicitExists ImplicitExists = Just Refl
eqExistsFlag _ _ = Nothing

-- | Syntactic equality of primitive literal lists.
eqPrimLits :: foreach (a :: List PrimLit) (b :: List PrimLit) -> Maybe (a :~: b)
eqPrimLits [] [] = Just Refl
eqPrimLits (x : xs) (y : ys) = case eqPrimLit x y of
    Just Refl -> case eqPrimLits xs ys of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqPrimLits _ _ = Nothing

-- | Syntactic equality of kinds.
eqKind :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)
eqKind KType KType = Just Refl
eqKind (KUnboxed r1) (KUnboxed r2) = case eqUnliftedRep r1 r2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqKind (KTy t1) (KTy t2) = case eqTy t1 t2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqKind (KFun m1 k1 l1) (KFun m2 k2 l2) = case eqTy m1 m2 of
    Just Refl -> case eqKind k1 k2 of
        Just Refl -> case eqKind l1 l2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqKind (KCoFun a1 b1 k1) (KCoFun a2 b2 k2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> case eqKind k1 k2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqKind _ _ = Nothing

-- | Syntactic equality of types.
eqTy :: foreach (a :: Ty) (b :: Ty) -> Maybe (a :~: b)
eqTy (TCon d1) (TCon d2) = case eqNatMaybe d1 d2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TVar x1) (TVar x2) = case eqNatMaybe x1 x2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TApp f1 a1) (TApp f2 a2) = case eqTy f1 f2 of
    Just Refl -> case eqTy a1 a2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TArr tm1 m1 p1 a1 b1) (TArr tm2 m2 p2 a2 b2) = case eqTermMode tm1 tm2 of
    Just Refl -> case eqTy m1 m2 of
        Just Refl -> case eqTy p1 p2 of
            Just Refl -> case eqTy a1 a2 of
                Just Refl -> case eqTy b1 b2 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy TMatchability TMatchability = Just Refl
eqTy TMultiplicity TMultiplicity = Just Refl
eqTy TMultOne TMultOne = Just Refl
eqTy TMultMany TMultMany = Just Refl
eqTy (TMultMul p1 q1) (TMultMul p2 q2) = case eqTy p1 p2 of
    Just Refl -> case eqTy q1 q2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy TSize TSize = Just Refl
eqTy TExtSize TExtSize = Just Refl
eqTy TSize0 TSize0 = Just Refl
eqTy (TSizeUp i1) (TSizeUp i2) = case eqTy i1 i2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TSizeMax i1 j1) (TSizeMax i2 j2) = case eqTy i1 i2 of
    Just Refl -> case eqTy j1 j2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TSizeFin i1) (TSizeFin i2) = case eqTy i1 i2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy TSizeInfty TSizeInfty = Just Refl
eqTy (TSizeLt s1 i1 j1) (TSizeLt s2 i2 j2) = case eqSizeSort s1 s2 of
    Just Refl -> case eqTy i1 i2 of
        Just Refl -> case eqTy j1 j2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TSizeLe s1 i1 j1) (TSizeLe s2 i2 j2) = case eqSizeSort s1 s2 of
    Just Refl -> case eqTy i1 i2 of
        Just Refl -> case eqTy j1 j2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TSizeSub a1 b1) (TSizeSub a2 b2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TDelayed s1 i1 f1) (TDelayed s2 i2 f2) = case eqSizeSort s1 s2 of
    Just Refl -> case eqTy i1 i2 of
        Just Refl -> case eqTy f1 f2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TSizeArr p1 b1) (TSizeArr p2 b2) = case eqTy p1 p2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TAll tm1 m1 k1 b1) (TAll tm2 m2 k2 b2) = case eqTermMode tm1 tm2 of
    Just Refl -> case eqTy m1 m2 of
        Just Refl -> case eqKind k1 k2 of
            Just Refl -> case eqTy b1 b2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TExists f1 k1 b1) (TExists f2 k2 b2) = case eqExistsFlag f1 f2 of
    Just Refl -> case eqKind k1 k2 of
        Just Refl -> case eqTy b1 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TPi tm1 v1 p1 a1 b1) (TPi tm2 v2 p2 a2 b2) = case eqTermMode tm1 tm2 of
    Just Refl -> case eqRetVis v1 v2 of
        Just Refl -> case eqTy p1 p2 of
            Just Refl -> case eqTy a1 a2 of
                Just Refl -> case eqTy b1 b2 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCoArr a1 b1 c1) (TCoArr a2 b2 c2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> case eqTy c1 c2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCoArrR a1 b1 c1) (TCoArrR a2 b2 c2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> case eqTy c1 c2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TFam f1 ts1) (TFam f2 ts2) = case eqNatMaybe f1 f2 of
    Just Refl -> case eqTys ts1 ts2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (THidden e1) (THidden e2) = case eqE e1 e2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TPrim p1) (TPrim p2) = case eqPrimTy p1 p2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TSolo a) (TSolo b) = case eqTy a b of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy (TCast t1 k1) (TCast t2 k2) = case eqTy t1 t2 of
    Just Refl -> case eqKCo k1 k2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TCApp t1 c1) (TCApp t2 c2) = case eqTy t1 t2 of
    Just Refl -> case eqCo c1 c2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TPro d1 i1 ts1 fs1) (TPro d2 i2 ts2 fs2) = case eqNatMaybe d1 d2 of
    Just Refl -> case eqNatMaybe i1 i2 of
        Just Refl -> case eqTys ts1 ts2 of
            Just Refl -> case eqTys fs1 fs2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqTy (TTm e1) (TTm e2) = case eqE e1 e2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqTy _ _ = Nothing

-- | Syntactic equality of lists of types.
eqTys :: foreach (a :: List Ty) (b :: List Ty) -> Maybe (a :~: b)
eqTys [] [] = Just Refl
eqTys (x : xs) (y : ys) = case eqTy x y of
    Just Refl -> case eqTys xs ys of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTys _ _ = Nothing

-- | Syntactic equality of nominal coercions.
eqCo :: foreach (a :: Co) (b :: Co) -> Maybe (a :~: b)
eqCo a b = case eqTm4 eqSynTag (toDescCo a) (toDescCo b) of
    Just eq -> Just (toDescCoInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of lists of nominal coercions.
eqCos :: foreach (a :: List Co) (b :: List Co) -> Maybe (a :~: b)
eqCos a b = case eqTms4 eqSynTag (toDescCos a) (toDescCos b) of
    Just eq -> Just (toDescCosInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of kind coercions.
eqKCo :: foreach (a :: KCo) (b :: KCo) -> Maybe (a :~: b)
eqKCo a b = case eqTm4 eqSynTag (toDescKCo a) (toDescKCo b) of
    Just eq -> Just (toDescKCoInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of representational coercions.
eqRCo :: foreach (a :: RCo) (b :: RCo) -> Maybe (a :~: b)
eqRCo a b = case eqTm4 eqSynTag (toDescRCo a) (toDescRCo b) of
    Just eq -> Just (toDescRCoInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of representational constructor arguments.
eqRArg :: foreach (a :: RArg) (b :: RArg) -> Maybe (a :~: b)
eqRArg a b = case eqTm4 eqSynTag (toDescRArg a) (toDescRArg b) of
    Just eq -> Just (toDescRArgInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of lists of representational constructor arguments.
eqRArgs :: foreach (a :: List RArg) (b :: List RArg) -> Maybe (a :~: b)
eqRArgs a b = case eqTms4 eqSynTag (toDescRArgs a) (toDescRArgs b) of
    Just eq -> Just (toDescRArgsInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of directed sub-multiplicity coercions.
eqSubMultCo :: foreach (a :: SubMultCo) (b :: SubMultCo) -> Maybe (a :~: b)
eqSubMultCo a b = case eqTm4 eqSynTag (toDescSubMultCo a) (toDescSubMultCo b) of
    Just eq -> Just (toDescSubMultCoInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of size-ordering evidence terms.
eqSizeOrdEv :: foreach (a :: SizeOrdEv) (b :: SizeOrdEv) -> Maybe (a :~: b)
eqSizeOrdEv a b = case eqTm4 eqSynTag (toDescSizeOrd a) (toDescSizeOrd b) of
    Just eq -> Just (toDescSizeOrdInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of size-subtyping evidence terms.
eqSizeSubEv :: foreach (a :: SizeSubEv) (b :: SizeSubEv) -> Maybe (a :~: b)
eqSizeSubEv a b = case eqTm4 eqSynTag (toDescSizeSub a) (toDescSizeSub b) of
    Just eq -> Just (toDescSizeSubInj a b eq)
    Nothing -> Nothing

-- | Syntactic equality of expressions.
eqE :: foreach (a :: Expr) (b :: Expr) -> Maybe (a :~: b)
eqE (EVar x1) (EVar x2) = case eqNatMaybe x1 x2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE (EMatch m1) (EMatch m2) = case eqMatchFlag m1 m2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE EMultOne EMultOne = Just Refl
eqE EMultMany EMultMany = Just Refl
eqE (EMultMul p1 q1) (EMultMul p2 q2) = case eqE p1 p2 of
    Just Refl -> case eqE q1 q2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE ESize0 ESize0 = Just Refl
eqE (ESizeUp i1) (ESizeUp i2) = case eqE i1 i2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE (ESizeMax i1 j1) (ESizeMax i2 j2) = case eqE i1 i2 of
    Just Refl -> case eqE j1 j2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ESizeFin i1) (ESizeFin i2) = case eqE i1 i2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE ESizeInfty ESizeInfty = Just Refl
eqE (ELam tm1 p1 a1 b1) (ELam tm2 p2 a2 b2) = case eqTermMode tm1 tm2 of
    Just Refl -> case eqTy p1 p2 of
        Just Refl -> case eqTy a1 a2 of
            Just Refl -> case eqE b1 b2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ELamR tm1 v1 p1 a1 b1) (ELamR tm2 v2 p2 a2 b2) = case eqTermMode tm1 tm2 of
    Just Refl -> case eqRetVis v1 v2 of
        Just Refl -> case eqTy p1 p2 of
            Just Refl -> case eqTy a1 a2 of
                Just Refl -> case eqE b1 b2 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EIntAdd w a b) (EIntAdd v c d) = case eqIntWidth w v of
    Just Refl -> case eqE a c of
        Just Refl -> case eqE b d of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ESolo e1) (ESolo e2) = case eqE e1 e2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE (ECaseSolo e1 arm1) (ECaseSolo e2 arm2) = case eqE e1 e2 of
    Just Refl -> case eqE arm1 arm2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EApp f1 x1) (EApp f2 x2) = case eqE f1 f2 of
    Just Refl -> case eqE x1 x2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ETLam tm1 k1 b1) (ETLam tm2 k2 b2) = case eqTermMode tm1 tm2 of
    Just Refl -> case eqKind k1 k2 of
        Just Refl -> case eqE b1 b2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ETApp f1 t1) (ETApp f2 t2) = case eqE f1 f2 of
    Just Refl -> case eqTy t1 t2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoLam a1 b1 e1) (ECoLam a2 b2 e2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> case eqE e1 e2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoLamR a1 b1 e1) (ECoLamR a2 b2 e2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> case eqE e1 e2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EPack t1 w1 e1) (EPack t2 w2 e2) = case eqTy t1 t2 of
    Just Refl -> case eqTy w1 w2 of
        Just Refl -> case eqE e1 e2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EUnpackPack q1 a1 b1 p1 e1) (EUnpackPack q2 a2 b2 p2 e2) = case eqTy q1 q2 of
    Just Refl -> case eqTy a1 a2 of
        Just Refl -> case eqTy b1 b2 of
            Just Refl -> case eqE p1 p2 of
                Just Refl -> case eqE e1 e2 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EUnpackCase a1 p1 r1 bs1) (EUnpackCase a2 p2 r2 bs2) = case eqTy a1 a2 of
    Just Refl -> case eqE p1 p2 of
        Just Refl -> case eqTy r1 r2 of
            Just Refl -> case eqEs bs1 bs2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EUnpackNested a1 p1 r1 bs1) (EUnpackNested a2 p2 r2 bs2) = case eqTy a1 a2 of
    Just Refl -> case eqE p1 p2 of
        Just Refl -> case eqTy r1 r2 of
            Just Refl -> case eqEs bs1 bs2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EUnpack q1 a1 p1 r1 e1) (EUnpack q2 a2 p2 r2 e2) = case eqTy q1 q2 of
    Just Refl -> case eqTy a1 a2 of
        Just Refl -> case eqE p1 p2 of
            Just Refl -> case eqTy r1 r2 of
                Just Refl -> case eqE e1 e2 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EPrivateField a1 p1 q1) (EPrivateField a2 p2 q2) = case eqTy a1 a2 of
    Just Refl -> case eqE p1 p2 of
        Just Refl -> case eqE q1 q2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EObservedCase a1 p1 q1 r1 bs1) (EObservedCase a2 p2 q2 r2 bs2) = case eqTy a1 a2 of
    Just Refl -> case eqE p1 p2 of
        Just Refl -> case eqE q1 q2 of
            Just Refl -> case eqTy r1 r2 of
                Just Refl -> case eqEs bs1 bs2 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EObservedField a1 p1 q1) (EObservedField a2 p2 q2) = case eqTy a1 a2 of
    Just Refl -> case eqE p1 p2 of
        Just Refl -> case eqE q1 q2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoApp f1 c1) (ECoApp f2 c2) = case eqE f1 f2 of
    Just Refl -> case eqCo c1 c2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoAppR f1 c1) (ECoAppR f2 c2) = case eqE f1 f2 of
    Just Refl -> case eqRCo c1 c2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECast x1 c1) (ECast x2 c2) = case eqE x1 x2 of
    Just Refl -> case eqCo c1 c2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECastR x1 c1) (ECastR x2 c2) = case eqE x1 x2 of
    Just Refl -> case eqRCo c1 c2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ESubMult x1 c1) (ESubMult x2 c2) = case eqE x1 x2 of
    Just Refl -> case eqSubMultCo c1 c2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ESizeOrdLam p1 b1) (ESizeOrdLam p2 b2) = case eqTy p1 p2 of
    Just Refl -> case eqE b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ESizeSubLam a1 b1 e1) (ESizeSubLam a2 b2 e2) = case eqTy a1 a2 of
    Just Refl -> case eqTy b1 b2 of
        Just Refl -> case eqE e1 e2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ESizeOrdApp f1 ev1) (ESizeOrdApp f2 ev2) = case eqE f1 f2 of
    Just Refl -> case eqSizeOrdEv ev1 ev2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ESizeSubApp f1 ev1) (ESizeSubApp f2 ev2) = case eqE f1 f2 of
    Just Refl -> case eqSizeSubEv ev1 ev2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EDelay s1 i1 f1 g1) (EDelay s2 i2 f2 g2) = case eqSizeSort s1 s2 of
    Just Refl -> case eqTy i1 i2 of
        Just Refl -> case eqTy f1 f2 of
            Just Refl -> case eqE g1 g2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EForce j1 ev1 d1) (EForce j2 ev2 d2) = case eqTy j1 j2 of
    Just Refl -> case eqSizeOrdEv ev1 ev2 of
        Just Refl -> case eqE d1 d2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECoerceSize e1 ev1) (ECoerceSize e2 ev2) = case eqE e1 e2 of
    Just Refl -> case eqSizeSubEv ev1 ev2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECon d1 i1 ts1 ord1 xs1 kos1 es1) (ECon d2 i2 ts2 ord2 xs2 kos2 es2) = case eqNatMaybe d1 d2 of
    Just Refl -> case eqNatMaybe i1 i2 of
        Just Refl -> case eqTags ord1 ord2 of
            Just Refl -> case eqTys ts1 ts2 of
                Just Refl -> case eqTys xs1 xs2 of
                    Just Refl -> case eqRArgs kos1 kos2 of
                        Just Refl -> case eqEs es1 es2 of
                            Just Refl -> Just Refl
                            Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECase q1 s1 r1 bs1) (ECase q2 s2 r2 bs2) = case eqTy q1 q2 of
    Just Refl -> case eqE s1 s2 of
        Just Refl -> case eqTy r1 r2 of
            Just Refl -> case eqEs bs1 bs2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECaseMatch s1 r1 m1 u1) (ECaseMatch s2 r2 m2 u2) = case eqE s1 s2 of
    Just Refl -> case eqTy r1 r2 of
        Just Refl -> case eqE m1 m2 of
            Just Refl -> case eqE u1 u2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECaseR q1 i1 s1 c1 r1 bs1) (ECaseR q2 i2 s2 c2 r2 bs2) = case eqTy q1 q2 of
    Just Refl -> case eqTy i1 i2 of
        Just Refl -> case eqE s1 s2 of
            Just Refl -> case eqCo c1 c2 of
                Just Refl -> case eqTy r1 r2 of
                    Just Refl -> case eqEs bs1 bs2 of
                        Just Refl -> Just Refl
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ECaseLit s1 r1 ks1 bs1 d1) (ECaseLit s2 r2 ks2 bs2 d2) = case eqE s1 s2 of
    Just Refl -> case eqTy r1 r2 of
        Just Refl -> case eqPrimLits ks1 ks2 of
            Just Refl -> case eqEs bs1 bs2 of
                Just Refl -> case eqE d1 d2 of
                    Just Refl -> Just Refl
                    Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ELet p1 a1 e1 b1) (ELet p2 a2 e2 b2) = case eqTy p1 p2 of
    Just Refl -> case eqTy a1 a2 of
        Just Refl -> case eqE e1 e2 of
            Just Refl -> case eqE b1 b2 of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
    Nothing -> Nothing
eqE (EFix a1 b1) (EFix a2 b2) = case eqTy a1 a2 of
    Just Refl -> case eqE b1 b2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE (ELit l1) (ELit l2) = case eqPrimLit l1 l2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE (ETy t1) (ETy t2) = case eqTy t1 t2 of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqE (EAbsurd t1 c1) (EAbsurd t2 c2) = case eqTy t1 t2 of
    Just Refl -> case eqCo c1 c2 of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqE _ _ = Nothing

-- | Syntactic equality of lists of expressions.
eqEs :: foreach (a :: List Expr) (b :: List Expr) -> Maybe (a :~: b)
eqEs [] [] = Just Refl
eqEs (x : xs) (y : ys) = case eqE x y of
    Just Refl -> case eqEs xs ys of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqEs _ _ = Nothing
