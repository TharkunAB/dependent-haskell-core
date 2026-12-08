{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Value evidence for finite expressions at a strict evaluation position.
module DHCore.Dep.Indexed.Reduce.Value (value, castValue) where

import DHCore.Dep.Indexed
import qualified DHCore.Dep.Indexed.Reduce.Fields as F
import DHCore.Dep.Sig (Sig)
import qualified DHCore.Dep.Step as R
import qualified DHCore.Dep.Syntax as RS
import DHCore.Dep.Typing (Entry)
import Data.Nat.Dependent (Nat)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Recognize whether a finite sub-multiplicity coercion is atomic.
isAtomSubMultDec :: forall {s}. foreach (sc :: SubMultCo s) -> Maybe (RS.isAtomSubMult (forgetSubMultCo sc) :~: True)
isAtomSubMultDec (SMCoOne _ _ _ _ _) = Just Refl
isAtomSubMultDec (SMCoArr _ _ _ _ _) = Just Refl
isAtomSubMultDec (SMCoAll _ _ _ _) = Just Refl
isAtomSubMultDec (SMCoPi _ _ _ _ _) = Just Refl
isAtomSubMultDec (SMCoRefl _) = Nothing
isAtomSubMultDec (SMCoTrans _ _) = Nothing

-- | Recognize premise-free finite values, including constructors with ready strict fields.
value :: forall {d :: Nat} {n :: Nat} (g :: List Entry). foreach (sig :: Sig) (e :: Expr (Bounds d n)) -> Maybe (R.Value sig g (forgetE e))
value _ (EMatch _) = Just R.VMatch
value _ EMultOne = Just R.VMultOne
value _ EMultMany = Just R.VMultMany
value _ (EMultMul _ _) = Just R.VMultMul
value _ (ELit _) = Just R.VLit
value _ (ELam _ _ _ _) = Just R.VLam
value _ (ELamR _ _ _ _ _) = Just R.VLamR
value _ (ETLam _ _ _) = Just R.VTLam
value _ (ECoLam _ _ _) = Just R.VCoLam
value _ (ECoLamR _ _ _) = Just R.VCoLamR
value _ (ECon _ _ _ ord _ _ es) = R.VCon <$> F.ready ord es
value sig (ESubMult v sc) = do
    eq <- isAtomSubMultDec sc
    vv <- value sig v
    pure (R.VSubMult eq vv)
value sig (ECastR v c) = R.VCastR <$> castValue sig v c
value sig (EPack _ _ v) = R.VPack <$> value sig v
value _ _ = Nothing

-- | Decide whether a premise-free unapplied representational cast is a value.
castValue :: forall {d :: Nat} {n :: Nat} (g :: List Entry). foreach (sig :: Sig) (v :: Expr (Bounds d n)) (c :: RCo (Bounds d n)) -> Maybe (R.CastRValue sig g (forgetE v) (forgetRCo c))
castValue _ (EMatch _) _ = Just R.CRVMatch
castValue _ EMultOne _ = Just R.CRVMultOne
castValue _ EMultMany _ = Just R.CRVMultMany
castValue _ (EMultMul _ _) _ = Just R.CRVMultMul
castValue _ (ELit _) _ = Just R.CRVLit
castValue _ (ELam _ _ _ _) _ = Just (R.CRVLam R.LVLam)
castValue _ (ELamR _ _ _ _ _) _ = Just (R.CRVLam R.LVLamR)
castValue _ (ETLam _ _ _) _ = Just (R.CRVLam R.LVTLam)
castValue _ (ECoLam _ _ _) _ = Just (R.CRVLam R.LVCoLam)
castValue _ (ECoLamR _ _ _) _ = Just (R.CRVLam R.LVCoLamR)
castValue sig (EPack _ _ v) _ = R.CRVPack <$> value sig v
castValue sig (ESubMult v sc) _ = do
    eq <- isAtomSubMultDec sc
    vv <- value sig v
    pure (R.CRVSubMult eq vv)
castValue _ _ _ = Nothing
