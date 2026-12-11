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

-- | Recognize whether a finite size subtyping witness is atomic.
isAtomSizeSubDec :: forall {s}. foreach (sc :: SizeSubEv s) -> Maybe (RS.isAtomSizeSub (forgetSizeSub sc) :~: True)
isAtomSizeSubDec (SubFun _ _ _ _ _) = Just Refl
isAtomSizeSubDec (SubDelay _ _ _ _ _ _ _) = Just Refl
isAtomSizeSubDec (SSubVar _) = Nothing
isAtomSizeSubDec (SubCast _ _) = Nothing
isAtomSizeSubDec (SubRefl _) = Nothing
isAtomSizeSubDec (SubTrans _ _) = Nothing

-- | Recognize premise-free finite values, including constructors with ready strict fields.
value :: forall {d :: Nat} {n :: Nat} (g :: List Entry). foreach (sig :: Sig) (e :: Expr (Bounds d n)) -> Maybe (R.Value sig g (forgetE e))
value _ (EMatch _) = Just R.VMatch
value _ EMultOne = Just R.VMultOne
value _ EMultMany = Just R.VMultMany
value _ (EMultMul _ _) = Just R.VMultMul
value _ ESize0 = Just R.VSize0
value _ (ESizeUp _) = Just R.VSizeUp
value _ (ESizeMax _ _) = Just R.VSizeMax
value _ (ESizeFin _) = Just R.VSizeFin
value _ ESizeInfty = Just R.VSizeInfty
value _ (ESolo _) = Just R.VSolo
value _ (ELit _) = Just R.VLit
value _ (ELam _ _ _ _) = Just R.VLam
value _ (ELamR _ _ _ _ _) = Just R.VLamR
value _ (ETLam _ _ _) = Just R.VTLam
value _ (ECoLam _ _ _) = Just R.VCoLam
value _ (ECoLamR _ _ _) = Just R.VCoLamR
value _ (ESizeOrdLam _ _) = Just R.VSizeOrdLam
value _ (ESizeSubLam _ _ _) = Just R.VSizeSubLam
value _ (EDelay _ _ _ _) = Just R.VDelay
value sig (ECoerceSize v sc) = do
    eq <- isAtomSizeSubDec sc
    vv <- value sig v
    pure (R.VCoerceSize eq vv)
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
castValue _ ESize0 _ = Just R.CRVSize0
castValue _ (ESizeUp _) _ = Just R.CRVSizeUp
castValue _ (ESizeMax _ _) _ = Just R.CRVSizeMax
castValue _ (ESizeFin _) _ = Just R.CRVSizeFin
castValue _ ESizeInfty _ = Just R.CRVSizeInfty
castValue _ (ESolo _) _ = Just R.CRVSolo
castValue _ (ELit _) _ = Just R.CRVLit
castValue _ (ELam _ _ _ _) _ = Just (R.CRVLam R.LVLam)
castValue _ (ELamR _ _ _ _ _) _ = Just (R.CRVLam R.LVLamR)
castValue _ (ETLam _ _ _) _ = Just (R.CRVLam R.LVTLam)
castValue _ (ECoLam _ _ _) _ = Just (R.CRVLam R.LVCoLam)
castValue _ (ECoLamR _ _ _) _ = Just (R.CRVLam R.LVCoLamR)
castValue _ (ESizeOrdLam _ _) _ = Just (R.CRVLam R.LVSizeOrdLam)
castValue _ (ESizeSubLam _ _ _) _ = Just (R.CRVLam R.LVSizeSubLam)
castValue _ (EDelay _ _ _ _) _ = Just R.CRVDelay
castValue sig (ECoerceSize v sc) _ = do
    eq <- isAtomSizeSubDec sc
    vv <- value sig v
    pure (R.CRVCoerceSize eq vv)
castValue sig (EPack _ _ v) _ = R.CRVPack <$> value sig v
castValue sig (ESubMult v sc) _ = do
    eq <- isAtomSubMultDec sc
    vv <- value sig v
    pure (R.CRVSubMult eq vv)
castValue _ _ _ = Nothing
