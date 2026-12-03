{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Value evidence for finite expressions at a strict evaluation position.
module DHCore.Dep.Indexed.Reduce.Value (value, castValue) where

import qualified DHCore.Dep.Ends as R
import DHCore.Dep.Fresh (neqDec)
import DHCore.Dep.Indexed
import qualified DHCore.Dep.Indexed.Reduce.Fields as F
import DHCore.Dep.Sig (Sig)
import qualified DHCore.Dep.Step as R
import DHCore.Dep.StrictFields (FieldsReady)
import qualified DHCore.Dep.Syntax as R
import Data.Nat.Dependent (Nat)
import Data.Type.Equality ((:~:) (Refl))

-- | Recognize finite values, including constructors with ready strict fields.
value :: forall {d :: Nat} {n :: Nat}. foreach (sig :: Sig) (e :: Expr (Bounds d n)) -> Maybe (R.Value sig (forgetE e))
value _ (EMatch _) = Just R.VMatch
value _ (ELit _) = Just R.VLit
value _ (ELam _ _) = Just R.VLam
value _ (ELamR _ _ _) = Just R.VLamR
value _ (ETLam _ _) = Just R.VTLam
value _ (ECoLam _ _ _) = Just R.VCoLam
value _ (ECoLamR _ _ _) = Just R.VCoLamR
value _ (ECon _ _ _ ord _ _ es) = R.VCon <$> F.ready ord es
value sig (ECastR v c) = R.VCastR <$> castValue sig v c
value sig (EPack _ _ v) = R.VPack <$> value sig v
value _ _ = Nothing

-- | Decide whether an unapplied representational cast is a value.
castValue :: forall {d :: Nat} {n :: Nat}. foreach (sig :: Sig) (v :: Expr (Bounds d n)) (c :: RCo (Bounds d n)) -> Maybe (R.CastRValue sig (forgetE v) (forgetRCo c))
castValue _ (EMatch _) _ = Just R.CRVMatch
castValue _ (ELit _) _ = Just R.CRVLit
castValue _ (ELam _ _) _ = Just (R.CRVLam R.LVLam)
castValue _ (ELamR _ _ _) _ = Just (R.CRVLam R.LVLamR)
castValue _ (ETLam _ _) _ = Just (R.CRVLam R.LVTLam)
castValue _ (ECoLam _ _ _) _ = Just (R.CRVLam R.LVCoLam)
castValue _ (ECoLamR _ _ _) _ = Just (R.CRVLam R.LVCoLamR)
castValue sig (EPack _ _ v) _ = R.CRVPack <$> value sig v
castValue sig (ECon d _ _ ord _ _ es) c = do
    r <- F.ready ord es
    valueSpine d (R.conEndOf (R.rcoRight sig (forgetRCo c))) Refl r
castValue _ _ _ = Nothing

valueSpine :: forall sig j ts ord xs ks es co. foreach (d :: Nat) (sp :: R.ConSpine) -> sp :~: R.conEndOf (R.rcoRight sig co) -> FieldsReady R.ELit ord es -> Maybe (R.CastRValue sig (R.ECon d j ts ord xs ks es) co)
valueSpine d (R.IsConSpine d' _) Refl r = do
    ne <- neqDec d d'
    pure (R.CRVNew r ne Refl)
valueSpine _ R.IsCastSpine Refl r = Just (R.CRVCast r Refl)
valueSpine _ R.NoConSpine _ _ = Nothing
