{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Open the single demanded occurrence of an existential field in its finite scope.
module DHCore.Dep.Indexed.Reduce.Package (openCase, releaseField) where

import DHCore.Dep.Indexed
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Indexed.Reduce.Binder (Reduced (..), ReplacementAt (..), typeAt)
import DHCore.Dep.Indexed.Reduce.Cast (value)
import DHCore.Dep.Indexed.Reflect (forgetUnreflect, unreflect (..))
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (Step (..))
import qualified DHCore.Dep.Syntax as R
import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Adapt the known witness to the target binder kind.
adjust :: forall {d :: Nat} {n :: Nat}. foreach (k :: Kind (Bounds d n)) (w :: Ty (Bounds d n)) (marker :: RCo (Bounds d n)) -> ImageTy (Bounds d n) (R.adjustPackWitness (forgetK k) (forgetTy w) (forgetRCo marker))
adjust KType w _ = ImageTy (Is w) Refl
adjust (KUnboxed _) w _ = ImageTy (Is w) Refl
adjust (KFun _ _ _) w marker = ImageTy (Is (TCast w (RCoSym marker))) Refl
adjust (KTy _) w marker = case forgetUnreflect w of Refl -> ImageTy (Is (TTm (ECast (unreflect w) (CoAllDom marker)))) Refl

-- | Instantiate a schema at a finite witness.
instantiateType :: forall {d :: Nat} {n :: Nat}. foreach (b :: Ty (Bounds (Succ d) (Succ n))) (w :: Ty (Bounds d n)) -> ImageTy (Bounds d n) (R.instTy (forgetTy b) (forgetTy w))
instantiateType b w = case typeAt w of
    At replacement Refl -> case O.forgetSubstTy FZ FZ Refl replacement b of
        Refl -> ImageTy (Is (O.substTy FZ FZ replacement b)) Refl

-- | Remove the private witness binder from the finite alternatives.
openArms :: forall {d :: Nat} {n :: Nat}. foreach (w :: Ty (Bounds d n)) (arms :: List (Expr (Bounds (Succ d) (Succ n)))) -> ImageEs (Bounds d n) (R.substEs Zero (R.typeRepl (forgetTy w)) (forgetEs arms))
openArms w arms = case typeAt w of
    At replacement Refl -> case O.forgetSubstEs FZ FZ Refl replacement arms of
        Refl -> ImageEs (Is (O.substEs FZ FZ replacement arms)) Refl

-- | Project the marker that records the two known package kinds.
packageMarker :: forall {d :: Nat} {n :: Nat}. foreach (k1 :: Kind (Bounds d n)) (k2 :: Kind (Bounds d n)) (pkg :: Expr (Bounds d n)) (co :: RCo (Bounds d n)) -> ImageRCo (Bounds d n) (R.PackKindCo (forgetK k1) (forgetK k2) (forgetE pkg) (forgetRCo co))
packageMarker k1 k2 pkg co = ImageRCo (Is (RCoPackPush (TAll (TTm (EMatch R.Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch R.Unmatchable)) k2 TMatchability) pkg co)) Refl

-- | Take the head rule for a bare or cast package with a value payload.
openCase :: forall {d :: Nat} {n :: Nat}. foreach (sig :: Sig) (schema :: Ty (Bounds d n)) (p :: Expr (Bounds d n)) (r :: Ty (Bounds d n)) (arms :: List (Expr (Bounds (Succ d) (Succ n)))) -> Maybe (Reduced sig (Bounds d n) (R.EUnpackCase (forgetTy schema) (forgetE p) (forgetTy r) (forgetEs arms)))
openCase sig _ (EPack _ w e) r arms = do
    v <- value sig e
    case openArms w arms of
        ImageEs (Is as) Refl -> pure (Reduced (ECase e r as) (SOpenCasePack v))
openCase sig (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) r arms = do
    v <- value sig e
    case packageMarker k1 k2 (EPack (TExists f k1 b1) w e) co of
        ImageRCo (Is marker) Refl -> case adjust k2 w marker of
            ImageTy (Is w2) Refl -> case instantiateType b1 w of
                ImageTy (Is source) Refl -> case instantiateType b2 w2 of
                    ImageTy (Is target) Refl -> case openArms w2 arms of
                        ImageEs (Is as) Refl -> pure (Reduced (ECase (ECastR e (RCoPackPush source target (EPack (TExists f k1 b1) w e) co)) r as) (SOpenCaseCast v))
openCase _ _ _ _ _ = Nothing

-- | Return a field at the private type of its original package.
releaseField :: forall {d :: Nat} {n :: Nat}. foreach (sig :: Sig) (schema :: Ty (Bounds d n)) (original :: Expr (Bounds d n)) (current :: Expr (Bounds d n)) -> Maybe (Reduced sig (Bounds d n) (R.EPrivateField (forgetTy schema) (forgetE original) (forgetE current)))
releaseField sig (TExists _ KType body) original (EPack declared w field) = do
    v <- value sig field
    case instantiateType body w of
        ImageTy (Is source) Refl -> case instantiateType body (THidden original) of
            ImageTy (Is target) Refl -> pure (Reduced (ECastR field (RCoReplay source target original (EPack declared w field))) (SSuspendPack v))
releaseField sig (TExists _ KType body) original (ECastR (EPack (TExists f k declared) w field) co) = do
    v <- value sig field
    case instantiateType declared w of
        ImageTy (Is declaredAt) Refl -> case instantiateType body w of
            ImageTy (Is actualAt) Refl -> case instantiateType body (THidden original) of
                ImageTy (Is privateAt) Refl -> pure (Reduced (ECastR (ECastR field (RCoPackPush declaredAt actualAt (EPack (TExists f k declared) w field) co)) (RCoReplay actualAt privateAt original (ECastR (EPack (TExists f k declared) w field) co))) (SSuspendCast v))
releaseField _ _ _ _ = Nothing
