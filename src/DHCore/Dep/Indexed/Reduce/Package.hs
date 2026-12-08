{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Open the single demanded occurrence of an existential field in its finite scope.
module DHCore.Dep.Indexed.Reduce.Package (openCase, openNested, releaseField, observedCase, observedField) where

import DHCore.Dep.Indexed
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Indexed.Reduce.Binder (Reduced (..), ReplacementAt (..), termAt, typeAt)
import DHCore.Dep.Indexed.Reduce.Value (value)
import DHCore.Dep.Indexed.Reflect (forgetUnreflect, unreflect (..))
import DHCore.Dep.Sig (Is (..), Sig, typeRetKindDec)
import DHCore.Dep.Step (Step (..), sameKindTagDec)
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (Entry)
import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Adapt the known witness to the target binder kind.
adjust :: forall {d :: Nat} {n :: Nat}. foreach (k :: Kind (Bounds d n)) (w :: Ty (Bounds d n)) (marker :: RCo (Bounds d n)) -> ImageTy (Bounds d n) (R.adjustPackWitness (forgetK k) (forgetTy w) (forgetRCo marker))
adjust KType w _ = ImageTy (Is w) Refl
adjust (KUnboxed _) w _ = ImageTy (Is w) Refl
adjust (KFun _ _ _) w marker = ImageTy (Is (TCast w (KCoAllDom marker))) Refl
adjust (KCoFun _ _ _) w marker = ImageTy (Is (TCast w (KCoAllDom marker))) Refl
adjust (KTy _) w marker = case forgetUnreflect w of Refl -> ImageTy (Is (TTm (ECast (unreflect w) (CoKindDom (KCoAllDom marker))))) Refl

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

-- | Instantiate the outer witness underneath the inner witness binder.
openNestedArms :: forall {d :: Nat} {n :: Nat}. foreach (w :: Ty (Bounds d n)) (arms :: List (Expr (Bounds (Succ (Succ d)) (Succ (Succ n))))) -> ImageEs (Bounds (Succ d) (Succ n)) (R.substEs (Succ Zero) (R.shiftRepl Zero (R.typeRepl (forgetTy w))) (forgetEs arms))
openNestedArms w arms = case typeAt w of
    At replacement Refl -> case O.forgetUnderBinder replacement of
        Refl -> case O.forgetSubstEs (FS FZ) (FS FZ) Refl (O.underBinder replacement) arms of
            Refl -> ImageEs (Is (O.substEs (FS FZ) (FS FZ) (O.underBinder replacement) arms)) Refl

-- | Project the marker that records the two known package kinds.
packageMarker :: forall {d :: Nat} {n :: Nat}. foreach (k1 :: Kind (Bounds d n)) (k2 :: Kind (Bounds d n)) (pkg :: Expr (Bounds d n)) (co :: RCo (Bounds d n)) -> ImageRCo (Bounds d n) (R.PackKindCo (forgetK k1) (forgetK k2) (forgetE pkg) (forgetRCo co))
packageMarker k1 k2 pkg co = ImageRCo (Is (RCoPackPush (TAll R.ModeP (TTm (EMatch R.Unmatchable)) k1 TMatchability) (TAll R.ModeP (TTm (EMatch R.Unmatchable)) k2 TMatchability) pkg co)) Refl

-- | Transport a concrete package. The field type uses the adjusted target witness.
data Pushed (s :: Scope) (rawWitness :: R.Ty) (rawField :: R.Expr) where
    Pushed :: ImageTy s rawWitness -> ImageE s rawField -> Pushed s rawWitness rawField

pushPackage :: forall {d :: Nat} {n :: Nat}. foreach (f :: R.ExistsFlag) (k1 :: Kind (Bounds d n)) (b1 :: Ty (Bounds (Succ d) (Succ n))) (k2 :: Kind (Bounds d n)) (b2 :: Ty (Bounds (Succ d) (Succ n))) (w :: Ty (Bounds d n)) (e :: Expr (Bounds d n)) (co :: RCo (Bounds d n)) -> Pushed (Bounds d n) (R.PushedWitness f (forgetK k1) (forgetTy b1) (forgetK k2) (forgetTy w) (forgetE e) (forgetRCo co)) (R.PushedPayload f (forgetK k1) (forgetTy b1) (forgetK k2) (forgetTy b2) (forgetTy w) (forgetE e) (forgetRCo co))
pushPackage f k1 b1 k2 b2 w e co =
    case packageMarker k1 k2 (EPack (TExists f k1 b1) w e) co of
        ImageRCo (Is marker) Refl -> case adjust k2 w marker of
            witness@(ImageTy (Is w2) Refl) -> case instantiateType b1 w of
                ImageTy (Is source) Refl -> case instantiateType b2 w2 of
                    ImageTy (Is target) Refl -> Pushed witness (ImageE (Is (ECastR e (RCoPackPush source target (EPack (TExists f k1 b1) w e) co))) Refl)

-- | Take the head rule for a bare or cast package with a value payload.
openCase :: forall {d :: Nat} {n :: Nat} g. foreach (sig :: Sig) (schema :: Ty (Bounds d n)) (p :: Expr (Bounds d n)) (r :: Ty (Bounds d n)) (arms :: List (Expr (Bounds (Succ d) (Succ n)))) -> Maybe (Reduced sig g (Bounds d n) (R.EUnpackCase (forgetTy schema) (forgetE p) (forgetTy r) (forgetEs arms)))
openCase sig _ (EPack _ w e) r arms = do
    v <- value sig e
    case openArms w arms of
        ImageEs (Is as) Refl -> pure (Reduced (ECase TMultMany e r as) (SOpenCasePack v))
openCase sig (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) r arms = do
    v <- value sig e
    tags <- sameKindTagDec (forgetK k1) (forgetK k2)
    case pushPackage f k1 b1 k2 b2 w e co of
        Pushed (ImageTy (Is w2) Refl) (ImageE (Is field) Refl) -> case openArms w2 arms of
            ImageEs (Is as) Refl -> pure (Reduced (ECase TMultMany field r as) (SOpenCaseCast v tags))
openCase _ _ _ _ _ = Nothing

-- | Expose the inner package at its actual schema before forcing its field.
openNested :: forall {d :: Nat} {n :: Nat} g. foreach (sig :: Sig) (schema :: Ty (Bounds d n)) (p :: Expr (Bounds d n)) (r :: Ty (Bounds d n)) (arms :: List (Expr (Bounds (Succ (Succ d)) (Succ (Succ n))))) -> Maybe (Reduced sig g (Bounds d n) (R.EUnpackNested (forgetTy schema) (forgetE p) (forgetTy r) (forgetEs arms)))
openNested sig (TExists _ _ inner) (EPack _ w field) r arms = do
    v <- value sig field
    case instantiateType inner w of
        ImageTy (Is innerSchema) Refl -> case openNestedArms w arms of
            ImageEs (Is as) Refl -> pure (Reduced (EUnpackCase innerSchema field r as) (SNestedPack v))
openNested sig (TExists _ k2 inner) (ECastR (EPack (TExists f k1 b1) w e) co) r arms = do
    v <- value sig e
    tags <- sameKindTagDec (forgetK k1) (forgetK k2)
    case pushPackage f k1 b1 k2 inner w e co of
        Pushed (ImageTy (Is w2) Refl) (ImageE (Is field) Refl) -> case instantiateType inner w2 of
            ImageTy (Is innerSchema) Refl -> case openNestedArms w2 arms of
                ImageEs (Is as) Refl -> pure (Reduced (EUnpackCase innerSchema field r as) (SNestedCast v tags))
openNested _ _ _ _ _ = Nothing

-- | Return a field at the private type of its original package.
releaseField :: forall {d :: Nat} {n :: Nat} g. foreach (sig :: Sig) (schema :: Ty (Bounds d n)) (original :: Expr (Bounds d n)) (current :: Expr (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.EPrivateField (forgetTy schema) (forgetE original) (forgetE current)))
releaseField sig (TExists _ k body) original (EPack declared w field) = do
    trk <- typeRetKindDec (forgetK k)
    v <- value sig field
    case instantiateType body w of
        ImageTy (Is source) Refl -> case instantiateType body (THidden original) of
            ImageTy (Is target) Refl -> pure (Reduced (ECastR field (RCoReplay source target original (EPack declared w field))) (SSuspendPack trk v))
releaseField sig (TExists _ k2 body) original (ECastR (EPack (TExists f k1 declared) w field) co) = do
    trk <- typeRetKindDec (forgetK k2)
    v <- value sig field
    tags <- sameKindTagDec (forgetK k1) (forgetK k2)
    case pushPackage f k1 declared k2 body w field co of
        Pushed (ImageTy (Is witness) Refl) (ImageE (Is pushedField) Refl) ->
            case instantiateType body witness of
                ImageTy (Is actualAt) Refl -> case instantiateType body (THidden original) of
                    ImageTy (Is privateAt) Refl -> pure (Reduced (ECastR pushedField (RCoReplay actualAt privateAt original (ECastR (EPack (TExists f k1 declared) w field) co))) (SSuspendCast trk v tags))
releaseField _ _ _ _ = Nothing

-- | Put the observed witness and an independent field occurrence in each arm.
observedArms :: forall {d :: Nat} {n :: Nat}. foreach (w :: Ty (Bounds d n)) (later :: Expr (Bounds d n)) (arms :: List (Expr (Bounds (Succ (Succ d)) (Succ (Succ n))))) -> ImageEs (Bounds d n) (R.openPackArms (forgetTy w) (forgetE later) (forgetEs arms))
observedArms w later arms = case openNestedArms w arms of
    ImageEs (Is underField) Refl -> case termAt later of
        At replacement Refl -> case O.forgetSubstEs FZ FZ Refl replacement underField of
            Refl -> ImageEs (Is (O.substEs FZ FZ replacement underField)) Refl

-- | Release the case scrutinee and retain the original package in each later use.
observedCase :: forall {d :: Nat} {n :: Nat} g. foreach (sig :: Sig) (schema :: Ty (Bounds d n)) (original :: Expr (Bounds d n)) (current :: Expr (Bounds d n)) (r :: Ty (Bounds d n)) (arms :: List (Expr (Bounds (Succ (Succ d)) (Succ (Succ n))))) -> Maybe (Reduced sig g (Bounds d n) (R.EObservedCase (forgetTy schema) (forgetE original) (forgetE current) (forgetTy r) (forgetEs arms)))
observedCase sig schema original current@(EPack _ w field) r arms = do
    v <- value sig field
    case observedArms w (EObservedField schema original current) arms of
        ImageEs (Is as) Refl -> pure (Reduced (ECase TMultMany field r as) (SObservedPack v))
observedCase sig schema@(TExists _ k2 b2) original current@(ECastR (EPack (TExists f k1 b1) w e) co) r arms = do
    v <- value sig e
    tags <- sameKindTagDec (forgetK k1) (forgetK k2)
    case pushPackage f k1 b1 k2 b2 w e co of
        Pushed (ImageTy (Is w2) Refl) (ImageE (Is field) Refl) -> case observedArms w2 (EObservedField schema original current) arms of
            ImageEs (Is as) Refl -> pure (Reduced (ECase TMultMany field r as) (SObservedCast v tags))
observedCase _ _ _ _ _ _ = Nothing

-- | A later use releases its field when its own evaluation reaches a package.
observedField :: forall {d :: Nat} {n :: Nat} g. foreach (sig :: Sig) (schema :: Ty (Bounds d n)) (current :: Expr (Bounds d n)) (terminal :: Expr (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.EObservedField (forgetTy schema) (forgetE current) (forgetE terminal)))
observedField sig _ (EPack _ _ field) _ = do
    v <- value sig field
    pure (Reduced field (SObservedFieldPack v))
observedField sig (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) _ = do
    v <- value sig e
    tags <- sameKindTagDec (forgetK k1) (forgetK k2)
    case pushPackage f k1 b1 k2 b2 w e co of
        Pushed _ (ImageE (Is field) Refl) -> pure (Reduced field (SObservedFieldCast v tags))
observedField _ _ _ _ = Nothing
