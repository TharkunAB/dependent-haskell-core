{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction for premise-free rules, constructing its target
in the source telescope polymorphically in any context @g@.

Rules that inspect coercion endpoints ('SPush', 'SCastCon', 'SPushRCon',
'SPushRTApp', 'SPushRTAppK', 'SPushRTAppArr', 'SLitCaseCast', 'FieldDropsCast')
carry typing premises and live in "DHCore.Dep.Check" ('stepOfIn').
-}
module DHCore.Dep.Indexed.Reduce (Reduced (..), reduce, reduceBinder (..), value) where

import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Reduce.Arm
import DHCore.Dep.Indexed.Reduce.Binder
import qualified DHCore.Dep.Indexed.Reduce.Fields as F
import DHCore.Dep.Indexed.Reduce.Package (observedCase, observedField, openCase, openNested, releaseField)
import DHCore.Dep.Indexed.Reduce.Value (value)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (LamValue (..), PrimFieldReduction (..), Step (..))
import DHCore.Dep.StrictFields (Observation (..))
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (Entry, isCastNot)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | Find one finite premise-free step. The two bounds check only constructor
parameters obtained from the raw signature.
-}
reduce :: forall (g :: List Entry). foreach (d :: Nat) (n :: Nat) (sig :: Sig) (e :: Expr (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (forgetE e))
reduce d n sig (EApp f x) = case f of
    ELam{} -> reduceBinder (EApp f x)
    ELamR{} -> reduceBinder (EApp f x)
    ECastR v co -> case v of
        ELam a b -> Just (Reduced (ECastR (EApp (ELam a b) (ECastR x (RCoSym (RCoFunDom co)))) (RCoFunInst co x)) SPushRApp)
        ELamR vis a b -> Just (Reduced (ECastR (EApp (ELamR vis a b) (ECastR x (RCoSym (RCoFunDom co)))) (RCoFunInst co x)) SPushRAppR)
        _ -> appLeft d n sig f x
    _ -> appLeft d n sig f x
reduce d n sig (ETApp f t) = case f of
    ETLam{} -> reduceBinder (ETApp f t)
    _ -> typeLeft d n sig f t
reduce d n sig (ECoApp f k) = case f of
    ECoLam{} -> reduceBinder (ECoApp f k)
    ECastR v co -> case v of
        ECoLam a b body -> Just (Reduced (ECastR (ECoApp (ECoLam a b body) (CoTrans (CoCoArrL co) (CoTrans k (CoSym (CoCoArrR co))))) (RCoCoInst co k)) SPushRCoApp)
        _ -> coLeft d n sig f k
    _ -> coLeft d n sig f k
reduce d n sig (ECoAppR f k) = case f of
    ECoLamR{} -> reduceBinder (ECoAppR f k)
    ECastR v co -> case v of
        ECoLamR a b body -> Just (Reduced (ECastR (ECoAppR (ECoLamR a b body) (RCoTrans (RCoRCoArrL co) (RCoTrans k (RCoSym (RCoRCoArrR co))))) (RCoRCoInst co k)) SPushRCoAppR)
        _ -> repLeft d n sig f k
    _ -> repLeft d n sig f k
reduce d n sig (ECon tag j ts ord xs ks es) = do
    F.Field fs st <- F.scan (observe d n sig) ord es
    pure (Reduced (ECon tag j ts ord xs ks fs) (SConField st))
reduce d n sig (ECase scrut r as) = case scrut of
    ECon tag j ts ord xs ks es -> do
        result <- F.scan (observe d n sig) ord es
        case result of
            F.Ready ready -> do
                Arm a look <- lookupArm as j
                case applyArm ord a xs ks es of
                    ImageE (Is target) Refl -> Just (Reduced target (SCase ready look))
            F.Field fs st -> Just (Reduced (ECase (ECon tag j ts ord xs ks fs) r as) (SCaseScrut (SConField st)))
    _ -> do
        Reduced target st <- reduce d n sig scrut
        pure (Reduced (ECase target r as) (SCaseScrut st))
reduce d n sig (ECaseR index scrut co r as) = case scrut of
    ECon tag j ts ord xs ks es -> do
        result <- F.scan (observe d n sig) ord es
        case result of
            F.Ready ready -> do
                Refl <- noExistentials xs
                Refl <- noEvidence ks
                Arm a look <- lookupArm as j
                case applyArm ord a [] [] es of
                    ImageE (Is target) Refl -> Just (Reduced (ECoApp target co) (SCaseR ready look))
            F.Field fs st -> Just (retainedContext index (ECon tag j ts ord xs ks es) co r as (Reduced (ECon tag j ts ord xs ks fs) (SConField st)))
    _ -> retainedContext index scrut co r as <$> reduce d n sig scrut
reduce d n sig (ECaseLit scrut r keys as def) = case scrut of
    ELit l -> case forgetBranch (findLit l keys) as def of
        Refl -> case termAt (ELit l) of
            At arg eq -> Just (instantiate arg (branchAt (findLit l keys) as def) eq SLitCase)
    _ -> do
        Reduced target st <- reduce d n sig scrut
        pure (Reduced (ECaseLit target r keys as def) (SCaseLitScrut st))
reduce d n sig (ECaseMatch scrut r m u) = case scrut of
    EMatch{} -> reduceBinder (ECaseMatch scrut r m u)
    ECastR (EMatch _) _ -> reduceBinder (ECaseMatch scrut r m u)
    _ -> do
        Reduced target st <- reduce d n sig scrut
        pure (Reduced (ECaseMatch target r m u) (SCaseMatchScrut st))
reduce d n sig (ECast v co) = case v of
    EMatch m -> Just (Reduced (ECastR (EMatch m) (RCoSub co)) SCastMatch)
    ELit l -> Just (Reduced (ECastR (ELit l) (RCoSub co)) SCastLit)
    ELam a b -> Just (Reduced (ECastR (ELam a b) (RCoSub co)) (SCastLam LVLam))
    ELamR vis a b -> Just (Reduced (ECastR (ELamR vis a b) (RCoSub co)) (SCastLam LVLamR))
    ETLam k b -> Just (Reduced (ECastR (ETLam k b) (RCoSub co)) (SCastLam LVTLam))
    ECoLam t u b -> Just (Reduced (ECastR (ECoLam t u b) (RCoSub co)) (SCastLam LVCoLam))
    ECoLamR t u b -> Just (Reduced (ECastR (ECoLamR t u b) (RCoSub co)) (SCastLam LVCoLamR))
    EPack t w b -> case value sig b of
        Just val -> Just (Reduced (ECastR (EPack t w b) (RCoSub co)) (SCastPack val))
        Nothing -> castCong d n sig v co
    ECast x c1 -> Just (Reduced (ECast x (CoTrans c1 co)) SCastTrans)
    ECastR x rc -> Just (Reduced (ECastR x (RCoTrans rc (RCoSub co))) SCastNomR)
    ECon tag j ts ord xs ks es -> do
        result <- F.scan (observe d n sig) ord es
        case result of
            F.Ready _ -> Nothing
            F.Field fs st -> Just (Reduced (ECast (ECon tag j ts ord xs ks fs) co) (SCastCong Refl (SConField st)))
    _ -> castCong d n sig v co
reduce d n sig (ECastR v co) = case v of
    ECast x c1 -> Just (Reduced (ECastR x (RCoTrans (RCoSub c1) co)) SCastRNom)
    ECastR x rc -> Just (Reduced (ECastR x (RCoTrans rc co)) SCastRTrans)
    ECon tag j ts ord xs ks es -> do
        result <- F.scan (observe d n sig) ord es
        case result of
            F.Ready _ -> Nothing
            F.Field fs st -> Just (Reduced (ECastR (ECon tag j ts ord xs ks fs) co) (SCastRCong Refl (SConField st)))
    _ -> repCong d n sig v co
reduce _ _ _ (ELet a x b) = reduceBinder (ELet a x b)
reduce _ _ _ (EFix a b) = reduceBinder (EFix a b)
reduce _ _ _ e@EUnpack{} = reduceBinder e
reduce d n sig (EPrivateField schema original current) = case releaseField sig schema original current of
    Just st -> Just st
    Nothing -> do
        Reduced target st <- reduce d n sig current
        pure (Reduced (EPrivateField schema original target) (SSuspendScrut st))
reduce d n sig (EUnpackCase schema p r arms) = case openCase sig schema p r arms of
    Just st -> Just st
    Nothing -> do
        Reduced target st <- reduce d n sig p
        pure (Reduced (EUnpackCase schema target r arms) (SOpenCaseScrut st))
reduce d n sig (EUnpackNested schema p r arms) = case openNested sig schema p r arms of
    Just st -> Just st
    Nothing -> do
        Reduced target st <- reduce d n sig p
        pure (Reduced (EUnpackNested schema target r arms) (SNestedScrut st))
reduce d n sig (EObservedCase schema original current r arms) = case observedCase sig schema original current r arms of
    Just st -> Just st
    Nothing -> do
        Reduced target st <- reduce d n sig current
        pure (Reduced (EObservedCase schema original target r arms) (SObservedScrut st))
reduce d n sig (EObservedField schema current terminal) = case observedField sig schema current terminal of
    Just st -> Just st
    Nothing -> do
        Reduced target st <- reduce d n sig current
        pure (Reduced (EObservedField schema target terminal) (SObservedFieldScrut st))
reduce _ _ _ (EUnpackPack t w x b) = reduceBinder (EUnpackPack t w x b)
reduce d n sig (EPack schema witness v) = do
    Reduced target st <- reduce d n sig v
    pure (Reduced (EPack schema witness target) (SPackCong st))
reduce _ _ _ _ = Nothing

-- | Retained cases apply only to constructors without existential or evidence arguments.
noExistentials :: forall {s}. foreach (xs :: List (Ty s)) -> Maybe (forgetTys xs :~: [])
noExistentials [] = Just Refl
noExistentials (_ : _) = Nothing

noEvidence :: forall {s}. foreach (ks :: List (RArg s)) -> Maybe (forgetRArgs ks :~: [])
noEvidence [] = Just Refl
noEvidence (_ : _) = Nothing

-- | Extend the equality of a retained scrutinee by exactly the chosen step.
retainedContext :: forall {d :: Nat} {n :: Nat} sig g. foreach (i :: Ty (Bounds d n)) (e :: Expr (Bounds d n)) (co :: Co (Bounds d n)) (r :: Ty (Bounds d n)) (as :: List (Expr (Bounds d n))) -> Reduced sig g (Bounds d n) (forgetE e) -> Reduced sig g (Bounds d n) (R.ECaseR (forgetTy i) (forgetE e) (forgetCo co) (forgetTy r) (forgetEs as))
retainedContext i e co r as (Reduced target st) = Reduced (ECaseR i target (CoTrans co (CoStep e target)) r as) (SCaseRScrut st)

appLeft :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (f :: Expr (Bounds d n)) (x :: Expr (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.EApp (forgetE f) (forgetE x)))
appLeft d n sig f x = do
    Reduced target st <- reduce d n sig f
    pure (Reduced (EApp target x) (SAppL st))
typeLeft :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (f :: Expr (Bounds d n)) (t :: Ty (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.ETApp (forgetE f) (forgetTy t)))
typeLeft d n sig f t = do
    Reduced target st <- reduce d n sig f
    pure (Reduced (ETApp target t) (STAppL st))
coLeft :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (f :: Expr (Bounds d n)) (k :: Co (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.ECoApp (forgetE f) (forgetCo k)))
coLeft d n sig f k = do
    Reduced target st <- reduce d n sig f
    pure (Reduced (ECoApp target k) (SCoAppL st))
repLeft :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (f :: Expr (Bounds d n)) (k :: RCo (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.ECoAppR (forgetE f) (forgetRCo k)))
repLeft d n sig f k = do
    Reduced target st <- reduce d n sig f
    pure (Reduced (ECoAppR target k) (SCoAppLR st))
castCong :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (v :: Expr (Bounds d n)) (co :: Co (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.ECast (forgetE v) (forgetCo co)))
castCong d n sig v co = do
    eq <- isCastNot (forgetE v)
    Reduced target st <- reduce d n sig v
    pure (Reduced (ECast target co) (SCastCong eq st))
repCong :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (v :: Expr (Bounds d n)) (co :: RCo (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.ECastR (forgetE v) (forgetRCo co)))
repCong d n sig v co = do
    eq <- isCastNot (forgetE v)
    Reduced target st <- reduce d n sig v
    pure (Reduced (ECastR target co) (SCastRCong eq st))

-- | A strict field can step or store a literal.
observe :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (e :: Expr (Bounds d n)) -> Maybe (Observation ELit (F.FiniteField sig g) e)
observe d n sig e = case e of
    ELit l -> Just (Observed (Is l))
    _ -> do
        Reduced target st <- reduce d n sig e
        pure (Reduces (Is target) (F.FiniteField (FieldReduces st)))
