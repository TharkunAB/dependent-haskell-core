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
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Indexed.Reduce.Arm
import DHCore.Dep.Indexed.Reduce.Binder
import qualified DHCore.Dep.Indexed.Reduce.Fields as F
import DHCore.Dep.Indexed.Reduce.Package (observedCase, observedField, openCase, openNested, releaseField)
import DHCore.Dep.Indexed.Reduce.Value (value)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Step (FunSubMult (..), LamValue (..), PrimFieldReduction (..), Step (..))
import DHCore.Dep.StrictFields (Observation (..))
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (Entry, isCastNot)
import Data.Fin.Dependent (Fin (..))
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
    ESubMult v sc -> case sc of
        SMCoOne _ _ _ _ _ -> case value sig v of
            Just vv -> Just (Reduced (EApp v x) (SSubMultAppOne vv))
            Nothing -> appLeft d n sig f x
        SMCoArr _ _ _ sc1 sc2 -> case value sig v of
            Just vv -> Just (Reduced (ESubMult (EApp v (ESubMult x sc1)) sc2) (SSubMultAppArr vv))
            Nothing -> appLeft d n sig f x
        SMCoPi _ _ _ _ scBody -> case value sig v of
            Just vv -> case termAt x of
                At repl eq -> Just (instantiateSubMult (EApp v x) repl scBody eq (SSubMultAppPi vv))
            Nothing -> appLeft d n sig f x
        _ -> appLeft d n sig f x
    ECastR v co -> case v of
        ELam tm mp a b -> Just (Reduced (ECastR (EApp (ELam tm mp a b) (ECastR x (RCoSym (RCoFunDom co)))) (RCoFunInst co x)) SPushRApp)
        ELamR tm vis mp a b -> Just (Reduced (ECastR (EApp (ELamR tm vis mp a b) (ECastR x (RCoSym (RCoFunDom co)))) (RCoFunInst co x)) SPushRAppR)
        ECoerceSize inner sc -> case sc of
            SubFun _ _ _ _ _ -> case value sig inner of
                Just vv -> Just (Reduced (ECastR (EApp v (ECastR x (RCoSym (RCoFunDom co)))) (RCoFunInst co x)) (SPushRAppCS vv))
                Nothing -> appLeft d n sig f x
            _ -> appLeft d n sig f x
        ESubMult inner sc -> case sc of
            SMCoOne _ _ _ _ _ -> case value sig inner of
                Just vv -> Just (Reduced (ECastR (EApp v (ECastR x (RCoSym (RCoFunDom co)))) (RCoFunInst co x)) (SPushRAppSM FSMOne vv))
                Nothing -> appLeft d n sig f x
            SMCoArr _ _ _ _ _ -> case value sig inner of
                Just vv -> Just (Reduced (ECastR (EApp v (ECastR x (RCoSym (RCoFunDom co)))) (RCoFunInst co x)) (SPushRAppSM FSMArr vv))
                Nothing -> appLeft d n sig f x
            SMCoPi _ _ _ _ _ -> case value sig inner of
                Just vv -> Just (Reduced (ECastR (EApp v (ECastR x (RCoSym (RCoFunDom co)))) (RCoFunInst co x)) (SPushRAppSM FSMPi vv))
                Nothing -> appLeft d n sig f x
            _ -> appLeft d n sig f x
        _ -> appLeft d n sig f x
    ECoerceSize v sc -> case sc of
        SubFun _ _ _ s1 s2 -> case value sig v of
            Just vv -> Just (Reduced (ECoerceSize (EApp v (ECoerceSize x s1)) s2) (SCoerceSizeAppFun vv))
            Nothing -> appLeft d n sig f x
        _ -> appLeft d n sig f x
    _ -> appLeft d n sig f x
reduce d n sig (ETApp f t) = case f of
    ETLam{} -> reduceBinder (ETApp f t)
    ESubMult v sc -> case sc of
        SMCoAll _ _ _ scBody -> case value sig v of
            Just vv -> case typeAt t of
                At repl eq -> Just (instantiateSubMult (ETApp v t) repl scBody eq (SSubMultTApp vv))
            Nothing -> typeLeft d n sig f t
        _ -> typeLeft d n sig f t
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
reduce d n sig (ESizeOrdApp f ev) = case f of
    ESizeOrdLam{} -> reduceBinder (ESizeOrdApp f ev)
    _ -> sizeOrdLeft d n sig f ev
reduce d n sig (ESizeSubApp f sc) = case f of
    ESizeSubLam{} -> reduceBinder (ESizeSubApp f sc)
    _ -> sizeSubLeft d n sig f sc
reduce d n sig (EForce j ev e) = case e of
    EDelay{} -> reduceBinder (EForce j ev e)
    ECoerceSize v sc -> case sc of
        SubDelay s _ _ _ _ le pw -> case value sig v of
            Just vv -> Just (instantiateSizeSubDelay (EForce j (SOrdTransLtLe s ev le) v) j ev pw (SForceSubDelay vv))
            Nothing -> forceLeft d n sig j ev e
        _ -> forceLeft d n sig j ev e
    _ -> forceLeft d n sig j ev e
reduce d n sig (ECoerceSize v sc) = case sc of
    SubRefl _ -> Just (Reduced v SCoerceSizeRefl)
    SubTrans s1 s2 -> Just (Reduced (ECoerceSize (ECoerceSize v s1) s2) SCoerceSizeTrans)
    SubCast sc0 co -> Just (Reduced (ECast (ECoerceSize (ECast v (CoSym (CoSizeSubL co))) sc0) (CoSizeSubR co)) SCoerceSizeCast)
    SubFun _ _ _ _ _ -> do
        Reduced target st <- reduce d n sig v
        pure (Reduced (ECoerceSize target sc) (SCoerceSizeCong Refl st))
    SubDelay _ _ _ _ _ _ _ -> do
        Reduced target st <- reduce d n sig v
        pure (Reduced (ECoerceSize target sc) (SCoerceSizeCong Refl st))
    SSubVar _ -> Nothing
reduce d n sig (ECon tag j ts ord xs ks es) = do
    F.Field fs st <- F.scan (observe d n sig) ord es
    pure (Reduced (ECon tag j ts ord xs ks fs) (SConField st))
reduce d n sig (ECase q scrut r as) = case scrut of
    ECon tag j ts ord xs ks es -> do
        result <- F.scan (observe d n sig) ord es
        case result of
            F.Ready ready -> do
                Arm a look <- lookupArm as j
                case applyArm ord a xs ks es of
                    ImageE (Is target) Refl -> Just (Reduced target (SCase ready look))
            F.Field fs st -> Just (Reduced (ECase q (ECon tag j ts ord xs ks fs) r as) (SCaseScrut (SConField st)))
    _ -> do
        Reduced target st <- reduce d n sig scrut
        pure (Reduced (ECase q target r as) (SCaseScrut st))
reduce d n sig (ECaseR q index scrut co r as) = case scrut of
    ECon tag j ts ord xs ks es -> do
        result <- F.scan (observe d n sig) ord es
        case result of
            F.Ready ready -> do
                Refl <- noExistentials xs
                Refl <- noEvidence ks
                Arm a look <- lookupArm as j
                case applyArm ord a [] [] es of
                    ImageE (Is target) Refl -> Just (Reduced (ECoApp target co) (SCaseR ready look))
            F.Field fs st -> Just (retainedContext q index (ECon tag j ts ord xs ks es) co r as (Reduced (ECon tag j ts ord xs ks fs) (SConField st)))
    _ -> retainedContext q index scrut co r as <$> reduce d n sig scrut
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
reduce d n sig (ECaseSolo scrut arm) = case scrut of
    ESolo field -> Just (Reduced (EApp arm field) SCaseSolo)
    _ -> do
        Reduced target st <- reduce d n sig scrut
        pure (Reduced (ECaseSolo target arm) (SCaseSoloScrut st))
reduce d n sig (ECast v co) = case v of
    EMatch m -> Just (Reduced (ECastR (EMatch m) (RCoSub co)) SCastMatch)
    EMultOne -> Just (Reduced (ECastR EMultOne (RCoSub co)) SCastMultOne)
    EMultMany -> Just (Reduced (ECastR EMultMany (RCoSub co)) SCastMultMany)
    EMultMul p q -> Just (Reduced (ECastR (EMultMul p q) (RCoSub co)) SCastMultMul)
    ESize0 -> Just (Reduced (ECastR ESize0 (RCoSub co)) SCastSize0)
    ESizeUp i -> Just (Reduced (ECastR (ESizeUp i) (RCoSub co)) SCastSizeUp)
    ESizeMax i j -> Just (Reduced (ECastR (ESizeMax i j) (RCoSub co)) SCastSizeMax)
    ESizeFin i -> Just (Reduced (ECastR (ESizeFin i) (RCoSub co)) SCastSizeFin)
    ESizeInfty -> Just (Reduced (ECastR ESizeInfty (RCoSub co)) SCastSizeInfty)
    ESolo field -> Just (Reduced (ECastR (ESolo field) (RCoSub co)) SCastSolo)
    ELit l -> Just (Reduced (ECastR (ELit l) (RCoSub co)) SCastLit)
    ELam tm mp a b -> Just (Reduced (ECastR (ELam tm mp a b) (RCoSub co)) (SCastLam LVLam))
    ELamR tm vis mp a b -> Just (Reduced (ECastR (ELamR tm vis mp a b) (RCoSub co)) (SCastLam LVLamR))
    ETLam tm k b -> Just (Reduced (ECastR (ETLam tm k b) (RCoSub co)) (SCastLam LVTLam))
    ECoLam t u b -> Just (Reduced (ECastR (ECoLam t u b) (RCoSub co)) (SCastLam LVCoLam))
    ECoLamR t u b -> Just (Reduced (ECastR (ECoLamR t u b) (RCoSub co)) (SCastLam LVCoLamR))
    ESizeOrdLam p b -> Just (Reduced (ECastR (ESizeOrdLam p b) (RCoSub co)) (SCastLam LVSizeOrdLam))
    ESizeSubLam a b e -> Just (Reduced (ECastR (ESizeSubLam a b e) (RCoSub co)) (SCastLam LVSizeSubLam))
    EDelay s i f b -> Just (Reduced (ECastR (EDelay s i f b) (RCoSub co)) SCastDelay)
    ECoerceSize inner sc -> case sc of
        SubFun _ _ _ _ _ -> case value sig inner of
            Just val -> Just (Reduced (ECastR v (RCoSub co)) (SCastCoerceSize Refl val))
            Nothing -> castCong d n sig v co
        SubDelay _ _ _ _ _ _ _ -> case value sig inner of
            Just val -> Just (Reduced (ECastR v (RCoSub co)) (SCastCoerceSize Refl val))
            Nothing -> castCong d n sig v co
        _ -> castCong d n sig v co
    EPack t w b -> case value sig b of
        Just val -> Just (Reduced (ECastR (EPack t w b) (RCoSub co)) (SCastPack val))
        Nothing -> castCong d n sig v co
    ESubMult inner sc -> case sc of
        SMCoOne _ _ _ _ _ -> case value sig inner of
            Just val -> Just (Reduced (ECastR v (RCoSub co)) (SCastSubMult Refl val))
            Nothing -> castCong d n sig v co
        SMCoArr _ _ _ _ _ -> case value sig inner of
            Just val -> Just (Reduced (ECastR v (RCoSub co)) (SCastSubMult Refl val))
            Nothing -> castCong d n sig v co
        SMCoAll _ _ _ _ -> case value sig inner of
            Just val -> Just (Reduced (ECastR v (RCoSub co)) (SCastSubMult Refl val))
            Nothing -> castCong d n sig v co
        SMCoPi _ _ _ _ _ -> case value sig inner of
            Just val -> Just (Reduced (ECastR v (RCoSub co)) (SCastSubMult Refl val))
            Nothing -> castCong d n sig v co
        _ -> castCong d n sig v co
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
reduce d n sig (ESubMult v sc) = case sc of
    SMCoRefl _ -> Just (Reduced v SSubMultRefl)
    SMCoTrans c1 c2 -> Just (Reduced (ESubMult (ESubMult v c1) c2) SSubMultTrans)
    SMCoOne _ _ _ _ _ -> do
        Reduced target st <- reduce d n sig v
        pure (Reduced (ESubMult target sc) (SSubMultCong Refl st))
    SMCoArr _ _ _ _ _ -> do
        Reduced target st <- reduce d n sig v
        pure (Reduced (ESubMult target sc) (SSubMultCong Refl st))
    SMCoAll _ _ _ _ -> do
        Reduced target st <- reduce d n sig v
        pure (Reduced (ESubMult target sc) (SSubMultCong Refl st))
    SMCoPi _ _ _ _ _ -> do
        Reduced target st <- reduce d n sig v
        pure (Reduced (ESubMult target sc) (SSubMultCong Refl st))
reduce _ _ _ (ELet mp a x b) = reduceBinder (ELet mp a x b)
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
reduce _ _ _ (EUnpackPack mp t w x b) = reduceBinder (EUnpackPack mp t w x b)
reduce d n sig (EPack schema witness v) = do
    Reduced target st <- reduce d n sig v
    pure (Reduced (EPack schema witness target) (SPackCong st))
reduce _ _ _ _ = Nothing

-- | Instantiate a sub-multiplicity coercion body and transport a step along its projection.
instantiateSubMult ::
    forall {d :: Nat} {n :: Nat} sig g e raw.
    foreach (inner :: Expr (Bounds d n)) (r :: O.Replacement (Bounds d n)) (sc :: SubMultCo (Bounds (Succ d) (Succ n))) ->
    O.forgetReplacement r :~: raw ->
    Step sig g e (R.ESubMult (forgetE inner) (R.substSubMultCo Zero raw (forgetSubMultCo sc))) ->
    Reduced sig g (Bounds d n) e
instantiateSubMult inner r sc Refl st = case O.forgetSubstSubMultCo FZ FZ Refl r sc of
    Refl -> Reduced (ESubMult inner (O.substSubMultCo FZ FZ r sc)) st

-- | Instantiate a 'SubDelay' pointwise witness at a size and ordering proof.
instantiateSizeSubDelay ::
    forall {d :: Nat} {n :: Nat} sig g e.
    foreach (inner :: Expr (Bounds d n)) (j :: Ty (Bounds d n)) (ev :: SizeOrdEv (Bounds d n)) (pw :: SizeSubEv (Bounds (Succ (Succ d)) (Succ (Succ n)))) ->
    Step sig g e (R.ECoerceSize (forgetE inner) (R.instSizeSubDelay (forgetSizeSub pw) (forgetTy j) (forgetSizeOrd ev))) ->
    Reduced sig g (Bounds d n) e
instantiateSizeSubDelay inner j ev pw st = case typeAt j of
    At tj Refl -> case O.forgetUnderBinder tj of
        Refl -> case O.forgetSubstSizeSub (FS FZ) (FS FZ) Refl (O.underBinder tj) pw of
            Refl -> case evidenceAt (RASizeOrd ev) of
                At rev Refl -> case O.forgetSubstSizeSub FZ FZ Refl rev (O.substSizeSub (FS FZ) (FS FZ) (O.underBinder tj) pw) of
                    Refl -> Reduced (ECoerceSize inner (O.substSizeSub FZ FZ rev (O.substSizeSub (FS FZ) (FS FZ) (O.underBinder tj) pw))) st

-- | Retained cases apply only to constructors without existential or evidence arguments.
noExistentials :: forall {s}. foreach (xs :: List (Ty s)) -> Maybe (forgetTys xs :~: [])
noExistentials [] = Just Refl
noExistentials (_ : _) = Nothing

noEvidence :: forall {s}. foreach (ks :: List (RArg s)) -> Maybe (forgetRArgs ks :~: [])
noEvidence [] = Just Refl
noEvidence (_ : _) = Nothing

-- | Extend the equality of a retained scrutinee by exactly the chosen step.
retainedContext :: forall {d :: Nat} {n :: Nat} sig g. foreach (q :: Ty (Bounds d n)) (i :: Ty (Bounds d n)) (e :: Expr (Bounds d n)) (co :: Co (Bounds d n)) (r :: Ty (Bounds d n)) (as :: List (Expr (Bounds d n))) -> Reduced sig g (Bounds d n) (forgetE e) -> Reduced sig g (Bounds d n) (R.ECaseR (forgetTy q) (forgetTy i) (forgetE e) (forgetCo co) (forgetTy r) (forgetEs as))
retainedContext q i e co r as (Reduced target st) = Reduced (ECaseR q i target (CoTrans co (CoStep e target)) r as) (SCaseRScrut st)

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
sizeOrdLeft :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (f :: Expr (Bounds d n)) (ev :: SizeOrdEv (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.ESizeOrdApp (forgetE f) (forgetSizeOrd ev)))
sizeOrdLeft d n sig f ev = do
    Reduced target st <- reduce d n sig f
    pure (Reduced (ESizeOrdApp target ev) (SSizeOrdAppL st))
sizeSubLeft :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (f :: Expr (Bounds d n)) (sc :: SizeSubEv (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.ESizeSubApp (forgetE f) (forgetSizeSub sc)))
sizeSubLeft d n sig f sc = do
    Reduced target st <- reduce d n sig f
    pure (Reduced (ESizeSubApp target sc) (SSizeSubAppL st))
forceLeft :: forall g. foreach (d :: Nat) (n :: Nat) (sig :: Sig) (j :: Ty (Bounds d n)) (ev :: SizeOrdEv (Bounds d n)) (e :: Expr (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (R.EForce (forgetTy j) (forgetSizeOrd ev) (forgetE e)))
forceLeft d n sig j ev e = do
    Reduced target st <- reduce d n sig e
    pure (Reduced (EForce j ev target) (SForceCong st))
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
