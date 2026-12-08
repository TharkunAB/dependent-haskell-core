{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Reduction of binders with a finite result and its original Core step.
module DHCore.Dep.Indexed.Reduce.Binder (Reduced (..), reduceBinder (..), instantiate, ReplacementAt (..), termAt, typeAt, evidenceAt) where

import DHCore.Dep.Indexed
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Indexed.Reflect (UnitAt (..), forgetUnreflect, unitAt, unreflect (..))
import DHCore.Dep.Sig (Sig, typeRetKindDec)
import DHCore.Dep.Step (Step (..))
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (Entry, isCastNot)
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A reduction that preserves both de Bruijn bounds.
type Reduced :: Sig -> List Entry -> Scope -> R.Expr -> Type
data Reduced sig g s e where
    Reduced :: foreach (target :: Expr s) -> Step sig g e (forgetE target) -> Reduced sig g s e

-- | Instantiate a finite body and transport the step along its projection.
instantiate ::
    forall {d :: Nat} {n :: Nat} sig g e raw.
    foreach (r :: O.Replacement (Bounds d n)) (b :: Expr (Bounds (Succ d) (Succ n))) ->
    O.forgetReplacement r :~: raw ->
    Step sig g e (R.substE Zero raw (forgetE b)) ->
    Reduced sig g (Bounds d n) e
instantiate r b Refl st = case O.forgetSubstE FZ FZ Refl r b of
    Refl -> Reduced (O.substE FZ FZ r b) st

-- | Carry a finite representation of an existing substitution.
data ReplacementAt (s :: Scope) (raw :: R.Repl) where
    At :: foreach (r :: O.Replacement s) -> O.forgetReplacement r :~: raw -> ReplacementAt s raw

-- | Represent the substitution for an ordinary term binder.
termAt :: forall {d :: Nat} {n :: Nat}. foreach (e :: Expr (Bounds d n)) -> ReplacementAt (Bounds d n) (R.termRepl (forgetE e))
termAt e = case unitAt of
    UnitAt u Refl -> case O.forgetCohReplacement (CoRefl u) e of
        Refl -> At (O.cohReplacement (CoRefl u) e) Refl

-- | Represent a type argument in all three syntactic namespaces.
typeAt :: forall {d :: Nat} {n :: Nat}. foreach (t :: Ty (Bounds d n)) -> ReplacementAt (Bounds d n) (R.typeRepl (forgetTy t))
typeAt t = case forgetUnreflect t of
    Refl -> case termAt (unreflect t) of At value eq -> At value eq

-- | Replace evidence at its original role and close its unused positions.
evidenceAt :: forall {d :: Nat} {n :: Nat}. foreach (k :: RArg (Bounds d n)) -> ReplacementAt (Bounds d n) ('R.Repl R.unitBody (forgetRArg k) (R.ETy R.unitBody))
evidenceAt k = case unitAt of
    UnitAt u Refl -> At (O.Replacement u k (ETy u)) Refl

-- | Instantiate the private witness under the field binder, then replace the field.
openBody :: forall {d :: Nat} {n :: Nat} sig g source. foreach (t :: Ty (Bounds d n)) (x :: Expr (Bounds d n)) (body :: Expr (Bounds (Succ (Succ d)) (Succ (Succ n)))) -> Step sig g source (R.openPackBody (forgetTy t) (forgetE x) (forgetE body)) -> Reduced sig g (Bounds d n) source
openBody t x body st = case typeAt t of
    At witness Refl -> case O.forgetUnderBinder witness of
        Refl -> case O.forgetSubstE (FS FZ) (FS FZ) Refl (O.underBinder witness) body of
            Refl -> case termAt x of
                At r eq -> instantiate r (O.substE (FS FZ) (FS FZ) (O.underBinder witness) body) eq st

-- | Reduce a binder or observe a flag in its finite evaluation context.
reduceBinder :: forall {d :: Nat} {n :: Nat} sig g. foreach (e :: Expr (Bounds d n)) -> Maybe (Reduced sig g (Bounds d n) (forgetE e))
reduceBinder (EApp f x) = case f of
    ELam _ _ _ body -> case termAt x of At r eq -> Just (instantiate r body eq SBeta)
    ELamR _ _ _ _ body -> case termAt x of At r eq -> Just (instantiate r body eq SBetaR)
    _ -> do
        Reduced target st <- reduceBinder f
        pure (Reduced (EApp target x) (SAppL st))
reduceBinder (ETApp f t) = case f of
    ETLam _ _ body -> case typeAt t of At r eq -> Just (instantiate r body eq STBeta)
    _ -> do
        Reduced target st <- reduceBinder f
        pure (Reduced (ETApp target t) (STAppL st))
reduceBinder (ECoApp f k) = case f of
    ECoLam _ _ body -> case evidenceAt (RANom k) of At value eq -> Just (instantiate value body eq SCoBeta)
    _ -> do
        Reduced target st <- reduceBinder f
        pure (Reduced (ECoApp target k) (SCoAppL st))
reduceBinder (ECoAppR f k) = case f of
    ECoLamR _ _ body -> case evidenceAt (RARep k) of At value eq -> Just (instantiate value body eq SCoBetaR)
    _ -> do
        Reduced target st <- reduceBinder f
        pure (Reduced (ECoAppR target k) (SCoAppLR st))
reduceBinder (ESizeOrdApp f ev) = case f of
    ESizeOrdLam _ body -> case evidenceAt (RASizeOrd ev) of At value eq -> Just (instantiate value body eq SSizeOrdBeta)
    _ -> do
        Reduced target st <- reduceBinder f
        pure (Reduced (ESizeOrdApp target ev) (SSizeOrdAppL st))
reduceBinder (ESizeSubApp f sc) = case f of
    ESizeSubLam _ _ body -> case evidenceAt (RASizeSub sc) of At value eq -> Just (instantiate value body eq SSizeSubBeta)
    _ -> do
        Reduced target st <- reduceBinder f
        pure (Reduced (ESizeSubApp target sc) (SSizeSubAppL st))
reduceBinder (EForce j ev d) = case d of
    EDelay _ _ _ body -> Just (Reduced (ESizeOrdApp (ETApp body j) ev) SForceBeta)
    _ -> do
        Reduced target st <- reduceBinder d
        pure (Reduced (EForce j ev target) (SForceCong st))
reduceBinder (ECoerceSize e (SubRefl _)) = Just (Reduced e SCoerceSizeRefl)
reduceBinder (ECoerceSize e (SubTrans s1 s2)) = Just (Reduced (ECoerceSize (ECoerceSize e s1) s2) SCoerceSizeTrans)
reduceBinder (ECoerceSize e (SubCast sc co)) = Just (Reduced (ECast (ECoerceSize (ECast e (CoSym (CoSizeSubL co))) sc) (CoSizeSubR co)) SCoerceSizeCast)
reduceBinder (ECoerceSize e sc@(SubFun _ _ _ _ _)) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECoerceSize target sc) (SCoerceSizeCong Refl st))
reduceBinder (ECoerceSize e sc@(SubDelay _ _ _ _ _ _ _)) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECoerceSize target sc) (SCoerceSizeCong Refl st))
reduceBinder (ELet _ _ x body) = case termAt x of At r eq -> Just (instantiate r body eq SLet)
reduceBinder (EFix a body) = case termAt (EFix a body) of At r eq -> Just (instantiate r body eq SFix)
reduceBinder (EUnpackPack _ _ t x body) = Just (openBody t x body SUnpackPack)
reduceBinder (EUnpack _ (TExists f k b) p _ body) = do
    trk <- typeRetKindDec (forgetK k)
    pure (openBody (THidden p) (EPrivateField (TExists f k b) p p) body (SUnpack trk))
reduceBinder (EPack schema witness e) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (EPack schema witness target) (SPackCong st))
reduceBinder (ESubMult e (SMCoRefl _)) = Just (Reduced e SSubMultRefl)
reduceBinder (ESubMult e (SMCoTrans c1 c2)) = Just (Reduced (ESubMult (ESubMult e c1) c2) SSubMultTrans)
reduceBinder (ESubMult e sc@(SMCoOne _ _ _ _ _)) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ESubMult target sc) (SSubMultCong Refl st))
reduceBinder (ESubMult e sc@(SMCoArr _ _ _ _ _)) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ESubMult target sc) (SSubMultCong Refl st))
reduceBinder (ESubMult e sc@(SMCoAll _ _ _ _)) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ESubMult target sc) (SSubMultCong Refl st))
reduceBinder (ESubMult e sc@(SMCoPi _ _ _ _ _)) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ESubMult target sc) (SSubMultCong Refl st))
reduceBinder (ECast e co) = case e of
    ECast inner c1 -> Just (Reduced (ECast inner (CoTrans c1 co)) SCastTrans)
    ECastR inner r1 -> Just (Reduced (ECastR inner (RCoTrans r1 (RCoSub co))) SCastNomR)
    _ -> do
        eq <- isCastNot (forgetE e)
        Reduced target st <- reduceBinder e
        pure (Reduced (ECast target co) (SCastCong eq st))
reduceBinder (ECastR e co) = case e of
    ECast inner c1 -> Just (Reduced (ECastR inner (RCoTrans (RCoSub c1) co)) SCastRNom)
    ECastR inner r1 -> Just (Reduced (ECastR inner (RCoTrans r1 co)) SCastRTrans)
    _ -> do
        eq <- isCastNot (forgetE e)
        Reduced target st <- reduceBinder e
        pure (Reduced (ECastR target co) (SCastRCong eq st))
reduceBinder (ECase q e ty arms) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECase q target ty arms) (SCaseScrut st))
reduceBinder (ECaseR q arg e co ty arms) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECaseR q arg target (CoTrans co (CoStep e target)) ty arms) (SCaseRScrut st))
reduceBinder (ECaseLit e ty keys arms def) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECaseLit target ty keys arms def) (SCaseLitScrut st))
reduceBinder (ECaseMatch (EMatch R.Matchable) _ m _) = Just (Reduced m SCaseMatchM)
reduceBinder (ECaseMatch (ECastR (EMatch R.Matchable) _) _ m _) = Just (Reduced m SCaseMatchCastM)
reduceBinder (ECaseMatch (EMatch R.Unmatchable) _ _ u) = Just (Reduced u SCaseMatchU)
reduceBinder (ECaseMatch (ECastR (EMatch R.Unmatchable) _) _ _ u) = Just (Reduced u SCaseMatchCastU)
reduceBinder (ECaseMatch e ty m u) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECaseMatch target ty m u) (SCaseMatchScrut st))
reduceBinder _ = Nothing
