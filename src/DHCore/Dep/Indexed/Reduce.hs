{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Reduction of binders with a finite result and its original Core step.
module DHCore.Dep.Indexed.Reduce (Reduced (..), reduceBinder (..)) where

import DHCore.Dep.Indexed
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (Step (..))
import qualified DHCore.Dep.Syntax as R
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A reduction that preserves both de Bruijn bounds.
type Reduced :: Sig -> Scope -> R.Expr -> Type
data Reduced sig s e where
    Reduced :: foreach (target :: Expr s) -> Step sig e (forgetE target) -> Reduced sig s e

-- | Recover a type argument as an expression in its original scope.
unreflect :: forall {d :: Nat} {n :: Nat}. Ty (Bounds d n) -> Expr (Bounds d n)
unreflect TMatchability = ETy TMatchability
unreflect (TVar x) = EVar x
unreflect (TPro d i ts fs) = ECon d i ts (R.tagsTmTys (forgetTys fs)) [] [] (unreflects fs)
unreflect (TTm e) = e
unreflect (TArr mf a b) = ETy (TArr mf a b)
unreflect (TAll mf k b) = ETy (TAll mf k b)
unreflect (TExists flag k b) = ETy (TExists flag k b)
unreflect (TPi vis a b) = ETy (TPi vis a b)
unreflect (TCoArr t1 t2 b) = ETy (TCoArr t1 t2 b)
unreflect (TCoArrR t1 t2 b) = ETy (TCoArrR t1 t2 b)
unreflect (TFam f args) = ETy (TFam f args)
unreflect (TCon d) = ETy (TCon d)
unreflect (TPrim p) = ETy (TPrim p)
unreflect (TApp f a) = ETy (TApp f a)
unreflect (TCast t rco) = ETy (TCast t rco)

unreflects :: forall {d :: Nat} {n :: Nat}. List (Ty (Bounds d n)) -> List (Expr (Bounds d n))
unreflects [] = []
unreflects (t : ts) = unreflect t : unreflects ts

-- | Finite type arguments produce the same expression as their raw projection.
forgetUnreflect :: forall {d :: Nat} {n :: Nat}. foreach (t :: Ty (Bounds d n)) -> forgetE (unreflect t) :~: R.unreflect (forgetTy t)
forgetUnreflect TMatchability = Refl
forgetUnreflect (TVar x) = Refl
forgetUnreflect (TPro d i ts fs) = case forgetUnreflects fs of Refl -> Refl
forgetUnreflect (TTm e) = Refl
forgetUnreflect (TArr mf a b) = Refl
forgetUnreflect (TAll mf k b) = Refl
forgetUnreflect (TExists flag k b) = Refl
forgetUnreflect (TPi vis a b) = Refl
forgetUnreflect (TCoArr t1 t2 b) = Refl
forgetUnreflect (TCoArrR t1 t2 b) = Refl
forgetUnreflect (TFam _ _) = Refl
forgetUnreflect (TCon d) = Refl
forgetUnreflect (TPrim p) = Refl
forgetUnreflect (TApp f a) = Refl
forgetUnreflect (TCast t rco) = Refl

forgetUnreflects :: forall {d :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds d n))) -> forgetEs (unreflects ts) :~: R.unreflects (forgetTys ts)
forgetUnreflects [] = Refl
forgetUnreflects (t : ts) = case forgetUnreflect t of Refl -> case forgetUnreflects ts of Refl -> Refl

-- | Instantiate a finite body and transport the step along its projection.
instantiate ::
    forall {d :: Nat} {n :: Nat} sig e raw.
    foreach (r :: O.Replacement (Bounds d n)) (b :: Expr (Bounds (Succ d) (Succ n))) ->
    O.forgetReplacement r :~: raw ->
    Step sig e (R.substE Zero raw (forgetE b)) ->
    Reduced sig (Bounds d n) e
instantiate r b Refl st = case O.forgetSubstE FZ FZ Refl r b of
    Refl -> Reduced (O.substE FZ FZ r b) st

-- | Carry a finite representation of an existing substitution.
data ReplacementAt (s :: Scope) (raw :: R.Repl) where
    At :: foreach (r :: O.Replacement s) -> O.forgetReplacement r :~: raw -> ReplacementAt s raw

-- | The dummy type has the same projection in every telescope.
data UnitAt (s :: Scope) where
    UnitAt :: foreach (t :: Ty s) -> forgetTy t :~: (R.TAll (R.TTm (R.EMatch R.Unmatchable)) R.KType (R.TArr (R.TTm (R.EMatch R.Unmatchable)) (R.TVar Zero) (R.TVar Zero))) -> UnitAt s

unitAt :: forall {d :: Nat} {n :: Nat}. UnitAt (Bounds d n)
unitAt = UnitAt (TAll (TTm (EMatch R.Unmatchable)) KType (TArr (TTm (EMatch R.Unmatchable)) (TVar FZ) (TVar FZ))) Refl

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
evidenceAt :: forall {d :: Nat} {n :: Nat}. foreach (k :: RArg (Bounds d n)) -> ReplacementAt (Bounds d n) ('R.Repl (R.TAll (R.TTm (R.EMatch R.Unmatchable)) R.KType (R.TArr (R.TTm (R.EMatch R.Unmatchable)) (R.TVar Zero) (R.TVar Zero))) (forgetRArg k) (R.ETy (R.TAll (R.TTm (R.EMatch R.Unmatchable)) R.KType (R.TArr (R.TTm (R.EMatch R.Unmatchable)) (R.TVar Zero) (R.TVar Zero)))))
evidenceAt k = case unitAt of
    UnitAt u Refl -> At (O.Replacement u k (ETy u)) Refl

-- | Reduce a binder or observe a flag in its finite evaluation context.
reduceBinder :: forall {d :: Nat} {n :: Nat} sig. foreach (e :: Expr (Bounds d n)) -> Maybe (Reduced sig (Bounds d n) (forgetE e))
reduceBinder (EApp f x) = case f of
    ELam _ body -> case termAt x of At r eq -> Just (instantiate r body eq SBeta)
    ELamR _ _ body -> case termAt x of At r eq -> Just (instantiate r body eq SBetaR)
    _ -> do
        Reduced target st <- reduceBinder f
        pure (Reduced (EApp target x) (SAppL st))
reduceBinder (ETApp f t) = case f of
    ETLam _ body -> case typeAt t of At r eq -> Just (instantiate r body eq STBeta)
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
reduceBinder (ELet _ x body) = case termAt x of At r eq -> Just (instantiate r body eq SLet)
reduceBinder (EFix a body) = case termAt (EFix a body) of At r eq -> Just (instantiate r body eq SFix)
reduceBinder (EUnpackPack _ t x body) = case typeAt t of
    At witness Refl -> case O.forgetUnderBinder witness of
        Refl -> case O.forgetSubstE (FS FZ) (FS FZ) Refl (O.underBinder witness) body of
            Refl -> case termAt x of
                At r eq -> Just (instantiate r (O.substE (FS FZ) (FS FZ) (O.underBinder witness) body) eq SUnpackPack)
reduceBinder (EPack schema witness e) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (EPack schema witness target) (SPackCong st))
reduceBinder (ECast e co) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECast target co) (SCastCong st))
reduceBinder (ECastR e co) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECastR target co) (SCastRCong st))
reduceBinder (ECase e ty arms) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECase target ty arms) (SCaseScrut st))
reduceBinder (ECaseR arg e co ty arms) = do
    Reduced target st <- reduceBinder e
    pure (Reduced (ECaseR arg target (CoTrans co (CoStep e target)) ty arms) (SCaseRScrut st))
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
