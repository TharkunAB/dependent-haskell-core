{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Eliminate a canonical local value without opening any enclosing package.
module DHCore.Dep.ScopedSelector.Principal (Principal (..), Observed (..), observe, observedTarget) where

import DHCore.Dep.Context (typeOfD)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Fresh (freshIndepTy)
import DHCore.Dep.Preserve (observeCase, observeCaseR)
import DHCore.Dep.Preserve.Open (openVisible)
import DHCore.Dep.Retained (RetFunView (..), retFunView)
import DHCore.Dep.ScopedSelector.Closing (closeFrames (..), closeStep)
import DHCore.Dep.ScopedSelector.Nesting (Frames (..), Nested (..))
import DHCore.Dep.Step (Step (..), Value, applyOrd (..))
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), tySubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))
import GHC.List (List)

-- | A principal elimination chooses the local binder or the actual constructor alternative.
data Principal sig src dst where
    Apply :: Principal sig (EApp (ELam tm mp a b) x) (substE Zero (termRepl x) b)
    ApplyRetained :: Principal sig (EApp (ELamR tm v mp a b) x) (substE Zero (termRepl x) b)
    Instantiate :: Principal sig (ETApp (ETLam tm k b) t) (substE Zero (typeRepl t) b)
    ApplyCo :: Principal sig (ECoApp (ECoLam t u b) c) (substE Zero (coerRepl c) b)
    ApplyCoR :: Principal sig (ECoAppR (ECoLamR t u b) c) (substE Zero (repRepl c) b)
    Match ::
        FieldsReady ELit ord es ->
        Lookup arms i alt ->
        Principal sig (ECase q (ECon d i ts ord xs cs es) r arms) (applyOrd ord alt xs cs es)
    MatchRetained ::
        FieldsReady ELit ord es ->
        Lookup arms j alt ->
        Principal sig (ECaseR q t (ECon d j ts ord [] [] es) c r arms) (ECoApp (applyOrd ord alt [] [] es) c)
    OpenReturned :: Value sig g v -> Principal sig (EUnpackPack mp schema w v b) (openPackBody w v b)

-- | The step uses the original body. Both nested configurations have the same packages.
data Observed sig g r ps e u where
    Observed ::
        Step sig local e u ->
        Nested sig g r ps u ->
        RStep (closeFrames ps (eraseTerm e)) (closeFrames ps (eraseTerm u)) ->
        Observed sig g r ps e u

-- | A runtime observation of the same source has this exact target.
observedTarget :: Observed sig g r ps e u -> RStep (closeFrames ps (eraseTerm e)) out -> out :~: closeFrames ps (eraseTerm u)
observedTarget (Observed _ _ st) actual = rStepUnique actual st

-- | Recover the local context from the types of the stored original packages.
frameContext :: foreach (sig :: Sig) (g :: List Entry) (ps :: List Expr) -> Frames sig g r ps local t -> Is local
frameContext _ g [] Base = Is g
frameContext sig g (p : ps) (Push package frames) = case frameContext sig g ps frames of
    Is local -> case typeOfD sig local p package of
        Is (TExists _ k b) -> Is (ETerm b : EType k : local)

principalStep :: Principal sig e u -> Step sig g e u
principalStep Apply = SBeta
principalStep ApplyRetained = SBetaR
principalStep Instantiate = STBeta
principalStep ApplyCo = SCoBeta
principalStep ApplyCoR = SCoBetaR
principalStep (Match ready at) = SCase ready at
principalStep (MatchRetained ready at) = SCaseR ready at
principalStep (OpenReturned _) = SUnpackPack

-- | A ready principal redex has no silent cast to discharge.
principalWeight :: foreach (e :: Expr) -> Principal sig e u -> headCastWeight e :~: Zero
principalWeight (EApp (ELam _ _ _ _) _) Apply = Refl
principalWeight (EApp (ELamR _ _ _ _ _) _) ApplyRetained = Refl
principalWeight (ETApp (ETLam _ _ _) _) Instantiate = Refl
principalWeight (ECoApp (ECoLam _ _ _) _) ApplyCo = Refl
principalWeight (ECoAppR (ECoLamR _ _ _) _) ApplyCoR = Refl
principalWeight (ECase _ (ECon _ _ _ ord _ _ es) _ _) (Match ready _) = readyWeight ord es ready
principalWeight (ECaseR _ _ (ECon _ _ _ ord _ _ es) _ _ _) (MatchRetained ready _) = readyWeight ord es ready
principalWeight (EUnpackPack _ _ _ _ _) (OpenReturned _) = Refl

-- | Eliminate the value in its local context. Package witnesses stay in that context.
observe ::
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Expr) (e :: Expr) ->
    Nested sig g r ps e -> Principal sig e u -> Observed sig g r ps e u
observe sig g ps e (Nested frames de) headRule = case frameContext sig g ps frames of
    Is local -> case principalWeight e headRule of
        Refl -> case eraseStepW sig e de (principalStep headRule) of
            SimZeroW _ impossible -> case impossible of {}
            SimOneW rs -> Observed (principalStep headRule) (Nested frames (reduce sig local e de headRule)) (closeStep ps (eraseTerm e) rs)

-- | Substitute the actual argument into the local typing derivation.
reduce :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> HasType sig g e r -> Principal sig e u -> HasType sig g u r
reduce sig g (EApp (ELam _ _ a body) e) (TyApp (TyLam _ _ db fr) de) Apply =
    case freshIndepTy @(termRepl e) @('Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)) fr of
        Refl -> tySubst sig Zero (ETerm a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
reduce _ _ (EApp (ELam _ _ _ _) _) (TyAppR df _) Apply = case df of {}
reduce sig g (EApp (ELamR tm vis mp a body) e) (TyAppR (TyLamR _ _ _ db) de) ApplyRetained =
    case typeOfD sig (ERet a : g) body db of
        Is b -> case retFunView tm vis mp a b of
            KeptRetained -> tySubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ERet a)) (HitRet (Is e) de)) db
reduce sig g (EApp (ELamR tm vis mp a body) e) (TyApp (TyLamR _ _ _ db) de) ApplyRetained =
    case typeOfD sig (ERet a : g) body db of
        Is b -> case retFunView tm vis mp a b of
            RequiredUnused fresh -> case freshIndepTy @(termRepl e) @('Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)) fresh of
                Refl -> tySubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ERet a)) (HitRet (Is e) de)) db
reduce sig g (ETApp (ETLam _ k body) t) (TyTApp (TyTLam _ _ db) kt) Instantiate =
    tySubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect t) body (SZ (Is (EType k)) (HitType (Is t) kt)) db
reduce sig g (ECoApp (ECoLam t1 t2 body) co) (TyCoApp (TyCoLam _ _ _ db) dc) ApplyCo =
    tySubst sig Zero (ECoer t1 t2 : g) g (RANom co) (ETy unitBody) body (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) dc)) db
reduce sig g (ECoAppR (ECoLamR t1 t2 body) co) (TyCoAppR (TyCoLamR _ _ _ db) dc) ApplyCoR =
    tySubst sig Zero (ECoerR t1 t2 : g) g (RARep co) (ETy unitBody) body (SZ (Is (ECoerR t1 t2)) (HitRep (Is co) dc)) db
reduce sig g (ECase q (ECon d i ts ord xs cs es) r arms) dcase (Match _ at) = observeCase sig g q d i ts ord xs cs es r arms dcase at
reduce sig g (ECaseR q t (ECon d i ts ord [] [] es) c r arms) dcase (MatchRetained _ at) = observeCaseR sig g q t d i ts ord es c r arms dcase at
reduce sig g (EUnpackPack _ (TExists _ k a) w v b) (TyUnpackPack _ (Is r) (TyPack _ kw dv) db) (OpenReturned _) = openVisible sig g k a w v b r kw dv db
