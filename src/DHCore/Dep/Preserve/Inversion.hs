{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Recover coercion endpoints and invert the kinding of curried applications.
module DHCore.Dep.Preserve.Inversion (
    CoEndsOk (..),
    coEndsOk (..),
    RCoEndsOk (..),
    rcoEndsOk (..),
    SplitAppKind (..),
    AppChain (..),
    splitAppKind (..),
) where

import DHCore.Dep.Context (NoCoer (..), coEnds, isConSpineVal, noCoerLookup, noRCoerLookup, rcoEnds)
import DHCore.Dep.Ends (
    coLeft (..),
    coLefts (..),
    coRight (..),
    coRights (..),
    domEnd (..),
    funInstEnd (..),
    instSlotCons (..),
    instSlotOf (..),
    instSlotRCons (..),
    instSlotROf (..),
    instSlotRRCons (..),
    instSlotRROf (..),
    lookupNthMay,
    pushEsOrd (..),
    pushEsOrdR (..),
    pushKosOrd (..),
    pushKosOrdR (..),
    pushXsOrd (..),
    pushXsOrdR (..),
    rcoArgLefts (..),
    rcoArgRights (..),
    rcoLeft (..),
    rcoRight (..),
    ruleAtLookup (..),
 )
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Params (addNatSuccR, addNatZeroR)
import DHCore.Dep.Retained (FunView (..))
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Is (..),
    Is2 (..),
    Lookup (..),
    Sig,
    instSlotAt (..),
    lookupVal (..),
    slotOrder (..),
 )
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), RArg (..), RCo (..), Ty (..), addNat (..), applyTyArgs (..), instTm (..), revTys (..), substKind (..), tConSpine (..), tyArgs (..), typeRepl (..))
import DHCore.Dep.Typing (CoArgs (..), CoHas (..), Entry (..), HasKind (..), RCoArgs (..), RCoHas (..), TypeRetKind)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | 'instSlotCons' at a looked-up constructor.
instSlotConsLookup ::
    foreach (cs :: List Con) (j :: Nat) (k :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    instSlotCons cs j k env xs kos es :~: instSlotAt slots k (tyArgs env) xs kos es
instSlotConsLookup (MkCon _ : _) Zero _ _ _ _ _ LHere = Refl
instSlotConsLookup (MkCon _ : cs) (Succ j) k env xs kos es (LThere l) = instSlotConsLookup cs j k env xs kos es l
instSlotConsLookup [] _ _ _ _ _ _ l = case l of {}

-- | 'instSlotOf' at a looked-up constructor of a signature.
instSlotOfLookup ::
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (env :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    instSlotOf sig d j k env xs kos es :~: instSlotAt slots k (tyArgs env) xs kos es
instSlotOfLookup (MkDecl _ cs : _) j k env xs kos es LHere lc = instSlotConsLookup cs j k env xs kos es lc
instSlotOfLookup (MkDecl _ _ : sig) j k env xs kos es (LThere ld) lc = instSlotOfLookup sig j k env xs kos es ld lc
instSlotOfLookup (MkNewDecl _ _ : sig) j k env xs kos es (LThere ld) lc = instSlotOfLookup sig j k env xs kos es ld lc
instSlotOfLookup (MkFamilyDecl _ _ _ : sig) j k env xs kos es (LThere ld) lc = instSlotOfLookup sig j k env xs kos es ld lc
instSlotOfLookup [] _ _ _ _ _ _ ld _ = case ld of {}

-- | 'instSlotRCons' at a looked-up constructor.
instSlotRConsLookup ::
    foreach (cs :: List Con) (a :: Nat) (j :: Nat) (k :: Nat) (env :: List Ty) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    instSlotRCons cs a j k env co xs kos es
        :~: instSlotAt
                slots
                k
                (tyArgs env)
                (pushXsOrd (slotOrder slots) (addNat a j) co xs Zero xs kos es)
                (pushKosOrd (slotOrder slots) (addNat a j) co xs Zero kos es kos es)
                (pushEsOrd (slotOrder slots) (addNat a j) co xs Zero kos es kos es)
instSlotRConsLookup (MkCon _ : _) a Zero _ _ _ _ _ _ LHere = case addNatZeroR a of
    Refl -> Refl
instSlotRConsLookup (MkCon _ : cs) a (Succ j) k env co xs kos es (LThere l) = case addNatSuccR a j of
    Refl -> instSlotRConsLookup cs (Succ a) j k env co xs kos es l
instSlotRConsLookup [] _ _ _ _ _ _ _ _ l = case l of {}

-- | 'instSlotROf' at a looked-up constructor of a signature.
instSlotROfLookup ::
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (env :: List Ty) (co :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    instSlotROf sig d j k env co xs kos es
        :~: instSlotAt
                slots
                k
                (tyArgs env)
                (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
                (pushKosOrd (slotOrder slots) j co xs Zero kos es kos es)
                (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
instSlotROfLookup (MkDecl _ cs : _) j k env co xs kos es LHere lc = instSlotRConsLookup cs Zero j k env co xs kos es lc
instSlotROfLookup (MkDecl _ _ : sig) j k env co xs kos es (LThere ld) lc = instSlotROfLookup sig j k env co xs kos es ld lc
instSlotROfLookup (MkNewDecl _ _ : sig) j k env co xs kos es (LThere ld) lc = instSlotROfLookup sig j k env co xs kos es ld lc
instSlotROfLookup (MkFamilyDecl _ _ _ : sig) j k env co xs kos es (LThere ld) lc = instSlotROfLookup sig j k env co xs kos es ld lc
instSlotROfLookup [] _ _ _ _ _ _ _ ld _ = case ld of {}

-- | 'instSlotRRCons' at a looked-up constructor.
instSlotRRConsLookup ::
    foreach (cs :: List Con) (a :: Nat) (j :: Nat) (k :: Nat) (env :: List Ty) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    instSlotRRCons cs a j k env rco xs kos es
        :~: instSlotAt
                slots
                k
                (tyArgs env)
                (pushXsOrdR (slotOrder slots) (addNat a j) rco xs Zero xs kos es)
                (pushKosOrdR (slotOrder slots) (addNat a j) rco xs Zero kos es kos es)
                (pushEsOrdR (slotOrder slots) (addNat a j) rco xs Zero kos es kos es)
instSlotRRConsLookup (MkCon _ : _) a Zero _ _ _ _ _ _ LHere = case addNatZeroR a of
    Refl -> Refl
instSlotRRConsLookup (MkCon _ : cs) a (Succ j) k env rco xs kos es (LThere l) = case addNatSuccR a j of
    Refl -> instSlotRRConsLookup cs (Succ a) j k env rco xs kos es l
instSlotRRConsLookup [] _ _ _ _ _ _ _ _ l = case l of {}

-- | 'instSlotRROf' at a looked-up constructor of a signature.
instSlotRROfLookup ::
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (env :: List Ty) (rco :: RCo) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    instSlotRROf sig d j k env rco xs kos es
        :~: instSlotAt
                slots
                k
                (tyArgs env)
                (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
instSlotRROfLookup (MkDecl _ cs : _) j k env rco xs kos es LHere lc = instSlotRRConsLookup cs Zero j k env rco xs kos es lc
instSlotRROfLookup (MkDecl _ _ : sig) j k env rco xs kos es (LThere ld) lc = instSlotRROfLookup sig j k env rco xs kos es ld lc
instSlotRROfLookup (MkNewDecl _ _ : sig) j k env rco xs kos es (LThere ld) lc = instSlotRROfLookup sig j k env rco xs kos es ld lc
instSlotRROfLookup (MkFamilyDecl _ _ _ : sig) j k env rco xs kos es (LThere ld) lc = instSlotRROfLookup sig j k env rco xs kos es ld lc
instSlotRROfLookup [] _ _ _ _ _ _ _ ld _ = case ld of {}

-- | 'coLeft' and 'coRight' compute the types of a coercion in a coercion-free context.
type CoEndsOk :: Sig -> Co -> Ty -> Ty -> Type
data CoEndsOk sig co t1 t2 where
    CoEndsOk :: coLeft sig co :~: Just t1 -> coRight sig co :~: Just t2 -> CoEndsOk sig co t1 t2

-- | 'CoEndsOk' on each coercion of a list.
type CoEndsArgsOk :: Sig -> List Co -> List Ty -> List Ty -> Type
data CoEndsArgsOk sig kos ts1 ts2 where
    CoEndsArgsOk :: coLefts sig kos :~: Just ts1 -> coRights sig kos :~: Just ts2 -> CoEndsArgsOk sig kos ts1 ts2

-- | 'rcoLeft' and 'rcoRight' compute the types of a representational coercion.
type RCoEndsOk :: Sig -> RCo -> Ty -> Ty -> Type
data RCoEndsOk sig rco t1 t2 where
    RCoEndsOk :: rcoLeft sig rco :~: Just t1 -> rcoRight sig rco :~: Just t2 -> RCoEndsOk sig rco t1 t2

-- | 'RCoEndsOk' on role-tagged coercion arguments.
type RCoEndsArgsOk :: Sig -> List RArg -> List Ty -> List Ty -> Type
data RCoEndsArgsOk sig rargs ts1 ts2 where
    RCoEndsArgsOk :: rcoArgLefts sig rargs :~: Just ts1 -> rcoArgRights sig rargs :~: Just ts2 -> RCoEndsArgsOk sig rargs ts1 ts2

-- | Recover the domain of either function representation.
viewDomEnd :: FunView t a b -> domEnd (Just t) :~: Just a
viewDomEnd OrdinaryFun = Refl
viewDomEnd RetainedFun = Refl

-- | Instantiate the scoped body supplied by a function view.
viewInstEnd :: foreach (e :: Expr) -> FunView t a b -> funInstEnd e (Just t) :~: Just (instTm b e)
viewInstEnd _ OrdinaryFun = Refl
viewInstEnd _ RetainedFun = Refl

-- | The types of a coercion in a coercion-free context are the results of 'coLeft' and 'coRight'.
coEndsOk :: foreach (sig :: Sig) (g :: List Entry) (co :: Co) -> NoCoer g -> CoHas sig g co t1 t2 -> CoEndsOk sig co t1 t2
coEndsOk _ _ (CoRefl _) _ CRefl = CoEndsOk Refl Refl
coEndsOk sig g (CoSym co) nc (CSym c) = case coEndsOk sig g co nc c of
    CoEndsOk l r -> CoEndsOk r l
coEndsOk sig g (CoTrans c1 c2) nc (CTrans d1 d2) = case coEndsOk sig g c1 nc d1 of
    CoEndsOk l _ -> case coEndsOk sig g c2 nc d2 of
        CoEndsOk _ r -> CoEndsOk l r
coEndsOk _ g (CoVar _) nc (CVar l) = noCoerLookup g nc l
coEndsOk sig _ (CoFamily _ _ _ _) _ (CFamily l li _ _) = case lookupVal sig l of
    Is (MkFamilyDecl _ _ rules) -> case lookupVal rules li of
        Is (MkFamilyRule _ _ _) -> case ruleAtLookup sig l li of Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoFamilyCong _ cs) nc (CFamilyCong _ ds _ _) = case coEndsArgsOk sig g cs nc ds of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCon _ kos) nc (CCon cs) = case coEndsArgsOk sig g kos nc cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoApp c1 c2) nc (CApp d1 d2 _ _) = case coEndsOk sig g c1 nc d1 of
    CoEndsOk Refl Refl -> case coEndsOk sig g c2 nc d2 of
        CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAppL co) nc (CAppL _ _ d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAppR co) nc (CAppR _ _ d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoPro _ _ _ kos) nc (CPro cs) = case coEndsArgsOk sig g kos nc cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk _ _ (CoStep _ _) _ (CStep _ _) = CoEndsOk Refl Refl
coEndsOk sig g (CoCaseR i _ _ r s ks) nc (CCaseR di dr ds da _ _) = case coEndsOk sig g i nc di of
    CoEndsOk Refl Refl -> case coEndsOk sig g r nc dr of
        CoEndsOk Refl Refl -> case coEndsOk sig g s nc ds of
            CoEndsOk Refl Refl -> case coEndsArgsOk sig g ks nc da of
                CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCase r s ks) nc (CCase dr ds da _ _) = case coEndsOk sig g r nc dr of
    CoEndsOk Refl Refl -> case coEndsOk sig g s nc ds of
        CoEndsOk Refl Refl -> case coEndsArgsOk sig g ks nc da of
            CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCall _ kos) nc (CCall cs) = case coEndsArgsOk sig g kos nc cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoArr mf c1 c2) nc (CArr _ d1 d2) = case coEndsOk sig g c1 nc d1 of
    CoEndsOk Refl Refl -> case coEndsOk sig g c2 nc d2 of
        CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAllFunBody _ fc _ _ _) nc (CAllFunBody df _ _) = case coEndsOk sig g fc nc df of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAllIndexDom _ _ dc _) nc (CAllIndexDom df _ _ _) = case coEndsOk sig g dc nc df of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAllFunFlag _ fc _ _ _) nc (CAllFunFlag df _ _ _) = case coEndsOk sig g fc nc df of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAll mf k co) nc (CAll _ _ d) = case coEndsOk sig (EType k : g) co (NCType nc) d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoExists _ scoped) nc (CExists d _ _) = case coEndsOk sig g scoped nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoPi _ _ a co) nc (CPi _ _ _ _ d) = case coEndsOk sig (ERet a : g) co (NCRet nc) d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoPiD _ _ c1 c2) nc (CPiD _ d1 _ _ _ _ d2) = case coEnds sig g c1 d1 of
    Is2 a1 _ -> case coEndsOk sig g c1 nc d1 of
        CoEndsOk Refl Refl -> case coEndsOk sig (ERet a1 : g) c2 (NCRet nc) d2 of
            CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoPiDom co) nc (CPiDom d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoDom co) nc (CDom l r d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk (viewDomEnd l) (viewDomEnd r)
coEndsOk sig g (CoCod co) nc (CCod d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoInst co arg) nc (CInst d darg _ _) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> case coEndsOk sig g arg nc darg of
        CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoInstR co arg) nc (CInstR d darg _ _) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> case coEndsOk sig g arg nc darg of
        CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCoInst co _ _) nc (CCoInst d _ _) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk _ _ (CoGReflFun _ _) _ (CGReflFun _) = CoEndsOk Refl Refl
coEndsOk _ _ (CoGRefl _ _) _ (CGRefl _ _) = CoEndsOk Refl Refl
coEndsOk sig g (CoNth _ co) nc (CNthCon c eq1 eq2 l1 l2) = case coEndsOk sig g co nc c of
    CoEndsOk Refl Refl -> case coEnds sig g co c of
        Is2 u1 u2 -> case u1 of
            TCon _ -> case eq1 of
                Refl -> case l1 of {}
            TApp _ _ -> case u2 of
                TCon _ -> case eq2 of
                    Refl -> case l2 of {}
                TApp _ _ -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case lookupNthMay l1 of
                            Refl -> case lookupNthMay l2 of
                                Refl -> CoEndsOk Refl Refl
                TVar _ -> case eq2 of {}
                TMatchability -> case eq2 of {}
                TPrim _ -> case eq2 of {}
                THidden _ -> case eq2 of {}
                TFam _ _ -> case eq2 of {}
                TArr mf _ _ -> case eq2 of {}
                TAll mf _ _ -> case eq2 of {}
                TExists _ _ _ -> case eq2 of {}
                TPi _ _ _ -> case eq2 of {}
                TCoArr _ _ _ -> case eq2 of {}
                TCoArrR _ _ _ -> case eq2 of {}
                TCast _ _ -> case eq2 of {}
                TCo _ -> case eq2 of {}
                TPro _ _ _ _ -> case eq2 of {}
                TTm _ -> case eq2 of {}
            TVar _ -> case eq1 of {}
            TMatchability -> case eq1 of {}
            TPrim _ -> case eq1 of {}
            THidden _ -> case eq1 of {}
            TFam _ _ -> case eq1 of {}
            TArr mf _ _ -> case eq1 of {}
            TAll mf _ _ -> case eq1 of {}
            TExists _ _ _ -> case eq1 of {}
            TPi _ _ _ -> case eq1 of {}
            TCoArr _ _ _ -> case eq1 of {}
            TCoArrR _ _ _ -> case eq1 of {}
            TCast _ _ -> case eq1 of {}
            TCo _ -> case eq1 of {}
            TPro _ _ _ _ -> case eq1 of {}
            TTm _ -> case eq1 of {}
coEndsOk sig g (CoNth _ co) nc (CNthPro c l1 l2) = case coEndsOk sig g co nc c of
    CoEndsOk Refl Refl -> case lookupNthMay l1 of
        Refl -> case lookupNthMay l2 of
            Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoField j k xs kos es co) nc (CField c eq1 eq2 ld lc _ _ eqL eqR) = case coEndsOk sig g co nc c of
    CoEndsOk Refl Refl -> case coEnds sig g co c of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 _ ts2 -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case instSlotOfLookup sig j k (revTys ts1) xs kos es ld lc of
                            Refl -> case instSlotROfLookup sig j k (revTys ts2) co xs kos es ld lc of
                                Refl -> CoEndsOk eqL eqR
coEndsOk sig g (CoFieldR j k xs kos es rco) nc (CFieldR r eq1 eq2 ld lc _ _ _ eqL eqR) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> case rcoEnds sig g rco r of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 _ ts2 -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case instSlotOfLookup sig j k (revTys ts1) xs kos es ld lc of
                            Refl -> case instSlotRROfLookup sig j k (revTys ts2) rco xs kos es ld lc of
                                Refl -> CoEndsOk eqL eqR
coEndsOk sig g (CoCoArrL rco) nc (CCoArrL r) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCoArrR rco) nc (CCoArrR r) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAllDom rco) nc (CAllDom r) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> CoEndsOk Refl Refl

-- | 'coEndsOk' on each coercion of a list.
coEndsArgsOk :: foreach (sig :: Sig) (g :: List Entry) (kos :: List Co) -> NoCoer g -> CoArgs sig g kos ts1 ts2 -> CoEndsArgsOk sig kos ts1 ts2
coEndsArgsOk _ _ [] _ CoArgsNil = CoEndsArgsOk Refl Refl
coEndsArgsOk sig g (co : kos) nc (CoArgsCons c cs) = case coEndsOk sig g co nc c of
    CoEndsOk Refl Refl -> case coEndsArgsOk sig g kos nc cs of
        CoEndsArgsOk Refl Refl -> CoEndsArgsOk Refl Refl

-- | The types of a representational coercion in a coercion-free context are 'rcoLeft' and 'rcoRight'.
rcoEndsOk :: foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) -> NoCoer g -> RCoHas sig g rco t1 t2 -> RCoEndsOk sig rco t1 t2
rcoEndsOk _ _ (RCoPackPush _ _ _ _) _ (RCPackKind _ _ _ _) = RCoEndsOk Refl Refl
rcoEndsOk _ _ (RCoPackPush _ _ _ _) _ (RCPackField _ _ _ _) = RCoEndsOk Refl Refl
rcoEndsOk _ _ (RCoReplay _ _ _ _) _ RCReplay{} = RCoEndsOk Refl Refl
rcoEndsOk _ _ (RCoRefl _) _ RCRefl = RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoSym r) nc (RCSym d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk l r' -> RCoEndsOk r' l
rcoEndsOk sig g (RCoTrans r1 r2) nc (RCTrans d1 d2) = case rcoEndsOk sig g r1 nc d1 of
    RCoEndsOk l _ -> case rcoEndsOk sig g r2 nc d2 of
        RCoEndsOk _ r -> RCoEndsOk l r
rcoEndsOk _ g (RCoVar _) nc (RCVar l) = noRCoerLookup g nc l
rcoEndsOk sig g (RCoRCoArrL rco) nc (RCCoArrLR r) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoRCoArrR rco) nc (RCCoArrRR r) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoSub co) nc (RCSub d) = case coEndsOk sig g co nc d of
    CoEndsOk l r -> RCoEndsOk l r
rcoEndsOk _ _ (RCoNew _ _) _ (RCNew ld _) = case lookupNthMay ld of
    Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoArr mf r1 r2) nc (RCArr _ d1 d2) = case rcoEndsOk sig g r1 nc d1 of
    RCoEndsOk Refl Refl -> case rcoEndsOk sig g r2 nc d2 of
        RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoAll mf k r) nc (RCAll _ _ d) = case rcoEndsOk sig (EType k : g) r (NCType nc) d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoExists _ scoped) nc (RCExists d _ _) = case rcoEndsOk sig g scoped nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoPi _ _ a r) nc (RCPi origin _ _ _ d) = case rcoEndsOk sig (ERet a : g) r (NCRet nc) d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoPiD _ _ c1 r2) nc (RCPiD origin d1 _ _ _ _ d2) = case coEnds sig g c1 d1 of
    Is2 a1 _ -> case coEndsOk sig g c1 nc d1 of
        CoEndsOk Refl Refl -> case rcoEndsOk sig (ERet a1 : g) r2 (NCRet nc) d2 of
            RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoCon _ rargs) nc (RCCon _ _ drs) = case rcoEndsArgsOk sig g rargs nc drs of
    RCoEndsArgsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoApp r co) nc (RCApp d1 d2 _ _) = case rcoEndsOk sig g r nc d1 of
    RCoEndsOk Refl Refl -> case coEndsOk sig g co nc d2 of
        CoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoFunDom r) nc (RCFunDom l r' d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk (viewDomEnd l) (viewDomEnd r')
rcoEndsOk sig g (RCoFunInst r e) nc (RCFunInst l r' d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk (viewInstEnd (ECastR e (RCoSym (RCoFunDom r))) l) (viewInstEnd e r')
rcoEndsOk sig g (RCoDom r) nc (RCDom d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoCod r) nc (RCCod d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoInst r _) nc (RCInst d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoInstK r _) nc (RCInstK d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoInstArr r _) nc (RCInstArr d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoPiDom r) nc (RCPiDom d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoInstR r _) nc (RCInstR d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoCoInst r _) nc (RCCoInst d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoRCoInst r _) nc (RCCoInstR d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoField j k xs kos es r) nc (RCField d eq1 eq2 ld lc _ _ _ eqL eqR) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> case rcoEnds sig g r d of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 _ ts2 -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case instSlotOfLookup sig j k (revTys ts1) xs kos es ld lc of
                            Refl -> case instSlotRROfLookup sig j k (revTys ts2) r xs kos es ld lc of
                                Refl -> RCoEndsOk eqL eqR

-- | 'rcoEndsOk' on role-tagged coercion arguments.
rcoEndsArgsOk :: foreach (sig :: Sig) (g :: List Entry) (rargs :: List RArg) -> NoCoer g -> RCoArgs sig g rargs rs ts1 ts2 -> RCoEndsArgsOk sig rargs ts1 ts2
rcoEndsArgsOk _ _ [] _ RCoArgsNil = RCoEndsArgsOk Refl Refl
rcoEndsArgsOk sig g (RANom co : rargs) nc (RCoArgsNom d rest) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> case rcoEndsArgsOk sig g rargs nc rest of
        RCoEndsArgsOk Refl Refl -> RCoEndsArgsOk Refl Refl
rcoEndsArgsOk sig g (RARep r : rargs) nc (RCoArgsRep d rest) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> case rcoEndsArgsOk sig g rargs nc rest of
        RCoEndsArgsOk Refl Refl -> RCoEndsArgsOk Refl Refl
rcoEndsArgsOk sig g (RAPhant _ _ : rargs) nc (RCoArgsPhant rest) = case rcoEndsArgsOk sig g rargs nc rest of
    RCoEndsArgsOk Refl Refl -> RCoEndsArgsOk Refl Refl

-- | Chain of 'KApp' kinding steps over an argument list @ts@.
type AppChain :: Sig -> List Entry -> Ty -> Kind -> List Ty -> Kind -> Type
data AppChain sig g f kf ts k where
    ACNil :: AppChain sig g f k [] k
    ACCons ::
        HasKind sig g a k1 ->
        TypeRetKind k2 ->
        AppChain sig g (TApp f a) (substKind Zero (typeRepl a) k2) ts k ->
        AppChain sig g f (KFun m k1 k2) (a : ts) k

-- | Result of splitting @HasKind sig g (applyTyArgs f ts) k@ into head and argument chain.
type SplitAppKind :: Sig -> List Entry -> Ty -> List Ty -> Kind -> Type
data SplitAppKind sig g f ts k where
    SplitAppKind ::
        HasKind sig g f kf ->
        AppChain sig g f kf ts k ->
        SplitAppKind sig g f ts k

-- | Split a kinding derivation of a curried type application @applyTyArgs f ts@.
splitAppKind ::
    forall sig g k.
    foreach (f :: Ty) (ts :: List Ty) ->
    HasKind sig g (applyTyArgs f ts) k ->
    SplitAppKind sig g f ts k
splitAppKind _ [] hk = SplitAppKind hk ACNil
splitAppKind f (t : ts) hk = case splitAppKind (TApp f t) ts hk of
    SplitAppKind (KApp kf ka trk) chain -> SplitAppKind kf (ACCons ka trk chain)
