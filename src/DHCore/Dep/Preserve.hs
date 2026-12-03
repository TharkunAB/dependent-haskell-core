{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Preservation for the second kernel: a step keeps the type of a closed
expression. The push of a cast into a constructor (Pico: @S_KPush@,
section 5.9) uses consistency ("DHCore.Dep.Complete").
See Note [Preservation of the push].
-}
module DHCore.Dep.Preserve (
    CoEndsOk (..),
    coEndsOk (..),
    RCoEndsOk (..),
    rcoEndsOk (..),
    SplitAppKind (..),
    AppChain (..),
    splitAppKind (..),
    stepReflect (..),
    preserve (..),
) where

import DHCore.Dep.Complete (JoinCon (..), SameKindTag (..), closedCon, rClosedAllSameKind, rClosedArrNotPi)
import DHCore.Dep.Context
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (freshIndepTy)
import DHCore.Dep.Lemmas (substShiftTy, substShiftTys)
import DHCore.Dep.Meta (applyAlt, applyGAlt, fieldsOfAllTagTm, kindedCanon, typedCanon, unreflectTyping)
import DHCore.Dep.Params (
    AllCanon,
    addNatSuccR,
    addNatZeroR,
    lenTys,
    shiftReplNCoh,
    substParamsEqIterKind,
    substParamsEqIterTy,
    substParamsInstDK,
 )
import qualified DHCore.Dep.Params as Params
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (
    galtTy,
    instSlotAt (..),
    lookupUnique,
    slotOrder (..),
 )
import DHCore.Dep.Step
import DHCore.Dep.StepLemmas (
    applyOrdSlotOrder,
    applySlotsFields,
    pushEsOrdRSlotOrder,
    pushEsOrdSlotOrder,
    pushKosOrdRSlotOrder,
    pushKosOrdSlotOrder,
    pushXsOrdRSlotOrder,
    pushXsOrdSlotOrder,
 )
import DHCore.Dep.Subst
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Preservation of the push]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The step 'SPush' takes a cast with a closed coercion @co@ from a
constructor @ECon d j ts ord xs kos es@ to the constructor at the right
type of @co@ (Note [The push into a GADT constructor] in
"DHCore.Dep.Step"). Consistency ('closedCon') gives that the right type of
@co@ is a datatype type @TCon d ts2@, and 'coEndsOk' gives that 'coRight'
computes it, so the step gives the constructor the arguments @ts2@, the
pushed existential types 'pushXs', the pushed equation coercions 'pushKos',
and the pushed fields 'pushEs'. Each slot type is well kinded and scoped
in the parameters, the existential slots, and the retained fields before it
(Note [Slot and representation types] in "DHCore.Dep.Sig"), so 'CField'
(or 'CFieldR'/'RCField') types the coercion of each slot directly via
'instSlotAt' in the exact reversed prefix environment. 'pushSlotsOk' and
'pushSlotsOkR' walk the telescope once with a 'SlotPrefix' for each side
and an 'EnvOk' for the right environment, casting dependent existential
types ('SEx (KTy f)'), fields ('SField', 'SRField'), and rebuilding
equation coercions ('SEq'). 'paramsKind' instantiates each slot type by
iterating 'kindSubst' over the 'EnvOk' telescope and bridging to
'substParams' through 'substParamsEqIterTy' in "DHCore.Dep.Params".
-}

-- | 'instSlotCons' at a looked-up constructor.
instSlotConsLookup ::
    foreach (cs :: List Con) (j :: Nat) (k :: Nat) (env :: List Ty) (xs :: List Ty) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    instSlotCons cs j k env xs es :~: instSlotAt slots k env xs es
instSlotConsLookup (MkCon _ : _) Zero _ _ _ _ LHere = Refl
instSlotConsLookup (MkCon _ : cs) (Succ j) k env xs es (LThere l) = instSlotConsLookup cs j k env xs es l
instSlotConsLookup [] _ _ _ _ _ l = case l of {}

-- | 'instSlotOf' at a looked-up constructor of a signature.
instSlotOfLookup ::
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (env :: List Ty) (xs :: List Ty) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    instSlotOf sig d j k env xs es :~: instSlotAt slots k env xs es
instSlotOfLookup (MkDecl _ cs : _) j k env xs es LHere lc = instSlotConsLookup cs j k env xs es lc
instSlotOfLookup (MkDecl _ _ : sig) j k env xs es (LThere ld) lc = instSlotOfLookup sig j k env xs es ld lc
instSlotOfLookup (MkNewDecl _ _ : sig) j k env xs es (LThere ld) lc = instSlotOfLookup sig j k env xs es ld lc
instSlotOfLookup [] _ _ _ _ _ ld _ = case ld of {}

-- | 'instSlotRCons' at a looked-up constructor.
instSlotRConsLookup ::
    foreach (cs :: List Con) (a :: Nat) (j :: Nat) (k :: Nat) (env :: List Ty) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    instSlotRCons cs a j k env co xs kos es
        :~: instSlotAt
                slots
                k
                env
                (pushXsOrd (slotOrder slots) (addNat a j) co xs Zero xs kos es)
                (pushEsOrd (slotOrder slots) (addNat a j) co xs Zero kos es kos es)
instSlotRConsLookup (MkCon _ : _) a Zero _ _ _ _ _ _ LHere = case addNatZeroR a of
    Refl -> Refl
instSlotRConsLookup (MkCon _ : cs) a (Succ j) k env co xs kos es (LThere l) = case addNatSuccR a j of
    Refl -> instSlotRConsLookup cs (Succ a) j k env co xs kos es l
instSlotRConsLookup [] _ _ _ _ _ _ _ _ l = case l of {}

-- | 'instSlotROf' at a looked-up constructor of a signature.
instSlotROfLookup ::
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (env :: List Ty) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    instSlotROf sig d j k env co xs kos es
        :~: instSlotAt
                slots
                k
                env
                (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
                (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
instSlotROfLookup (MkDecl _ cs : _) j k env co xs kos es LHere lc = instSlotRConsLookup cs Zero j k env co xs kos es lc
instSlotROfLookup (MkDecl _ _ : sig) j k env co xs kos es (LThere ld) lc = instSlotROfLookup sig j k env co xs kos es ld lc
instSlotROfLookup (MkNewDecl _ _ : sig) j k env co xs kos es (LThere ld) lc = instSlotROfLookup sig j k env co xs kos es ld lc
instSlotROfLookup [] _ _ _ _ _ _ _ ld _ = case ld of {}

-- | 'instSlotRRCons' at a looked-up constructor.
instSlotRRConsLookup ::
    foreach (cs :: List Con) (a :: Nat) (j :: Nat) (k :: Nat) (env :: List Ty) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    instSlotRRCons cs a j k env rco xs kos es
        :~: instSlotAt
                slots
                k
                env
                (pushXsOrdR (slotOrder slots) (addNat a j) rco xs Zero xs kos es)
                (pushEsOrdR (slotOrder slots) (addNat a j) rco xs Zero kos es kos es)
instSlotRRConsLookup (MkCon _ : _) a Zero _ _ _ _ _ _ LHere = case addNatZeroR a of
    Refl -> Refl
instSlotRRConsLookup (MkCon _ : cs) a (Succ j) k env rco xs kos es (LThere l) = case addNatSuccR a j of
    Refl -> instSlotRRConsLookup cs (Succ a) j k env rco xs kos es l
instSlotRRConsLookup [] _ _ _ _ _ _ _ _ l = case l of {}

-- | 'instSlotRROf' at a looked-up constructor of a signature.
instSlotRROfLookup ::
    foreach (sig :: Sig) (j :: Nat) (k :: Nat) (env :: List Ty) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    instSlotRROf sig d j k env rco xs kos es
        :~: instSlotAt
                slots
                k
                env
                (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
instSlotRROfLookup (MkDecl _ cs : _) j k env rco xs kos es LHere lc = instSlotRRConsLookup cs Zero j k env rco xs kos es lc
instSlotRROfLookup (MkDecl _ _ : sig) j k env rco xs kos es (LThere ld) lc = instSlotRROfLookup sig j k env rco xs kos es ld lc
instSlotRROfLookup (MkNewDecl _ _ : sig) j k env rco xs kos es (LThere ld) lc = instSlotRROfLookup sig j k env rco xs kos es ld lc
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

-- | The types of a coercion in a coercion-free context are the results of 'coLeft' and 'coRight'.
coEndsOk :: foreach (sig :: Sig) (g :: List Entry) (co :: Co) -> NoCoer g -> CoHas sig g co t1 t2 -> CoEndsOk sig co t1 t2
coEndsOk _ _ (CoRefl _) _ CRefl = CoEndsOk Refl Refl
coEndsOk sig g (CoSym co) nc (CSym c) = case coEndsOk sig g co nc c of
    CoEndsOk l r -> CoEndsOk r l
coEndsOk sig g (CoTrans c1 c2) nc (CTrans d1 d2) = case coEndsOk sig g c1 nc d1 of
    CoEndsOk l _ -> case coEndsOk sig g c2 nc d2 of
        CoEndsOk _ r -> CoEndsOk l r
coEndsOk _ g (CoVar _) nc (CVar l) = noCoerLookup g nc l
coEndsOk sig g (CoCon _ kos) nc (CCon cs) = case coEndsArgsOk sig g kos nc cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoApp c1 c2) nc (CApp d1 d2 _ _) = case coEndsOk sig g c1 nc d1 of
    CoEndsOk Refl Refl -> case coEndsOk sig g c2 nc d2 of
        CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAppL co) nc (CAppL d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAppR co) nc (CAppR d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoPro _ _ _ kos) nc (CPro cs) = case coEndsArgsOk sig g kos nc cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk _ _ (CoStep _ _) _ (CStep _ _) = CoEndsOk Refl Refl
coEndsOk sig g (CoCall _ kos) nc (CCall cs) = case coEndsArgsOk sig g kos nc cs of
    CoEndsArgsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoArr c1 c2) nc (CArr d1 d2) = case coEndsOk sig g c1 nc d1 of
    CoEndsOk Refl Refl -> case coEndsOk sig g c2 nc d2 of
        CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoAll k co) nc (CAll _ d) = case coEndsOk sig (EType k : g) co (NCType nc) d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoPi a co) nc (CPi _ d) = case coEndsOk sig (ERet a : g) co (NCRet nc) d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoPiD c1 c2) nc (CPiD d1 _ d2) = case coEnds sig g c1 d1 of
    Is2 a1 _ -> case coEndsOk sig g c1 nc d1 of
        CoEndsOk Refl Refl -> case coEndsOk sig (ERet a1 : g) c2 (NCRet nc) d2 of
            CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoPiDom co) nc (CPiDom d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoDom co) nc (CDom d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCod co) nc (CCod d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoInst co _) nc (CInst d _) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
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
                TArr _ _ -> case eq2 of {}
                TAll _ _ -> case eq2 of {}
                TPi _ _ -> case eq2 of {}
                TCoArr _ _ _ -> case eq2 of {}
                TCast _ _ -> case eq2 of {}
                TPro _ _ _ _ -> case eq2 of {}
                TTm _ -> case eq2 of {}
            TVar _ -> case eq1 of {}
            TArr _ _ -> case eq1 of {}
            TAll _ _ -> case eq1 of {}
            TPi _ _ -> case eq1 of {}
            TCoArr _ _ _ -> case eq1 of {}
            TCast _ _ -> case eq1 of {}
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
                        Refl -> case instSlotOfLookup sig j k (revTys ts1) xs es ld lc of
                            Refl -> case instSlotROfLookup sig j k (revTys ts2) co xs kos es ld lc of
                                Refl -> CoEndsOk eqL eqR
coEndsOk sig g (CoFieldR j k xs kos es rco) nc (CFieldR r eq1 eq2 ld lc _ _ _ eqL eqR) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> case rcoEnds sig g rco r of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 _ ts2 -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case instSlotOfLookup sig j k (revTys ts1) xs es ld lc of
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
rcoEndsOk _ _ (RCoRefl _) _ RCRefl = RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoSym r) nc (RCSym d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk l r' -> RCoEndsOk r' l
rcoEndsOk sig g (RCoTrans r1 r2) nc (RCTrans d1 d2) = case rcoEndsOk sig g r1 nc d1 of
    RCoEndsOk l _ -> case rcoEndsOk sig g r2 nc d2 of
        RCoEndsOk _ r -> RCoEndsOk l r
rcoEndsOk sig g (RCoSub co) nc (RCSub d) = case coEndsOk sig g co nc d of
    CoEndsOk l r -> RCoEndsOk l r
rcoEndsOk _ _ (RCoNew _ _) _ (RCNew ld _) = case lookupNthMay ld of
    Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoArr r1 r2) nc (RCArr d1 d2) = case rcoEndsOk sig g r1 nc d1 of
    RCoEndsOk Refl Refl -> case rcoEndsOk sig g r2 nc d2 of
        RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoAll k r) nc (RCAll _ d) = case rcoEndsOk sig (EType k : g) r (NCType nc) d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoPi a r) nc (RCPi _ d) = case rcoEndsOk sig (ERet a : g) r (NCRet nc) d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoPiD r1 r2) nc (RCPiD d1 _ d2) = case rcoEnds sig g r1 d1 of
    Is2 a1 _ -> case rcoEndsOk sig g r1 nc d1 of
        RCoEndsOk Refl Refl -> case rcoEndsOk sig (ERet a1 : g) r2 (NCRet nc) d2 of
            RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoCon _ rargs) nc (RCCon _ _ drs) = case rcoEndsArgsOk sig g rargs nc drs of
    RCoEndsArgsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoApp r co) nc (RCApp d1 d2 _ _) = case rcoEndsOk sig g r nc d1 of
    RCoEndsOk Refl Refl -> case coEndsOk sig g co nc d2 of
        CoEndsOk Refl Refl -> RCoEndsOk Refl Refl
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
rcoEndsOk sig g (RCoField j k xs kos es r) nc (RCField d eq1 eq2 ld lc _ _ _ eqL eqR) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> case rcoEnds sig g r d of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 _ ts2 -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case instSlotOfLookup sig j k (revTys ts1) xs es ld lc of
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

-- | Extract the parameter-kind well-formedness of a datatype declaration from 'WfSig'.
wfKindsAt :: WfDecls sig ds -> Lookup ds d (MkDecl ks cs) -> WfKinds sig [] ks
wfKindsAt WfDeclsNil l = case l of {}
wfKindsAt (WfDeclsCons wk _ _) LHere = wk
wfKindsAt (WfDeclsCons _ _ wd) (LThere l) = wfKindsAt wd l
wfKindsAt (WfDeclsNew _ wd) (LThere l) = wfKindsAt wd l

-- | Well-kinded/well-typed closed parameter and slot environment against a reversed telescope context.
type EnvOk :: Sig -> List Entry -> List Ty -> Type
data EnvOk sig ps env where
    EnvNil :: EnvOk sig [] []
    EnvType ::
        HasKind sig [] t (substParamsKind env k) ->
        ScopedK Zero (lenCtx ps) k ->
        EnvOk sig ps env ->
        EnvOk sig (EType k : ps) (t : env)
    EnvRet ::
        Is e ->
        HasType sig [] e (substParams env f) ->
        ScopedTy Zero (lenCtx ps) f ->
        EnvOk sig ps env ->
        EnvOk sig (ERet f : ps) (reflect e : env)

-- | Accumulate 'KArgs' and 'WfKinds' into an 'EnvOk' over 'paramCtxAcc' and 'revAppendTys'.
kargsToEnvOk ::
    forall sig ps ts env.
    foreach (ks :: List Kind) ->
    WfKinds sig ps ks ->
    EnvOk sig ps env ->
    KArgs sig [] ts ks env ->
    EnvOk sig (paramCtxAcc ps ks) (revAppendTys ts env)
kargsToEnvOk [] WfKindsNil eok KArgsNil = eok
kargsToEnvOk (k : ks) (WfKindsCons _ scK restWf) eok (KArgsCons kt rest) =
    kargsToEnvOk @_ @(EType k : ps) ks restWf (EnvType kt scK eok) rest

-- | The lengths of the telescope context and environment in 'EnvOk' match.
envLenEq :: EnvOk sig ps env -> lenCtx ps :~: lenTys env
envLenEq EnvNil = Refl
envLenEq (EnvType _ _ eok) = case envLenEq eok of Refl -> Refl
envLenEq (EnvRet _ _ _ eok) = case envLenEq eok of Refl -> Refl

-- | Every type in a closed 'EnvOk' environment is canonical.
envAllCanon :: foreach (sig :: Sig) (ps :: List Entry) (env :: List Ty) -> EnvOk sig ps env -> AllCanon env
envAllCanon _ [] [] EnvNil = Params.ACNil
envAllCanon sig (_ : ps) (t : env) (EnvType kt _ eok) = Params.ACCons (kindedCanon t kt) (envAllCanon sig ps env eok)
envAllCanon sig (_ : ps) (_ : env) (EnvRet (Is e) de _ eok) = case typedCanon sig e de of
    Refl -> Params.ACCons Refl (envAllCanon sig ps env eok)

-- | Append two contexts.
appendCtx :: List Entry -> List Entry -> List Entry
appendCtx [] ps = ps
appendCtx (en : loc) ps = en : appendCtx loc ps

-- | Append an empty context on the right.
appendCtxNil :: foreach (loc :: List Entry) -> appendCtx loc [] :~: loc
appendCtxNil [] = Refl
appendCtxNil (_ : loc) = case appendCtxNil loc of Refl -> Refl

-- | Append one entry to the end of a context.
snocCtx :: List Entry -> Entry -> List Entry
snocCtx [] b = [b]
snocCtx (en : loc) b = en : snocCtx loc b

-- | Length of 'snocCtx'.
lenCtxSnoc :: foreach (loc :: List Entry) (b :: Entry) -> lenCtx (snocCtx loc b) :~: Succ (lenCtx loc)
lenCtxSnoc [] _ = Refl
lenCtxSnoc (_ : loc) b = case lenCtxSnoc loc b of Refl -> Refl

-- | Associativity of 'snocCtx' and 'appendCtx'.
appendCtxSnoc :: foreach (loc :: List Entry) (b :: Entry) (ps :: List Entry) -> appendCtx (snocCtx loc b) ps :~: appendCtx loc (b : ps)
appendCtxSnoc [] _ _ = Refl
appendCtxSnoc (_ : loc) b ps = case appendCtxSnoc loc b ps of Refl -> Refl

-- | Shift a context entry @n@ times at position 0.
shiftEntryN :: Nat -> Entry -> Entry
shiftEntryN Zero en = en
shiftEntryN (Succ n) en = shiftEntry Zero (shiftEntryN n en)

-- | Substitute @s@ for the entry immediately below @loc@.
substCtx :: List Entry -> Repl -> List Entry
substCtx [] _ = []
substCtx (en : loc) s = substEntry (lenCtx loc) (shiftReplN (lenCtx loc) s) en : substCtx loc s

-- | Iterated single-variable substitution on a context entry.
iterSubstEntry :: Nat -> List Ty -> Entry -> Entry
iterSubstEntry d ts (EType k) = EType (iterSubstKind d ts k)
iterSubstEntry d ts (ETerm a) = ETerm (iterSubstTy d ts a)
iterSubstEntry d ts (ERet a) = ERet (iterSubstTy d ts a)
iterSubstEntry d ts (ECoer t1 t2) = ECoer (iterSubstTy d ts t1) (iterSubstTy d ts t2)
iterSubstEntry d ts (ETypeR a) = ETypeR (iterSubstTy d ts a)

-- | Empty list leaves 'iterSubstEntry' unchanged.
iterSubstEntryNil :: foreach (d :: Nat) (en :: Entry) -> iterSubstEntry d [] en :~: en
iterSubstEntryNil _ (EType _) = Refl
iterSubstEntryNil _ (ETerm _) = Refl
iterSubstEntryNil _ (ERet _) = Refl
iterSubstEntryNil _ (ECoer _ _) = Refl
iterSubstEntryNil _ (ETypeR _) = Refl

-- | One step of 'iterSubstEntry'.
substEntryIter ::
    foreach (d :: Nat) (u :: Ty) (us :: List Ty) (en :: Entry) ->
    substEntry d (shiftReplN d (typeRepl u)) (iterSubstEntry (Succ d) us en) :~: iterSubstEntry d (u : us) en
substEntryIter _ _ _ (EType _) = Refl
substEntryIter _ _ _ (ETerm _) = Refl
substEntryIter _ _ _ (ERet _) = Refl
substEntryIter _ _ _ (ECoer _ _) = Refl
substEntryIter _ _ _ (ETypeR _) = Refl

-- | Iterated single-variable substitution on a local context prefix at base depth @d@.
iterSubstCtx :: Nat -> List Entry -> List Ty -> List Entry
iterSubstCtx _ [] _ = []
iterSubstCtx d (en : loc) ts = iterSubstEntry (addNat (lenCtx loc) d) ts en : iterSubstCtx d loc ts

-- | Empty list leaves 'iterSubstCtx' unchanged.
iterSubstCtxNil :: foreach (d :: Nat) (loc :: List Entry) -> iterSubstCtx d loc [] :~: loc
iterSubstCtxNil _ [] = Refl
iterSubstCtxNil d (en : loc) = case iterSubstEntryNil (addNat (lenCtx loc) d) en of
    Refl -> case iterSubstCtxNil d loc of Refl -> Refl

-- | 'iterSubstCtx' preserves context length.
lenIterSubstCtx :: foreach (d :: Nat) (loc :: List Entry) (ts :: List Ty) -> lenCtx (iterSubstCtx d loc ts) :~: lenCtx loc
lenIterSubstCtx _ [] _ = Refl
lenIterSubstCtx d (_ : loc) ts = case lenIterSubstCtx d loc ts of Refl -> Refl

-- | 'iterSubstCtx' distributes over 'snocCtx'.
iterSubstSnocCtx ::
    foreach (d :: Nat) (loc :: List Entry) (b :: Entry) (ts :: List Ty) ->
    iterSubstCtx d (snocCtx loc b) ts :~: snocCtx (iterSubstCtx (Succ d) loc ts) (iterSubstEntry d ts b)
iterSubstSnocCtx _ [] _ _ = Refl
iterSubstSnocCtx d (_ : loc) b ts = case lenCtxSnoc loc b of
    Refl -> case addNatSuccR (lenCtx loc) d of
        Refl -> case iterSubstSnocCtx d loc b ts of Refl -> Refl

-- | One 'substCtx' step advances 'iterSubstCtx' by one environment entry.
substCtxIter ::
    foreach (loc :: List Entry) (u :: Ty) (us :: List Ty) ->
    substCtx (iterSubstCtx (Succ Zero) loc us) (typeRepl u) :~: iterSubstCtx Zero loc (u : us)
substCtxIter [] _ _ = Refl
substCtxIter (en : loc) u us = case lenIterSubstCtx (Succ Zero) loc us of
    Refl -> case addNatZeroR (lenCtx loc) of
        Refl -> case addNatSuccR (lenCtx loc) Zero of
            Refl -> case substEntryIter (lenCtx loc) u us en of
                Refl -> case substCtxIter loc u us of Refl -> Refl

-- | 'iterSubstKind' leaves 'KType' unchanged.
iterSubstKindKType :: foreach (d :: Nat) (ts :: List Ty) -> iterSubstKind d ts KType :~: KType
iterSubstKindKType _ [] = Refl
iterSubstKindKType d (_ : ts) = case iterSubstKindKType (Succ d) ts of Refl -> Refl

-- | Lift a closed base substitution 'Hit' across a local prefix @loc@.
liftSub ::
    forall h0.
    foreach (sig :: Sig) (k0 :: Co) (e0 :: Expr) (loc :: List Entry) ->
    Is h0 ->
    Hit sig [] k0 e0 h0 ->
    SubstAt
        sig
        (lenCtx loc)
        (snocCtx loc h0)
        (substCtx loc (cohRepl k0 e0))
        (shiftCoN (lenCtx loc) k0)
        (shiftEN (lenCtx loc) e0)
        (shiftEntryN (lenCtx loc) h0)
liftSub _ _ _ [] ih hit = SZ ih hit
liftSub sig k0 e0 (_ : loc) ih hit = case shiftReplNCoh (lenCtx loc) k0 e0 of
    Refl -> under sig (lenCtx loc) (substCtx loc (cohRepl k0 e0)) (liftSub sig k0 e0 loc ih hit)

-- | Instantiate a kinding derivation across a closed telescope environment 'EnvOk' by iterating 'kindSubst'.
envSubstKind ::
    forall k.
    foreach (sig :: Sig) (ps :: List Entry) (env :: List Ty) (loc :: List Entry) (f :: Ty) ->
    EnvOk sig ps env ->
    HasKind sig (appendCtx loc ps) f k ->
    HasKind sig (iterSubstCtx Zero loc env) (iterSubstTy (lenCtx loc) env f) (iterSubstKind (lenCtx loc) env k)
envSubstKind _ [] [] loc _ EnvNil hk = case appendCtxNil loc of
    Refl -> case iterSubstCtxNil Zero loc of
        Refl -> hk
envSubstKind sig (EType k0 : ps) (t0 : env) loc f (EnvType kt scK eok) hk =
    case appendCtxSnoc loc (EType k0) ps of
        Refl ->
            let hk1 = envSubstKind sig ps env (snocCtx loc (EType k0)) f eok hk
             in case lenCtxSnoc loc (EType k0) of
                    Refl -> case iterSubstSnocCtx Zero loc (EType k0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterKind env k0 (envAllCanon sig ps env eok) scK of
                                Refl ->
                                    let loc1 = iterSubstCtx (Succ Zero) loc env
                                        sub =
                                            liftSub
                                                sig
                                                (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero))))
                                                (unreflect t0)
                                                loc1
                                                (Is (EType (substParamsKind env k0)))
                                                (HitType (Is t0) kt)
                                     in case lenIterSubstCtx (Succ Zero) loc env of
                                            Refl -> case shiftReplNCoh (lenCtx loc) (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) (unreflect t0) of
                                                Refl -> case substCtxIter loc t0 env of
                                                    Refl ->
                                                        kindSubst
                                                            sig
                                                            (lenCtx loc)
                                                            (snocCtx loc1 (EType (substParamsKind env k0)))
                                                            (substCtx loc1 (typeRepl t0))
                                                            (shiftCoN (lenCtx loc) (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))))
                                                            (shiftEN (lenCtx loc) (unreflect t0))
                                                            (iterSubstTy (Succ (lenCtx loc)) env f)
                                                            sub
                                                            hk1
envSubstKind sig (ERet f0 : ps) (_ : env) loc f (EnvRet (Is e0) de scF eok) hk =
    case appendCtxSnoc loc (ERet f0) ps of
        Refl ->
            let hk1 = envSubstKind sig ps env (snocCtx loc (ERet f0)) f eok hk
             in case lenCtxSnoc loc (ERet f0) of
                    Refl -> case iterSubstSnocCtx Zero loc (ERet f0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterTy env f0 (envAllCanon sig ps env eok) scF of
                                Refl -> case typedCanon sig e0 de of
                                    Refl ->
                                        let loc1 = iterSubstCtx (Succ Zero) loc env
                                            sub =
                                                liftSub
                                                    sig
                                                    (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero))))
                                                    e0
                                                    loc1
                                                    (Is (ERet (substParams env f0)))
                                                    (HitRet (Is e0) de)
                                         in case lenIterSubstCtx (Succ Zero) loc env of
                                                Refl -> case shiftReplNCoh (lenCtx loc) (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) e0 of
                                                    Refl -> case substCtxIter loc (reflect e0) env of
                                                        Refl ->
                                                            kindSubst
                                                                sig
                                                                (lenCtx loc)
                                                                (snocCtx loc1 (ERet (substParams env f0)))
                                                                (substCtx loc1 (termRepl e0))
                                                                (shiftCoN (lenCtx loc) (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))))
                                                                (shiftEN (lenCtx loc) e0)
                                                                (iterSubstTy (Succ (lenCtx loc)) env f)
                                                                sub
                                                                hk1

{- | A scoped slot type at well-kinded/well-typed closed arguments is well
kinded. See Note [Preservation of the push].
-}
paramsKind ::
    foreach (sig :: Sig) (ps :: List Entry) (ts :: List Ty) (f :: Ty) ->
    EnvOk sig ps ts ->
    ScopedTy Zero (lenCtx ps) f ->
    HasKind sig ps f KType ->
    HasKind sig [] (substParams ts f) KType
paramsKind sig ps ts f eok scF hk =
    case envLenEq eok of
        Refl -> case substParamsEqIterTy ts f (envAllCanon sig ps ts eok) scF of
            Refl -> case iterSubstKindKType Zero ts of
                Refl -> envSubstKind sig ps ts [] f eok hk

-- | Tail-recursive addition of a prefix slot-type offset @k@ and a local offset @m@.
plusR :: Nat -> Nat -> Nat
plusR Zero m = m
plusR (Succ k) m = plusR k (Succ m)

-- | A successor on the second argument of 'plusR' moves to the result.
plusRSuccR :: foreach (k :: Nat) (m :: Nat) -> plusR k (Succ m) :~: Succ (plusR k m)
plusRSuccR Zero _ = Refl
plusRSuccR (Succ k) m = plusRSuccR k (Succ m)

-- | Zero is a right unit of 'plusR'.
plusRZero :: foreach (k :: Nat) -> plusR k Zero :~: k
plusRZero Zero = Refl
plusRZero (Succ k) = case plusRSuccR k Zero of
    Refl -> case plusRZero k of
        Refl -> Refl

{- | Witness that @(slots, env, xs, es)@ is reached from @(allSlots, env0, xs0, es0)@
after consuming a prefix of slots occupying @k@ slot-type indices.
-}
type SlotPrefix :: Nat -> List Slot -> List Ty -> List Ty -> List Expr -> List Slot -> List Ty -> List Ty -> List Expr -> Type
data SlotPrefix k allSlots env0 xs0 es0 slots env xs es where
    SPZ :: SlotPrefix Zero slots env xs es slots env xs es
    SPExT ::
        SlotPrefix k allSlots env0 xs0 es0 (SEx KType : slots) env (x : xs) es ->
        SlotPrefix k allSlots env0 xs0 es0 slots (x : env) xs es
    SPExK ::
        SlotPrefix k allSlots env0 xs0 es0 (SEx (KTy a) : slots) env (x : xs) es ->
        SlotPrefix (Succ k) allSlots env0 xs0 es0 slots (x : env) xs es
    SPExArr ::
        SlotPrefix k allSlots env0 xs0 es0 (SEx (KFun k1 k2) : slots) env (x : xs) es ->
        SlotPrefix (Succ k) allSlots env0 xs0 es0 slots (x : env) xs es
    SPEq ::
        SlotPrefix k allSlots env0 xs0 es0 (SEq (MkEqn l r) : slots) env xs es ->
        SlotPrefix (Succ (Succ k)) allSlots env0 xs0 es0 slots env xs es
    SPField ::
        SlotPrefix k allSlots env0 xs0 es0 (SField f : slots) env xs (e : es) ->
        SlotPrefix (Succ k) allSlots env0 xs0 es0 slots env xs es
    SPFieldR ::
        SlotPrefix k allSlots env0 xs0 es0 (SRField f : slots) env xs (e : es) ->
        SlotPrefix (Succ k) allSlots env0 xs0 es0 slots (reflect e : env) xs es

-- | Lift a local 'SlotAt' across a consumed 'SlotPrefix'.
spSlotAt ::
    SlotPrefix k allSlots env0 xs0 es0 slots env xs es ->
    SlotAt slots m f r ->
    SlotAt allSlots (plusR k m) f r
spSlotAt SPZ sa = sa
spSlotAt (SPExT sp) sa = spSlotAt sp (SAExTThere sa)
spSlotAt (SPExK sp) sa = spSlotAt sp (SAExKThere sa)
spSlotAt (SPExArr sp) sa = spSlotAt sp (SAExArrThere sa)
spSlotAt (SPEq sp) sa = spSlotAt sp (SAEqThere sa)
spSlotAt (SPField sp) sa = spSlotAt sp (SAFieldThere sa)
spSlotAt (SPFieldR sp) sa = spSlotAt sp (SAFieldRThere sa)

-- | 'instSlotAt' at offset @plusR k m@ of the full telescope agrees with local offset @m@.
spInst ::
    SlotPrefix k allSlots env0 xs0 es0 slots env xs es ->
    foreach (m :: Nat) ->
    instSlotAt allSlots (plusR k m) env0 xs0 es0 :~: instSlotAt slots m env xs es
spInst SPZ _ = Refl
spInst (SPExT sp) m = spInst sp m
spInst (SPExK sp) m = spInst sp (Succ m)
spInst (SPExArr sp) m = spInst sp (Succ m)
spInst (SPEq sp) m = spInst sp (Succ (Succ m))
spInst (SPField sp) m = spInst sp (Succ m)
spInst (SPFieldR sp) m = spInst sp (Succ m)

-- | Chain of 'KApp' kinding steps over an argument list @ts@.
type AppChain :: Sig -> List Entry -> Ty -> Kind -> List Ty -> Kind -> Type
data AppChain sig g f kf ts k where
    ACNil :: AppChain sig g f k [] k
    ACCons ::
        HasKind sig g a k1 ->
        TypeRetKind k2 ->
        AppChain sig g (TApp f a) (substKind Zero (typeRepl a) k2) ts k ->
        AppChain sig g f (KFun k1 k2) (a : ts) k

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

-- | Convert an 'AppChain' over @substParamsKind env (declKind ks)@ into 'KArgs'.
appChainToKArgs ::
    forall sig g.
    foreach (f :: Ty) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    AppChain sig g f (substParamsKind env (declKind ks)) ts KType ->
    KArgs sig g ts ks env
appChainToKArgs _ [] [] _ ACNil = KArgsNil
appChainToKArgs f (t : ts) (k0 : ks) env (ACCons ka _ rest) =
    case kindedCanon t ka of
        Refl -> case substParamsInstDK Zero (unreflect t) Refl (TVar Zero : shiftTys Zero env) (declKind ks) of
            Refl -> case substShiftTys Zero (typeRepl t) env of
                Refl -> KArgsCons ka (appChainToKArgs (TApp f t) ts ks (t : env) rest)
appChainToKArgs _ (_ : _) [] _ ac = case ac of {}
appChainToKArgs _ [] (_ : _) _ ac = case ac of {}

-- | 'tConSpineAcc' on 'applyTyArgs' driven by 'KArgs' (needs no retained argument list).
tConSpineAccKArgs ::
    forall sig g f ts ks env acc.
    KArgs sig g ts ks env ->
    tConSpineAcc (applyTyArgs f ts) acc :~: tConSpineAcc f (appendTys ts acc)
tConSpineAccKArgs KArgsNil = Refl
tConSpineAccKArgs (KArgsCons (_ :: HasKind sig g t kt) rest) =
    tConSpineAccKArgs @_ @_ @(TApp f t) @_ @_ @_ @acc rest

-- | Right identity of 'appendTys' driven by 'KArgs'.
appendTysNilKArgs ::
    forall sig g ts ks env.
    KArgs sig g ts ks env ->
    appendTys ts [] :~: ts
appendTysNilKArgs KArgsNil = Refl
appendTysNilKArgs (KArgsCons _ rest) = case appendTysNilKArgs rest of Refl -> Refl

-- | Injectivity witness for 'tConApp'.
data ConAppEq (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) where
    ConAppEq :: ConAppEq d ts d ts

-- | Injectivity of 'tConApp', driven by 'Lookup' and 'KArgs' for the second head and argument list.
tConAppInjKArgs ::
    forall sig g d1 ts1 d2 decl ts2 ks2 env2.
    foreach (d1 :: Nat) (ts1 :: List Ty) ->
    Lookup sig d2 decl ->
    KArgs sig g ts2 ks2 env2 ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    ConAppEq d1 ts1 d2 ts2
tConAppInjKArgs d1 ts1 _ ka2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineAccKArgs @_ @_ @(TCon d2) @_ @_ @_ @[] ka2 of
        Refl -> case appendTysNilKArgs ka2 of
            Refl -> case eq of
                Refl -> ConAppEq

-- | 'KArgs' witnesses 'sameLenKinds'.
kargsSameLenKinds :: KArgs sig g ts ks env -> sameLenKinds ks ts :~: True
kargsSameLenKinds KArgsNil = Refl
kargsSameLenKinds (KArgsCons _ rest) = kargsSameLenKinds rest

{- | The pushed arguments of a constructor under a nominal coercion. See Note
[Preservation of the push].
-}
pushSlotsOk ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (co :: Co) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll (revTys ts) ->
    CoHas sig [] co (tConApp d ts) (tConApp d ts2) ->
    tConSpine (tConApp d ts) :~: IsConSpine d ts ->
    tConSpine (tConApp d ts2) :~: IsConSpine d ts2 ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    SlotPrefix k allSlots (revTys ts) xsAll esAll slots env xs es ->
    SlotPrefix
        k
        allSlots
        (revTys ts2)
        (pushXsOrd (slotOrder allSlots) j co xsAll Zero xsAll kosAll esAll)
        (pushEsOrd (slotOrder allSlots) j co xsAll Zero kosAll esAll kosAll esAll)
        slots
        env2
        (pushXs slots j co xs k xsAll kosAll esAll)
        (pushEs slots j co xsAll k kos es kosAll esAll) ->
    EnvOk sig ps env2 ->
    WfSlots sig ps slots ->
    SlotsOk sig [] slots xs kos es env ->
    SlotsOk
        sig
        []
        slots
        (pushXs slots j co xs k xsAll kosAll esAll)
        (pushKos slots j co xsAll k kos es kosAll esAll)
        (pushEs slots j co xsAll k kos es kosAll esAll)
        env2
pushSlotsOk _ _ [] _ _ _ [] [] [] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOk sig allSlots (SEx KType : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsEx WfKType SKKType wf) (SlotsEx kx rest) =
    SlotsEx
        kx
        ( pushSlotsOk
            sig
            allSlots
            slots
            xsAll
            kosAll
            esAll
            xs
            kos
            es
            (x : env)
            (x : env2)
            (EType KType : ps)
            k
            ts
            ts2
            co
            j
            okAll
            dco
            eqSp1
            eqSp2
            ld
            lc
            (SPExT sp1)
            (SPExT sp2)
            (EnvType kx SKKType eok2)
            wf
            rest
        )
pushSlotsOk sig allSlots (SEx (KTy f) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsEx (WfKTy kf) (SKKTy scF) wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAExKHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 scF kf
                kx' = KTm (TyCast (unreflectTyping [] x kx) cf kf2) Refl
             in SlotsEx
                    kx'
                    ( pushSlotsOk
                        sig
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (x : env)
                        (TTm (ECast (unreflect x) (CoField j k xsAll kosAll esAll co)) : env2)
                        (EType (KTy f) : ps)
                        (Succ k)
                        ts
                        ts2
                        co
                        j
                        okAll
                        dco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        (SPExK sp1)
                        (SPExK sp2)
                        (EnvType kx' (SKKTy scF) eok2)
                        wf
                        rest
                    )
pushSlotsOk sig allSlots (SEx (KFun k1 k2) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsEx (WfKFun _ _ _) scK wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf =
                    CField
                        dco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        (spSlotAt sp1 SAExArrHere)
                        okAll
                        (spInst sp1 Zero)
                        (spInst sp2 Zero)
                kx' = KCast kx (RCSym (RCSub cf))
             in SlotsEx
                    kx'
                    ( pushSlotsOk
                        sig
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (x : env)
                        (TCast x (RCoSym (RCoSub (CoField j k xsAll kosAll esAll co))) : env2)
                        (EType (KFun k1 k2) : ps)
                        (Succ k)
                        ts
                        ts2
                        co
                        j
                        okAll
                        dco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        (SPExArr sp1)
                        (SPExArr sp2)
                        (EnvType kx' scK eok2)
                        wf
                        rest
                    )
pushSlotsOk sig allSlots (SEq (MkEqn l rt) : slots) xsAll kosAll esAll xs (_ : kos) es env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsEq _ _ _ _ wf) (SlotsEq dk rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAEqL) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAEqR) okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                 in SlotsEq
                        (CTrans (CSym cL) (CTrans dk cR))
                        (pushSlotsOk sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 co j okAll dco eqSp1 eqSp2 ld lc (SPEq sp1) (SPEq sp2) eok2 wf rest)
pushSlotsOk sig allSlots (SField f : slots) xsAll kosAll esAll xs kos (_ : es) env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsField kf scF wf) (SlotsField de rest) =
    case plusRZero k of
        Refl ->
            let cf = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAFieldHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 scF kf
             in SlotsField
                    (TyCast de cf kf2)
                    (pushSlotsOk sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 co j okAll dco eqSp1 eqSp2 ld lc (SPField sp1) (SPField sp2) eok2 wf rest)
pushSlotsOk sig allSlots (SRField f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsFieldR kf scF wf) (SlotsFieldR de rest) =
    case plusRZero k of
        Refl ->
            let cf = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAFieldRHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 scF kf
                de' = TyCast de cf kf2
                e' = ECast e (CoField j k xsAll kosAll esAll co)
             in SlotsFieldR
                    de'
                    ( pushSlotsOk
                        sig
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (reflect e : env)
                        (reflect e' : env2)
                        (ERet f : ps)
                        (Succ k)
                        ts
                        ts2
                        co
                        j
                        okAll
                        dco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        (SPFieldR sp1)
                        (SPFieldR sp2)
                        (EnvRet (Is e') de' scF eok2)
                        wf
                        rest
                    )

-- | The representationally pushed arguments of a constructor.
pushSlotsOkR ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (rco :: RCo) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll (revTys ts) ->
    RCoHas sig [] rco (tConApp d ts) (tConApp d ts2) ->
    tConSpine (tConApp d ts) :~: IsConSpine d ts ->
    tConSpine (tConApp d ts2) :~: IsConSpine d ts2 ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    sameLenKinds ks ts :~: True ->
    SlotPrefix k allSlots (revTys ts) xsAll esAll slots env xs es ->
    SlotPrefix
        k
        allSlots
        (revTys ts2)
        (pushXsOrdR (slotOrder allSlots) j rco xsAll Zero xsAll kosAll esAll)
        (pushEsOrdR (slotOrder allSlots) j rco xsAll Zero kosAll esAll kosAll esAll)
        slots
        env2
        (pushXsR slots j rco xs k xsAll kosAll esAll)
        (pushEsR slots j rco xsAll k kos es kosAll esAll) ->
    EnvOk sig ps env2 ->
    WfSlots sig ps slots ->
    SlotsOk sig [] slots xs kos es env ->
    SlotsOk
        sig
        []
        slots
        (pushXsR slots j rco xs k xsAll kosAll esAll)
        (pushKosR slots j rco xsAll k kos es kosAll esAll)
        (pushEsR slots j rco xsAll k kos es kosAll esAll)
        env2
pushSlotsOkR _ _ [] _ _ _ [] [] [] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOkR sig allSlots (SEx KType : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx WfKType SKKType wf) (SlotsEx kx rest) =
    SlotsEx
        kx
        ( pushSlotsOkR
            sig
            allSlots
            slots
            xsAll
            kosAll
            esAll
            xs
            kos
            es
            (x : env)
            (x : env2)
            (EType KType : ps)
            k
            ts
            ts2
            rco
            j
            okAll
            drco
            eqSp1
            eqSp2
            ld
            lc
            slK
            (SPExT sp1)
            (SPExT sp2)
            (EnvType kx SKKType eok2)
            wf
            rest
        )
pushSlotsOkR sig allSlots (SEx (KTy f) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx (WfKTy kf) (SKKTy scF) wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAExKHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 scF kf
                kx' = KTm (TyCast (unreflectTyping [] x kx) cf kf2) Refl
             in SlotsEx
                    kx'
                    ( pushSlotsOkR
                        sig
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (x : env)
                        (TTm (ECast (unreflect x) (CoFieldR j k xsAll kosAll esAll rco)) : env2)
                        (EType (KTy f) : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (SPExK sp1)
                        (SPExK sp2)
                        (EnvType kx' (SKKTy scF) eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig allSlots (SEx (KFun k1 k2) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx (WfKFun _ _ _) scK wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf =
                    CFieldR
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (spSlotAt sp1 SAExArrHere)
                        okAll
                        (spInst sp1 Zero)
                        (spInst sp2 Zero)
                kx' = KCast kx (RCSym (RCSub cf))
             in SlotsEx
                    kx'
                    ( pushSlotsOkR
                        sig
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (x : env)
                        (TCast x (RCoSym (RCoSub (CoFieldR j k xsAll kosAll esAll rco))) : env2)
                        (EType (KFun k1 k2) : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (SPExArr sp1)
                        (SPExArr sp2)
                        (EnvType kx' scK eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig allSlots (SEq (MkEqn l rt) : slots) xsAll kosAll esAll xs (_ : kos) es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEq _ _ _ _ wf) (SlotsEq dk rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAEqL) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAEqR) okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                 in SlotsEq
                        (CTrans (CSym cL) (CTrans dk cR))
                        (pushSlotsOkR sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK (SPEq sp1) (SPEq sp2) eok2 wf rest)
pushSlotsOkR sig allSlots (SField f : slots) xsAll kosAll esAll xs kos (_ : es) env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsField kf scF wf) (SlotsField de rest) =
    case plusRZero k of
        Refl ->
            let rf = RCField drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAFieldHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 scF kf
             in SlotsField
                    (TyCastR de rf kf2)
                    (pushSlotsOkR sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK (SPField sp1) (SPField sp2) eok2 wf rest)
pushSlotsOkR sig allSlots (SRField f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsFieldR kf scF wf) (SlotsFieldR de rest) =
    case plusRZero k of
        Refl ->
            let rf = RCField drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAFieldRHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 scF kf
                de' = TyCastR de rf kf2
                e' = ECastR e (RCoField j k xsAll kosAll esAll rco)
             in SlotsFieldR
                    de'
                    ( pushSlotsOkR
                        sig
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (reflect e : env)
                        (reflect e' : env2)
                        (ERet f : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (SPFieldR sp1)
                        (SPFieldR sp2)
                        (EnvRet (Is e') de' scF eok2)
                        wf
                        rest
                    )

-- | The parameter kinds of a declaration, as a retained value.
kindsVal :: forall d ks cs. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Is ks
kindsVal sig ld = case lookupVal sig ld of
    Is decl -> case decl of
        MkDecl ks' _ -> Is ks'

{- | An expression that steps is not a variable, a constructor or a type, so
its type form is 'TTm'.
-}
stepReflect :: forall sig e'. foreach (e :: Expr) -> Step sig e e' -> reflect e :~: TTm e
stepReflect (EVar _) st = case st of {}
stepReflect (ECon _ _ _ _ _ _ _) st = case st of {}
stepReflect (EAbsurd _ _) st = absurdNoStep st
stepReflect (ETy _) st = case st of {}
stepReflect (ELam _ _) _ = Refl
stepReflect (ELamR _ _) _ = Refl
stepReflect (EApp _ _) _ = Refl
stepReflect (ETLam _ _) _ = Refl
stepReflect (ETApp _ _) _ = Refl
stepReflect (ECoLam _ _ _) _ = Refl
stepReflect (ECoApp _ _) _ = Refl
stepReflect (ECast _ _) _ = Refl
stepReflect (ECastR _ _) _ = Refl
stepReflect (ECase _ _ _) _ = Refl
stepReflect (ECaseR _ _ _ _ _) _ = Refl
stepReflect (ELet _ _ _) _ = Refl
stepReflect (EFix _ _) _ = Refl

-- | @Plus n m k@: @n + m = k@.
type Plus :: Nat -> Nat -> Nat -> Type
data Plus n m k where
    PlusZ :: Plus Zero m m
    PlusS :: Plus n (Succ m) k -> Plus (Succ n) m k

-- | A successor on the second argument moves to the result.
plusSuccR :: Plus n m k -> Plus n (Succ m) (Succ k)
plusSuccR PlusZ = PlusZ
plusSuccR (PlusS p) = PlusS (plusSuccR p)

-- | Zero is a right unit, for the position of a lookup.
plusZeroR :: Lookup xs n x -> Plus n Zero n
plusZeroR LHere = PlusZ
plusZeroR (LThere l) = PlusS (plusSuccR (plusZeroR l))

-- | The alternative of constructor @i@ of an ordinary match.
altAt ::
    AltsOk sig g alts cs ts r ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i alt ->
    HasType sig g alt (galtTy slots (revTys ts) r)
altAt AltsNil lc _ = case lc of {}
altAt (AltsCons d _) LHere LHere = d
altAt (AltsCons _ ok) (LThere lc) (LThere la) = altAt ok lc la

-- | The alternative of a retained match, with the fields of its constructor.
type AltRHit :: Sig -> List Entry -> Expr -> List Ty -> Ty -> Nat -> Nat -> Ty -> List Slot -> Type
data AltRHit sig g alt ts i d j r slots where
    AltRHit :: FieldsOf slots fs -> HasType sig g alt (altTy fs i d j ts r []) -> AltRHit sig g alt ts i d j r slots

{- | The alternative at position @n@ of a retained match whose alternatives
start at constructor @j0@: it is the alternative of constructor @n + j0@.
-}
altRAt ::
    AltsROk sig g alts cs ts i d j0 r ->
    Lookup alts n alt ->
    Lookup cs n (MkCon slots) ->
    Plus n j0 j ->
    AltRHit sig g alt ts i d j r slots
altRAt AltsRNil la _ _ = case la of {}
altRAt (AltsRCons fo d _) LHere LHere PlusZ = AltRHit fo d
altRAt (AltsRCons _ _ ok) (LThere la) (LThere lc) (PlusS p) = altRAt ok la lc p

-- | 'EAbsurd' does not step. See Note [Omitted alternatives] in "DHCore.Dep.Typing".
absurdNoStep :: Step sig (EAbsurd r co) e' -> a
absurdNoStep st = case st of {}

-- | A constructor of a declaration, as a retained value.
conVal :: forall d ks cs j con. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Lookup cs j con -> Is con
conVal sig ld lc = case lookupVal sig ld of
    Is decl -> case decl of
        MkDecl _ cs' -> lookupVal cs' lc

-- | Preservation: a step keeps the type of a closed expression.
preserve ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Step sig e e' ->
    HasType sig [] e' a
preserve sig _ (EApp (ELam a body) e) (TyApp (TyLam _ db fr) de) SBeta =
    case freshIndepTy @(termRepl e) @('Repl (TAll KType (TArr (TVar Zero) (TVar Zero))) (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) (ETy (TAll KType (TArr (TVar Zero) (TVar Zero))))) fr of
        Refl -> tySubst sig Zero [ETerm a] [] (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) e body (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
preserve _ _ (EApp (ELam _ _) _) (TyAppR df _) SBeta = case df of {}
preserve sig _ (EApp (ELamR a body) e) (TyAppR (TyLamR _ db) de) SBetaR =
    tySubst sig Zero [ERet a] [] (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) e body (SZ (Is (ERet a)) (HitRet (Is e) de)) db
preserve _ _ (EApp (ELamR _ _) _) (TyApp df _) SBetaR = case df of {}
preserve _ _ (EApp (ECastR (ELam _ _) _) _) (TyApp (TyCastR (TyLam ka db fr) drco (KArr _ kb2)) de) SPushRApp =
    TyCastR (TyApp (TyLam ka db fr) (TyCastR de (RCSym (RCDom drco)) ka)) (RCCod drco) kb2
preserve sig ws (EApp (ECastR (ELam a body) rco) _) (TyAppR (TyCastR (TyLam _ db _) drco _) _) SPushRApp =
    case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case typeOfD sig [ETerm a] body db of
            Is b1 -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case piParts (Is u2) of
                    PiParts a2 b2 -> rClosedArrNotPi sig rt rco a (lowerTy b1) a2 b2 ws lr drco
preserve sig _ (EApp (ECastR (ELamR _ _) rco) e) (TyAppR (TyCastR (TyLamR ka db) drco (KPi _ kb2)) de) SPushRAppR =
    case rcoEnds sig [] rco drco of
        Is2 _ u2 -> case piParts (Is u2) of
            PiParts a2 b2 ->
                TyCastR
                    (TyAppR (TyLamR ka db) (TyCastR de (RCSym (RCPiDom drco)) ka))
                    (RCInstR drco de)
                    (kindSubst sig Zero [ERet a2] [] (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) e b2 (SZ (Is (ERet a2)) (HitRet (Is e) de)) kb2)
preserve sig ws (EApp (ECastR (ELamR a body) rco) _) (TyApp (TyCastR (TyLamR _ db) drco _) _) SPushRAppR =
    case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case typeOfD sig [ERet a] body db of
            Is b1 -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case arrParts (Is u2) of
                    ArrParts a2 b2 -> rClosedArrNotPi sig rt (RCoSym rco) a2 b2 a b1 ws lr (RCSym drco)
preserve sig ws (EApp f _) (TyApp df de) (SAppL st) = TyApp (preserve sig ws f df st) de
preserve sig ws (EApp f _) (TyAppR df de) (SAppL st) = TyAppR (preserve sig ws f df st) de
preserve sig _ (ETApp (ETLam k body) t) (TyTApp (TyTLam _ db) kt) STBeta =
    tySubst sig Zero [EType k] [] (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) (unreflect t) body (SZ (Is (EType k)) (HitType (Is t) kt)) db
preserve sig ws (ETApp (ECastR (ETLam KType _) rco) t) (TyTApp (TyCastR (TyTLam wk db) drco (KAll _ kb2)) kt) SPushRTApp =
    case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case rClosedAllSameKind sig rt rco ws lr drco of
            SKType -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case allBody (Is u2) of
                    Is b2 ->
                        TyCastR
                            (TyTApp (TyTLam wk db) kt)
                            (RCInst drco kt)
                            (kindSubst sig Zero [EType KType] [] (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) (unreflect t) b2 (SZ (Is (EType KType)) (HitType (Is t) kt)) kb2)
preserve sig ws (ETApp (ECastR (ETLam (KTy a1) _) rco) t) (TyTApp (TyCastR (TyTLam (WfKTy ka1) db) drco (KAll _ kb2)) kt) SPushRTAppK =
    case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case rClosedAllSameKind sig rt rco ws lr drco of
            SKTy -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case allParts (Is u2) of
                    AllParts k2 b2 -> case k2 of
                        KTy a2 ->
                            let kCast = KTm (TyCast (unreflectTyping [] t kt) (CSym (CAllDom drco)) ka1) Refl
                             in TyCastR
                                    (TyTApp (TyTLam (WfKTy ka1) db) kCast)
                                    (RCInstK drco kt)
                                    (kindSubst sig Zero [EType (KTy a2)] [] (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) (unreflect t) b2 (SZ (Is (EType (KTy a2))) (HitType (Is t) kt)) kb2)
preserve sig ws (ETApp (ECastR (ETLam (KFun _ _) _) rco) t) (TyTApp (TyCastR (TyTLam wk db) drco (KAll _ kb2)) kt) SPushRTAppArr =
    case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case rClosedAllSameKind sig rt rco ws lr drco of
            SKFun -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case allParts (Is u2) of
                    AllParts k2 b2 -> case k2 of
                        KFun _ _ ->
                            let kCast = KCast kt drco
                             in TyCastR
                                    (TyTApp (TyTLam wk db) kCast)
                                    (RCInstArr drco kt)
                                    (kindSubst sig Zero [EType k2] [] (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) (unreflect t) b2 (SZ (Is (EType k2)) (HitType (Is t) kt)) kb2)
preserve sig ws (ETApp e _) (TyTApp de kt) (STAppL st) = TyTApp (preserve sig ws e de st) kt
preserve sig _ (ECoApp (ECoLam t1 t2 body) co) (TyCoApp (TyCoLam _ _ db) dco) SCoBeta =
    tySubst
        sig
        Zero
        [ECoer t1 t2]
        []
        co
        (ETy (TAll KType (TArr (TVar Zero) (TVar Zero))))
        body
        (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) dco))
        db
preserve sig _ (ECoApp (ECastR (ECoLam _ _ _) rco) co) (TyCoApp (TyCastR (TyCoLam k1 k2 db) drco (KCoArr _ _ kb2)) dco) SPushRCoApp =
    case rcoEnds sig [] rco drco of
        Is2 _ u2 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 ->
                TyCastR
                    (TyCoApp (TyCoLam k1 k2 db) (CTrans (CCoArrL drco) (CTrans dco (CSym (CCoArrR drco)))))
                    (RCCoInst drco dco)
                    (kindSubst sig Zero [ECoer v1 v2] [] co (ETy (TAll KType (TArr (TVar Zero) (TVar Zero)))) b2 (SZ (Is (ECoer v1 v2)) (HitCoer (Is co) dco)) kb2)
preserve sig ws (ECoApp f _) (TyCoApp df dco) (SCoAppL st) = TyCoApp (preserve sig ws f df st) dco
preserve sig ws (ECast e _) (TyCast de dco kt) (SCastCong st) = TyCast (preserve sig ws e de st) dco kt
preserve _ _ (ECast _ _) (TyCast dv dco kt) (SCastLam _) = TyCastR dv (RCSub dco) kt
preserve _ _ (ECast _ _) (TyCast dv dco kt) (SCastCon _) = TyCastR dv (RCSub dco) kt
preserve _ _ (ECast (ECastR _ _) _) (TyCast (TyCastR dv drco _) dco kt) (SCastNomR _) =
    TyCastR dv (RCTrans drco (RCSub dco)) kt
preserve sig ws (ECast (ECon d j ts ord xs kos es) co) (TyCast (TyCon l lc _ slotsOk) dco kt) (SPush eq) =
    case closedCon sig ws co d ts dco kt of
        JoinConCast eqCast -> case coEndsOk sig [] co NCNil dco of
            CoEndsOk _ eqR -> case eqR of
                Refl -> case eqCast of
                    Refl -> case eq of {}
        JoinCon ts2 eqSp2 -> case coEndsOk sig [] co NCNil dco of
            CoEndsOk _ eqR -> case eqR of
                Refl -> case eqSp2 of
                    Refl -> case eq of
                        Refl -> case coEnds sig [] co dco of
                            Is2 _ u2 -> case tConSpineSound u2 eqSp2 of
                                Refl -> case splitAppKind (TCon d) ts2 kt of
                                    SplitAppKind (KCon l') chain -> case lookupUnique l l' of
                                        Refl -> case kindsVal sig l of
                                            Is ks -> case conVal sig l lc of
                                                Is con -> case con of
                                                    MkCon slots -> case pushXsOrdSlotOrder slots j co xs Zero xs kos es of
                                                        Refl -> case pushKosOrdSlotOrder slots j co xs Zero kos es kos es of
                                                            Refl -> case pushEsOrdSlotOrder slots j co xs Zero kos es kos es of
                                                                Refl -> case wfConAt (wfDeclAt ws l) lc of
                                                                    WfCon wf ->
                                                                        let ka2 = appChainToKArgs (TCon d) ts2 ks [] chain
                                                                         in TyCon
                                                                                l
                                                                                lc
                                                                                ka2
                                                                                ( pushSlotsOk
                                                                                    sig
                                                                                    slots
                                                                                    slots
                                                                                    xs
                                                                                    kos
                                                                                    es
                                                                                    xs
                                                                                    kos
                                                                                    es
                                                                                    (revTys ts)
                                                                                    (revTys ts2)
                                                                                    (paramCtx ks)
                                                                                    Zero
                                                                                    ts
                                                                                    ts2
                                                                                    co
                                                                                    j
                                                                                    slotsOk
                                                                                    dco
                                                                                    (tConSpineConApp d ts)
                                                                                    (tConSpineConApp d ts2)
                                                                                    l
                                                                                    lc
                                                                                    SPZ
                                                                                    SPZ
                                                                                    (kargsToEnvOk ks (wfKindsAt ws l) EnvNil ka2)
                                                                                    wf
                                                                                    slotsOk
                                                                                )
preserve sig ws (ECastR e _) (TyCastR de drco kt) (SCastRCong st) = TyCastR (preserve sig ws e de st) drco kt
preserve _ _ (ECastR (ECastR _ _) _) (TyCastR (TyCastR dv dr1 _) dr2 kt) (SCastRTrans _) =
    TyCastR dv (RCTrans dr1 dr2) kt
preserve sig ws (ECastR (ECon d j ts ord xs kos es) rco) (TyCastR (TyCon l lc ka1 slotsOk) drco kt) (SPushRCon eq) =
    case rcoEndsOk sig [] rco NCNil drco of
        RCoEndsOk _ eqR -> case eqR of
            Refl -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                    Is2 _ ts2 -> case tConSpineSound u2 eq of
                        Refl -> case splitAppKind (TCon d) ts2 kt of
                            SplitAppKind (KCon l') chain -> case lookupUnique l l' of
                                Refl -> case kindsVal sig l of
                                    Is ks -> case conVal sig l lc of
                                        Is con -> case con of
                                            MkCon slots -> case pushXsOrdRSlotOrder slots j rco xs Zero xs kos es of
                                                Refl -> case pushKosOrdRSlotOrder slots j rco xs Zero kos es kos es of
                                                    Refl -> case pushEsOrdRSlotOrder slots j rco xs Zero kos es kos es of
                                                        Refl -> case wfConAt (wfDeclAt ws l) lc of
                                                            WfCon wf ->
                                                                let ka2 = appChainToKArgs (TCon d) ts2 ks [] chain
                                                                 in TyCon
                                                                        l
                                                                        lc
                                                                        ka2
                                                                        ( pushSlotsOkR
                                                                            sig
                                                                            slots
                                                                            slots
                                                                            xs
                                                                            kos
                                                                            es
                                                                            xs
                                                                            kos
                                                                            es
                                                                            (revTys ts)
                                                                            (revTys ts2)
                                                                            (paramCtx ks)
                                                                            Zero
                                                                            ts
                                                                            ts2
                                                                            rco
                                                                            j
                                                                            slotsOk
                                                                            drco
                                                                            (tConSpineConApp d ts)
                                                                            (tConSpineConApp d ts2)
                                                                            l
                                                                            lc
                                                                            (kargsSameLenKinds ka1)
                                                                            SPZ
                                                                            SPZ
                                                                            (kargsToEnvOk ks (wfKindsAt ws l) EnvNil ka2)
                                                                            wf
                                                                            slotsOk
                                                                        )
preserve sig _ (ECase (ECon d i ts ord xs kos es) r alts) (TyCase (TyCon l' lc _ slotsOk) l ka _ ok) (SCase la) =
    case tConAppInjKArgs d ts l ka Refl of
        ConAppEq -> case lookupUnique l l' of
            Refl -> case lookupVal alts la of
                Is alt -> case conVal sig l lc of
                    Is con -> case con of
                        MkCon slots -> case applyOrdSlotOrder slots alt xs kos es of
                            Refl -> applyGAlt sig alt slots xs kos es (revTys ts) r (altAt ok lc la) slotsOk
preserve sig ws (ECase e _ _) (TyCase de l ka kr ok) (SCaseScrut st) =
    TyCase (preserve sig ws e de st) l ka kr ok
preserve sig _ (ECaseR i (ECon d j ts ord [] [] es) co r alts) (TyCaseR (TyCon l' lc _ slotsOk) _ dco l ka _ ok) (SCaseR la) =
    case tConAppInjKArgs d ts l ka Refl of
        ConAppEq -> case lookupUnique l l' of
            Refl -> case conVal sig l lc of
                Is con -> case con of
                    MkCon slots -> caseRPres sig i d j ts ord slots es co r alts slotsOk Refl dco l lc ok la
preserve sig ws (ECaseR _ e _ _ _) (TyCaseR de ki dco l ka kr ok) (SCaseRScrut st) =
    case stepReflect e st of
        Refl ->
            let de' = preserve sig ws e de st
             in TyCaseR de' ki (CTrans dco (CStep st de')) l ka kr ok
preserve sig _ (ELet a e b) (TyLet _ de db fr) SLet =
    case freshIndepTy @(termRepl e) @('Repl (TAll KType (TArr (TVar Zero) (TVar Zero))) (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) (ETy (TAll KType (TArr (TVar Zero) (TVar Zero))))) fr of
        Refl -> tySubst sig Zero [ETerm a] [] (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero)))) e b (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
preserve sig _ (EFix a e) (TyFix ka de) SFix = case substShiftTy Zero (termRepl (EFix a e)) a of
    Refl ->
        tySubst
            sig
            Zero
            [ETerm a]
            []
            (CoRefl (TAll KType (TArr (TVar Zero) (TVar Zero))))
            (EFix a e)
            e
            (SZ (Is (ETerm a)) (HitTerm (Is (EFix a e)) (TyFix ka de)))
            de
preserve _ _ (EVar _) _ st = case st of {}
preserve _ _ (ELam _ _) _ st = case st of {}
preserve _ _ (ELamR _ _) _ st = case st of {}
preserve _ _ (ETLam _ _) _ st = case st of {}
preserve _ _ (ECoLam _ _ _) _ st = case st of {}
preserve _ _ (ECon _ _ _ _ _ _ _) _ st = case st of {}
preserve _ _ (EAbsurd _ _) _ st = absurdNoStep st
preserve _ _ (ETy _) d _ = case d of {}

-- | Preservation for the match step of a retained match.
caseRPres ::
    forall ks cs alt.
    foreach (sig :: Sig) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (slots :: List Slot) (es :: List Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    SlotsOk sig [] slots [] [] es (revTys ts) ->
    ord :~: slotOrder slots ->
    CoHas sig [] co i (reflect (ECon d j ts ord [] [] es)) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    AltsROk sig [] alts cs ts i d Zero r ->
    Lookup alts j alt ->
    HasType sig [] (ECoApp (applyOrd ord alt [] [] es) co) r
caseRPres sig i d j ts _ slots es co r alts slotsOk Refl dco _ lc ok la =
    case altRAt ok la lc (plusZeroR la) of
        AltRHit fo dalt -> case fieldsOfAllTagTm fo slotsOk of
            Refl -> case lookupVal alts la of
                Is alt -> case fieldsVal slots fo of
                    Is fts -> case applyOrdSlotOrder slots alt [] [] es of
                        Refl -> case applySlotsFields slots alt es slotsOk of
                            Refl -> case substShiftTy Zero (coerRepl co) r of
                                Refl ->
                                    TyCoApp
                                        (applyAlt sig fts fo alt i d j ts r [] es dalt slotsOk)
                                        dco
