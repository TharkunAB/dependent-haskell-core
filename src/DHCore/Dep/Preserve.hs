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

import DHCore.Arith (LE (..))
import DHCore.Dep.Complete (JoinCon (..), SameKindTag (..), closedCon, rClosedAllSameKind, rClosedArrNotPi)
import DHCore.Dep.Context
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (freshIndepTy)
import DHCore.Dep.Lemmas (shiftShiftTy, substShiftTy, substShiftTys)
import DHCore.Dep.Meta (applyAlt, applyGAlt, fieldsOfAllTagTm, kindedCanon, reflectKind, unreflectTyping)
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (
    NoTmKind (..),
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
    shiftParamsKindU,
    shiftParamsListU,
    shiftParamsU,
    shiftReflect,
    shiftUnreflect,
    substParamsKindU,
 )
import DHCore.Dep.Subst
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk)
import DHCore.Type (shiftVar (..), thick (..))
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
and the pushed fields 'pushEs'. Each slot type is 'TTm'-free in the
parameters, the existential slots, and the retained fields before it (Note
[Slot and representation types] in "DHCore.Dep.Sig"), so 'CField' (or
'CFieldR'/'RCField') types the coercion of each slot directly via
'instSlotAt' in the exact reversed prefix environment. 'pushSlotsOk' and
'pushSlotsOkR' walk the telescope once with a 'SlotPrefix' for each side
and an 'EnvOk' for the right environment, casting dependent existential
types ('SEx (KTy f)'), fields ('SField', 'SRField'), and rebuilding
equation coercions ('SEq').
-}

-- | Addition of positions, for the counter of 'instSlotRCons' and 'instSlotRRCons'.
addNat :: Nat -> Nat -> Nat
addNat Zero j = j
addNat (Succ a) j = Succ (addNat a j)

-- | A position plus zero, at the end.
addNatZero :: foreach (a :: Nat) -> addNat a Zero :~: a
addNatZero Zero = Refl
addNatZero (Succ a) = case addNatZero a of
    Refl -> Refl

-- | A position plus a successor, at the end.
addNatSuccR :: foreach (a :: Nat) (j :: Nat) -> addNat a (Succ j) :~: Succ (addNat a j)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ a) j = case addNatSuccR a j of
    Refl -> Refl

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
instSlotRConsLookup (MkCon _ : _) a Zero _ _ _ _ _ _ LHere = case addNatZero a of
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
instSlotRRConsLookup (MkCon _ : _) a Zero _ _ _ _ _ _ LHere = case addNatZero a of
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
coEndsOk sig g (CoField j k xs kos es co) nc (CField c eq1 eq2 ld lc _ _ _ eqL eqR) = case coEndsOk sig g co nc c of
    CoEndsOk Refl Refl -> case coEnds sig g co c of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 _ ts2 -> case eq1 of
                    Refl -> case eq2 of
                        Refl -> case instSlotOfLookup sig j k (revTys ts1) xs es ld lc of
                            Refl -> case instSlotROfLookup sig j k (revTys ts2) co xs kos es ld lc of
                                Refl -> CoEndsOk eqL eqR
coEndsOk sig g (CoFieldR j k xs kos es rco) nc (CFieldR r eq1 eq2 ld lc _ _ _ _ eqL eqR) = case rcoEndsOk sig g rco nc r of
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
rcoEndsOk sig g (RCoField j k xs kos es r) nc (RCField d eq1 eq2 ld lc _ _ _ _ eqL eqR) = case rcoEndsOk sig g r nc d of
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

-- | Shifting a list of types commutes with indexing ('nthTy').
nthShiftTy :: foreach (c :: Nat) (ts :: List Ty) (p :: Nat) -> nthTy (shiftTys c ts) p :~: shiftTy c (nthTy ts p)
nthShiftTy _ [] _ = Refl
nthShiftTy _ (_ : _) Zero = Refl
nthShiftTy c (_ : ts) (Succ p) = nthShiftTy c ts p

-- | Inserting a type at position @c@ of a parameter list.
type InsertList :: Nat -> Ty -> List Ty -> List Ty -> Type
data InsertList c u ts ts' where
    InsLZ :: InsertList Zero u ts (u : ts)
    InsLS :: InsertList c u ts ts' -> InsertList (Succ c) u (x : ts) (x : ts')

-- | Indexing a shifted variable into an inserted parameter list skips the inserted entry.
insertNthTy ::
    foreach (c :: Nat) (ts :: List Ty) (ts' :: List Ty) (x :: Nat) ->
    InsertList c u ts ts' ->
    nthTy ts' (shiftVar c x) :~: nthTy ts x
insertNthTy Zero _ (_ : _) _ InsLZ = Refl
insertNthTy (Succ _) (_ : _) (_ : _) Zero (InsLS _) = Refl
insertNthTy (Succ c) (_ : ts) (_ : ts') (Succ x) (InsLS ins) = insertNthTy c ts ts' x ins

-- | Shifting preserves 'InsertList'.
insertListShift ::
    foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) ->
    InsertList c u ts ts' ->
    InsertList c (shiftTy Zero u) (shiftTys Zero ts) (shiftTys Zero ts')
insertListShift Zero _ _ _ InsLZ = InsLZ
insertListShift (Succ c) u (_ : ts) (_ : ts') (InsLS ins) = InsLS (insertListShift c u ts ts' ins)

-- | Parameter substitution after a shift skips the inserted entry (kinds).
substParamsShiftKind ::
    foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (k :: Kind) ->
    InsertList c u ts ts' ->
    substParamsKind ts' (shiftKind c k) :~: substParamsKind ts k
substParamsShiftKind _ _ _ _ KType _ = Refl
substParamsShiftKind c u ts ts' (KTy a) ins = case substParamsShiftTy c u ts ts' a ins of Refl -> Refl
substParamsShiftKind c u ts ts' (KFun k1 k2) ins = case substParamsShiftKind c u ts ts' k1 ins of
    Refl -> case substParamsShiftKind (Succ c) (shiftTy Zero u) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero ts') k2 (InsLS (insertListShift c u ts ts' ins)) of
        Refl -> Refl

-- | Parameter substitution after a shift skips the inserted entry (types).
substParamsShiftTy ::
    foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (t :: Ty) ->
    InsertList c u ts ts' ->
    substParams ts' (shiftTy c t) :~: substParams ts t
substParamsShiftTy c _ ts ts' (TVar x) ins = insertNthTy c ts ts' x ins
substParamsShiftTy c u ts ts' (TArr a b) ins = case substParamsShiftTy c u ts ts' a ins of
    Refl -> case substParamsShiftTy c u ts ts' b ins of Refl -> Refl
substParamsShiftTy c u ts ts' (TAll k b) ins = case substParamsShiftKind c u ts ts' k ins of
    Refl -> case substParamsShiftTy (Succ c) (shiftTy Zero u) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero ts') b (InsLS (insertListShift c u ts ts' ins)) of
        Refl -> Refl
substParamsShiftTy c u ts ts' (TPi a b) ins = case substParamsShiftTy c u ts ts' a ins of
    Refl -> case substParamsShiftTy (Succ c) (shiftTy Zero u) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero ts') b (InsLS (insertListShift c u ts ts' ins)) of
        Refl -> Refl
substParamsShiftTy c u ts ts' (TCoArr t1 t2 b) ins = case substParamsShiftTy c u ts ts' t1 ins of
    Refl -> case substParamsShiftTy c u ts ts' t2 ins of
        Refl -> case substParamsShiftTy (Succ c) (shiftTy Zero u) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero ts') b (InsLS (insertListShift c u ts ts' ins)) of
            Refl -> Refl
substParamsShiftTy _ _ _ _ (TCon _) _ = Refl
substParamsShiftTy c u ts ts' (TApp f a) ins = case substParamsShiftTy c u ts ts' f ins of
    Refl -> case substParamsShiftTy c u ts ts' a ins of Refl -> Refl
substParamsShiftTy _ _ _ _ (TCast _ _) _ = Refl
substParamsShiftTy c u ts ts' (TPro _ _ us fs) ins = case substParamsShiftTys c u ts ts' us ins of
    Refl -> case substParamsShiftTys c u ts ts' fs ins of Refl -> Refl
substParamsShiftTy _ _ _ _ (TTm _) _ = Refl

-- | 'substParamsShiftTy' on a list of types.
substParamsShiftTys ::
    foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (us :: List Ty) ->
    InsertList c u ts ts' ->
    substParamsList ts' (shiftTys c us) :~: substParamsList ts us
substParamsShiftTys _ _ _ _ [] _ = Refl
substParamsShiftTys c u ts ts' (v : vs) ins = case substParamsShiftTy c u ts ts' v ins of
    Refl -> case substParamsShiftTys c u ts ts' vs ins of Refl -> Refl

-- | 'substParams' distributes over 'nthTy'.
substParamsNth ::
    foreach (ts :: List Ty) (us :: List Ty) (x :: Nat) ->
    substParams ts (nthTy us x) :~: nthTy (substParamsList ts us) x
substParamsNth _ [] _ = Refl
substParamsNth _ (_ : _) Zero = Refl
substParamsNth ts (_ : us) (Succ x) = substParamsNth ts us x

-- | Composition of 'substParamsKind'.
substParamsKindComp ::
    foreach (ts :: List Ty) (us :: List Ty) (k :: Kind) ->
    substParamsKind ts (substParamsKind us k) :~: substParamsKind (substParamsList ts us) k
substParamsKindComp _ _ KType = Refl
substParamsKindComp ts us (KTy a) = case substParamsComp ts us a of Refl -> Refl
substParamsKindComp ts us (KFun k1 k2) = case substParamsKindComp ts us k1 of
    Refl -> case substParamsKindComp (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero us) k2 of
        Refl -> case substParamsShiftTys Zero (TVar Zero) (shiftTys Zero ts) (TVar Zero : shiftTys Zero ts) us InsLZ of
            Refl -> case shiftParamsListU Zero ts us of
                Refl -> Refl

-- | Composition of 'substParams' (unconditional on all types).
substParamsComp ::
    foreach (ts :: List Ty) (us :: List Ty) (f :: Ty) ->
    substParams ts (substParams us f) :~: substParams (substParamsList ts us) f
substParamsComp ts us (TVar x) = substParamsNth ts us x
substParamsComp ts us (TArr a b) = case substParamsComp ts us a of
    Refl -> case substParamsComp ts us b of Refl -> Refl
substParamsComp ts us (TAll k b) = case substParamsKindComp ts us k of
    Refl -> case substParamsComp (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero us) b of
        Refl -> case substParamsShiftTys Zero (TVar Zero) (shiftTys Zero ts) (TVar Zero : shiftTys Zero ts) us InsLZ of
            Refl -> case shiftParamsListU Zero ts us of
                Refl -> Refl
substParamsComp ts us (TPi a b) = case substParamsComp ts us a of
    Refl -> case substParamsComp (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero us) b of
        Refl -> case substParamsShiftTys Zero (TVar Zero) (shiftTys Zero ts) (TVar Zero : shiftTys Zero ts) us InsLZ of
            Refl -> case shiftParamsListU Zero ts us of
                Refl -> Refl
substParamsComp ts us (TCoArr t1 t2 b) = case substParamsComp ts us t1 of
    Refl -> case substParamsComp ts us t2 of
        Refl -> case substParamsComp (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero us) b of
            Refl -> case substParamsShiftTys Zero (TVar Zero) (shiftTys Zero ts) (TVar Zero : shiftTys Zero ts) us InsLZ of
                Refl -> case shiftParamsListU Zero ts us of
                    Refl -> Refl
substParamsComp _ _ (TCon _) = Refl
substParamsComp ts us (TApp f a) = case substParamsComp ts us f of
    Refl -> case substParamsComp ts us a of Refl -> Refl
substParamsComp _ _ (TCast _ _) = Refl
substParamsComp ts us (TPro _ _ vs fs) = case substParamsListComp ts us vs of
    Refl -> case substParamsListComp ts us fs of Refl -> Refl
substParamsComp _ _ (TTm _) = Refl

-- | Composition of 'substParamsList'.
substParamsListComp ::
    foreach (ts :: List Ty) (us :: List Ty) (vs :: List Ty) ->
    substParamsList ts (substParamsList us vs) :~: substParamsList (substParamsList ts us) vs
substParamsListComp _ _ [] = Refl
substParamsListComp ts us (v : vs) = case substParamsComp ts us v of
    Refl -> case substParamsListComp ts us vs of Refl -> Refl

-- | 'substParams' distributes over curried type application 'applyTyArgs'.
substParamsApplyTyArgs ::
    foreach (env :: List Ty) (f :: Ty) (ts :: List Ty) ->
    substParams env (applyTyArgs f ts) :~: applyTyArgs (substParams env f) (substParamsList env ts)
substParamsApplyTyArgs _ _ [] = Refl
substParamsApplyTyArgs env f (t : ts) = substParamsApplyTyArgs env (TApp f t) ts

-- | Parameter environment pair shifted together at binder depth @c@.
type SubstEnv :: Nat -> List Ty -> List Ty -> Type
data SubstEnv c env1 env2 where
    SEZero :: SubstEnv Zero ts (TVar Zero : shiftTys Zero ts)
    SESucc ::
        Is2 env1 env2 ->
        SubstEnv c env1 env2 ->
        SubstEnv (Succ c) (TVar Zero : shiftTys Zero env1) (TVar Zero : shiftTys Zero env2)

-- | Outcome of 'thick' against a 'SubstEnv' pair.
type ThickNth :: Nat -> List Ty -> List Ty -> Nat -> Type
data ThickNth c env1 env2 y where
    TNMatch :: thick c y :~: Nothing -> nthTy env2 y :~: TVar y -> ThickNth c env1 env2 y
    TNMiss :: foreach (z :: Nat) -> thick c y :~: Just z -> nthTy env2 y :~: shiftTy c (nthTy env1 z) -> ThickNth c env1 env2 y

-- | Relate @nthTy env2 y@ to @nthTy env1@ across 'thick'.
thickNth ::
    foreach (c :: Nat) (env1 :: List Ty) (env2 :: List Ty) (y :: Nat) ->
    SubstEnv c env1 env2 ->
    ThickNth c env1 env2 y
thickNth Zero _ _ Zero SEZero = TNMatch Refl Refl
thickNth Zero env1 _ (Succ z) SEZero = case nthShiftTy Zero env1 z of
    Refl -> TNMiss z Refl Refl
thickNth (Succ _) _ _ Zero (SESucc _ _) = TNMiss Zero Refl Refl
thickNth (Succ c) (TVar Zero : _) (TVar Zero : _) (Succ y) (SESucc (Is2 env1' env2') se) =
    case thickNth c env1' env2' y se of
        TNMatch eqT eqN -> case eqT of
            Refl -> case nthShiftTy Zero env2' y of
                Refl -> case eqN of
                    Refl -> TNMatch Refl Refl
        TNMiss z eqT eqN -> case eqT of
            Refl -> case nthShiftTy Zero env2' y of
                Refl -> case eqN of
                    Refl -> case nthShiftTy Zero env1' z of
                        Refl -> case shiftShiftTy (LEZero :: LE Zero c) (nthTy env1' z) of
                            Refl -> TNMiss (Succ z) Refl Refl

-- | Variable case of 'substParamsSubstTy'.
substEnvVar ::
    foreach (c :: Nat) (env1 :: List Ty) (env2 :: List Ty) (a :: Ty) (x :: Nat) ->
    SubstEnv c env1 env2 ->
    reflect (unreflect a) :~: a ->
    reflect (unreflect (substParams env1 a)) :~: substParams env1 a ->
    substParams env1 (substTy c (typeRepl a) (TVar x))
        :~: substTy c (typeRepl (substParams env1 a)) (nthTy env2 x)
substEnvVar c env1 env2 a x se eqA eqSA = case thickNth c env1 env2 x se of
    TNMatch eqT eqN -> case eqT of
        Refl -> case eqN of
            Refl -> case eqA of
                Refl -> case eqSA of
                    Refl -> Refl
    TNMiss z eqT eqN -> case eqT of
        Refl -> case eqN of
            Refl -> case substShiftTy c (typeRepl (substParams env1 a)) (nthTy env1 z) of
                Refl -> Refl

-- | 'substParamsKind' commutes with a type substitution across 'SubstEnv'.
substParamsSubstKind ::
    foreach (c :: Nat) (env1 :: List Ty) (env2 :: List Ty) (a :: Ty) (k :: Kind) ->
    SubstEnv c env1 env2 ->
    reflect (unreflect a) :~: a ->
    reflect (unreflect (substParams env1 a)) :~: substParams env1 a ->
    substParamsKind env1 (substKind c (typeRepl a) k)
        :~: substKind c (typeRepl (substParams env1 a)) (substParamsKind env2 k)
substParamsSubstKind _ _ _ _ KType _ _ _ = Refl
substParamsSubstKind c env1 env2 a (KTy t) se eqA eqSA = case substParamsSubstTy c env1 env2 a t se eqA eqSA of
    Refl -> Refl
substParamsSubstKind c env1 env2 a (KFun k1 k2) se eqA eqSA = case substParamsSubstKind c env1 env2 a k1 se eqA eqSA of
    Refl -> case shiftUnreflect Zero a of
        Refl -> case shiftReflect Zero (unreflect a) of
            Refl -> case shiftUnreflect Zero (substParams env1 a) of
                Refl -> case shiftReflect Zero (unreflect (substParams env1 a)) of
                    Refl -> case substParamsShiftTy Zero (TVar Zero) (shiftTys Zero env1) (TVar Zero : shiftTys Zero env1) a InsLZ of
                        Refl -> case shiftParamsU Zero env1 a of
                            Refl -> case eqA of
                                Refl -> case eqSA of
                                    Refl ->
                                        case substParamsSubstKind
                                            (Succ c)
                                            (TVar Zero : shiftTys Zero env1)
                                            (TVar Zero : shiftTys Zero env2)
                                            (shiftTy Zero a)
                                            k2
                                            (SESucc (Is2 env1 env2) se)
                                            Refl
                                            Refl of
                                            Refl -> Refl

-- | 'substParams' commutes with a type substitution across 'SubstEnv'.
substParamsSubstTy ::
    foreach (c :: Nat) (env1 :: List Ty) (env2 :: List Ty) (a :: Ty) (t :: Ty) ->
    SubstEnv c env1 env2 ->
    reflect (unreflect a) :~: a ->
    reflect (unreflect (substParams env1 a)) :~: substParams env1 a ->
    substParams env1 (substTy c (typeRepl a) t)
        :~: substTy c (typeRepl (substParams env1 a)) (substParams env2 t)
substParamsSubstTy c env1 env2 a (TVar x) se eqA eqSA = substEnvVar c env1 env2 a x se eqA eqSA
substParamsSubstTy c env1 env2 a (TArr u v) se eqA eqSA = case substParamsSubstTy c env1 env2 a u se eqA eqSA of
    Refl -> case substParamsSubstTy c env1 env2 a v se eqA eqSA of Refl -> Refl
substParamsSubstTy c env1 env2 a (TAll k b) se eqA eqSA = case substParamsSubstKind c env1 env2 a k se eqA eqSA of
    Refl -> case shiftUnreflect Zero a of
        Refl -> case shiftReflect Zero (unreflect a) of
            Refl -> case shiftUnreflect Zero (substParams env1 a) of
                Refl -> case shiftReflect Zero (unreflect (substParams env1 a)) of
                    Refl -> case substParamsShiftTy Zero (TVar Zero) (shiftTys Zero env1) (TVar Zero : shiftTys Zero env1) a InsLZ of
                        Refl -> case shiftParamsU Zero env1 a of
                            Refl -> case eqA of
                                Refl -> case eqSA of
                                    Refl ->
                                        case substParamsSubstTy
                                            (Succ c)
                                            (TVar Zero : shiftTys Zero env1)
                                            (TVar Zero : shiftTys Zero env2)
                                            (shiftTy Zero a)
                                            b
                                            (SESucc (Is2 env1 env2) se)
                                            Refl
                                            Refl of
                                            Refl -> Refl
substParamsSubstTy c env1 env2 a (TPi u b) se eqA eqSA = case substParamsSubstTy c env1 env2 a u se eqA eqSA of
    Refl -> case shiftUnreflect Zero a of
        Refl -> case shiftReflect Zero (unreflect a) of
            Refl -> case shiftUnreflect Zero (substParams env1 a) of
                Refl -> case shiftReflect Zero (unreflect (substParams env1 a)) of
                    Refl -> case substParamsShiftTy Zero (TVar Zero) (shiftTys Zero env1) (TVar Zero : shiftTys Zero env1) a InsLZ of
                        Refl -> case shiftParamsU Zero env1 a of
                            Refl -> case eqA of
                                Refl -> case eqSA of
                                    Refl ->
                                        case substParamsSubstTy
                                            (Succ c)
                                            (TVar Zero : shiftTys Zero env1)
                                            (TVar Zero : shiftTys Zero env2)
                                            (shiftTy Zero a)
                                            b
                                            (SESucc (Is2 env1 env2) se)
                                            Refl
                                            Refl of
                                            Refl -> Refl
substParamsSubstTy c env1 env2 a (TCoArr t1 t2 b) se eqA eqSA = case substParamsSubstTy c env1 env2 a t1 se eqA eqSA of
    Refl -> case substParamsSubstTy c env1 env2 a t2 se eqA eqSA of
        Refl -> case shiftUnreflect Zero a of
            Refl -> case shiftReflect Zero (unreflect a) of
                Refl -> case shiftUnreflect Zero (substParams env1 a) of
                    Refl -> case shiftReflect Zero (unreflect (substParams env1 a)) of
                        Refl -> case substParamsShiftTy Zero (TVar Zero) (shiftTys Zero env1) (TVar Zero : shiftTys Zero env1) a InsLZ of
                            Refl -> case shiftParamsU Zero env1 a of
                                Refl -> case eqA of
                                    Refl -> case eqSA of
                                        Refl ->
                                            case substParamsSubstTy
                                                (Succ c)
                                                (TVar Zero : shiftTys Zero env1)
                                                (TVar Zero : shiftTys Zero env2)
                                                (shiftTy Zero a)
                                                b
                                                (SESucc (Is2 env1 env2) se)
                                                Refl
                                                Refl of
                                                Refl -> Refl
substParamsSubstTy _ _ _ _ (TCon _) _ _ _ = Refl
substParamsSubstTy c env1 env2 a (TApp f u) se eqA eqSA = case substParamsSubstTy c env1 env2 a f se eqA eqSA of
    Refl -> case substParamsSubstTy c env1 env2 a u se eqA eqSA of Refl -> Refl
substParamsSubstTy _ _ _ _ (TCast _ _) _ _ _ = Refl
substParamsSubstTy c env1 env2 a (TPro _ _ us fs) se eqA eqSA = case substParamsSubstTys c env1 env2 a us se eqA eqSA of
    Refl -> case substParamsSubstTys c env1 env2 a fs se eqA eqSA of Refl -> Refl
substParamsSubstTy _ _ _ _ (TTm _) _ _ _ = Refl

-- | 'substParamsSubstTy' on a list of types.
substParamsSubstTys ::
    foreach (c :: Nat) (env1 :: List Ty) (env2 :: List Ty) (a :: Ty) (us :: List Ty) ->
    SubstEnv c env1 env2 ->
    reflect (unreflect a) :~: a ->
    reflect (unreflect (substParams env1 a)) :~: substParams env1 a ->
    substParamsList env1 (substTys c (typeRepl a) us)
        :~: substTys c (typeRepl (substParams env1 a)) (substParamsList env2 us)
substParamsSubstTys _ _ _ _ [] _ _ _ = Refl
substParamsSubstTys c env1 env2 a (u : us) se eqA eqSA = case substParamsSubstTy c env1 env2 a u se eqA eqSA of
    Refl -> case substParamsSubstTys c env1 env2 a us se eqA eqSA of Refl -> Refl

-- | 'substParamsList' commutes with 'revAppendTys'.
substParamsRevAppendTys ::
    foreach (ts :: List Ty) (us :: List Ty) (acc :: List Ty) ->
    substParamsList ts (revAppendTys us acc) :~: revAppendTys (substParamsList ts us) (substParamsList ts acc)
substParamsRevAppendTys _ [] _ = Refl
substParamsRevAppendTys ts (u : us) acc = substParamsRevAppendTys ts us (u : acc)

-- | 'substParamsList' commutes with 'revTys'.
substParamsRevTys ::
    foreach (ts :: List Ty) (us :: List Ty) ->
    substParamsList ts (revTys us) :~: revTys (substParamsList ts us)
substParamsRevTys ts us = substParamsRevAppendTys ts us []

-- | Well-kinded reversed parameter/slot environment against a reversed telescope context.
type EnvOk :: Sig -> List Entry -> List Entry -> List Ty -> Type
data EnvOk sig g ps env where
    EnvNil :: EnvOk sig g [] []
    EnvCons ::
        HasKind sig g t (substParamsKind env (entryKind en)) ->
        EnvOk sig g ps env ->
        EnvOk sig g (en : ps) (t : env)

-- | Accumulate 'KArgs' into an 'EnvOk' over 'paramCtxAcc' and 'revAppendTys'.
kargsToEnvOk ::
    forall sig g ps ts env.
    foreach (ks :: List Kind) ->
    EnvOk sig g ps env ->
    KArgs sig g ts ks env ->
    EnvOk sig g (paramCtxAcc ps ks) (revAppendTys ts env)
kargsToEnvOk [] eok KArgsNil = eok
kargsToEnvOk (k : ks) eok (KArgsCons kt rest) =
    kargsToEnvOk @_ @_ @(EType k : ps) ks (EnvCons kt eok) rest

-- | Look up a context entry in a well-kinded environment 'EnvOk'.
envOkLookup ::
    foreach (ps :: List Entry) (env :: List Ty) (x :: Nat) ->
    EnvOk sig g ps env ->
    LookupEntry ps x en ->
    HasKind sig g (nthTy env x) (substParamsKind env (entryKind en))
envOkLookup [] [] _ EnvNil l = case l of {}
envOkLookup (b : _) (t : env) Zero (EnvCons kt _) EHere =
    case entryKindShift @Zero b of
        Refl -> case substParamsShiftKind Zero t env (t : env) (entryKind b) InsLZ of
            Refl -> kt
envOkLookup (_ : ps) (t : env) (Succ y) (EnvCons _ eok) (EThere l) =
    case entryAt ps l of
        Is en -> case entryKindShift @Zero en of
            Refl -> case substParamsShiftKind Zero t env (t : env) (entryKind en) InsLZ of
                Refl -> envOkLookup ps env y eok l

{- | Parameter environment extended under binders of a higher-order slot type
('TAll', 'TPi', 'TCoArr'). See 'paramsKind'.
-}
type ParamMap :: Sig -> List Entry -> List Ty -> List Entry -> Type
data ParamMap sig g ts ps where
    PMBase :: EnvOk sig g ps ts -> ParamMap sig g ts ps
    PMAll ::
        Is ts ->
        ParamMap sig g ts ps ->
        ParamMap sig (EType (substParamsKind ts k) : g) (TVar Zero : shiftTys Zero ts) (EType k : ps)
    PMPi ::
        Is ts ->
        ParamMap sig g ts ps ->
        ParamMap sig (ERet (substParams ts a) : g) (TVar Zero : shiftTys Zero ts) (ERet a : ps)
    PMCoArr ::
        Is ts ->
        ParamMap sig g ts ps ->
        ParamMap sig (ECoer u1 u2 : g) (TVar Zero : shiftTys Zero ts) (ECoer t1 t2 : ps)

-- | Result of dropping the head binder from a variable kinding derivation at @Succ y@.
type TailVarKind :: Sig -> List Entry -> Nat -> Kind -> Type
data TailVarKind sig ps y k where
    TailVarKind :: foreach (k' :: Kind) -> k :~: shiftKind Zero k' -> HasKind sig ps (TVar y) k' -> TailVarKind sig ps y k

-- | Drop the head binder from a variable kinding derivation at @Succ y@.
tailVarKind :: foreach (ps :: List Entry) -> HasKind sig (en : ps) (TVar (Succ y)) k -> TailVarKind sig ps y k
tailVarKind ps (KVarT (EThere l)) = case entryAt ps l of
    Is (EType k') -> TailVarKind k' Refl (KVarT l)
tailVarKind ps (KVarTR (EThere l)) = case entryAt ps l of
    Is (ETypeR a') -> TailVarKind (KTy a') Refl (KVarTR l)
tailVarKind ps (KVarR (EThere l)) = case entryAt ps l of
    Is (ERet a') -> TailVarKind (KTy a') Refl (KVarR l)
tailVarKind ps (KVarO (EThere l)) = case entryAt ps l of
    Is (ETerm a') -> TailVarKind (KTy a') Refl (KVarO l)

-- | Variable case of 'paramsKindMap'.
pmVar ::
    forall k.
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (ts :: List Ty) (x :: Nat) ->
    ParamMap sig g ts ps ->
    HasKind sig ps (TVar x) k ->
    HasKind sig g (nthTy ts x) (substParamsKind ts k)
pmVar sig ps g ts x pm hk = case pm of
    PMBase eok -> case hk of
        KVarT l -> envOkLookup ps ts x eok l
        KVarTR l -> envOkLookup ps ts x eok l
        KVarR l -> envOkLookup ps ts x eok l
        KVarO l -> envOkLookup ps ts x eok l
    PMAll (Is ts0) pm' -> case ps of
        EType k0 : ps' -> case g of
            _ : g' -> case x of
                Zero -> case hk of
                    KVarT EHere ->
                        case shiftParamsKindU Zero ts0 k0 of
                            Refl -> case substParamsShiftKind Zero (TVar Zero) (shiftTys Zero ts0) (TVar Zero : shiftTys Zero ts0) k0 InsLZ of
                                Refl -> KVarT EHere
                    KVarTR l -> case l of {}
                    KVarR l -> case l of {}
                    KVarO l -> case l of {}
                Succ y -> case tailVarKind ps' hk of
                    TailVarKind k' Refl hk' ->
                        case nthShiftTy Zero ts0 y of
                            Refl -> case shiftParamsKindU Zero ts0 k' of
                                Refl -> case substParamsShiftKind Zero (TVar Zero) (shiftTys Zero ts0) (TVar Zero : shiftTys Zero ts0) k' InsLZ of
                                    Refl -> kindWk sig Zero g' (nthTy ts0 y) InsZ (pmVar sig ps' g' ts0 y pm' hk')
    PMPi (Is ts0) pm' -> case ps of
        ERet a : ps' -> case g of
            _ : g' -> case x of
                Zero -> case hk of
                    KVarT l -> case l of {}
                    KVarTR l -> case l of {}
                    KVarR EHere ->
                        case shiftParamsU Zero ts0 a of
                            Refl -> case substParamsShiftTy Zero (TVar Zero) (shiftTys Zero ts0) (TVar Zero : shiftTys Zero ts0) a InsLZ of
                                Refl -> KVarR EHere
                    KVarO l -> case l of {}
                Succ y -> case tailVarKind ps' hk of
                    TailVarKind k' Refl hk' ->
                        case nthShiftTy Zero ts0 y of
                            Refl -> case shiftParamsKindU Zero ts0 k' of
                                Refl -> case substParamsShiftKind Zero (TVar Zero) (shiftTys Zero ts0) (TVar Zero : shiftTys Zero ts0) k' InsLZ of
                                    Refl -> kindWk sig Zero g' (nthTy ts0 y) InsZ (pmVar sig ps' g' ts0 y pm' hk')
    PMCoArr (Is ts0) pm' -> case ps of
        ECoer _ _ : ps' -> case g of
            _ : g' -> case x of
                Zero -> case hk of
                    KVarT l -> case l of {}
                    KVarTR l -> case l of {}
                    KVarR l -> case l of {}
                    KVarO l -> case l of {}
                Succ y -> case tailVarKind ps' hk of
                    TailVarKind k' Refl hk' ->
                        case nthShiftTy Zero ts0 y of
                            Refl -> case shiftParamsKindU Zero ts0 k' of
                                Refl -> case substParamsShiftKind Zero (TVar Zero) (shiftTys Zero ts0) (TVar Zero : shiftTys Zero ts0) k' InsLZ of
                                    Refl -> kindWk sig Zero g' (nthTy ts0 y) InsZ (pmVar sig ps' g' ts0 y pm' hk')

-- | Parameter instantiation preserves kind well-formedness on any 'TTm'-free kind.
paramsWfKind ::
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (ts :: List Ty) (k :: Kind) ->
    ParamMap sig g ts ps ->
    NoTmKind k ->
    WfKind sig ps k ->
    WfKind sig g (substParamsKind ts k)
paramsWfKind _ _ _ _ KType _ NoTmKType WfKType = WfKType
paramsWfKind sig ps g ts (KTy a) pm (NoTmKTy na) (WfKTy ka) = WfKTy (paramsKindMap sig ps g ts a pm na ka)
paramsWfKind sig ps g ts (KFun k1 k2) pm (NoTmKFun nk1 nk2) (WfKFun wk1 wk2 trk) =
    WfKFun
        (paramsWfKind sig ps g ts k1 pm nk1 wk1)
        (paramsWfKind sig (EType k1 : ps) (EType (substParamsKind ts k1) : g) (TVar Zero : shiftTys Zero ts) k2 (PMAll (Is ts) pm) nk2 wk2)
        (substParamsKindTRK @(TVar Zero : shiftTys Zero ts) trk)

-- | Parameter instantiation preserves kinding on any 'TTm'-free type ('NoTmTy').
paramsKindMap ::
    forall k.
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (ts :: List Ty) (f :: Ty) ->
    ParamMap sig g ts ps ->
    NoTmTy f ->
    HasKind sig ps f k ->
    HasKind sig g (substParams ts f) (substParamsKind ts k)
paramsKindMap sig ps g ts (TVar x) pm NoTmVar hk = pmVar sig ps g ts x pm hk
paramsKindMap sig ps g ts (TArr a b) pm (NoTmArr na nb) (KArr ka kb) =
    KArr (paramsKindMap sig ps g ts a pm na ka) (paramsKindMap sig ps g ts b pm nb kb)
paramsKindMap sig ps g ts (TAll k0 b) pm (NoTmAll nk0 nb) (KAll wk kb) =
    KAll
        (paramsWfKind sig ps g ts k0 pm nk0 wk)
        (paramsKindMap sig (EType k0 : ps) (EType (substParamsKind ts k0) : g) (TVar Zero : shiftTys Zero ts) b (PMAll (Is ts) pm) nb kb)
paramsKindMap sig ps g ts (TPi a b) pm (NoTmPi na nb) (KPi ka kb) =
    KPi
        (paramsKindMap sig ps g ts a pm na ka)
        (paramsKindMap sig (ERet a : ps) (ERet (substParams ts a) : g) (TVar Zero : shiftTys Zero ts) b (PMPi (Is ts) pm) nb kb)
paramsKindMap sig ps g ts (TCoArr t1 t2 b) pm (NoTmCoArr n1 n2 nb) (KCoArr k1 k2 kb) =
    KCoArr
        (paramsKindMap sig ps g ts t1 pm n1 k1)
        (paramsKindMap sig ps g ts t2 pm n2 k2)
        (paramsKindMap sig (ECoer t1 t2 : ps) (ECoer (substParams ts t1) (substParams ts t2) : g) (TVar Zero : shiftTys Zero ts) b (PMCoArr (Is ts) pm) nb kb)
paramsKindMap sig _ _ ts (TCon _) _ NoTmCon (KCon l) = case lookupVal sig l of
    Is decl -> case substParamsKindComp ts [] (declKind (declParams decl)) of
        Refl -> KCon l
paramsKindMap sig ps g ts (TApp f a) pm (NoTmApp nf na) (KApp kf ka trk) = case kindOfD sig ps f kf of
    Is (KFun _ k2) ->
        let da = paramsKindMap sig ps g ts a pm na ka
         in case substParamsSubstKind Zero ts (TVar Zero : shiftTys Zero ts) a k2 SEZero (kindedCanon a ka) (kindedCanon (substParams ts a) da) of
                Refl ->
                    KApp
                        (paramsKindMap sig ps g ts f pm nf kf)
                        da
                        (substParamsKindTRK @(TVar Zero : shiftTys Zero ts) trk)
paramsKindMap sig ps g ts (TPro d _ us fs) pm (NoTmPro nus nfs) (KPro ld ka lc fo kf) =
    case lookupVal sig ld of
        Is (MkDecl ks' cs') -> case lookupVal cs' lc of
            Is (MkCon slots) -> case fieldsVal slots fo of
                Is fts -> case substParamsApplyTyArgs ts (TCon d) us of
                    Refl -> case substParamsListComp ts (revTys us) fts of
                        Refl -> case substParamsRevTys ts us of
                            Refl ->
                                KPro
                                    ld
                                    (paramsKArgs sig ps g ts us ks' [] pm nus ka)
                                    lc
                                    fo
                                    (paramsKFields sig ps g ts fs (substParamsList (revTys us) fts) pm nfs kf)

-- | 'paramsKindMap' on the arguments of a datatype.
paramsKArgs ::
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (ts :: List Ty) (us :: List Ty) (ks' :: List Kind) (env :: List Ty) ->
    ParamMap sig g ts ps ->
    NoTmTys us ->
    KArgs sig ps us ks' env ->
    KArgs sig g (substParamsList ts us) ks' (substParamsList ts env)
paramsKArgs _ _ _ _ [] [] _ _ NoTmNil KArgsNil = KArgsNil
paramsKArgs sig ps g ts (u : us) (k0 : ks') env pm (NoTmCons nu nus) (KArgsCons k ka') =
    case substParamsKindComp ts env k0 of
        Refl ->
            KArgsCons
                (paramsKindMap sig ps g ts u pm nu k)
                (paramsKArgs sig ps g ts us ks' (u : env) pm nus ka')

-- | 'paramsKindMap' on the index terms of a promoted constructor.
paramsKFields ::
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (ts :: List Ty) (fs :: List Ty) (fts :: List Ty) ->
    ParamMap sig g ts ps ->
    NoTmTys fs ->
    KFields sig ps fs fts ->
    KFields sig g (substParamsList ts fs) (substParamsList ts fts)
paramsKFields _ _ _ _ [] [] _ NoTmNil KFieldsNil = KFieldsNil
paramsKFields sig ps g ts (f : fs) (_ : fts) pm (NoTmCons nf nfs) (KFieldsCons k kf) =
    KFieldsCons (paramsKindMap sig ps g ts f pm nf k) (paramsKFields sig ps g ts fs fts pm nfs kf)

{- | A 'TTm'-free slot type at well-kinded arguments is well kinded. See
Note [Preservation of the push].
-}
paramsKind ::
    forall k.
    foreach (sig :: Sig) (ps :: List Entry) (ts :: List Ty) (f :: Ty) ->
    EnvOk sig [] ps ts ->
    NoTmTy f ->
    HasKind sig ps f k ->
    HasKind sig [] (substParams ts f) (substParamsKind ts k)
paramsKind sig ps ts f eok nt hk = paramsKindMap sig ps [] ts f (PMBase eok) nt hk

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
        Refl -> case substParamsKindU Zero (typeRepl t) (TVar Zero : shiftTys Zero env) (declKind ks) of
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
    EnvOk sig [] ps env2 ->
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
pushSlotsOk sig allSlots (SEx KType : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsEx WfKType NoTmKType wf) (SlotsEx kx rest) =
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
            (EnvCons kx eok2)
            wf
            rest
        )
pushSlotsOk sig allSlots (SEx (KTy f) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsEx (WfKTy kf) (NoTmKTy nf) wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAExKHere) nf okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 nf kf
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
                        (EnvCons kx' eok2)
                        wf
                        rest
                    )
pushSlotsOk sig allSlots (SEx (KFun k1 k2) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsEx (WfKFun _ _ _) (NoTmKFun nk1 nk2) wf) (SlotsEx kx rest) =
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
                        (NoTmAll (NoTmKFun nk1 nk2) (NoTmAll NoTmKType (NoTmArr NoTmVar NoTmVar)))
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
                        (EnvCons kx' eok2)
                        wf
                        rest
                    )
pushSlotsOk sig allSlots (SEq (MkEqn l rt) : slots) xsAll kosAll esAll xs (_ : kos) es env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsEq _ _ nl nr wf) (SlotsEq dk rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAEqL) nl okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAEqR) nr okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                 in SlotsEq
                        (CTrans (CSym cL) (CTrans dk cR))
                        (pushSlotsOk sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 co j okAll dco eqSp1 eqSp2 ld lc (SPEq sp1) (SPEq sp2) eok2 wf rest)
pushSlotsOk sig allSlots (SField f : slots) xsAll kosAll esAll xs kos (_ : es) env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsField kf nf wf) (SlotsField de rest) =
    case plusRZero k of
        Refl ->
            let cf = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAFieldHere) nf okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 nf kf
             in SlotsField
                    (TyCast de cf kf2)
                    (pushSlotsOk sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 co j okAll dco eqSp1 eqSp2 ld lc (SPField sp1) (SPField sp2) eok2 wf rest)
pushSlotsOk sig allSlots (SRField f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 co j okAll dco eqSp1 eqSp2 ld lc sp1 sp2 eok2 (WfSlotsFieldR kf nf wf) (SlotsFieldR de rest) =
    case plusRZero k of
        Refl ->
            let cf = CField dco eqSp1 eqSp2 ld lc (spSlotAt sp1 SAFieldRHere) nf okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 nf kf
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
                        (EnvCons (reflectKind sig [] e' de') eok2)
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
    EnvOk sig [] ps env2 ->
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
pushSlotsOkR sig allSlots (SEx KType : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx WfKType NoTmKType wf) (SlotsEx kx rest) =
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
            (EnvCons kx eok2)
            wf
            rest
        )
pushSlotsOkR sig allSlots (SEx (KTy f) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx (WfKTy kf) (NoTmKTy nf) wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAExKHere) nf okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 nf kf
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
                        (EnvCons kx' eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig allSlots (SEx (KFun k1 k2) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx (WfKFun _ _ _) (NoTmKFun nk1 nk2) wf) (SlotsEx kx rest) =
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
                        (NoTmAll (NoTmKFun nk1 nk2) (NoTmAll NoTmKType (NoTmArr NoTmVar NoTmVar)))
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
                        (EnvCons kx' eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig allSlots (SEq (MkEqn l rt) : slots) xsAll kosAll esAll xs (_ : kos) es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEq _ _ nl nr wf) (SlotsEq dk rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAEqL) nl okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAEqR) nr okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                 in SlotsEq
                        (CTrans (CSym cL) (CTrans dk cR))
                        (pushSlotsOkR sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK (SPEq sp1) (SPEq sp2) eok2 wf rest)
pushSlotsOkR sig allSlots (SField f : slots) xsAll kosAll esAll xs kos (_ : es) env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsField kf nf wf) (SlotsField de rest) =
    case plusRZero k of
        Refl ->
            let rf = RCField drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAFieldHere) nf okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 nf kf
             in SlotsField
                    (TyCastR de rf kf2)
                    (pushSlotsOkR sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK (SPField sp1) (SPField sp2) eok2 wf rest)
pushSlotsOkR sig allSlots (SRField f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsFieldR kf nf wf) (SlotsFieldR de rest) =
    case plusRZero k of
        Refl ->
            let rf = RCField drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAFieldRHere) nf okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig ps env2 f eok2 nf kf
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
                        (EnvCons (reflectKind sig [] e' de') eok2)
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
                                                                                    (kargsToEnvOk ks EnvNil ka2)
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
                                                                            (kargsToEnvOk ks EnvNil ka2)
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
                            Refl -> applyGAlt alt slots xs kos es (revTys ts) r (altAt ok lc la) slotsOk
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
                                        (applyAlt fts fo alt i d j ts r [] es dalt slotsOk)
                                        dco
