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
    stepReflect (..),
    preserve (..),
) where

import DHCore.Dep.Complete (JoinCon (..), closedCon, rClosedAllKind, rClosedArrNotPi)
import DHCore.Dep.Context
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (freshIndepTy)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Meta (applyAlt, applyGAlt, envTysFromAppend, reflectKind)
import DHCore.Dep.Roles (HasLeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (appendKinds (..), envTys (..), envTysFrom (..), fieldsOfUnique, galtTy, lookupUnique, slotOrder (..), slotsTys (..))
import DHCore.Dep.Step
import DHCore.Dep.StepLemmas (applyOrdSlotOrder, applySlotsFields, pushEsOrdRSlotOrder, pushEsOrdSlotOrder, pushKosOrdRSlotOrder, pushKosOrdSlotOrder, shiftAppendTys)
import DHCore.Dep.Subst
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk)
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
computes it, so the step gives the constructor the arguments @ts2@ and
the same existential types @xs@. Each slot type is 'TTm'-free in the
parameters and the existential slots before it (Note [Slot and
representation types] in "DHCore.Dep.Sig"), so 'CField' types the coercion
of each slot at the full arguments, and 'substParamsAppend' takes it to the
arguments before the slot. 'pushSlotsOk' walks the telescope once. It casts
each field, with 'paramsKind' for the kind of its type at the new arguments,
and it rebuilds each equation coercion. A 'Drop' gives the position of each
slot type.
-}

-- | Addition of positions, for the counter of 'envTysRCons'.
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

-- | The environment entries at a looked-up constructor.
envTysConsLookup ::
    foreach (cs :: List Con) (j :: Nat) (xs :: List Ty) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    envTysCons cs j xs es :~: envTys slots xs es
envTysConsLookup (MkCon _ : _) Zero _ _ Here = Refl
envTysConsLookup (MkCon _ : cs) (Succ j) xs es (There l) = envTysConsLookup cs j xs es l
envTysConsLookup [] _ _ _ l = case l of {}

-- | The environment entries at a looked-up constructor of a signature.
envTysOfLookup ::
    foreach (sig :: Sig) (j :: Nat) (xs :: List Ty) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    envTysOf sig d j xs es :~: envTys slots xs es
envTysOfLookup (MkDecl _ cs : _) j xs es Here lc = envTysConsLookup cs j xs es lc
envTysOfLookup (MkDecl _ _ : sig) j xs es (There ld) lc = envTysOfLookup sig j xs es ld lc
envTysOfLookup (MkNewDecl _ _ : sig) j xs es (There ld) lc = envTysOfLookup sig j xs es ld lc
envTysOfLookup [] _ _ _ ld _ = case ld of {}

{- | The environment entries at the pushed fields of a looked-up
constructor. The counter of 'envTysRCons' starts at @a@, so the pushed
fields are at constructor index @a@ plus the position.
-}
envTysRConsLookup ::
    foreach (cs :: List Con) (a :: Nat) (j :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    envTysRCons cs a j co xs kos es :~: envTys slots xs (pushEsOrd (slotOrder slots) (addNat a j) co xs Zero kos es kos es)
envTysRConsLookup (MkCon _ : _) a Zero _ _ _ _ Here = case addNatZero a of
    Refl -> Refl
envTysRConsLookup (MkCon _ : cs) a (Succ j) co xs kos es (There l) = case addNatSuccR a j of
    Refl -> envTysRConsLookup cs (Succ a) j co xs kos es l
envTysRConsLookup [] _ _ _ _ _ _ l = case l of {}

-- | The environment entries at the pushed fields, in a signature.
envTysROfLookup ::
    foreach (sig :: Sig) (j :: Nat) (co :: Co) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    envTysROf sig d j co xs kos es :~: envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
envTysROfLookup (MkDecl _ cs : _) j co xs kos es Here lc = envTysRConsLookup cs Zero j co xs kos es lc
envTysROfLookup (MkDecl _ _ : sig) j co xs kos es (There ld) lc = envTysROfLookup sig j co xs kos es ld lc
envTysROfLookup (MkNewDecl _ _ : sig) j co xs kos es (There ld) lc = envTysROfLookup sig j co xs kos es ld lc
envTysROfLookup [] _ _ _ _ _ ld _ = case ld of {}

-- | The environment entries at the representationally pushed fields of a looked-up constructor.
envTysRRConsLookup ::
    foreach (cs :: List Con) (a :: Nat) (j :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup cs j (MkCon slots) ->
    envTysRRCons cs a j rco xs kos es :~: envTys slots xs (pushEsOrdR (slotOrder slots) (addNat a j) rco xs Zero kos es kos es)
envTysRRConsLookup (MkCon _ : _) a Zero _ _ _ _ Here = case addNatZero a of
    Refl -> Refl
envTysRRConsLookup (MkCon _ : cs) a (Succ j) rco xs kos es (There l) = case addNatSuccR a j of
    Refl -> envTysRRConsLookup cs (Succ a) j rco xs kos es l
envTysRRConsLookup [] _ _ _ _ _ _ l = case l of {}

-- | The environment entries at the representationally pushed fields, in a signature.
envTysRROfLookup ::
    foreach (sig :: Sig) (j :: Nat) (rco :: RCo) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    envTysRROf sig d j rco xs kos es :~: envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
envTysRROfLookup (MkDecl _ cs : _) j rco xs kos es Here lc = envTysRRConsLookup cs Zero j rco xs kos es lc
envTysRROfLookup (MkDecl _ _ : sig) j rco xs kos es (There ld) lc = envTysRROfLookup sig j rco xs kos es ld lc
envTysRROfLookup (MkNewDecl _ _ : sig) j rco xs kos es (There ld) lc = envTysRROfLookup sig j rco xs kos es ld lc
envTysRROfLookup [] _ _ _ _ _ ld _ = case ld of {}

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
coEndsOk sig g (CoPro _ _ kos) nc (CPro cs) = case coEndsArgsOk sig g kos nc cs of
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
coEndsOk sig g (CoDom co) nc (CDom d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCod co) nc (CCod d) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoInst co _) nc (CInst d _) = case coEndsOk sig g co nc d of
    CoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoNth _ co) nc (CNthCon c l1 l2) = case coEndsOk sig g co nc c of
    CoEndsOk Refl Refl -> case lookupNthMay l1 of
        Refl -> case lookupNthMay l2 of
            Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoNth _ co) nc (CNthPro c l1 l2) = case coEndsOk sig g co nc c of
    CoEndsOk Refl Refl -> case lookupNthMay l1 of
        Refl -> case lookupNthMay l2 of
            Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoField j _ xs kos es co) nc (CField c ld lc lf _ _) = case coEndsOk sig g co nc c of
    CoEndsOk Refl Refl -> case lookupNthMay ld of
        Refl -> case lookupNthMay lc of
            Refl -> case lookupNthMay lf of
                Refl -> case envTysOfLookup sig j xs es ld lc of
                    Refl -> case envTysROfLookup sig j co xs kos es ld lc of
                        Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoFieldR j _ xs kos es rco) nc (CFieldR r ld lc eqs _ _) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> case lookupNthMay ld of
        Refl -> case lookupNthMay lc of
            Refl -> case lookupNthMay (eqSlotLookup eqs) of
                Refl -> case envTysOfLookup sig j xs es ld lc of
                    Refl -> case envTysRROfLookup sig j rco xs kos es ld lc of
                        Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCoArrL rco) nc (CCoArrL r) = case rcoEndsOk sig g rco nc r of
    RCoEndsOk Refl Refl -> CoEndsOk Refl Refl
coEndsOk sig g (CoCoArrR rco) nc (CCoArrR r) = case rcoEndsOk sig g rco nc r of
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
rcoEndsOk sig g (RCoCon _ rargs) nc (RCCon _ _ drs) = case rcoEndsArgsOk sig g rargs nc drs of
    RCoEndsArgsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoDom r) nc (RCDom d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoCod r) nc (RCCod d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoInst r _) nc (RCInst d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoPiDom r) nc (RCPiDom d) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoInstR r _) nc (RCInstR d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoCoInst r _) nc (RCCoInst d _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> RCoEndsOk Refl Refl
rcoEndsOk sig g (RCoField j _ xs kos es r) nc (RCField d ld lc lf _ _) = case rcoEndsOk sig g r nc d of
    RCoEndsOk Refl Refl -> case lookupNthMay ld of
        Refl -> case lookupNthMay lc of
            Refl -> case lookupNthMay lf of
                Refl -> case envTysOfLookup sig j xs es ld lc of
                    Refl -> case envTysRROfLookup sig j r xs kos es ld lc of
                        Refl -> RCoEndsOk Refl Refl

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

-- | The kind of an argument of a datatype type.
kargsAt :: KArgs sig g ts ks -> Lookup ks p k -> HasKind sig g (nthTy ts p) k
kargsAt (KArgsCons kt _) Here = kt
kargsAt (KArgsCons _ ka) (There l) = kargsAt ka l
kargsAt KArgsNil l = case l of {}

-- | Shifting a list of types commutes with indexing ('nthTy').
nthShiftTy :: foreach (c :: Nat) (ts :: List Ty) (p :: Nat) -> nthTy (shiftTys c ts) p :~: shiftTy c (nthTy ts p)
nthShiftTy _ [] _ = Refl
nthShiftTy _ (_ : _) Zero = Refl
nthShiftTy c (_ : ts) (Succ p) = nthShiftTy c ts p

{- | Parameter environment extended under binders of a higher-order slot type
('TAll', 'TPi', 'TCoArr'). See 'paramsKind'.
-}
type ParamMap :: Sig -> List Entry -> List Ty -> List Entry -> Type
data ParamMap sig g ts ps where
    PMBase :: KArgs sig g ts (entryKinds ps) -> ParamMap sig g ts ps
    PMAll ::
        Is ts ->
        ParamMap sig g ts ps ->
        ParamMap sig (EType k : g) (TVar Zero : shiftTys Zero ts) (EType k : ps)
    PMPi ::
        Is ts ->
        ParamMap sig g ts ps ->
        ParamMap sig (ERet (substParams ts a) : g) (TVar Zero : shiftTys Zero ts) (ERet a : ps)
    PMCoArr ::
        Is ts ->
        ParamMap sig g ts ps ->
        ParamMap sig (ECoer u1 u2 : g) (TVar Zero : shiftTys Zero ts) (ECoer t1 t2 : ps)

-- | Drop the head binder from a variable kinding derivation at @Succ y@.
tailVarKind :: foreach (ps :: List Entry) -> HasKind sig (en : ps) (TVar (Succ y)) k -> HasKind sig ps (TVar y) k
tailVarKind ps (KVarT (EThere l)) = case entryAt ps l of
    Is (EType _) -> KVarT l
tailVarKind ps (KVarTR (EThere l)) = case entryAt ps l of
    Is (ETypeR _) -> KVarTR l
tailVarKind ps (KVarR (EThere l) idx) = case entryAt ps l of
    Is (ERet (TCon _ [])) -> KVarR l idx
tailVarKind ps (KVarO (EThere l) idx) = case entryAt ps l of
    Is (ETerm (TCon _ [])) -> KVarO l idx

-- | Variable case of 'paramsKindMap'.
pmVar ::
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (x :: Nat) ->
    ParamMap sig g ts ps ->
    HasKind sig ps (TVar x) k ->
    HasKind sig g (nthTy ts x) k
pmVar sig ps g x pm hk = case pm of
    PMBase ka -> case hk of
        KVarT l -> kargsAt ka (entryKindAt ps l)
        KVarTR l -> kargsAt ka (entryKindAt ps l)
        KVarR l _ -> kargsAt ka (entryKindAt ps l)
        KVarO l _ -> kargsAt ka (entryKindAt ps l)
    PMAll (Is ts) pm' -> case ps of
        EType _ : ps' -> case g of
            _ : g' -> case x of
                Zero -> case hk of
                    KVarT EHere -> KVarT EHere
                    KVarTR l -> case l of {}
                    KVarR l _ -> case l of {}
                    KVarO l _ -> case l of {}
                Succ y -> case nthShiftTy Zero ts y of
                    Refl -> kindWk sig Zero g' (nthTy ts y) InsZ (pmVar sig ps' g' y pm' (tailVarKind ps' hk))
    PMPi (Is ts) pm' -> case ps of
        ERet a : ps' -> case g of
            _ : g' -> case x of
                Zero -> case hk of
                    KVarT l -> case l of {}
                    KVarTR l -> case l of {}
                    KVarR EHere idx -> case a of
                        TCon _ [] -> KVarR EHere idx
                    KVarO l _ -> case l of {}
                Succ y -> case nthShiftTy Zero ts y of
                    Refl -> kindWk sig Zero g' (nthTy ts y) InsZ (pmVar sig ps' g' y pm' (tailVarKind ps' hk))
    PMCoArr (Is ts) pm' -> case ps of
        ECoer _ _ : ps' -> case g of
            _ : g' -> case x of
                Zero -> case hk of
                    KVarT l -> case l of {}
                    KVarTR l -> case l of {}
                    KVarR l _ -> case l of {}
                    KVarO l _ -> case l of {}
                Succ y -> case nthShiftTy Zero ts y of
                    Refl -> kindWk sig Zero g' (nthTy ts y) InsZ (pmVar sig ps' g' y pm' (tailVarKind ps' hk))

-- | Parameter instantiation preserves kinding on any 'TTm'-free type ('NoTmTy').
paramsKindMap ::
    forall k.
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (ts :: List Ty) (f :: Ty) ->
    ParamMap sig g ts ps ->
    NoTmTy f ->
    HasKind sig ps f k ->
    HasKind sig g (substParams ts f) k
paramsKindMap sig ps g _ (TVar x) pm NoTmVar hk = pmVar sig ps g x pm hk
paramsKindMap sig ps g ts (TArr a b) pm (NoTmArr na nb) (KArr ka kb) =
    KArr (paramsKindMap sig ps g ts a pm na ka) (paramsKindMap sig ps g ts b pm nb kb)
paramsKindMap sig ps g ts (TAll k0 b) pm (NoTmAll nb) (KAll wk kb) =
    KAll wk (paramsKindMap sig (EType k0 : ps) (EType k0 : g) (TVar Zero : shiftTys Zero ts) b (PMAll (Is ts) pm) nb kb)
paramsKindMap sig ps g ts (TPi a b) pm (NoTmPi na nb) (KPi ka kb) =
    KPi
        (paramsKindMap sig ps g ts a pm na ka)
        (paramsKindMap sig (ERet a : ps) (ERet (substParams ts a) : g) (TVar Zero : shiftTys Zero ts) b (PMPi (Is ts) pm) nb kb)
paramsKindMap sig ps g ts (TCoArr t1 t2 b) pm (NoTmCoArr n1 n2 nb) (KCoArr k1 k2 kb) =
    KCoArr
        (paramsKindMap sig ps g ts t1 pm n1 k1)
        (paramsKindMap sig ps g ts t2 pm n2 k2)
        (paramsKindMap sig (ECoer t1 t2 : ps) (ECoer (substParams ts t1) (substParams ts t2) : g) (TVar Zero : shiftTys Zero ts) b (PMCoArr (Is ts) pm) nb kb)
paramsKindMap sig ps g ts (TCon _ us) pm (NoTmCon nus) (KCon l ka) = KCon l (paramsKArgs sig ps g ts us pm nus ka)
paramsKindMap sig ps g ts (TCon _ us) pm (NoTmCon nus) (KNew l ka) = KNew l (paramsKArgs sig ps g ts us pm nus ka)
paramsKindMap sig ps g ts (TPro _ _ us) pm (NoTmPro nus) (KPro idx l lc fo kf) = KPro idx l lc fo (paramsKFields sig ps g ts us pm nus kf)

-- | 'paramsKindMap' on the arguments of a datatype.
paramsKArgs ::
    forall ks'.
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (ts :: List Ty) (us :: List Ty) ->
    ParamMap sig g ts ps ->
    NoTmTys us ->
    KArgs sig ps us ks' ->
    KArgs sig g (substParamsList ts us) ks'
paramsKArgs _ _ _ _ [] _ NoTmNil KArgsNil = KArgsNil
paramsKArgs sig ps g ts (u : us) pm (NoTmCons nu nus) (KArgsCons k ka') =
    KArgsCons (paramsKindMap sig ps g ts u pm nu k) (paramsKArgs sig ps g ts us pm nus ka')

-- | 'paramsKindMap' on the index terms of a promoted constructor.
paramsKFields ::
    forall fs.
    foreach (sig :: Sig) (ps :: List Entry) (g :: List Entry) (ts :: List Ty) (us :: List Ty) ->
    ParamMap sig g ts ps ->
    NoTmTys us ->
    KFields sig ps us fs ->
    KFields sig g (substParamsList ts us) fs
paramsKFields _ _ _ _ [] _ NoTmNil KFieldsNil = KFieldsNil
paramsKFields sig ps g ts (u : us) pm (NoTmCons nu nus) (KFieldsCons k kf) =
    KFieldsCons (paramsKindMap sig ps g ts u pm nu k) (paramsKFields sig ps g ts us pm nus kf)

{- | A 'TTm'-free slot type at well-kinded arguments is well kinded. See
Note [Preservation of the push].
-}
paramsKind ::
    forall k.
    foreach (sig :: Sig) (ps :: List Entry) (ts :: List Ty) (f :: Ty) ->
    KArgs sig [] ts (entryKinds ps) ->
    NoTmTy f ->
    HasKind sig ps f k ->
    HasKind sig [] (substParams ts f) k
paramsKind sig ps ts f ka nt hk = paramsKindMap sig ps [] ts f (PMBase ka) nt hk

-- | @Drop k xs ys@: @ys@ is @xs@ without its first @k@ elements.
type Drop :: Nat -> List Ty -> List Ty -> Type
data Drop k xs ys where
    DZ :: Drop Zero xs xs
    DS :: Drop k xs ys -> Drop (Succ k) (x : xs) ys

-- | The first element after a 'Drop' is at its position.
dropLookup :: Drop k xs (y : ys) -> Lookup xs k y
dropLookup DZ = Here
dropLookup (DS d) = There (dropLookup d)

-- | Drop one more element.
dropNext :: Drop k xs (y : ys) -> Drop (Succ k) xs ys
dropNext DZ = DS DZ
dropNext (DS d) = DS (dropNext d)

-- | Witness that a context and a parameter-substitution list have the same length.
type SameLen :: List Entry -> List Ty -> Type
data SameLen ps env where
    SLNil :: SameLen [] []
    SLCons :: SameLen ps env -> SameLen (en : ps) (t : env)

-- | 'KArgs' against @entryKinds ps@ implies 'SameLen'.
kargsSameLen :: foreach (ps :: List Entry) -> KArgs sig g env (entryKinds ps) -> SameLen ps env
kargsSameLen [] KArgsNil = SLNil
kargsSameLen (_ : ps) (KArgsCons _ ka) = SLCons (kargsSameLen ps ka)

-- | Shifting preserves 'SameLen'.
sameLenShift :: foreach (c :: Nat) (env :: List Ty) -> SameLen ps env -> SameLen ps (shiftTys c env)
sameLenShift _ [] SLNil = SLNil
sameLenShift c (_ : env) (SLCons sl) = SLCons (sameLenShift c env sl)

-- | The element at a position bound in @ps@ does not change under an append.
nthAppendSameLen ::
    foreach (env :: List Ty) (rest :: List Ty) ->
    SameLen ps env ->
    LookupEntry ps x en ->
    nthTy env x :~: nthTy (appendTys env rest) x
nthAppendSameLen (_ : _) _ (SLCons _) EHere = Refl
nthAppendSameLen (_ : env) rest (SLCons sl) (EThere l) = nthAppendSameLen env rest sl l

-- | 'substParamsAppend' generalized to 'SameLen' so it descends under binders.
substParamsAppendSL ::
    foreach (ps :: List Entry) (env :: List Ty) (rest :: List Ty) (f :: Ty) ->
    SameLen ps env ->
    NoTmTy f ->
    HasKind sig ps f k ->
    substParams env f :~: substParams (appendTys env rest) f
substParamsAppendSL _ env rest (TVar _) sl NoTmVar (KVarT l) = nthAppendSameLen env rest sl l
substParamsAppendSL _ env rest (TVar _) sl NoTmVar (KVarTR l) = nthAppendSameLen env rest sl l
substParamsAppendSL _ env rest (TVar _) sl NoTmVar (KVarR l _) = nthAppendSameLen env rest sl l
substParamsAppendSL _ env rest (TVar _) sl NoTmVar (KVarO l _) = nthAppendSameLen env rest sl l
substParamsAppendSL ps env rest (TArr a b) sl (NoTmArr na nb) (KArr ka kb) =
    case substParamsAppendSL ps env rest a sl na ka of
        Refl -> case substParamsAppendSL ps env rest b sl nb kb of
            Refl -> Refl
substParamsAppendSL ps env rest (TAll k0 b) sl (NoTmAll nb) (KAll _ kb) =
    case shiftAppendTys Zero env rest of
        Refl ->
            case substParamsAppendSL (EType k0 : ps) (TVar Zero : shiftTys Zero env) (shiftTys Zero rest) b (SLCons (sameLenShift Zero env sl)) nb kb of
                Refl -> Refl
substParamsAppendSL ps env rest (TPi a b) sl (NoTmPi na nb) (KPi ka kb) =
    case substParamsAppendSL ps env rest a sl na ka of
        Refl -> case shiftAppendTys Zero env rest of
            Refl ->
                case substParamsAppendSL (ERet a : ps) (TVar Zero : shiftTys Zero env) (shiftTys Zero rest) b (SLCons (sameLenShift Zero env sl)) nb kb of
                    Refl -> Refl
substParamsAppendSL ps env rest (TCoArr t1 t2 b) sl (NoTmCoArr n1 n2 nb) (KCoArr k1 k2 kb) =
    case substParamsAppendSL ps env rest t1 sl n1 k1 of
        Refl -> case substParamsAppendSL ps env rest t2 sl n2 k2 of
            Refl -> case shiftAppendTys Zero env rest of
                Refl ->
                    case substParamsAppendSL (ECoer t1 t2 : ps) (TVar Zero : shiftTys Zero env) (shiftTys Zero rest) b (SLCons (sameLenShift Zero env sl)) nb kb of
                        Refl -> Refl
substParamsAppendSL ps env rest (TCon _ us) sl (NoTmCon nus) (KCon _ ka') =
    case substParamsListAppend ps env rest us sl nus ka' of
        Refl -> Refl
substParamsAppendSL ps env rest (TCon _ us) sl (NoTmCon nus) (KNew _ ka') =
    case substParamsListAppend ps env rest us sl nus ka' of
        Refl -> Refl
substParamsAppendSL ps env rest (TPro _ _ us) sl (NoTmPro nus) (KPro _ _ _ _ kf) =
    case substParamsFieldsAppend ps env rest us sl nus kf of
        Refl -> Refl

{- | A 'TTm'-free slot type does not change when the environment grows at
the end: it mentions only the parameters, the existential slots and the
retained fields before it. See Note [Preservation of the push].
-}
substParamsAppend ::
    foreach (ps :: List Entry) (env :: List Ty) (rest :: List Ty) (f :: Ty) ->
    KArgs sig g env (entryKinds ps) ->
    NoTmTy f ->
    HasKind sig ps f k ->
    substParams env f :~: substParams (appendTys env rest) f
substParamsAppend ps env rest f ka nt hk = substParamsAppendSL ps env rest f (kargsSameLen ps ka) nt hk

-- | 'substParamsAppendSL' on the arguments of a datatype.
substParamsListAppend ::
    foreach (ps :: List Entry) (env :: List Ty) (rest :: List Ty) (us :: List Ty) ->
    SameLen ps env ->
    NoTmTys us ->
    KArgs sig ps us ks' ->
    substParamsList env us :~: substParamsList (appendTys env rest) us
substParamsListAppend _ _ _ [] _ NoTmNil KArgsNil = Refl
substParamsListAppend ps env rest (u : us) sl (NoTmCons nu nus) (KArgsCons k ka') =
    case substParamsAppendSL ps env rest u sl nu k of
        Refl -> case substParamsListAppend ps env rest us sl nus ka' of
            Refl -> Refl

-- | 'substParamsAppendSL' on the index terms of a promoted constructor.
substParamsFieldsAppend ::
    foreach (ps :: List Entry) (env :: List Ty) (rest :: List Ty) (us :: List Ty) ->
    SameLen ps env ->
    NoTmTys us ->
    KFields sig ps us fs ->
    substParamsList env us :~: substParamsList (appendTys env rest) us
substParamsFieldsAppend _ _ _ [] _ NoTmNil KFieldsNil = Refl
substParamsFieldsAppend ps env rest (u : us) sl (NoTmCons nu nus) (KFieldsCons k kf) =
    case substParamsAppendSL ps env rest u sl nu k of
        Refl -> case substParamsFieldsAppend ps env rest us sl nus kf of
            Refl -> Refl

-- | The arguments at kinds with one more kind at the end.
kargsSnocAppend ::
    foreach (ts :: List Ty) ->
    KArgs sig g ts ks ->
    foreach (t :: Ty) (k :: Kind) ->
    HasKind sig g t k ->
    KArgs sig g (snocTy ts t) (appendKinds ks [k])
kargsSnocAppend [] KArgsNil _ _ kt = KArgsCons kt KArgsNil
kargsSnocAppend (_ : ts) (KArgsCons ku ka) t k kt = KArgsCons ku (kargsSnocAppend ts ka t k kt)

{- | The pushed arguments of a constructor. See Note [Preservation of the
push]. The environments @env@ and @env2@ hold the types of the parameters,
of the existential slots and of the retained fields before the current
slot, at the old and at the new arguments. A slot type is first order in
them, so 'substParamsAppend' and 'envTysFromAppend' take its
instantiations to the full arguments of 'CField'. The full construction
@okAll@ goes to each 'CField'.
-}
pushSlotsOk ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (co :: Co) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll ts ->
    CoHas sig [] co (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    Drop k (slotsTys allSlots) (slotsTys slots) ->
    envTysFrom env slots xs es :~: envTysFrom ts allSlots xsAll esAll ->
    envTysFrom env2 slots xs (pushEs slots j co xsAll k kos es kosAll esAll) :~: envTysFrom ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) ->
    KArgs sig [] env (entryKinds ps) ->
    KArgs sig [] env2 (entryKinds ps) ->
    WfSlots sig ps slots ->
    SlotsOk sig [] slots xs kos es env ->
    SlotsOk sig [] slots xs (pushKos slots j co xsAll k kos es kosAll esAll) (pushEs slots j co xsAll k kos es kosAll esAll) env2
pushSlotsOk _ _ [] _ _ _ [] [] [] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOk sig allSlots (SEx k0 : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 (WfSlotsEx _ wf) (SlotsEx kx rest) =
    case entryKindsSnoc ps (EType k0) of
        Refl ->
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
                    (snocTy env x)
                    (snocTy env2 x)
                    (snocEntry ps (EType k0))
                    k
                    ts
                    ts2
                    co
                    j
                    okAll
                    dco
                    ld
                    lc
                    dr
                    eq
                    eq2
                    (kargsSnocAppend env ka x k0 kx)
                    (kargsSnocAppend env2 ka2 x k0 kx)
                    wf
                    rest
                )
pushSlotsOk sig allSlots (SEq (MkEqn l rt) : slots) xsAll kosAll esAll xs (ko : kos) es env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 (WfSlotsEq kl kr fol for wf) (SlotsEq dk rest) =
    case substParamsAppend ps env (envTys slots xs es) l ka fol kl of
        Refl -> case substParamsAppend ps env (envTys slots xs es) rt ka for kr of
            Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEs slots j co xsAll (Succ (Succ k)) kos es kosAll esAll)) l ka2 fol kl of
                Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEs slots j co xsAll (Succ (Succ k)) kos es kosAll esAll)) rt ka2 for kr of
                    Refl -> case envTysFromAppend env (SEq (MkEqn l rt) : slots) xs es of
                        Refl -> case envTysFromAppend env2 (SEq (MkEqn l rt) : slots) xs (pushEs (SEq (MkEqn l rt) : slots) j co xsAll k (ko : kos) es kosAll esAll) of
                            Refl -> case eq of
                                Refl -> case eq2 of
                                    Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                        Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) of
                                            Refl -> case pushEsOrdSlotOrder allSlots j co xsAll Zero kosAll esAll kosAll esAll of
                                                Refl ->
                                                    SlotsEq
                                                        ( CTrans
                                                            (CSym (CField dco ld lc (dropLookup dr) fol okAll))
                                                            (CTrans dk (CField dco ld lc (dropLookup (dropNext dr)) for okAll))
                                                        )
                                                        (pushSlotsOk sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 co j okAll dco ld lc (dropNext (dropNext dr)) eq eq2 ka ka2 wf rest)
pushSlotsOk sig allSlots (SField f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 (WfSlotsField kf fo wf) (SlotsField de rest) =
    case substParamsAppend ps env (envTys slots xs es) f ka fo kf of
        Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEs slots j co xsAll (Succ k) kos es kosAll esAll)) f ka2 fo kf of
            Refl -> case envTysFromAppend env (SField f : slots) xs (e : es) of
                Refl -> case envTysFromAppend env2 (SField f : slots) xs (pushEs (SField f : slots) j co xsAll k kos (e : es) kosAll esAll) of
                    Refl -> case eq of
                        Refl -> case eq2 of
                            Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) of
                                    Refl -> case pushEsOrdSlotOrder allSlots j co xsAll Zero kosAll esAll kosAll esAll of
                                        Refl ->
                                            SlotsField
                                                (TyCast de (CField dco ld lc (dropLookup dr) fo okAll) (paramsKind sig ps env2 f ka2 fo kf))
                                                (pushSlotsOk sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 co j okAll dco ld lc (dropNext dr) eq eq2 ka ka2 wf rest)
pushSlotsOk sig allSlots (SRField f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 co j okAll dco ld lc dr eq eq2 ka ka2 (WfSlotsFieldR idx kf wf) (SlotsFieldR de rest) =
    case substParamsAppend ps env (envTys slots xs es) f ka (NoTmCon NoTmNil) kf of
        Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEs slots j co xsAll (Succ k) kos es kosAll esAll)) f ka2 (NoTmCon NoTmNil) kf of
            Refl -> case envTysFromAppend env (SRField f : slots) xs (e : es) of
                Refl -> case envTysFromAppend env2 (SRField f : slots) xs (pushEs (SRField f : slots) j co xsAll k kos (e : es) kosAll esAll) of
                    Refl -> case eq of
                        Refl -> case eq2 of
                            Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEs allSlots j co xsAll Zero kosAll esAll kosAll esAll) of
                                    Refl -> case pushEsOrdSlotOrder allSlots j co xsAll Zero kosAll esAll kosAll esAll of
                                        Refl -> case entryKindsSnoc ps (ERet f) of
                                            Refl ->
                                                SlotsFieldR
                                                    (TyCast de (CField dco ld lc (dropLookup dr) (NoTmCon NoTmNil) okAll) (paramsKind sig ps env2 f ka2 (NoTmCon NoTmNil) kf))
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
                                                        (snocTy env (reflect e))
                                                        (snocTy env2 (reflect (ECast e (CoField j k xsAll kosAll esAll co))))
                                                        (snocEntry ps (ERet f))
                                                        (Succ k)
                                                        ts
                                                        ts2
                                                        co
                                                        j
                                                        okAll
                                                        dco
                                                        ld
                                                        lc
                                                        (dropNext dr)
                                                        eq
                                                        eq2
                                                        (kargsSnocAppend env ka (reflect e) (entryKind (ERet f)) (reflectKind sig [] e de idx))
                                                        (kargsSnocAppend env2 ka2 (reflect (ECast e (CoField j k xsAll kosAll esAll co))) (entryKind (ERet f)) (reflectKind sig [] (ECast e (CoField j k xsAll kosAll esAll co)) (TyCast de (CField dco ld lc (dropLookup dr) (NoTmCon NoTmNil) okAll) (paramsKind sig ps env2 f ka2 (NoTmCon NoTmNil) kf)) idx))
                                                        wf
                                                        rest
                                                    )

-- | @SlotDrop k allSlots slots@: @slots@ is a suffix of @allSlots@ starting at slot-type index @k@.
type SlotDrop :: Nat -> List Slot -> List Slot -> Type
data SlotDrop k allSlots slots where
    SDZ :: SlotDrop Zero slots slots
    SDEx :: SlotDrop k allSlots slots -> SlotDrop k (SEx kd : allSlots) slots
    SDEq :: SlotDrop k allSlots slots -> SlotDrop (Succ (Succ k)) (SEq (MkEqn l r) : allSlots) slots
    SDField :: SlotDrop k allSlots slots -> SlotDrop (Succ k) (SField f : allSlots) slots
    SDFieldR :: SlotDrop k allSlots slots -> SlotDrop (Succ k) (SRField f : allSlots) slots

-- | Advance 'SlotDrop' past an existential slot.
sdStepEx :: SlotDrop k allSlots (SEx kd : slots) -> SlotDrop k allSlots slots
sdStepEx SDZ = SDEx SDZ
sdStepEx (SDEx d) = SDEx (sdStepEx d)
sdStepEx (SDEq d) = SDEq (sdStepEx d)
sdStepEx (SDField d) = SDField (sdStepEx d)
sdStepEx (SDFieldR d) = SDFieldR (sdStepEx d)

-- | Advance 'SlotDrop' past an equation slot.
sdStepEq :: SlotDrop k allSlots (SEq (MkEqn l r) : slots) -> SlotDrop (Succ (Succ k)) allSlots slots
sdStepEq SDZ = SDEq SDZ
sdStepEq (SDEx d) = SDEx (sdStepEq d)
sdStepEq (SDEq d) = SDEq (sdStepEq d)
sdStepEq (SDField d) = SDField (sdStepEq d)
sdStepEq (SDFieldR d) = SDFieldR (sdStepEq d)

-- | Advance 'SlotDrop' past a field slot.
sdStepField :: SlotDrop k allSlots (SField f : slots) -> SlotDrop (Succ k) allSlots slots
sdStepField SDZ = SDField SDZ
sdStepField (SDEx d) = SDEx (sdStepField d)
sdStepField (SDEq d) = SDEq (sdStepField d)
sdStepField (SDField d) = SDField (sdStepField d)
sdStepField (SDFieldR d) = SDFieldR (sdStepField d)

-- | Advance 'SlotDrop' past a retained field slot.
sdStepFieldR :: SlotDrop k allSlots (SRField f : slots) -> SlotDrop (Succ k) allSlots slots
sdStepFieldR SDZ = SDFieldR SDZ
sdStepFieldR (SDEx d) = SDEx (sdStepFieldR d)
sdStepFieldR (SDEq d) = SDEq (sdStepFieldR d)
sdStepFieldR (SDField d) = SDField (sdStepFieldR d)
sdStepFieldR (SDFieldR d) = SDFieldR (sdStepFieldR d)

-- | Left equation side witness from 'SlotDrop'.
sdEqL :: SlotDrop k allSlots (SEq (MkEqn l r) : slots) -> EqSlotAt allSlots k l
sdEqL SDZ = EqSlotL
sdEqL (SDEx d) = EqSlotSkipEx (sdEqL d)
sdEqL (SDEq d) = EqSlotSkipEq (sdEqL d)
sdEqL (SDField d) = EqSlotSkipField (sdEqL d)
sdEqL (SDFieldR d) = EqSlotSkipFieldR (sdEqL d)

-- | Right equation side witness from 'SlotDrop'.
sdEqR :: SlotDrop k allSlots (SEq (MkEqn l r) : slots) -> EqSlotAt allSlots (Succ k) r
sdEqR SDZ = EqSlotR
sdEqR (SDEx d) = EqSlotSkipEx (sdEqR d)
sdEqR (SDEq d) = EqSlotSkipEq (sdEqR d)
sdEqR (SDField d) = EqSlotSkipField (sdEqR d)
sdEqR (SDFieldR d) = EqSlotSkipFieldR (sdEqR d)

-- | Convert 'SlotDrop' to a 'Drop' on 'slotsTys'.
sdToDrop :: SlotDrop k allSlots slots -> Drop k (slotsTys allSlots) (slotsTys slots)
sdToDrop SDZ = DZ
sdToDrop (SDEx d) = sdToDrop d
sdToDrop (SDEq d) = DS (DS (sdToDrop d))
sdToDrop (SDField d) = DS (sdToDrop d)
sdToDrop (SDFieldR d) = DS (sdToDrop d)

-- | The representationally pushed arguments of a constructor.
pushSlotsOkR ::
    forall d ks cs.
    foreach (sig :: Sig) (allSlots :: List Slot) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List Co) (esAll :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (env :: List Ty) (env2 :: List Ty) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (rco :: RCo) (j :: Nat) ->
    SlotsOk sig [] allSlots xsAll kosAll esAll ts ->
    RCoHas sig [] rco (TCon d ts) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon allSlots) ->
    SlotDrop k allSlots slots ->
    envTysFrom env slots xs es :~: envTysFrom ts allSlots xsAll esAll ->
    envTysFrom env2 slots xs (pushEsR slots j rco xsAll k kos es kosAll esAll) :~: envTysFrom ts2 allSlots xsAll (pushEsR allSlots j rco xsAll Zero kosAll esAll kosAll esAll) ->
    KArgs sig [] env (entryKinds ps) ->
    KArgs sig [] env2 (entryKinds ps) ->
    WfSlots sig ps slots ->
    SlotsOk sig [] slots xs kos es env ->
    SlotsOk sig [] slots xs (pushKosR slots j rco xsAll k kos es kosAll esAll) (pushEsR slots j rco xsAll k kos es kosAll esAll) env2
pushSlotsOkR _ _ [] _ _ _ [] [] [] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOkR sig allSlots (SEx k0 : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco ld lc sdr eq eq2 ka ka2 (WfSlotsEx _ wf) (SlotsEx kx rest) =
    case entryKindsSnoc ps (EType k0) of
        Refl ->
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
                    (snocTy env x)
                    (snocTy env2 x)
                    (snocEntry ps (EType k0))
                    k
                    ts
                    ts2
                    rco
                    j
                    okAll
                    drco
                    ld
                    lc
                    (sdStepEx sdr)
                    eq
                    eq2
                    (kargsSnocAppend env ka x k0 kx)
                    (kargsSnocAppend env2 ka2 x k0 kx)
                    wf
                    rest
                )
pushSlotsOkR sig allSlots (SEq (MkEqn l rt) : slots) xsAll kosAll esAll xs (ko : kos) es env env2 ps k ts ts2 rco j okAll drco ld lc sdr eq eq2 ka ka2 (WfSlotsEq kl kr fol for wf) (SlotsEq dk rest) =
    case substParamsAppend ps env (envTys slots xs es) l ka fol kl of
        Refl -> case substParamsAppend ps env (envTys slots xs es) rt ka for kr of
            Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEsR slots j rco xsAll (Succ (Succ k)) kos es kosAll esAll)) l ka2 fol kl of
                Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEsR slots j rco xsAll (Succ (Succ k)) kos es kosAll esAll)) rt ka2 for kr of
                    Refl -> case envTysFromAppend env (SEq (MkEqn l rt) : slots) xs es of
                        Refl -> case envTysFromAppend env2 (SEq (MkEqn l rt) : slots) xs (pushEsR (SEq (MkEqn l rt) : slots) j rco xsAll k (ko : kos) es kosAll esAll) of
                            Refl -> case eq of
                                Refl -> case eq2 of
                                    Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                        Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEsR allSlots j rco xsAll Zero kosAll esAll kosAll esAll) of
                                            Refl -> case pushEsOrdRSlotOrder allSlots j rco xsAll Zero kosAll esAll kosAll esAll of
                                                Refl ->
                                                    SlotsEq
                                                        ( CTrans
                                                            (CSym (CFieldR drco ld lc (sdEqL sdr) fol okAll))
                                                            (CTrans dk (CFieldR drco ld lc (sdEqR sdr) for okAll))
                                                        )
                                                        (pushSlotsOkR sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco ld lc (sdStepEq sdr) eq eq2 ka ka2 wf rest)
pushSlotsOkR sig allSlots (SField f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 rco j okAll drco ld lc sdr eq eq2 ka ka2 (WfSlotsField kf fo wf) (SlotsField de rest) =
    case substParamsAppend ps env (envTys slots xs es) f ka fo kf of
        Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEsR slots j rco xsAll (Succ k) kos es kosAll esAll)) f ka2 fo kf of
            Refl -> case envTysFromAppend env (SField f : slots) xs (e : es) of
                Refl -> case envTysFromAppend env2 (SField f : slots) xs (pushEsR (SField f : slots) j rco xsAll k kos (e : es) kosAll esAll) of
                    Refl -> case eq of
                        Refl -> case eq2 of
                            Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEsR allSlots j rco xsAll Zero kosAll esAll kosAll esAll) of
                                    Refl -> case pushEsOrdRSlotOrder allSlots j rco xsAll Zero kosAll esAll kosAll esAll of
                                        Refl ->
                                            SlotsField
                                                (TyCastR de (RCField drco ld lc (dropLookup (sdToDrop sdr)) fo okAll) (paramsKind sig ps env2 f ka2 fo kf))
                                                (pushSlotsOkR sig allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 rco j okAll drco ld lc (sdStepField sdr) eq eq2 ka ka2 wf rest)
pushSlotsOkR sig allSlots (SRField f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 rco j okAll drco ld lc sdr eq eq2 ka ka2 (WfSlotsFieldR idx kf wf) (SlotsFieldR de rest) =
    case substParamsAppend ps env (envTys slots xs es) f ka (NoTmCon NoTmNil) kf of
        Refl -> case substParamsAppend ps env2 (envTys slots xs (pushEsR slots j rco xsAll (Succ k) kos es kosAll esAll)) f ka2 (NoTmCon NoTmNil) kf of
            Refl -> case envTysFromAppend env (SRField f : slots) xs (e : es) of
                Refl -> case envTysFromAppend env2 (SRField f : slots) xs (pushEsR (SRField f : slots) j rco xsAll k kos (e : es) kosAll esAll) of
                    Refl -> case eq of
                        Refl -> case eq2 of
                            Refl -> case envTysFromAppend ts allSlots xsAll esAll of
                                Refl -> case envTysFromAppend ts2 allSlots xsAll (pushEsR allSlots j rco xsAll Zero kosAll esAll kosAll esAll) of
                                    Refl -> case pushEsOrdRSlotOrder allSlots j rco xsAll Zero kosAll esAll kosAll esAll of
                                        Refl -> case entryKindsSnoc ps (ERet f) of
                                            Refl ->
                                                SlotsFieldR
                                                    (TyCastR de (RCField drco ld lc (dropLookup (sdToDrop sdr)) (NoTmCon NoTmNil) okAll) (paramsKind sig ps env2 f ka2 (NoTmCon NoTmNil) kf))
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
                                                        (snocTy env (reflect e))
                                                        (snocTy env2 (reflect (ECastR e (RCoField j k xsAll kosAll esAll rco))))
                                                        (snocEntry ps (ERet f))
                                                        (Succ k)
                                                        ts
                                                        ts2
                                                        rco
                                                        j
                                                        okAll
                                                        drco
                                                        ld
                                                        lc
                                                        (sdStepFieldR sdr)
                                                        eq
                                                        eq2
                                                        (kargsSnocAppend env ka (reflect e) (entryKind (ERet f)) (reflectKind sig [] e de idx))
                                                        (kargsSnocAppend env2 ka2 (reflect (ECastR e (RCoField j k xsAll kosAll esAll rco))) (entryKind (ERet f)) (reflectKind sig [] (ECastR e (RCoField j k xsAll kosAll esAll rco)) (TyCastR de (RCField drco ld lc (dropLookup (sdToDrop sdr)) (NoTmCon NoTmNil) okAll) (paramsKind sig ps env2 f ka2 (NoTmCon NoTmNil) kf)) idx))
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
plusZeroR Here = PlusZ
plusZeroR (There l) = PlusS (plusSuccR (plusZeroR l))

-- | The alternative of constructor @i@ of an ordinary match.
altAt ::
    AltsOk sig g alts cs ts r ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i alt ->
    HasType sig g alt (galtTy slots ts r)
altAt AltsNil lc _ = case lc of {}
altAt (AltsCons d _) Here Here = d
altAt (AltsCons _ ok) (There lc) (There la) = altAt ok lc la

-- | The alternative of a retained match, with the fields of its constructor.
type AltRHit :: Sig -> List Entry -> Expr -> Ty -> Nat -> Nat -> Ty -> List Slot -> Type
data AltRHit sig g alt i d j r slots where
    AltRHit :: FieldsOf slots fs -> HasType sig g alt (altTy fs i d j r []) -> AltRHit sig g alt i d j r slots

{- | The alternative at position @n@ of a retained match whose alternatives
start at constructor @j0@: it is the alternative of constructor @n + j0@.
-}
altRAt ::
    AltsROk sig g alts cs i d j0 r ->
    Lookup alts n alt ->
    Lookup cs n (MkCon slots) ->
    Plus n j0 j ->
    AltRHit sig g alt i d j r slots
altRAt AltsRNil la _ _ = case la of {}
altRAt (AltsRCons fo d _) Here Here PlusZ = AltRHit fo d
altRAt (AltsRCons _ _ ok) (There la) (There lc) (PlusS p) = altRAt ok la lc p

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
    case freshIndepTy @(termRepl e) @('Repl (TCon Zero []) (CoRefl (TCon Zero [])) (ETy (TCon Zero []))) fr of
        Refl -> tySubst sig Zero [ETerm a] [] (CoRefl (TCon Zero [])) e body (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
preserve _ _ (EApp (ELam _ _) _) (TyAppR df _) SBeta = case df of {}
preserve sig _ (EApp (ELamR a body) e) (TyAppR (TyLamR _ db) de) SBetaR =
    tySubst sig Zero [ERet a] [] (CoRefl (TCon Zero [])) e body (SZ (Is (ERet a)) (HitRet (Is e) de)) db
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
                    (kindSubst sig Zero [ERet a2] [] (CoRefl (TCon Zero [])) e b2 (SZ (Is (ERet a2)) (HitRet (Is e) de)) kb2)
preserve sig ws (EApp (ECastR (ELamR a body) rco) _) (TyApp (TyCastR (TyLamR _ db) drco _) _) SPushRAppR =
    case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case typeOfD sig [ERet a] body db of
            Is b1 -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case arrParts (Is u2) of
                    ArrParts a2 b2 -> rClosedArrNotPi sig rt (RCoSym rco) a2 b2 a b1 ws lr (RCSym drco)
preserve sig ws (EApp f _) (TyApp df de) (SAppL st) = TyApp (preserve sig ws f df st) de
preserve sig ws (EApp f _) (TyAppR df de) (SAppL st) = TyAppR (preserve sig ws f df st) de
preserve sig _ (ETApp (ETLam k body) t) (TyTApp (TyTLam _ db) kt) STBeta =
    tySubst sig Zero [EType k] [] (CoRefl (TCon Zero [])) (unreflect t) body (SZ (Is (EType k)) (HitType (Is t) kt)) db
preserve sig ws (ETApp (ECastR (ETLam k _) rco) t) (TyTApp (TyCastR (TyTLam wk db) drco (KAll _ kb2)) kt) SPushRTApp =
    case inferLeastRoles sig ws of
        HasLeastRoles rt lr -> case rClosedAllKind sig rt rco ws lr drco of
            Refl -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case allBody (Is u2) of
                    Is b2 ->
                        TyCastR
                            (TyTApp (TyTLam wk db) kt)
                            (RCInst drco kt)
                            (kindSubst sig Zero [EType k] [] (CoRefl (TCon Zero [])) (unreflect t) b2 (SZ (Is (EType k)) (HitType (Is t) kt)) kb2)
preserve sig ws (ETApp e _) (TyTApp de kt) (STAppL st) = TyTApp (preserve sig ws e de st) kt
preserve sig _ (ECoApp (ECoLam t1 t2 body) co) (TyCoApp (TyCoLam _ _ db) dco) SCoBeta =
    tySubst
        sig
        Zero
        [ECoer t1 t2]
        []
        co
        (ETy (TCon Zero []))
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
                    (kindSubst sig Zero [ECoer v1 v2] [] co (ETy (TCon Zero [])) b2 (SZ (Is (ECoer v1 v2)) (HitCoer (Is co) dco)) kb2)
preserve sig ws (ECoApp f _) (TyCoApp df dco) (SCoAppL st) = TyCoApp (preserve sig ws f df st) dco
preserve sig ws (ECast e _) (TyCast de dco kt) (SCastCong st) = TyCast (preserve sig ws e de st) dco kt
preserve _ _ (ECast _ _) (TyCast dv dco kt) (SCastLam _) = TyCastR dv (RCSub dco) kt
preserve _ _ (ECast (ECastR _ _) _) (TyCast (TyCastR dv drco _) dco kt) (SCastNomR _) =
    TyCastR dv (RCTrans drco (RCSub dco)) kt
preserve sig ws (ECast (ECon d j ts ord xs kos es) co) (TyCast (TyCon l lc ka0 slotsOk) dco kt) (SPush eq) =
    case closedCon sig ws co dco kt of
        JoinCon -> case coEnds sig [] co dco of
            Is2 _ u2 -> case conArgs (Is u2) of
                Is ts2 -> case coEndsOk sig [] co NCNil dco of
                    CoEndsOk _ Refl -> case eq of
                        Refl -> case kt of
                            KNew l' _ -> case lookupUnique l l' of {}
                            KCon l' ka2 -> case lookupUnique l l' of
                                Refl -> case kindsVal sig l of
                                    Is ks -> case conVal sig l lc of
                                        Is con -> case con of
                                            MkCon slots -> case pushKosOrdSlotOrder slots j co xs Zero kos es kos es of
                                                Refl -> case pushEsOrdSlotOrder slots j co xs Zero kos es kos es of
                                                    Refl -> case entryKindsParamCtx ks of
                                                        Refl -> case wfConAt (wfDeclAt ws l) lc of
                                                            WfCon wf ->
                                                                TyCon
                                                                    l
                                                                    lc
                                                                    ka2
                                                                    (pushSlotsOk sig slots slots xs kos es xs kos es ts ts2 (paramCtx ks) Zero ts ts2 co j slotsOk dco l lc DZ Refl Refl ka0 ka2 wf slotsOk)
preserve sig ws (ECastR e _) (TyCastR de drco kt) (SCastRCong st) = TyCastR (preserve sig ws e de st) drco kt
preserve _ _ (ECastR (ECastR _ _) _) (TyCastR (TyCastR dv dr1 _) dr2 kt) (SCastRTrans _) =
    TyCastR dv (RCTrans dr1 dr2) kt
preserve sig ws (ECastR (ECon d j ts ord xs kos es) rco) (TyCastR (TyCon l lc ka0 slotsOk) drco kt) (SPushRCon eq) =
    case rcoEndsOk sig [] rco NCNil drco of
        RCoEndsOk _ Refl -> case eq of
            Refl -> case rcoEnds sig [] rco drco of
                Is2 _ u2 -> case conArgs (Is u2) of
                    Is ts2 -> case kt of
                        KNew l' _ -> case lookupUnique l l' of {}
                        KCon l' ka2 -> case lookupUnique l l' of
                            Refl -> case kindsVal sig l of
                                Is ks -> case conVal sig l lc of
                                    Is con -> case con of
                                        MkCon slots -> case pushKosOrdRSlotOrder slots j rco xs Zero kos es kos es of
                                            Refl -> case pushEsOrdRSlotOrder slots j rco xs Zero kos es kos es of
                                                Refl -> case entryKindsParamCtx ks of
                                                    Refl -> case wfConAt (wfDeclAt ws l) lc of
                                                        WfCon wf ->
                                                            TyCon
                                                                l
                                                                lc
                                                                ka2
                                                                (pushSlotsOkR sig slots slots xs kos es xs kos es ts ts2 (paramCtx ks) Zero ts ts2 rco j slotsOk drco l lc SDZ Refl Refl ka0 ka2 wf slotsOk)
preserve sig _ (ECase (ECon d i ts ord xs kos es) r alts) (TyCase (TyCon l' lc _ slotsOk) l _ _ ok) (SCase la) =
    case lookupUnique l l' of
        Refl -> case lookupVal alts la of
            Is alt -> case conVal sig l lc of
                Is con -> case con of
                    MkCon slots -> case applyOrdSlotOrder slots alt xs kos es of
                        Refl -> applyGAlt alt slots xs kos es ts r (altAt ok lc la) slotsOk
preserve sig ws (ECase e _ _) (TyCase de l ka kr ok) (SCaseScrut st) =
    TyCase (preserve sig ws e de st) l ka kr ok
preserve sig _ (ECaseR i (ECon d j [] ord [] [] es) co r alts) (TyCaseR (TyCon l' lc KArgsNil slotsOk) _ dco idx l _ ok) (SCaseR la) =
    case lookupUnique l l' of
        Refl -> case conVal sig l lc of
            Is con -> case con of
                MkCon slots -> caseRPres sig i d j ord slots es co r alts slotsOk Refl dco idx l lc ok la
preserve sig ws (ECaseR _ e _ _ _) (TyCaseR de ki dco idx l kr ok) (SCaseRScrut st) =
    case stepReflect e st of
        Refl ->
            let de' = preserve sig ws e de st
             in TyCaseR de' ki (CTrans dco (CStep st de')) idx l kr ok
preserve sig _ (ELet a e b) (TyLet _ de db fr) SLet =
    case freshIndepTy @(termRepl e) @('Repl (TCon Zero []) (CoRefl (TCon Zero [])) (ETy (TCon Zero []))) fr of
        Refl -> tySubst sig Zero [ETerm a] [] (CoRefl (TCon Zero [])) e b (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
preserve sig _ (EFix a e) (TyFix ka de) SFix = case substShiftTy Zero (termRepl (EFix a e)) a of
    Refl ->
        tySubst
            sig
            Zero
            [ETerm a]
            []
            (CoRefl (TCon Zero []))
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
    forall cs alt.
    foreach (sig :: Sig) (i :: Ty) (d :: Nat) (j :: Nat) (ord :: List SlotTag) (slots :: List Slot) (es :: List Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    SlotsOk sig [] slots [] [] es [] ->
    ord :~: slotOrder slots ->
    CoHas sig [] co i (reflect (ECon d j [] ord [] [] es)) ->
    IdxDecl sig d ->
    Lookup sig d (MkDecl [] cs) ->
    Lookup cs j (MkCon slots) ->
    AltsROk sig [] alts cs i d Zero r ->
    Lookup alts j alt ->
    HasType sig [] (ECoApp (applyOrd ord alt [] [] es) co) r
caseRPres sig i d j _ slots es co r alts slotsOk Refl dco idx l lc ok la =
    case reflectFieldsOk slotsOk of
        Refl -> case lookupVal alts la of
            Is alt -> case idxConsOf idx l of
                IdxConsOf _ ic -> case idxFieldsOfAt ic lc of
                    IdxFieldsOf foI ifs -> case altRAt ok la lc (plusZeroR la) of
                        AltRHit fo dalt -> case fieldsOfUnique fo foI of
                            Refl -> case applyOrdSlotOrder slots alt [] [] es of
                                Refl -> case applySlotsFields slots alt es slotsOk of
                                    Refl -> case substShiftTy Zero (coerRepl co) r of
                                        Refl ->
                                            TyCoApp
                                                (applyAlt fo ifs alt i d j r [] es dalt slotsOk)
                                                dco
