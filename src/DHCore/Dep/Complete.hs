{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Completeness of the two-polarity parallel rewrite relations ('ParNom' and
'ParRep') for nominal and representational coercions (Eisenberg's thesis,
section 5.10.3, Lemma C.62), and head-consistency corollaries (section
5.10.4, Lemma C.72). See Note [Two-polarity parallel reduction] in
"DHCore.Dep.Par" and Note [Erased terms] in "DHCore.Dep.Erase".
-}
module DHCore.Dep.Complete (
    completeN (..),
    completeR (..),
    ClosedFunSpine (..),
    closedFunSpine (..),
    tConSpineAccCast (..),
    JoinCon (..),
    closedCon (..),
    closedConWith (..),
    absurdClosed (..),
    absurdClosedWith (..),
    proIndex (..),
    SameKindTag (..),
    rClosedAllSameKind (..),
    rClosedDataEq (..),
    rClosedDataNotArr (..),
    rClosedDataNotAll (..),
    rClosedDataNotPi (..),
    rClosedDataNotCoArr (..),
    rClosedArrNotAll (..),
    rClosedArrNotPi (..),
    rClosedArrNotCoArr (..),
    rClosedAllNotPi (..),
    rClosedAllNotCoArr (..),
    rClosedPiNotCoArr (..),
) where

import DHCore.Dep.Context (
    AllParts (..),
    ArrParts (..),
    CoArrParts (..),
    Is (..),
    Is2 (..),
    NoCoer (..),
    PiParts (..),
    ProParts (..),
    RolesDeclAt (..),
    RolesNewAt (..),
    allBody,
    allParts,
    applyTyArgsAppend,
    arrParts,
    coArrParts,
    coEnds,
    coEndsArgs,
    isConSpineVal,
    lookupVal,
    noCoerLookup,
    piParts,
    proArgs,
    rcoArgsEnds,
    rcoEnds,
    rolesDeclAt,
    rolesNewAt,
    slotVal,
    tConSpineConApp,
    tConSpineSound,
 )
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..), pushXsOrd (..), pushXsOrdR (..))
import DHCore.Dep.Erase
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.Par
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), ListLE (..), RoleLe (..), RolesLe, inferLeastRoles, roleTableLeLookup, rolesOfLookup)
import DHCore.Dep.Sig (Decl (..), Eqn (..), Role (..), RoleTable, Slot (..), instSlotAt (..), revRoles (..), rolesOf (..), slotOrder (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Extract the well-formedness proof of a newtype declaration from a well-formed signature.
wfNewAt :: WfDecls sig ds -> Lookup ds d (MkNewDecl ks rep) -> WfNew sig ks rep
wfNewAt WfDeclsNil l = case l of {}
wfNewAt (WfDeclsCons _ _ wd) (LThere l) = wfNewAt wd l
wfNewAt (WfDeclsNew wn _) LHere = wn
wfNewAt (WfDeclsNew _ wd) (LThere l) = wfNewAt wd l

-- | Extract 'JoinNom' from 'JoinRole' at 'RNom'.
unJRNom :: JoinRole sig rt RNom a b -> JoinNom a b
unJRNom (JRNom j) = j

-- | Extract 'JoinRep' from 'JoinRole' at 'RRep'.
unJRRep :: JoinRole sig rt RRep a b -> JoinRep sig rt a b
unJRRep (JRRep j) = j

-- | Extract a retained payload from a 'Just' equality.
justVal :: forall t. foreach (m :: Maybe Ty) -> m :~: Just t -> Is t
justVal Nothing eq = case eq of {}
justVal (Just x) Refl = Is x

-- | Role checking of one constructor from 'RoleCons'.
roleConAt :: RoleCons rt rs cs -> Lookup cs j (MkCon slots) -> RoleSlots rt rs slots
roleConAt RCNil l = case l of {}
roleConAt (RCCons rslots _) LHere = rslots
roleConAt (RCCons _ rest) (LThere l) = roleConAt rest l

-- | Every slot role demand in 'SlotAt' is retained as a value.
slotAtRole :: SlotAt slots k f r -> Is r
slotAtRole SAExKHere = Is RNom
slotAtRole SAExArrHere = Is RNom
slotAtRole (SAExTThere sa) = slotAtRole sa
slotAtRole (SAExKThere sa) = slotAtRole sa
slotAtRole (SAExArrThere sa) = slotAtRole sa
slotAtRole SAEqL = Is RNom
slotAtRole SAEqR = Is RNom
slotAtRole (SAEqThere sa) = slotAtRole sa
slotAtRole SAFieldHere = Is RRep
slotAtRole (SAFieldThere sa) = slotAtRole sa
slotAtRole SAFieldRHere = Is RRep
slotAtRole (SAFieldRThere sa) = slotAtRole sa

-- | Every slot role demand in 'SlotAt' is at least representational.
slotAtGeRep :: SlotAt slots k f r -> RoleGe r RRep
slotAtGeRep SAExKHere = RGNom
slotAtGeRep SAExArrHere = RGNom
slotAtGeRep (SAExTThere sa) = slotAtGeRep sa
slotAtGeRep (SAExKThere sa) = slotAtGeRep sa
slotAtGeRep (SAExArrThere sa) = slotAtGeRep sa
slotAtGeRep SAEqL = RGNom
slotAtGeRep SAEqR = RGNom
slotAtGeRep (SAEqThere sa) = slotAtGeRep sa
slotAtGeRep SAFieldHere = RGRep
slotAtGeRep (SAFieldThere sa) = slotAtGeRep sa
slotAtGeRep SAFieldRHere = RGRep
slotAtGeRep (SAFieldRThere sa) = slotAtGeRep sa

-- | 'KArgs' and 'RoleKinds' witness matching arity for 'sameLenU'.
kargsRoleKindsSameLen ::
    KArgs sig g ts ks env ->
    RoleKinds rt rs ks rsRev ->
    sameLenU rs (eraseTys ts) :~: True
kargsRoleKindsSameLen KArgsNil RKNil = Refl
kargsRoleKindsSameLen (KArgsCons _ rest) (RKCons _ rrest) = kargsRoleKindsSameLen rest rrest

-- | 'sameLenKinds' and 'RoleKinds' witness matching arity for 'sameLenU'.
sameLenKindsToU ::
    foreach (ks :: List Kind) (ts :: List Ty) ->
    RoleKinds rt rs ks rsRev ->
    sameLenKinds ks ts :~: True ->
    sameLenU rs (eraseTys ts) :~: True
sameLenKindsToU [] [] RKNil Refl = Refl
sameLenKindsToU (_ : ks) (_ : ts) (RKCons _ rrest) eq = sameLenKindsToU ks ts rrest eq
sameLenKindsToU [] (_ : _) RKNil eq = case eq of {}
sameLenKindsToU (_ : _) [] (RKCons _ _) eq = case eq of {}

-- | 'substParams' distributes over curried type application 'applyTyArgs'.
substParamsApplyTyArgs ::
    foreach (env :: List Ty) (f :: Ty) (ts :: List Ty) ->
    substParams env (applyTyArgs f ts) :~: applyTyArgs (substParams env f) (substParamsList env ts)
substParamsApplyTyArgs _ _ [] = Refl
substParamsApplyTyArgs env f (t : ts) = substParamsApplyTyArgs env (TApp f t) ts

-- | Position @p@ of two saturated role-checked environments joins at demand @req@.
joinRoleNth ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (env1 :: List Ty) (env2 :: List Ty) (p :: Nat) (req :: Role) ->
    sameLenU rs (eraseTys env1) :~: True ->
    JoinRoleArgs sig rt rs (eraseTys env1) (eraseTys env2) ->
    Lookup rs p r ->
    RoleGe r req ->
    JoinRole sig rt req (eraseTy (nthTy env1 p)) (eraseTy (nthTy env2 p))
joinRoleNth _ _ [] [] [] _ _ Refl JRANil l _ = case l of {}
joinRoleNth _ _ (_ : _) [] [] _ _ sl JRANil _ _ = case sl of {}
joinRoleNth sig rt (r0 : _) (t1 : _) (t2 : _) Zero req _ (JRACons jr _) LHere ge =
    joinRoleGe sig rt r0 req (eraseTy t1) (eraseTy t2) ge jr
joinRoleNth sig rt (_ : rs) (_ : env1) (_ : env2) (Succ p) req sl (JRACons _ ja) (LThere l) ge =
    joinRoleNth sig rt rs env1 env2 p req sl ja l ge
joinRoleNth _ _ (_ : _) [] (_ : _) _ _ _ ja _ _ = case ja of {}
joinRoleNth _ _ (_ : _) (_ : _) [] _ _ _ ja _ _ = case ja of {}
joinRoleNth _ _ [] (_ : _) _ _ _ _ ja _ _ = case ja of {}
joinRoleNth _ _ [] _ (_ : _) _ _ _ ja _ _ = case ja of {}

-- | Role-sound 'substParamsKind' over saturated role-joinable environments.
joinRoleSubstParamsKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (env1 :: List Ty) (env2 :: List Ty) (k :: Kind) ->
    sameLenU rs (eraseTys env1) :~: True ->
    JoinRoleArgs sig rt rs (eraseTys env1) (eraseTys env2) ->
    RoleKind rt rs k ->
    JoinNom (eraseKind (substParamsKind env1 k)) (eraseKind (substParamsKind env2 k))
joinRoleSubstParamsKind _ _ _ _ _ KType _ _ RKType = joinNomRefl
joinRoleSubstParamsKind sig rt rs env1 env2 (KTy a) sl ja (RKTy ra) =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
        (Succ Zero)
        [UNom (eraseTy (substParams env1 a))]
        [UNom (eraseTy (substParams env2 a))]
        (ACons2 (joinNomNom (unJRNom (joinRoleSubstParams sig rt rs env1 env2 a RNom sl ja ra))) ANil2)
joinRoleSubstParamsKind sig rt rs env1 env2 (KFun k1 k2) sl ja (RKFun rk1 rk2) = case eraseShiftTys Zero env1 of
    Refl -> case eraseShiftTys Zero env2 of
        Refl -> case sameLenUShift Zero rs (eraseTys env1) of
            Refl ->
                let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys env1) (eraseTys env2) ja)
                 in joinNomNode
                        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
                        (Succ (Succ Zero))
                        [eraseKind (substParamsKind env1 k1), UBind (eraseKind (substParamsKind (TVar Zero : shiftTys Zero env1) k2))]
                        [eraseKind (substParamsKind env2 k1), UBind (eraseKind (substParamsKind (TVar Zero : shiftTys Zero env2) k2))]
                        ( ACons2
                            (joinRoleSubstParamsKind sig rt rs env1 env2 k1 sl ja rk1)
                            ( ACons2
                                ( joinNomBind
                                    ( joinRoleSubstParamsKind
                                        sig
                                        rt
                                        (RNom : rs)
                                        (TVar Zero : shiftTys Zero env1)
                                        (TVar Zero : shiftTys Zero env2)
                                        k2
                                        sl
                                        ja'
                                        rk2
                                    )
                                )
                                ANil2
                            )
                        )

-- | Role-sound 'substParams' over saturated role-joinable environments.
joinRoleSubstParams ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (env1 :: List Ty) (env2 :: List Ty) (f :: Ty) (req :: Role) ->
    sameLenU rs (eraseTys env1) :~: True ->
    JoinRoleArgs sig rt rs (eraseTys env1) (eraseTys env2) ->
    RoleTy rt rs f req ->
    JoinRole sig rt req (eraseTy (substParams env1 f)) (eraseTy (substParams env2 f))
joinRoleSubstParams _ _ _ _ _ _ RPhant _ _ _ = JRPhant
joinRoleSubstParams sig rt rs env1 env2 f RNom sl ja rty = case rty of
    RTVar l ge -> case f of
        TVar p -> joinRoleNth sig rt rs env1 env2 p RNom sl ja l ge
    RTArr ra rb -> case f of
        TArr a b ->
            JRNom
                ( joinNomNode
                    (Succ Zero)
                    Zero
                    [eraseTy (substParams env1 a), eraseTy (substParams env1 b)]
                    [eraseTy (substParams env2 a), eraseTy (substParams env2 b)]
                    ( ACons2
                        (unJRNom (joinRoleSubstParams sig rt rs env1 env2 a RNom sl ja ra))
                        (ACons2 (unJRNom (joinRoleSubstParams sig rt rs env1 env2 b RNom sl ja rb)) ANil2)
                    )
                )
    RTAll rk rb -> case f of
        TAll k b -> case eraseShiftTys Zero env1 of
            Refl -> case eraseShiftTys Zero env2 of
                Refl -> case sameLenUShift Zero rs (eraseTys env1) of
                    Refl ->
                        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys env1) (eraseTys env2) ja)
                         in JRNom
                                ( joinNomNode
                                    (Succ (Succ Zero))
                                    Zero
                                    [eraseKind (substParamsKind env1 k), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env1) b))]
                                    [eraseKind (substParamsKind env2 k), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env2) b))]
                                    ( ACons2
                                        (joinRoleSubstParamsKind sig rt rs env1 env2 k sl ja rk)
                                        ( ACons2
                                            ( joinNomBind
                                                ( unJRNom
                                                    ( joinRoleSubstParams
                                                        sig
                                                        rt
                                                        (RNom : rs)
                                                        (TVar Zero : shiftTys Zero env1)
                                                        (TVar Zero : shiftTys Zero env2)
                                                        b
                                                        RNom
                                                        sl
                                                        ja'
                                                        rb
                                                    )
                                                )
                                            )
                                            ANil2
                                        )
                                    )
                                )
    RTPi ra rb -> case f of
        TPi a b -> case eraseShiftTys Zero env1 of
            Refl -> case eraseShiftTys Zero env2 of
                Refl -> case sameLenUShift Zero rs (eraseTys env1) of
                    Refl ->
                        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys env1) (eraseTys env2) ja)
                         in JRNom
                                ( joinNomNode
                                    (Succ (Succ (Succ Zero)))
                                    Zero
                                    [eraseTy (substParams env1 a), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env1) b))]
                                    [eraseTy (substParams env2 a), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env2) b))]
                                    ( ACons2
                                        (unJRNom (joinRoleSubstParams sig rt rs env1 env2 a RNom sl ja ra))
                                        ( ACons2
                                            ( joinNomBind
                                                ( unJRNom
                                                    ( joinRoleSubstParams
                                                        sig
                                                        rt
                                                        (RNom : rs)
                                                        (TVar Zero : shiftTys Zero env1)
                                                        (TVar Zero : shiftTys Zero env2)
                                                        b
                                                        RNom
                                                        sl
                                                        ja'
                                                        rb
                                                    )
                                                )
                                            )
                                            ANil2
                                        )
                                    )
                                )
    RTCoArr r1 r2 rb -> case f of
        TCoArr t1 t2 b -> case eraseShiftTys Zero env1 of
            Refl -> case eraseShiftTys Zero env2 of
                Refl -> case sameLenUShift Zero rs (eraseTys env1) of
                    Refl ->
                        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys env1) (eraseTys env2) ja)
                         in JRNom
                                ( joinNomNode
                                    (Succ (Succ (Succ (Succ Zero))))
                                    Zero
                                    [UNom (eraseTy (substParams env1 t1)), UNom (eraseTy (substParams env1 t2)), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env1) b))]
                                    [UNom (eraseTy (substParams env2 t1)), UNom (eraseTy (substParams env2 t2)), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env2) b))]
                                    ( ACons2
                                        (joinNomNom (unJRNom (joinRoleSubstParams sig rt rs env1 env2 t1 RNom sl ja r1)))
                                        ( ACons2
                                            (joinNomNom (unJRNom (joinRoleSubstParams sig rt rs env1 env2 t2 RNom sl ja r2)))
                                            ( ACons2
                                                ( joinNomBind
                                                    ( unJRNom
                                                        ( joinRoleSubstParams
                                                            sig
                                                            rt
                                                            (RNom : rs)
                                                            (TVar Zero : shiftTys Zero env1)
                                                            (TVar Zero : shiftTys Zero env2)
                                                            b
                                                            RNom
                                                            sl
                                                            ja'
                                                            rb
                                                        )
                                                    )
                                                )
                                                ANil2
                                            )
                                        )
                                    )
                                )
    RTCon -> case f of
        TCon _ -> JRNom joinNomRefl
    RTApp rf ra -> case f of
        TApp g a ->
            JRNom
                ( joinNomTyApp
                    (eraseTy (substParams env1 g))
                    (eraseTy (substParams env2 g))
                    (eraseTy (substParams env1 a))
                    (eraseTy (substParams env2 a))
                    (unJRNom (joinRoleSubstParams sig rt rs env1 env2 g RNom sl ja rf))
                    (unJRNom (joinRoleSubstParams sig rt rs env1 env2 a RNom sl ja ra))
                )
    RTDApp l rargs -> case conPartsRoleArgs l (Is f) rargs of
        Is2 d us -> case substParamsApplyTyArgs env1 (TCon d) us of
            Refl -> case substParamsApplyTyArgs env2 (TCon d) us of
                Refl -> case eraseTConApp d (substParamsList env1 us) of
                    Refl -> case eraseTConApp d (substParamsList env2 us) of
                        Refl ->
                            JRNom
                                ( joinNomConApp
                                    d
                                    (eraseTys (substParamsList env1 us))
                                    (eraseTys (substParamsList env2 us))
                                    (joinRoleSubstParamsNomArgs sig rt rs env1 env2 us sl ja rargs)
                                )
    RTPro _ rfs -> case f of
        TPro d i _ fs ->
            JRNom
                ( joinNomCon
                    d
                    i
                    (eraseTys (substParamsList env1 fs))
                    (eraseTys (substParamsList env2 fs))
                    (joinRoleSubstParamsNomTys sig rt rs env1 env2 fs sl ja rfs)
                )
joinRoleSubstParams sig rt rs env1 env2 f RRep sl ja rty = case rty of
    RTVar l ge -> case f of
        TVar p -> joinRoleNth sig rt rs env1 env2 p RRep sl ja l ge
    RTArr ra rb -> case f of
        TArr a b ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    Zero
                    Zero
                    [eraseTy (substParams env1 a), eraseTy (substParams env1 b)]
                    [eraseTy (substParams env2 a), eraseTy (substParams env2 b)]
                    ( ACons2
                        (unJRRep (joinRoleSubstParams sig rt rs env1 env2 a RRep sl ja ra))
                        (ACons2 (unJRRep (joinRoleSubstParams sig rt rs env1 env2 b RRep sl ja rb)) ANil2)
                    )
                )
    RTAll rk rb -> case f of
        TAll k b -> case eraseShiftTys Zero env1 of
            Refl -> case eraseShiftTys Zero env2 of
                Refl -> case sameLenUShift Zero rs (eraseTys env1) of
                    Refl ->
                        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys env1) (eraseTys env2) ja)
                         in JRRep
                                ( joinRepNodeSucc
                                    sig
                                    rt
                                    (Succ Zero)
                                    Zero
                                    [eraseKind (substParamsKind env1 k), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env1) b))]
                                    [eraseKind (substParamsKind env2 k), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env2) b))]
                                    ( ACons2
                                        ( joinNomToRep
                                            sig
                                            rt
                                            (eraseKind (substParamsKind env1 k))
                                            (eraseKind (substParamsKind env2 k))
                                            (joinRoleSubstParamsKind sig rt rs env1 env2 k sl ja rk)
                                        )
                                        ( ACons2
                                            ( joinRepBind
                                                ( unJRRep
                                                    ( joinRoleSubstParams
                                                        sig
                                                        rt
                                                        (RNom : rs)
                                                        (TVar Zero : shiftTys Zero env1)
                                                        (TVar Zero : shiftTys Zero env2)
                                                        b
                                                        RRep
                                                        sl
                                                        ja'
                                                        rb
                                                    )
                                                )
                                            )
                                            ANil2
                                        )
                                    )
                                )
    RTPi ra rb -> case f of
        TPi a b -> case eraseShiftTys Zero env1 of
            Refl -> case eraseShiftTys Zero env2 of
                Refl -> case sameLenUShift Zero rs (eraseTys env1) of
                    Refl ->
                        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys env1) (eraseTys env2) ja)
                         in JRRep
                                ( joinRepNodeSucc
                                    sig
                                    rt
                                    (Succ (Succ Zero))
                                    Zero
                                    [eraseTy (substParams env1 a), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env1) b))]
                                    [eraseTy (substParams env2 a), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env2) b))]
                                    ( ACons2
                                        ( joinNomToRep
                                            sig
                                            rt
                                            (eraseTy (substParams env1 a))
                                            (eraseTy (substParams env2 a))
                                            (unJRNom (joinRoleSubstParams sig rt rs env1 env2 a RNom sl ja ra))
                                        )
                                        ( ACons2
                                            ( joinRepBind
                                                ( unJRRep
                                                    ( joinRoleSubstParams
                                                        sig
                                                        rt
                                                        (RNom : rs)
                                                        (TVar Zero : shiftTys Zero env1)
                                                        (TVar Zero : shiftTys Zero env2)
                                                        b
                                                        RRep
                                                        sl
                                                        ja'
                                                        rb
                                                    )
                                                )
                                            )
                                            ANil2
                                        )
                                    )
                                )
    RTCoArr r1 r2 rb -> case f of
        TCoArr t1 t2 b -> case eraseShiftTys Zero env1 of
            Refl -> case eraseShiftTys Zero env2 of
                Refl -> case sameLenUShift Zero rs (eraseTys env1) of
                    Refl ->
                        let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys env1) (eraseTys env2) ja)
                         in JRRep
                                ( joinRepNodeSucc
                                    sig
                                    rt
                                    (Succ (Succ (Succ Zero)))
                                    Zero
                                    [UNom (eraseTy (substParams env1 t1)), UNom (eraseTy (substParams env1 t2)), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env1) b))]
                                    [UNom (eraseTy (substParams env2 t1)), UNom (eraseTy (substParams env2 t2)), UBind (eraseTy (substParams (TVar Zero : shiftTys Zero env2) b))]
                                    ( ACons2
                                        (joinRepNom (unJRNom (joinRoleSubstParams sig rt rs env1 env2 t1 RNom sl ja r1)))
                                        ( ACons2
                                            (joinRepNom (unJRNom (joinRoleSubstParams sig rt rs env1 env2 t2 RNom sl ja r2)))
                                            ( ACons2
                                                ( joinRepBind
                                                    ( unJRRep
                                                        ( joinRoleSubstParams
                                                            sig
                                                            rt
                                                            (RNom : rs)
                                                            (TVar Zero : shiftTys Zero env1)
                                                            (TVar Zero : shiftTys Zero env2)
                                                            b
                                                            RRep
                                                            sl
                                                            ja'
                                                            rb
                                                        )
                                                    )
                                                )
                                                ANil2
                                            )
                                        )
                                    )
                                )
    RTCon -> case f of
        TCon _ -> JRRep joinRepRefl
    RTApp rf ra -> case f of
        TApp g a ->
            JRRep
                ( joinRepTyApp
                    sig
                    rt
                    (eraseTy (substParams env1 g))
                    (eraseTy (substParams env2 g))
                    (eraseTy (substParams env1 a))
                    (eraseTy (substParams env2 a))
                    (unJRRep (joinRoleSubstParams sig rt rs env1 env2 g RRep sl ja rf))
                    (unJRNom (joinRoleSubstParams sig rt rs env1 env2 a RNom sl ja ra))
                )
    RTDApp l rargs -> case conPartsRoleArgs l (Is f) rargs of
        Is2 d us -> case substParamsApplyTyArgs env1 (TCon d) us of
            Refl -> case substParamsApplyTyArgs env2 (TCon d) us of
                Refl -> case eraseTConApp d (substParamsList env1 us) of
                    Refl -> case eraseTConApp d (substParamsList env2 us) of
                        Refl -> case rolesOfLookup rt l of
                            Refl ->
                                JRRep
                                    ( joinRepCon
                                        sig
                                        rt
                                        d
                                        (eraseTys (substParamsList env1 us))
                                        (eraseTys (substParamsList env2 us))
                                        (joinRoleSubstParamsRepArgs sig rt rs env1 env2 us (rolesOf rt d) sl ja rargs)
                                    )
    RTPro _ rfs -> case f of
        TPro d i _ fs ->
            JRRep
                ( joinNomToRep
                    sig
                    rt
                    (UCon d i (eraseTys (substParamsList env1 fs)))
                    (UCon d i (eraseTys (substParamsList env2 fs)))
                    ( joinNomCon
                        d
                        i
                        (eraseTys (substParamsList env1 fs))
                        (eraseTys (substParamsList env2 fs))
                        (joinRoleSubstParamsNomTys sig rt rs env1 env2 fs sl ja rfs)
                    )
                )

-- | 'joinRoleSubstParams' on 'RoleArgs' at 'RNom' demand.
joinRoleSubstParamsNomArgs ::
    forall drs.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (env1 :: List Ty) (env2 :: List Ty) (us :: List Ty) ->
    sameLenU rs (eraseTys env1) :~: True ->
    JoinRoleArgs sig rt rs (eraseTys env1) (eraseTys env2) ->
    RoleArgs rt rs us drs RNom ->
    JoinArgsNom (eraseTys (substParamsList env1 us)) (eraseTys (substParamsList env2 us))
joinRoleSubstParamsNomArgs _ _ _ _ _ [] _ _ RANil = ANil2
joinRoleSubstParamsNomArgs sig rt rs env1 env2 (u : us) sl ja (RACons ru rest) =
    ACons2
        (unJRNom (joinRoleSubstParams sig rt rs env1 env2 u RNom sl ja ru))
        (joinRoleSubstParamsNomArgs sig rt rs env1 env2 us sl ja rest)

-- | 'joinRoleSubstParams' on 'RoleArgs' at 'RRep' demand.
joinRoleSubstParamsRepArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (env1 :: List Ty) (env2 :: List Ty) (us :: List Ty) (drs :: List Role) ->
    sameLenU rs (eraseTys env1) :~: True ->
    JoinRoleArgs sig rt rs (eraseTys env1) (eraseTys env2) ->
    RoleArgs rt rs us drs RRep ->
    JoinRoleArgs sig rt drs (eraseTys (substParamsList env1 us)) (eraseTys (substParamsList env2 us))
joinRoleSubstParamsRepArgs _ _ _ _ _ [] _ _ _ RANil = JRANil
joinRoleSubstParamsRepArgs sig rt rs env1 env2 (u : us) (r : drs) sl ja (RACons ru rest) =
    JRACons
        (joinRoleSubstParams sig rt rs env1 env2 u r sl ja ru)
        (joinRoleSubstParamsRepArgs sig rt rs env1 env2 us drs sl ja rest)
joinRoleSubstParamsRepArgs _ _ _ _ _ (_ : _) [] _ _ r = case r of {}

-- | 'joinRoleSubstParams' on 'RoleTys' at 'RNom' demand.
joinRoleSubstParamsNomTys ::
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (env1 :: List Ty) (env2 :: List Ty) (us :: List Ty) ->
    sameLenU rs (eraseTys env1) :~: True ->
    JoinRoleArgs sig rt rs (eraseTys env1) (eraseTys env2) ->
    RoleTys rt rs us RNom ->
    JoinArgsNom (eraseTys (substParamsList env1 us)) (eraseTys (substParamsList env2 us))
joinRoleSubstParamsNomTys _ _ _ _ _ [] _ _ RTysNil = ANil2
joinRoleSubstParamsNomTys sig rt rs env1 env2 (u : us) sl ja (RTysCons ru rest) =
    ACons2
        (unJRNom (joinRoleSubstParams sig rt rs env1 env2 u RNom sl ja ru))
        (joinRoleSubstParamsNomTys sig rt rs env1 env2 us sl ja rest)

-- | Nominal push preserves erased existential types for a well-typed constructor telescope.
erasePushXs ::
    forall sig g env.
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (m :: Nat) (xs0 :: List Ty) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    eraseTys xs :~: eraseTys (pushXsOrd (slotOrder slots) j co xs m xs0 kos0 es0)
erasePushXs [] _ _ [] _ _ [] [] _ _ SlotsNil = Refl
erasePushXs (SEx KType : slots) j co (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case erasePushXs slots j co xs m xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushXs (SEx (KTy _) : slots) j co (x : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case eraseUnreflect x of
        Refl -> case erasePushXs slots j co xs (Succ m) xs0 kos es kos0 es0 rest of
            Refl -> Refl
erasePushXs (SEx (KFun _ _) : slots) j co (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case erasePushXs slots j co xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushXs (SEq _ : slots) j co xs m xs0 (_ : kos) es kos0 es0 (SlotsEq _ rest) =
    erasePushXs slots j co xs (Succ (Succ m)) xs0 kos es kos0 es0 rest
erasePushXs (SField _ : slots) j co xs m xs0 kos (_ : es) kos0 es0 (SlotsField _ rest) =
    erasePushXs slots j co xs (Succ m) xs0 kos es kos0 es0 rest
erasePushXs (SRField _ : slots) j co xs m xs0 kos (_ : es) kos0 es0 (SlotsFieldR _ rest) =
    erasePushXs slots j co xs (Succ m) xs0 kos es kos0 es0 rest

-- | Nominal push preserves erased field expressions for a well-typed constructor telescope.
erasePushEs ::
    forall sig g env.
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs :: List Ty) (m :: Nat) (xs0 :: List Ty) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    eraseEs es :~: eraseEs (pushEsOrd (slotOrder slots) j co xs0 m kos es kos0 es0)
erasePushEs [] _ _ [] _ _ [] [] _ _ SlotsNil = Refl
erasePushEs (SEx KType : slots) j co (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEs slots j co xs m xs0 kos es kos0 es0 rest
erasePushEs (SEx (KTy _) : slots) j co (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEs slots j co xs (Succ m) xs0 kos es kos0 es0 rest
erasePushEs (SEx (KFun _ _) : slots) j co (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEs slots j co xs (Succ m) xs0 kos es kos0 es0 rest
erasePushEs (SEq _ : slots) j co xs m xs0 (_ : kos) es kos0 es0 (SlotsEq _ rest) =
    erasePushEs slots j co xs (Succ (Succ m)) xs0 kos es kos0 es0 rest
erasePushEs (SField _ : slots) j co xs m xs0 kos (_ : es) kos0 es0 (SlotsField _ rest) =
    case erasePushEs slots j co xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushEs (SRField _ : slots) j co xs m xs0 kos (_ : es) kos0 es0 (SlotsFieldR _ rest) =
    case erasePushEs slots j co xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl

-- | Representational push preserves erased existential types for a well-typed constructor telescope.
erasePushXsR ::
    forall sig g env.
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (m :: Nat) (xs0 :: List Ty) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    eraseTys xs :~: eraseTys (pushXsOrdR (slotOrder slots) j rco xs m xs0 kos0 es0)
erasePushXsR [] _ _ [] _ _ [] [] _ _ SlotsNil = Refl
erasePushXsR (SEx KType : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case erasePushXsR slots j rco xs m xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushXsR (SEx (KTy _) : slots) j rco (x : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case eraseUnreflect x of
        Refl -> case erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
            Refl -> Refl
erasePushXsR (SEx (KFun _ _) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    case erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushXsR (SEq _ : slots) j rco xs m xs0 (_ : kos) es kos0 es0 (SlotsEq _ rest) =
    erasePushXsR slots j rco xs (Succ (Succ m)) xs0 kos es kos0 es0 rest
erasePushXsR (SField _ : slots) j rco xs m xs0 kos (_ : es) kos0 es0 (SlotsField _ rest) =
    erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushXsR (SRField _ : slots) j rco xs m xs0 kos (_ : es) kos0 es0 (SlotsFieldR _ rest) =
    erasePushXsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest

-- | Representational push preserves erased field expressions for a well-typed constructor telescope.
erasePushEsR ::
    forall sig g env.
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs :: List Ty) (m :: Nat) (xs0 :: List Ty) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    eraseEs es :~: eraseEs (pushEsOrdR (slotOrder slots) j rco xs0 m kos es kos0 es0)
erasePushEsR [] _ _ [] _ _ [] [] _ _ SlotsNil = Refl
erasePushEsR (SEx KType : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsR slots j rco xs m xs0 kos es kos0 es0 rest
erasePushEsR (SEx (KTy _) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushEsR (SEx (KFun _ _) : slots) j rco (_ : xs) m xs0 kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest
erasePushEsR (SEq _ : slots) j rco xs m xs0 (_ : kos) es kos0 es0 (SlotsEq _ rest) =
    erasePushEsR slots j rco xs (Succ (Succ m)) xs0 kos es kos0 es0 rest
erasePushEsR (SField _ : slots) j rco xs m xs0 kos (_ : es) kos0 es0 (SlotsField _ rest) =
    case erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl
erasePushEsR (SRField _ : slots) j rco xs m xs0 kos (_ : es) kos0 es0 (SlotsFieldR _ rest) =
    case erasePushEsR slots j rco xs (Succ m) xs0 kos es kos0 es0 rest of
        Refl -> Refl

-- | Nominal completeness along 'SlotAt' and 'instSlotAt' for environments with nominally joinable parameters.
completeSlotNom ::
    forall k f r t1 t2.
    foreach (slots :: List Slot) (env1 :: List Ty) (env2 :: List Ty) (xs1 :: List Ty) (xs2 :: List Ty) (es1 :: List Expr) (es2 :: List Expr) ->
    SlotAt slots k f r ->
    NoTmTy f ->
    JoinArgsNom (eraseTys env1) (eraseTys env2) ->
    eraseTys xs1 :~: eraseTys xs2 ->
    eraseEs es1 :~: eraseEs es2 ->
    instSlotAt slots k env1 xs1 es1 :~: Just t1 ->
    instSlotAt slots k env2 xs2 es2 :~: Just t2 ->
    JoinNom (eraseTy t1) (eraseTy t2)
completeSlotNom (SEx (KTy f) : _) env1 env2 _ _ _ _ SAExKHere nt ja _ _ Refl Refl =
    case eraseSubstParams env1 f nt of
        Refl -> case eraseSubstParams env2 f nt of
            Refl -> joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseTy f) ja
completeSlotNom (SEx (KFun k1 k2) : _) env1 env2 _ _ _ _ SAExArrHere (NoTmAll nk _) ja _ _ Refl Refl =
    case eraseSubstParamsKind env1 (KFun k1 k2) nk of
        Refl -> case eraseSubstParamsKind env2 (KFun k1 k2) nk of
            Refl ->
                joinNomNode
                    (Succ (Succ Zero))
                    Zero
                    [substParamsU (eraseTys env1) (eraseKind (KFun k1 k2)), UBind (eraseTy (TAll KType (TArr (TVar Zero) (TVar Zero))))]
                    [substParamsU (eraseTys env2) (eraseKind (KFun k1 k2)), UBind (eraseTy (TAll KType (TArr (TVar Zero) (TVar Zero))))]
                    (ACons2 (joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseKind (KFun k1 k2)) ja) (ACons2 joinNomRefl ANil2))
completeSlotNom (SEx KType : slots) env1 env2 (x1 : xs1) (x2 : xs2) es1 es2 (SAExTThere sa) nt ja Refl eqEs eq1 eq2 =
    completeSlotNom slots (x1 : env1) (x2 : env2) xs1 xs2 es1 es2 sa nt (ACons2 joinNomRefl ja) Refl eqEs eq1 eq2
completeSlotNom (SEx KType : _) _ _ [] _ _ _ (SAExTThere _) _ _ _ _ eq1 _ = case eq1 of {}
completeSlotNom (SEx KType : _) _ _ (_ : _) [] _ _ (SAExTThere _) _ _ _ _ _ eq2 = case eq2 of {}
completeSlotNom (SEx (KTy _) : slots) env1 env2 (x1 : xs1) (x2 : xs2) es1 es2 (SAExKThere sa) nt ja Refl eqEs eq1 eq2 =
    completeSlotNom slots (x1 : env1) (x2 : env2) xs1 xs2 es1 es2 sa nt (ACons2 joinNomRefl ja) Refl eqEs eq1 eq2
completeSlotNom (SEx (KTy _) : _) _ _ [] _ _ _ (SAExKThere _) _ _ _ _ eq1 _ = case eq1 of {}
completeSlotNom (SEx (KTy _) : _) _ _ (_ : _) [] _ _ (SAExKThere _) _ _ _ _ _ eq2 = case eq2 of {}
completeSlotNom (SEx (KFun _ _) : slots) env1 env2 (x1 : xs1) (x2 : xs2) es1 es2 (SAExArrThere sa) nt ja Refl eqEs eq1 eq2 =
    completeSlotNom slots (x1 : env1) (x2 : env2) xs1 xs2 es1 es2 sa nt (ACons2 joinNomRefl ja) Refl eqEs eq1 eq2
completeSlotNom (SEx (KFun _ _) : _) _ _ [] _ _ _ (SAExArrThere _) _ _ _ _ eq1 _ = case eq1 of {}
completeSlotNom (SEx (KFun _ _) : _) _ _ (_ : _) [] _ _ (SAExArrThere _) _ _ _ _ _ eq2 = case eq2 of {}
completeSlotNom (SEq (MkEqn l _) : _) env1 env2 _ _ _ _ SAEqL nt ja _ _ Refl Refl =
    case eraseSubstParams env1 l nt of
        Refl -> case eraseSubstParams env2 l nt of
            Refl -> joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseTy l) ja
completeSlotNom (SEq (MkEqn _ rt0) : _) env1 env2 _ _ _ _ SAEqR nt ja _ _ Refl Refl =
    case eraseSubstParams env1 rt0 nt of
        Refl -> case eraseSubstParams env2 rt0 nt of
            Refl -> joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseTy rt0) ja
completeSlotNom (SEq (MkEqn _ _) : slots) env1 env2 xs1 xs2 es1 es2 (SAEqThere sa) nt ja eqXs eqEs eq1 eq2 =
    completeSlotNom slots env1 env2 xs1 xs2 es1 es2 sa nt ja eqXs eqEs eq1 eq2
completeSlotNom (SField f : _) env1 env2 _ _ _ _ SAFieldHere nt ja _ _ Refl Refl =
    case eraseSubstParams env1 f nt of
        Refl -> case eraseSubstParams env2 f nt of
            Refl -> joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseTy f) ja
completeSlotNom (SField _ : slots) env1 env2 xs1 xs2 (_ : es1) (_ : es2) (SAFieldThere sa) nt ja eqXs Refl eq1 eq2 =
    completeSlotNom slots env1 env2 xs1 xs2 es1 es2 sa nt ja eqXs Refl eq1 eq2
completeSlotNom (SField _ : _) _ _ _ _ [] _ (SAFieldThere _) _ _ _ _ eq1 _ = case eq1 of {}
completeSlotNom (SField _ : _) _ _ _ _ (_ : _) [] (SAFieldThere _) _ _ _ _ _ eq2 = case eq2 of {}
completeSlotNom (SRField f : _) env1 env2 _ _ _ _ SAFieldRHere nt ja _ _ Refl Refl =
    case eraseSubstParams env1 f nt of
        Refl -> case eraseSubstParams env2 f nt of
            Refl -> joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseTy f) ja
completeSlotNom (SRField _ : slots) env1 env2 xs1 xs2 (e1 : es1) (e2 : es2) (SAFieldRThere sa) nt ja eqXs Refl eq1 eq2 =
    case eraseReflect e1 of
        Refl -> case eraseReflect e2 of
            Refl ->
                completeSlotNom
                    slots
                    (reflect e1 : env1)
                    (reflect e2 : env2)
                    xs1
                    xs2
                    es1
                    es2
                    sa
                    nt
                    (ACons2 joinNomRefl ja)
                    eqXs
                    Refl
                    eq1
                    eq2
completeSlotNom (SRField _ : _) _ _ _ _ [] _ (SAFieldRThere _) _ _ _ _ eq1 _ = case eq1 of {}
completeSlotNom (SRField _ : _) _ _ _ _ (_ : _) [] (SAFieldRThere _) _ _ _ _ _ eq2 = case eq2 of {}

-- | Role-sound completeness along 'RoleSlots', 'SlotAt', and 'instSlotAt'.
completeSlotRole ::
    forall k f r t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (slots :: List Slot) (env1 :: List Ty) (env2 :: List Ty) (xs1 :: List Ty) (xs2 :: List Ty) (es1 :: List Expr) (es2 :: List Expr) ->
    sameLenU rs (eraseTys env1) :~: True ->
    RoleSlots rt rs slots ->
    SlotAt slots k f r ->
    JoinRoleArgs sig rt rs (eraseTys env1) (eraseTys env2) ->
    eraseTys xs1 :~: eraseTys xs2 ->
    eraseEs es1 :~: eraseEs es2 ->
    instSlotAt slots k env1 xs1 es1 :~: Just t1 ->
    instSlotAt slots k env2 xs2 es2 :~: Just t2 ->
    JoinRole sig rt r (eraseTy t1) (eraseTy t2)
completeSlotRole sig rt rs (SEx (KTy f) : _) env1 env2 _ _ _ _ sl (RSEx (RKTy rf) _) SAExKHere ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 f RNom sl ja rf
completeSlotRole sig rt rs (SEx (KFun k1 k2) : _) env1 env2 _ _ _ _ sl (RSEx (RKFun rk1 rk2) _) SAExArrHere ja _ _ Refl Refl =
    JRNom
        ( joinNomNode
            (Succ (Succ Zero))
            Zero
            [eraseKind (substParamsKind env1 (KFun k1 k2)), UBind (eraseTy (TAll KType (TArr (TVar Zero) (TVar Zero))))]
            [eraseKind (substParamsKind env2 (KFun k1 k2)), UBind (eraseTy (TAll KType (TArr (TVar Zero) (TVar Zero))))]
            (ACons2 (joinRoleSubstParamsKind sig rt rs env1 env2 (KFun k1 k2) sl ja (RKFun rk1 rk2)) (ACons2 joinNomRefl ANil2))
        )
completeSlotRole sig rt rs (SEx KType : slots) env1 env2 (x1 : xs1) (x2 : xs2) es1 es2 sl (RSEx _ rest) (SAExTThere sa) ja Refl eqEs eq1 eq2 =
    completeSlotRole sig rt (RNom : rs) slots (x1 : env1) (x2 : env2) xs1 xs2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2
completeSlotRole _ _ _ (SEx KType : _) _ _ [] _ _ _ _ (RSEx _ _) (SAExTThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRole _ _ _ (SEx KType : _) _ _ (_ : _) [] _ _ _ (RSEx _ _) (SAExTThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRole sig rt rs (SEx (KTy _) : slots) env1 env2 (x1 : xs1) (x2 : xs2) es1 es2 sl (RSEx _ rest) (SAExKThere sa) ja Refl eqEs eq1 eq2 =
    completeSlotRole sig rt (RNom : rs) slots (x1 : env1) (x2 : env2) xs1 xs2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2
completeSlotRole _ _ _ (SEx (KTy _) : _) _ _ [] _ _ _ _ (RSEx _ _) (SAExKThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRole _ _ _ (SEx (KTy _) : _) _ _ (_ : _) [] _ _ _ (RSEx _ _) (SAExKThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRole sig rt rs (SEx (KFun _ _) : slots) env1 env2 (x1 : xs1) (x2 : xs2) es1 es2 sl (RSEx _ rest) (SAExArrThere sa) ja Refl eqEs eq1 eq2 =
    completeSlotRole sig rt (RNom : rs) slots (x1 : env1) (x2 : env2) xs1 xs2 es1 es2 sl rest sa (JRACons (JRNom joinNomRefl) ja) Refl eqEs eq1 eq2
completeSlotRole _ _ _ (SEx (KFun _ _) : _) _ _ [] _ _ _ _ (RSEx _ _) (SAExArrThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRole _ _ _ (SEx (KFun _ _) : _) _ _ (_ : _) [] _ _ _ (RSEx _ _) (SAExArrThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRole sig rt rs (SEq (MkEqn l _) : _) env1 env2 _ _ _ _ sl (RSEq rl _ _) SAEqL ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 l RNom sl ja rl
completeSlotRole sig rt rs (SEq (MkEqn _ rt0) : _) env1 env2 _ _ _ _ sl (RSEq _ rr _) SAEqR ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 rt0 RNom sl ja rr
completeSlotRole sig rt rs (SEq (MkEqn _ _) : slots) env1 env2 xs1 xs2 es1 es2 sl (RSEq _ _ rest) (SAEqThere sa) ja eqXs eqEs eq1 eq2 =
    completeSlotRole sig rt rs slots env1 env2 xs1 xs2 es1 es2 sl rest sa ja eqXs eqEs eq1 eq2
completeSlotRole sig rt rs (SField f : _) env1 env2 _ _ _ _ sl (RSField rf _) SAFieldHere ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 f RRep sl ja rf
completeSlotRole sig rt rs (SField _ : slots) env1 env2 xs1 xs2 (_ : es1) (_ : es2) sl (RSField _ rest) (SAFieldThere sa) ja eqXs Refl eq1 eq2 =
    completeSlotRole sig rt rs slots env1 env2 xs1 xs2 es1 es2 sl rest sa ja eqXs Refl eq1 eq2
completeSlotRole _ _ _ (SField _ : _) _ _ _ _ [] _ _ (RSField _ _) (SAFieldThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRole _ _ _ (SField _ : _) _ _ _ _ (_ : _) [] _ (RSField _ _) (SAFieldThere _) _ _ _ _ eq2 = case eq2 of {}
completeSlotRole sig rt rs (SRField f : _) env1 env2 _ _ _ _ sl (RSFieldR rf _) SAFieldRHere ja _ _ Refl Refl =
    joinRoleSubstParams sig rt rs env1 env2 f RRep sl ja rf
completeSlotRole sig rt rs (SRField _ : slots) env1 env2 xs1 xs2 (e1 : es1) (e2 : es2) sl (RSFieldR _ rest) (SAFieldRThere sa) ja eqXs Refl eq1 eq2 =
    case eraseReflect e1 of
        Refl -> case eraseReflect e2 of
            Refl ->
                completeSlotRole
                    sig
                    rt
                    (RNom : rs)
                    slots
                    (reflect e1 : env1)
                    (reflect e2 : env2)
                    xs1
                    xs2
                    es1
                    es2
                    sl
                    rest
                    sa
                    (JRACons (JRNom joinNomRefl) ja)
                    eqXs
                    Refl
                    eq1
                    eq2
completeSlotRole _ _ _ (SRField _ : _) _ _ _ _ [] _ _ (RSFieldR _ _) (SAFieldRThere _) _ _ _ eq1 _ = case eq1 of {}
completeSlotRole _ _ _ (SRField _ : _) _ _ _ _ (_ : _) [] _ (RSFieldR _ _) (SAFieldRThere _) _ _ _ _ eq2 = case eq2 of {}

-- | Completeness for nominal coercions in any context with no coercion variables.
completeN ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    CoHas sig g co t1 t2 ->
    JoinNom (eraseTy t1) (eraseTy t2)
completeN _ _ _ (CoRefl _) _ _ _ CRefl = joinNomRefl
completeN sig rt g (CoSym co) ws lr nc (CSym c) = joinNomSym (completeN sig rt g co ws lr nc c)
completeN sig rt g (CoTrans c1 c2) ws lr nc (CTrans d1 d2) = case coEnds sig g c1 d1 of
    Is2 _ m -> joinNomTrans (eraseTy m) (completeN sig rt g c1 ws lr nc d1) (completeN sig rt g c2 ws lr nc d2)
completeN _ _ g (CoVar _) _ _ nc (CVar l) = noCoerLookup g nc l
completeN sig rt g (CoCon d kos) ws lr nc (CCon cs) = case coEndsArgs sig g kos cs of
    Is2 ts1 ts2 -> case eraseTConApp d ts1 of
        Refl -> case eraseTConApp d ts2 of
            Refl -> joinNomConApp d (eraseTys ts1) (eraseTys ts2) (completeNArgs sig rt g kos ws lr nc cs)
completeN sig rt g (CoApp c1 c2) ws lr nc (CApp d1 d2 _ _) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 ->
            joinNomTyApp
                (eraseTy f1)
                (eraseTy f2)
                (eraseTy a1)
                (eraseTy a2)
                (completeN sig rt g c1 ws lr nc d1)
                (completeN sig rt g c2 ws lr nc d2)
completeN sig rt g (CoAppL co) ws lr nc (CAppL d) = case coEnds sig g co d of
    Is2 u1 u2 -> case u1 of
        TApp _ _ -> case u2 of
            TApp _ _ -> case tyAppJoinNom (completeN sig rt g co ws lr nc d) of
                TyAppJoinNom jf _ -> jf
completeN sig rt g (CoAppR co) ws lr nc (CAppR d) = case coEnds sig g co d of
    Is2 u1 u2 -> case u1 of
        TApp _ _ -> case u2 of
            TApp _ _ -> case tyAppJoinNom (completeN sig rt g co ws lr nc d) of
                TyAppJoinNom _ ja -> ja
completeN sig rt g (CoPro d i _ kos) ws lr nc (CPro cs) = case coEndsArgs sig g kos cs of
    Is2 fs1 fs2 -> joinNomCon d i (eraseTys fs1) (eraseTys fs2) (completeNArgs sig rt g kos ws lr nc cs)
completeN sig _ _ (CoStep e e') _ _ _ (CStep st _) = case eraseReflect e' of
    Refl -> joinNomStep (stepParNom sig e st)
completeN sig rt g (CoNth k co) ws lr nc (CNthCon c eq1 eq2 l1 l2) = case coEnds sig g co c of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
        Is2 d1 ts1 -> case isConSpineVal (tConSpine u2) eq2 of
            Is2 d2 ts2 -> case tConSpineSound u1 eq1 of
                Refl -> case tConSpineSound u2 eq2 of
                    Refl -> case eraseTConApp d1 ts1 of
                        Refl -> case eraseTConApp d2 ts2 of
                            Refl -> case conAppJoinNom d1 d2 (eraseTys ts1) (eraseTys ts2) (completeN sig rt g co ws lr nc c) of
                                ConAppJoinNom ja -> case lookupErase l1 of
                                    Refl -> case lookupErase l2 of
                                        Refl -> joinNomNth ja k
completeN sig rt g (CoNth k co) ws lr nc (CNthPro c l1 l2) = case coEnds sig g co c of
    Is2 u1 u2 -> case proArgs (Is u1) of
        Is ts1 -> case proArgs (Is u2) of
            Is ts2 -> case conJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt g co ws lr nc c) of
                ConJoinNom ja -> case lookupErase l1 of
                    Refl -> case lookupErase l2 of
                        Refl -> joinNomNth ja k
completeN sig rt g (CoField j _ xs kos es co) ws lr nc (CField c eq1 eq2 ld lc sa nt slotsOk eqL eqR) = case coEnds sig g co c of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
        Is2 d1 ts1 -> case isConSpineVal (tConSpine u2) eq2 of
            Is2 d2 ts2 -> case tConSpineSound u1 eq1 of
                Refl -> case tConSpineSound u2 eq2 of
                    Refl -> case eraseTConApp d1 ts1 of
                        Refl -> case eraseTConApp d2 ts2 of
                            Refl -> case slotVal sig ld lc sa of
                                Is2 slots _ -> case conAppJoinNom d1 d2 (eraseTys ts1) (eraseTys ts2) (completeN sig rt g co ws lr nc c) of
                                    ConAppJoinNom ja -> case eraseRevTys ts1 of
                                        Refl -> case eraseRevTys ts2 of
                                            Refl ->
                                                completeSlotNom
                                                    slots
                                                    (revTys ts1)
                                                    (revTys ts2)
                                                    xs
                                                    (pushXsOrd (slotOrder slots) j co xs Zero xs kos es)
                                                    es
                                                    (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)
                                                    sa
                                                    nt
                                                    (joinArgsNomRev ja)
                                                    (erasePushXs slots j co xs Zero xs kos es kos es slotsOk)
                                                    (erasePushEs slots j co xs Zero xs kos es kos es slotsOk)
                                                    eqL
                                                    eqR
completeN sig rt g (CoCall f kos) ws lr nc (CCall cs) = case coEndsArgs sig g kos cs of
    Is2 us1 us2 -> case callErase f us1 of
        Refl -> case callErase f us2 of
            Refl -> joinNomApply (eraseE f) (eraseTys us1) (eraseTys us2) (completeNArgs sig rt g kos ws lr nc cs)
completeN sig rt g (CoArr c1 c2) ws lr nc (CArr d1 d2) = case coEnds sig g c1 d1 of
    Is2 a1 a2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 ->
            joinNomNode
                (Succ Zero)
                Zero
                [eraseTy a1, eraseTy b1]
                [eraseTy a2, eraseTy b2]
                (ACons2 (completeN sig rt g c1 ws lr nc d1) (ACons2 (completeN sig rt g c2 ws lr nc d2) ANil2))
completeN sig rt g (CoAll k co) ws lr nc (CAll _ d) = case coEnds sig (EType k : g) co d of
    Is2 b1 b2 ->
        joinNomNode
            (Succ (Succ Zero))
            Zero
            [eraseKind k, UBind (eraseTy b1)]
            [eraseKind k, UBind (eraseTy b2)]
            (ACons2 joinNomRefl (ACons2 (joinNomBind (completeN sig rt (EType k : g) co ws lr (NCType nc) d)) ANil2))
completeN sig rt g (CoPi a co) ws lr nc (CPi _ d) = case coEnds sig (ERet a : g) co d of
    Is2 b1 b2 ->
        joinNomNode
            (Succ (Succ (Succ Zero)))
            Zero
            [eraseTy a, UBind (eraseTy b1)]
            [eraseTy a, UBind (eraseTy b2)]
            (ACons2 joinNomRefl (ACons2 (joinNomBind (completeN sig rt (ERet a : g) co ws lr (NCRet nc) d)) ANil2))
completeN sig rt g (CoPiD c1 c2) ws lr nc (CPiD d1 _ d2) = case coEnds sig g c1 d1 of
    Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 d2 of
        Is2 b1 b2 -> case eraseInstTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1))) of
            Refl -> case eraseShiftTy (Succ Zero) b2 of
                Refl -> case substSelfShiftU Zero (eraseTy b2) of
                    Refl ->
                        joinNomNode
                            (Succ (Succ (Succ Zero)))
                            Zero
                            [eraseTy a1, UBind (eraseTy b1)]
                            [eraseTy a2, UBind (eraseTy b2)]
                            ( ACons2
                                (completeN sig rt g c1 ws lr nc d1)
                                (ACons2 (joinNomBind (completeN sig rt (ERet a1 : g) c2 ws lr (NCRet nc) d2)) ANil2)
                            )
completeN sig rt g (CoPiDom co) ws lr nc (CPiDom d) = case coEnds sig g co d of
    Is2 u1 u2 -> case piParts (Is u1) of
        PiParts a1 b1 -> case piParts (Is u2) of
            PiParts a2 b2 ->
                case nodeJoinNom [eraseTy a1, UBind (eraseTy b1)] [eraseTy a2, UBind (eraseTy b2)] (completeN sig rt g co ws lr nc d) of
                    NodeJoinNom (ACons2 j1 _) -> j1
completeN sig rt g (CoDom co) ws lr nc (CDom d) = case coEnds sig g co d of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts a1 b1 -> case arrParts (Is u2) of
            ArrParts a2 b2 ->
                case nodeJoinNom [eraseTy a1, eraseTy b1] [eraseTy a2, eraseTy b2] (completeN sig rt g co ws lr nc d) of
                    NodeJoinNom (ACons2 j1 _) -> j1
completeN sig rt g (CoCod co) ws lr nc (CCod d) = case coEnds sig g co d of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts a1 b1 -> case arrParts (Is u2) of
            ArrParts a2 b2 ->
                case nodeJoinNom [eraseTy a1, eraseTy b1] [eraseTy a2, eraseTy b2] (completeN sig rt g co ws lr nc d) of
                    NodeJoinNom (ACons2 _ (ACons2 j2 _)) -> j2
completeN sig rt g (CoInst co t) ws lr nc (CInst d _) = case coEnds sig g co d of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts k1 b1 -> case allParts (Is u2) of
            AllParts k2 b2 ->
                case nodeJoinNom [eraseKind k1, UBind (eraseTy b1)] [eraseKind k2, UBind (eraseTy b2)] (completeN sig rt g co ws lr nc d) of
                    NodeJoinNom (ACons2 _ (ACons2 jb _)) -> case eraseInstTy b1 t of
                        Refl -> case eraseInstTy b2 t of
                            Refl -> joinNomSubst Zero (eraseTy t) (eraseTy b1) (eraseTy b2) (bindJoinNom jb)
completeN _ _ _ (CoGRefl t _) _ _ _ (CGRefl _ _) = case eraseUnreflect t of
    Refl -> joinNomRefl
completeN sig rt g (CoFieldR j _ xs kos es rco) ws lr nc (CFieldR r eq1 eq2 ld lc slK sa nt slotsOk eqL eqR) =
    completeFieldNom sig rt g j xs kos es rco ws lr nc r eq1 eq2 ld lc slK sa nt slotsOk eqL eqR
completeN sig rt g (CoCoArrL rco) ws lr nc (CCoArrL r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case coArrParts (Is u1) of
        CoArrParts t1 t2 b1 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)]
                    [UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr nc r) of
                    NodeJoinRepSucc (ACons2 j1 _) -> nomJoinFromRep j1
completeN sig rt g (CoCoArrR rco) ws lr nc (CCoArrR r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case coArrParts (Is u1) of
        CoArrParts t1 t2 b1 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)]
                    [UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr nc r) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 j2 _)) -> nomJoinFromRep j2
completeN sig rt g (CoAllDom rco) ws lr nc (CAllDom r) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts k1 b1 -> case allParts (Is u2) of
            AllParts k2 b2 -> case k1 of
                KTy a1 -> case k2 of
                    KTy a2 ->
                        case nodeJoinRepSucc
                            sig
                            rt
                            [eraseKind (KTy a1), UBind (eraseTy b1)]
                            [eraseKind (KTy a2), UBind (eraseTy b2)]
                            (completeR sig rt g rco ws lr nc r) of
                            NodeJoinRepSucc (ACons2 jk _) ->
                                case nodeJoinRepSucc
                                    sig
                                    rt
                                    [UNom (eraseTy a1)]
                                    [UNom (eraseTy a2)]
                                    jk of
                                    NodeJoinRepSucc (ACons2 ja _) -> nomJoinFromRep ja

-- | 'completeN' on each coercion of a list.
completeNArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kos :: List Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    CoArgs sig g kos ts1 ts2 ->
    JoinArgsNom (eraseTys ts1) (eraseTys ts2)
completeNArgs _ _ _ [] _ _ _ CoArgsNil = ANil2
completeNArgs sig rt g (co : kos) ws lr nc (CoArgsCons c cs) =
    ACons2 (completeN sig rt g co ws lr nc c) (completeNArgs sig rt g kos ws lr nc cs)

-- | Nominal completeness helper for 'CFieldR' (nominal slot extraction from a representational coercion).
completeFieldNom ::
    forall d ks cs slots k f u1 u2 ts1 ts2 t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (j :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    RCoHas sig g rco u1 u2 ->
    tConSpine u1 :~: IsConSpine d ts1 ->
    tConSpine u2 :~: IsConSpine d ts2 ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    sameLenKinds ks ts1 :~: True ->
    SlotAt slots k f RNom ->
    NoTmTy f ->
    SlotsOk sig g slots xs kos es (revTys ts1) ->
    instSlotAt slots k (revTys ts1) xs es :~: Just t1 ->
    instSlotAt
        slots
        k
        (revTys ts2)
        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        :~: Just t2 ->
    JoinNom (eraseTy t1) (eraseTy t2)
completeFieldNom sig rt g j xs kos es rco ws lr@(MkLeastRoles rsig _) nc d eqSp1 eqSp2 ld lc slK sa _ slotsOk eq1 eq2 = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 d' ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case tConSpineSound u1 eqSp1 of
                Refl -> case tConSpineSound u2 eqSp2 of
                    Refl -> case eraseTConApp d' ts1 of
                        Refl -> case eraseTConApp d' ts2 of
                            Refl -> case lookupVal sig ld of
                                Is (MkDecl ks' _) -> case slotVal sig ld lc sa of
                                    Is2 slots _ -> case eraseRevTys ts1 of
                                        Refl -> case eraseRevTys ts2 of
                                            Refl -> case rolesDeclAt rsig ld of
                                                RolesDeclAt lrs rks rcons -> case rolesOfLookup rt lrs of
                                                    Refl ->
                                                        let slU = sameLenKindsToU ks' ts1 rks slK
                                                         in case nodeJoinRepData
                                                                sig
                                                                rt
                                                                d'
                                                                d'
                                                                (eraseTys ts1)
                                                                (eraseTys ts2)
                                                                ld
                                                                ld
                                                                (completeR sig rt g rco ws lr nc d) of
                                                                NodeJoinRepData jaParams ->
                                                                    unJRNom
                                                                        ( completeSlotRole
                                                                            sig
                                                                            rt
                                                                            (revRoles (rolesOf rt d'))
                                                                            slots
                                                                            (revTys ts1)
                                                                            (revTys ts2)
                                                                            xs
                                                                            (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                            es
                                                                            (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                            (sameLenURev (rolesOf rt d') (eraseTys ts1) slU)
                                                                            (roleConAt rcons lc)
                                                                            sa
                                                                            (joinRoleArgsRev (rolesOf rt d') slU jaParams)
                                                                            (erasePushXsR slots j rco xs Zero xs kos es kos es slotsOk)
                                                                            (erasePushEsR slots j rco xs Zero xs kos es kos es slotsOk)
                                                                            eq1
                                                                            eq2
                                                                        )
                                                                NodeJoinRepDataOver eqF1 _ ->
                                                                    case sameLenToPrefix (rolesOf rt d') (eraseTys ts1) slU of
                                                                        Refl -> case eqF1 of {}

-- | Representational completeness helper for 'RCField'.
completeFieldRep ::
    forall d ks cs slots f r u1 u2 ts1 ts2 t1 t2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    RCoHas sig g rco u1 u2 ->
    tConSpine u1 :~: IsConSpine d ts1 ->
    tConSpine u2 :~: IsConSpine d ts2 ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    sameLenKinds ks ts1 :~: True ->
    SlotAt slots k f r ->
    NoTmTy f ->
    SlotsOk sig g slots xs kos es (revTys ts1) ->
    instSlotAt slots k (revTys ts1) xs es :~: Just t1 ->
    instSlotAt
        slots
        k
        (revTys ts2)
        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        :~: Just t2 ->
    JoinRep sig rt (eraseTy t1) (eraseTy t2)
completeFieldRep sig rt g j k xs kos es rco ws lr@(MkLeastRoles rsig _) nc d eqSp1 eqSp2 ld lc slK sa _ slotsOk eq1 eq2 = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 d' ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case tConSpineSound u1 eqSp1 of
                Refl -> case tConSpineSound u2 eqSp2 of
                    Refl -> case eraseTConApp d' ts1 of
                        Refl -> case eraseTConApp d' ts2 of
                            Refl -> case lookupVal sig ld of
                                Is (MkDecl ks' _) -> case slotVal sig ld lc sa of
                                    Is2 slots _ -> case eraseRevTys ts1 of
                                        Refl -> case eraseRevTys ts2 of
                                            Refl -> case rolesDeclAt rsig ld of
                                                RolesDeclAt lrs rks rcons -> case rolesOfLookup rt lrs of
                                                    Refl ->
                                                        let slU = sameLenKindsToU ks' ts1 rks slK
                                                         in case nodeJoinRepData
                                                                sig
                                                                rt
                                                                d'
                                                                d'
                                                                (eraseTys ts1)
                                                                (eraseTys ts2)
                                                                ld
                                                                ld
                                                                (completeR sig rt g rco ws lr nc d) of
                                                                NodeJoinRepData jaParams -> case slotAtRole sa of
                                                                    Is r0 -> case justVal (instSlotAt slots k (revTys ts1) xs es) eq1 of
                                                                        Is t1' -> case justVal
                                                                            ( instSlotAt
                                                                                slots
                                                                                k
                                                                                (revTys ts2)
                                                                                (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                                (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                            )
                                                                            eq2 of
                                                                            Is t2' ->
                                                                                unJRRep
                                                                                    ( joinRoleGe
                                                                                        sig
                                                                                        rt
                                                                                        r0
                                                                                        RRep
                                                                                        (eraseTy t1')
                                                                                        (eraseTy t2')
                                                                                        (slotAtGeRep sa)
                                                                                        ( completeSlotRole
                                                                                            sig
                                                                                            rt
                                                                                            (revRoles (rolesOf rt d'))
                                                                                            slots
                                                                                            (revTys ts1)
                                                                                            (revTys ts2)
                                                                                            xs
                                                                                            (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                                                            es
                                                                                            (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                                                            (sameLenURev (rolesOf rt d') (eraseTys ts1) slU)
                                                                                            (roleConAt rcons lc)
                                                                                            sa
                                                                                            (joinRoleArgsRev (rolesOf rt d') slU jaParams)
                                                                                            (erasePushXsR slots j rco xs Zero xs kos es kos es slotsOk)
                                                                                            (erasePushEsR slots j rco xs Zero xs kos es kos es slotsOk)
                                                                                            eq1
                                                                                            eq2
                                                                                        )
                                                                                    )
                                                                NodeJoinRepDataOver eqF1 _ ->
                                                                    case sameLenToPrefix (rolesOf rt d') (eraseTys ts1) slU of
                                                                        Refl -> case eqF1 of {}

-- | Completeness for representational coercions in any context with no coercion variables.
completeR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    RCoHas sig g rco t1 t2 ->
    JoinRep sig rt (eraseTy t1) (eraseTy t2)
completeR _ _ _ (RCoRefl _) _ _ _ RCRefl = joinRepRefl
completeR sig rt g (RCoSym rco) ws lr nc (RCSym c) = joinRepSym (completeR sig rt g rco ws lr nc c)
completeR sig rt g (RCoTrans r1 r2) ws lr@(MkLeastRoles rsig _) nc (RCTrans d1 d2) = case rcoEnds sig g r1 d1 of
    Is2 _ m -> joinRepTrans sig rt rsig (eraseTy m) (completeR sig rt g r1 ws lr nc d1) (completeR sig rt g r2 ws lr nc d2)
completeR sig rt g (RCoSub co) ws lr nc (RCSub c) = case coEnds sig g co c of
    Is2 u1 u2 -> joinNomToRep sig rt (eraseTy u1) (eraseTy u2) (completeN sig rt g co ws lr nc c)
completeR sig rt _ (RCoNew d ts) ws (MkLeastRoles rsig _) _ (RCNew ld kargs) = case lookupVal sig ld of
    Is decl -> case decl of
        MkNewDecl _ rep -> case wfNewAt ws ld of
            WfNew _ _ nt -> case rolesNewAt rsig ld of
                RolesNewAt lrs rks _ -> case rolesOfLookup rt lrs of
                    Refl -> case eraseTConApp d ts of
                        Refl -> case eraseSubstParams (revTys ts) rep nt of
                            Refl -> case eraseRevTys ts of
                                Refl ->
                                    let sl = kargsRoleKindsSameLen kargs rks
                                     in joinRepStep
                                            ( PRNew
                                                (uConSpineConApp d (eraseTys ts))
                                                ld
                                                sl
                                                (parRoleArgsRefl sig rt (rolesOf rt d) (eraseTys ts) (sameLenToPrefix (rolesOf rt d) (eraseTys ts) sl))
                                            )
completeR sig rt g (RCoArr r1 r2) ws lr nc (RCArr d1 d2) = case rcoEnds sig g r1 d1 of
    Is2 a1 a2 -> case rcoEnds sig g r2 d2 of
        Is2 b1 b2 ->
            joinRepNodeSucc
                sig
                rt
                Zero
                Zero
                [eraseTy a1, eraseTy b1]
                [eraseTy a2, eraseTy b2]
                (ACons2 (completeR sig rt g r1 ws lr nc d1) (ACons2 (completeR sig rt g r2 ws lr nc d2) ANil2))
completeR sig rt g (RCoAll k r) ws lr nc (RCAll _ d) = case rcoEnds sig (EType k : g) r d of
    Is2 b1 b2 ->
        joinRepNodeSucc
            sig
            rt
            (Succ Zero)
            Zero
            [eraseKind k, UBind (eraseTy b1)]
            [eraseKind k, UBind (eraseTy b2)]
            (ACons2 joinRepRefl (ACons2 (joinRepBind (completeR sig rt (EType k : g) r ws lr (NCType nc) d)) ANil2))
completeR sig rt g (RCoPi a r) ws lr nc (RCPi _ d) = case rcoEnds sig (ERet a : g) r d of
    Is2 b1 b2 ->
        joinRepNodeSucc
            sig
            rt
            (Succ (Succ Zero))
            Zero
            [eraseTy a, UBind (eraseTy b1)]
            [eraseTy a, UBind (eraseTy b2)]
            (ACons2 joinRepRefl (ACons2 (joinRepBind (completeR sig rt (ERet a : g) r ws lr (NCRet nc) d)) ANil2))
completeR sig rt g (RCoPiD r1 r2) ws lr nc (RCPiD d1 _ d2) = case rcoEnds sig g r1 d1 of
    Is2 a1 a2 -> case rcoEnds sig (ERet a1 : g) r2 d2 of
        Is2 b1 b2 -> case eraseInstTm (shiftTy (Succ Zero) b2) (ECastR (EVar Zero) (RCoSym (shiftRCo Zero r1))) of
            Refl -> case eraseShiftTy (Succ Zero) b2 of
                Refl -> case substSelfShiftU Zero (eraseTy b2) of
                    Refl ->
                        joinRepNodeSucc
                            sig
                            rt
                            (Succ (Succ Zero))
                            Zero
                            [eraseTy a1, UBind (eraseTy b1)]
                            [eraseTy a2, UBind (eraseTy b2)]
                            ( ACons2
                                (completeR sig rt g r1 ws lr nc d1)
                                (ACons2 (joinRepBind (completeR sig rt (ERet a1 : g) r2 ws lr (NCRet nc) d2)) ANil2)
                            )
completeR sig rt g (RCoCon d rargs) ws lr@(MkLeastRoles _ rmin) nc (RCCon rsig' l' args) =
    case rcoArgsEnds sig g rargs args of
        Is2 ts1 ts2 -> case eraseTConApp d ts1 of
            Refl -> case eraseTConApp d ts2 of
                Refl ->
                    joinRepCon
                        sig
                        rt
                        d
                        (eraseTys ts1)
                        (eraseTys ts2)
                        (completeRArgs sig rt g (rolesOf rt d) rargs ws lr nc (roleTableLeLookup rt d (rmin rsig') l') args)
completeR sig rt g (RCoApp r1 c2) ws lr nc (RCApp d1 d2 _ _) = case rcoEnds sig g r1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 ->
            joinRepTyApp
                sig
                rt
                (eraseTy f1)
                (eraseTy f2)
                (eraseTy a1)
                (eraseTy a2)
                (completeR sig rt g r1 ws lr nc d1)
                (completeN sig rt g c2 ws lr nc d2)
completeR sig rt g (RCoDom rco) ws lr nc (RCDom c) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts a1 b1 -> case arrParts (Is u2) of
            ArrParts a2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseTy a1, eraseTy b1]
                    [eraseTy a2, eraseTy b2]
                    (completeR sig rt g rco ws lr nc c) of
                    NodeJoinRepSucc (ACons2 j1 _) -> j1
completeR sig rt g (RCoCod rco) ws lr nc (RCCod c) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case arrParts (Is u1) of
        ArrParts a1 b1 -> case arrParts (Is u2) of
            ArrParts a2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseTy a1, eraseTy b1]
                    [eraseTy a2, eraseTy b2]
                    (completeR sig rt g rco ws lr nc c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 j2 _)) -> j2
completeR sig rt g (RCoInst rco t) ws lr nc (RCInst c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts k1 b1 -> case allParts (Is u2) of
            AllParts k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseKind k1, UBind (eraseTy b1)]
                    [eraseKind k2, UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr nc c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 jb _)) ->
                        case eraseInstTy b1 t of
                            Refl -> case eraseInstTy b2 t of
                                Refl -> joinRepSubst sig rt Zero (eraseTy t) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeR sig rt g (RCoInstK rco t) ws lr nc (RCInstK c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts k1 b1 -> case allParts (Is u2) of
            AllParts k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseKind k1, UBind (eraseTy b1)]
                    [eraseKind k2, UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr nc c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 jb _)) ->
                        case eraseInstTy b1 (TTm (ECast (unreflect t) (CoSym (CoAllDom rco)))) of
                            Refl -> case eraseUnreflect t of
                                Refl -> case eraseInstTy b2 t of
                                    Refl -> joinRepSubst sig rt Zero (eraseTy t) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeR sig rt g (RCoInstArr rco t) ws lr nc (RCInstArr c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts k1 b1 -> case allParts (Is u2) of
            AllParts k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseKind k1, UBind (eraseTy b1)]
                    [eraseKind k2, UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr nc c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 jb _)) ->
                        case eraseInstTy b1 (TCast t rco) of
                            Refl -> case eraseInstTy b2 t of
                                Refl -> joinRepSubst sig rt Zero (eraseTy t) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeR sig rt g (RCoPiDom rco) ws lr nc (RCPiDom c) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case piParts (Is u1) of
        PiParts a1 b1 -> case piParts (Is u2) of
            PiParts a2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseTy a1, UBind (eraseTy b1)]
                    [eraseTy a2, UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr nc c) of
                    NodeJoinRepSucc (ACons2 j1 _) -> j1
completeR sig rt g (RCoInstR rco e) ws lr nc (RCInstR c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case piParts (Is u1) of
        PiParts a1 b1 -> case piParts (Is u2) of
            PiParts a2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseTy a1, UBind (eraseTy b1)]
                    [eraseTy a2, UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr nc c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 jb _)) ->
                        case eraseInstTm b1 (ECastR e (RCoSym (RCoPiDom rco))) of
                            Refl -> case eraseInstTm b2 e of
                                Refl -> joinRepSubst sig rt Zero (eraseE e) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeR sig rt g (RCoCoInst rco co) ws lr nc (RCCoInst c _) = case rcoEnds sig g rco c of
    Is2 u1 u2 -> case coArrParts (Is u1) of
        CoArrParts t1 t2 b1 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b1)]
                    [UNom (eraseTy v1), UNom (eraseTy v2), UBind (eraseTy b2)]
                    (completeR sig rt g rco ws lr nc c) of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                        case eraseInstCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))) of
                            Refl -> case eraseInstCo b2 co of
                                Refl -> joinRepSubst sig rt Zero uBullet (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeR sig rt g (RCoField j k xs kos es rco) ws lr nc (RCField d eq1 eq2 ld lc slK sa nt slotsOk eqL eqR) =
    completeFieldRep sig rt g j k xs kos es rco ws lr nc d eq1 eq2 ld lc slK sa nt slotsOk eqL eqR

-- | 'completeR' on the role-tagged arguments of 'RCoCon'.
completeRArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rs :: List Role) (rargs :: List RArg) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    RolesLe rs rs' ->
    RCoArgs sig g rargs rs' ts1 ts2 ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2)
completeRArgs _ _ _ _ [] _ _ _ _ RCoArgsNil = JRANil
completeRArgs _ _ _ [] (_ : _) _ _ _ ListLENil args = case args of {}
completeRArgs sig rt g (RPhant : rs) (_ : rargs) ws lr nc (ListLECons _ restLe) args = case args of
    RCoArgsNom _ rest -> JRACons JRPhant (completeRArgs sig rt g rs rargs ws lr nc restLe rest)
    RCoArgsRep _ rest -> JRACons JRPhant (completeRArgs sig rt g rs rargs ws lr nc restLe rest)
    RCoArgsPhant rest -> JRACons JRPhant (completeRArgs sig rt g rs rargs ws lr nc restLe rest)
completeRArgs sig rt g (RRep : rs) (rarg : rargs) ws lr nc (ListLECons (MkRoleLe ge) restLe) args = case args of
    RCoArgsNom c rest -> case rarg of
        RANom co -> case coEnds sig g co c of
            Is2 u1 u2 ->
                JRACons
                    (JRRep (joinNomToRep sig rt (eraseTy u1) (eraseTy u2) (completeN sig rt g co ws lr nc c)))
                    (completeRArgs sig rt g rs rargs ws lr nc restLe rest)
    RCoArgsRep r rest -> case rarg of
        RARep rco ->
            JRACons
                (JRRep (completeR sig rt g rco ws lr nc r))
                (completeRArgs sig rt g rs rargs ws lr nc restLe rest)
    RCoArgsPhant _ -> case ge of {}
completeRArgs sig rt g (RNom : rs) (rarg : rargs) ws lr nc (ListLECons (MkRoleLe ge) restLe) args = case args of
    RCoArgsNom c rest -> case rarg of
        RANom co ->
            JRACons
                (JRNom (completeN sig rt g co ws lr nc c))
                (completeRArgs sig rt g rs rargs ws lr nc restLe rest)
    RCoArgsRep _ _ -> case ge of {}
    RCoArgsPhant _ -> case ge of {}

--------------------------------------------------------------------------------
-- Consistency corollaries
--------------------------------------------------------------------------------

-- | A 'TCast'-headed spine stays 'IsCastSpine' under any accumulator.
tConSpineAccCast ::
    foreach (t :: Ty) (acc1 :: List Ty) (acc2 :: List Ty) ->
    tConSpineAcc t acc1 :~: IsCastSpine ->
    tConSpineAcc t acc2 :~: IsCastSpine
tConSpineAccCast (TCast _ _) _ _ Refl = Refl
tConSpineAccCast (TApp f a) acc1 acc2 eq = tConSpineAccCast f (a : acc1) (a : acc2) eq
tConSpineAccCast (TVar _) _ _ eq = case eq of {}
tConSpineAccCast (TArr _ _) _ _ eq = case eq of {}
tConSpineAccCast (TAll _ _) _ _ eq = case eq of {}
tConSpineAccCast (TPi _ _) _ _ eq = case eq of {}
tConSpineAccCast (TCoArr _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TCon _) _ _ eq = case eq of {}
tConSpineAccCast (TPro _ _ _ _) _ _ eq = case eq of {}
tConSpineAccCast (TTm _) _ _ eq = case eq of {}

-- | Closed spine classification for any type of arrow kind 'KFun'.
type ClosedFunSpine :: Ty -> Type
data ClosedFunSpine t where
    CFSCon :: foreach (d :: Nat) (ts :: List Ty) -> t :~: tConApp d ts -> ClosedFunSpine t
    CFSCast :: tConSpine t :~: IsCastSpine -> ClosedFunSpine t

-- | Every closed type of kind @KFun k1 k2@ is either a 'TCon' spine or a 'TCast' spine.
closedFunSpine ::
    forall sig k1 k2.
    foreach (t :: Ty) ->
    HasKind sig [] t (KFun k1 k2) ->
    ClosedFunSpine t
closedFunSpine (TVar _) (KVarT l) = case l of {}
closedFunSpine (TCon d) (KCon _) = CFSCon d [] Refl
closedFunSpine (TApp f a) (KApp kf _ _) = case closedFunSpine f kf of
    CFSCon d ts Refl -> case applyTyArgsAppend (TCon d) ts [a] of
        Refl -> CFSCon d (appendTys ts [a]) Refl
    CFSCast eq -> CFSCast (tConSpineAccCast f [] [a] eq)
closedFunSpine (TCast _ _) (KCast _ _) = CFSCast Refl

-- | Result of 'closedCon': the right type is either a spine of the same type constructor or a 'TCast' spine.
type JoinCon :: Nat -> Ty -> Type
data JoinCon d t2 where
    JoinCon :: foreach (ts2 :: List Ty) -> tConSpine t2 :~: IsConSpine d ts2 -> JoinCon d t2
    JoinConCast :: tConSpine t2 :~: IsCastSpine -> JoinCon d t2

-- | Consistency for datatype heads under closed nominal coercions (given inferred roles).
closedConWith ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (co :: Co) (d :: Nat) (ts1 :: List Ty) ->
    CoHas sig [] co (tConApp d ts1) t2 ->
    HasKind sig [] t2 KType ->
    JoinCon d t2
closedConWith sig rt ws lr co d ts1 dco kt2 = case coEnds sig [] co dco of
    Is2 _ u2 -> case eraseTConApp d ts1 of
        Refl -> case kt2 of
            KVarT l -> case l of {}
            KArr _ _ -> case u2 of
                TArr a b -> conAppNotNodeSuccNom d (eraseTys ts1) [eraseTy a, eraseTy b] (completeN sig rt [] co ws lr NCNil dco)
            KAll _ _ -> case u2 of
                TAll k b -> conAppNotNodeSuccNom d (eraseTys ts1) [eraseKind k, UBind (eraseTy b)] (completeN sig rt [] co ws lr NCNil dco)
            KPi _ _ -> case u2 of
                TPi a b -> conAppNotNodeSuccNom d (eraseTys ts1) [eraseTy a, UBind (eraseTy b)] (completeN sig rt [] co ws lr NCNil dco)
            KCoArr _ _ _ -> case u2 of
                TCoArr x1 x2 b -> conAppNotNodeSuccNom d (eraseTys ts1) [UNom (eraseTy x1), UNom (eraseTy x2), UBind (eraseTy b)] (completeN sig rt [] co ws lr NCNil dco)
            KCon _ -> case u2 of
                TCon d2 -> case conAppJoinNom d d2 (eraseTys ts1) [] (completeN sig rt [] co ws lr NCNil dco) of
                    ConAppJoinNom _ -> JoinCon [] Refl
            KApp kf _ _ -> case u2 of
                TApp f a -> case closedFunSpine f kf of
                    CFSCon d2 ts2' Refl -> case applyTyArgsAppend (TCon d2) ts2' [a] of
                        Refl -> case eraseTConApp d2 (appendTys ts2' [a]) of
                            Refl -> case conAppJoinNom d d2 (eraseTys ts1) (eraseTys (appendTys ts2' [a])) (completeN sig rt [] co ws lr NCNil dco) of
                                ConAppJoinNom _ -> JoinCon (appendTys ts2' [a]) (tConSpineConApp d (appendTys ts2' [a]))
                    CFSCast eq -> JoinConCast (tConSpineAccCast f [] [a] eq)

-- | Consistency for datatype heads under closed nominal coercions.
closedCon ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) (d :: Nat) (ts1 :: List Ty) ->
    CoHas sig [] co (tConApp d ts1) t2 ->
    HasKind sig [] t2 KType ->
    JoinCon d t2
closedCon sig ws co d ts1 dco kt2 = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> closedConWith sig rt ws lr co d ts1 dco kt2

-- | Correspondence between a non-promoted 'TyHead' tag and its erased 'UNode' tag.
type NatTag :: Nat -> Nat -> Type
data NatTag h nt where
    NTArr :: NatTag Zero (Succ Zero)
    NTAll :: NatTag (Succ Zero) (Succ (Succ Zero))
    NTPi :: NatTag (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))
    NTCoArr :: NatTag (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero))))
    NTCon :: NatTag (Succ (Succ (Succ (Succ Zero)))) Zero

-- | 'NatTag' is injective in the first index.
natTagInj :: NatTag h1 nt -> NatTag h2 nt -> h1 :~: h2
natTagInj NTArr NTArr = Refl
natTagInj NTAll NTAll = Refl
natTagInj NTPi NTPi = Refl
natTagInj NTCoArr NTCoArr = Refl
natTagInj NTCon NTCon = Refl

-- | Erased outer shape of a type with a 'TyHead'.
type HeadForm :: Nat -> U -> Type
data HeadForm h u where
    HFNode :: NatTag h nt -> Is as -> HeadForm h (UNode nt d as)
    HFPro :: Is as -> HeadForm (Succ (Succ (Succ (Succ (Succ Zero))))) (UCon d i as)
    HFApp :: Is f -> Is a -> HeadForm (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (UTyApp f a)

-- | Compute the erased outer shape of a 'TyHead'.
headForm :: foreach (t :: Ty) -> TyHead t h -> HeadForm h (eraseTy t)
headForm (TArr a b) THArr = HFNode NTArr (Is [eraseTy a, eraseTy b])
headForm (TAll k b) THAll = HFNode NTAll (Is [eraseKind k, UBind (eraseTy b)])
headForm (TPi a b) THPi = HFNode NTPi (Is [eraseTy a, UBind (eraseTy b)])
headForm (TCoArr t1 t2 b) THCoArr = HFNode NTCoArr (Is [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)])
headForm (TCon _) THCon = HFNode NTCon (Is [])
headForm (TPro _ _ _ fs) THPro = HFPro (Is (eraseTys fs))
headForm (TApp f a) THApp = HFApp (Is (eraseTy f)) (Is (eraseTy a))

-- | Refute nominal joinability of two types with distinct 'TyHead' tags.
apartHeadAbsurd ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    TyHead t1 h1 ->
    TyHead t2 h2 ->
    Neq h1 h2 ->
    JoinNom (eraseTy t1) (eraseTy t2) ->
    a
apartHeadAbsurd t1 t2 h1 h2 neq j = case headForm t1 h1 of
    HFNode nt1 (Is as1) -> case headForm t2 h2 of
        HFNode nt2 (Is as2) -> case nodeJoinNom as1 as2 j of
            NodeJoinNom _ -> case natTagInj nt1 nt2 of
                Refl -> neqIrrefl neq
        HFPro (Is as2) -> nodeNotConNom as1 as2 j
        HFApp _ _ -> tyAppNotNodeNom as1 (joinNomSym j)
    HFPro (Is as1) -> case headForm t2 h2 of
        HFNode _ (Is as2) -> nodeNotConNom as2 as1 (joinNomSym j)
        HFPro _ -> neqIrrefl neq
        HFApp _ _ -> tyAppNotConNom as1 (joinNomSym j)
    HFApp _ _ -> case headForm t2 h2 of
        HFNode _ (Is as2) -> tyAppNotNodeNom as2 j
        HFPro (Is as2) -> tyAppNotConNom as2 j
        HFApp _ _ -> neqIrrefl neq

-- | A closed 'EAbsurd' is uninhabited (given inferred roles).
absurdClosedWith ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (co :: Co) ->
    CoHas sig [] co t1 t2 ->
    Apart t1 t2 ->
    a
absurdClosedWith sig rt ws lr co dco ap = case coEnds sig [] co dco of
    Is2 u1 u2 -> case ap of
        ApartPro neq -> case proArgs (Is u1) of
            Is ts1 -> case proArgs (Is u2) of
                Is ts2 -> case conJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt [] co ws lr NCNil dco) of
                    ConJoinNom _ -> neqIrrefl neq
        ApartCon neq -> case nodeJoinNom [] [] (completeN sig rt [] co ws lr NCNil dco) of
            NodeJoinNom _ -> neqIrrefl neq
        ApartHead h1 h2 neq -> apartHeadAbsurd u1 u2 h1 h2 neq (completeN sig rt [] co ws lr NCNil dco)

-- | A closed 'EAbsurd' is uninhabited.
absurdClosed ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co t1 t2 ->
    Apart t1 t2 ->
    a
absurdClosed sig ws co dco ap = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> absurdClosedWith sig rt ws lr co dco ap

-- | Consistency of promoted constructors: a closed nominal coercion equates their indices.
proIndex ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TPro d1 i1 us1 fs1) (TPro d2 i2 us2 fs2) ->
    i1 :~: i2
proIndex sig ws co c = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> case coEnds sig [] co c of
        Is2 u1 u2 -> case proArgs (Is u1) of
            Is fs1 -> case proArgs (Is u2) of
                Is fs2 -> case conJoinNom (eraseTys fs1) (eraseTys fs2) (completeN sig rt [] co ws lr NCNil c) of
                    ConJoinNom _ -> Refl

-- | Two kinds have the same outer constructor ('KType', 'KTy', or 'KFun').
type SameKindTag :: Kind -> Kind -> Type
data SameKindTag k1 k2 where
    SKType :: SameKindTag KType KType
    SKTy :: SameKindTag (KTy a1) (KTy a2)
    SKFun :: SameKindTag (KFun k1a k1b) (KFun k2a k2b)

-- | Extract 'SameKindTag' from representational joinability of erased kinds.
sameKindTagFromJoin ::
    foreach (sig :: Sig) (rt :: RoleTable) (k1 :: Kind) (k2 :: Kind) ->
    JoinRep sig rt (eraseKind k1) (eraseKind k2) ->
    SameKindTag k1 k2
sameKindTagFromJoin _ _ KType KType _ = SKType
sameKindTagFromJoin _ _ (KTy _) (KTy _) _ = SKTy
sameKindTagFromJoin _ _ (KFun _ _) (KFun _ _) _ = SKFun
sameKindTagFromJoin sig rt KType (KTy a2) jk =
    case nodeJoinRepSucc sig rt [] [UNom (eraseTy a2)] jk of {}
sameKindTagFromJoin sig rt KType (KFun k2a k2b) jk =
    case nodeJoinRepSucc sig rt [] [eraseKind k2a, UBind (eraseKind k2b)] jk of {}
sameKindTagFromJoin sig rt (KTy a1) KType jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy a1)] [] jk of {}
sameKindTagFromJoin sig rt (KTy a1) (KFun k2a k2b) jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy a1)] [eraseKind k2a, UBind (eraseKind k2b)] jk of {}
sameKindTagFromJoin sig rt (KFun k1a k1b) KType jk =
    case nodeJoinRepSucc sig rt [eraseKind k1a, UBind (eraseKind k1b)] [] jk of {}
sameKindTagFromJoin sig rt (KFun k1a k1b) (KTy a2) jk =
    case nodeJoinRepSucc sig rt [eraseKind k1a, UBind (eraseKind k1b)] [UNom (eraseTy a2)] jk of {}

-- | A closed representational coercion between two 'TAll' types gives kinds with the same tag.
rClosedAllSameKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll k1 b1) (TAll k2 b2) ->
    SameKindTag k1 k2
rClosedAllSameKind sig rt rco ws lr c = case rcoEnds sig [] rco c of
    Is2 u1 u2 -> case allParts (Is u1) of
        AllParts k1 b1 -> case allParts (Is u2) of
            AllParts k2 b2 ->
                case nodeJoinRepSucc
                    sig
                    rt
                    [eraseKind k1, UBind (eraseTy b1)]
                    [eraseKind k2, UBind (eraseTy b2)]
                    (completeR sig rt [] rco ws lr NCNil c) of
                    NodeJoinRepSucc (ACons2 jk _) -> sameKindTagFromJoin sig rt k1 k2 jk

-- | A closed representational coercion between two algebraic datatypes equates them.
rClosedDataEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    Lookup sig d1 (MkDecl ks1 cs1) ->
    Lookup sig d2 (MkDecl ks2 cs2) ->
    RCoHas sig [] rco (tConApp d1 ts1) (tConApp d2 ts2) ->
    d1 :~: d2
rClosedDataEq sig rt rco d1 ts1 d2 ts2 ws lr l1 l2 c = case eraseTConApp d1 ts1 of
    Refl -> case eraseTConApp d2 ts2 of
        Refl ->
            case nodeJoinRepData
                sig
                rt
                d1
                d2
                (eraseTys ts1)
                (eraseTys ts2)
                l1
                l2
                (completeR sig rt [] rco ws lr NCNil c) of
                NodeJoinRepData _ -> Refl
                NodeJoinRepDataOver _ _ -> Refl

-- | An algebraic datatype is not representationally equal to an arrow type.
rClosedDataNotArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (tConApp d ts) (TArr a b) ->
    r
rClosedDataNotArr sig rt rco d ts a b ws lr ld c = case eraseTConApp d ts of
    Refl ->
        nodeJoinRepDataSucc
            sig
            rt
            d
            (eraseTys ts)
            [eraseTy a, eraseTy b]
            ld
            (completeR sig rt [] rco ws lr NCNil c)

-- | An algebraic datatype is not representationally equal to a universal type.
rClosedDataNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (k :: Kind) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (tConApp d ts) (TAll k b) ->
    r
rClosedDataNotAll sig rt rco d ts k b ws lr ld c = case eraseTConApp d ts of
    Refl ->
        nodeJoinRepDataSucc
            sig
            rt
            d
            (eraseTys ts)
            [eraseKind k, UBind (eraseTy b)]
            ld
            (completeR sig rt [] rco ws lr NCNil c)

-- | An algebraic datatype is not representationally equal to a dependent function type.
rClosedDataNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (tConApp d ts) (TPi a b) ->
    r
rClosedDataNotPi sig rt rco d ts a b ws lr ld c = case eraseTConApp d ts of
    Refl ->
        nodeJoinRepDataSucc
            sig
            rt
            d
            (eraseTys ts)
            [eraseTy a, UBind (eraseTy b)]
            ld
            (completeR sig rt [] rco ws lr NCNil c)

-- | An algebraic datatype is not representationally equal to a coercion arrow type.
rClosedDataNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (tConApp d ts) (TCoArr t1 t2 b) ->
    r
rClosedDataNotCoArr sig rt rco d ts t1 t2 b ws lr ld c = case eraseTConApp d ts of
    Refl ->
        nodeJoinRepDataSucc
            sig
            rt
            d
            (eraseTys ts)
            [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)]
            ld
            (completeR sig rt [] rco ws lr NCNil c)

-- | An arrow type is not representationally equal to a universal type.
rClosedArrNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (k :: Kind) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr a b) (TAll k c) ->
    r
rClosedArrNotAll sig rt rco a b k c ws lr d =
    case nodeJoinRepSucc
        sig
        rt
        [eraseTy a, eraseTy b]
        [eraseKind k, UBind (eraseTy c)]
        (completeR sig rt [] rco ws lr NCNil d) of

-- | An arrow type is not representationally equal to a dependent function type.
rClosedArrNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (c :: Ty) (d :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr a b) (TPi c d) ->
    r
rClosedArrNotPi sig rt rco a b c d ws lr p =
    case nodeJoinRepSucc
        sig
        rt
        [eraseTy a, eraseTy b]
        [eraseTy c, UBind (eraseTy d)]
        (completeR sig rt [] rco ws lr NCNil p) of

-- | An arrow type is not representationally equal to a coercion arrow type.
rClosedArrNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr a b) (TCoArr t1 t2 c) ->
    r
rClosedArrNotCoArr sig rt rco a b t1 t2 c ws lr p =
    case nodeJoinRepSucc
        sig
        rt
        [eraseTy a, eraseTy b]
        [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy c)]
        (completeR sig rt [] rco ws lr NCNil p) of

-- | A universal type is not representationally equal to a dependent function type.
rClosedAllNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (k :: Kind) (b :: Ty) (a :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll k b) (TPi a c) ->
    r
rClosedAllNotPi sig rt rco k b a c ws lr p =
    case nodeJoinRepSucc
        sig
        rt
        [eraseKind k, UBind (eraseTy b)]
        [eraseTy a, UBind (eraseTy c)]
        (completeR sig rt [] rco ws lr NCNil p) of

-- | A universal type is not representationally equal to a coercion arrow type.
rClosedAllNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (k :: Kind) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll k b) (TCoArr t1 t2 c) ->
    r
rClosedAllNotCoArr sig rt rco k b t1 t2 c ws lr p =
    case nodeJoinRepSucc
        sig
        rt
        [eraseKind k, UBind (eraseTy b)]
        [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy c)]
        (completeR sig rt [] rco ws lr NCNil p) of

-- | A dependent function type is not representationally equal to a coercion arrow type.
rClosedPiNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TPi a b) (TCoArr t1 t2 c) ->
    r
rClosedPiNotCoArr sig rt rco a b t1 t2 c ws lr p =
    case nodeJoinRepSucc
        sig
        rt
        [eraseTy a, UBind (eraseTy b)]
        [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy c)]
        (completeR sig rt [] rco ws lr NCNil p) of
