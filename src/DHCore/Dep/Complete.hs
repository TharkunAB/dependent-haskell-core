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
    ConParts (..),
    Is (..),
    Is2 (..),
    NoCoer (..),
    PiParts (..),
    ProParts (..),
    RolesDeclAt (..),
    allBody,
    allParts,
    arrParts,
    coArrParts,
    coEnds,
    coEndsArgs,
    conArgs,
    conParts,
    eqSlotLookup,
    lookupVal,
    noCoerLookup,
    piParts,
    proArgs,
    rcoArgsEnds,
    rcoEnds,
    rolesDeclAt,
    slotVal,
 )
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..))
import DHCore.Dep.Erase
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.Par
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), ListLE (..), RoleLe (..), RolesLe, inferLeastRoles, roleTableLeLookup, rolesOfLookup)
import DHCore.Dep.Sig (Decl (..), Role (..), RoleTable, envTys (..), rolesOf (..), slotOrder (..), slotsTys (..), snocRole (..))
import DHCore.Dep.StepLemmas (shiftAppendTys)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped
import Data.Kind (Type)
import Data.List.Dependent.All (Prefix (..), prefixRefl, prefixTrans)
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

-- | Appending a nominal role at the end preserves prefix.
rpSnoc :: foreach (rs :: List Role) -> Prefix rs (snocRole rs RNom)
rpSnoc [] = PrefixNil
rpSnoc (_ : rs) = PrefixCons (rpSnoc rs)

-- | Role information of a looked-up constructor slot.
type SlotRole :: RoleTable -> List Role -> Ty -> Type
data SlotRole rt rs f where
    SlotRoleRep :: Prefix rs rs' -> RoleTy rt rs' f RRep -> SlotRole rt rs f
    SlotRoleNom :: Prefix rs rs' -> RoleTy rt rs' f RNom -> SlotRole rt rs f

-- | Lift a 'SlotRole' across one appended nominal role.
liftSlotRoleSnoc ::
    foreach (rs :: List Role) ->
    SlotRole rt (snocRole rs RNom) f ->
    SlotRole rt rs f
liftSlotRoleSnoc rs (SlotRoleRep rp rty) = SlotRoleRep (prefixTrans (rpSnoc rs) rp) rty
liftSlotRoleSnoc rs (SlotRoleNom rp rty) = SlotRoleNom (prefixTrans (rpSnoc rs) rp) rty

-- | Role information of an equation slot: always nominal.
type EqSlotRole :: RoleTable -> List Role -> Ty -> Type
data EqSlotRole rt rs f where
    EqSlotRole :: Prefix rs rs' -> RoleTy rt rs' f RNom -> EqSlotRole rt rs f

-- | Lift 'EqSlotRole' across one appended nominal role.
liftEqSlotRoleSnoc ::
    foreach (rs :: List Role) ->
    EqSlotRole rt (snocRole rs RNom) f ->
    EqSlotRole rt rs f
liftEqSlotRoleSnoc rs (EqSlotRole rp rty) = EqSlotRole (prefixTrans (rpSnoc rs) rp) rty

-- | Role checking of one constructor from 'RoleCons'.
roleConAt :: RoleCons rt rs cs -> Lookup cs j (MkCon slots) -> RoleSlots rt rs slots
roleConAt RCNil l = case l of {}
roleConAt (RCCons rslots _) LHere = rslots
roleConAt (RCCons _ rest) (LThere l) = roleConAt rest l

-- | Extract the 'SlotRole' of slot @k@ from 'RoleSlots'.
slotRoleLookup ::
    foreach (rs :: List Role) ->
    RoleSlots rt rs slots ->
    Lookup (slotsTys slots) k f ->
    SlotRole rt rs f
slotRoleLookup _ RSNil l = case l of {}
slotRoleLookup rs (RSEx rest) l = liftSlotRoleSnoc rs (slotRoleLookup (snocRole rs RNom) rest l)
slotRoleLookup rs (RSEq rl _ _) LHere = SlotRoleNom (prefixRefl rs) rl
slotRoleLookup rs (RSEq _ rr _) (LThere LHere) = SlotRoleNom (prefixRefl rs) rr
slotRoleLookup rs (RSEq _ _ rest) (LThere (LThere l)) = slotRoleLookup rs rest l
slotRoleLookup rs (RSField rf _) LHere = SlotRoleRep (prefixRefl rs) rf
slotRoleLookup rs (RSField _ rest) (LThere l) = slotRoleLookup rs rest l
slotRoleLookup rs (RSFieldR rf _) LHere = SlotRoleRep (prefixRefl rs) rf
slotRoleLookup rs (RSFieldR _ rest) (LThere l) = liftSlotRoleSnoc rs (slotRoleLookup (snocRole rs RNom) rest l)

-- | Extract the nominal 'EqSlotRole' of an equation slot from 'RoleSlots'.
eqSlotRole ::
    foreach (rs :: List Role) ->
    RoleSlots rt rs slots ->
    EqSlotAt slots k f ->
    EqSlotRole rt rs f
eqSlotRole _ RSNil e = case e of {}
eqSlotRole rs (RSEx rest) (EqSlotSkipEx e) = liftEqSlotRoleSnoc rs (eqSlotRole (snocRole rs RNom) rest e)
eqSlotRole rs (RSEq rl _ _) EqSlotL = EqSlotRole (prefixRefl rs) rl
eqSlotRole rs (RSEq _ rr _) EqSlotR = EqSlotRole (prefixRefl rs) rr
eqSlotRole rs (RSEq _ _ rest) (EqSlotSkipEq e) = eqSlotRole rs rest e
eqSlotRole rs (RSField _ rest) (EqSlotSkipField e) = eqSlotRole rs rest e
eqSlotRole rs (RSFieldR _ rest) (EqSlotSkipFieldR e) = liftEqSlotRoleSnoc rs (eqSlotRole (snocRole rs RNom) rest e)

-- | Position @p@ of two 'JoinArgsNom' erased type lists joins under 'ParNom'.
joinNomNthTys ::
    foreach (es1 :: List Ty) (es2 :: List Ty) (p :: Nat) ->
    JoinArgsNom (eraseTys es1) (eraseTys es2) ->
    JoinNom (eraseTy (nthTy es1 p)) (eraseTy (nthTy es2 p))
joinNomNthTys [] [] _ ANil2 = joinNomRefl
joinNomNthTys (_ : _) (_ : _) Zero (ACons2 j _) = j
joinNomNthTys (_ : es1) (_ : es2) (Succ p) (ACons2 _ ja) = joinNomNthTys es1 es2 p ja
joinNomNthTys [] (_ : _) _ ja = case ja of {}
joinNomNthTys (_ : _) [] _ ja = case ja of {}

-- | Extra-arg tail of 'joinRoleNthAppend'.
joinRoleNthAppendExtra ::
    foreach (sig :: Sig) (rt :: RoleTable) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (p :: Nat) (req :: Role) ->
    JoinRoleArgs sig rt [] (eraseTys ts1) (eraseTys ts2) ->
    JoinArgsNom (eraseTys es1) (eraseTys es2) ->
    JoinRole sig rt req (eraseTy (nthTy (appendTys ts1 es1) p)) (eraseTy (nthTy (appendTys ts2 es2) p))
joinRoleNthAppendExtra sig rt [] [] es1 es2 p req JRANil jb =
    joinRoleGe sig rt RNom req (eraseTy (nthTy es1 p)) (eraseTy (nthTy es2 p)) RGNom (JRNom (joinNomNthTys es1 es2 p jb))
joinRoleNthAppendExtra _ _ [] (_ : _) _ _ _ _ ja _ = case ja of {}
joinRoleNthAppendExtra _ _ (_ : _) [] _ _ _ _ ja _ = case ja of {}
joinRoleNthAppendExtra sig rt (t1 : _) (t2 : _) _ _ Zero req (JRAExtra j _) _ =
    joinRoleGe sig rt RNom req (eraseTy t1) (eraseTy t2) RGNom (JRNom j)
joinRoleNthAppendExtra sig rt (_ : ts1) (_ : ts2) es1 es2 (Succ p) req (JRAExtra _ ja) jb =
    joinRoleNthAppendExtra sig rt ts1 ts2 es1 es2 p req ja jb

-- | Position @p@ of two appended role-checked environments joins at demand @req@.
joinRoleNthAppend ::
    forall rsFull r.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (p :: Nat) (req :: Role) ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2) ->
    JoinArgsNom (eraseTys es1) (eraseTys es2) ->
    Prefix rs rsFull ->
    Lookup rsFull p r ->
    RoleGe r req ->
    JoinRole sig rt req (eraseTy (nthTy (appendTys ts1 es1) p)) (eraseTy (nthTy (appendTys ts2 es2) p))
joinRoleNthAppend sig rt _ [] [] es1 es2 p req JRANil jb _ _ _ =
    joinRoleGe sig rt RNom req (eraseTy (nthTy es1 p)) (eraseTy (nthTy es2 p)) RGNom (JRNom (joinNomNthTys es1 es2 p jb))
joinRoleNthAppend _ _ _ [] (_ : _) _ _ _ _ ja _ _ _ _ = case ja of {}
joinRoleNthAppend _ _ _ (_ : _) [] _ _ _ _ ja _ _ _ _ = case ja of {}
joinRoleNthAppend sig rt (r0 : _) (t1 : _) (t2 : _) _ _ Zero req (JRACons jr _) _ (PrefixCons _) LHere ge =
    joinRoleGe sig rt r0 req (eraseTy t1) (eraseTy t2) ge jr
joinRoleNthAppend sig rt (_ : rs) (_ : ts1) (_ : ts2) es1 es2 (Succ p) req (JRACons _ ja) jb (PrefixCons rp) (LThere l) ge =
    joinRoleNthAppend sig rt rs ts1 ts2 es1 es2 p req ja jb rp l ge
joinRoleNthAppend sig rt [] (t1 : _) (t2 : _) _ _ Zero req (JRAExtra j _) _ PrefixNil _ _ =
    joinRoleGe sig rt RNom req (eraseTy t1) (eraseTy t2) RGNom (JRNom j)
joinRoleNthAppend sig rt [] (_ : ts1) (_ : ts2) es1 es2 (Succ p) req (JRAExtra _ ja) jb PrefixNil _ _ =
    joinRoleNthAppendExtra sig rt ts1 ts2 es1 es2 p req ja jb

-- | Role-sound 'substParamsKind' over role-joinable parameters and nominally joinable telescope entries.
joinRoleSubstParamsKind ::
    forall rsFull.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (k :: Kind) ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2) ->
    JoinArgsNom (eraseTys es1) (eraseTys es2) ->
    Prefix rs rsFull ->
    RoleKind rt rsFull k ->
    JoinNom (eraseKind (substParamsKind (appendTys ts1 es1) k)) (eraseKind (substParamsKind (appendTys ts2 es2) k))
joinRoleSubstParamsKind _ _ _ _ _ _ _ KType _ _ _ RKType = joinNomRefl
joinRoleSubstParamsKind sig rt rs ts1 ts2 es1 es2 (KTy a) ja jb rp (RKTy ra) =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
        (Succ Zero)
        [UNom (eraseTy (substParams (appendTys ts1 es1) a))]
        [UNom (eraseTy (substParams (appendTys ts2 es2) a))]
        (ACons2 (joinNomNom (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 a RNom ja jb rp ra))) ANil2)

-- | Role-sound 'substParams' over role-joinable parameters and nominally joinable telescope entries.
joinRoleSubstParams ::
    forall rsFull.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (f :: Ty) (req :: Role) ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2) ->
    JoinArgsNom (eraseTys es1) (eraseTys es2) ->
    Prefix rs rsFull ->
    RoleTy rt rsFull f req ->
    JoinRole sig rt req (eraseTy (substParams (appendTys ts1 es1) f)) (eraseTy (substParams (appendTys ts2 es2) f))
joinRoleSubstParams _ _ _ _ _ _ _ _ RPhant _ _ _ _ = JRPhant
joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 f RNom ja jb rp rty = case rty of
    RTVar l ge -> case f of
        TVar p -> joinRoleNthAppend sig rt rs ts1 ts2 es1 es2 p RNom ja jb rp l ge
    RTArr ra rb -> case f of
        TArr a b ->
            JRNom
                ( joinNomNode
                    (Succ Zero)
                    Zero
                    [eraseTy (substParams (appendTys ts1 es1) a), eraseTy (substParams (appendTys ts1 es1) b)]
                    [eraseTy (substParams (appendTys ts2 es2) a), eraseTy (substParams (appendTys ts2 es2) b)]
                    ( ACons2
                        (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 a RNom ja jb rp ra))
                        (ACons2 (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 b RNom ja jb rp rb)) ANil2)
                    )
                )
    RTAll rk rb -> case f of
        TAll k b -> case shiftAppendTys Zero ts1 es1 of
            Refl -> case shiftAppendTys Zero ts2 es2 of
                Refl -> case eraseShiftTys Zero ts1 of
                    Refl -> case eraseShiftTys Zero ts2 of
                        Refl -> case eraseShiftTys Zero es1 of
                            Refl -> case eraseShiftTys Zero es2 of
                                Refl ->
                                    let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys ts1) (eraseTys ts2) ja)
                                        jb' = joinArgsNomShift Zero (eraseTys es1) (eraseTys es2) jb
                                     in JRNom
                                            ( joinNomNode
                                                (Succ (Succ Zero))
                                                Zero
                                                [eraseKind (substParamsKind (appendTys ts1 es1) k), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b))]
                                                [eraseKind (substParamsKind (appendTys ts2 es2) k), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b))]
                                                ( ACons2
                                                    (joinRoleSubstParamsKind sig rt rs ts1 ts2 es1 es2 k ja jb rp rk)
                                                    ( ACons2
                                                        ( joinNomBind
                                                            ( unJRNom
                                                                ( joinRoleSubstParams
                                                                    sig
                                                                    rt
                                                                    (RNom : rs)
                                                                    (TVar Zero : shiftTys Zero ts1)
                                                                    (TVar Zero : shiftTys Zero ts2)
                                                                    (shiftTys Zero es1)
                                                                    (shiftTys Zero es2)
                                                                    b
                                                                    RNom
                                                                    ja'
                                                                    jb'
                                                                    (PrefixCons rp)
                                                                    rb
                                                                )
                                                            )
                                                        )
                                                        ANil2
                                                    )
                                                )
                                            )
    RTPi ra rb -> case f of
        TPi a b -> case shiftAppendTys Zero ts1 es1 of
            Refl -> case shiftAppendTys Zero ts2 es2 of
                Refl -> case eraseShiftTys Zero ts1 of
                    Refl -> case eraseShiftTys Zero ts2 of
                        Refl -> case eraseShiftTys Zero es1 of
                            Refl -> case eraseShiftTys Zero es2 of
                                Refl ->
                                    let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys ts1) (eraseTys ts2) ja)
                                        jb' = joinArgsNomShift Zero (eraseTys es1) (eraseTys es2) jb
                                     in JRNom
                                            ( joinNomNode
                                                (Succ (Succ (Succ Zero)))
                                                Zero
                                                [eraseTy (substParams (appendTys ts1 es1) a), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b))]
                                                [eraseTy (substParams (appendTys ts2 es2) a), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b))]
                                                ( ACons2
                                                    (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 a RNom ja jb rp ra))
                                                    ( ACons2
                                                        ( joinNomBind
                                                            ( unJRNom
                                                                ( joinRoleSubstParams
                                                                    sig
                                                                    rt
                                                                    (RNom : rs)
                                                                    (TVar Zero : shiftTys Zero ts1)
                                                                    (TVar Zero : shiftTys Zero ts2)
                                                                    (shiftTys Zero es1)
                                                                    (shiftTys Zero es2)
                                                                    b
                                                                    RNom
                                                                    ja'
                                                                    jb'
                                                                    (PrefixCons rp)
                                                                    rb
                                                                )
                                                            )
                                                        )
                                                        ANil2
                                                    )
                                                )
                                            )
    RTCoArr r1 r2 rb -> case f of
        TCoArr t1 t2 b -> case shiftAppendTys Zero ts1 es1 of
            Refl -> case shiftAppendTys Zero ts2 es2 of
                Refl -> case eraseShiftTys Zero ts1 of
                    Refl -> case eraseShiftTys Zero ts2 of
                        Refl -> case eraseShiftTys Zero es1 of
                            Refl -> case eraseShiftTys Zero es2 of
                                Refl ->
                                    let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys ts1) (eraseTys ts2) ja)
                                        jb' = joinArgsNomShift Zero (eraseTys es1) (eraseTys es2) jb
                                     in JRNom
                                            ( joinNomNode
                                                (Succ (Succ (Succ (Succ Zero))))
                                                Zero
                                                [UNom (eraseTy (substParams (appendTys ts1 es1) t1)), UNom (eraseTy (substParams (appendTys ts1 es1) t2)), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b))]
                                                [UNom (eraseTy (substParams (appendTys ts2 es2) t1)), UNom (eraseTy (substParams (appendTys ts2 es2) t2)), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b))]
                                                ( ACons2
                                                    (joinNomNom (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 t1 RNom ja jb rp r1)))
                                                    ( ACons2
                                                        (joinNomNom (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 t2 RNom ja jb rp r2)))
                                                        ( ACons2
                                                            ( joinNomBind
                                                                ( unJRNom
                                                                    ( joinRoleSubstParams
                                                                        sig
                                                                        rt
                                                                        (RNom : rs)
                                                                        (TVar Zero : shiftTys Zero ts1)
                                                                        (TVar Zero : shiftTys Zero ts2)
                                                                        (shiftTys Zero es1)
                                                                        (shiftTys Zero es2)
                                                                        b
                                                                        RNom
                                                                        ja'
                                                                        jb'
                                                                        (PrefixCons rp)
                                                                        rb
                                                                    )
                                                                )
                                                            )
                                                            ANil2
                                                        )
                                                    )
                                                )
                                            )
    RTCon _ rargs -> case f of
        TCon d us ->
            JRNom
                ( joinNomNode
                    Zero
                    d
                    (eraseTys (substParamsList (appendTys ts1 es1) us))
                    (eraseTys (substParamsList (appendTys ts2 es2) us))
                    (joinRoleSubstParamsNomArgs sig rt rs ts1 ts2 es1 es2 us ja jb rp rargs)
                )
    RTPro _ rfs -> case f of
        TPro d i _ fs ->
            JRNom
                ( joinNomCon
                    d
                    i
                    (eraseTys (substParamsList (appendTys ts1 es1) fs))
                    (eraseTys (substParamsList (appendTys ts2 es2) fs))
                    (joinRoleSubstParamsNomTys sig rt rs ts1 ts2 es1 es2 fs ja jb rp rfs)
                )
joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 f RRep ja jb rp rty = case rty of
    RTVar l ge -> case f of
        TVar p -> joinRoleNthAppend sig rt rs ts1 ts2 es1 es2 p RRep ja jb rp l ge
    RTArr ra rb -> case f of
        TArr a b ->
            JRRep
                ( joinRepNodeSucc
                    sig
                    rt
                    Zero
                    Zero
                    [eraseTy (substParams (appendTys ts1 es1) a), eraseTy (substParams (appendTys ts1 es1) b)]
                    [eraseTy (substParams (appendTys ts2 es2) a), eraseTy (substParams (appendTys ts2 es2) b)]
                    ( ACons2
                        (unJRRep (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 a RRep ja jb rp ra))
                        (ACons2 (unJRRep (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 b RRep ja jb rp rb)) ANil2)
                    )
                )
    RTAll rk rb -> case f of
        TAll k b -> case shiftAppendTys Zero ts1 es1 of
            Refl -> case shiftAppendTys Zero ts2 es2 of
                Refl -> case eraseShiftTys Zero ts1 of
                    Refl -> case eraseShiftTys Zero ts2 of
                        Refl -> case eraseShiftTys Zero es1 of
                            Refl -> case eraseShiftTys Zero es2 of
                                Refl ->
                                    let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys ts1) (eraseTys ts2) ja)
                                        jb' = joinArgsNomShift Zero (eraseTys es1) (eraseTys es2) jb
                                     in JRRep
                                            ( joinRepNodeSucc
                                                sig
                                                rt
                                                (Succ Zero)
                                                Zero
                                                [eraseKind (substParamsKind (appendTys ts1 es1) k), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b))]
                                                [eraseKind (substParamsKind (appendTys ts2 es2) k), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b))]
                                                ( ACons2
                                                    ( joinNomToRep
                                                        sig
                                                        rt
                                                        (eraseKind (substParamsKind (appendTys ts1 es1) k))
                                                        (eraseKind (substParamsKind (appendTys ts2 es2) k))
                                                        (joinRoleSubstParamsKind sig rt rs ts1 ts2 es1 es2 k ja jb rp rk)
                                                    )
                                                    ( ACons2
                                                        ( joinRepBind
                                                            ( unJRRep
                                                                ( joinRoleSubstParams
                                                                    sig
                                                                    rt
                                                                    (RNom : rs)
                                                                    (TVar Zero : shiftTys Zero ts1)
                                                                    (TVar Zero : shiftTys Zero ts2)
                                                                    (shiftTys Zero es1)
                                                                    (shiftTys Zero es2)
                                                                    b
                                                                    RRep
                                                                    ja'
                                                                    jb'
                                                                    (PrefixCons rp)
                                                                    rb
                                                                )
                                                            )
                                                        )
                                                        ANil2
                                                    )
                                                )
                                            )
    RTPi ra rb -> case f of
        TPi a b -> case shiftAppendTys Zero ts1 es1 of
            Refl -> case shiftAppendTys Zero ts2 es2 of
                Refl -> case eraseShiftTys Zero ts1 of
                    Refl -> case eraseShiftTys Zero ts2 of
                        Refl -> case eraseShiftTys Zero es1 of
                            Refl -> case eraseShiftTys Zero es2 of
                                Refl ->
                                    let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys ts1) (eraseTys ts2) ja)
                                        jb' = joinArgsNomShift Zero (eraseTys es1) (eraseTys es2) jb
                                     in JRRep
                                            ( joinRepNodeSucc
                                                sig
                                                rt
                                                (Succ (Succ Zero))
                                                Zero
                                                [eraseTy (substParams (appendTys ts1 es1) a), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b))]
                                                [eraseTy (substParams (appendTys ts2 es2) a), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b))]
                                                ( ACons2
                                                    ( joinNomToRep
                                                        sig
                                                        rt
                                                        (eraseTy (substParams (appendTys ts1 es1) a))
                                                        (eraseTy (substParams (appendTys ts2 es2) a))
                                                        (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 a RNom ja jb rp ra))
                                                    )
                                                    ( ACons2
                                                        ( joinRepBind
                                                            ( unJRRep
                                                                ( joinRoleSubstParams
                                                                    sig
                                                                    rt
                                                                    (RNom : rs)
                                                                    (TVar Zero : shiftTys Zero ts1)
                                                                    (TVar Zero : shiftTys Zero ts2)
                                                                    (shiftTys Zero es1)
                                                                    (shiftTys Zero es2)
                                                                    b
                                                                    RRep
                                                                    ja'
                                                                    jb'
                                                                    (PrefixCons rp)
                                                                    rb
                                                                )
                                                            )
                                                        )
                                                        ANil2
                                                    )
                                                )
                                            )
    RTCoArr r1 r2 rb -> case f of
        TCoArr t1 t2 b -> case shiftAppendTys Zero ts1 es1 of
            Refl -> case shiftAppendTys Zero ts2 es2 of
                Refl -> case eraseShiftTys Zero ts1 of
                    Refl -> case eraseShiftTys Zero ts2 of
                        Refl -> case eraseShiftTys Zero es1 of
                            Refl -> case eraseShiftTys Zero es2 of
                                Refl ->
                                    let ja' = JRACons (JRNom joinNomRefl) (joinRoleArgsShift sig rt Zero rs (eraseTys ts1) (eraseTys ts2) ja)
                                        jb' = joinArgsNomShift Zero (eraseTys es1) (eraseTys es2) jb
                                     in JRRep
                                            ( joinRepNodeSucc
                                                sig
                                                rt
                                                (Succ (Succ (Succ Zero)))
                                                Zero
                                                [UNom (eraseTy (substParams (appendTys ts1 es1) t1)), UNom (eraseTy (substParams (appendTys ts1 es1) t2)), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b))]
                                                [UNom (eraseTy (substParams (appendTys ts2 es2) t1)), UNom (eraseTy (substParams (appendTys ts2 es2) t2)), UBind (eraseTy (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b))]
                                                ( ACons2
                                                    (joinRepNom (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 t1 RNom ja jb rp r1)))
                                                    ( ACons2
                                                        (joinRepNom (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 t2 RNom ja jb rp r2)))
                                                        ( ACons2
                                                            ( joinRepBind
                                                                ( unJRRep
                                                                    ( joinRoleSubstParams
                                                                        sig
                                                                        rt
                                                                        (RNom : rs)
                                                                        (TVar Zero : shiftTys Zero ts1)
                                                                        (TVar Zero : shiftTys Zero ts2)
                                                                        (shiftTys Zero es1)
                                                                        (shiftTys Zero es2)
                                                                        b
                                                                        RRep
                                                                        ja'
                                                                        jb'
                                                                        (PrefixCons rp)
                                                                        rb
                                                                    )
                                                                )
                                                            )
                                                            ANil2
                                                        )
                                                    )
                                                )
                                            )
    RTCon l rargs -> case f of
        TCon d us -> case rolesOfLookup rt l of
            Refl ->
                JRRep
                    ( joinRepCon
                        sig
                        rt
                        d
                        (eraseTys (substParamsList (appendTys ts1 es1) us))
                        (eraseTys (substParamsList (appendTys ts2 es2) us))
                        (joinRoleSubstParamsRepArgs sig rt rs ts1 ts2 es1 es2 us (rolesOf rt d) ja jb rp rargs)
                    )
    RTPro _ rfs -> case f of
        TPro d i _ fs ->
            JRRep
                ( joinNomToRep
                    sig
                    rt
                    (UCon d i (eraseTys (substParamsList (appendTys ts1 es1) fs)))
                    (UCon d i (eraseTys (substParamsList (appendTys ts2 es2) fs)))
                    ( joinNomCon
                        d
                        i
                        (eraseTys (substParamsList (appendTys ts1 es1) fs))
                        (eraseTys (substParamsList (appendTys ts2 es2) fs))
                        (joinRoleSubstParamsNomTys sig rt rs ts1 ts2 es1 es2 fs ja jb rp rfs)
                    )
                )

-- | 'joinRoleSubstParams' on 'RoleArgs' at 'RNom' demand.
joinRoleSubstParamsNomArgs ::
    forall rsFull drs.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (us :: List Ty) ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2) ->
    JoinArgsNom (eraseTys es1) (eraseTys es2) ->
    Prefix rs rsFull ->
    RoleArgs rt rsFull us drs RNom ->
    JoinArgsNom (eraseTys (substParamsList (appendTys ts1 es1) us)) (eraseTys (substParamsList (appendTys ts2 es2) us))
joinRoleSubstParamsNomArgs _ _ _ _ _ _ _ [] _ _ _ RANil = ANil2
joinRoleSubstParamsNomArgs sig rt rs ts1 ts2 es1 es2 (u : us) ja jb rp (RACons ru rest) =
    ACons2
        (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 u RNom ja jb rp ru))
        (joinRoleSubstParamsNomArgs sig rt rs ts1 ts2 es1 es2 us ja jb rp rest)

-- | 'joinRoleSubstParams' on 'RoleArgs' at 'RRep' demand.
joinRoleSubstParamsRepArgs ::
    forall rsFull.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (us :: List Ty) (drs :: List Role) ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2) ->
    JoinArgsNom (eraseTys es1) (eraseTys es2) ->
    Prefix rs rsFull ->
    RoleArgs rt rsFull us drs RRep ->
    JoinRoleArgs sig rt drs (eraseTys (substParamsList (appendTys ts1 es1) us)) (eraseTys (substParamsList (appendTys ts2 es2) us))
joinRoleSubstParamsRepArgs _ _ _ _ _ _ _ [] [] _ _ _ RANil = JRANil
joinRoleSubstParamsRepArgs sig rt rs ts1 ts2 es1 es2 (u : us) (r : drs) ja jb rp (RACons ru rest) =
    JRACons
        (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 u r ja jb rp ru)
        (joinRoleSubstParamsRepArgs sig rt rs ts1 ts2 es1 es2 us drs ja jb rp rest)

-- | 'joinRoleSubstParams' on 'RoleTys' at 'RNom' demand.
joinRoleSubstParamsNomTys ::
    forall rsFull.
    foreach (sig :: Sig) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (us :: List Ty) ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2) ->
    JoinArgsNom (eraseTys es1) (eraseTys es2) ->
    Prefix rs rsFull ->
    RoleTys rt rsFull us RNom ->
    JoinArgsNom (eraseTys (substParamsList (appendTys ts1 es1) us)) (eraseTys (substParamsList (appendTys ts2 es2) us))
joinRoleSubstParamsNomTys _ _ _ _ _ _ _ [] _ _ _ RTysNil = ANil2
joinRoleSubstParamsNomTys sig rt rs ts1 ts2 es1 es2 (u : us) ja jb rp (RTysCons ru rest) =
    ACons2
        (unJRNom (joinRoleSubstParams sig rt rs ts1 ts2 es1 es2 u RNom ja jb rp ru))
        (joinRoleSubstParamsNomTys sig rt rs ts1 ts2 es1 es2 us ja jb rp rest)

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
    Is2 ts1 ts2 -> joinNomNode Zero d (eraseTys ts1) (eraseTys ts2) (completeNArgs sig rt g kos ws lr nc cs)
completeN sig rt g (CoPro d i _ kos) ws lr nc (CPro cs) = case coEndsArgs sig g kos cs of
    Is2 fs1 fs2 -> joinNomCon d i (eraseTys fs1) (eraseTys fs2) (completeNArgs sig rt g kos ws lr nc cs)
completeN sig _ _ (CoStep e e') _ _ _ (CStep st _) = case eraseReflect e' of
    Refl -> joinNomStep (stepParNom sig e st)
completeN sig rt g (CoNth k co) ws lr nc (CNthCon c l1 l2) = case coEnds sig g co c of
    Is2 u1 u2 -> case conArgs (Is u1) of
        Is ts1 -> case conArgs (Is u2) of
            Is ts2 -> case nodeJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt g co ws lr nc c) of
                NodeJoinNom ja -> case lookupErase l1 of
                    Refl -> case lookupErase l2 of
                        Refl -> joinNomNth ja k
completeN sig rt g (CoNth k co) ws lr nc (CNthPro c l1 l2) = case coEnds sig g co c of
    Is2 u1 u2 -> case proArgs (Is u1) of
        Is ts1 -> case proArgs (Is u2) of
            Is ts2 -> case conJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt g co ws lr nc c) of
                ConJoinNom ja -> case lookupErase l1 of
                    Refl -> case lookupErase l2 of
                        Refl -> joinNomNth ja k
completeN sig rt g (CoField j _ xs kos es co) ws lr nc (CField c ld lc lf nt _) = case coEnds sig g co c of
    Is2 u1 u2 -> case conArgs (Is u1) of
        Is ts1 -> case conArgs (Is u2) of
            Is ts2 -> case slotVal sig ld lc lf of
                Is2 slots f -> case nodeJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt g co ws lr nc c) of
                    NodeJoinNom ja ->
                        case eraseSubstParams (appendTys ts1 (envTys slots xs es)) f nt of
                            Refl -> case eraseSubstParams (appendTys ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es))) f nt of
                                Refl -> case eraseAppendTys ts1 (envTys slots xs es) of
                                    Refl -> case eraseAppendTys ts2 (envTys slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es)) of
                                        Refl -> case eraseEnvTysPush slots j co xs Zero kos es xs kos es of
                                            Refl ->
                                                let esU = eraseTys (envTys slots xs es)
                                                 in joinNomSubstParamsU
                                                        (appendUs (eraseTys ts1) esU)
                                                        (appendUs (eraseTys ts2) esU)
                                                        (eraseTy f)
                                                        (joinArgsNomAppend ja (joinArgsNomRefl esU))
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
completeN sig rt g (CoFieldR j _ xs kos es rco) ws lr nc (CFieldR r ld lc eqs _ _) =
    completeFieldNom sig rt g j xs kos es rco ws lr nc r ld lc eqs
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

-- | Nominal completeness helper for 'CFieldR' (equation slot extraction from a representational coercion).
completeFieldNom ::
    forall d ks cs slots k f ts1 ts2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (j :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    RCoHas sig g rco (TCon d ts1) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    EqSlotAt slots k f ->
    JoinNom
        (eraseTy (substParams (appendTys ts1 (envTys slots xs es)) f))
        (eraseTy (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f))
completeFieldNom sig rt g j xs kos es rco ws lr@(MkLeastRoles rsig _) nc d ld lc eqs = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case conParts (Is u1) of
        ConParts d' ts1 -> case conArgs (Is u2) of
            Is ts2 -> case slotVal sig ld lc (eqSlotLookup eqs) of
                Is2 slots f -> case rolesDeclAt rsig ld of
                    RolesDeclAt lrs _ rcons -> case rolesOfLookup rt lrs of
                        Refl ->
                            case nodeJoinRepData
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
                                    case eraseEnvTysPushR slots j rco xs Zero kos es xs kos es of
                                        Refl ->
                                            let jb = joinArgsNomRefl (eraseTys (envTys slots xs es))
                                             in case eqSlotRole (rolesOf rt d') (roleConAt rcons lc) eqs of
                                                    EqSlotRole rp rty ->
                                                        unJRNom
                                                            ( joinRoleSubstParams
                                                                sig
                                                                rt
                                                                (rolesOf rt d')
                                                                ts1
                                                                ts2
                                                                (envTys slots xs es)
                                                                (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))
                                                                f
                                                                RNom
                                                                jaParams
                                                                jb
                                                                rp
                                                                rty
                                                            )

-- | Representational completeness helper for 'RCField'.
completeFieldRep ::
    forall d ks cs slots k f ts1 ts2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (j :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    RCoHas sig g rco (TCon d ts1) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    Lookup (slotsTys slots) k f ->
    JoinRep
        sig
        rt
        (eraseTy (substParams (appendTys ts1 (envTys slots xs es)) f))
        (eraseTy (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f))
completeFieldRep sig rt g j xs kos es rco ws lr@(MkLeastRoles rsig _) nc d ld lc lf = case rcoEnds sig g rco d of
    Is2 u1 u2 -> case conParts (Is u1) of
        ConParts d' ts1 -> case conArgs (Is u2) of
            Is ts2 -> case slotVal sig ld lc lf of
                Is2 slots f -> case rolesDeclAt rsig ld of
                    RolesDeclAt lrs _ rcons -> case rolesOfLookup rt lrs of
                        Refl ->
                            case nodeJoinRepData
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
                                    case eraseEnvTysPushR slots j rco xs Zero kos es xs kos es of
                                        Refl ->
                                            let es1 = envTys slots xs es
                                                es2 = envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                jb = joinArgsNomRefl (eraseTys es1)
                                             in case slotRoleLookup (rolesOf rt d') (roleConAt rcons lc) lf of
                                                    SlotRoleRep rp rty ->
                                                        unJRRep
                                                            ( joinRoleSubstParams
                                                                sig
                                                                rt
                                                                (rolesOf rt d')
                                                                ts1
                                                                ts2
                                                                es1
                                                                es2
                                                                f
                                                                RRep
                                                                jaParams
                                                                jb
                                                                rp
                                                                rty
                                                            )
                                                    SlotRoleNom rp rty ->
                                                        joinNomToRep
                                                            sig
                                                            rt
                                                            (eraseTy (substParams (appendTys ts1 es1) f))
                                                            (eraseTy (substParams (appendTys ts2 es2) f))
                                                            ( unJRNom
                                                                ( joinRoleSubstParams
                                                                    sig
                                                                    rt
                                                                    (rolesOf rt d')
                                                                    ts1
                                                                    ts2
                                                                    es1
                                                                    es2
                                                                    f
                                                                    RNom
                                                                    jaParams
                                                                    jb
                                                                    rp
                                                                    rty
                                                                )
                                                            )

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
completeR sig rt _ (RCoNew d ts) ws _ _ (RCNew ld _) = case lookupVal sig ld of
    Is decl -> case decl of
        MkNewDecl _ rep -> case wfNewAt ws ld of
            WfNew _ _ nt -> case eraseSubstParams ts rep nt of
                Refl -> joinRepStep (PRNew ld (parRoleArgsRefl sig rt (rolesOf rt d) (eraseTys ts)))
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
completeR sig rt g (RCoCon d rargs) ws lr@(MkLeastRoles _ rmin) nc (RCCon rsig' l' args) =
    case rcoArgsEnds sig g rargs args of
        Is2 ts1 ts2 ->
            joinRepCon
                sig
                rt
                d
                (eraseTys ts1)
                (eraseTys ts2)
                (completeRArgs sig rt g (rolesOf rt d) rargs ws lr nc (roleTableLeLookup rt d (rmin rsig') l') args)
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
                                Refl -> joinRepSubst sig rt Zero (UNode Zero Zero []) (eraseTy b1) (eraseTy b2) (bindJoinRep jb)
completeR sig rt g (RCoField j _ xs kos es rco) ws lr nc (RCField d ld lc lf _ _) =
    completeFieldRep sig rt g j xs kos es rco ws lr nc d ld lc lf

-- | 'completeR' on the role-tagged arguments of 'RCoCon'.
completeRArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rs :: List Role) (rargs :: List RArg) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    RolesLe rs rs' ->
    RCoArgs sig g rargs rs' ts1 ts2 ->
    JoinRoleArgs sig rt rs (eraseTys ts1) (eraseTys ts2)
completeRArgs _ _ _ [] [] _ _ _ ListLENil RCoArgsNil = JRANil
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

-- | Result of 'closedCon': the right type is an application of the same type constructor.
type JoinCon :: Nat -> Ty -> Type
data JoinCon d t2 where
    JoinCon :: JoinCon d (TCon d ts2)

-- | Consistency for datatype heads under closed nominal coercions (given inferred roles).
closedConWith ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (co :: Co) ->
    CoHas sig [] co (TCon d ts1) t2 ->
    HasKind sig [] t2 KType ->
    JoinCon d t2
closedConWith sig rt ws lr co dco kt2 = case coEnds sig [] co dco of
    Is2 u1 u2 -> case conParts (Is u1) of
        ConParts _ ts1 -> case kt2 of
            KVarT l -> case l of {}
            KArr _ _ -> case u2 of
                TArr a b -> case nodeJoinNom (eraseTys ts1) [eraseTy a, eraseTy b] (completeN sig rt [] co ws lr NCNil dco) of {}
            KAll _ _ -> case u2 of
                TAll k b -> case nodeJoinNom (eraseTys ts1) [eraseKind k, UBind (eraseTy b)] (completeN sig rt [] co ws lr NCNil dco) of {}
            KPi _ _ -> case u2 of
                TPi a b -> case nodeJoinNom (eraseTys ts1) [eraseTy a, UBind (eraseTy b)] (completeN sig rt [] co ws lr NCNil dco) of {}
            KCoArr _ _ _ -> case u2 of
                TCoArr x1 x2 b -> case nodeJoinNom (eraseTys ts1) [UNom (eraseTy x1), UNom (eraseTy x2), UBind (eraseTy b)] (completeN sig rt [] co ws lr NCNil dco) of {}
            KCon _ _ -> case u2 of
                TCon _ ts2 -> case nodeJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt [] co ws lr NCNil dco) of
                    NodeJoinNom _ -> JoinCon
            KNew _ _ -> case u2 of
                TCon _ ts2 -> case nodeJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt [] co ws lr NCNil dco) of
                    NodeJoinNom _ -> JoinCon

-- | Consistency for datatype heads under closed nominal coercions.
closedCon ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TCon d ts1) t2 ->
    HasKind sig [] t2 KType ->
    JoinCon d t2
closedCon sig ws co dco kt2 = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> closedConWith sig rt ws lr co dco kt2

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

-- | Compute the erased outer shape of a 'TyHead'.
headForm :: foreach (t :: Ty) -> TyHead t h -> HeadForm h (eraseTy t)
headForm (TArr a b) THArr = HFNode NTArr (Is [eraseTy a, eraseTy b])
headForm (TAll k b) THAll = HFNode NTAll (Is [eraseKind k, UBind (eraseTy b)])
headForm (TPi a b) THPi = HFNode NTPi (Is [eraseTy a, UBind (eraseTy b)])
headForm (TCoArr t1 t2 b) THCoArr = HFNode NTCoArr (Is [UNom (eraseTy t1), UNom (eraseTy t2), UBind (eraseTy b)])
headForm (TCon _ ts) THCon = HFNode NTCon (Is (eraseTys ts))
headForm (TPro _ _ _ fs) THPro = HFPro (Is (eraseTys fs))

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
    HFPro (Is as1) -> case headForm t2 h2 of
        HFNode _ (Is as2) -> nodeNotConNom as2 as1 (joinNomSym j)
        HFPro _ -> neqIrrefl neq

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
        ApartCon neq -> case conArgs (Is u1) of
            Is ts1 -> case conArgs (Is u2) of
                Is ts2 -> case nodeJoinNom (eraseTys ts1) (eraseTys ts2) (completeN sig rt [] co ws lr NCNil dco) of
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

-- | Two kinds have the same outer constructor ('KType' or 'KTy').
type SameKindTag :: Kind -> Kind -> Type
data SameKindTag k1 k2 where
    SKType :: SameKindTag KType KType
    SKTy :: SameKindTag (KTy a1) (KTy a2)

-- | Extract 'SameKindTag' from representational joinability of erased kinds.
sameKindTagFromJoin ::
    foreach (sig :: Sig) (rt :: RoleTable) (k1 :: Kind) (k2 :: Kind) ->
    JoinRep sig rt (eraseKind k1) (eraseKind k2) ->
    SameKindTag k1 k2
sameKindTagFromJoin _ _ KType KType _ = SKType
sameKindTagFromJoin _ _ (KTy _) (KTy _) _ = SKTy
sameKindTagFromJoin sig rt KType (KTy a2) jk =
    case nodeJoinRepSucc sig rt [] [UNom (eraseTy a2)] jk of {}
sameKindTagFromJoin sig rt (KTy a1) KType jk =
    case nodeJoinRepSucc sig rt [UNom (eraseTy a1)] [] jk of {}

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
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    Lookup sig d1 (MkDecl ks1 cs1) ->
    Lookup sig d2 (MkDecl ks2 cs2) ->
    RCoHas sig [] rco (TCon d1 ts1) (TCon d2 ts2) ->
    d1 :~: d2
rClosedDataEq sig rt rco ws lr l1 l2 c = case rcoEnds sig [] rco c of
    Is2 u1 u2 -> case conParts (Is u1) of
        ConParts d1 ts1 -> case conParts (Is u2) of
            ConParts d2 ts2 ->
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

-- | An algebraic datatype is not representationally equal to an arrow type.
rClosedDataNotArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (TCon d ts) (TArr a b) ->
    r
rClosedDataNotArr sig rt rco d ts a b ws lr ld c =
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
    RCoHas sig [] rco (TCon d ts) (TAll k b) ->
    r
rClosedDataNotAll sig rt rco d ts k b ws lr ld c =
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
    RCoHas sig [] rco (TCon d ts) (TPi a b) ->
    r
rClosedDataNotPi sig rt rco d ts a b ws lr ld c =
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
    RCoHas sig [] rco (TCon d ts) (TCoArr t1 t2 b) ->
    r
rClosedDataNotCoArr sig rt rco d ts t1 t2 b ws lr ld c =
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
