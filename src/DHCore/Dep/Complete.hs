{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Completeness of the parallel rewrite relation for nominal and
representational coercions (Eisenberg's thesis, section 5.10.3, Lemma C.62),
and head-consistency corollaries (section 5.10.4, Lemma C.72). See
Note [Parallel reduction] in "DHCore.Dep.Par", Note [Erased terms] in
"DHCore.Dep.Erase", and Note [Nominal joinability].
-}
module DHCore.Dep.Complete (
    NomJoin (..),
    NomJoinArgs (..),
    njToJoin (..),
    completeN (..),
    completeR (..),
    proIndex (..),
    rClosedAllKind (..),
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

import DHCore.Dep.Agree (IdxForm (..), IdxForms (..), Rigid (..), envTysFromAppend, kindIdx, reflectIdx)
import DHCore.Dep.Context (
    Got (..),
    IsTy (..),
    IsTy2 (..),
    IsTys (..),
    IsTys2 (..),
    NoCoer (..),
    RolesDeclAt (..),
    RolesNewAt (..),
    allBody,
    arrDom,
    arrResult,
    coArrBody,
    coArrL,
    coArrR,
    coEnds,
    coEndsArgs,
    conArgs,
    eqSlotLookup,
    fieldVal,
    lookupVal,
    noCoerLookup,
    piBody,
    piDom,
    proArgs,
    rcoArgsEnds,
    rcoEnds,
    rolesDeclAt,
    rolesNewAt,
 )
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..))
import DHCore.Dep.Erase
import DHCore.Dep.Par
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), NotPhant (..), RolesLe (..), inferLeastRoles, notPhantGe, roleTableLeLookup, rolesOfLookup)
import DHCore.Dep.Sig (Decl (..), FoField (..), FoFields (..), Role (..), RoleTable, envTys (..), envTysFrom (..), rolesOf (..), slotOrder (..), slotsTys (..), snocRole (..))
import DHCore.Dep.StepLemmas (shiftAppendTys)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Untyped
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Nominal joinability]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Under phantom-argument erasure and newtype unfolding, a plain 'Join' on
@TCon d ts@ loses the non-erased structure of phantom parameters and cannot
decompose a newtype application. Nominal coercions ('CoHas') still admit
'CNthCon' at every parameter of every type constructor (including phantom
parameters and newtypes) and 'CField' at every algebraic datatype.

'NomJoin' combines the head structure of 'DHCore.Dep.Agree.Agree' with 'Join'
on index forms ('NJIdx'): rigid types stay identical, 'TCon' and 'TPro'
relate pointwise on all arguments ('NJCon', 'NJPro'), and index forms carry a
'Join' proof of their erasures. Converting 'NomJoin' to 'Join' ('njToJoin')
feeds 'RCSub' into 'completeR', while 'CNthCon' and 'CField' project directly
out of 'NJCon'.
-}

-- | Structural agreement with 'Join' on index forms. See Note [Nominal joinability].
type NomJoin :: NewDefs -> RoleTable -> Ty -> Ty -> Type
data NomJoin defs rt t1 t2 where
    NJRigid :: Rigid t -> NomJoin defs rt t t
    NJCon :: NomJoinArgs defs rt ts1 ts2 -> NomJoin defs rt (TCon d ts1) (TCon d ts2)
    NJPro :: NomJoinArgs defs rt ts1 ts2 -> NomJoin defs rt (TPro d i ts1) (TPro d i ts2)
    NJIdx ::
        IdxForm t1 ->
        IdxForm t2 ->
        Join defs (eraseTy rt t1) (eraseTy rt t2) ->
        NomJoin defs rt t1 t2

-- | 'NomJoin' on each pair of types in two lists.
type NomJoinArgs :: NewDefs -> RoleTable -> List Ty -> List Ty -> Type
data NomJoinArgs defs rt ts1 ts2 where
    NJANil :: NomJoinArgs defs rt [] []
    NJACons :: NomJoin defs rt t1 t2 -> NomJoinArgs defs rt ts1 ts2 -> NomJoinArgs defs rt (t1 : ts1) (t2 : ts2)

-- | Reflexivity of 'NomJoin'.
njRefl :: foreach (t :: Ty) -> NomJoin defs rt t t
njRefl (TVar _) = NJIdx IxVar IxVar joinRefl
njRefl (TArr _ _) = NJRigid RigArr
njRefl (TAll _ _) = NJRigid RigAll
njRefl (TPi _ _) = NJRigid RigPi
njRefl (TCoArr _ _ _) = NJRigid RigCoArr
njRefl (TCon _ ts) = NJCon (njArgsRefl ts)
njRefl (TPro _ _ ts) = NJPro (njArgsRefl ts)
njRefl (TTm _) = NJIdx IxTm IxTm joinRefl

-- | Reflexivity of 'NomJoinArgs'.
njArgsRefl :: foreach (ts :: List Ty) -> NomJoinArgs defs rt ts ts
njArgsRefl [] = NJANil
njArgsRefl (t : ts) = NJACons (njRefl t) (njArgsRefl ts)

-- | Symmetry of 'NomJoin'.
njSym :: NomJoin defs rt t1 t2 -> NomJoin defs rt t2 t1
njSym (NJRigid r) = NJRigid r
njSym (NJCon as) = NJCon (njArgsSym as)
njSym (NJPro as) = NJPro (njArgsSym as)
njSym (NJIdx f1 f2 j) = NJIdx f2 f1 (joinSym j)

-- | Symmetry of 'NomJoinArgs'.
njArgsSym :: NomJoinArgs defs rt ts1 ts2 -> NomJoinArgs defs rt ts2 ts1
njArgsSym NJANil = NJANil
njArgsSym (NJACons a as) = NJACons (njSym a) (njArgsSym as)

-- | A type related by 'NomJoin' to an index form is an index form.
njIdxFrom :: NomJoin defs rt t1 t2 -> IdxForm t2 -> IdxForm t1
njIdxFrom (NJRigid _) f = f
njIdxFrom (NJCon _) f = case f of {}
njIdxFrom (NJPro as) (IxPro fs) = IxPro (njIdxFroms as fs)
njIdxFrom (NJIdx f1 _ _) _ = f1

-- | 'njIdxFrom' on lists.
njIdxFroms :: NomJoinArgs defs rt ts1 ts2 -> IdxForms ts2 -> IdxForms ts1
njIdxFroms NJANil IxNil = IxNil
njIdxFroms (NJACons a as) (IxCons f fs) = IxCons (njIdxFrom a f) (njIdxFroms as fs)

-- | Convert 'NomJoin' to 'Join' on erased terms.
njToJoin ::
    foreach (defs :: NewDefs) (rt :: RoleTable) (t1 :: Ty) (t2 :: Ty) ->
    NomJoin defs rt t1 t2 ->
    Join defs (eraseTy rt t1) (eraseTy rt t2)
njToJoin defs rt t1 t2 nj = case nj of
    NJRigid _ -> joinRefl
    NJCon as -> case conArgs (IsTy t1) of
        IsTys ts1 Refl -> case conArgs (IsTy t2) of
            IsTys ts2 Refl -> case conParts (IsTy t1) of
                ConParts d _ Refl ->
                    joinNode
                        defs
                        Zero
                        d
                        (eraseRoleArgs rt (rolesOf rt d) ts1)
                        (eraseRoleArgs rt (rolesOf rt d) ts2)
                        (njArgsToRoleJoin defs rt (rolesOf rt d) ts1 ts2 as)
    NJPro as -> case proParts (IsTy t1) of
        ProParts d i ts1 Refl -> case proArgs (IsTy t2) of
            IsTys ts2 Refl ->
                joinConArgs defs d i (eraseTys rt ts1) (eraseTys rt ts2) (njArgsToJoin defs rt ts1 ts2 as)
    NJIdx _ _ j -> j

-- | Retained parts of @TCon d ts@.
type ConParts :: Ty -> Type
data ConParts t where
    ConParts :: foreach (d :: Nat) (ts :: List Ty) -> t :~: TCon d ts -> ConParts t

-- | Extract @d@ and @ts@ of @TCon d ts@.
conParts :: forall d ts. IsTy (TCon d ts) -> ConParts (TCon d ts)
conParts (IsTy (TCon d' ts')) = ConParts d' ts' Refl

-- | Retained parts of @TPro d i ts@.
type ProParts :: Ty -> Type
data ProParts t where
    ProParts :: foreach (d :: Nat) (i :: Nat) (ts :: List Ty) -> t :~: TPro d i ts -> ProParts t

-- | Extract @d@, @i@ and @ts@ of @TPro d i ts@.
proParts :: forall d i ts. IsTy (TPro d i ts) -> ProParts (TPro d i ts)
proParts (IsTy (TPro d' i' ts')) = ProParts d' i' ts' Refl

-- | Convert 'NomJoinArgs' to 'JoinArgs' on 'eraseTys'.
njArgsToJoin ::
    foreach (defs :: NewDefs) (rt :: RoleTable) (ts1 :: List Ty) (ts2 :: List Ty) ->
    NomJoinArgs defs rt ts1 ts2 ->
    JoinArgs defs (eraseTys rt ts1) (eraseTys rt ts2)
njArgsToJoin _ _ [] [] NJANil = JANil
njArgsToJoin defs rt (t1 : ts1) (t2 : ts2) (NJACons a as) =
    JACons (njToJoin defs rt t1 t2 a) (njArgsToJoin defs rt ts1 ts2 as)

-- | Convert 'NomJoinArgs' to 'JoinArgs' on 'eraseRoleArgs'.
njArgsToRoleJoin ::
    foreach (defs :: NewDefs) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) ->
    NomJoinArgs defs rt ts1 ts2 ->
    JoinArgs defs (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2)
njArgsToRoleJoin _ _ _ [] [] NJANil = JANil
njArgsToRoleJoin defs rt [] (t1 : ts1) (t2 : ts2) (NJACons a as) =
    JACons (njToJoin defs rt t1 t2 a) (njArgsToJoin defs rt ts1 ts2 as)
njArgsToRoleJoin defs rt (RPhant : rs) (_ : ts1) (_ : ts2) (NJACons _ as) =
    JACons joinRefl (njArgsToRoleJoin defs rt rs ts1 ts2 as)
njArgsToRoleJoin defs rt (RRep : rs) (t1 : ts1) (t2 : ts2) (NJACons a as) =
    JACons (njToJoin defs rt t1 t2 a) (njArgsToRoleJoin defs rt rs ts1 ts2 as)
njArgsToRoleJoin defs rt (RNom : rs) (t1 : ts1) (t2 : ts2) (NJACons a as) =
    JACons (njToJoin defs rt t1 t2 a) (njArgsToRoleJoin defs rt rs ts1 ts2 as)

-- | Transitivity of 'NomJoin'.
njTrans ::
    foreach (defs :: NewDefs) (rt :: RoleTable) (t1 :: Ty) (t2 :: Ty) (t3 :: Ty) ->
    NomJoin defs rt t1 t2 ->
    NomJoin defs rt t2 t3 ->
    NomJoin defs rt t1 t3
njTrans defs rt t1 t2 t3 nj1 nj2 = case nj1 of
    NJRigid _ -> nj2
    NJCon as -> case nj2 of
        NJCon bs -> case conArgs (IsTy t1) of
            IsTys ts1 Refl -> case conArgs (IsTy t2) of
                IsTys ts2 Refl -> case conArgs (IsTy t3) of
                    IsTys ts3 Refl -> NJCon (njArgsTrans defs rt ts1 ts2 ts3 as bs)
        NJIdx f _ _ -> case f of {}
        NJRigid r -> case r of {}
    NJPro as -> case nj2 of
        NJPro bs -> case proArgs (IsTy t1) of
            IsTys ts1 Refl -> case proArgs (IsTy t2) of
                IsTys ts2 Refl -> case proArgs (IsTy t3) of
                    IsTys ts3 Refl -> NJPro (njArgsTrans defs rt ts1 ts2 ts3 as bs)
        NJIdx f2 f3 j2 ->
            NJIdx (njIdxFrom (NJPro as) f2) f3 (joinTrans defs (eraseTy rt t2) (njToJoin defs rt t1 t2 (NJPro as)) j2)
        NJRigid r -> case r of {}
    NJIdx f1 f2 j1 -> case nj2 of
        NJRigid _ -> nj1
        NJPro bs ->
            NJIdx f1 (njIdxFrom (njSym (NJPro bs)) f2) (joinTrans defs (eraseTy rt t2) j1 (njToJoin defs rt t2 t3 (NJPro bs)))
        NJIdx _ f3 j2 ->
            NJIdx f1 f3 (joinTrans defs (eraseTy rt t2) j1 j2)
        NJCon _ -> case f2 of {}

-- | Transitivity of 'NomJoinArgs'.
njArgsTrans ::
    foreach (defs :: NewDefs) (rt :: RoleTable) (ts1 :: List Ty) (ts2 :: List Ty) (ts3 :: List Ty) ->
    NomJoinArgs defs rt ts1 ts2 ->
    NomJoinArgs defs rt ts2 ts3 ->
    NomJoinArgs defs rt ts1 ts3
njArgsTrans _ _ [] [] [] NJANil NJANil = NJANil
njArgsTrans defs rt (t1 : ts1) (t2 : ts2) (t3 : ts3) (NJACons a as) (NJACons b bs) =
    NJACons (njTrans defs rt t1 t2 t3 a b) (njArgsTrans defs rt ts1 ts2 ts3 as bs)

-- | Project one position of 'NomJoinArgs'.
njAt :: NomJoinArgs defs rt ts1 ts2 -> Lookup ts1 k t1 -> Lookup ts2 k t2 -> NomJoin defs rt t1 t2
njAt (NJACons a _) Here Here = a
njAt NJANil l _ = case l of {}
njAt (NJACons _ as) (There l1) (There l2) = njAt as l1 l2

-- | Project one position of 'IdxForms'.
idxAt :: IdxForms ts -> Lookup ts k t -> IdxForm t
idxAt (IxCons f _) Here = f
idxAt IxNil l = case l of {}
idxAt (IxCons _ fs) (There l) = idxAt fs l

-- | 'nthTy' on 'NomJoinArgs', also out of range.
njNth :: NomJoinArgs defs rt ts1 ts2 -> foreach (p :: Nat) -> NomJoin defs rt (nthTy ts1 p) (nthTy ts2 p)
njNth NJANil _ = NJCon NJANil
njNth (NJACons a _) Zero = a
njNth (NJACons _ as) (Succ p) = njNth as p

-- | Append one pair of 'NomJoin' types at the end of 'NomJoinArgs'.
njSnoc ::
    NomJoinArgs defs rt ts1 ts2 ->
    NomJoin defs rt t1 t2 ->
    NomJoinArgs defs rt (snocTy ts1 t1) (snocTy ts2 t2)
njSnoc NJANil a = NJACons a NJANil
njSnoc (NJACons x as) a = NJACons x (njSnoc as a)

-- | The erasure of a type at its position in a list.
lookupErase :: foreach (rt :: RoleTable) -> Lookup ts k t -> nthU (eraseTys rt ts) k :~: eraseTy rt t
lookupErase _ Here = Refl
lookupErase rt (There l) = lookupErase rt l

-- | The erasure of the type of a call at the canonical expressions of types.
callErase ::
    foreach (rt :: RoleTable) (f :: Expr) (ts :: List Ty) ->
    eraseTy rt (reflect (applyArgs f (unreflects ts))) :~: applyU (eraseE rt f) (eraseTys rt ts)
callErase rt f ts = case eraseReflect rt (applyArgs f (unreflects ts)) of
    Refl -> case eraseApplyArgs rt f (unreflects ts) of
        Refl -> case eraseUnreflects rt ts of
            Refl -> Refl

-- | A call with at least one argument, at the left types of coercions, is an expression form.
callIdxL :: forall f e sig g ks ts1 ts2. CoArgs sig g ks ts1 ts2 -> IdxForm (reflect (applyArgs (EApp f e) (unreflects ts1)))
callIdxL CoArgsNil = IxTm
callIdxL (CoArgsCons (_ :: CoHas sig g k u1 u2) cs) = callIdxL @(EApp f e) @(unreflect u1) cs

-- | See 'callIdxL', at the right types.
callIdxR :: forall f e sig g ks ts1 ts2. CoArgs sig g ks ts1 ts2 -> IdxForm (reflect (applyArgs (EApp f e) (unreflects ts2)))
callIdxR CoArgsNil = IxTm
callIdxR (CoArgsCons (_ :: CoHas sig g k u1 u2) cs) = callIdxR @(EApp f e) @(unreflect u2) cs

-- | A retained entry joins with the cast of its field: both erase to the field.
njCastReflect ::
    foreach (rt :: RoleTable) (e :: Expr) (c :: Co) ->
    HasType sig g e a ->
    NomJoin defs rt (reflect e) (reflect (ECast e c))
njCastReflect rt e c de = case eraseReflect rt e of
    Refl -> case eraseReflect rt (ECast e c) of
        Refl -> NJIdx (reflectIdx e de) IxTm joinRefl

-- | A first-order field type at 'NomJoinArgs' environments gives 'NomJoin'.
njParams ::
    foreach (f :: Ty) ->
    FoField f ->
    NomJoinArgs defs rt env1 env2 ->
    NomJoin defs rt (substParams env1 f) (substParams env2 f)
njParams (TVar p) (FoVar _) as = njNth as p
njParams (TCon _ us) (FoCon fos) as = NJCon (njParamsList us fos as)
njParams (TPro _ _ us) (FoPro fos) as = NJPro (njParamsList us fos as)
njParams (TArr _ _) fo _ = case fo of {}
njParams (TAll _ _) fo _ = case fo of {}
njParams (TPi _ _) fo _ = case fo of {}
njParams (TCoArr _ _ _) fo _ = case fo of {}
njParams (TTm _) fo _ = case fo of {}

-- | 'njParams' on a list.
njParamsList ::
    foreach (us :: List Ty) ->
    FoFields us ->
    NomJoinArgs defs rt env1 env2 ->
    NomJoinArgs defs rt (substParamsList env1 us) (substParamsList env2 us)
njParamsList [] FoNil _ = NJANil
njParamsList (u : us) (FoCons fo fos) as = NJACons (njParams u fo as) (njParamsList us fos as)

-- | The telescope environments before and after a push satisfy 'NomJoinArgs'.
njEnvTys ::
    foreach (rt :: RoleTable) (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env1 ->
    NomJoinArgs defs rt env1 env2 ->
    NomJoinArgs defs rt (envTysFrom env1 slots xs es) (envTysFrom env2 slots xs (pushEsOrd (slotOrder slots) j co xs0 k kos es kos0 es0))
njEnvTys _ _ _ _ _ _ _ [] [] [] [] SlotsNil ja = ja
njEnvTys _ _ _ _ _ _ _ [] (_ : _) _ _ ok _ = case ok of {}
njEnvTys _ _ _ _ _ _ _ [] [] (_ : _) _ ok _ = case ok of {}
njEnvTys _ _ _ _ _ _ _ [] [] [] (_ : _) ok _ = case ok of {}
njEnvTys rt j co xs0 k kos0 es0 (s0 : slots) xs kos es ok ja = case s0 of
    SEx k0 -> njEnvEx rt j co xs0 k kos0 es0 k0 slots xs kos es ok ja
    SEq (MkEqn l0 rt0) -> njEnvEq rt j co xs0 k kos0 es0 l0 rt0 slots xs kos es ok ja
    SField f0 -> njEnvField rt j co xs0 k kos0 es0 f0 slots xs kos es ok ja
    SRField f0 -> njEnvFieldR rt j co xs0 k kos0 es0 f0 slots xs kos es ok ja

-- | 'njEnvTys' at an existential slot.
njEnvEx ::
    foreach (rt :: RoleTable) (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (k0 :: Kind) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g (SEx k0 : slots) xs kos es env1 ->
    NomJoinArgs defs rt env1 env2 ->
    NomJoinArgs defs rt (envTysFrom env1 (SEx k0 : slots) xs es) (envTysFrom env2 (SEx k0 : slots) xs (pushEsOrd (slotOrder (SEx k0 : slots)) j co xs0 k kos es kos0 es0))
njEnvEx rt j co xs0 k kos0 es0 _ slots (x : xs) kos es (SlotsEx _ rest) ja =
    njEnvTys rt j co xs0 k kos0 es0 slots xs kos es rest (njSnoc ja (njRefl x))

-- | 'njEnvTys' at an equation slot.
njEnvEq ::
    foreach (rt :: RoleTable) (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (l0 :: Ty) (rt0 :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g (SEq (MkEqn l0 rt0) : slots) xs kos es env1 ->
    NomJoinArgs defs rt env1 env2 ->
    NomJoinArgs defs rt (envTysFrom env1 (SEq (MkEqn l0 rt0) : slots) xs es) (envTysFrom env2 (SEq (MkEqn l0 rt0) : slots) xs (pushEsOrd (slotOrder (SEq (MkEqn l0 rt0) : slots)) j co xs0 k kos es kos0 es0))
njEnvEq rt j co xs0 k kos0 es0 _ _ slots xs (_ : kos) es (SlotsEq _ rest) ja =
    njEnvTys rt j co xs0 (Succ (Succ k)) kos0 es0 slots xs kos es rest ja

-- | 'njEnvTys' at a field slot.
njEnvField ::
    foreach (rt :: RoleTable) (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (f0 :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g (SField f0 : slots) xs kos es env1 ->
    NomJoinArgs defs rt env1 env2 ->
    NomJoinArgs defs rt (envTysFrom env1 (SField f0 : slots) xs es) (envTysFrom env2 (SField f0 : slots) xs (pushEsOrd (slotOrder (SField f0 : slots)) j co xs0 k kos es kos0 es0))
njEnvField rt j co xs0 k kos0 es0 _ slots xs kos (_ : es) (SlotsField _ rest) ja =
    njEnvTys rt j co xs0 (Succ k) kos0 es0 slots xs kos es rest ja

-- | 'njEnvTys' at a retained field slot.
njEnvFieldR ::
    foreach (rt :: RoleTable) (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (f0 :: Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g (SRField f0 : slots) xs kos es env1 ->
    NomJoinArgs defs rt env1 env2 ->
    NomJoinArgs defs rt (envTysFrom env1 (SRField f0 : slots) xs es) (envTysFrom env2 (SRField f0 : slots) xs (pushEsOrd (slotOrder (SRField f0 : slots)) j co xs0 k kos es kos0 es0))
njEnvFieldR rt j co xs0 k kos0 es0 _ slots xs kos (e : es) (SlotsFieldR de rest) ja =
    njEnvTys
        rt
        j
        co
        xs0
        (Succ k)
        kos0
        es0
        slots
        xs
        kos
        es
        rest
        (njSnoc ja (njCastReflect rt e (CoField j k xs0 kos0 es0 co) de))

{- | Completeness for nominal coercions in any context with no coercion
variables, under the least sound role table of @sig@. See Note [Nominal
joinability].
-}
completeN ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    LeastRoles sig rt ->
    NoCoer g ->
    CoHas sig g co t1 t2 ->
    NomJoin (newDefs sig rt) rt t1 t2
completeN _ _ _ (CoRefl t) _ _ CRefl = njRefl t
completeN sig rt g (CoSym co) lr nc (CSym c) = njSym (completeN sig rt g co lr nc c)
completeN sig rt g (CoTrans c1 c2) lr nc (CTrans d1 d2) = case coEnds sig g c1 d1 of
    IsTy2 u1 m -> case coEnds sig g c2 d2 of
        IsTy2 _ u3 -> njTrans (newDefs sig rt) rt u1 m u3 (completeN sig rt g c1 lr nc d1) (completeN sig rt g c2 lr nc d2)
completeN _ _ g (CoVar _) _ nc (CVar l) = noCoerLookup g nc l
completeN sig rt g (CoCon _ kos) lr nc (CCon cs) = NJCon (completeNArgs sig rt g kos lr nc cs)
completeN sig rt g (CoPro _ _ kos) lr nc (CPro cs) = NJPro (completeNArgs sig rt g kos lr nc cs)
completeN sig rt _ (CoStep e e') _ _ (CStep st de') = case eraseReflect rt e' of
    Refl -> NJIdx IxTm (reflectIdx e' de') (joinStep (stepPar rt sig e st))
completeN sig rt g (CoNth _ co) lr nc (CNthCon c l1 l2) = case completeN sig rt g co lr nc c of
    NJCon as -> njAt as l1 l2
    NJIdx f _ _ -> case f of {}
    NJRigid r -> case r of {}
completeN sig rt g (CoNth k co) lr nc (CNthPro c l1 l2) = case completeN sig rt g co lr nc c of
    NJPro as -> njAt as l1 l2
    NJIdx (IxPro fs1) (IxPro fs2) j -> case coEnds sig g co c of
        IsTy2 u1 u2 -> case proArgs (IsTy u1) of
            IsTys ts1 Refl -> case proArgs (IsTy u2) of
                IsTys ts2 Refl -> case conJoin (newDefs sig rt) (eraseTys rt ts1) (eraseTys rt ts2) j of
                    ConJoin ja -> case lookupErase rt l1 of
                        Refl -> case lookupErase rt l2 of
                            Refl -> NJIdx (idxAt fs1 l1) (idxAt fs2 l2) (joinNth ja k)
    NJRigid r -> case r of {}
completeN _ _ _ (CoCall f []) _ _ (CCall CoArgsNil) = njRefl (reflect f)
completeN sig rt g (CoCall f (co : kos)) lr nc (CCall (CoArgsCons c cs)) =
    callNomJoin sig rt g f co kos lr nc c cs
completeN sig rt g (CoField j _ xs kos es co) lr nc (CField c ld lc lf fo ok) = case completeN sig rt g co lr nc c of
    NJCon as -> case coEnds sig g co c of
        IsTy2 u1 u2 -> case conArgs (IsTy u1) of
            IsTys ts1 Refl -> case conArgs (IsTy u2) of
                IsTys ts2 Refl -> case fieldVal sig ld lc lf of
                    IsTy f -> case lookupVal sig ld of
                        Got decl Refl -> case decl of
                            MkDecl _ cs' -> case lookupVal cs' lc of
                                Got con Refl -> case con of
                                    MkCon slots -> case envTysFromAppend ts1 slots xs es of
                                        Refl -> case envTysFromAppend ts2 slots xs (pushEsOrd (slotOrder slots) j co xs Zero kos es kos es) of
                                            Refl -> njParams f fo (njEnvTys rt j co xs Zero kos es slots xs kos es ok as)
    NJIdx f _ _ -> case f of {}
    NJRigid r -> case r of {}
completeN sig rt g (CoFieldR j _ xs kos es rco) lr nc (CFieldR r ld lc eqs _ _ k1 k2) =
    NJIdx (kindIdx k1) (kindIdx k2) (completeFieldR sig rt g j xs kos es rco lr nc r ld lc (eqSlotLookup eqs))
completeN sig rt g (CoCoArrL rco) lr nc (CCoArrL r k1 k2) = case rcoEnds sig g rco r of
    IsTy2 u1 u2 -> case coArrL (IsTy u1) of
        IsTy t1 -> case coArrR (IsTy u1) of
            IsTy t2 -> case coArrBody (IsTy u1) of
                IsTy b1 -> case coArrL (IsTy u2) of
                    IsTy v1 -> case coArrR (IsTy u2) of
                        IsTy v2 -> case coArrBody (IsTy u2) of
                            IsTy b2 ->
                                case nodeJoinSucc
                                    (newDefs sig rt)
                                    (eraseTy rt t1 : eraseTy rt t2 : UBind (eraseTy rt b1) : [])
                                    (eraseTy rt v1 : eraseTy rt v2 : UBind (eraseTy rt b2) : [])
                                    (completeR sig rt g rco lr nc r) of
                                    NodeJoin (JACons j1 _) -> NJIdx (kindIdx k1) (kindIdx k2) j1
completeN sig rt g (CoCoArrR rco) lr nc (CCoArrR r k1 k2) = case rcoEnds sig g rco r of
    IsTy2 u1 u2 -> case coArrL (IsTy u1) of
        IsTy t1 -> case coArrR (IsTy u1) of
            IsTy t2 -> case coArrBody (IsTy u1) of
                IsTy b1 -> case coArrL (IsTy u2) of
                    IsTy v1 -> case coArrR (IsTy u2) of
                        IsTy v2 -> case coArrBody (IsTy u2) of
                            IsTy b2 ->
                                case nodeJoinSucc
                                    (newDefs sig rt)
                                    (eraseTy rt t1 : eraseTy rt t2 : UBind (eraseTy rt b1) : [])
                                    (eraseTy rt v1 : eraseTy rt v2 : UBind (eraseTy rt b2) : [])
                                    (completeR sig rt g rco lr nc r) of
                                    NodeJoin (JACons _ (JACons j2 _)) -> NJIdx (kindIdx k1) (kindIdx k2) j2

-- | The non-empty call case of 'completeN'.
callNomJoin ::
    forall t1 t2 ts1 ts2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (f :: Expr) (co :: Co) (kos :: List Co) ->
    LeastRoles sig rt ->
    NoCoer g ->
    CoHas sig g co t1 t2 ->
    CoArgs sig g kos ts1 ts2 ->
    NomJoin (newDefs sig rt) rt (reflect (applyArgs f (unreflects (t1 : ts1)))) (reflect (applyArgs f (unreflects (t2 : ts2))))
callNomJoin sig rt g f co kos lr nc c cs =
    case coEndsArgs sig g (co : kos) (CoArgsCons c cs) of
        IsTys2 us1 us2 Refl Refl -> case callErase rt f us1 of
            Refl -> case callErase rt f us2 of
                Refl ->
                    NJIdx
                        (callIdxL @f @(unreflect t1) cs)
                        (callIdxR @f @(unreflect t2) cs)
                        ( joinApply
                            (newDefs sig rt)
                            (eraseE rt f)
                            (eraseTys rt us1)
                            (eraseTys rt us2)
                            (njArgsToJoin (newDefs sig rt) rt us1 us2 (completeNArgs sig rt g (co : kos) lr nc (CoArgsCons c cs)))
                        )

-- | 'completeN' on each coercion of a list.
completeNArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kos :: List Co) ->
    LeastRoles sig rt ->
    NoCoer g ->
    CoArgs sig g kos ts1 ts2 ->
    NomJoinArgs (newDefs sig rt) rt ts1 ts2
completeNArgs _ _ _ [] _ _ CoArgsNil = NJANil
completeNArgs sig rt g (co : kos) lr nc (CoArgsCons c cs) =
    NJACons (completeN sig rt g co lr nc c) (completeNArgs sig rt g kos lr nc cs)

-- | Helper extracting the retained kind and body of a universal type.
type AllParts :: Ty -> Type
data AllParts t where
    AllParts :: foreach (k :: Kind) (b :: Ty) -> t :~: TAll k b -> AllParts t

-- | Extract the kind and body of @TAll k b@.
allParts :: forall k b. IsTy (TAll k b) -> AllParts (TAll k b)
allParts (IsTy (TAll k' b')) = AllParts k' b' Refl

-- | Erasure of 'instTy' matches 'substU'.
eraseInstTy ::
    foreach (rt :: RoleTable) (b :: Ty) (t :: Ty) ->
    eraseTy rt (instTy b t) :~: substU Zero (eraseTy rt t) (eraseTy rt b)
eraseInstTy rt b t = case eraseSubstTy rt Zero (CoRefl (TCon Zero [])) (unreflect t) b of
    Refl -> case eraseUnreflect rt t of
        Refl -> Refl

-- | Erasure of 'instTm' matches 'substU'.
eraseInstTm ::
    foreach (rt :: RoleTable) (b :: Ty) (e :: Expr) ->
    eraseTy rt (instTm b e) :~: substU Zero (eraseE rt e) (eraseTy rt b)
eraseInstTm rt b e = eraseSubstTy rt Zero (CoRefl (TCon Zero [])) e b

-- | Erasure of 'instCo' matches 'substU' with bullet.
eraseInstCo ::
    foreach (rt :: RoleTable) (b :: Ty) (co :: Co) ->
    eraseTy rt (instCo b co) :~: substU Zero (UNode Zero Zero []) (eraseTy rt b)
eraseInstCo rt b co = eraseSubstTy rt Zero co (ETy (TCon Zero [])) b

-- | A role list @rs@ is a prefix of @rs'@.
type RolePrefix :: List Role -> List Role -> Type
data RolePrefix rs rs' where
    RPNil :: RolePrefix [] rs'
    RPCons :: RolePrefix rs rs' -> RolePrefix (r : rs) (r : rs')

-- | Reflexivity of 'RolePrefix'.
rpRefl :: foreach (rs :: List Role) -> RolePrefix rs rs
rpRefl [] = RPNil
rpRefl (_ : rs) = RPCons (rpRefl rs)

-- | Appending a nominal role at the end preserves prefix.
rpSnoc :: foreach (rs :: List Role) -> RolePrefix rs (snocRole rs RNom)
rpSnoc [] = RPNil
rpSnoc (_ : rs) = RPCons (rpSnoc rs)

-- | Transitivity of 'RolePrefix'.
rpTrans :: RolePrefix rs1 rs2 -> RolePrefix rs2 rs3 -> RolePrefix rs1 rs3
rpTrans RPNil _ = RPNil
rpTrans (RPCons p) (RPCons q) = RPCons (rpTrans p q)

-- | Role information of a looked-up constructor slot.
type SlotRole :: RoleTable -> List Role -> Ty -> Type
data SlotRole rt rs f where
    SlotClosedCon :: SlotRole rt rs (TCon d [])
    SlotRoleRep :: RolePrefix rs rs' -> RoleTy rt rs' f RRep -> SlotRole rt rs f
    SlotRoleNom :: RolePrefix rs rs' -> RoleTy rt rs' f RNom -> SlotRole rt rs f

-- | Lift a 'SlotRole' across one appended nominal role.
liftSlotRoleSnoc ::
    foreach (rs :: List Role) ->
    SlotRole rt (snocRole rs RNom) f ->
    SlotRole rt rs f
liftSlotRoleSnoc _ SlotClosedCon = SlotClosedCon
liftSlotRoleSnoc rs (SlotRoleRep rp rty) = SlotRoleRep (rpTrans (rpSnoc rs) rp) rty
liftSlotRoleSnoc rs (SlotRoleNom rp rty) = SlotRoleNom (rpTrans (rpSnoc rs) rp) rty

-- | Role checking of one constructor from 'RoleCons'.
roleConAt :: RoleCons rt rs cs -> Lookup cs j (MkCon slots) -> RoleSlots rt rs slots
roleConAt RCNil l = case l of {}
roleConAt (RCCons rslots _) Here = rslots
roleConAt (RCCons _ rest) (There l) = roleConAt rest l

-- | Extract the 'SlotRole' of slot @k@ from 'RoleSlots'.
slotRoleLookup ::
    foreach (rs :: List Role) ->
    RoleSlots rt rs slots ->
    Lookup (slotsTys slots) k f ->
    SlotRole rt rs f
slotRoleLookup _ RSNil l = case l of {}
slotRoleLookup rs (RSEx rest) l = liftSlotRoleSnoc rs (slotRoleLookup (snocRole rs RNom) rest l)
slotRoleLookup rs (RSEq rl _ _) Here = SlotRoleNom (rpRefl rs) rl
slotRoleLookup rs (RSEq _ rr _) (There Here) = SlotRoleNom (rpRefl rs) rr
slotRoleLookup rs (RSEq _ _ rest) (There (There l)) = slotRoleLookup rs rest l
slotRoleLookup rs (RSField rf _) Here = SlotRoleRep (rpRefl rs) rf
slotRoleLookup rs (RSField _ rest) (There l) = slotRoleLookup rs rest l
slotRoleLookup _ (RSFieldR _) Here = SlotClosedCon
slotRoleLookup rs (RSFieldR rest) (There l) = liftSlotRoleSnoc rs (slotRoleLookup (snocRole rs RNom) rest l)

-- | Erasure of telescope environment entries is unchanged by representational push.
eraseEnvTysPushR ::
    foreach (rt :: RoleTable) (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs0 :: List Ty) (k :: Nat) (kos0 :: List Co) (es0 :: List Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    eraseTys rt (envTys slots xs es)
        :~: eraseTys rt (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0))
eraseEnvTysPushR _ [] _ _ _ _ _ _ _ _ _ = Refl
eraseEnvTysPushR rt (SEx _ : slots) j rco xs0 k kos0 es0 (_ : xs) kos es =
    case eraseEnvTysPushR rt slots j rco xs0 k kos0 es0 xs kos es of
        Refl -> Refl
eraseEnvTysPushR _ (SEx _ : _) _ _ _ _ _ _ [] _ _ = Refl
eraseEnvTysPushR rt (SEq _ : slots) j rco xs0 k kos0 es0 xs (_ : kos) es =
    eraseEnvTysPushR rt slots j rco xs0 (Succ (Succ k)) kos0 es0 xs kos es
eraseEnvTysPushR rt (SEq _ : slots) j rco xs0 k kos0 es0 xs [] es =
    eraseEnvTysPushR rt slots j rco xs0 (Succ (Succ k)) kos0 es0 xs [] es
eraseEnvTysPushR rt (SField _ : slots) j rco xs0 k kos0 es0 xs kos (_ : es) =
    eraseEnvTysPushR rt slots j rco xs0 (Succ k) kos0 es0 xs kos es
eraseEnvTysPushR _ (SField _ : slots) j rco xs0 k kos0 es0 _ kos [] =
    case pushEsOrdRNil (slotOrder slots) j rco xs0 (Succ k) kos kos0 es0 of
        Refl -> Refl
eraseEnvTysPushR rt (SRField _ : slots) j rco xs0 k kos0 es0 xs kos (e : es) =
    case eraseReflect rt e of
        Refl -> case eraseEnvTysPushR rt slots j rco xs0 (Succ k) kos0 es0 xs kos es of
            Refl -> Refl
eraseEnvTysPushR _ (SRField _ : slots) j rco xs0 k kos0 es0 _ kos [] =
    case pushEsOrdRNil (slotOrder slots) j rco xs0 (Succ k) kos kos0 es0 of
        Refl -> Refl

-- | Position @p@ of two joinable erased type lists joins.
joinNthTys ::
    foreach (rt :: RoleTable) (es1 :: List Ty) (es2 :: List Ty) (p :: Nat) ->
    JoinArgs defs (eraseTys rt es1) (eraseTys rt es2) ->
    Join defs (eraseTy rt (nthTy es1 p)) (eraseTy rt (nthTy es2 p))
joinNthTys _ [] [] _ JANil = joinRefl
joinNthTys _ (_ : _) (_ : _) Zero (JACons j _) = j
joinNthTys rt (_ : es1) (_ : es2) (Succ p) (JACons _ ja) = joinNthTys rt es1 es2 p ja
joinNthTys _ [] (_ : _) _ ja = case ja of {}
joinNthTys _ (_ : _) [] _ ja = case ja of {}

-- | Position @p@ of two appended erased type lists joins.
joinNthAppendTys ::
    forall defs.
    foreach (rt :: RoleTable) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (p :: Nat) ->
    JoinArgs defs (eraseTys rt ts1) (eraseTys rt ts2) ->
    JoinArgs defs (eraseTys rt es1) (eraseTys rt es2) ->
    Join defs (eraseTy rt (nthTy (appendTys ts1 es1) p)) (eraseTy rt (nthTy (appendTys ts2 es2) p))
joinNthAppendTys rt [] [] es1 es2 p JANil jb = joinNthTys rt es1 es2 p jb
joinNthAppendTys _ (_ : _) (_ : _) _ _ Zero (JACons j _) _ = j
joinNthAppendTys rt (_ : ts1) (_ : ts2) es1 es2 (Succ p) (JACons _ ja) jb = joinNthAppendTys rt ts1 ts2 es1 es2 p ja jb
joinNthAppendTys _ [] (_ : _) _ _ _ ja _ = case ja of {}
joinNthAppendTys _ (_ : _) [] _ _ _ ja _ = case ja of {}

-- | Position @p@ of two appended environments joins when its role is non-phantom.
joinNthAppend ::
    forall defs rsFull r.
    foreach (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (p :: Nat) ->
    JoinArgs defs (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2) ->
    JoinArgs defs (eraseTys rt es1) (eraseTys rt es2) ->
    RolePrefix rs rsFull ->
    Lookup rsFull p r ->
    NotPhant r ->
    Join defs (eraseTy rt (nthTy (appendTys ts1 es1) p)) (eraseTy rt (nthTy (appendTys ts2 es2) p))
joinNthAppend rt _ [] [] es1 es2 p _ jb _ _ _ = joinNthTys rt es1 es2 p jb
joinNthAppend _ _ [] (_ : _) _ _ _ ja _ _ _ _ = case ja of {}
joinNthAppend _ _ (_ : _) [] _ _ _ ja _ _ _ _ = case ja of {}
joinNthAppend _ [] (_ : _) (_ : _) _ _ Zero (JACons j _) _ _ _ _ = j
joinNthAppend rt [] (_ : ts1) (_ : ts2) es1 es2 (Succ p) (JACons _ ja) jb _ _ _ =
    joinNthAppendTys rt ts1 ts2 es1 es2 p ja jb
joinNthAppend _ (RRep : _) (_ : _) (_ : _) _ _ Zero (JACons j _) _ (RPCons _) Here _ = j
joinNthAppend _ (RNom : _) (_ : _) (_ : _) _ _ Zero (JACons j _) _ (RPCons _) Here _ = j
joinNthAppend _ (RPhant : _) (_ : _) (_ : _) _ _ Zero _ _ (RPCons _) Here np = case np of {}
joinNthAppend rt (_ : rs) (_ : ts1) (_ : ts2) es1 es2 (Succ p) (JACons _ ja) jb (RPCons rp) (There l) np =
    joinNthAppend rt rs ts1 ts2 es1 es2 p ja jb rp l np

-- | Role-sound 'substParams' over joinable role-erased parameters and joinable telescope entries.
joinSubstParams ::
    forall rsFull req.
    foreach (defs :: NewDefs) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (f :: Ty) ->
    JoinArgs defs (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2) ->
    JoinArgs defs (eraseTys rt es1) (eraseTys rt es2) ->
    RolePrefix rs rsFull ->
    NotPhant req ->
    RoleTy rt rsFull f req ->
    Join defs (eraseTy rt (substParams (appendTys ts1 es1) f)) (eraseTy rt (substParams (appendTys ts2 es2) f))
joinSubstParams _ rt rs ts1 ts2 es1 es2 (TVar p) ja jb rp np rty = case np of
    NPRep -> case rty of
        RTVar l ge -> joinNthAppend rt rs ts1 ts2 es1 es2 p ja jb rp l (notPhantGe NPRep ge)
    NPNom -> case rty of
        RTVar l ge -> joinNthAppend rt rs ts1 ts2 es1 es2 p ja jb rp l (notPhantGe NPNom ge)
joinSubstParams defs rt rs ts1 ts2 es1 es2 (TArr a b) ja jb rp np rty = case np of
    NPRep -> case rty of
        RTArr ra rb ->
            joinNode
                defs
                (Succ Zero)
                Zero
                (eraseTy rt (substParams (appendTys ts1 es1) a) : eraseTy rt (substParams (appendTys ts1 es1) b) : [])
                (eraseTy rt (substParams (appendTys ts2 es2) a) : eraseTy rt (substParams (appendTys ts2 es2) b) : [])
                ( JACons
                    (joinSubstParams defs rt rs ts1 ts2 es1 es2 a ja jb rp NPRep ra)
                    (JACons (joinSubstParams defs rt rs ts1 ts2 es1 es2 b ja jb rp NPRep rb) JANil)
                )
    NPNom -> case rty of
        RTArr ra rb ->
            joinNode
                defs
                (Succ Zero)
                Zero
                (eraseTy rt (substParams (appendTys ts1 es1) a) : eraseTy rt (substParams (appendTys ts1 es1) b) : [])
                (eraseTy rt (substParams (appendTys ts2 es2) a) : eraseTy rt (substParams (appendTys ts2 es2) b) : [])
                ( JACons
                    (joinSubstParams defs rt rs ts1 ts2 es1 es2 a ja jb rp NPNom ra)
                    (JACons (joinSubstParams defs rt rs ts1 ts2 es1 es2 b ja jb rp NPNom rb) JANil)
                )
joinSubstParams defs rt rs ts1 ts2 es1 es2 (TAll k b) ja jb rp np rty =
    case shiftAppendTys Zero ts1 es1 of
        Refl -> case shiftAppendTys Zero ts2 es2 of
            Refl -> case eraseShiftRoleArgs rt Zero rs ts1 of
                Refl -> case eraseShiftRoleArgs rt Zero rs ts2 of
                    Refl -> case eraseShiftTys rt Zero es1 of
                        Refl -> case eraseShiftTys rt Zero es2 of
                            Refl ->
                                let ja' = JACons joinRefl (joinArgsShift defs Zero (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2) ja)
                                    jb' = joinArgsShift defs Zero (eraseTys rt es1) (eraseTys rt es2) jb
                                 in case np of
                                        NPRep -> case rty of
                                            RTAll rb ->
                                                joinNode
                                                    defs
                                                    (Succ (Succ Zero))
                                                    (kindTag k)
                                                    (UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b)) : [])
                                                    (UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b)) : [])
                                                    (JACons (joinBind (joinSubstParams defs rt (RNom : rs) (TVar Zero : shiftTys Zero ts1) (TVar Zero : shiftTys Zero ts2) (shiftTys Zero es1) (shiftTys Zero es2) b ja' jb' (RPCons rp) NPRep rb)) JANil)
                                        NPNom -> case rty of
                                            RTAll rb ->
                                                joinNode
                                                    defs
                                                    (Succ (Succ Zero))
                                                    (kindTag k)
                                                    (UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b)) : [])
                                                    (UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b)) : [])
                                                    (JACons (joinBind (joinSubstParams defs rt (RNom : rs) (TVar Zero : shiftTys Zero ts1) (TVar Zero : shiftTys Zero ts2) (shiftTys Zero es1) (shiftTys Zero es2) b ja' jb' (RPCons rp) NPNom rb)) JANil)
joinSubstParams defs rt rs ts1 ts2 es1 es2 (TPi a b) ja jb rp np rty =
    case shiftAppendTys Zero ts1 es1 of
        Refl -> case shiftAppendTys Zero ts2 es2 of
            Refl -> case eraseShiftRoleArgs rt Zero rs ts1 of
                Refl -> case eraseShiftRoleArgs rt Zero rs ts2 of
                    Refl -> case eraseShiftTys rt Zero es1 of
                        Refl -> case eraseShiftTys rt Zero es2 of
                            Refl ->
                                let ja' = JACons joinRefl (joinArgsShift defs Zero (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2) ja)
                                    jb' = joinArgsShift defs Zero (eraseTys rt es1) (eraseTys rt es2) jb
                                 in case np of
                                        NPRep -> case rty of
                                            RTPi ra rb ->
                                                joinNode
                                                    defs
                                                    (Succ (Succ (Succ Zero)))
                                                    Zero
                                                    (eraseTy rt (substParams (appendTys ts1 es1) a) : UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b)) : [])
                                                    (eraseTy rt (substParams (appendTys ts2 es2) a) : UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b)) : [])
                                                    ( JACons
                                                        (joinSubstParams defs rt rs ts1 ts2 es1 es2 a ja jb rp NPNom ra)
                                                        (JACons (joinBind (joinSubstParams defs rt (RNom : rs) (TVar Zero : shiftTys Zero ts1) (TVar Zero : shiftTys Zero ts2) (shiftTys Zero es1) (shiftTys Zero es2) b ja' jb' (RPCons rp) NPRep rb)) JANil)
                                                    )
                                        NPNom -> case rty of
                                            RTPi ra rb ->
                                                joinNode
                                                    defs
                                                    (Succ (Succ (Succ Zero)))
                                                    Zero
                                                    (eraseTy rt (substParams (appendTys ts1 es1) a) : UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b)) : [])
                                                    (eraseTy rt (substParams (appendTys ts2 es2) a) : UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b)) : [])
                                                    ( JACons
                                                        (joinSubstParams defs rt rs ts1 ts2 es1 es2 a ja jb rp NPNom ra)
                                                        (JACons (joinBind (joinSubstParams defs rt (RNom : rs) (TVar Zero : shiftTys Zero ts1) (TVar Zero : shiftTys Zero ts2) (shiftTys Zero es1) (shiftTys Zero es2) b ja' jb' (RPCons rp) NPNom rb)) JANil)
                                                    )
joinSubstParams defs rt rs ts1 ts2 es1 es2 (TCoArr t1 t2 b) ja jb rp np rty =
    case shiftAppendTys Zero ts1 es1 of
        Refl -> case shiftAppendTys Zero ts2 es2 of
            Refl -> case eraseShiftRoleArgs rt Zero rs ts1 of
                Refl -> case eraseShiftRoleArgs rt Zero rs ts2 of
                    Refl -> case eraseShiftTys rt Zero es1 of
                        Refl -> case eraseShiftTys rt Zero es2 of
                            Refl ->
                                let ja' = JACons joinRefl (joinArgsShift defs Zero (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2) ja)
                                    jb' = joinArgsShift defs Zero (eraseTys rt es1) (eraseTys rt es2) jb
                                 in case np of
                                        NPRep -> case rty of
                                            RTCoArr r1 r2 rb ->
                                                joinNode
                                                    defs
                                                    (Succ (Succ (Succ (Succ Zero))))
                                                    Zero
                                                    (eraseTy rt (substParams (appendTys ts1 es1) t1) : eraseTy rt (substParams (appendTys ts1 es1) t2) : UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b)) : [])
                                                    (eraseTy rt (substParams (appendTys ts2 es2) t1) : eraseTy rt (substParams (appendTys ts2 es2) t2) : UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b)) : [])
                                                    ( JACons
                                                        (joinSubstParams defs rt rs ts1 ts2 es1 es2 t1 ja jb rp NPNom r1)
                                                        ( JACons
                                                            (joinSubstParams defs rt rs ts1 ts2 es1 es2 t2 ja jb rp NPNom r2)
                                                            (JACons (joinBind (joinSubstParams defs rt (RNom : rs) (TVar Zero : shiftTys Zero ts1) (TVar Zero : shiftTys Zero ts2) (shiftTys Zero es1) (shiftTys Zero es2) b ja' jb' (RPCons rp) NPRep rb)) JANil)
                                                        )
                                                    )
                                        NPNom -> case rty of
                                            RTCoArr r1 r2 rb ->
                                                joinNode
                                                    defs
                                                    (Succ (Succ (Succ (Succ Zero))))
                                                    Zero
                                                    (eraseTy rt (substParams (appendTys ts1 es1) t1) : eraseTy rt (substParams (appendTys ts1 es1) t2) : UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts1) (shiftTys Zero es1)) b)) : [])
                                                    (eraseTy rt (substParams (appendTys ts2 es2) t1) : eraseTy rt (substParams (appendTys ts2 es2) t2) : UBind (eraseTy rt (substParams (TVar Zero : appendTys (shiftTys Zero ts2) (shiftTys Zero es2)) b)) : [])
                                                    ( JACons
                                                        (joinSubstParams defs rt rs ts1 ts2 es1 es2 t1 ja jb rp NPNom r1)
                                                        ( JACons
                                                            (joinSubstParams defs rt rs ts1 ts2 es1 es2 t2 ja jb rp NPNom r2)
                                                            (JACons (joinBind (joinSubstParams defs rt (RNom : rs) (TVar Zero : shiftTys Zero ts1) (TVar Zero : shiftTys Zero ts2) (shiftTys Zero es1) (shiftTys Zero es2) b ja' jb' (RPCons rp) NPNom rb)) JANil)
                                                        )
                                                    )
joinSubstParams defs rt rs ts1 ts2 es1 es2 (TCon d us) ja jb rp np rty = case np of
    NPRep -> case rty of
        RTCon l rargs -> case rolesOfLookup rt l of
            Refl ->
                joinNode
                    defs
                    Zero
                    d
                    (eraseRoleArgs rt (rolesOf rt d) (substParamsList (appendTys ts1 es1) us))
                    (eraseRoleArgs rt (rolesOf rt d) (substParamsList (appendTys ts2 es2) us))
                    (joinSubstParamsArgs defs rt rs ts1 ts2 es1 es2 us (rolesOf rt d) ja jb rp NPRep rargs)
    NPNom -> case rty of
        RTCon l rargs -> case rolesOfLookup rt l of
            Refl ->
                joinNode
                    defs
                    Zero
                    d
                    (eraseRoleArgs rt (rolesOf rt d) (substParamsList (appendTys ts1 es1) us))
                    (eraseRoleArgs rt (rolesOf rt d) (substParamsList (appendTys ts2 es2) us))
                    (joinSubstParamsArgs defs rt rs ts1 ts2 es1 es2 us (rolesOf rt d) ja jb rp NPNom rargs)
joinSubstParams defs rt rs ts1 ts2 es1 es2 (TPro d i us) ja jb rp np rty = case np of
    NPRep -> case rty of
        RTPro rtys ->
            joinConArgs
                defs
                d
                i
                (eraseTys rt (substParamsList (appendTys ts1 es1) us))
                (eraseTys rt (substParamsList (appendTys ts2 es2) us))
                (joinSubstParamsTys defs rt rs ts1 ts2 es1 es2 us ja jb rp NPNom rtys)
    NPNom -> case rty of
        RTPro rtys ->
            joinConArgs
                defs
                d
                i
                (eraseTys rt (substParamsList (appendTys ts1 es1) us))
                (eraseTys rt (substParamsList (appendTys ts2 es2) us))
                (joinSubstParamsTys defs rt rs ts1 ts2 es1 es2 us ja jb rp NPNom rtys)
joinSubstParams _ _ _ _ _ _ _ (TTm _) _ _ _ np rty = case np of
    NPRep -> case rty of {}
    NPNom -> case rty of {}

-- | 'joinSubstParams' on role-tagged type constructor arguments.
joinSubstParamsArgs ::
    forall rsFull req.
    foreach (defs :: NewDefs) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (us :: List Ty) (drs :: List Role) ->
    JoinArgs defs (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2) ->
    JoinArgs defs (eraseTys rt es1) (eraseTys rt es2) ->
    RolePrefix rs rsFull ->
    NotPhant req ->
    RoleArgs rt rsFull us drs req ->
    JoinArgs defs (eraseRoleArgs rt drs (substParamsList (appendTys ts1 es1) us)) (eraseRoleArgs rt drs (substParamsList (appendTys ts2 es2) us))
joinSubstParamsArgs _ _ _ _ _ _ _ [] [] _ _ _ _ RANil = JANil
joinSubstParamsArgs defs rt rs ts1 ts2 es1 es2 (_ : us) (RPhant : drs) ja jb rp np (RACons _ rest) =
    JACons joinRefl (joinSubstParamsArgs defs rt rs ts1 ts2 es1 es2 us drs ja jb rp np rest)
joinSubstParamsArgs defs rt rs ts1 ts2 es1 es2 (u : us) (RRep : drs) ja jb rp np (RACons ru rest) =
    JACons
        (joinSubstParams defs rt rs ts1 ts2 es1 es2 u ja jb rp (composeNotPhant np NPRep) ru)
        (joinSubstParamsArgs defs rt rs ts1 ts2 es1 es2 us drs ja jb rp np rest)
joinSubstParamsArgs defs rt rs ts1 ts2 es1 es2 (u : us) (RNom : drs) ja jb rp np (RACons ru rest) =
    JACons
        (joinSubstParams defs rt rs ts1 ts2 es1 es2 u ja jb rp (composeNotPhant np NPNom) ru)
        (joinSubstParamsArgs defs rt rs ts1 ts2 es1 es2 us drs ja jb rp np rest)

-- | 'joinSubstParams' on a list of types at one non-phantom demand.
joinSubstParamsTys ::
    forall rsFull req.
    foreach (defs :: NewDefs) (rt :: RoleTable) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) (es1 :: List Ty) (es2 :: List Ty) (us :: List Ty) ->
    JoinArgs defs (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2) ->
    JoinArgs defs (eraseTys rt es1) (eraseTys rt es2) ->
    RolePrefix rs rsFull ->
    NotPhant req ->
    RoleTys rt rsFull us req ->
    JoinArgs defs (eraseTys rt (substParamsList (appendTys ts1 es1) us)) (eraseTys rt (substParamsList (appendTys ts2 es2) us))
joinSubstParamsTys _ _ _ _ _ _ _ [] _ _ _ _ RTysNil = JANil
joinSubstParamsTys defs rt rs ts1 ts2 es1 es2 (u : us) ja jb rp np (RTysCons ru rest) =
    JACons
        (joinSubstParams defs rt rs ts1 ts2 es1 es2 u ja jb rp np ru)
        (joinSubstParamsTys defs rt rs ts1 ts2 es1 es2 us ja jb rp np rest)

-- | Shared completeness helper for 'CFieldR' and 'RCField'.
completeFieldR ::
    forall d ks cs slots k f ts1 ts2.
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (j :: Nat) (xs :: List Ty) (kos :: List Co) (es :: List Expr) (rco :: RCo) ->
    LeastRoles sig rt ->
    NoCoer g ->
    RCoHas sig g rco (TCon d ts1) (TCon d ts2) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    Lookup (slotsTys slots) k f ->
    Join
        (newDefs sig rt)
        (eraseTy rt (substParams (appendTys ts1 (envTys slots xs es)) f))
        (eraseTy rt (substParams (appendTys ts2 (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))) f))
completeFieldR sig rt g j xs kos es rco lr@(MkLeastRoles rsig _) nc d ld lc lf = case rcoEnds sig g rco d of
    IsTy2 u1 u2 -> case conParts (IsTy u1) of
        ConParts d' ts1 Refl -> case conArgs (IsTy u2) of
            IsTys ts2 Refl -> case fieldVal sig ld lc lf of
                IsTy f -> case lookupVal sig ld of
                    Got decl Refl -> case decl of
                        MkDecl _ cs' -> case lookupVal cs' lc of
                            Got con Refl -> case con of
                                MkCon slots -> case rolesDeclAt rsig ld of
                                    RolesDeclAt lrs _ rcons -> case rolesOfLookup rt lrs of
                                        Refl ->
                                            case nodeJoinData
                                                (newDefs sig rt)
                                                (eraseRoleArgs rt (rolesOf rt d') ts1)
                                                (eraseRoleArgs rt (rolesOf rt d') ts2)
                                                (lookupDataDef sig rt ld)
                                                (lookupDataDef sig rt ld)
                                                (completeR sig rt g rco lr nc d) of
                                                NodeJoin jaParams ->
                                                    case eraseEnvTysPushR rt slots j rco xs Zero kos es xs kos es of
                                                        Refl ->
                                                            let jb = joinArgsRefl (eraseTys rt (envTys slots xs es))
                                                             in case slotRoleLookup (rolesOf rt d') (roleConAt rcons lc) lf of
                                                                    SlotClosedCon -> joinRefl
                                                                    SlotRoleRep rp rty ->
                                                                        joinSubstParams
                                                                            (newDefs sig rt)
                                                                            rt
                                                                            (rolesOf rt d')
                                                                            ts1
                                                                            ts2
                                                                            (envTys slots xs es)
                                                                            (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))
                                                                            f
                                                                            jaParams
                                                                            jb
                                                                            rp
                                                                            NPRep
                                                                            rty
                                                                    SlotRoleNom rp rty ->
                                                                        joinSubstParams
                                                                            (newDefs sig rt)
                                                                            rt
                                                                            (rolesOf rt d')
                                                                            ts1
                                                                            ts2
                                                                            (envTys slots xs es)
                                                                            (envTys slots xs (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es))
                                                                            f
                                                                            jaParams
                                                                            jb
                                                                            rp
                                                                            NPNom
                                                                            rty

{- | Completeness for representational coercions in any context with no
coercion variables, under the least sound role table of @sig@.
-}
completeR ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    LeastRoles sig rt ->
    NoCoer g ->
    RCoHas sig g rco t1 t2 ->
    Join (newDefs sig rt) (eraseTy rt t1) (eraseTy rt t2)
completeR _ _ _ (RCoRefl _) _ _ RCRefl = joinRefl
completeR sig rt g (RCoSym rco) lr nc (RCSym c) = joinSym (completeR sig rt g rco lr nc c)
completeR sig rt g (RCoTrans r1 r2) lr nc (RCTrans d1 d2) = case rcoEnds sig g r1 d1 of
    IsTy2 _ m -> joinTrans (newDefs sig rt) (eraseTy rt m) (completeR sig rt g r1 lr nc d1) (completeR sig rt g r2 lr nc d2)
completeR sig rt g (RCoSub co) lr nc (RCSub c) = case coEnds sig g co c of
    IsTy2 u1 u2 -> njToJoin (newDefs sig rt) rt u1 u2 (completeN sig rt g co lr nc c)
completeR sig rt _ (RCoNew d ts) (MkLeastRoles rsig _) _ (RCNew ld kargs) =
    case rolesNewAt rsig ld of
        RolesNewAt lrs rl rty -> case rolesOfLookup rt lrs of
            Refl -> case lookupVal sig ld of
                Got decl Refl -> case decl of
                    MkNewDecl _ rep ->
                        case eraseSubstParams rt (rolesOf rt d) ts rep (kargsRoleLen kargs rl) NPRep rty of
                            Refl ->
                                joinStep
                                    (PNew (lookupNewDef sig rt ld) (parRefls (eraseRoleArgs rt (rolesOf rt d) ts)))
completeR sig rt g (RCoArr r1 r2) lr nc (RCArr d1 d2) = case rcoEnds sig g r1 d1 of
    IsTy2 a1 a2 -> case rcoEnds sig g r2 d2 of
        IsTy2 b1 b2 ->
            joinNode
                (newDefs sig rt)
                (Succ Zero)
                Zero
                (eraseTy rt a1 : eraseTy rt b1 : [])
                (eraseTy rt a2 : eraseTy rt b2 : [])
                (JACons (completeR sig rt g r1 lr nc d1) (JACons (completeR sig rt g r2 lr nc d2) JANil))
completeR sig rt g (RCoAll k r) lr nc (RCAll _ d) = case rcoEnds sig (EType k : g) r d of
    IsTy2 b1 b2 ->
        joinNode
            (newDefs sig rt)
            (Succ (Succ Zero))
            (kindTag k)
            (UBind (eraseTy rt b1) : [])
            (UBind (eraseTy rt b2) : [])
            (JACons (joinBind (completeR sig rt (EType k : g) r lr (NCType nc) d)) JANil)
completeR sig rt g (RCoPi a r) lr nc (RCPi _ d) = case rcoEnds sig (ERet a : g) r d of
    IsTy2 b1 b2 ->
        joinNode
            (newDefs sig rt)
            (Succ (Succ (Succ Zero)))
            Zero
            (eraseTy rt a : UBind (eraseTy rt b1) : [])
            (eraseTy rt a : UBind (eraseTy rt b2) : [])
            (JACons joinRefl (JACons (joinBind (completeR sig rt (ERet a : g) r lr (NCRet nc) d)) JANil))
completeR sig rt g (RCoCon d rargs) lr@(MkLeastRoles _ rmin) nc (RCCon rsig' l' args) =
    case rcoArgsEnds sig g rargs args of
        IsTys2 ts1 ts2 Refl Refl ->
            joinNode
                (newDefs sig rt)
                Zero
                d
                (eraseRoleArgs rt (rolesOf rt d) ts1)
                (eraseRoleArgs rt (rolesOf rt d) ts2)
                (completeRArgs sig rt g (rolesOf rt d) rargs lr nc (roleTableLeLookup rt d (rmin rsig') l') args)
completeR sig rt g (RCoDom rco) lr nc (RCDom c) = case rcoEnds sig g rco c of
    IsTy2 u1 u2 -> case arrDom (IsTy u1) of
        IsTy a1 -> case arrResult (IsTy u1) of
            IsTy b1 -> case arrDom (IsTy u2) of
                IsTy a2 -> case arrResult (IsTy u2) of
                    IsTy b2 ->
                        case nodeJoinSucc
                            (newDefs sig rt)
                            (eraseTy rt a1 : eraseTy rt b1 : [])
                            (eraseTy rt a2 : eraseTy rt b2 : [])
                            (completeR sig rt g rco lr nc c) of
                            NodeJoin (JACons j1 _) -> j1
completeR sig rt g (RCoCod rco) lr nc (RCCod c) = case rcoEnds sig g rco c of
    IsTy2 u1 u2 -> case arrDom (IsTy u1) of
        IsTy a1 -> case arrResult (IsTy u1) of
            IsTy b1 -> case arrDom (IsTy u2) of
                IsTy a2 -> case arrResult (IsTy u2) of
                    IsTy b2 ->
                        case nodeJoinSucc
                            (newDefs sig rt)
                            (eraseTy rt a1 : eraseTy rt b1 : [])
                            (eraseTy rt a2 : eraseTy rt b2 : [])
                            (completeR sig rt g rco lr nc c) of
                            NodeJoin (JACons _ (JACons j2 _)) -> j2
completeR sig rt g (RCoInst rco t) lr nc (RCInst c _) = case rcoEnds sig g rco c of
    IsTy2 u1 u2 -> case allBody (IsTy u1) of
        IsTy b1 -> case allBody (IsTy u2) of
            IsTy b2 ->
                case nodeJoinSucc
                    (newDefs sig rt)
                    (UBind (eraseTy rt b1) : [])
                    (UBind (eraseTy rt b2) : [])
                    (completeR sig rt g rco lr nc c) of
                    NodeJoin (JACons jb _) ->
                        case eraseInstTy rt b1 t of
                            Refl -> case eraseInstTy rt b2 t of
                                Refl ->
                                    joinSubst
                                        (newDefs sig rt)
                                        Zero
                                        (eraseTy rt t)
                                        (eraseTy rt b1)
                                        (eraseTy rt b2)
                                        (bindJoin jb)
completeR sig rt g (RCoPiDom rco) lr nc (RCPiDom c) = case rcoEnds sig g rco c of
    IsTy2 u1 u2 -> case piDom (IsTy u1) of
        IsTy a1 -> case piBody (IsTy u1) of
            IsTy b1 -> case piDom (IsTy u2) of
                IsTy a2 -> case piBody (IsTy u2) of
                    IsTy b2 ->
                        case nodeJoinSucc
                            (newDefs sig rt)
                            (eraseTy rt a1 : UBind (eraseTy rt b1) : [])
                            (eraseTy rt a2 : UBind (eraseTy rt b2) : [])
                            (completeR sig rt g rco lr nc c) of
                            NodeJoin (JACons j1 _) -> j1
completeR sig rt g (RCoInstR rco e) lr nc (RCInstR c _) = case rcoEnds sig g rco c of
    IsTy2 u1 u2 -> case piDom (IsTy u1) of
        IsTy a1 -> case piBody (IsTy u1) of
            IsTy b1 -> case piDom (IsTy u2) of
                IsTy a2 -> case piBody (IsTy u2) of
                    IsTy b2 ->
                        case nodeJoinSucc
                            (newDefs sig rt)
                            (eraseTy rt a1 : UBind (eraseTy rt b1) : [])
                            (eraseTy rt a2 : UBind (eraseTy rt b2) : [])
                            (completeR sig rt g rco lr nc c) of
                            NodeJoin (JACons _ (JACons jb _)) ->
                                case eraseInstTm rt b1 (ECastR e (RCoSym (RCoPiDom rco))) of
                                    Refl -> case eraseInstTm rt b2 e of
                                        Refl ->
                                            joinSubst
                                                (newDefs sig rt)
                                                Zero
                                                (eraseE rt e)
                                                (eraseTy rt b1)
                                                (eraseTy rt b2)
                                                (bindJoin jb)
completeR sig rt g (RCoCoInst rco co) lr nc (RCCoInst c _) = case rcoEnds sig g rco c of
    IsTy2 u1 u2 -> case coArrL (IsTy u1) of
        IsTy t1 -> case coArrR (IsTy u1) of
            IsTy t2 -> case coArrBody (IsTy u1) of
                IsTy b1 -> case coArrL (IsTy u2) of
                    IsTy v1 -> case coArrR (IsTy u2) of
                        IsTy v2 -> case coArrBody (IsTy u2) of
                            IsTy b2 ->
                                case nodeJoinSucc
                                    (newDefs sig rt)
                                    (eraseTy rt t1 : eraseTy rt t2 : UBind (eraseTy rt b1) : [])
                                    (eraseTy rt v1 : eraseTy rt v2 : UBind (eraseTy rt b2) : [])
                                    (completeR sig rt g rco lr nc c) of
                                    NodeJoin (JACons _ (JACons _ (JACons jb _))) ->
                                        case eraseInstCo rt b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))) of
                                            Refl -> case eraseInstCo rt b2 co of
                                                Refl ->
                                                    joinSubst
                                                        (newDefs sig rt)
                                                        Zero
                                                        (UNode Zero Zero [])
                                                        (eraseTy rt b1)
                                                        (eraseTy rt b2)
                                                        (bindJoin jb)
completeR sig rt g (RCoField j _ xs kos es rco) lr nc (RCField d ld lc lf _ _) =
    completeFieldR sig rt g j xs kos es rco lr nc d ld lc lf

-- | 'completeR' on the role-tagged arguments of 'RCoCon'.
completeRArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rs :: List Role) (rargs :: List RArg) ->
    LeastRoles sig rt ->
    NoCoer g ->
    RolesLe rs rs' ->
    RCoArgs sig g rargs rs' ts1 ts2 ->
    JoinArgs (newDefs sig rt) (eraseRoleArgs rt rs ts1) (eraseRoleArgs rt rs ts2)
completeRArgs _ _ _ [] [] _ _ RLENil RCoArgsNil = JANil
completeRArgs sig rt g (RPhant : rs) (_ : rargs) lr nc (RLECons _ restLe) args = case args of
    RCoArgsNom _ rest -> JACons joinRefl (completeRArgs sig rt g rs rargs lr nc restLe rest)
    RCoArgsRep _ rest -> JACons joinRefl (completeRArgs sig rt g rs rargs lr nc restLe rest)
    RCoArgsPhant rest -> JACons joinRefl (completeRArgs sig rt g rs rargs lr nc restLe rest)
completeRArgs sig rt g (RRep : rs) (rarg : rargs) lr nc (RLECons ge restLe) args = case args of
    RCoArgsNom c rest -> case rarg of
        RANom co -> case coEnds sig g co c of
            IsTy2 u1 u2 ->
                JACons
                    (njToJoin (newDefs sig rt) rt u1 u2 (completeN sig rt g co lr nc c))
                    (completeRArgs sig rt g rs rargs lr nc restLe rest)
    RCoArgsRep r rest -> case rarg of
        RARep rco ->
            JACons
                (completeR sig rt g rco lr nc r)
                (completeRArgs sig rt g rs rargs lr nc restLe rest)
    RCoArgsPhant _ -> case ge of {}
completeRArgs sig rt g (RNom : rs) (rarg : rargs) lr nc (RLECons ge restLe) args = case args of
    RCoArgsNom c rest -> case rarg of
        RANom co -> case coEnds sig g co c of
            IsTy2 u1 u2 ->
                JACons
                    (njToJoin (newDefs sig rt) rt u1 u2 (completeN sig rt g co lr nc c))
                    (completeRArgs sig rt g rs rargs lr nc restLe rest)
    RCoArgsRep _ _ -> case ge of {}
    RCoArgsPhant _ -> case ge of {}

{- | Consistency of promoted constructors (Lemma C.72): a closed nominal
coercion between two promoted constructors relates the same constructor.
-}
proIndex ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TPro d1 i1 ts1) (TPro d2 i2 ts2) ->
    i1 :~: i2
proIndex sig ws co c = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> case completeN sig rt [] co lr NCNil c of
        NJPro _ -> Refl
        NJIdx _ _ j -> case coEnds sig [] co c of
            IsTy2 u1 u2 -> case proArgs (IsTy u1) of
                IsTys ts1 Refl -> case proArgs (IsTy u2) of
                    IsTys ts2 Refl -> case conJoin (newDefs sig rt) (eraseTys rt ts1) (eraseTys rt ts2) j of
                        ConJoin _ -> Refl
        NJRigid r -> case r of {}

-- | A closed representational coercion between two 'TAll' types equates their kinds.
rClosedAllKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll k1 b1) (TAll k2 b2) ->
    k1 :~: k2
rClosedAllKind sig rt rco lr c = case rcoEnds sig [] rco c of
    IsTy2 u1 u2 -> case allParts (IsTy u1) of
        AllParts k1 b1 Refl -> case allParts (IsTy u2) of
            AllParts k2 b2 Refl ->
                case nodeJoinSucc
                    (newDefs sig rt)
                    (UBind (eraseTy rt b1) : [])
                    (UBind (eraseTy rt b2) : [])
                    (completeR sig rt [] rco lr NCNil c) of
                    NodeJoin _ -> kindTagInj k1 k2 Refl

-- | A closed representational coercion between two algebraic datatypes equates them.
rClosedDataEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) ->
    LeastRoles sig rt ->
    Lookup sig d1 (MkDecl ks1 cs1) ->
    Lookup sig d2 (MkDecl ks2 cs2) ->
    RCoHas sig [] rco (TCon d1 ts1) (TCon d2 ts2) ->
    d1 :~: d2
rClosedDataEq sig rt rco lr l1 l2 c = case rcoEnds sig [] rco c of
    IsTy2 u1 u2 -> case conParts (IsTy u1) of
        ConParts d1 ts1 Refl -> case conParts (IsTy u2) of
            ConParts d2 ts2 Refl ->
                case nodeJoinData
                    (newDefs sig rt)
                    (eraseRoleArgs rt (rolesOf rt d1) ts1)
                    (eraseRoleArgs rt (rolesOf rt d2) ts2)
                    (lookupDataDef sig rt l1)
                    (lookupDataDef sig rt l2)
                    (completeR sig rt [] rco lr NCNil c) of
                    NodeJoin _ -> Refl

-- | An algebraic datatype is not representationally equal to an arrow type.
rClosedDataNotArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (TCon d ts) (TArr a b) ->
    r
rClosedDataNotArr sig rt rco d ts a b lr ld c =
    nodeJoinDataSucc
        (newDefs sig rt)
        (eraseRoleArgs rt (rolesOf rt d) ts)
        (eraseTy rt a : eraseTy rt b : [])
        (lookupDataDef sig rt ld)
        (completeR sig rt [] rco lr NCNil c)

-- | An algebraic datatype is not representationally equal to a universal type.
rClosedDataNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (b :: Ty) ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (TCon d ts) (TAll k b) ->
    r
rClosedDataNotAll sig rt rco d ts b lr ld c =
    nodeJoinDataSucc
        (newDefs sig rt)
        (eraseRoleArgs rt (rolesOf rt d) ts)
        (UBind (eraseTy rt b) : [])
        (lookupDataDef sig rt ld)
        (completeR sig rt [] rco lr NCNil c)

-- | An algebraic datatype is not representationally equal to a dependent function type.
rClosedDataNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (a :: Ty) (b :: Ty) ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (TCon d ts) (TPi a b) ->
    r
rClosedDataNotPi sig rt rco d ts a b lr ld c =
    nodeJoinDataSucc
        (newDefs sig rt)
        (eraseRoleArgs rt (rolesOf rt d) ts)
        (eraseTy rt a : UBind (eraseTy rt b) : [])
        (lookupDataDef sig rt ld)
        (completeR sig rt [] rco lr NCNil c)

-- | An algebraic datatype is not representationally equal to a coercion arrow type.
rClosedDataNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (d :: Nat) (ts :: List Ty) (t1 :: Ty) (t2 :: Ty) (b :: Ty) ->
    LeastRoles sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    RCoHas sig [] rco (TCon d ts) (TCoArr t1 t2 b) ->
    r
rClosedDataNotCoArr sig rt rco d ts t1 t2 b lr ld c =
    nodeJoinDataSucc
        (newDefs sig rt)
        (eraseRoleArgs rt (rolesOf rt d) ts)
        (eraseTy rt t1 : eraseTy rt t2 : UBind (eraseTy rt b) : [])
        (lookupDataDef sig rt ld)
        (completeR sig rt [] rco lr NCNil c)

-- | An arrow type is not representationally equal to a universal type.
rClosedArrNotAll ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (c :: Ty) ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr a b) (TAll k c) ->
    r
rClosedArrNotAll sig rt rco a b c lr d =
    case nodeJoinSucc
        (newDefs sig rt)
        (eraseTy rt a : eraseTy rt b : [])
        (UBind (eraseTy rt c) : [])
        (completeR sig rt [] rco lr NCNil d) of

-- | An arrow type is not representationally equal to a dependent function type.
rClosedArrNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (c :: Ty) (d :: Ty) ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr a b) (TPi c d) ->
    r
rClosedArrNotPi sig rt rco a b c d lr p =
    case nodeJoinSucc
        (newDefs sig rt)
        (eraseTy rt a : eraseTy rt b : [])
        (eraseTy rt c : UBind (eraseTy rt d) : [])
        (completeR sig rt [] rco lr NCNil p) of

-- | An arrow type is not representationally equal to a coercion arrow type.
rClosedArrNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TArr a b) (TCoArr t1 t2 c) ->
    r
rClosedArrNotCoArr sig rt rco a b t1 t2 c lr p =
    case nodeJoinSucc
        (newDefs sig rt)
        (eraseTy rt a : eraseTy rt b : [])
        (eraseTy rt t1 : eraseTy rt t2 : UBind (eraseTy rt c) : [])
        (completeR sig rt [] rco lr NCNil p) of

-- | A universal type is not representationally equal to a dependent function type.
rClosedAllNotPi ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (b :: Ty) (a :: Ty) (c :: Ty) ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll k b) (TPi a c) ->
    r
rClosedAllNotPi sig rt rco b a c lr p =
    case nodeJoinSucc
        (newDefs sig rt)
        (UBind (eraseTy rt b) : [])
        (eraseTy rt a : UBind (eraseTy rt c) : [])
        (completeR sig rt [] rco lr NCNil p) of

-- | A universal type is not representationally equal to a coercion arrow type.
rClosedAllNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TAll k b) (TCoArr t1 t2 c) ->
    r
rClosedAllNotCoArr sig rt rco b t1 t2 c lr p =
    case nodeJoinSucc
        (newDefs sig rt)
        (UBind (eraseTy rt b) : [])
        (eraseTy rt t1 : eraseTy rt t2 : UBind (eraseTy rt c) : [])
        (completeR sig rt [] rco lr NCNil p) of

-- | A dependent function type is not representationally equal to a coercion arrow type.
rClosedPiNotCoArr ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (a :: Ty) (b :: Ty) (t1 :: Ty) (t2 :: Ty) (c :: Ty) ->
    LeastRoles sig rt ->
    RCoHas sig [] rco (TPi a b) (TCoArr t1 t2 c) ->
    r
rClosedPiNotCoArr sig rt rco a b t1 t2 c lr p =
    case nodeJoinSucc
        (newDefs sig rt)
        (eraseTy rt a : UBind (eraseTy rt b) : [])
        (eraseTy rt t1 : eraseTy rt t2 : UBind (eraseTy rt c) : [])
        (completeR sig rt [] rco lr NCNil p) of
