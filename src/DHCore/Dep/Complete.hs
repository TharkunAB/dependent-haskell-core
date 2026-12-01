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

import DHCore.Dep.Agree (IdxForm (..), IdxForms (..), Rigid (..), envTysFromAppend, reflectIdx)
import DHCore.Dep.Context (
    Got (..),
    IsTy (..),
    IsTy2 (..),
    IsTys (..),
    IsTys2 (..),
    NoCoer (..),
    RolesNewAt (..),
    allBody,
    arrDom,
    arrResult,
    coEnds,
    coEndsArgs,
    conArgs,
    fieldVal,
    lookupVal,
    noCoerLookup,
    piBody,
    piDom,
    proArgs,
    rcoArgsEnds,
    rcoEnds,
    rolesNewAt,
 )
import DHCore.Dep.Ends (pushEsOrd (..))
import DHCore.Dep.Erase
import DHCore.Dep.Par
import DHCore.Dep.Roles (LeastRoles (..), NotPhant (..), RolesLe (..), roleTableLeLookup, rolesOfLookup)
import DHCore.Dep.Sig (Decl (..), FoField (..), FoFields (..), Role (..), RoleTable, envTysFrom (..), rolesOf (..), slotOrder (..))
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
variables. See Note [Nominal joinability].
-}
completeN ::
    foreach (defs :: NewDefs) (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    NoCoer g ->
    CoHas sig g co t1 t2 ->
    NomJoin defs rt t1 t2
completeN _ _ _ _ (CoRefl t) _ CRefl = njRefl t
completeN defs sig rt g (CoSym co) nc (CSym c) = njSym (completeN defs sig rt g co nc c)
completeN defs sig rt g (CoTrans c1 c2) nc (CTrans d1 d2) = case coEnds sig g c1 d1 of
    IsTy2 u1 m -> case coEnds sig g c2 d2 of
        IsTy2 _ u3 -> njTrans defs rt u1 m u3 (completeN defs sig rt g c1 nc d1) (completeN defs sig rt g c2 nc d2)
completeN _ _ _ g (CoVar _) nc (CVar l) = noCoerLookup g nc l
completeN defs sig rt g (CoCon _ kos) nc (CCon cs) = NJCon (completeNArgs defs sig rt g kos nc cs)
completeN defs sig rt g (CoPro _ _ kos) nc (CPro cs) = NJPro (completeNArgs defs sig rt g kos nc cs)
completeN _ sig rt _ (CoStep e e') _ (CStep st de') = case eraseReflect rt e' of
    Refl -> NJIdx IxTm (reflectIdx e' de') (joinStep (stepPar rt sig e st))
completeN defs sig rt g (CoNth _ co) nc (CNthCon c l1 l2) = case completeN defs sig rt g co nc c of
    NJCon as -> njAt as l1 l2
    NJIdx f _ _ -> case f of {}
    NJRigid r -> case r of {}
completeN defs sig rt g (CoNth k co) nc (CNthPro c l1 l2) = case completeN defs sig rt g co nc c of
    NJPro as -> njAt as l1 l2
    NJIdx (IxPro fs1) (IxPro fs2) j -> case coEnds sig g co c of
        IsTy2 u1 u2 -> case proArgs (IsTy u1) of
            IsTys ts1 Refl -> case proArgs (IsTy u2) of
                IsTys ts2 Refl -> case conJoin defs (eraseTys rt ts1) (eraseTys rt ts2) j of
                    ConJoin ja -> case lookupErase rt l1 of
                        Refl -> case lookupErase rt l2 of
                            Refl -> NJIdx (idxAt fs1 l1) (idxAt fs2 l2) (joinNth ja k)
    NJRigid r -> case r of {}
completeN _ _ _ _ (CoCall f []) _ (CCall CoArgsNil) = njRefl (reflect f)
completeN defs sig rt g (CoCall f (co : kos)) nc (CCall (CoArgsCons c cs)) =
    callNomJoin defs sig rt g f co kos nc c cs
completeN defs sig rt g (CoField j _ xs kos es co) nc (CField c ld lc lf fo ok) = case completeN defs sig rt g co nc c of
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

-- | The non-empty call case of 'completeN'.
callNomJoin ::
    forall t1 t2 ts1 ts2.
    foreach (defs :: NewDefs) (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (f :: Expr) (co :: Co) (kos :: List Co) ->
    NoCoer g ->
    CoHas sig g co t1 t2 ->
    CoArgs sig g kos ts1 ts2 ->
    NomJoin defs rt (reflect (applyArgs f (unreflects (t1 : ts1)))) (reflect (applyArgs f (unreflects (t2 : ts2))))
callNomJoin defs sig rt g f co kos nc c cs =
    case coEndsArgs sig g (co : kos) (CoArgsCons c cs) of
        IsTys2 us1 us2 Refl Refl -> case callErase rt f us1 of
            Refl -> case callErase rt f us2 of
                Refl ->
                    NJIdx
                        (callIdxL @f @(unreflect t1) cs)
                        (callIdxR @f @(unreflect t2) cs)
                        ( joinApply
                            defs
                            (eraseE rt f)
                            (eraseTys rt us1)
                            (eraseTys rt us2)
                            (njArgsToJoin defs rt us1 us2 (completeNArgs defs sig rt g (co : kos) nc (CoArgsCons c cs)))
                        )

-- | 'completeN' on each coercion of a list.
completeNArgs ::
    foreach (defs :: NewDefs) (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kos :: List Co) ->
    NoCoer g ->
    CoArgs sig g kos ts1 ts2 ->
    NomJoinArgs defs rt ts1 ts2
completeNArgs _ _ _ _ [] _ CoArgsNil = NJANil
completeNArgs defs sig rt g (co : kos) nc (CoArgsCons c cs) =
    NJACons (completeN defs sig rt g co nc c) (completeNArgs defs sig rt g kos nc cs)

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
completeR sig rt g (RCoSub co) _ nc (RCSub c) = case coEnds sig g co c of
    IsTy2 u1 u2 -> njToJoin (newDefs sig rt) rt u1 u2 (completeN (newDefs sig rt) sig rt g co nc c)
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
                    (njToJoin (newDefs sig rt) rt u1 u2 (completeN (newDefs sig rt) sig rt g co nc c))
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
                    (njToJoin (newDefs sig rt) rt u1 u2 (completeN (newDefs sig rt) sig rt g co nc c))
                    (completeRArgs sig rt g rs rargs lr nc restLe rest)
    RCoArgsRep _ _ -> case ge of {}
    RCoArgsPhant _ -> case ge of {}

{- | Consistency of promoted constructors (Lemma C.72): a closed nominal
coercion between two promoted constructors relates the same constructor.
-}
proIndex :: foreach (sig :: Sig) (co :: Co) -> CoHas sig [] co (TPro d1 i1 ts1) (TPro d2 i2 ts2) -> i1 :~: i2
proIndex sig co c = case completeN [] sig [] [] co NCNil c of
    NJPro _ -> Refl
    NJIdx _ _ j -> case coEnds sig [] co c of
        IsTy2 u1 u2 -> case proArgs (IsTy u1) of
            IsTys ts1 Refl -> case proArgs (IsTy u2) of
                IsTys ts2 Refl -> case conJoin [] (eraseTys [] ts1) (eraseTys [] ts2) j of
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
