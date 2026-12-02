{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Least sound role inference for signatures of the second kernel. See
Note [Least sound role table].
-}
module DHCore.Dep.Roles (
    NotPhant (..),
    notPhantGe (..),
    roleGeRefl (..),
    roleGeTrans (..),
    RoleLe (..),
    ListLE (..),
    RolesLe,
    RoleTableLe,
    rolesLeRefl (..),
    rolesLeTrans (..),
    roleTableLeRefl (..),
    roleTableLeLookup (..),
    rolesOfLookup (..),
    LeastRoles (..),
    HasLeastRoles (..),
    inferLeastRoles (..),
) where

import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Decision (Dec (..), Not, absurd)
import Data.Kind (Type)
import Data.Lattice.FixedPoint.Dependent (
    InvFiniteHeightSystem (..),
    IsInvLeastPrefixedPoint (..),
    ListLE (..),
    invLeastPrefixedPoint,
    listDecEqLe,
    listLERefl,
    listLETrans,
    listSlack (..),
    listSlackLe,
    listSlackStrict,
 )
import Data.List.Dependent.All (Prefix (..))
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..), LTNat)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import GHC.List (List)

{- Note [Least sound role table]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'RCCon' existentially packs a sound role table ('RolesSig sig rt'). Two
'RCCon' nodes in one representational coercion can pick different sound
role tables, so completeness ('DHCore.Dep.Complete.completeR') needs one
sound role table @rt@ that is at most every sound role table of @sig@
(under @RPhant <= RRep <= RNom@).

'inferLeastRoles' constructs such a table for every well-formed signature
('WfSig sig'). It starts from all-phantom roles ('initRoles') and iterates
one monotone demand pass ('stepDecls') bounded by the total distance to
all-nominal ('tableSlack'). Each pass keeps @rt <= rt'@ for every sound
@rt'@ ('stepDeclsLe'), and a fixed point (or zero slack) satisfies
'RolesSig' ('stepDeclsOk').
-}

-- | Preorder view of 'RoleGe' (@RoleLe a b@ means @a <= b@).
type RoleLe :: Role -> Role -> Type
data RoleLe a b where
    MkRoleLe :: RoleGe b a -> RoleLe a b

-- | Pointwise order on role lists: @RolesLe small big@ means @big >= small@.
type RolesLe = ListLE RoleLe

-- | Pointwise order on role tables: @RoleTableLe small big@ means @big >= small@.
type RoleTableLe = ListLE RolesLe

-- | A role table @rt@ that is sound for @sig@ and at most every sound role table.
type LeastRoles :: Sig -> RoleTable -> Type
data LeastRoles sig rt where
    MkLeastRoles ::
        RolesSig sig rt ->
        (forall rt'. RolesSig sig rt' -> RoleTableLe rt rt') ->
        LeastRoles sig rt

-- | Existential package of a least sound role table for @sig@.
type HasLeastRoles :: Sig -> Type
data HasLeastRoles sig where
    HasLeastRoles :: foreach (rt :: RoleTable) -> LeastRoles sig rt -> HasLeastRoles sig

-- | Reflexivity of 'RoleGe'.
roleGeRefl :: foreach (r :: Role) -> RoleGe r r
roleGeRefl RPhant = RGPhant
roleGeRefl RRep = RGRep
roleGeRefl RNom = RGNom

-- | Transitivity of 'RoleGe'.
roleGeTrans :: RoleGe r3 r2 -> RoleGe r2 r1 -> RoleGe r3 r1
roleGeTrans _ RGPhant = RGPhant
roleGeTrans RGRep RGRep = RGRep
roleGeTrans RGNom _ = RGNom

-- | Monotonicity of 'composeRole' in both arguments.
composeRoleMono ::
    RoleGe req2 req1 ->
    RoleGe r2 r1 ->
    RoleGe (composeRole req2 r2) (composeRole req1 r1)
composeRoleMono RGPhant _ = RGPhant
composeRoleMono RGRep ge = ge
composeRoleMono RGNom _ = RGNom

-- | Reflexivity of 'RolesLe'.
rolesLeRefl :: foreach (rs :: List Role) -> RolesLe rs rs
rolesLeRefl = listLERefl (\r -> MkRoleLe (roleGeRefl r))

-- | Transitivity of 'RolesLe'.
rolesLeTrans :: RolesLe a b -> RolesLe b c -> RolesLe a c
rolesLeTrans = listLETrans (\(MkRoleLe g1) (MkRoleLe g2) -> MkRoleLe (roleGeTrans g2 g1))

-- | Reflexivity of 'RoleTableLe'.
roleTableLeRefl :: foreach (rt :: RoleTable) -> RoleTableLe rt rt
roleTableLeRefl = listLERefl rolesLeRefl

-- | Lookup in a 'RoleTableLe' relation gives 'RolesLe' at @rolesOf@.
roleTableLeLookup ::
    foreach (rt1 :: RoleTable) (d :: Nat) ->
    RoleTableLe rt1 rt2 ->
    Lookup rt2 d rs2 ->
    RolesLe (rolesOf rt1 d) rs2
roleTableLeLookup [] _ ListLENil l = case l of {}
roleTableLeLookup (_ : _) Zero (ListLECons le _) LHere = le
roleTableLeLookup (_ : rt1) (Succ d) (ListLECons _ rest) (LThere l) = roleTableLeLookup rt1 d rest l

-- | 'rolesOf' agrees with 'Lookup'.
rolesOfLookup :: foreach (rt :: RoleTable) -> Lookup rt d rs -> rolesOf rt d :~: rs
rolesOfLookup [] l = case l of {}
rolesOfLookup (_ : _) LHere = Refl
rolesOfLookup (_ : rt) (LThere l) = rolesOfLookup rt l

-- | Upper bound of two roles.
maxRole :: Role -> Role -> Role
maxRole RPhant r = r
maxRole RRep RPhant = RRep
maxRole RRep RRep = RRep
maxRole RRep RNom = RNom
maxRole RNom _ = RNom

-- | @maxRole a b >= a@.
maxRoleGeL :: foreach (a :: Role) (b :: Role) -> RoleGe (maxRole a b) a
maxRoleGeL RPhant _ = RGPhant
maxRoleGeL RRep RPhant = RGRep
maxRoleGeL RRep RRep = RGRep
maxRoleGeL RRep RNom = RGNom
maxRoleGeL RNom _ = RGNom

-- | @maxRole a b >= b@.
maxRoleGeR :: foreach (a :: Role) (b :: Role) -> RoleGe (maxRole a b) b
maxRoleGeR RPhant r = roleGeRefl r
maxRoleGeR RRep RPhant = RGPhant
maxRoleGeR RRep RRep = RGRep
maxRoleGeR RRep RNom = RGNom
maxRoleGeR RNom _ = RGNom

-- | Least upper bound property of 'maxRole'.
maxRoleLub :: foreach (a :: Role) (b :: Role) -> RoleGe c a -> RoleGe c b -> RoleGe c (maxRole a b)
maxRoleLub RPhant _ _ gb = gb
maxRoleLub RRep RPhant ga _ = ga
maxRoleLub RRep RRep ga _ = ga
maxRoleLub RRep RNom _ gb = gb
maxRoleLub RNom _ ga _ = ga

-- | Prepend @d@ nominal roles to a role list.
prependNom :: Nat -> List Role -> List Role
prependNom Zero rs = rs
prependNom (Succ d) rs = RNom : prependNom d rs

-- | Initial all-phantom role list for parameter kinds.
initParams :: List Kind -> List Role
initParams [] = []
initParams (_ : ks) = RPhant : initParams ks

-- | Initial all-phantom role list for one declaration.
initDecl :: Decl -> List Role
initDecl (MkDecl ks _) = initParams ks
initDecl (MkNewDecl ks _) = initParams ks

-- | Initial all-phantom role table for a signature.
initRoles :: Sig -> RoleTable
initRoles [] = []
initRoles (d : ds) = initDecl d : initRoles ds

-- | Bump the role at index @p@ of @rs@ to at least @req@.
bumpAt :: Nat -> Role -> List Role -> List Role
bumpAt _ _ [] = []
bumpAt Zero req (r : rs) = maxRole r req : rs
bumpAt (Succ p) req (r : rs) = r : bumpAt p req rs

-- | Bump parameter @x - d@ of @rs@ to at least @req@, if @x >= d@.
bumpVar :: Nat -> Nat -> Role -> List Role -> List Role
bumpVar Zero p req rs = bumpAt p req rs
bumpVar (Succ _) Zero _ rs = rs
bumpVar (Succ d) (Succ x) req rs = bumpVar d x req rs

-- | Bump parameter roles for demands in a type at outer demand @req@.
bumpTy :: RoleTable -> Nat -> Ty -> Role -> List Role -> List Role
bumpTy _ _ _ RPhant rs = rs
bumpTy rt d t RRep rs = bumpTyAct rt d t RRep rs
bumpTy rt d t RNom rs = bumpTyAct rt d t RNom rs

-- | Bump parameter roles for nominal demands inside a kind.
bumpKind :: RoleTable -> Nat -> Kind -> List Role -> List Role
bumpKind _ _ KType rs = rs
bumpKind rt d (KTy a) rs = bumpTy rt d a RNom rs

-- | 'bumpTy' at a non-phantom demand.
bumpTyAct :: RoleTable -> Nat -> Ty -> Role -> List Role -> List Role
bumpTyAct _ d (TVar x) req rs = bumpVar d x req rs
bumpTyAct rt d (TArr a b) req rs = bumpTy rt d b req (bumpTy rt d a req rs)
bumpTyAct rt d (TAll k b) req rs = bumpTy rt (Succ d) b req (bumpKind rt d k rs)
bumpTyAct rt d (TPi a b) req rs = bumpTy rt (Succ d) b req (bumpTy rt d a RNom rs)
bumpTyAct rt d (TCoArr t1 t2 b) req rs = bumpTy rt (Succ d) b req (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs))
bumpTyAct rt d (TCon dc us) req rs = bumpArgs rt d us (rolesOf rt dc) req rs
bumpTyAct rt d (TPro _ _ ts fs) _ rs = bumpTys rt d fs RNom (bumpTys rt d ts RNom rs)
bumpTyAct _ _ (TTm _) _ rs = rs

-- | 'bumpTy' on the arguments of a type constructor against its declared roles.
bumpArgs :: RoleTable -> Nat -> List Ty -> List Role -> Role -> List Role -> List Role
bumpArgs _ _ [] _ _ rs = rs
bumpArgs _ _ (_ : _) [] _ rs = rs
bumpArgs rt d (u : us) (r : drs) req rs = bumpArgs rt d us drs req (bumpTy rt d u (composeRole req r) rs)

-- | 'bumpTy' on a list of types at one demand.
bumpTys :: RoleTable -> Nat -> List Ty -> Role -> List Role -> List Role
bumpTys _ _ [] _ rs = rs
bumpTys rt d (u : us) req rs = bumpTys rt d us req (bumpTy rt d u req rs)

-- | 'bumpTy' on one constructor slot.
bumpSlot :: RoleTable -> Slot -> List Role -> List Role
bumpSlot _ (SEx _) rs = rs
bumpSlot rt (SEq (MkEqn l r)) rs = bumpTy rt Zero r RNom (bumpTy rt Zero l RNom rs)
bumpSlot rt (SField f) rs = bumpTy rt Zero f RRep rs
bumpSlot rt (SRField f) rs = bumpTy rt Zero f RRep rs

-- | 'bumpSlot' on a constructor telescope.
bumpSlots :: RoleTable -> List Slot -> List Role -> List Role
bumpSlots _ [] rs = rs
bumpSlots rt (s : slots) rs = bumpSlots rt slots (bumpSlot rt s rs)

-- | 'bumpSlots' on one constructor.
bumpCon :: RoleTable -> Con -> List Role -> List Role
bumpCon rt (MkCon slots) rs = bumpSlots rt slots rs

-- | 'bumpCon' on a list of constructors.
bumpCons :: RoleTable -> List Con -> List Role -> List Role
bumpCons _ [] rs = rs
bumpCons rt (c : cs) rs = bumpCons rt cs (bumpCon rt c rs)

-- | One demand pass for one declaration.
stepDecl :: RoleTable -> Decl -> List Role -> List Role
stepDecl rt (MkDecl _ cs) rs = bumpCons rt cs rs
stepDecl rt (MkNewDecl _ rep) rs = bumpTy rt Zero rep RRep rs

-- | One demand pass over a list of declarations.
stepDecls :: RoleTable -> List Decl -> RoleTable -> RoleTable
stepDecls _ [] _ = []
stepDecls _ (_ : _) [] = []
stepDecls rt (decl : ds) (rs : rts) = stepDecl rt decl rs : stepDecls rt ds rts

-- | Shape witness: a role table matches the parameter counts of declarations.
type ShapeDecls :: List Decl -> RoleTable -> Type
data ShapeDecls ds rt where
    SDNil :: ShapeDecls [] []
    SDDecl :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkDecl ks cs : ds) (rs : rts)
    SDNew :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkNewDecl ks rep : ds) (rs : rts)

-- | A role list lookup together with its length match.
type ShapeLookup :: RoleTable -> Nat -> List Kind -> Type
data ShapeLookup rt d ks where
    ShapeLookup :: Lookup rt d drs -> RoleLen ks drs -> ShapeLookup rt d ks

-- | 'ShapeDecls' lookup for an algebraic datatype.
shapeLookupDecl ::
    ShapeDecls ds rt ->
    Lookup ds d (MkDecl ks cs) ->
    ShapeLookup rt d ks
shapeLookupDecl SDNil l = case l of {}
shapeLookupDecl (SDDecl rl _) LHere = ShapeLookup LHere rl
shapeLookupDecl (SDDecl _ rest) (LThere l) = case shapeLookupDecl rest l of
    ShapeLookup l' rl -> ShapeLookup (LThere l') rl
shapeLookupDecl (SDNew _ rest) (LThere l) = case shapeLookupDecl rest l of
    ShapeLookup l' rl -> ShapeLookup (LThere l') rl

-- | 'ShapeDecls' lookup for a newtype.
shapeLookupNew ::
    ShapeDecls ds rt ->
    Lookup ds d (MkNewDecl ks rep) ->
    ShapeLookup rt d ks
shapeLookupNew SDNil l = case l of {}
shapeLookupNew (SDNew rl _) LHere = ShapeLookup LHere rl
shapeLookupNew (SDDecl _ rest) (LThere l) = case shapeLookupNew rest l of
    ShapeLookup l' rl -> ShapeLookup (LThere l') rl
shapeLookupNew (SDNew _ rest) (LThere l) = case shapeLookupNew rest l of
    ShapeLookup l' rl -> ShapeLookup (LThere l') rl

-- | 'RolesLe' keeps 'RoleLen'.
roleLenLe :: RoleLen ks rs1 -> RolesLe rs1 rs2 -> RoleLen ks rs2
roleLenLe RLNil ListLENil = RLNil
roleLenLe (RLCons rl) (ListLECons _ le) = RLCons (roleLenLe rl le)

-- | 'RoleTableLe' keeps 'ShapeDecls'.
shapeLe :: ShapeDecls ds rt1 -> RoleTableLe rt1 rt2 -> ShapeDecls ds rt2
shapeLe SDNil ListLENil = SDNil
shapeLe (SDDecl rl rest) (ListLECons le rtle) = SDDecl (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDNew rl rest) (ListLECons le rtle) = SDNew (roleLenLe rl le) (shapeLe rest rtle)

-- | 'initParams' matches parameter kinds.
initParamsLen :: foreach (ks :: List Kind) -> RoleLen ks (initParams ks)
initParamsLen [] = RLNil
initParamsLen (_ : ks) = RLCons (initParamsLen ks)

-- | 'initRoles' has the shape of @sig@.
initRolesShape :: foreach (sig :: Sig) -> ShapeDecls sig (initRoles sig)
initRolesShape [] = SDNil
initRolesShape (MkDecl ks _ : ds) = SDDecl (initParamsLen ks) (initRolesShape ds)
initRolesShape (MkNewDecl ks _ : ds) = SDNew (initParamsLen ks) (initRolesShape ds)

-- | 'initParams' is at most any role list of the same length.
initParamsLe :: foreach (ks :: List Kind) -> RoleLen ks rs -> RolesLe (initParams ks) rs
initParamsLe [] RLNil = ListLENil
initParamsLe (_ : ks) (RLCons rl) = ListLECons (MkRoleLe RGPhant) (initParamsLe ks rl)

-- | 'initRoles' is at most any sound role table.
initRolesLe :: foreach (ds :: List Decl) -> RolesOk sig rt ds rts -> RoleTableLe (initRoles ds) rts
initRolesLe [] RolesNil = ListLENil
initRolesLe (MkDecl ks _ : ds) (RolesDecl rl _ rest) = ListLECons (initParamsLe ks rl) (initRolesLe ds rest)
initRolesLe (MkNewDecl ks _ : ds) (RolesNew rl _ rest) = ListLECons (initParamsLe ks rl) (initRolesLe ds rest)

-- | Monotonicity of 'bumpAt'.
bumpAtMono :: foreach (p :: Nat) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpAt p req rs)
bumpAtMono _ _ [] = ListLENil
bumpAtMono Zero req (r : rs) = ListLECons (MkRoleLe (maxRoleGeL r req)) (rolesLeRefl rs)
bumpAtMono (Succ p) req (r : rs) = ListLECons (MkRoleLe (roleGeRefl r)) (bumpAtMono p req rs)

-- | Monotonicity of 'bumpVar'.
bumpVarMono :: foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpVar d x req rs)
bumpVarMono Zero p req rs = bumpAtMono p req rs
bumpVarMono (Succ _) Zero _ rs = rolesLeRefl rs
bumpVarMono (Succ d) (Succ x) req rs = bumpVarMono d x req rs

-- | Monotonicity of 'bumpTy'.
bumpTyMono :: foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpTy rt d t req rs)
bumpTyMono _ _ _ RPhant rs = rolesLeRefl rs
bumpTyMono rt d t RRep rs = bumpTyActMono rt d t RRep rs
bumpTyMono rt d t RNom rs = bumpTyActMono rt d t RNom rs

-- | Monotonicity of 'bumpKind'.
bumpKindMono :: foreach (rt :: RoleTable) (d :: Nat) (k :: Kind) (rs :: List Role) -> RolesLe rs (bumpKind rt d k rs)
bumpKindMono _ _ KType rs = rolesLeRefl rs
bumpKindMono rt d (KTy a) rs = bumpTyMono rt d a RNom rs

-- | Monotonicity of 'bumpTyAct'.
bumpTyActMono :: foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpTyAct rt d t req rs)
bumpTyActMono _ d (TVar x) req rs = bumpVarMono d x req rs
bumpTyActMono rt d (TArr a b) req rs =
    rolesLeTrans (bumpTyMono rt d a req rs) (bumpTyMono rt d b req (bumpTy rt d a req rs))
bumpTyActMono rt d (TAll k b) req rs =
    rolesLeTrans (bumpKindMono rt d k rs) (bumpTyMono rt (Succ d) b req (bumpKind rt d k rs))
bumpTyActMono rt d (TPi a b) req rs =
    rolesLeTrans (bumpTyMono rt d a RNom rs) (bumpTyMono rt (Succ d) b req (bumpTy rt d a RNom rs))
bumpTyActMono rt d (TCoArr t1 t2 b) req rs =
    rolesLeTrans
        (bumpTyMono rt d t1 RNom rs)
        ( rolesLeTrans
            (bumpTyMono rt d t2 RNom (bumpTy rt d t1 RNom rs))
            (bumpTyMono rt (Succ d) b req (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs)))
        )
bumpTyActMono rt d (TCon dc us) req rs = bumpArgsMono rt d us (rolesOf rt dc) req rs
bumpTyActMono rt d (TPro _ _ ts fs) _ rs =
    rolesLeTrans (bumpTysMono rt d ts RNom rs) (bumpTysMono rt d fs RNom (bumpTys rt d ts RNom rs))
bumpTyActMono _ _ (TTm _) _ rs = rolesLeRefl rs

-- | Monotonicity of 'bumpArgs'.
bumpArgsMono ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (drs :: List Role) (req :: Role) (rs :: List Role) ->
    RolesLe rs (bumpArgs rt d us drs req rs)
bumpArgsMono _ _ [] _ _ rs = rolesLeRefl rs
bumpArgsMono _ _ (_ : _) [] _ rs = rolesLeRefl rs
bumpArgsMono rt d (u : us) (r : drs) req rs =
    rolesLeTrans
        (bumpTyMono rt d u (composeRole req r) rs)
        (bumpArgsMono rt d us drs req (bumpTy rt d u (composeRole req r) rs))

-- | Monotonicity of 'bumpTys'.
bumpTysMono ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    RolesLe rs (bumpTys rt d us req rs)
bumpTysMono _ _ [] _ rs = rolesLeRefl rs
bumpTysMono rt d (u : us) req rs =
    rolesLeTrans
        (bumpTyMono rt d u req rs)
        (bumpTysMono rt d us req (bumpTy rt d u req rs))

-- | Monotonicity of 'bumpSlot'.
bumpSlotMono :: foreach (rt :: RoleTable) (s :: Slot) (rs :: List Role) -> RolesLe rs (bumpSlot rt s rs)
bumpSlotMono _ (SEx _) rs = rolesLeRefl rs
bumpSlotMono rt (SEq (MkEqn l r)) rs =
    rolesLeTrans (bumpTyMono rt Zero l RNom rs) (bumpTyMono rt Zero r RNom (bumpTy rt Zero l RNom rs))
bumpSlotMono rt (SField f) rs = bumpTyMono rt Zero f RRep rs
bumpSlotMono rt (SRField f) rs = bumpTyMono rt Zero f RRep rs

-- | Monotonicity of 'bumpSlots'.
bumpSlotsMono :: foreach (rt :: RoleTable) (slots :: List Slot) (rs :: List Role) -> RolesLe rs (bumpSlots rt slots rs)
bumpSlotsMono _ [] rs = rolesLeRefl rs
bumpSlotsMono rt (s : slots) rs =
    rolesLeTrans (bumpSlotMono rt s rs) (bumpSlotsMono rt slots (bumpSlot rt s rs))

-- | Monotonicity of 'bumpCon'.
bumpConMono :: foreach (rt :: RoleTable) (c :: Con) (rs :: List Role) -> RolesLe rs (bumpCon rt c rs)
bumpConMono rt (MkCon slots) rs = bumpSlotsMono rt slots rs

-- | Monotonicity of 'bumpCons'.
bumpConsMono :: foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) -> RolesLe rs (bumpCons rt cs rs)
bumpConsMono _ [] rs = rolesLeRefl rs
bumpConsMono rt (c : cs) rs =
    rolesLeTrans (bumpConMono rt c rs) (bumpConsMono rt cs (bumpCon rt c rs))

-- | Monotonicity of 'stepDecl'.
stepDeclMono :: foreach (rt :: RoleTable) (decl :: Decl) (rs :: List Role) -> RolesLe rs (stepDecl rt decl rs)
stepDeclMono rt (MkDecl _ cs) rs = bumpConsMono rt cs rs
stepDeclMono rt (MkNewDecl _ rep) rs = bumpTyMono rt Zero rep RRep rs

-- | Monotonicity of 'stepDecls'.
stepDeclsMono ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    ShapeDecls ds rts ->
    RoleTableLe rts (stepDecls rt ds rts)
stepDeclsMono _ [] [] SDNil = ListLENil
stepDeclsMono rt (decl : ds) (rs : rts) (SDDecl _ rest) =
    ListLECons (stepDeclMono rt decl rs) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (decl : ds) (rs : rts) (SDNew _ rest) =
    ListLECons (stepDeclMono rt decl rs) (stepDeclsMono rt ds rts rest)

-- | Reflexivity of 'Prefix' from 'RolesLe'.
peRefl :: RolesLe rs rs' -> Prefix rs' rs'
peRefl ListLENil = PrefixNil
peRefl (ListLECons _ rest) = PrefixCons (peRefl rest)

-- | Appending at the end preserves 'Prefix'.
peSnoc :: Prefix pref full -> Prefix pref (snocRole full r)
peSnoc PrefixNil = PrefixNil
peSnoc (PrefixCons p) = PrefixCons (peSnoc p)

-- | 'bumpAt' stays below any sound role list.
bumpAtLe ::
    foreach (p :: Nat) (req :: Role) (rs :: List Role) ->
    RolesLe rs rs' ->
    Prefix rs' full ->
    Lookup full p r' ->
    RoleGe r' req ->
    RolesLe (bumpAt p req rs) rs'
bumpAtLe p req rs le pe l ge = case rs of
    [] -> case le of
        ListLENil -> case p of
            Zero -> ListLENil
            Succ _ -> ListLENil
    r : rs' -> case le of
        ListLECons (MkRoleLe g1) l1 -> case pe of
            PrefixCons pe' -> case p of
                Zero -> case l of
                    LHere -> ListLECons (MkRoleLe (maxRoleLub r req g1 ge)) l1
                Succ p' -> case l of
                    LThere l' -> ListLECons (MkRoleLe g1) (bumpAtLe p' req rs' l1 pe' l' ge)

-- | 'bumpVar' stays below any sound role list.
bumpVarLe ::
    foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) ->
    RolesLe rs rs' ->
    Prefix rs' full ->
    Lookup (prependNom d full) x r' ->
    RoleGe r' req ->
    RolesLe (bumpVar d x req rs) rs'
bumpVarLe Zero p req rs le pe l ge = bumpAtLe p req rs le pe l ge
bumpVarLe (Succ _) Zero _ _ le _ _ _ = le
bumpVarLe (Succ d) (Succ x) req rs le pe (LThere l) ge = bumpVarLe d x req rs le pe l ge

-- | 'bumpTy' stays below any sound role table.
bumpTyLe ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    Prefix rs' full ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d full) t req' ->
    RolesLe (bumpTy rt d t req rs) rs'
bumpTyLe _ _ _ RPhant _ _ le _ _ _ = le
bumpTyLe rt d t RRep rs rtle le pe greq ok = bumpTyActLe rt d t RRep rs NPRep rtle le pe greq ok
bumpTyLe rt d t RNom rs rtle le pe greq ok = bumpTyActLe rt d t RNom rs NPNom rtle le pe greq ok

-- | Witness that a role is not 'RPhant'.
type NotPhant :: Role -> Type
data NotPhant r where
    NPRep :: NotPhant RRep
    NPNom :: NotPhant RNom

-- | 'RoleGe' carries 'NotPhant' upwards.
notPhantGe :: NotPhant req -> RoleGe req' req -> NotPhant req'
notPhantGe NPRep RGRep = NPRep
notPhantGe NPRep RGNom = NPNom
notPhantGe NPNom RGNom = NPNom

-- | 'bumpKind' stays below any sound role table.
bumpKindLe ::
    foreach (rt :: RoleTable) (d :: Nat) (k :: Kind) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    Prefix rs' full ->
    RoleKind rt' (prependNom d full) k ->
    RolesLe (bumpKind rt d k rs) rs'
bumpKindLe _ _ KType _ _ le _ RKType = le
bumpKindLe rt d (KTy a) rs rtle le pe (RKTy ra) = bumpTyLe rt d a RNom rs rtle le pe RGNom ra

-- | 'bumpTyAct' stays below any sound role table.
bumpTyActLe ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    NotPhant req ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    Prefix rs' full ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d full) t req' ->
    RolesLe (bumpTyAct rt d t req rs) rs'
bumpTyActLe rt d t req rs np rtle le pe greq ok = case ok of
    RTPhant -> case notPhantGe np greq of {}
    RTVar l g -> case t of
        TVar x -> bumpVarLe d x req rs le pe l (roleGeTrans g greq)
    RTArr ra rb -> case t of
        TArr a b -> bumpTyLe rt d b req (bumpTy rt d a req rs) rtle (bumpTyLe rt d a req rs rtle le pe greq ra) pe greq rb
    RTAll rk rb -> case t of
        TAll k b -> bumpTyLe rt (Succ d) b req (bumpKind rt d k rs) rtle (bumpKindLe rt d k rs rtle le pe rk) pe greq rb
    RTPi ra rb -> case t of
        TPi a b -> bumpTyLe rt (Succ d) b req (bumpTy rt d a RNom rs) rtle (bumpTyLe rt d a RNom rs rtle le pe RGNom ra) pe greq rb
    RTCoArr r1 r2 rb -> case t of
        TCoArr t1 t2 b ->
            let le1 = bumpTyLe rt d t1 RNom rs rtle le pe RGNom r1
                rs1 = bumpTy rt d t1 RNom rs
                le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 pe RGNom r2
             in bumpTyLe rt (Succ d) b req (bumpTy rt d t2 RNom rs1) rtle le2 pe greq rb
    RTCon l rargs -> case t of
        TCon dc us -> bumpArgsLe rt d us (rolesOf rt dc) req rs rtle le pe greq (roleTableLeLookup rt dc rtle l) rargs
    RTPro rts rfs -> case t of
        TPro _ _ ts fs ->
            bumpTysLe rt d fs RNom (bumpTys rt d ts RNom rs) rtle (bumpTysLe rt d ts RNom rs rtle le pe RGNom rts) pe RGNom rfs

-- | 'bumpArgs' stays below any sound role table.
bumpArgsLe ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (drs :: List Role) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    Prefix rs' full ->
    RoleGe req' req ->
    RolesLe drs drs' ->
    RoleArgs rt' (prependNom d full) us drs' req' ->
    RolesLe (bumpArgs rt d us drs req rs) rs'
bumpArgsLe _ _ [] _ _ _ _ le _ _ _ RANil = le
bumpArgsLe _ _ (_ : _) [] _ _ _ _ _ _ drle rargs = case drle of
    ListLENil -> case rargs of {}
bumpArgsLe rt d (u : us) (r : drs) req rs rtle le pe greq (ListLECons (MkRoleLe gr) drle) (RACons ru rargs) =
    bumpArgsLe
        rt
        d
        us
        drs
        req
        (bumpTy rt d u (composeRole req r) rs)
        rtle
        (bumpTyLe rt d u (composeRole req r) rs rtle le pe (composeRoleMono greq gr) ru)
        pe
        greq
        drle
        rargs

-- | 'bumpTys' stays below any sound role table.
bumpTysLe ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    Prefix rs' full ->
    RoleGe req' req ->
    RoleTys rt' (prependNom d full) us req' ->
    RolesLe (bumpTys rt d us req rs) rs'
bumpTysLe _ _ [] _ _ _ le _ _ RTysNil = le
bumpTysLe rt d (u : us) req rs rtle le pe greq (RTysCons ru rtys) =
    bumpTysLe
        rt
        d
        us
        req
        (bumpTy rt d u req rs)
        rtle
        (bumpTyLe rt d u req rs rtle le pe greq ru)
        pe
        greq
        rtys

-- | 'bumpSlots' stays below any sound role table.
bumpSlotsLe ::
    foreach (rt :: RoleTable) (slots :: List Slot) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    Prefix rs' full ->
    RoleSlots rt' full slots ->
    RolesLe (bumpSlots rt slots rs) rs'
bumpSlotsLe _ [] _ _ le _ RSNil = le
bumpSlotsLe rt (SEx _ : slots) rs rtle le pe (RSEx rest) =
    bumpSlotsLe rt slots rs rtle le (peSnoc pe) rest
bumpSlotsLe rt (SEq (MkEqn l r) : slots) rs rtle le pe (RSEq rl rr rest) =
    let le1 = bumpTyLe rt Zero l RNom rs rtle le pe RGNom rl
        rs1 = bumpTy rt Zero l RNom rs
        le2 = bumpTyLe rt Zero r RNom rs1 rtle le1 pe RGNom rr
     in bumpSlotsLe rt slots (bumpTy rt Zero r RNom rs1) rtle le2 pe rest
bumpSlotsLe rt (SField f : slots) rs rtle le pe (RSField rf rest) =
    bumpSlotsLe rt slots (bumpTy rt Zero f RRep rs) rtle (bumpTyLe rt Zero f RRep rs rtle le pe RGRep rf) pe rest
bumpSlotsLe rt (SRField f : slots) rs rtle le pe (RSFieldR rf rest) =
    bumpSlotsLe rt slots (bumpTy rt Zero f RRep rs) rtle (bumpTyLe rt Zero f RRep rs rtle le pe RGRep rf) (peSnoc pe) rest

-- | 'bumpCons' stays below any sound role table.
bumpConsLe ::
    foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleCons rt' rs' cs ->
    RolesLe (bumpCons rt cs rs) rs'
bumpConsLe _ [] _ _ le RCNil = le
bumpConsLe rt (MkCon slots : cs) rs rtle le (RCCons rslots rest) =
    bumpConsLe rt cs (bumpSlots rt slots rs) rtle (bumpSlotsLe rt slots rs rtle le (peRefl le) rslots) rest

-- | 'stepDecls' stays below any sound role table.
stepDeclsLe ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    RoleTableLe rt rt' ->
    RoleTableLe rts rts' ->
    RolesOk sig rt' ds rts' ->
    RoleTableLe (stepDecls rt ds rts) rts'
stepDeclsLe _ [] [] _ ListLENil RolesNil = ListLENil
stepDeclsLe rt (MkDecl _ cs : ds) (rs : rts) rtle (ListLECons le restLe) (RolesDecl _ rcs restOk) =
    ListLECons (bumpConsLe rt cs rs rtle le rcs) (stepDeclsLe rt ds rts rtle restLe restOk)
stepDeclsLe rt (MkNewDecl _ rep : ds) (rs : rts) rtle (ListLECons le restLe) (RolesNew _ rrep restOk) =
    ListLECons (bumpTyLe rt Zero rep RRep rs rtle le (peRefl le) RGRep rrep) (stepDeclsLe rt ds rts rtle restLe restOk)

-- | Every entry in a role list is 'RNom'.
type AllNomRoles :: List Role -> Type
data AllNomRoles rs where
    ANRNil :: AllNomRoles []
    ANRCons :: AllNomRoles rs -> AllNomRoles (RNom : rs)

-- | Appending 'RNom' keeps 'AllNomRoles'.
anrSnoc :: AllNomRoles rs -> AllNomRoles (snocRole rs RNom)
anrSnoc ANRNil = ANRCons ANRNil
anrSnoc (ANRCons rest) = ANRCons (anrSnoc rest)

-- | @SuffixNom pref full@: @full@ is @pref@ followed by all-'RNom' roles.
type SuffixNom :: List Role -> List Role -> Type
data SuffixNom pref full where
    SNNil :: AllNomRoles rest -> SuffixNom [] rest
    SNCons :: SuffixNom pref full -> SuffixNom (r : pref) (r : full)

-- | Reflexivity of 'SuffixNom'.
snRefl :: foreach (rs :: List Role) -> SuffixNom rs rs
snRefl [] = SNNil ANRNil
snRefl (_ : rs) = SNCons (snRefl rs)

-- | Appending 'RNom' keeps 'SuffixNom'.
snSnoc :: SuffixNom pref full -> SuffixNom pref (snocRole full RNom)
snSnoc (SNNil anr) = SNNil (anrSnoc anr)
snSnoc (SNCons sn) = SNCons (snSnoc sn)

-- | Same-length witness between a typing context and a role list.
type CtxLen :: List Entry -> List Role -> Type
data CtxLen g rs where
    CLNil :: CtxLen [] []
    CLCons :: CtxLen g rs -> CtxLen (en : g) (r : rs)

-- | 'paramCtx' has the length of 'RoleLen'.
paramCtxLen :: RoleLen ks rs -> CtxLen (paramCtx ks) rs
paramCtxLen RLNil = CLNil
paramCtxLen (RLCons rl) = CLCons (paramCtxLen rl)

-- | 'snocEntry' and 'snocRole' keep 'CtxLen'.
ctxLenSnoc :: CtxLen g rs -> CtxLen (snocEntry g en) (snocRole rs r)
ctxLenSnoc CLNil = CLCons CLNil
ctxLenSnoc (CLCons cl) = CLCons (ctxLenSnoc cl)

-- | A role lookup satisfying a demand.
type ExRoleGe :: List Role -> Nat -> Role -> Type
data ExRoleGe rs x req where
    ExRoleGe :: Lookup rs x r -> RoleGe r req -> ExRoleGe rs x req

-- | Lookup in an all-'RNom' list satisfies any demand.
lookupAllNom :: AllNomRoles rs -> CtxLen g rs -> LookupEntry g x en -> ExRoleGe rs x req
lookupAllNom ANRNil CLNil l = case l of {}
lookupAllNom (ANRCons _) (CLCons _) EHere = ExRoleGe LHere RGNom
lookupAllNom (ANRCons anr) (CLCons cl) (EThere l) = case lookupAllNom anr cl l of
    ExRoleGe l' g -> ExRoleGe (LThere l') g

-- | Lookup at a bumped variable satisfies its demand at a fixed point.
lookupBumpVar ::
    foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) ->
    SuffixNom rsFin rsFull ->
    CtxLen g (prependNom d rsFull) ->
    LookupEntry g x en ->
    RolesLe (bumpVar d x req rs) rsFin ->
    ExRoleGe (prependNom d rsFull) x req
lookupBumpVar (Succ _) Zero _ _ _ (CLCons _) EHere _ = ExRoleGe LHere RGNom
lookupBumpVar (Succ d) (Succ x) req rs sn (CLCons cl) (EThere l) le =
    case lookupBumpVar d x req rs sn cl l le of
        ExRoleGe l' g -> ExRoleGe (LThere l') g
lookupBumpVar Zero p req rs sn cl l le = lookupBumpAt p req rs sn cl l le

-- | 'lookupBumpVar' at depth 0.
lookupBumpAt ::
    foreach (p :: Nat) (req :: Role) (rs :: List Role) ->
    SuffixNom rsFin rsFull ->
    CtxLen g rsFull ->
    LookupEntry g p en ->
    RolesLe (bumpAt p req rs) rsFin ->
    ExRoleGe rsFull p req
lookupBumpAt p req rs sn cl l le = case rs of
    [] -> case le of
        ListLENil -> case sn of
            SNNil anr -> lookupAllNom anr cl l
    r : rs' -> case p of
        Zero -> case le of
            ListLECons (MkRoleLe g) _ -> case sn of
                SNCons _ -> case cl of
                    CLCons _ -> case l of
                        EHere -> ExRoleGe LHere (roleGeTrans g (maxRoleGeR r req))
        Succ p' -> case le of
            ListLECons _ le' -> case sn of
                SNCons sn' -> case cl of
                    CLCons cl' -> case l of
                        EThere l' -> case lookupBumpAt p' req rs' sn' cl' l' le' of
                            ExRoleGe lr g -> ExRoleGe (LThere lr) g

-- | Soundness of 'bumpTy' at a fixed point.
bumpTyOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    SuffixNom rsFin rsFull ->
    CtxLen g (prependNom d rsFull) ->
    HasKind sig g t k ->
    NoTmTy t ->
    RolesLe (bumpTy rt d t req rs) rsFin ->
    RoleTy rt (prependNom d rsFull) t req
bumpTyOk _ _ _ RPhant _ _ _ _ _ _ _ = RTPhant
bumpTyOk rt d t RRep rs sh sn cl hk nt le = bumpTyActOk rt d t RRep rs sh sn cl hk nt le
bumpTyOk rt d t RNom rs sh sn cl hk nt le = bumpTyActOk rt d t RNom rs sh sn cl hk nt le

-- | Soundness of 'bumpKind' at a fixed point.
bumpKindOk ::
    foreach (rt :: RoleTable) (d :: Nat) (k :: Kind) (rs :: List Role) ->
    ShapeDecls sig rt ->
    SuffixNom rsFin rsFull ->
    CtxLen g (prependNom d rsFull) ->
    WfKind sig g k ->
    NoTmKind k ->
    RolesLe (bumpKind rt d k rs) rsFin ->
    RoleKind rt (prependNom d rsFull) k
bumpKindOk _ _ KType _ _ _ _ WfKType NoTmKType _ = RKType
bumpKindOk rt d (KTy a) rs sh sn cl (WfKTy ha) (NoTmKTy na) le =
    RKTy (bumpTyOk rt d a RNom rs sh sn cl ha na le)

-- | Soundness of 'bumpTyAct' at a fixed point.
bumpTyActOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    SuffixNom rsFin rsFull ->
    CtxLen g (prependNom d rsFull) ->
    HasKind sig g t k ->
    NoTmTy t ->
    RolesLe (bumpTyAct rt d t req rs) rsFin ->
    RoleTy rt (prependNom d rsFull) t req
bumpTyActOk _ d (TVar x) req rs _ sn cl hk _ le = case hk of
    KVarT l -> case lookupBumpVar d x req rs sn cl l le of
        ExRoleGe lr g -> RTVar lr g
    KVarTR l -> case lookupBumpVar d x req rs sn cl l le of
        ExRoleGe lr g -> RTVar lr g
    KVarR l -> case lookupBumpVar d x req rs sn cl l le of
        ExRoleGe lr g -> RTVar lr g
    KVarO l -> case lookupBumpVar d x req rs sn cl l le of
        ExRoleGe lr g -> RTVar lr g
bumpTyActOk rt d (TArr a b) req rs sh sn cl (KArr ha hb) (NoTmArr na nb) le =
    let rs1 = bumpTy rt d a req rs
        le1 = rolesLeTrans (bumpTyMono rt d b req rs1) le
     in RTArr
            (bumpTyOk rt d a req rs sh sn cl ha na le1)
            (bumpTyOk rt d b req rs1 sh sn cl hb nb le)
bumpTyActOk rt d (TAll k b) req rs sh sn cl (KAll wk hb) (NoTmAll nk nb) le =
    let rs1 = bumpKind rt d k rs
        le1 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) le
     in RTAll
            (bumpKindOk rt d k rs sh sn cl wk nk le1)
            (bumpTyOk rt (Succ d) b req rs1 sh sn (CLCons cl) hb nb le)
bumpTyActOk rt d (TPi a b) req rs sh sn cl (KPi ha hb) (NoTmPi na nb) le =
    let rs1 = bumpTy rt d a RNom rs
        le1 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) le
     in RTPi
            (bumpTyOk rt d a RNom rs sh sn cl ha na le1)
            (bumpTyOk rt (Succ d) b req rs1 sh sn (CLCons cl) hb nb le)
bumpTyActOk rt d (TCoArr t1 t2 b) req rs sh sn cl (KCoArr h1 h2 hb) (NoTmCoArr n1 n2 nb) le =
    let rs1 = bumpTy rt d t1 RNom rs
        rs2 = bumpTy rt d t2 RNom rs1
        le2 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d t2 RNom rs1) le2
     in RTCoArr
            (bumpTyOk rt d t1 RNom rs sh sn cl h1 n1 le1)
            (bumpTyOk rt d t2 RNom rs1 sh sn cl h2 n2 le2)
            (bumpTyOk rt (Succ d) b req rs2 sh sn (CLCons cl) hb nb le)
bumpTyActOk rt d (TCon dc us) req rs sh sn cl hk (NoTmCon nus) le = case hk of
    KCon ld kargs -> case shapeLookupDecl sh ld of
        ShapeLookup lr rl -> case rolesOfLookup rt lr of
            Refl -> RTCon lr (bumpArgsOk rt d us (rolesOf rt dc) req rs sh sn cl kargs rl nus le)
    KNew ld kargs -> case shapeLookupNew sh ld of
        ShapeLookup lr rl -> case rolesOfLookup rt lr of
            Refl -> RTCon lr (bumpArgsOk rt d us (rolesOf rt dc) req rs sh sn cl kargs rl nus le)
bumpTyActOk rt d (TPro _ _ ts fs) _ rs sh sn cl (KPro _ kts _ _ kfields) (NoTmPro nts nfs) le =
    let rs1 = bumpTys rt d ts RNom rs
        le1 = rolesLeTrans (bumpTysMono rt d fs RNom rs1) le
     in RTPro
            (bumpKArgsTysOk rt d ts RNom rs sh sn cl kts nts le1)
            (bumpTysOk rt d fs RNom rs1 sh sn cl kfields nfs le)
bumpTyActOk _ _ (TTm _) _ _ _ _ _ _ nt _ = case nt of {}

-- | Soundness of 'bumpArgs' at a fixed point.
bumpArgsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (drs :: List Role) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    SuffixNom rsFin rsFull ->
    CtxLen g (prependNom d rsFull) ->
    KArgs sig g us ks ->
    RoleLen ks drs ->
    NoTmTys us ->
    RolesLe (bumpArgs rt d us drs req rs) rsFin ->
    RoleArgs rt (prependNom d rsFull) us drs req
bumpArgsOk _ _ [] [] _ _ _ _ _ KArgsNil RLNil NoTmNil _ = RANil
bumpArgsOk rt d (u : us) (r : drs) req rs sh sn cl (KArgsCons _ hu hus) (RLCons rl) (NoTmCons nu nus) le =
    let rs1 = bumpTy rt d u (composeRole req r) rs
        le1 = rolesLeTrans (bumpArgsMono rt d us drs req rs1) le
     in RACons
            (bumpTyOk rt d u (composeRole req r) rs sh sn cl hu nu le1)
            (bumpArgsOk rt d us drs req rs1 sh sn cl hus rl nus le)

-- | Soundness of 'bumpTys' on 'KArgs' at a fixed point.
bumpKArgsTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    SuffixNom rsFin rsFull ->
    CtxLen g (prependNom d rsFull) ->
    KArgs sig g us ks ->
    NoTmTys us ->
    RolesLe (bumpTys rt d us req rs) rsFin ->
    RoleTys rt (prependNom d rsFull) us req
bumpKArgsTysOk _ _ [] _ _ _ _ _ KArgsNil NoTmNil _ = RTysNil
bumpKArgsTysOk rt d (u : us) req rs sh sn cl (KArgsCons _ hu hus) (NoTmCons nu nus) le =
    let rs1 = bumpTy rt d u req rs
        le1 = rolesLeTrans (bumpTysMono rt d us req rs1) le
     in RTysCons
            (bumpTyOk rt d u req rs sh sn cl hu nu le1)
            (bumpKArgsTysOk rt d us req rs1 sh sn cl hus nus le)

-- | Soundness of 'bumpTys' at a fixed point.
bumpTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    SuffixNom rsFin rsFull ->
    CtxLen g (prependNom d rsFull) ->
    KFields sig g us fs ->
    NoTmTys us ->
    RolesLe (bumpTys rt d us req rs) rsFin ->
    RoleTys rt (prependNom d rsFull) us req
bumpTysOk _ _ [] _ _ _ _ _ KFieldsNil NoTmNil _ = RTysNil
bumpTysOk rt d (u : us) req rs sh sn cl (KFieldsCons hu hus) (NoTmCons nu nus) le =
    let rs1 = bumpTy rt d u req rs
        le1 = rolesLeTrans (bumpTysMono rt d us req rs1) le
     in RTysCons
            (bumpTyOk rt d u req rs sh sn cl hu nu le1)
            (bumpTysOk rt d us req rs1 sh sn cl hus nus le)

-- | Lookup in @prependNom d []@ gives 'RNom' in @prependNom d rsFull@.
lookupPrependEmpty ::
    forall rsFull g x en req.
    foreach (d :: Nat) ->
    CtxLen g (prependNom d []) ->
    LookupEntry g x en ->
    ExRoleGe (prependNom d rsFull) x req
lookupPrependEmpty Zero CLNil l = case l of {}
lookupPrependEmpty (Succ _) (CLCons _) EHere = ExRoleGe LHere RGNom
lookupPrependEmpty (Succ d) (CLCons cl) (EThere l) = case lookupPrependEmpty @rsFull d cl l of
    ExRoleGe lr g -> ExRoleGe (LThere lr) g

-- | A well-formed 'TTm'-free kind in @prependNom d []@ satisfies 'RoleKind' in @prependNom d rsFull@.
emptyRoleKind ::
    forall rsFull sig rt g k.
    foreach (d :: Nat) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d []) ->
    WfKind sig g k ->
    NoTmKind k ->
    RoleKind rt (prependNom d rsFull) k
emptyRoleKind _ _ _ WfKType NoTmKType = RKType
emptyRoleKind d sh cl (WfKTy ha) (NoTmKTy na) = RKTy (emptyRoleTy @rsFull d sh cl ha na)

-- | A well-kinded 'TTm'-free type in @prependNom d []@ satisfies any role demand in @prependNom d rsFull@.
emptyRoleTy ::
    forall rsFull sig rt g t k req.
    foreach (d :: Nat) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d []) ->
    HasKind sig g t k ->
    NoTmTy t ->
    RoleTy rt (prependNom d rsFull) t req
emptyRoleTy d _ cl (KVarT l) NoTmVar = case lookupPrependEmpty @rsFull d cl l of
    ExRoleGe lr g -> RTVar lr g
emptyRoleTy d _ cl (KVarTR l) NoTmVar = case lookupPrependEmpty @rsFull d cl l of
    ExRoleGe lr g -> RTVar lr g
emptyRoleTy d _ cl (KVarR l) NoTmVar = case lookupPrependEmpty @rsFull d cl l of
    ExRoleGe lr g -> RTVar lr g
emptyRoleTy d _ cl (KVarO l) NoTmVar = case lookupPrependEmpty @rsFull d cl l of
    ExRoleGe lr g -> RTVar lr g
emptyRoleTy d sh cl (KArr ha hb) (NoTmArr na nb) =
    RTArr (emptyRoleTy @rsFull d sh cl ha na) (emptyRoleTy @rsFull d sh cl hb nb)
emptyRoleTy d sh cl (KAll wk hb) (NoTmAll nk nb) =
    RTAll (emptyRoleKind @rsFull d sh cl wk nk) (emptyRoleTy @rsFull (Succ d) sh (CLCons cl) hb nb)
emptyRoleTy d sh cl (KPi ha hb) (NoTmPi na nb) =
    RTPi (emptyRoleTy @rsFull d sh cl ha na) (emptyRoleTy @rsFull (Succ d) sh (CLCons cl) hb nb)
emptyRoleTy d sh cl (KCoArr h1 h2 hb) (NoTmCoArr n1 n2 nb) =
    RTCoArr
        (emptyRoleTy @rsFull d sh cl h1 n1)
        (emptyRoleTy @rsFull d sh cl h2 n2)
        (emptyRoleTy @rsFull (Succ d) sh (CLCons cl) hb nb)
emptyRoleTy d sh cl (KCon ld kargs) (NoTmCon nus) = case shapeLookupDecl sh ld of
    ShapeLookup lr rl -> RTCon lr (emptyRoleArgs @rsFull d sh cl kargs rl nus)
emptyRoleTy d sh cl (KNew ld kargs) (NoTmCon nus) = case shapeLookupNew sh ld of
    ShapeLookup lr rl -> RTCon lr (emptyRoleArgs @rsFull d sh cl kargs rl nus)
emptyRoleTy d sh cl (KPro _ kts _ _ kfs) (NoTmPro nts nfs) =
    RTPro (emptyRoleKArgs @rsFull d sh cl kts nts) (emptyRoleKFields @rsFull d sh cl kfs nfs)
emptyRoleTy _ _ _ KTm{} nt = case nt of {}

-- | 'emptyRoleTy' on type constructor arguments.
emptyRoleArgs ::
    forall rsFull sig rt g us ks drs req.
    foreach (d :: Nat) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d []) ->
    KArgs sig g us ks ->
    RoleLen ks drs ->
    NoTmTys us ->
    RoleArgs rt (prependNom d rsFull) us drs req
emptyRoleArgs _ _ _ KArgsNil RLNil NoTmNil = RANil
emptyRoleArgs d sh cl (KArgsCons _ hu hus) (RLCons rl) (NoTmCons nu nus) =
    RACons (emptyRoleTy @rsFull d sh cl hu nu) (emptyRoleArgs @rsFull d sh cl hus rl nus)

-- | 'emptyRoleTy' on promoted constructor type arguments.
emptyRoleKArgs ::
    forall rsFull sig rt g us ks req.
    foreach (d :: Nat) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d []) ->
    KArgs sig g us ks ->
    NoTmTys us ->
    RoleTys rt (prependNom d rsFull) us req
emptyRoleKArgs _ _ _ KArgsNil NoTmNil = RTysNil
emptyRoleKArgs d sh cl (KArgsCons _ hu hus) (NoTmCons nu nus) =
    RTysCons (emptyRoleTy @rsFull d sh cl hu nu) (emptyRoleKArgs @rsFull d sh cl hus nus)

-- | 'emptyRoleTy' on promoted constructor fields.
emptyRoleKFields ::
    forall rsFull sig rt g us fs req.
    foreach (d :: Nat) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d []) ->
    KFields sig g us fs ->
    NoTmTys us ->
    RoleTys rt (prependNom d rsFull) us req
emptyRoleKFields _ _ _ KFieldsNil NoTmNil = RTysNil
emptyRoleKFields d sh cl (KFieldsCons hu hus) (NoTmCons nu nus) =
    RTysCons (emptyRoleTy @rsFull d sh cl hu nu) (emptyRoleKFields @rsFull d sh cl hus nus)

-- | Soundness of 'bumpSlots' at a fixed point.
bumpSlotsOk ::
    foreach (rt :: RoleTable) (slots :: List Slot) (rs :: List Role) ->
    ShapeDecls sig rt ->
    SuffixNom rsFin rsFull ->
    CtxLen ps rsFull ->
    WfSlots sig ps slots ->
    RolesLe (bumpSlots rt slots rs) rsFin ->
    RoleSlots rt rsFull slots
bumpSlotsOk _ [] _ _ _ _ WfSlotsNil _ = RSNil
bumpSlotsOk rt (SEx _ : slots) rs sh sn cl (WfSlotsEx _ _ rest) le =
    RSEx (bumpSlotsOk rt slots rs sh (snSnoc sn) (ctxLenSnoc cl) rest le)
bumpSlotsOk rt (SEq (MkEqn l r) : slots) rs sh sn cl (WfSlotsEq hl hr nl nr rest) le =
    let rs1 = bumpTy rt Zero l RNom rs
        rs2 = bumpTy rt Zero r RNom rs1
        le2 = rolesLeTrans (bumpSlotsMono rt slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt Zero r RNom rs1) le2
     in RSEq
            (bumpTyOk rt Zero l RNom rs sh sn cl hl nl le1)
            (bumpTyOk rt Zero r RNom rs1 sh sn cl hr nr le2)
            (bumpSlotsOk rt slots rs2 sh sn cl rest le)
bumpSlotsOk rt (SField f : slots) rs sh sn cl (WfSlotsField hf nf rest) le =
    let rs1 = bumpTy rt Zero f RRep rs
        le1 = rolesLeTrans (bumpSlotsMono rt slots rs1) le
     in RSField
            (bumpTyOk rt Zero f RRep rs sh sn cl hf nf le1)
            (bumpSlotsOk rt slots rs1 sh sn cl rest le)
bumpSlotsOk rt (SRField f : slots) rs sh sn cl (WfSlotsFieldR hf cf rest) le =
    RSFieldR
        (emptyRoleTy Zero sh CLNil hf (closedNoTm cf))
        (bumpSlotsOk rt slots (bumpTy rt Zero f RRep rs) sh (snSnoc sn) (ctxLenSnoc cl) rest le)

-- | Soundness of 'bumpCons' at a fixed point.
bumpConsOk ::
    foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) (rsFin :: List Role) ->
    ShapeDecls sig rt ->
    RoleLen ks rsFin ->
    WfCons sig ks cs ->
    RolesLe (bumpCons rt cs rs) rsFin ->
    RoleCons rt rsFin cs
bumpConsOk _ [] _ _ _ _ WfConsNil _ = RCNil
bumpConsOk rt (MkCon slots : cs) rs rsFin sh rl (WfConsCons (WfCon wfs) rest) le =
    let rs1 = bumpSlots rt slots rs
        le1 = rolesLeTrans (bumpConsMono rt cs rs1) le
     in RCCons
            (bumpSlotsOk rt slots rs sh (snRefl rsFin) (paramCtxLen rl) wfs le1)
            (bumpConsOk rt cs rs1 rsFin sh rl rest le)

-- | Soundness of 'stepDecls' at a fixed point.
stepDeclsOk ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    ShapeDecls sig rt ->
    ShapeDecls ds rts ->
    WfDecls sig ds ->
    RoleTableLe (stepDecls rt ds rts) rts ->
    RolesOk sig rt ds rts
stepDeclsOk _ [] [] _ SDNil WfDeclsNil ListLENil = RolesNil
stepDeclsOk rt (MkDecl _ cs : ds) (rs : rts) sh (SDDecl rl shRest) (WfDeclsCons _ wcs wds) (ListLECons le restLe) =
    RolesDecl rl (bumpConsOk rt cs rs rs sh rl wcs le) (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkNewDecl _ rep : ds) (rs : rts) sh (SDNew rl shRest) (WfDeclsNew (WfNew _ hrep nt) wds) (ListLECons le restLe) =
    RolesNew
        rl
        (bumpTyOk rt Zero rep RRep rs sh (snRefl rs) (paramCtxLen rl) hrep nt le)
        (stepDeclsOk rt ds rts sh shRest wds restLe)

-- | Decide equality of two comparable roles.
decEqRoleLe :: foreach (a :: Role) (b :: Role) -> RoleLe a b -> Dec (a :~: b)
decEqRoleLe RPhant RPhant _ = Yes Refl
decEqRoleLe RPhant RRep _ = No (\case {})
decEqRoleLe RPhant RNom _ = No (\case {})
decEqRoleLe RRep RRep _ = Yes Refl
decEqRoleLe RRep RNom _ = No (\case {})
decEqRoleLe RNom RNom _ = Yes Refl
decEqRoleLe RRep RPhant (MkRoleLe g) = case g of {}
decEqRoleLe RNom RPhant (MkRoleLe g) = case g of {}
decEqRoleLe RNom RRep (MkRoleLe g) = case g of {}

-- | Higher roles have less or equal slack.
roleSlackLe :: foreach (a :: Role) (b :: Role) -> RoleLe a b -> LE (roleSlack b) (roleSlack a)
roleSlackLe RPhant RPhant _ = LESucc (LESucc LEZero)
roleSlackLe RPhant RRep _ = LESucc LEZero
roleSlackLe RPhant RNom _ = LEZero
roleSlackLe RRep RRep _ = LESucc LEZero
roleSlackLe RRep RNom _ = LEZero
roleSlackLe RNom RNom _ = LEZero
roleSlackLe RRep RPhant (MkRoleLe g) = case g of {}
roleSlackLe RNom RPhant (MkRoleLe g) = case g of {}
roleSlackLe RNom RRep (MkRoleLe g) = case g of {}

-- | Strictly higher roles have strictly smaller slack.
roleSlackStrict :: foreach (a :: Role) (b :: Role) -> RoleLe a b -> Not (a :~: b) -> LTNat (roleSlack b) (roleSlack a)
roleSlackStrict RPhant RPhant _ neq = absurd (neq Refl)
roleSlackStrict RPhant RRep _ _ = LESucc (LESucc LEZero)
roleSlackStrict RPhant RNom _ _ = LESucc LEZero
roleSlackStrict RRep RRep _ neq = absurd (neq Refl)
roleSlackStrict RRep RNom _ _ = LESucc LEZero
roleSlackStrict RNom RNom _ neq = absurd (neq Refl)
roleSlackStrict RRep RPhant (MkRoleLe g) _ = case g of {}
roleSlackStrict RNom RPhant (MkRoleLe g) _ = case g of {}
roleSlackStrict RNom RRep (MkRoleLe g) _ = case g of {}

-- | The invariant-guarded finite-height role-inference system for @sig@.
roleSys ::
    foreach (sig :: Sig) ->
    InvFiniteHeightSystem
        RoleTable
        (\rt -> ShapeDecls sig rt)
        (\q -> RolesSig sig q)
        RoleTableLe
        (\rt -> stepDecls rt sig rt)
        (listSlack (listSlack roleSlack))
roleSys sig =
    MkInvFiniteHeightSystem
        (\rt -> Reveal (stepDecls rt sig rt) Refl)
        (\rt -> Reveal (listSlack (listSlack roleSlack) rt) Refl)
        (\rt sh -> shapeLe sh (stepDeclsMono rt sig rt sh))
        (\rt sh -> stepDeclsMono rt sig rt sh)
        (\rt _ ok' le -> stepDeclsLe rt sig rt le le ok')
        (\rt1 rt2 _ _ le -> listDecEqLe (listDecEqLe decEqRoleLe) rt1 rt2 le)
        ( \rt1 rt2 _ _ le neq ->
            listSlackStrict
                (listSlack roleSlack)
                (\rs -> Reveal (listSlack roleSlack rs) Refl)
                (listDecEqLe decEqRoleLe)
                (listSlackLe roleSlack (\r -> Reveal (roleSlack r) Refl) roleSlackLe)
                (listSlackStrict roleSlack (\r -> Reveal (roleSlack r) Refl) decEqRoleLe roleSlackLe roleSlackStrict)
                rt1
                rt2
                le
                neq
        )

{- | Infer the least sound role table for a well-formed signature, together
with its soundness and minimality proofs. See Note [Least sound role table].
-}
inferLeastRoles :: foreach (sig :: Sig) -> WfSig sig -> HasLeastRoles sig
inferLeastRoles sig ws =
    case invLeastPrefixedPoint (roleSys sig) (initRoles sig) (initRolesShape sig) (\ok' -> initRolesLe sig ok') of
        Pair fp (MkIsInvLeastPrefixedPoint shFp eqFp isLe) ->
            case eqFp of
                Refl ->
                    HasLeastRoles
                        fp
                        (MkLeastRoles (stepDeclsOk fp sig fp shFp shFp ws (roleTableLeRefl fp)) (\ok' -> isLe ok'))
