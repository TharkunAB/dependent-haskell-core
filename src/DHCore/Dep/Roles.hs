{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Least sound role inference for signatures of the second kernel. See
Note [Least sound role table].
-}
module DHCore.Dep.Roles (
    NotPhant (..),
    notPhantGe (..),
    roleGeRefl (..),
    roleGeTrans (..),
    RolesLe (..),
    RoleTableLe (..),
    rolesLeRefl (..),
    rolesLeTrans (..),
    roleTableLeRefl (..),
    roleTableLeLookup (..),
    rolesOfLookup (..),
    LeastRoles (..),
    HasLeastRoles (..),
    inferLeastRoles (..),
) where

import DHCore.Arith (Le (..), ltLeTrans)
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Typing (Lt (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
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

-- | Pointwise order on role lists: @RolesLe small big@ means @big >= small@.
type RolesLe :: List Role -> List Role -> Type
data RolesLe small big where
    RLENil :: RolesLe [] []
    RLECons :: RoleGe b s -> RolesLe ss bs -> RolesLe (s : ss) (b : bs)

-- | Pointwise order on role tables: @RoleTableLe small big@ means @big >= small@.
type RoleTableLe :: RoleTable -> RoleTable -> Type
data RoleTableLe small big where
    RTLENil :: RoleTableLe [] []
    RTLECons :: RolesLe s b -> RoleTableLe ss bs -> RoleTableLe (s : ss) (b : bs)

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
rolesLeRefl [] = RLENil
rolesLeRefl (r : rs) = RLECons (roleGeRefl r) (rolesLeRefl rs)

-- | Transitivity of 'RolesLe'.
rolesLeTrans :: RolesLe a b -> RolesLe b c -> RolesLe a c
rolesLeTrans RLENil RLENil = RLENil
rolesLeTrans (RLECons g1 l1) (RLECons g2 l2) = RLECons (roleGeTrans g2 g1) (rolesLeTrans l1 l2)

-- | Reflexivity of 'RoleTableLe'.
roleTableLeRefl :: foreach (rt :: RoleTable) -> RoleTableLe rt rt
roleTableLeRefl [] = RTLENil
roleTableLeRefl (rs : rt) = RTLECons (rolesLeRefl rs) (roleTableLeRefl rt)

-- | Lookup in a 'RoleTableLe' relation gives 'RolesLe' at @rolesOf@.
roleTableLeLookup ::
    foreach (rt1 :: RoleTable) (d :: Nat) ->
    RoleTableLe rt1 rt2 ->
    Lookup rt2 d rs2 ->
    RolesLe (rolesOf rt1 d) rs2
roleTableLeLookup [] _ RTLENil l = case l of {}
roleTableLeLookup (_ : _) Zero (RTLECons le _) Here = le
roleTableLeLookup (_ : rt1) (Succ d) (RTLECons _ rest) (There l) = roleTableLeLookup rt1 d rest l

-- | 'rolesOf' agrees with 'Lookup'.
rolesOfLookup :: foreach (rt :: RoleTable) -> Lookup rt d rs -> rolesOf rt d :~: rs
rolesOfLookup [] l = case l of {}
rolesOfLookup (_ : _) Here = Refl
rolesOfLookup (_ : rt) (There l) = rolesOfLookup rt l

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

-- | 'bumpTy' at a non-phantom demand.
bumpTyAct :: RoleTable -> Nat -> Ty -> Role -> List Role -> List Role
bumpTyAct _ d (TVar x) req rs = bumpVar d x req rs
bumpTyAct rt d (TArr a b) req rs = bumpTy rt d b req (bumpTy rt d a req rs)
bumpTyAct rt d (TAll _ b) req rs = bumpTy rt (Succ d) b req rs
bumpTyAct rt d (TPi a b) req rs = bumpTy rt (Succ d) b req (bumpTy rt d a RNom rs)
bumpTyAct rt d (TCoArr t1 t2 b) req rs = bumpTy rt (Succ d) b req (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs))
bumpTyAct rt d (TCon dc us) req rs = bumpArgs rt d us (rolesOf rt dc) req rs
bumpTyAct rt d (TPro _ _ us) _ rs = bumpTys rt d us RNom rs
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
bumpSlot _ (SRField _) rs = rs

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
shapeLookupDecl (SDDecl rl _) Here = ShapeLookup Here rl
shapeLookupDecl (SDDecl _ rest) (There l) = case shapeLookupDecl rest l of
    ShapeLookup l' rl -> ShapeLookup (There l') rl
shapeLookupDecl (SDNew _ rest) (There l) = case shapeLookupDecl rest l of
    ShapeLookup l' rl -> ShapeLookup (There l') rl

-- | 'ShapeDecls' lookup for a newtype.
shapeLookupNew ::
    ShapeDecls ds rt ->
    Lookup ds d (MkNewDecl ks rep) ->
    ShapeLookup rt d ks
shapeLookupNew SDNil l = case l of {}
shapeLookupNew (SDNew rl _) Here = ShapeLookup Here rl
shapeLookupNew (SDDecl _ rest) (There l) = case shapeLookupNew rest l of
    ShapeLookup l' rl -> ShapeLookup (There l') rl
shapeLookupNew (SDNew _ rest) (There l) = case shapeLookupNew rest l of
    ShapeLookup l' rl -> ShapeLookup (There l') rl

-- | 'RolesLe' keeps 'RoleLen'.
roleLenLe :: RoleLen ks rs1 -> RolesLe rs1 rs2 -> RoleLen ks rs2
roleLenLe RLNil RLENil = RLNil
roleLenLe (RLCons rl) (RLECons _ le) = RLCons (roleLenLe rl le)

-- | 'RoleTableLe' keeps 'ShapeDecls'.
shapeLe :: ShapeDecls ds rt1 -> RoleTableLe rt1 rt2 -> ShapeDecls ds rt2
shapeLe SDNil RTLENil = SDNil
shapeLe (SDDecl rl rest) (RTLECons le rtle) = SDDecl (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDNew rl rest) (RTLECons le rtle) = SDNew (roleLenLe rl le) (shapeLe rest rtle)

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
initParamsLe [] RLNil = RLENil
initParamsLe (_ : ks) (RLCons rl) = RLECons RGPhant (initParamsLe ks rl)

-- | 'initRoles' is at most any sound role table.
initRolesLe :: foreach (ds :: List Decl) -> RolesOk sig rt ds rts -> RoleTableLe (initRoles ds) rts
initRolesLe [] RolesNil = RTLENil
initRolesLe (MkDecl ks _ : ds) (RolesDecl rl _ rest) = RTLECons (initParamsLe ks rl) (initRolesLe ds rest)
initRolesLe (MkNewDecl ks _ : ds) (RolesNew rl _ rest) = RTLECons (initParamsLe ks rl) (initRolesLe ds rest)

-- | Monotonicity of 'bumpAt'.
bumpAtMono :: foreach (p :: Nat) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpAt p req rs)
bumpAtMono _ _ [] = RLENil
bumpAtMono Zero req (r : rs) = RLECons (maxRoleGeL r req) (rolesLeRefl rs)
bumpAtMono (Succ p) req (r : rs) = RLECons (roleGeRefl r) (bumpAtMono p req rs)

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

-- | Monotonicity of 'bumpTyAct'.
bumpTyActMono :: foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpTyAct rt d t req rs)
bumpTyActMono _ d (TVar x) req rs = bumpVarMono d x req rs
bumpTyActMono rt d (TArr a b) req rs =
    rolesLeTrans (bumpTyMono rt d a req rs) (bumpTyMono rt d b req (bumpTy rt d a req rs))
bumpTyActMono rt d (TAll _ b) req rs = bumpTyMono rt (Succ d) b req rs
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
bumpTyActMono rt d (TPro _ _ us) _ rs = bumpTysMono rt d us RNom rs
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
bumpSlotMono _ (SRField _) rs = rolesLeRefl rs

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
stepDeclsMono _ [] [] SDNil = RTLENil
stepDeclsMono rt (decl : ds) (rs : rts) (SDDecl _ rest) =
    RTLECons (stepDeclMono rt decl rs) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (decl : ds) (rs : rts) (SDNew _ rest) =
    RTLECons (stepDeclMono rt decl rs) (stepDeclsMono rt ds rts rest)

-- | @PrefixEq pref full@: @pref@ is a prefix of @full@.
type PrefixEq :: List Role -> List Role -> Type
data PrefixEq pref full where
    PENil :: PrefixEq [] full
    PECons :: PrefixEq pref full -> PrefixEq (r : pref) (r : full)

-- | Reflexivity of 'PrefixEq' from 'RolesLe'.
peRefl :: RolesLe rs rs' -> PrefixEq rs' rs'
peRefl RLENil = PENil
peRefl (RLECons _ rest) = PECons (peRefl rest)

-- | Appending at the end preserves 'PrefixEq'.
peSnoc :: PrefixEq pref full -> PrefixEq pref (snocRole full r)
peSnoc PENil = PENil
peSnoc (PECons p) = PECons (peSnoc p)

-- | 'bumpAt' stays below any sound role list.
bumpAtLe ::
    foreach (p :: Nat) (req :: Role) (rs :: List Role) ->
    RolesLe rs rs' ->
    PrefixEq rs' full ->
    Lookup full p r' ->
    RoleGe r' req ->
    RolesLe (bumpAt p req rs) rs'
bumpAtLe _ _ [] RLENil _ _ _ = RLENil
bumpAtLe Zero req (r : _) (RLECons g1 l1) (PECons _) Here ge = RLECons (maxRoleLub r req g1 ge) l1
bumpAtLe (Succ p) req (_ : rs) (RLECons g1 l1) (PECons pe) (There l) ge = RLECons g1 (bumpAtLe p req rs l1 pe l ge)

-- | 'bumpVar' stays below any sound role list.
bumpVarLe ::
    foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) ->
    RolesLe rs rs' ->
    PrefixEq rs' full ->
    Lookup (prependNom d full) x r' ->
    RoleGe r' req ->
    RolesLe (bumpVar d x req rs) rs'
bumpVarLe Zero p req rs le pe l ge = bumpAtLe p req rs le pe l ge
bumpVarLe (Succ _) Zero _ _ le _ _ _ = le
bumpVarLe (Succ d) (Succ x) req rs le pe (There l) ge = bumpVarLe d x req rs le pe l ge

-- | 'bumpTy' stays below any sound role table.
bumpTyLe ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    PrefixEq rs' full ->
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

-- | 'bumpTyAct' stays below any sound role table.
bumpTyActLe ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    NotPhant req ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    PrefixEq rs' full ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d full) t req' ->
    RolesLe (bumpTyAct rt d t req rs) rs'
bumpTyActLe _ d (TVar x) req rs np _ le pe greq ok = case notPhantGe np greq of
    NPRep -> case ok of
        RTVar l g -> bumpVarLe d x req rs le pe l (roleGeTrans g greq)
    NPNom -> case ok of
        RTVar l g -> bumpVarLe d x req rs le pe l (roleGeTrans g greq)
bumpTyActLe rt d (TArr a b) req rs np rtle le pe greq ok = case notPhantGe np greq of
    NPRep -> case ok of
        RTArr ra rb -> bumpTyLe rt d b req (bumpTy rt d a req rs) rtle (bumpTyLe rt d a req rs rtle le pe greq ra) pe greq rb
    NPNom -> case ok of
        RTArr ra rb -> bumpTyLe rt d b req (bumpTy rt d a req rs) rtle (bumpTyLe rt d a req rs rtle le pe greq ra) pe greq rb
bumpTyActLe rt d (TAll _ b) req rs np rtle le pe greq ok = case notPhantGe np greq of
    NPRep -> case ok of
        RTAll rb -> bumpTyLe rt (Succ d) b req rs rtle le pe greq rb
    NPNom -> case ok of
        RTAll rb -> bumpTyLe rt (Succ d) b req rs rtle le pe greq rb
bumpTyActLe rt d (TPi a b) req rs np rtle le pe greq ok = case notPhantGe np greq of
    NPRep -> case ok of
        RTPi ra rb -> bumpTyLe rt (Succ d) b req (bumpTy rt d a RNom rs) rtle (bumpTyLe rt d a RNom rs rtle le pe RGNom ra) pe greq rb
    NPNom -> case ok of
        RTPi ra rb -> bumpTyLe rt (Succ d) b req (bumpTy rt d a RNom rs) rtle (bumpTyLe rt d a RNom rs rtle le pe RGNom ra) pe greq rb
bumpTyActLe rt d (TCoArr t1 t2 b) req rs np rtle le pe greq ok = case notPhantGe np greq of
    NPRep -> case ok of
        RTCoArr r1 r2 rb ->
            let le1 = bumpTyLe rt d t1 RNom rs rtle le pe RGNom r1
                rs1 = bumpTy rt d t1 RNom rs
                le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 pe RGNom r2
             in bumpTyLe rt (Succ d) b req (bumpTy rt d t2 RNom rs1) rtle le2 pe greq rb
    NPNom -> case ok of
        RTCoArr r1 r2 rb ->
            let le1 = bumpTyLe rt d t1 RNom rs rtle le pe RGNom r1
                rs1 = bumpTy rt d t1 RNom rs
                le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 pe RGNom r2
             in bumpTyLe rt (Succ d) b req (bumpTy rt d t2 RNom rs1) rtle le2 pe greq rb
bumpTyActLe rt d (TCon dc us) req rs np rtle le pe greq ok = case notPhantGe np greq of
    NPRep -> case ok of
        RTCon l rargs -> bumpArgsLe rt d us (rolesOf rt dc) req rs rtle le pe greq (roleTableLeLookup rt dc rtle l) rargs
    NPNom -> case ok of
        RTCon l rargs -> bumpArgsLe rt d us (rolesOf rt dc) req rs rtle le pe greq (roleTableLeLookup rt dc rtle l) rargs
bumpTyActLe rt d (TPro _ _ us) _ rs np rtle le pe greq ok = case notPhantGe np greq of
    NPRep -> case ok of
        RTPro rtys -> bumpTysLe rt d us RNom rs rtle le pe RGNom rtys
    NPNom -> case ok of
        RTPro rtys -> bumpTysLe rt d us RNom rs rtle le pe RGNom rtys
bumpTyActLe _ _ (TTm _) _ _ np _ _ _ greq ok = case notPhantGe np greq of
    NPRep -> case ok of {}
    NPNom -> case ok of {}

-- | 'bumpArgs' stays below any sound role table.
bumpArgsLe ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (drs :: List Role) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    PrefixEq rs' full ->
    RoleGe req' req ->
    RolesLe drs drs' ->
    RoleArgs rt' (prependNom d full) us drs' req' ->
    RolesLe (bumpArgs rt d us drs req rs) rs'
bumpArgsLe _ _ [] _ _ _ _ le _ _ _ RANil = le
bumpArgsLe _ _ (_ : _) [] _ _ _ _ _ _ drle rargs = case drle of
    RLENil -> case rargs of {}
bumpArgsLe rt d (u : us) (r : drs) req rs rtle le pe greq (RLECons gr drle) (RACons ru rargs) =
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
    PrefixEq rs' full ->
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
    PrefixEq rs' full ->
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
bumpSlotsLe rt (SRField _ : slots) rs rtle le pe (RSFieldR rest) =
    bumpSlotsLe rt slots rs rtle le (peSnoc pe) rest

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
stepDeclsLe _ [] [] _ RTLENil RolesNil = RTLENil
stepDeclsLe rt (MkDecl _ cs : ds) (rs : rts) rtle (RTLECons le restLe) (RolesDecl _ rcs restOk) =
    RTLECons (bumpConsLe rt cs rs rtle le rcs) (stepDeclsLe rt ds rts rtle restLe restOk)
stepDeclsLe rt (MkNewDecl _ rep : ds) (rs : rts) rtle (RTLECons le restLe) (RolesNew _ rrep restOk) =
    RTLECons (bumpTyLe rt Zero rep RRep rs rtle le (peRefl le) RGRep rrep) (stepDeclsLe rt ds rts rtle restLe restOk)

-- | Every entry in a role list is 'RNom'.
type AllNomRoles :: List Role -> Type
data AllNomRoles rs where
    ANRNil :: AllNomRoles []
    ANRCons :: AllNomRoles rs -> AllNomRoles (RNom : rs)

-- | Every entry in a role table is 'RNom'.
type AllNomTable :: RoleTable -> Type
data AllNomTable rt where
    ANTNil :: AllNomTable []
    ANTCons :: AllNomRoles rs -> AllNomTable rts -> AllNomTable (rs : rts)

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
lookupAllNom (ANRCons _) (CLCons _) EHere = ExRoleGe Here RGNom
lookupAllNom (ANRCons anr) (CLCons cl) (EThere l) = case lookupAllNom anr cl l of
    ExRoleGe l' g -> ExRoleGe (There l') g

-- | Lookup at a bumped variable satisfies its demand at a fixed point.
lookupBumpVar ::
    foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) ->
    SuffixNom rsFin rsFull ->
    CtxLen g (prependNom d rsFull) ->
    LookupEntry g x en ->
    RolesLe (bumpVar d x req rs) rsFin ->
    ExRoleGe (prependNom d rsFull) x req
lookupBumpVar (Succ _) Zero _ _ _ (CLCons _) EHere _ = ExRoleGe Here RGNom
lookupBumpVar (Succ d) (Succ x) req rs sn (CLCons cl) (EThere l) le =
    case lookupBumpVar d x req rs sn cl l le of
        ExRoleGe l' g -> ExRoleGe (There l') g
lookupBumpVar Zero p req rs sn cl l le = lookupBumpAt p req rs sn cl l le

-- | 'lookupBumpVar' at depth 0.
lookupBumpAt ::
    foreach (p :: Nat) (req :: Role) (rs :: List Role) ->
    SuffixNom rsFin rsFull ->
    CtxLen g rsFull ->
    LookupEntry g p en ->
    RolesLe (bumpAt p req rs) rsFin ->
    ExRoleGe rsFull p req
lookupBumpAt _ _ [] (SNNil anr) cl l RLENil = lookupAllNom anr cl l
lookupBumpAt Zero req (r : _) (SNCons _) (CLCons _) EHere (RLECons g _) =
    ExRoleGe Here (roleGeTrans g (maxRoleGeR r req))
lookupBumpAt (Succ p) req (_ : rs) (SNCons sn) (CLCons cl) (EThere l) (RLECons _ le) =
    case lookupBumpAt p req rs sn cl l le of
        ExRoleGe l' g -> ExRoleGe (There l') g

-- | A first-order type contains no 'TTm'.
foNoTm :: FoField t -> NoTmTy t
foNoTm (FoVar _) = NoTmVar
foNoTm (FoCon fs) = NoTmCon (fosNoTm fs)
foNoTm (FoPro fs) = NoTmPro (fosNoTm fs)

-- | 'foNoTm' on a list.
fosNoTm :: FoFields ts -> NoTmTys ts
fosNoTm FoNil = NoTmNil
fosNoTm (FoCons f fs) = NoTmCons (foNoTm f) (fosNoTm fs)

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
    KVarR l _ -> case lookupBumpVar d x req rs sn cl l le of
        ExRoleGe lr g -> RTVar lr g
    KVarO l _ -> case lookupBumpVar d x req rs sn cl l le of
        ExRoleGe lr g -> RTVar lr g
bumpTyActOk rt d (TArr a b) req rs sh sn cl (KArr ha hb) (NoTmArr na nb) le =
    let rs1 = bumpTy rt d a req rs
        le1 = rolesLeTrans (bumpTyMono rt d b req rs1) le
     in RTArr
            (bumpTyOk rt d a req rs sh sn cl ha na le1)
            (bumpTyOk rt d b req rs1 sh sn cl hb nb le)
bumpTyActOk rt d (TAll _ b) req rs sh sn cl (KAll _ hb) (NoTmAll nb) le =
    RTAll (bumpTyOk rt (Succ d) b req rs sh sn (CLCons cl) hb nb le)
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
bumpTyActOk rt d (TPro _ _ us) _ rs sh sn cl (KPro _ _ _ kfields) (NoTmPro nus) le =
    RTPro (bumpTysOk rt d us RNom rs sh sn cl kfields nus le)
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
bumpArgsOk rt d (u : us) (r : drs) req rs sh sn cl (KArgsCons hu hus) (RLCons rl) (NoTmCons nu nus) le =
    let rs1 = bumpTy rt d u (composeRole req r) rs
        le1 = rolesLeTrans (bumpArgsMono rt d us drs req rs1) le
     in RACons
            (bumpTyOk rt d u (composeRole req r) rs sh sn cl hu nu le1)
            (bumpArgsOk rt d us drs req rs1 sh sn cl hus rl nus le)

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
bumpSlotsOk rt (SEx _ : slots) rs sh sn cl (WfSlotsEx _ rest) le =
    RSEx (bumpSlotsOk rt slots rs sh (snSnoc sn) (ctxLenSnoc cl) rest le)
bumpSlotsOk rt (SEq (MkEqn l r) : slots) rs sh sn cl (WfSlotsEq hl hr fol for rest) le =
    let rs1 = bumpTy rt Zero l RNom rs
        rs2 = bumpTy rt Zero r RNom rs1
        le2 = rolesLeTrans (bumpSlotsMono rt slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt Zero r RNom rs1) le2
     in RSEq
            (bumpTyOk rt Zero l RNom rs sh sn cl hl (foNoTm fol) le1)
            (bumpTyOk rt Zero r RNom rs1 sh sn cl hr (foNoTm for) le2)
            (bumpSlotsOk rt slots rs2 sh sn cl rest le)
bumpSlotsOk rt (SField f : slots) rs sh sn cl (WfSlotsField hf fof rest) le =
    let rs1 = bumpTy rt Zero f RRep rs
        le1 = rolesLeTrans (bumpSlotsMono rt slots rs1) le
     in RSField
            (bumpTyOk rt Zero f RRep rs sh sn cl hf (foNoTm fof) le1)
            (bumpSlotsOk rt slots rs1 sh sn cl rest le)
bumpSlotsOk rt (SRField _ : slots) rs sh sn cl (WfSlotsFieldR _ _ _ rest) le =
    RSFieldR (bumpSlotsOk rt slots rs sh (snSnoc sn) (ctxLenSnoc cl) rest le)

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
stepDeclsOk _ [] [] _ SDNil WfDeclsNil RTLENil = RolesNil
stepDeclsOk rt (MkDecl _ cs : ds) (rs : rts) sh (SDDecl rl shRest) (WfDeclsCons wcs wds) (RTLECons le restLe) =
    RolesDecl rl (bumpConsOk rt cs rs rs sh rl wcs le) (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkNewDecl _ rep : ds) (rs : rts) sh (SDNew rl shRest) (WfDeclsNew (WfNew _ hrep nt) wds) (RTLECons le restLe) =
    RolesNew
        rl
        (bumpTyOk rt Zero rep RRep rs sh (snRefl rs) (paramCtxLen rl) hrep nt le)
        (stepDeclsOk rt ds rts sh shRest wds restLe)

-- | Addition on natural numbers.
addNat :: Nat -> Nat -> Nat
addNat Zero n = n
addNat (Succ m) n = Succ (addNat m n)

-- | Distance of one role to 'RNom'.
roleSlack :: Role -> Nat
roleSlack RPhant = Succ (Succ Zero)
roleSlack RRep = Succ Zero
roleSlack RNom = Zero

-- | Total slack of a role list.
rolesSlack :: List Role -> Nat
rolesSlack [] = Zero
rolesSlack (r : rs) = addNat (roleSlack r) (rolesSlack rs)

-- | Total slack of a role table.
tableSlack :: RoleTable -> Nat
tableSlack [] = Zero
tableSlack (rs : rts) = addNat (rolesSlack rs) (tableSlack rts)

-- | Reflexivity of 'Le'.
leRefl :: foreach (n :: Nat) -> Le n n
leRefl Zero = LeZero
leRefl (Succ n) = LeSucc (leRefl n)

-- | @a < b + 1@ gives @a <= b@.
ltSuccToLe :: Lt a (Succ b) -> Le a b
ltSuccToLe LtZero = LeZero
ltSuccToLe (LtSucc LtZero) = LeSucc LeZero
ltSuccToLe (LtSucc (LtSucc p)) = LeSucc (ltSuccToLe (LtSucc p))

-- | Non-retained singleton for 'Nat', avoiding retained function-call args at -O2.
type SNat :: Nat -> Type
data SNat n where
    SZ :: SNat Zero
    SS :: SNat n -> SNat (Succ n)

-- | Addition on 'SNat'.
sAdd :: SNat m -> SNat n -> SNat (addNat m n)
sAdd SZ n = n
sAdd (SS m) n = SS (sAdd m n)

-- | Singleton for 'roleSlack'.
sRoleSlack :: foreach (r :: Role) -> SNat (roleSlack r)
sRoleSlack RPhant = SS (SS SZ)
sRoleSlack RRep = SS SZ
sRoleSlack RNom = SZ

-- | Singleton for 'rolesSlack'.
sRolesSlack :: foreach (rs :: List Role) -> SNat (rolesSlack rs)
sRolesSlack [] = SZ
sRolesSlack (r : rs) = sAdd (sRoleSlack r) (sRolesSlack rs)

-- | Monotonicity of 'addNat' for 'Le'.
addLe :: SNat b -> Le a b -> Le c d -> Le (addNat a c) (addNat b d)
addLe SZ LeZero lcd = lcd
addLe (SS b) LeZero lcd = leAddR (SS b) lcd
addLe (SS b) (LeSucc lab) lcd = LeSucc (addLe b lab lcd)

-- | @c <= d@ gives @c <= b + d@.
leAddR :: SNat b -> Le c d -> Le c (addNat b d)
leAddR SZ lcd = lcd
leAddR (SS b) lcd = leSuccRight (leAddR b lcd)

-- | @x <= y@ gives @x <= Succ y@.
leSuccRight :: Le x y -> Le x (Succ y)
leSuccRight LeZero = LeZero
leSuccRight (LeSucc p) = LeSucc (leSuccRight p)

-- | Strict monotonicity of 'addNat' in its first argument.
addLtL :: SNat b -> Lt a b -> Le c d -> Lt (addNat a c) (addNat b d)
addLtL SZ lt _ = case lt of {}
addLtL (SS b) LtZero lcd = ltAddR b lcd
addLtL (SS b) (LtSucc p) lcd = LtSucc (addLtL b p lcd)

-- | @c <= d@ gives @c < Succ (b + d)@.
ltAddR :: SNat b -> Le c d -> Lt c (Succ (addNat b d))
ltAddR SZ lcd = leToLt lcd
ltAddR (SS b) lcd = ltSuccRight (ltAddR b lcd)

-- | @x <= y@ gives @x < Succ y@.
leToLt :: Le x y -> Lt x (Succ y)
leToLt LeZero = LtZero
leToLt (LeSucc p) = LtSucc (leToLt p)

-- | @x < y@ gives @x < Succ y@.
ltSuccRight :: Lt x y -> Lt x (Succ y)
ltSuccRight LtZero = LtZero
ltSuccRight (LtSucc p) = LtSucc (ltSuccRight p)

-- | Strict monotonicity of 'addNat' in its second argument.
addLtR :: SNat b -> Le a b -> Lt c d -> Lt (addNat a c) (addNat b d)
addLtR SZ LeZero ltcd = ltcd
addLtR (SS b) LeZero ltcd = ltAddR2 (SS b) ltcd
addLtR (SS b) (LeSucc lab) ltcd = LtSucc (addLtR b lab ltcd)

-- | @c < d@ gives @c < b + d@.
ltAddR2 :: SNat b -> Lt c d -> Lt c (addNat b d)
ltAddR2 SZ ltcd = ltcd
ltAddR2 (SS b) ltcd = ltSuccRight (ltAddR2 b ltcd)

-- | @addNat m n = Zero@ gives @m = Zero@.
addZeroL :: foreach (m :: Nat) (n :: Nat) -> addNat m n :~: Zero -> m :~: Zero
addZeroL Zero _ _ = Refl
addZeroL (Succ _) _ eq = case eq of {}

-- | @addNat m n = Zero@ gives @n = Zero@.
addZeroR :: foreach (m :: Nat) (n :: Nat) -> addNat m n :~: Zero -> n :~: Zero
addZeroR Zero _ eq = eq
addZeroR (Succ _) _ eq = case eq of {}

-- | Zero slack on a role forces 'RNom'.
roleSlackZero :: foreach (r :: Role) -> roleSlack r :~: Zero -> r :~: RNom
roleSlackZero RNom Refl = Refl
roleSlackZero RPhant eq = case eq of {}
roleSlackZero RRep eq = case eq of {}

-- | Zero slack on a role list gives 'AllNomRoles'.
rolesSlackZero :: foreach (rs :: List Role) -> rolesSlack rs :~: Zero -> AllNomRoles rs
rolesSlackZero [] _ = ANRNil
rolesSlackZero (r : rs) eq = case addZeroL (roleSlack r) (rolesSlack rs) eq of
    er -> case roleSlackZero r er of
        Refl -> ANRCons (rolesSlackZero rs (addZeroR (roleSlack r) (rolesSlack rs) eq))

-- | Zero slack on a role table gives 'AllNomTable'.
tableSlackZero :: foreach (rt :: RoleTable) -> tableSlack rt :~: Zero -> AllNomTable rt
tableSlackZero [] _ = ANTNil
tableSlackZero (rs : rt) eq =
    ANTCons
        (rolesSlackZero rs (addZeroL (rolesSlack rs) (tableSlack rt) eq))
        (tableSlackZero rt (addZeroR (rolesSlack rs) (tableSlack rt) eq))

-- | An all-'RNom' list is above any list of the same shape.
allNomRolesGe :: RoleLen ks rs' -> RoleLen ks rs -> AllNomRoles rs -> RolesLe rs' rs
allNomRolesGe RLNil RLNil ANRNil = RLENil
allNomRolesGe (RLCons rl') (RLCons rl) (ANRCons anr) = RLECons RGNom (allNomRolesGe rl' rl anr)

-- | An all-'RNom' table is above any table of the same shape.
allNomTableGe :: ShapeDecls ds rt' -> ShapeDecls ds rt -> AllNomTable rt -> RoleTableLe rt' rt
allNomTableGe SDNil SDNil ANTNil = RTLENil
allNomTableGe (SDDecl rl' s') (SDDecl rl s) (ANTCons anr ant) =
    RTLECons (allNomRolesGe rl' rl anr) (allNomTableGe s' s ant)
allNomTableGe (SDNew rl' s') (SDNew rl s) (ANTCons anr ant) =
    RTLECons (allNomRolesGe rl' rl anr) (allNomTableGe s' s ant)

-- | Inequality witness on roles.
type NeqRole :: Role -> Role -> Type
data NeqRole a b where
    NRPhantRep :: NeqRole RPhant RRep
    NRPhantNom :: NeqRole RPhant RNom
    NRRepPhant :: NeqRole RRep RPhant
    NRRepNom :: NeqRole RRep RNom
    NRNomPhant :: NeqRole RNom RPhant
    NRNomRep :: NeqRole RNom RRep

-- | Decidable equality on roles.
type DecEqRole :: Role -> Role -> Type
data DecEqRole a b where
    EqRole :: DecEqRole r r
    DiffRole :: NeqRole a b -> DecEqRole a b

-- | Decide equality of two roles.
decEqRole :: foreach (a :: Role) (b :: Role) -> DecEqRole a b
decEqRole RPhant RPhant = EqRole
decEqRole RPhant RRep = DiffRole NRPhantRep
decEqRole RPhant RNom = DiffRole NRPhantNom
decEqRole RRep RPhant = DiffRole NRRepPhant
decEqRole RRep RRep = EqRole
decEqRole RRep RNom = DiffRole NRRepNom
decEqRole RNom RPhant = DiffRole NRNomPhant
decEqRole RNom RRep = DiffRole NRNomRep
decEqRole RNom RNom = EqRole

-- | Inequality witness on role lists of matching length.
type NeqRoles :: List Role -> List Role -> Type
data NeqRoles as bs where
    NRsHead :: NeqRole a b -> NeqRoles (a : as) (b : bs)
    NRsTail :: NeqRoles as bs -> NeqRoles (a : as) (b : bs)

-- | Decidable equality on role lists of the same shape.
type DecEqRoles :: List Role -> List Role -> Type
data DecEqRoles as bs where
    EqRoles :: DecEqRoles as as
    DiffRoles :: NeqRoles as bs -> DecEqRoles as bs

-- | Decide equality of two role lists related by 'RolesLe'.
decEqRoles :: foreach (as :: List Role) (bs :: List Role) -> RolesLe as bs -> DecEqRoles as bs
decEqRoles [] [] RLENil = EqRoles
decEqRoles (a : as) (b : bs) (RLECons _ rest) = case decEqRole a b of
    DiffRole neq -> DiffRoles (NRsHead neq)
    EqRole -> case decEqRoles as bs rest of
        EqRoles -> EqRoles
        DiffRoles neqs -> DiffRoles (NRsTail neqs)

-- | Inequality witness on role tables of matching shape.
type NeqRoleTable :: RoleTable -> RoleTable -> Type
data NeqRoleTable as bs where
    NRTHd :: NeqRoles a b -> NeqRoleTable (a : as) (b : bs)
    NRTTl :: NeqRoleTable as bs -> NeqRoleTable (a : as) (b : bs)

-- | Decidable equality on role tables of the same shape.
type DecEqRoleTable :: RoleTable -> RoleTable -> Type
data DecEqRoleTable as bs where
    EqRoleTable :: DecEqRoleTable as as
    DiffRoleTable :: NeqRoleTable as bs -> DecEqRoleTable as bs

-- | Decide equality of two role tables related by 'RoleTableLe'.
decEqRoleTable :: foreach (as :: RoleTable) (bs :: RoleTable) -> RoleTableLe as bs -> DecEqRoleTable as bs
decEqRoleTable [] [] RTLENil = EqRoleTable
decEqRoleTable (a : as) (b : bs) (RTLECons le rest) = case decEqRoles a b le of
    DiffRoles neq -> DiffRoleTable (NRTHd neq)
    EqRoles -> case decEqRoleTable as bs rest of
        EqRoleTable -> EqRoleTable
        DiffRoleTable neqs -> DiffRoleTable (NRTTl neqs)

-- | Higher roles have less or equal slack.
roleGeSlack :: foreach (a :: Role) (b :: Role) -> RoleGe b a -> Le (roleSlack b) (roleSlack a)
roleGeSlack RPhant RPhant RGPhant = LeSucc (LeSucc LeZero)
roleGeSlack RPhant RRep RGPhant = LeSucc LeZero
roleGeSlack RPhant RNom RGPhant = LeZero
roleGeSlack RPhant RNom RGNom = LeZero
roleGeSlack RRep RRep RGRep = LeSucc LeZero
roleGeSlack RRep RNom RGNom = LeZero
roleGeSlack RNom RNom RGNom = LeZero

-- | Strictly higher roles have strictly smaller slack.
roleStrictSlack :: RoleGe b a -> NeqRole a b -> Lt (roleSlack b) (roleSlack a)
roleStrictSlack RGPhant NRPhantRep = LtSucc LtZero
roleStrictSlack RGPhant NRPhantNom = LtZero
roleStrictSlack RGRep neq = case neq of {}
roleStrictSlack RGNom NRPhantNom = LtZero
roleStrictSlack RGNom NRRepNom = LtZero

-- | 'RolesLe' decreases or keeps 'rolesSlack'.
rolesGeSlack :: foreach (as :: List Role) (bs :: List Role) -> RolesLe as bs -> Le (rolesSlack bs) (rolesSlack as)
rolesGeSlack [] [] RLENil = LeZero
rolesGeSlack (a : as) (b : bs) (RLECons g rest) = addLe (sRoleSlack a) (roleGeSlack a b g) (rolesGeSlack as bs rest)

-- | A strict 'RolesLe' step strictly decreases 'rolesSlack'.
rolesStrictSlack ::
    foreach (as :: List Role) (bs :: List Role) ->
    RolesLe as bs ->
    NeqRoles as bs ->
    Lt (rolesSlack bs) (rolesSlack as)
rolesStrictSlack (a : as) (b : bs) (RLECons g rest) (NRsHead neq) =
    addLtL (sRoleSlack a) (roleStrictSlack g neq) (rolesGeSlack as bs rest)
rolesStrictSlack (a : as) (b : bs) (RLECons g rest) (NRsTail neqs) =
    addLtR (sRoleSlack a) (roleGeSlack a b g) (rolesStrictSlack as bs rest neqs)

-- | 'RoleTableLe' decreases or keeps 'tableSlack'.
tableGeSlack :: foreach (as :: RoleTable) (bs :: RoleTable) -> RoleTableLe as bs -> Le (tableSlack bs) (tableSlack as)
tableGeSlack [] [] RTLENil = LeZero
tableGeSlack (a : as) (b : bs) (RTLECons le rest) = addLe (sRolesSlack a) (rolesGeSlack a b le) (tableGeSlack as bs rest)

-- | A strict 'RoleTableLe' step strictly decreases 'tableSlack'.
tableStrictSlack ::
    foreach (as :: RoleTable) (bs :: RoleTable) ->
    RoleTableLe as bs ->
    NeqRoleTable as bs ->
    Lt (tableSlack bs) (tableSlack as)
tableStrictSlack (a : as) (b : bs) (RTLECons le rest) (NRTHd neq) =
    addLtL (sRolesSlack a) (rolesStrictSlack a b le neq) (tableGeSlack as bs rest)
tableStrictSlack (a : as) (b : bs) (RTLECons le rest) (NRTTl neqs) =
    addLtR (sRolesSlack a) (rolesGeSlack a b le) (tableStrictSlack as bs rest neqs)

-- | Bounded least-fixed-point iteration for role inference.
inferLoop ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (fuel :: Nat) (rt :: RoleTable) ->
    ShapeDecls sig rt ->
    (forall rt'. RolesSig sig rt' -> RoleTableLe rt rt') ->
    Le (tableSlack rt) fuel ->
    HasLeastRoles sig
inferLoop sig ws Zero rt sh isLe le0 = case le0 of
    LeZero ->
        let ant = tableSlackZero rt Refl
            mono = stepDeclsMono rt sig rt sh
            sh' = shapeLe sh mono
            leBack = allNomTableGe sh' sh ant
         in HasLeastRoles rt (MkLeastRoles (stepDeclsOk rt sig rt sh sh ws leBack) isLe)
inferLoop sig ws (Succ fuel) rt sh isLe le =
    let mono = stepDeclsMono rt sig rt sh
     in case decEqRoleTable rt (stepDecls rt sig rt) mono of
            EqRoleTable ->
                HasLeastRoles rt (MkLeastRoles (stepDeclsOk rt sig rt sh sh ws (roleTableLeRefl rt)) isLe)
            DiffRoleTable neq ->
                let lt = tableStrictSlack rt (stepDecls rt sig rt) mono neq
                    le' = ltSuccToLe (ltLeTrans lt le)
                    sh' = shapeLe sh mono
                    isLe' :: forall rt'. RolesSig sig rt' -> RoleTableLe (stepDecls rt sig rt) rt'
                    isLe' ok' = stepDeclsLe rt sig rt (isLe ok') (isLe ok') ok'
                 in inferLoop sig ws fuel (stepDecls rt sig rt) sh' isLe' le'

{- | Infer the least sound role table for a well-formed signature, together
with its soundness and minimality proofs. See Note [Least sound role table].
-}
inferLeastRoles :: foreach (sig :: Sig) -> WfSig sig -> HasLeastRoles sig
inferLeastRoles sig ws =
    let rt0 = initRoles sig
        sh0 = initRolesShape sig
        isLe0 :: forall rt'. RolesSig sig rt' -> RoleTableLe (initRoles sig) rt'
        isLe0 ok' = initRolesLe sig ok'
     in inferLoop sig ws (tableSlack rt0) rt0 sh0 isLe0 (leRefl (tableSlack rt0))
