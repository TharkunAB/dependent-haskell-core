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
    revRolesLe (..),
    LeastRoles (..),
    HasLeastRoles (..),
    inferLeastRoles (..),
) where

import DHCore.Dep.Context (applyTyArgsAppend)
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

Every declaration works in standard de Bruijn telescope order: 'bumpKinds'
walks the parameter kinds in source order while accumulating the reversed
parameter roles, bumping earlier parameters mentioned in later parameter
kinds to 'RNom' (matching GHC's @irTcTyVars@); 'bumpSlots' walks each
constructor telescope with a depth counter @d@ for bound existentials
('SEx', matching @irExTyVars@) and bound value fields ('SField',
matching @ir_fields@); then 'stepDecl' reverses the bumped roles back to
source order.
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

-- | Append two role lists.
appendRoles :: List Role -> List Role -> List Role
appendRoles [] ys = ys
appendRoles (r : rs) ys = r : appendRoles rs ys

-- | Empty list is a right unit of 'appendRoles' on a retained list.
appendRolesNil :: foreach (rs :: List Role) -> appendRoles rs [] :~: rs
appendRolesNil [] = Refl
appendRolesNil (_ : rs) = case appendRolesNil rs of
    Refl -> Refl

-- | Reverse-append involution on a retained list.
revAppendRolesInvol ::
    forall ys zs.
    foreach (xs :: List Role) ->
    revAppendRoles (revAppendRoles xs ys) zs :~: revAppendRoles ys (appendRoles xs zs)
revAppendRolesInvol [] = Refl
revAppendRolesInvol (r : xs) = revAppendRolesInvol @(r : ys) @zs xs

-- | 'revRoles' is an involution on a retained list.
revRolesInvol :: foreach (rs :: List Role) -> revRoles (revRoles rs) :~: rs
revRolesInvol rs = case revAppendRolesInvol @[] @[] rs of
    Refl -> appendRolesNil rs

-- | Empty list is a right unit of 'appendRoles' from 'RolesLe' (no retained list needed).
appendRolesNilR :: RolesLe xs1 xs2 -> appendRoles xs2 [] :~: xs2
appendRolesNilR ListLENil = Refl
appendRolesNilR (ListLECons _ rest) = case appendRolesNilR rest of
    Refl -> Refl

-- | Reverse-append involution on the right side of 'RolesLe' (no retained list needed).
revAppendRolesInvolR ::
    forall ys zs xs1 xs2.
    RolesLe xs1 xs2 ->
    revAppendRoles (revAppendRoles xs2 ys) zs :~: revAppendRoles ys (appendRoles xs2 zs)
revAppendRolesInvolR ListLENil = Refl
revAppendRolesInvolR (ListLECons (_ :: RoleLe x y) rest) = revAppendRolesInvolR @(y : ys) @zs rest

-- | 'revRoles' is an involution on the right side of 'RolesLe'.
revRolesInvolR :: RolesLe rs1 rs2 -> revRoles (revRoles rs2) :~: rs2
revRolesInvolR le = case revAppendRolesInvolR @[] @[] le of
    Refl -> appendRolesNilR le

-- | 'revAppendRoles' preserves 'RolesLe'.
revAppendRolesLe :: RolesLe xs1 xs2 -> RolesLe acc1 acc2 -> RolesLe (revAppendRoles xs1 acc1) (revAppendRoles xs2 acc2)
revAppendRolesLe ListLENil acc = acc
revAppendRolesLe (ListLECons le rest) acc = revAppendRolesLe rest (ListLECons le acc)

-- | 'revRoles' preserves 'RolesLe'.
revRolesLe :: RolesLe rs1 rs2 -> RolesLe (revRoles rs1) (revRoles rs2)
revRolesLe le = revAppendRolesLe le ListLENil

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
initDecl (MkFamilyDecl ks _ _) = nominalParams ks
initDecl (MkDecl ks _) = initParams ks
initDecl (MkCoDecl ks _) = initParams ks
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
bumpKind _ _ (KUnboxed _) rs = rs
bumpKind _ _ KType rs = rs
bumpKind rt d (KTy a) rs = bumpTy rt d a RNom rs
bumpKind rt d (KFun m k1 k2) rs = bumpTy rt d m RNom (bumpKind rt (Succ d) k2 (bumpKind rt d k1 rs))
bumpKind rt d (KCoFun t1 t2 k) rs = bumpKind rt (Succ d) k (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs))

-- | Result of walking a curried application spine for role demands.
data BumpSpineRes = MkBumpSpine (Maybe (List Role)) (List Role)

-- | Extract the bumped roles from a 'BumpSpineRes'.
bumpSpineRoles :: BumpSpineRes -> List Role
bumpSpineRoles (MkBumpSpine _ rs) = rs

-- | Extend a spine walk across one curried type application argument.
bumpAppStep :: RoleTable -> Nat -> Ty -> Role -> BumpSpineRes -> BumpSpineRes
bumpAppStep rt d a req (MkBumpSpine (Just (r : drs)) rs1) =
    MkBumpSpine (Just drs) (bumpTy rt d a (composeRole req r) rs1)
bumpAppStep rt d a req (MkBumpSpine (Just []) rs1) =
    MkBumpSpine (Just []) (bumpTy rt d a (composeRole req RNom) rs1)
bumpAppStep rt d a req (MkBumpSpine Nothing rs1) =
    MkBumpSpine Nothing (bumpTy rt d a (composeRole req RNom) rs1)

-- | Walk a curried type spine at a non-phantom demand, tracking remaining constructor roles.
bumpApp :: RoleTable -> Nat -> Ty -> Role -> List Role -> BumpSpineRes
bumpApp _ d (TVar x) req rs = MkBumpSpine Nothing (bumpVar d x req rs)
bumpApp rt d (TArr _ m mp a b) req rs = MkBumpSpine Nothing (bumpTy rt d mp RNom (bumpTy rt d m RNom (bumpTy rt d b req (bumpTy rt d a req rs))))
bumpApp rt d (TAll _ m k b) req rs = MkBumpSpine Nothing (bumpTy rt d m RNom (bumpTy rt (Succ d) b req (bumpKind rt d k rs)))
bumpApp rt d (TExists _ k b) req rs = MkBumpSpine Nothing (bumpTy rt (Succ d) b req (bumpKind rt d k rs))
bumpApp rt d (TPi _ _ mp a b) req rs = MkBumpSpine Nothing (bumpTy rt d mp RNom (bumpTy rt (Succ d) b req (bumpTy rt d a RNom rs)))
bumpApp rt d (TCoArr t1 t2 b) req rs =
    MkBumpSpine Nothing (bumpTy rt (Succ d) b req (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs)))
bumpApp rt d (TCoArrR t1 t2 b) req rs =
    MkBumpSpine Nothing (bumpTy rt (Succ d) b req (bumpTy rt d t2 req (bumpTy rt d t1 req rs)))
bumpApp _ _ TMatchability _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TMultiplicity _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TMultOne _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TMultMany _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TMultMul p q) _ rs = MkBumpSpine Nothing (bumpTy rt d q RNom (bumpTy rt d p RNom rs))
bumpApp _ _ TSize _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TExtSize _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TSize0 _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TSizeUp i) _ rs = MkBumpSpine Nothing (bumpTy rt d i RNom rs)
bumpApp rt d (TSizeMax i j) _ rs = MkBumpSpine Nothing (bumpTy rt d j RNom (bumpTy rt d i RNom rs))
bumpApp rt d (TSizeFin i) _ rs = MkBumpSpine Nothing (bumpTy rt d i RNom rs)
bumpApp _ _ TSizeInfty _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TSizeLt _ i j) _ rs = MkBumpSpine Nothing (bumpTy rt d j RNom (bumpTy rt d i RNom rs))
bumpApp rt d (TSizeLe _ i j) _ rs = MkBumpSpine Nothing (bumpTy rt d j RNom (bumpTy rt d i RNom rs))
bumpApp rt d (TSizeSub a b) _ rs = MkBumpSpine Nothing (bumpTy rt d b RNom (bumpTy rt d a RNom rs))
bumpApp rt d (TDelayed _ i f) _ rs = MkBumpSpine Nothing (bumpTy rt d f RNom (bumpTy rt d i RNom rs))
bumpApp rt d (TSizeArr p b) req rs = MkBumpSpine Nothing (bumpTy rt d b req (bumpTy rt d p RNom rs))
bumpApp rt d (TCApp f _) req rs = MkBumpSpine Nothing (bumpTy rt d f req rs)
bumpApp rt d (TSolo a) req rs = MkBumpSpine Nothing (bumpTy rt d a req rs)
bumpApp _ _ (TPrim _) _ rs = MkBumpSpine Nothing rs
bumpApp rt _ (TCon dc) _ rs = MkBumpSpine (Just (rolesOf rt dc)) rs
bumpApp rt d (TApp f a) req rs = bumpAppStep rt d a req (bumpApp rt d f req rs)
bumpApp rt d (TCast t _) req rs = MkBumpSpine Nothing (bumpTy rt d t req rs)
bumpApp rt d (TFam _ args) _ rs = MkBumpSpine Nothing (bumpTys rt d args RNom rs)
bumpApp rt d (TPro _ _ ts fs) _ rs =
    MkBumpSpine Nothing (bumpTys rt d fs RNom (bumpTys rt d ts RNom rs))
bumpApp rt d (THidden e) _ rs = MkBumpSpine Nothing (bumpExpr rt d e rs)
bumpApp rt d (TTm e) _ rs = MkBumpSpine Nothing (bumpExpr rt d e rs)

-- | 'bumpTy' at a non-phantom demand.
bumpTyAct :: RoleTable -> Nat -> Ty -> Role -> List Role -> List Role
bumpTyAct rt d t req rs = bumpSpineRoles (bumpApp rt d t req rs)

-- | 'bumpTy' on a list of types at one demand.
bumpTys :: RoleTable -> Nat -> List Ty -> Role -> List Role -> List Role
bumpTys _ _ [] _ rs = rs
bumpTys rt d (u : us) req rs = bumpTys rt d us req (bumpTy rt d u req rs)

-- | Bump parameter roles for nominal demands of variables surviving erasure of an expression.
bumpExpr :: RoleTable -> Nat -> Expr -> List Role -> List Role
bumpExpr _ _ (EMatch _) rs = rs
bumpExpr _ _ EMultOne rs = rs
bumpExpr _ _ EMultMany rs = rs
bumpExpr rt d (EMultMul p q) rs = bumpExpr rt d q (bumpExpr rt d p rs)
bumpExpr _ _ ESize0 rs = rs
bumpExpr rt d (ESizeUp i) rs = bumpExpr rt d i rs
bumpExpr rt d (ESizeMax i j) rs = bumpExpr rt d j (bumpExpr rt d i rs)
bumpExpr rt d (ESizeFin i) rs = bumpExpr rt d i rs
bumpExpr _ _ ESizeInfty rs = rs
bumpExpr _ d (EVar x) rs = bumpVar d x RNom rs
bumpExpr rt d (ELam _ _ _ b) rs = bumpExpr rt (Succ d) b rs
bumpExpr rt d (ELamR _ vis _ _ b) rs = bumpExpr rt (Succ d) b rs
bumpExpr rt d (ESolo e) rs = bumpExpr rt d e rs
bumpExpr rt d (ECaseSolo e arm) rs = bumpExpr rt d arm (bumpExpr rt d e rs)
bumpExpr rt d (EIntAdd _ f a) rs = bumpExpr rt d a (bumpExpr rt d f rs)
bumpExpr rt d (EApp f a) rs = bumpExpr rt d a (bumpExpr rt d f rs)
bumpExpr rt d (ETLam _ _ b) rs = bumpExpr rt (Succ d) b rs
bumpExpr rt d (ETApp e t) rs = bumpTy rt d t RNom (bumpExpr rt d e rs)
bumpExpr rt d (ECoLam _ _ b) rs = bumpExpr rt (Succ d) b rs
bumpExpr rt d (ECoLamR _ _ b) rs = bumpExpr rt (Succ d) b rs
bumpExpr rt d (ECoApp f _) rs = bumpExpr rt d f rs
bumpExpr rt d (ECoAppR f _) rs = bumpExpr rt d f rs
bumpExpr rt d (ECast e _) rs = bumpExpr rt d e rs
bumpExpr rt d (ECastR e _) rs = bumpExpr rt d e rs
bumpExpr rt d (ESubMult e _) rs = bumpExpr rt d e rs
bumpExpr rt d (EPack _ w e) rs = bumpExpr rt d e (bumpTy rt d w RNom rs)
bumpExpr rt d (EUnpack _ _ p _ b) rs = bumpExpr rt (Succ (Succ d)) b (bumpExpr rt d p rs)
bumpExpr rt d (EObservedField _ cur _) rs = bumpExpr rt d cur rs
bumpExpr rt d (EPrivateField _ _ cur) rs = bumpExpr rt d cur rs
bumpExpr rt d (EObservedCase _ p q _ arms) rs = bumpExprs rt (Succ (Succ d)) arms (bumpExpr rt d q (bumpExpr rt d p rs))
bumpExpr rt d (EUnpackNested _ p _ arms) rs = bumpExprs rt (Succ (Succ d)) arms (bumpExpr rt d p rs)
bumpExpr rt d (EUnpackCase _ p _ arms) rs = bumpExprs rt (Succ d) arms (bumpExpr rt d p rs)
bumpExpr rt d (EUnpackPack _ _ w e body) rs =
    bumpExpr rt (Succ (Succ d)) body (bumpExpr rt d e (bumpTy rt d w RNom rs))
bumpExpr rt d (ECon _ _ _ _ xs _ es) rs = bumpExprs rt d es (bumpTys rt d xs RNom rs)
bumpExpr rt d (ECaseMatch e _ m u) rs = bumpExpr rt d u (bumpExpr rt d m (bumpExpr rt d e rs))
bumpExpr rt d (ECaseLit e _ _ alts def) rs = bumpExpr rt (Succ d) def (bumpExprs rt (Succ d) alts (bumpExpr rt d e rs))
bumpExpr rt d (ECase _ e _ alts) rs = bumpExprs rt d alts (bumpExpr rt d e rs)
bumpExpr rt d (ECaseR _ _ e _ _ alts) rs = bumpExprs rt d alts (bumpExpr rt d e rs)
bumpExpr rt d (ELet _ _ a b) rs = bumpExpr rt (Succ d) b (bumpExpr rt d a rs)
bumpExpr rt d (EFix _ e) rs = bumpExpr rt (Succ d) e rs
bumpExpr rt d (ETy t) rs = bumpTy rt d t RNom rs
bumpExpr _ _ (ELit _) rs = rs
bumpExpr _ _ (EAbsurd _ _) rs = rs
bumpExpr rt d (ESizeOrdLam _ b) rs = bumpExpr rt (Succ d) b rs
bumpExpr rt d (ESizeSubLam _ _ b) rs = bumpExpr rt (Succ d) b rs
bumpExpr rt d (ESizeOrdApp f _) rs = bumpExpr rt d f rs
bumpExpr rt d (ESizeSubApp f _) rs = bumpExpr rt d f rs
bumpExpr rt d (EDelay _ _ _ g) rs = bumpExpr rt d g rs
bumpExpr rt d (EForce j _ e) rs = bumpTy rt d j RNom (bumpExpr rt d e rs)
bumpExpr rt d (ECoerceSize e _) rs = bumpExpr rt d e rs

-- | 'bumpExpr' on a list of expressions.
bumpExprs :: RoleTable -> Nat -> List Expr -> List Role -> List Role
bumpExprs _ _ [] rs = rs
bumpExprs rt d (e : es) rs = bumpExprs rt d es (bumpExpr rt d e rs)

{- | Walk parameter kinds in source order, bumping earlier parameters mentioned
in later parameter kinds to 'RNom' and accumulating the reversed role list.
-}
bumpKinds :: RoleTable -> List Kind -> List Role -> List Role -> List Role
bumpKinds _ [] _ rsRev = rsRev
bumpKinds _ (_ : _) [] rsRev = rsRev
bumpKinds rt (k : ks) (r : rs) rsRev = bumpKinds rt ks rs (r : bumpKind rt Zero k rsRev)

{- | Bump reversed parameter roles across a constructor telescope at depth @d@
of bound existentials and retained fields.
-}
bumpSlots :: RoleTable -> Nat -> List Slot -> List Role -> List Role
bumpSlots _ _ [] rs = rs
bumpSlots rt d (SEx k : slots) rs = bumpSlots rt (Succ d) slots (bumpKind rt d k rs)
bumpSlots rt d (SEq (MkEqn l r) : slots) rs = bumpSlots rt (Succ d) slots (bumpTy rt d r RNom (bumpTy rt d l RNom rs))
bumpSlots rt d (SEqR (MkEqn l r) : slots) rs = bumpSlots rt d slots (bumpTy rt d r RRep (bumpTy rt d l RRep rs))
bumpSlots rt d (SPrimField _ : slots) rs = bumpSlots rt d slots rs
bumpSlots rt d (SSizeOrd _ _ l r : slots) rs = bumpSlots rt d slots (bumpTy rt d r RNom (bumpTy rt d l RNom rs))
bumpSlots rt d (SField mp f : slots) rs = bumpSlots rt (Succ d) slots (bumpTy rt d f RRep (bumpTy rt d mp RNom rs))

-- | 'bumpSlots' on one constructor.
bumpCon :: RoleTable -> Con -> List Role -> List Role
bumpCon rt (MkCon slots) rs = bumpSlots rt Zero slots rs

-- | 'bumpCon' on a list of constructors.
bumpCons :: RoleTable -> List Con -> List Role -> List Role
bumpCons _ [] rs = rs
bumpCons rt (c : cs) rs = bumpCons rt cs (bumpCon rt c rs)

-- | One demand pass for one declaration (in source parameter order).
stepDecl :: RoleTable -> Decl -> List Role -> List Role
stepDecl _ (MkFamilyDecl ks _ _) _ = nominalParams ks
stepDecl rt (MkDecl ks cs) rs = revRoles (bumpCons rt cs (bumpKinds rt ks rs []))
stepDecl rt (MkCoDecl ks cs) rs = revRoles (bumpCons rt cs (bumpKinds rt ks rs []))
stepDecl rt (MkNewDecl ks rep) rs = revRoles (bumpTy rt Zero rep RRep (bumpKinds rt ks rs []))

-- | One demand pass over a list of declarations.
stepDecls :: RoleTable -> List Decl -> RoleTable -> RoleTable
stepDecls _ [] _ = []
stepDecls _ (_ : _) [] = []
stepDecls rt (decl : ds) (rs : rts) = stepDecl rt decl rs : stepDecls rt ds rts

-- | A role list has the same length as a parameter kind list.
type RoleLen :: List Kind -> List Role -> Type
data RoleLen ks rs where
    RLNil :: RoleLen [] []
    RLCons :: RoleLen ks rs -> RoleLen (k : ks) (r : rs)

-- | Family role vectors contain one nominal entry per kind.
nominalLen :: foreach (ks :: List Kind) -> RoleLen ks (nominalParams ks)
nominalLen [] = RLNil
nominalLen (_ : ks) = RLCons (nominalLen ks)

-- | Nominal roles bound every other role above.
belowNominal :: foreach (ks :: List Kind) (rs :: List Role) -> RoleLen ks rs -> RolesLe rs (nominalParams ks)
belowNominal [] [] RLNil = ListLENil
belowNominal (_ : ks) (_ : rs) (RLCons l) = ListLECons (MkRoleLe RGNom) (belowNominal ks rs l)

-- | A family role vector cannot be strengthened.
aboveNominal :: foreach (ks :: List Kind) (rs :: List Role) -> RolesLe (nominalParams ks) rs -> rs :~: nominalParams ks
aboveNominal [] [] ListLENil = Refl
aboveNominal (_ : ks) (_ : rs) (ListLECons (MkRoleLe RGNom) l) = case aboveNominal ks rs l of Refl -> Refl

-- | Extract 'RoleLen' from 'RoleKinds'.
roleKindsLen :: RoleKinds rt rs ks rsRev -> RoleLen ks rs
roleKindsLen RKNil = RLNil
roleKindsLen (RKCons _ rest) = RLCons (roleKindsLen rest)

-- | Drop equal-length reversed prefixes from 'RolesLe' on 'revAppendRoles'.
revAppendRolesSuffixLe ::
    forall ks.
    foreach (rs1 :: List Role) (rs2 :: List Role) (acc1 :: List Role) (acc2 :: List Role) ->
    RoleLen ks rs1 ->
    RoleLen ks rs2 ->
    RolesLe (revAppendRoles rs1 acc1) (revAppendRoles rs2 acc2) ->
    RolesLe acc1 acc2
revAppendRolesSuffixLe [] [] _ _ RLNil RLNil le = le
revAppendRolesSuffixLe (r1 : rs1) (r2 : rs2) acc1 acc2 (RLCons rl1) (RLCons rl2) le =
    case revAppendRolesSuffixLe rs1 rs2 (r1 : acc1) (r2 : acc2) rl1 rl2 le of
        ListLECons _ rest -> rest

-- | Shape witness: a role table matches the parameter counts of declarations.
type ShapeDecls :: List Decl -> RoleTable -> Type
data ShapeDecls ds rt where
    SDNil :: ShapeDecls [] []
    SDDecl :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkDecl ks cs : ds) (rs : rts)
    SDCoDecl :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkCoDecl ks cs : ds) (rs : rts)
    SDFamily :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkFamilyDecl ks mode rules : ds) (rs : rts)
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
shapeLookupDecl sd LHere = case sd of
    SDDecl rl _ -> ShapeLookup LHere rl
shapeLookupDecl sd (LThere l) = case sd of
    SDDecl _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDCoDecl _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDFamily _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDNew _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl

-- | 'ShapeDecls' lookup for a newtype.
shapeLookupNew ::
    ShapeDecls ds rt ->
    Lookup ds d (MkNewDecl ks rep) ->
    ShapeLookup rt d ks
shapeLookupNew sd LHere = case sd of
    SDNew rl _ -> ShapeLookup LHere rl
shapeLookupNew sd (LThere l) = case sd of
    SDDecl _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDCoDecl _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDFamily _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDNew _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl

-- | 'ShapeDecls' lookup for any declaration (datatype or newtype).
shapeLookupAny ::
    ShapeDecls ds rt ->
    Lookup ds d decl ->
    ShapeLookup rt d (declParams decl)
shapeLookupAny sd LHere = case sd of
    SDDecl rl _ -> ShapeLookup LHere rl
    SDCoDecl rl _ -> ShapeLookup LHere rl
    SDFamily rl _ -> ShapeLookup LHere rl
    SDNew rl _ -> ShapeLookup LHere rl
shapeLookupAny sd (LThere l) = case sd of
    SDDecl _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDCoDecl _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDFamily _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDNew _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl

-- | 'RolesLe' keeps 'RoleLen'.
roleLenLe :: RoleLen ks rs1 -> RolesLe rs1 rs2 -> RoleLen ks rs2
roleLenLe RLNil ListLENil = RLNil
roleLenLe (RLCons rl) (ListLECons _ le) = RLCons (roleLenLe rl le)

-- | 'RoleTableLe' keeps 'ShapeDecls'.
shapeLe :: ShapeDecls ds rt1 -> RoleTableLe rt1 rt2 -> ShapeDecls ds rt2
shapeLe SDNil ListLENil = SDNil
shapeLe (SDDecl rl rest) (ListLECons le rtle) = SDDecl (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDCoDecl rl rest) (ListLECons le rtle) = SDCoDecl (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDFamily rl rest) (ListLECons le rtle) = SDFamily (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDNew rl rest) (ListLECons le rtle) = SDNew (roleLenLe rl le) (shapeLe rest rtle)

-- | 'initParams' matches parameter kinds.
initParamsLen :: foreach (ks :: List Kind) -> RoleLen ks (initParams ks)
initParamsLen [] = RLNil
initParamsLen (_ : ks) = RLCons (initParamsLen ks)

-- | 'initRoles' has the shape of @sig@.
initRolesShape :: foreach (sig :: Sig) -> ShapeDecls sig (initRoles sig)
initRolesShape [] = SDNil
initRolesShape (MkDecl ks _ : ds) = SDDecl (initParamsLen ks) (initRolesShape ds)
initRolesShape (MkCoDecl ks _ : ds) = SDCoDecl (initParamsLen ks) (initRolesShape ds)
initRolesShape (MkFamilyDecl ks _ _ : ds) = SDFamily (nominalLen ks) (initRolesShape ds)
initRolesShape (MkNewDecl ks _ : ds) = SDNew (initParamsLen ks) (initRolesShape ds)

-- | 'initParams' is at most any role list of the same length.
initParamsLe :: foreach (ks :: List Kind) -> RoleLen ks rs -> RolesLe (initParams ks) rs
initParamsLe [] RLNil = ListLENil
initParamsLe (_ : ks) (RLCons rl) = ListLECons (MkRoleLe RGPhant) (initParamsLe ks rl)

-- | 'initRoles' is at most any sound role table.
initRolesLe :: foreach (ds :: List Decl) -> RolesOk sig rt ds rts -> RoleTableLe (initRoles ds) rts
initRolesLe [] RolesNil = ListLENil
initRolesLe (MkDecl ks _ : ds) (RolesDecl rk _ rest) = ListLECons (initParamsLe ks (roleKindsLen rk)) (initRolesLe ds rest)
initRolesLe (MkCoDecl ks _ : ds) (RolesCoDecl rk _ rest) = ListLECons (initParamsLe ks (roleKindsLen rk)) (initRolesLe ds rest)
initRolesLe (MkFamilyDecl ks _ _ : ds) (RolesFamily rest) = ListLECons (rolesLeRefl (nominalParams ks)) (initRolesLe ds rest)
initRolesLe (MkNewDecl ks _ : ds) (RolesNew rk _ rest) = ListLECons (initParamsLe ks (roleKindsLen rk)) (initRolesLe ds rest)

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
bumpKindMono _ _ (KUnboxed _) rs = rolesLeRefl rs
bumpKindMono _ _ KType rs = rolesLeRefl rs
bumpKindMono rt d (KTy a) rs = bumpTyMono rt d a RNom rs
bumpKindMono rt d (KFun m k1 k2) rs =
    rolesLeTrans (rolesLeTrans (bumpKindMono rt d k1 rs) (bumpKindMono rt (Succ d) k2 (bumpKind rt d k1 rs))) (bumpTyMono rt d m RNom (bumpKind rt (Succ d) k2 (bumpKind rt d k1 rs)))
bumpKindMono rt d (KCoFun t1 t2 k) rs =
    rolesLeTrans
        (bumpTyMono rt d t1 RNom rs)
        ( rolesLeTrans
            (bumpTyMono rt d t2 RNom (bumpTy rt d t1 RNom rs))
            (bumpKindMono rt (Succ d) k (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs)))
        )

-- | Monotonicity of one spine step.
bumpAppMonoStep ::
    foreach (rt :: RoleTable) (d :: Nat) (a :: Ty) (req :: Role) (rs :: List Role) (res :: BumpSpineRes) ->
    RolesLe rs (bumpSpineRoles res) ->
    RolesLe rs (bumpSpineRoles (bumpAppStep rt d a req res))
bumpAppMonoStep rt d a req _ (MkBumpSpine (Just (r : _)) rs1) le =
    rolesLeTrans le (bumpTyMono rt d a (composeRole req r) rs1)
bumpAppMonoStep rt d a req _ (MkBumpSpine (Just []) rs1) le =
    rolesLeTrans le (bumpTyMono rt d a (composeRole req RNom) rs1)
bumpAppMonoStep rt d a req _ (MkBumpSpine Nothing rs1) le =
    rolesLeTrans le (bumpTyMono rt d a (composeRole req RNom) rs1)

-- | Monotonicity of 'bumpTyAct'.
bumpTyActMono :: foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpTyAct rt d t req rs)
bumpTyActMono _ d (TVar x) req rs = bumpVarMono d x req rs
bumpTyActMono rt d (TArr _ m mp a b) req rs =
    let rs1 = bumpTy rt d a req rs
        rs2 = bumpTy rt d b req rs1
        rs3 = bumpTy rt d m RNom rs2
     in rolesLeTrans (bumpTyMono rt d a req rs) (rolesLeTrans (bumpTyMono rt d b req rs1) (rolesLeTrans (bumpTyMono rt d m RNom rs2) (bumpTyMono rt d mp RNom rs3)))
bumpTyActMono rt d (TAll _ m k b) req rs =
    rolesLeTrans (rolesLeTrans (bumpKindMono rt d k rs) (bumpTyMono rt (Succ d) b req (bumpKind rt d k rs))) (bumpTyMono rt d m RNom (bumpTy rt (Succ d) b req (bumpKind rt d k rs)))
bumpTyActMono rt d (TExists _ k b) req rs =
    rolesLeTrans (bumpKindMono rt d k rs) (bumpTyMono rt (Succ d) b req (bumpKind rt d k rs))
bumpTyActMono rt d (TPi _ _ mp a b) req rs =
    let rs1 = bumpTy rt d a RNom rs
        rs2 = bumpTy rt (Succ d) b req rs1
     in rolesLeTrans (bumpTyMono rt d a RNom rs) (rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) (bumpTyMono rt d mp RNom rs2))
bumpTyActMono rt d (TCoArr t1 t2 b) req rs =
    rolesLeTrans
        (bumpTyMono rt d t1 RNom rs)
        ( rolesLeTrans
            (bumpTyMono rt d t2 RNom (bumpTy rt d t1 RNom rs))
            (bumpTyMono rt (Succ d) b req (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs)))
        )
bumpTyActMono rt d (TCoArrR t1 t2 b) req rs =
    rolesLeTrans
        (bumpTyMono rt d t1 req rs)
        ( rolesLeTrans
            (bumpTyMono rt d t2 req (bumpTy rt d t1 req rs))
            (bumpTyMono rt (Succ d) b req (bumpTy rt d t2 req (bumpTy rt d t1 req rs)))
        )
bumpTyActMono _ _ TMatchability _ rs = rolesLeRefl rs
bumpTyActMono _ _ TMultiplicity _ rs = rolesLeRefl rs
bumpTyActMono _ _ TMultOne _ rs = rolesLeRefl rs
bumpTyActMono _ _ TMultMany _ rs = rolesLeRefl rs
bumpTyActMono rt d (TMultMul p q) _ rs =
    rolesLeTrans (bumpTyMono rt d p RNom rs) (bumpTyMono rt d q RNom (bumpTy rt d p RNom rs))
bumpTyActMono _ _ TSize _ rs = rolesLeRefl rs
bumpTyActMono _ _ TExtSize _ rs = rolesLeRefl rs
bumpTyActMono _ _ TSize0 _ rs = rolesLeRefl rs
bumpTyActMono rt d (TSizeUp i) _ rs = bumpTyMono rt d i RNom rs
bumpTyActMono rt d (TSizeMax i j) _ rs =
    rolesLeTrans (bumpTyMono rt d i RNom rs) (bumpTyMono rt d j RNom (bumpTy rt d i RNom rs))
bumpTyActMono rt d (TSizeFin i) _ rs = bumpTyMono rt d i RNom rs
bumpTyActMono _ _ TSizeInfty _ rs = rolesLeRefl rs
bumpTyActMono rt d (TSizeLt _ i j) _ rs =
    rolesLeTrans (bumpTyMono rt d i RNom rs) (bumpTyMono rt d j RNom (bumpTy rt d i RNom rs))
bumpTyActMono rt d (TSizeLe _ i j) _ rs =
    rolesLeTrans (bumpTyMono rt d i RNom rs) (bumpTyMono rt d j RNom (bumpTy rt d i RNom rs))
bumpTyActMono rt d (TSizeSub a b) _ rs =
    rolesLeTrans (bumpTyMono rt d a RNom rs) (bumpTyMono rt d b RNom (bumpTy rt d a RNom rs))
bumpTyActMono rt d (TDelayed _ i f) _ rs =
    rolesLeTrans (bumpTyMono rt d i RNom rs) (bumpTyMono rt d f RNom (bumpTy rt d i RNom rs))
bumpTyActMono rt d (TSizeArr p b) req rs =
    rolesLeTrans (bumpTyMono rt d p RNom rs) (bumpTyMono rt d b req (bumpTy rt d p RNom rs))
bumpTyActMono rt d (TCApp f _) req rs = bumpTyMono rt d f req rs
bumpTyActMono rt d (TSolo a) req rs = bumpTyMono rt d a req rs
bumpTyActMono _ _ (TPrim _) _ rs = rolesLeRefl rs
bumpTyActMono _ _ (TCon _) _ rs = rolesLeRefl rs
bumpTyActMono rt d (TApp f a) req rs =
    bumpAppMonoStep rt d a req rs (bumpApp rt d f req rs) (bumpTyActMono rt d f req rs)
bumpTyActMono rt d (TCast t _) req rs = bumpTyMono rt d t req rs
bumpTyActMono rt d (TFam _ args) _ rs = bumpTysMono rt d args RNom rs
bumpTyActMono rt d (TPro _ _ ts fs) _ rs =
    rolesLeTrans (bumpTysMono rt d ts RNom rs) (bumpTysMono rt d fs RNom (bumpTys rt d ts RNom rs))
bumpTyActMono rt d (THidden e) _ rs = bumpExprMono rt d e rs
bumpTyActMono rt d (TTm e) _ rs = bumpExprMono rt d e rs

-- | Monotonicity of 'bumpTys'.
bumpTysMono ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    RolesLe rs (bumpTys rt d us req rs)
bumpTysMono _ _ [] _ rs = rolesLeRefl rs
bumpTysMono rt d (u : us) req rs =
    rolesLeTrans
        (bumpTyMono rt d u req rs)
        (bumpTysMono rt d us req (bumpTy rt d u req rs))

-- | Monotonicity of 'bumpExpr'.
bumpExprMono ::
    foreach (rt :: RoleTable) (d :: Nat) (e :: Expr) (rs :: List Role) ->
    RolesLe rs (bumpExpr rt d e rs)
bumpExprMono _ _ (EMatch _) rs = rolesLeRefl rs
bumpExprMono _ _ EMultOne rs = rolesLeRefl rs
bumpExprMono _ _ EMultMany rs = rolesLeRefl rs
bumpExprMono rt d (EMultMul p q) rs =
    rolesLeTrans (bumpExprMono rt d p rs) (bumpExprMono rt d q (bumpExpr rt d p rs))
bumpExprMono _ _ ESize0 rs = rolesLeRefl rs
bumpExprMono rt d (ESizeUp i) rs = bumpExprMono rt d i rs
bumpExprMono rt d (ESizeMax i j) rs =
    rolesLeTrans (bumpExprMono rt d i rs) (bumpExprMono rt d j (bumpExpr rt d i rs))
bumpExprMono rt d (ESizeFin i) rs = bumpExprMono rt d i rs
bumpExprMono _ _ ESizeInfty rs = rolesLeRefl rs
bumpExprMono _ d (EVar x) rs = bumpVarMono d x RNom rs
bumpExprMono rt d (ELam _ _ _ b) rs = bumpExprMono rt (Succ d) b rs
bumpExprMono rt d (ELamR _ vis _ _ b) rs = bumpExprMono rt (Succ d) b rs
bumpExprMono rt d (ESolo e) rs = bumpExprMono rt d e rs
bumpExprMono rt d (ECaseSolo e arm) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpExprMono rt d arm (bumpExpr rt d e rs))
bumpExprMono rt d (EIntAdd _ f a) rs =
    rolesLeTrans (bumpExprMono rt d f rs) (bumpExprMono rt d a (bumpExpr rt d f rs))
bumpExprMono rt d (EApp f a) rs =
    rolesLeTrans (bumpExprMono rt d f rs) (bumpExprMono rt d a (bumpExpr rt d f rs))
bumpExprMono rt d (ETLam _ _ b) rs = bumpExprMono rt (Succ d) b rs
bumpExprMono rt d (ETApp e t) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpTyMono rt d t RNom (bumpExpr rt d e rs))
bumpExprMono rt d (ECoLam _ _ b) rs = bumpExprMono rt (Succ d) b rs
bumpExprMono rt d (ECoLamR _ _ b) rs = bumpExprMono rt (Succ d) b rs
bumpExprMono rt d (ECoApp f _) rs = bumpExprMono rt d f rs
bumpExprMono rt d (ECoAppR f _) rs = bumpExprMono rt d f rs
bumpExprMono rt d (ECast e _) rs = bumpExprMono rt d e rs
bumpExprMono rt d (ECastR e _) rs = bumpExprMono rt d e rs
bumpExprMono rt d (ESubMult e _) rs = bumpExprMono rt d e rs
bumpExprMono rt d (EPack _ w e) rs =
    rolesLeTrans (bumpTyMono rt d w RNom rs) (bumpExprMono rt d e (bumpTy rt d w RNom rs))
bumpExprMono rt d (EUnpack _ _ p _ b) rs = rolesLeTrans (bumpExprMono rt d p rs) (bumpExprMono rt (Succ (Succ d)) b (bumpExpr rt d p rs))
bumpExprMono rt d (EObservedField _ cur _) rs = bumpExprMono rt d cur rs
bumpExprMono rt d (EPrivateField _ _ cur) rs = bumpExprMono rt d cur rs
bumpExprMono rt d (EObservedCase _ p q _ arms) rs = rolesLeTrans (bumpExprMono rt d p rs) (rolesLeTrans (bumpExprMono rt d q (bumpExpr rt d p rs)) (bumpExprsMono rt (Succ (Succ d)) arms (bumpExpr rt d q (bumpExpr rt d p rs))))
bumpExprMono rt d (EUnpackNested _ p _ arms) rs = rolesLeTrans (bumpExprMono rt d p rs) (bumpExprsMono rt (Succ (Succ d)) arms (bumpExpr rt d p rs))
bumpExprMono rt d (EUnpackCase _ p _ arms) rs = rolesLeTrans (bumpExprMono rt d p rs) (bumpExprsMono rt (Succ d) arms (bumpExpr rt d p rs))
bumpExprMono rt d (EUnpackPack _ _ w e body) rs =
    let rs1 = bumpTy rt d w RNom rs
        rs2 = bumpExpr rt d e rs1
     in rolesLeTrans
            (bumpTyMono rt d w RNom rs)
            (rolesLeTrans (bumpExprMono rt d e rs1) (bumpExprMono rt (Succ (Succ d)) body rs2))
bumpExprMono rt d (ECon _ _ _ _ xs _ es) rs =
    rolesLeTrans (bumpTysMono rt d xs RNom rs) (bumpExprsMono rt d es (bumpTys rt d xs RNom rs))
bumpExprMono rt d (ECaseMatch e _ m u) rs =
    let rs1 = bumpExpr rt d e rs
     in rolesLeTrans (bumpExprMono rt d e rs) (rolesLeTrans (bumpExprMono rt d m rs1) (bumpExprMono rt d u (bumpExpr rt d m rs1)))
bumpExprMono rt d (ECaseLit e _ _ alts def) rs =
    let rs1 = bumpExpr rt d e rs
     in rolesLeTrans (bumpExprMono rt d e rs) (rolesLeTrans (bumpExprsMono rt (Succ d) alts rs1) (bumpExprMono rt (Succ d) def (bumpExprs rt (Succ d) alts rs1)))
bumpExprMono rt d (ECase _ e _ alts) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpExprsMono rt d alts (bumpExpr rt d e rs))
bumpExprMono rt d (ECaseR _ _ e _ _ alts) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpExprsMono rt d alts (bumpExpr rt d e rs))
bumpExprMono rt d (ELet _ _ a b) rs =
    rolesLeTrans (bumpExprMono rt d a rs) (bumpExprMono rt (Succ d) b (bumpExpr rt d a rs))
bumpExprMono rt d (EFix _ e) rs = bumpExprMono rt (Succ d) e rs
bumpExprMono rt d (ETy t) rs = bumpTyMono rt d t RNom rs
bumpExprMono _ _ (ELit _) rs = rolesLeRefl rs
bumpExprMono _ _ (EAbsurd _ _) rs = rolesLeRefl rs
bumpExprMono rt d (ESizeOrdLam _ b) rs = bumpExprMono rt (Succ d) b rs
bumpExprMono rt d (ESizeSubLam _ _ b) rs = bumpExprMono rt (Succ d) b rs
bumpExprMono rt d (ESizeOrdApp f _) rs = bumpExprMono rt d f rs
bumpExprMono rt d (ESizeSubApp f _) rs = bumpExprMono rt d f rs
bumpExprMono rt d (EDelay _ _ _ g) rs = bumpExprMono rt d g rs
bumpExprMono rt d (EForce j _ e) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpTyMono rt d j RNom (bumpExpr rt d e rs))
bumpExprMono rt d (ECoerceSize e _) rs = bumpExprMono rt d e rs

-- | Monotonicity of 'bumpExprs'.
bumpExprsMono ::
    foreach (rt :: RoleTable) (d :: Nat) (es :: List Expr) (rs :: List Role) ->
    RolesLe rs (bumpExprs rt d es rs)
bumpExprsMono _ _ [] rs = rolesLeRefl rs
bumpExprsMono rt d (e : es) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpExprsMono rt d es (bumpExpr rt d e rs))

-- | Monotonicity of 'bumpKinds'.
bumpKindsMono ::
    foreach (rt :: RoleTable) (ks :: List Kind) (rs :: List Role) (rsRev0 :: List Role) (rsRev :: List Role) ->
    RoleLen ks rs ->
    RolesLe rsRev0 rsRev ->
    RolesLe (revAppendRoles rs rsRev0) (bumpKinds rt ks rs rsRev)
bumpKindsMono _ [] [] _ _ RLNil le = le
bumpKindsMono rt (k : ks) (r : rs) rsRev0 rsRev (RLCons rl) le =
    bumpKindsMono
        rt
        ks
        rs
        (r : rsRev0)
        (r : bumpKind rt Zero k rsRev)
        rl
        (ListLECons (MkRoleLe (roleGeRefl r)) (rolesLeTrans le (bumpKindMono rt Zero k rsRev)))

-- | Monotonicity of 'bumpSlots'.
bumpSlotsMono :: foreach (rt :: RoleTable) (d :: Nat) (slots :: List Slot) (rs :: List Role) -> RolesLe rs (bumpSlots rt d slots rs)
bumpSlotsMono _ _ [] rs = rolesLeRefl rs
bumpSlotsMono rt d (SEx k : slots) rs =
    rolesLeTrans (bumpKindMono rt d k rs) (bumpSlotsMono rt (Succ d) slots (bumpKind rt d k rs))
bumpSlotsMono rt d (SEq (MkEqn l r) : slots) rs =
    let rs1 = bumpTy rt d l RNom rs
        rs2 = bumpTy rt d r RNom rs1
     in rolesLeTrans
            (bumpTyMono rt d l RNom rs)
            (rolesLeTrans (bumpTyMono rt d r RNom rs1) (bumpSlotsMono rt (Succ d) slots rs2))
bumpSlotsMono rt d (SEqR (MkEqn l r) : slots) rs =
    let rs1 = bumpTy rt d l RRep rs
        rs2 = bumpTy rt d r RRep rs1
     in rolesLeTrans
            (bumpTyMono rt d l RRep rs)
            (rolesLeTrans (bumpTyMono rt d r RRep rs1) (bumpSlotsMono rt d slots rs2))
bumpSlotsMono rt d (SPrimField _ : slots) rs = bumpSlotsMono rt d slots rs
bumpSlotsMono rt d (SSizeOrd _ _ l r : slots) rs =
    let rs1 = bumpTy rt d l RNom rs
        rs2 = bumpTy rt d r RNom rs1
     in rolesLeTrans
            (bumpTyMono rt d l RNom rs)
            (rolesLeTrans (bumpTyMono rt d r RNom rs1) (bumpSlotsMono rt d slots rs2))
bumpSlotsMono rt d (SField mp f : slots) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d f RRep rs1
     in rolesLeTrans (bumpTyMono rt d mp RNom rs) (rolesLeTrans (bumpTyMono rt d f RRep rs1) (bumpSlotsMono rt (Succ d) slots rs2))

-- | Monotonicity of 'bumpCon'.
bumpConMono :: foreach (rt :: RoleTable) (c :: Con) (rs :: List Role) -> RolesLe rs (bumpCon rt c rs)
bumpConMono rt (MkCon slots) rs = bumpSlotsMono rt Zero slots rs

-- | Monotonicity of 'bumpCons'.
bumpConsMono :: foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) -> RolesLe rs (bumpCons rt cs rs)
bumpConsMono _ [] rs = rolesLeRefl rs
bumpConsMono rt (c : cs) rs =
    rolesLeTrans (bumpConMono rt c rs) (bumpConsMono rt cs (bumpCon rt c rs))

-- | Monotonicity of 'stepDecls'.
stepDeclsMono ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    ShapeDecls ds rts ->
    RoleTableLe rts (stepDecls rt ds rts)
stepDeclsMono _ [] [] SDNil = ListLENil
stepDeclsMono rt (MkDecl ks cs : ds) (rs : rts) (SDDecl rl rest) =
    let rs1 = bumpKinds rt ks rs []
        le = rolesLeTrans (bumpKindsMono rt ks rs [] [] rl ListLENil) (bumpConsMono rt cs rs1)
     in case revRolesInvol rs of
            Refl -> ListLECons (revRolesLe le) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (MkCoDecl ks cs : ds) (rs : rts) (SDCoDecl rl rest) =
    let rs1 = bumpKinds rt ks rs []
        le = rolesLeTrans (bumpKindsMono rt ks rs [] [] rl ListLENil) (bumpConsMono rt cs rs1)
     in case revRolesInvol rs of
            Refl -> ListLECons (revRolesLe le) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (MkFamilyDecl ks _ _ : ds) (rs : rts) (SDFamily rl rest) = ListLECons (belowNominal ks rs rl) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (MkNewDecl ks rep : ds) (rs : rts) (SDNew rl rest) =
    let rs1 = bumpKinds rt ks rs []
        le = rolesLeTrans (bumpKindsMono rt ks rs [] [] rl ListLENil) (bumpTyMono rt Zero rep RRep rs1)
     in case revRolesInvol rs of
            Refl -> ListLECons (revRolesLe le) (stepDeclsMono rt ds rts rest)

-- | 'bumpAt' stays below any sound role list.
bumpAtLe ::
    foreach (p :: Nat) (req :: Role) (rs :: List Role) ->
    RolesLe rs rs' ->
    Lookup rs' p r' ->
    RoleGe r' req ->
    RolesLe (bumpAt p req rs) rs'
bumpAtLe p req rs le l ge = case rs of
    [] -> case le of
        ListLENil -> case l of {}
    r : rs' -> case le of
        ListLECons (MkRoleLe g1) l1 -> case p of
            Zero -> case l of
                LHere -> ListLECons (MkRoleLe (maxRoleLub r req g1 ge)) l1
            Succ p' -> case l of
                LThere l' -> ListLECons (MkRoleLe g1) (bumpAtLe p' req rs' l1 l' ge)

-- | 'bumpVar' stays below any sound role list.
bumpVarLe ::
    foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) ->
    RolesLe rs rs' ->
    Lookup (prependNom d rs') x r' ->
    RoleGe r' req ->
    RolesLe (bumpVar d x req rs) rs'
bumpVarLe Zero p req rs le l ge = bumpAtLe p req rs le l ge
bumpVarLe (Succ _) Zero _ _ le _ _ = le
bumpVarLe (Succ d) (Succ x) req rs le (LThere l) ge = bumpVarLe d x req rs le l ge

-- | 'bumpTy' stays below any sound role table.
bumpTyLe ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d rs') t req' ->
    RolesLe (bumpTy rt d t req rs) rs'
bumpTyLe _ _ _ RPhant _ _ le _ _ = le
bumpTyLe rt d t RRep rs rtle le greq ok = bumpTyActLe rt d t RRep rs NPRep rtle le greq ok
bumpTyLe rt d t RNom rs rtle le greq ok = bumpTyActLe rt d t RNom rs NPNom rtle le greq ok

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
    RoleKind rt' (prependNom d rs') k ->
    RolesLe (bumpKind rt d k rs) rs'
bumpKindLe _ _ (KUnboxed _) _ _ le RKUnboxed = le
bumpKindLe _ _ KType _ _ le RKType = le
bumpKindLe rt d (KTy a) rs rtle le (RKTy ra) = bumpTyLe rt d a RNom rs rtle le RGNom ra
bumpKindLe rt d (KFun m k1 k2) rs rtle le (RKFun rm rk1 rk2) =
    bumpTyLe rt d m RNom (bumpKind rt (Succ d) k2 (bumpKind rt d k1 rs)) rtle (bumpKindLe rt (Succ d) k2 (bumpKind rt d k1 rs) rtle (bumpKindLe rt d k1 rs rtle le rk1) rk2) RGNom rm
bumpKindLe rt d (KCoFun t1 t2 k) rs rtle le (RKCoFun r1 r2 rk) =
    let le1 = bumpTyLe rt d t1 RNom rs rtle le RGNom r1
        rs1 = bumpTy rt d t1 RNom rs
        le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 RGNom r2
     in bumpKindLe rt (Succ d) k (bumpTy rt d t2 RNom rs1) rtle le2 rk

-- | One spine step stays below a sound role table when the argument is nominal.
bumpAppStepLe ::
    foreach (rt :: RoleTable) (d :: Nat) (a :: Ty) (req :: Role) (res :: BumpSpineRes) ->
    RoleTableLe rt rt' ->
    RolesLe (bumpSpineRoles res) rs' ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d rs') a (composeRole req' RNom) ->
    RolesLe (bumpSpineRoles (bumpAppStep rt d a req res)) rs'
bumpAppStepLe rt d a req (MkBumpSpine (Just (r : _)) rs1) rtle le greq ra =
    bumpTyLe rt d a (composeRole req r) rs1 rtle le (composeRoleMono greq (RGNom :: RoleGe RNom r)) ra
bumpAppStepLe rt d a req (MkBumpSpine (Just []) rs1) rtle le greq ra =
    bumpTyLe rt d a (composeRole req RNom) rs1 rtle le (composeRoleMono greq (RGNom :: RoleGe RNom RNom)) ra
bumpAppStepLe rt d a req (MkBumpSpine Nothing rs1) rtle le greq ra =
    bumpTyLe rt d a (composeRole req RNom) rs1 rtle le (composeRoleMono greq (RGNom :: RoleGe RNom RNom)) ra

-- | Split @applyTyArgs f us@ using a 'RoleArgs' spine witness on @us@.
roleArgsSplit ::
    forall rt' rs' f us drs' req'.
    Is (applyTyArgs f us) ->
    RoleArgs rt' rs' us drs' req' ->
    Is2 f us
roleArgsSplit (Is f) RANil = Is2 f []
roleArgsSplit it (RACons _ rargs) = case roleArgsSplit it rargs of
    Is2 (TApp f u) us -> Is2 f (u : us)

-- | Walking a curried constructor prefix stays below any sound role table.
bumpAppApplyLe ::
    foreach (rt :: RoleTable) (d :: Nat) (f :: Ty) (us :: List Ty) (drs :: List Role) (req :: Role) (rs :: List Role) (rs0 :: List Role) ->
    bumpApp rt d f req rs :~: MkBumpSpine (Just drs) rs0 ->
    RoleTableLe rt rt' ->
    RolesLe rs0 rs' ->
    RoleGe req' req ->
    RolesLe drs drs' ->
    RoleArgs rt' (prependNom d rs') us drs' req' ->
    RolesLe (bumpSpineRoles (bumpApp rt d (applyTyArgs f us) req rs)) rs'
bumpAppApplyLe _ _ _ [] _ _ _ _ eq _ le0 _ _ RANil = case eq of
    Refl -> le0
bumpAppApplyLe rt d f (u : us) drs req rs rs0 eq rtle le0 greq drle (RACons ru rargs) = case drle of
    ListLECons (MkRoleLe gr) drle' -> case drs of
        r : drs1 ->
            let le1 = bumpTyLe rt d u (composeRole req r) rs0 rtle le0 (composeRoleMono greq gr) ru
             in case eq of
                    Refl ->
                        bumpAppApplyLe
                            rt
                            d
                            (TApp f u)
                            us
                            drs1
                            req
                            rs
                            (bumpTy rt d u (composeRole req r) rs0)
                            Refl
                            rtle
                            le1
                            greq
                            drle'
                            rargs

-- | 'bumpTyAct' stays below any sound role table.
bumpTyActLe ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    NotPhant req ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d rs') t req' ->
    RolesLe (bumpTyAct rt d t req rs) rs'
bumpTyActLe rt d t req rs np rtle le greq ok = case ok of
    RTPhant -> case notPhantGe np greq of {}
    RTMatchability -> le
    RTMultiplicity -> le
    RTMultOne -> le
    RTMultMany -> le
    RTMultMul rp rq -> case t of
        TMultMul p q ->
            let rs1 = bumpTy rt d p RNom rs
                le1 = bumpTyLe rt d p RNom rs rtle le RGNom rp
             in bumpTyLe rt d q RNom rs1 rtle le1 RGNom rq
    RTSize -> le
    RTExtSize -> le
    RTSize0 -> le
    RTSizeUp ri -> case t of
        TSizeUp i -> bumpTyLe rt d i RNom rs rtle le RGNom ri
    RTSizeMax ri rj -> case t of
        TSizeMax i j ->
            let rs1 = bumpTy rt d i RNom rs
                le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
             in bumpTyLe rt d j RNom rs1 rtle le1 RGNom rj
    RTSizeFin ri -> case t of
        TSizeFin i -> bumpTyLe rt d i RNom rs rtle le RGNom ri
    RTSizeInfty -> le
    RTSizeLt ri rj -> case t of
        TSizeLt _ i j ->
            let rs1 = bumpTy rt d i RNom rs
                le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
             in bumpTyLe rt d j RNom rs1 rtle le1 RGNom rj
    RTSizeLe ri rj -> case t of
        TSizeLe _ i j ->
            let rs1 = bumpTy rt d i RNom rs
                le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
             in bumpTyLe rt d j RNom rs1 rtle le1 RGNom rj
    RTSizeSub ra rb -> case t of
        TSizeSub a b ->
            let rs1 = bumpTy rt d a RNom rs
                le1 = bumpTyLe rt d a RNom rs rtle le RGNom ra
             in bumpTyLe rt d b RNom rs1 rtle le1 RGNom rb
    RTDelayed ri rf -> case t of
        TDelayed _ i f ->
            let rs1 = bumpTy rt d i RNom rs
                le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
             in bumpTyLe rt d f RNom rs1 rtle le1 RGNom rf
    RTSizeArr rp rb -> case t of
        TSizeArr p b ->
            let rs1 = bumpTy rt d p RNom rs
                le1 = bumpTyLe rt d p RNom rs rtle le RGNom rp
             in bumpTyLe rt d b req rs1 rtle le1 greq rb
    RTVar l g -> case t of
        TVar x -> bumpVarLe d x req rs le l (roleGeTrans g greq)
    RTArr rm rmp ra rb -> case t of
        TArr _ m mp a b ->
            let rs1 = bumpTy rt d a req rs
                le1 = bumpTyLe rt d a req rs rtle le greq ra
                rs2 = bumpTy rt d b req rs1
                le2 = bumpTyLe rt d b req rs1 rtle le1 greq rb
                rs3 = bumpTy rt d m RNom rs2
                le3 = bumpTyLe rt d m RNom rs2 rtle le2 RGNom rm
             in bumpTyLe rt d mp RNom rs3 rtle le3 RGNom rmp
    RTAll rm rk rb -> case t of
        TAll _ m k b -> bumpTyLe rt d m RNom (bumpTy rt (Succ d) b req (bumpKind rt d k rs)) rtle (bumpTyLe rt (Succ d) b req (bumpKind rt d k rs) rtle (bumpKindLe rt d k rs rtle le rk) greq rb) RGNom rm
    RTExists rk rb -> case t of
        TExists _ k b -> bumpTyLe rt (Succ d) b req (bumpKind rt d k rs) rtle (bumpKindLe rt d k rs rtle le rk) greq rb
    RTPi rmp ra rb -> case t of
        TPi _ _ mp a b ->
            let rs1 = bumpTy rt d a RNom rs
                le1 = bumpTyLe rt d a RNom rs rtle le RGNom ra
                rs2 = bumpTy rt (Succ d) b req rs1
                le2 = bumpTyLe rt (Succ d) b req rs1 rtle le1 greq rb
             in bumpTyLe rt d mp RNom rs2 rtle le2 RGNom rmp
    RTCoArr r1 r2 rb -> case t of
        TCoArr t1 t2 b ->
            let le1 = bumpTyLe rt d t1 RNom rs rtle le RGNom r1
                rs1 = bumpTy rt d t1 RNom rs
                le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 RGNom r2
             in bumpTyLe rt (Succ d) b req (bumpTy rt d t2 RNom rs1) rtle le2 greq rb
    RTCoArrR r1 r2 rb -> case t of
        TCoArrR t1 t2 b ->
            let le1 = bumpTyLe rt d t1 req rs rtle le greq r1
                rs1 = bumpTy rt d t1 req rs
                le2 = bumpTyLe rt d t2 req rs1 rtle le1 greq r2
             in bumpTyLe rt (Succ d) b req (bumpTy rt d t2 req rs1) rtle le2 greq rb
    RTSolo ra -> case t of
        TSolo a -> bumpTyLe rt d a req rs rtle le greq ra
    RTPrim -> case t of
        TPrim _ -> le
    RTCon -> case t of
        TCon _ -> le
    RTApp rf ra -> case t of
        TApp f a ->
            let leF = bumpTyActLe rt d f req rs np rtle le greq rf
             in bumpAppStepLe rt d a req (bumpApp rt d f req rs) rtle leF greq ra
    RTDApp (l :: Lookup rt' dc0 drs0) rargs -> case roleArgsSplit @_ @_ @(TCon dc0) (Is t) rargs of
        Is2 (TCon dc) us ->
            bumpAppApplyLe
                rt
                d
                (TCon dc)
                us
                (rolesOf rt dc)
                req
                rs
                rs
                Refl
                rtle
                le
                greq
                (roleTableLeLookup rt dc rtle l)
                rargs
    RTCApp rf -> case t of
        TCApp f _ -> bumpTyLe rt d f req rs rtle le greq rf
    RTCast rt0 -> case t of
        TCast u _ -> bumpTyLe rt d u req rs rtle le greq rt0
    RTFamily rargs -> case t of
        TFam _ args -> bumpTysLe rt d args RNom rs rtle le RGNom rargs
    RTPro rts rfs -> case t of
        TPro _ _ ts fs ->
            bumpTysLe rt d fs RNom (bumpTys rt d ts RNom rs) rtle (bumpTysLe rt d ts RNom rs rtle le RGNom rts) RGNom rfs
    RTHidden re -> case t of THidden e -> bumpExprLe rt d e rs rtle le re
    RTTm re -> case t of
        TTm e -> bumpExprLe rt d e rs rtle le re

-- | 'bumpTys' stays below any sound role table.
bumpTysLe ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleGe req' req ->
    RoleTys rt' (prependNom d rs') us req' ->
    RolesLe (bumpTys rt d us req rs) rs'
bumpTysLe _ _ [] _ _ _ le _ RTysNil = le
bumpTysLe rt d (u : us) req rs rtle le greq (RTysCons ru rtys) =
    bumpTysLe
        rt
        d
        us
        req
        (bumpTy rt d u req rs)
        rtle
        (bumpTyLe rt d u req rs rtle le greq ru)
        greq
        rtys

-- | 'bumpExpr' stays below any sound role table.
bumpExprLe ::
    foreach (rt :: RoleTable) (d :: Nat) (e :: Expr) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleExpr rt' (prependNom d rs') e ->
    RolesLe (bumpExpr rt d e rs) rs'
bumpExprLe _ _ (EMatch _) _ _ le REMatch = le
bumpExprLe _ _ EMultOne _ _ le REMultOne = le
bumpExprLe _ _ EMultMany _ _ le REMultMany = le
bumpExprLe rt d (EMultMul p q) rs rtle le (REMultMul rp rq) =
    bumpExprLe rt d q (bumpExpr rt d p rs) rtle (bumpExprLe rt d p rs rtle le rp) rq
bumpExprLe _ _ ESize0 _ _ le RESize0 = le
bumpExprLe rt d (ESizeUp i) rs rtle le (RESizeUp ri) = bumpExprLe rt d i rs rtle le ri
bumpExprLe rt d (ESizeMax i j) rs rtle le (RESizeMax ri rj) =
    bumpExprLe rt d j (bumpExpr rt d i rs) rtle (bumpExprLe rt d i rs rtle le ri) rj
bumpExprLe rt d (ESizeFin i) rs rtle le (RESizeFin ri) = bumpExprLe rt d i rs rtle le ri
bumpExprLe _ _ ESizeInfty _ _ le RESizeInfty = le
bumpExprLe _ d (EVar x) rs _ le (REVar l g) = bumpVarLe d x RNom rs le l g
bumpExprLe rt d (ELam _ _ _ b) rs rtle le (RELam rb) = bumpExprLe rt (Succ d) b rs rtle le rb
bumpExprLe rt d (ELamR _ vis _ _ b) rs rtle le (RELamR rb) = bumpExprLe rt (Succ d) b rs rtle le rb
bumpExprLe rt d (ESolo e) rs rtle le (RESolo re) = bumpExprLe rt d e rs rtle le re
bumpExprLe rt d (ECaseSolo e arm) rs rtle le (RECaseSolo re ra) =
    bumpExprLe rt d arm (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) ra
bumpExprLe rt d (EIntAdd _ f a) rs rtle le (REIntAdd rf ra) =
    bumpExprLe rt d a (bumpExpr rt d f rs) rtle (bumpExprLe rt d f rs rtle le rf) ra
bumpExprLe rt d (EApp f a) rs rtle le (REApp rf ra) =
    bumpExprLe rt d a (bumpExpr rt d f rs) rtle (bumpExprLe rt d f rs rtle le rf) ra
bumpExprLe rt d (ETLam _ _ b) rs rtle le (RETLam rb) = bumpExprLe rt (Succ d) b rs rtle le rb
bumpExprLe rt d (ETApp e t) rs rtle le (RETApp re rt0) =
    bumpTyLe rt d t RNom (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) RGNom rt0
bumpExprLe rt d (ECoLam _ _ b) rs rtle le (RECoLam rb) = bumpExprLe rt (Succ d) b rs rtle le rb
bumpExprLe rt d (ECoLamR _ _ b) rs rtle le (RECoLamR rb) = bumpExprLe rt (Succ d) b rs rtle le rb
bumpExprLe rt d (ECoApp f _) rs rtle le (RECoApp rf) = bumpExprLe rt d f rs rtle le rf
bumpExprLe rt d (ECoAppR f _) rs rtle le (RECoAppR rf) = bumpExprLe rt d f rs rtle le rf
bumpExprLe rt d (ECast e _) rs rtle le (RECast re) = bumpExprLe rt d e rs rtle le re
bumpExprLe rt d (ECastR e _) rs rtle le (RECastR re) = bumpExprLe rt d e rs rtle le re
bumpExprLe rt d (ESubMult e _) rs rtle le (RESubMult re) = bumpExprLe rt d e rs rtle le re
bumpExprLe rt d (EPack _ w e) rs rtle le (REPack rw re) =
    bumpExprLe rt d e (bumpTy rt d w RNom rs) rtle (bumpTyLe rt d w RNom rs rtle le RGNom rw) re
bumpExprLe rt d (EUnpack _ _ p _ b) rs rtle le (REUnpack rp rb) = bumpExprLe rt (Succ (Succ d)) b (bumpExpr rt d p rs) rtle (bumpExprLe rt d p rs rtle le rp) rb
bumpExprLe rt d (EObservedField _ cur _) rs rtle le (REObservedField rcur) = bumpExprLe rt d cur rs rtle le rcur
bumpExprLe rt d (EPrivateField _ _ cur) rs rtle le (REPrivateField rcur) = bumpExprLe rt d cur rs rtle le rcur
bumpExprLe rt d (EObservedCase _ p q _ arms) rs rtle le (REObservedCase rp rq ra) =
    let r1 = bumpExpr rt d p rs
     in bumpExprsLe rt (Succ (Succ d)) arms (bumpExpr rt d q r1) rtle (bumpExprLe rt d q r1 rtle (bumpExprLe rt d p rs rtle le rp) rq) ra
bumpExprLe rt d (EUnpackNested _ p _ arms) rs rtle le (REUnpackNested rp ra) = bumpExprsLe rt (Succ (Succ d)) arms (bumpExpr rt d p rs) rtle (bumpExprLe rt d p rs rtle le rp) ra
bumpExprLe rt d (EUnpackCase _ p _ arms) rs rtle le (REUnpackCase rp ra) = bumpExprsLe rt (Succ d) arms (bumpExpr rt d p rs) rtle (bumpExprLe rt d p rs rtle le rp) ra
bumpExprLe rt d (EUnpackPack _ _ w e body) rs rtle le (REUnpackPack rw re rb) =
    let rs1 = bumpTy rt d w RNom rs
        le1 = bumpTyLe rt d w RNom rs rtle le RGNom rw
     in bumpExprLe rt (Succ (Succ d)) body (bumpExpr rt d e rs1) rtle (bumpExprLe rt d e rs1 rtle le1 re) rb
bumpExprLe rt d (ECon _ _ _ _ xs _ es) rs rtle le (RECon rxs res) =
    bumpExprsLe rt d es (bumpTys rt d xs RNom rs) rtle (bumpTysLe rt d xs RNom rs rtle le RGNom rxs) res
bumpExprLe rt d (ECaseMatch e _ m u) rs rtle le (RECaseMatch re rm ru) =
    let rs1 = bumpExpr rt d e rs
        le1 = bumpExprLe rt d e rs rtle le re
        le2 = bumpExprLe rt d m rs1 rtle le1 rm
     in bumpExprLe rt d u (bumpExpr rt d m rs1) rtle le2 ru
bumpExprLe rt d (ECaseLit e _ _ alts def) rs rtle le (RECaseLit re ralts rf) =
    let rs1 = bumpExpr rt d e rs
        le1 = bumpExprLe rt d e rs rtle le re
        le2 = bumpExprsLe rt (Succ d) alts rs1 rtle le1 ralts
     in bumpExprLe rt (Succ d) def (bumpExprs rt (Succ d) alts rs1) rtle le2 rf
bumpExprLe rt d (ECase _ e _ alts) rs rtle le (RECase re ralts) =
    bumpExprsLe rt d alts (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) ralts
bumpExprLe rt d (ECaseR _ _ e _ _ alts) rs rtle le (RECaseR re ralts) =
    bumpExprsLe rt d alts (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) ralts
bumpExprLe rt d (ELet _ _ a b) rs rtle le (RELet ra rb) =
    bumpExprLe rt (Succ d) b (bumpExpr rt d a rs) rtle (bumpExprLe rt d a rs rtle le ra) rb
bumpExprLe rt d (EFix _ e) rs rtle le (REFix re) = bumpExprLe rt (Succ d) e rs rtle le re
bumpExprLe rt d (ETy t) rs rtle le (RETy rt0) = bumpTyLe rt d t RNom rs rtle le RGNom rt0
bumpExprLe _ _ (ELit _) _ _ le RELit = le
bumpExprLe _ _ (EAbsurd _ _) _ _ le REAbsurd = le
bumpExprLe rt d (ESizeOrdLam _ b) rs rtle le (RESizeOrdLam rb) = bumpExprLe rt (Succ d) b rs rtle le rb
bumpExprLe rt d (ESizeSubLam _ _ b) rs rtle le (RESizeSubLam rb) = bumpExprLe rt (Succ d) b rs rtle le rb
bumpExprLe rt d (ESizeOrdApp f _) rs rtle le (RESizeOrdApp rf) = bumpExprLe rt d f rs rtle le rf
bumpExprLe rt d (ESizeSubApp f _) rs rtle le (RESizeSubApp rf) = bumpExprLe rt d f rs rtle le rf
bumpExprLe rt d (EDelay _ _ _ g) rs rtle le (REDelay rg) = bumpExprLe rt d g rs rtle le rg
bumpExprLe rt d (EForce j _ e) rs rtle le (REForce rj re) =
    bumpTyLe rt d j RNom (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) RGNom rj
bumpExprLe rt d (ECoerceSize e _) rs rtle le (RECoerceSize re) = bumpExprLe rt d e rs rtle le re

-- | 'bumpExprs' stays below any sound role table.
bumpExprsLe ::
    foreach (rt :: RoleTable) (d :: Nat) (es :: List Expr) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleExprs rt' (prependNom d rs') es ->
    RolesLe (bumpExprs rt d es rs) rs'
bumpExprsLe _ _ [] _ _ le REsNil = le
bumpExprsLe rt d (e : es) rs rtle le (REsCons re rest) =
    bumpExprsLe rt d es (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) rest

-- | 'bumpKinds' stays below any sound role table.
bumpKindsLe ::
    foreach (rt :: RoleTable) (ks :: List Kind) (rs :: List Role) (rsRev :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RolesLe rsRev rsRev' ->
    RoleKinds rt' rs' ks rsRev' ->
    RolesLe (bumpKinds rt ks rs rsRev) (revAppendRoles rs' rsRev')
bumpKindsLe _ [] [] _ _ ListLENil leRev RKNil = leRev
bumpKindsLe rt (k : ks) (r : rs) rsRev rtle (ListLECons leHead leTail) leRev (RKCons rk rest) =
    let le1 = bumpKindLe rt Zero k rsRev rtle leRev rk
     in bumpKindsLe rt ks rs (r : bumpKind rt Zero k rsRev) rtle leTail (ListLECons leHead le1) rest

-- | 'bumpSlots' stays below any sound role table.
bumpSlotsLe ::
    foreach (rt :: RoleTable) (d :: Nat) (slots :: List Slot) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleSlots rt' (prependNom d rs') slots ->
    RolesLe (bumpSlots rt d slots rs) rs'
bumpSlotsLe _ _ [] _ _ le RSNil = le
bumpSlotsLe rt d (SEx k : slots) rs rtle le (RSEx rk rest) =
    bumpSlotsLe rt (Succ d) slots (bumpKind rt d k rs) rtle (bumpKindLe rt d k rs rtle le rk) rest
bumpSlotsLe rt d (SEq (MkEqn l r) : slots) rs rtle le (RSEq rl rr rest) =
    let le1 = bumpTyLe rt d l RNom rs rtle le RGNom rl
        rs1 = bumpTy rt d l RNom rs
        le2 = bumpTyLe rt d r RNom rs1 rtle le1 RGNom rr
     in bumpSlotsLe rt (Succ d) slots (bumpTy rt d r RNom rs1) rtle le2 rest
bumpSlotsLe rt d (SEqR (MkEqn l r) : slots) rs rtle le (RSEqR rl rr rest) =
    let le1 = bumpTyLe rt d l RRep rs rtle le RGRep rl
        rs1 = bumpTy rt d l RRep rs
        le2 = bumpTyLe rt d r RRep rs1 rtle le1 RGRep rr
     in bumpSlotsLe rt d slots (bumpTy rt d r RRep rs1) rtle le2 rest
bumpSlotsLe rt d (SPrimField _ : slots) rs rtle le (RSPrim rest) = bumpSlotsLe rt d slots rs rtle le rest
bumpSlotsLe rt d (SSizeOrd _ _ l r : slots) rs rtle le (RSSizeOrd rl rr rest) =
    let le1 = bumpTyLe rt d l RNom rs rtle le RGNom rl
        rs1 = bumpTy rt d l RNom rs
        le2 = bumpTyLe rt d r RNom rs1 rtle le1 RGNom rr
     in bumpSlotsLe rt d slots (bumpTy rt d r RNom rs1) rtle le2 rest
bumpSlotsLe rt d (SField mp f : slots) rs rtle le (RSField rmp rf rest) =
    let rs1 = bumpTy rt d mp RNom rs
        le1 = bumpTyLe rt d mp RNom rs rtle le RGNom rmp
        rs2 = bumpTy rt d f RRep rs1
        le2 = bumpTyLe rt d f RRep rs1 rtle le1 RGRep rf
     in bumpSlotsLe rt (Succ d) slots rs2 rtle le2 rest

-- | 'bumpCons' stays below any sound role table.
bumpConsLe ::
    foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleCons rt' rs' cs ->
    RolesLe (bumpCons rt cs rs) rs'
bumpConsLe _ [] _ _ le RCNil = le
bumpConsLe rt (MkCon slots : cs) rs rtle le (RCCons rslots rest) =
    bumpConsLe rt cs (bumpSlots rt Zero slots rs) rtle (bumpSlotsLe rt Zero slots rs rtle le rslots) rest

-- | 'stepDecls' stays below any sound role table.
stepDeclsLe ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    RoleTableLe rt rt' ->
    RoleTableLe rts rts' ->
    RolesOk sig rt' ds rts' ->
    RoleTableLe (stepDecls rt ds rts) rts'
stepDeclsLe _ [] [] _ ListLENil RolesNil = ListLENil
stepDeclsLe rt (MkDecl ks cs : ds) (rs : rts) rtle (ListLECons le restLe) (RolesDecl rk rcs restOk) =
    let le1 = bumpKindsLe rt ks rs [] rtle le ListLENil rk
        le2 = bumpConsLe rt cs (bumpKinds rt ks rs []) rtle le1 rcs
     in case revRolesInvolR le of
            Refl -> ListLECons (revRolesLe le2) (stepDeclsLe rt ds rts rtle restLe restOk)
stepDeclsLe rt (MkCoDecl ks cs : ds) (rs : rts) rtle (ListLECons le restLe) (RolesCoDecl rk rcs restOk) =
    let le1 = bumpKindsLe rt ks rs [] rtle le ListLENil rk
        le2 = bumpConsLe rt cs (bumpKinds rt ks rs []) rtle le1 rcs
     in case revRolesInvolR le of
            Refl -> ListLECons (revRolesLe le2) (stepDeclsLe rt ds rts rtle restLe restOk)
stepDeclsLe rt (MkFamilyDecl ks _ _ : ds) (_ : rts) rtle (ListLECons _ restLe) (RolesFamily ok) = ListLECons (rolesLeRefl (nominalParams ks)) (stepDeclsLe rt ds rts rtle restLe ok)
stepDeclsLe rt (MkNewDecl ks rep : ds) (rs : rts) rtle (ListLECons le restLe) (RolesNew rk rrep restOk) =
    let le1 = bumpKindsLe rt ks rs [] rtle le ListLENil rk
        le2 = bumpTyLe rt Zero rep RRep (bumpKinds rt ks rs []) rtle le1 RGRep rrep
     in case revRolesInvolR le of
            Refl -> ListLECons (revRolesLe le2) (stepDeclsLe rt ds rts rtle restLe restOk)

-- | Same-length witness between a typing context and a role list.
type CtxLen :: List Entry -> List Role -> Type
data CtxLen g rs where
    CLNil :: CtxLen [] []
    CLCons :: CtxLen g rs -> CtxLen (en : g) (r : rs)

-- | 'paramCtxAcc' has the length of 'revAppendRoles'.
paramCtxAccLen ::
    forall ps acc.
    foreach (ks :: List Kind) (rs :: List Role) ->
    CtxLen ps acc ->
    RoleLen ks rs ->
    CtxLen (paramCtxAcc ps ks) (revAppendRoles rs acc)
paramCtxAccLen [] [] cl RLNil = cl
paramCtxAccLen (k : ks) (r : rs) cl (RLCons rl) =
    paramCtxAccLen @(EType k : ps) @(r : acc) ks rs (CLCons cl) rl

-- | 'paramCtx' has the length of 'revRoles'.
paramCtxLen :: foreach (ks :: List Kind) (rs :: List Role) -> RoleLen ks rs -> CtxLen (paramCtx ks) (revRoles rs)
paramCtxLen ks rs rl = paramCtxAccLen ks rs CLNil rl

-- | A role lookup satisfying a demand.
type ExRoleGe :: List Role -> Nat -> Role -> Type
data ExRoleGe rs x req where
    ExRoleGe :: Lookup rs x r -> RoleGe r req -> ExRoleGe rs x req

-- | Lookup at a bumped variable satisfies its demand at a fixed point.
lookupBumpVar ::
    foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) ->
    CtxLen g (prependNom d rsFin) ->
    LookupEntry g x en ->
    RolesLe (bumpVar d x req rs) rsFin ->
    ExRoleGe (prependNom d rsFin) x req
lookupBumpVar (Succ _) Zero _ _ (CLCons _) EHere _ = ExRoleGe LHere RGNom
lookupBumpVar (Succ d) (Succ x) req rs (CLCons cl) (EThere l) le =
    case lookupBumpVar d x req rs cl l le of
        ExRoleGe l' g -> ExRoleGe (LThere l') g
lookupBumpVar Zero p req rs cl l le = lookupBumpAt p req rs cl l le

-- | 'lookupBumpVar' at depth 0.
lookupBumpAt ::
    foreach (p :: Nat) (req :: Role) (rs :: List Role) ->
    CtxLen g rsFin ->
    LookupEntry g p en ->
    RolesLe (bumpAt p req rs) rsFin ->
    ExRoleGe rsFin p req
lookupBumpAt p req rs cl l le = case rs of
    [] -> case le of
        ListLENil -> case cl of
            CLNil -> case l of {}
    r : rs' -> case p of
        Zero -> case le of
            ListLECons (MkRoleLe g) _ -> case cl of
                CLCons _ -> case l of
                    EHere -> ExRoleGe LHere (roleGeTrans g (maxRoleGeR r req))
        Succ p' -> case le of
            ListLECons _ le' -> case cl of
                CLCons cl' -> case l of
                    EThere l' -> case lookupBumpAt p' req rs' cl' l' le' of
                        ExRoleGe lr g -> ExRoleGe (LThere lr) g

-- | 'relCtx' keeps context length.
ctxLenRel :: CtxLen g rs -> CtxLen (relCtx g) rs
ctxLenRel CLNil = CLNil
ctxLenRel (CLCons cl) = CLCons (ctxLenRel cl)

-- | Soundness of 'bumpTy' at a fixed point.
bumpTyOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKind sig g t k ->
    RolesLe (bumpTy rt d t req rs) rsFin ->
    RoleTy rt (prependNom d rsFin) t req
bumpTyOk _ _ _ RPhant _ _ _ _ _ = RTPhant
bumpTyOk rt d t RRep rs sh cl hk le = bumpTyActOk rt d t RRep rs sh cl hk le
bumpTyOk rt d t RNom rs sh cl hk le = bumpTyActOk rt d t RNom rs sh cl hk le

-- | Soundness of 'bumpKind' at a fixed point.
bumpKindOk ::
    foreach (rt :: RoleTable) (d :: Nat) (k :: Kind) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    WfKind sig g k ->
    RolesLe (bumpKind rt d k rs) rsFin ->
    RoleKind rt (prependNom d rsFin) k
bumpKindOk _ _ KType _ _ _ WfKType _ = RKType
bumpKindOk _ _ (KTy (TPrim _)) _ _ _ WfKPrimIndex _ = RKTy RTPrim
bumpKindOk rt d (KTy a) rs sh cl (WfKTy ha) le =
    RKTy (bumpTyOk rt d a RNom rs sh cl ha le)
bumpKindOk rt d (KFun m k1 k2) rs sh cl (WfKFun km wk1 wk2 _) le =
    let rs1 = bumpKind rt d k1 rs
        rs2 = bumpKind rt (Succ d) k2 rs1
        le2 = rolesLeTrans (bumpTyMono rt d m RNom rs2) le
        le1 = rolesLeTrans (bumpKindMono rt (Succ d) k2 rs1) le2
     in RKFun
            (bumpTyOk rt d m RNom rs2 sh cl km le)
            (bumpKindOk rt d k1 rs sh cl wk1 le1)
            (bumpKindOk rt (Succ d) k2 rs1 sh (CLCons cl) wk2 le2)
bumpKindOk rt d (KCoFun t1 t2 k) rs sh cl (WfKCoFun h1 h2 wk _) le =
    let rs1 = bumpTy rt d t1 RNom rs
        rs2 = bumpTy rt d t2 RNom rs1
        le2 = rolesLeTrans (bumpKindMono rt (Succ d) k rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d t2 RNom rs1) le2
     in RKCoFun
            (bumpTyOk rt d t1 RNom rs sh cl h1 le1)
            (bumpTyOk rt d t2 RNom rs1 sh cl h2 le2)
            (bumpKindOk rt (Succ d) k rs2 sh (CLCons cl) wk le)

-- | A prefix of 'RoleArgs' tracking the remaining declared roles @drsRest@.
type RoleArgsTo :: RoleTable -> List Role -> List Ty -> List Role -> List Role -> Role -> Type
data RoleArgsTo rt rs us drs drsRest req where
    RATNil :: RoleArgsTo rt rs [] drs drs req
    RATCons ::
        RoleTy rt rs u (composeRole req r) ->
        RoleArgsTo rt rs us drs drsRest req ->
        RoleArgsTo rt rs (u : us) (r : drs) drsRest req

-- | Snoc one checked argument onto a prefix 'RoleArgsTo'.
roleArgsToSnoc ::
    RoleArgsTo rt rs us drs (r : drsRest) req ->
    RoleTy rt rs u (composeRole req r) ->
    RoleArgsTo rt rs (appendTys us [u]) drs drsRest req
roleArgsToSnoc RATNil ru = RATCons ru RATNil
roleArgsToSnoc (RATCons r0 rest) ru = RATCons r0 (roleArgsToSnoc rest ru)

-- | Forget the remaining declared roles of 'RoleArgsTo'.
roleArgsFromTo :: RoleArgsTo rt rs us drs drsRest req -> RoleArgs rt rs us drs req
roleArgsFromTo RATNil = RANil
roleArgsFromTo (RATCons r rest) = RACons r (roleArgsFromTo rest)

-- | Result of checking a curried spine at a fixed point.
type BumpAppRes :: RoleTable -> List Role -> Ty -> Role -> Maybe (List Role) -> Type
data BumpAppRes rt rsFin t req mdrs where
    BARPlain :: RoleTy rt rsFin t req -> BumpAppRes rt rsFin t req Nothing
    BAROver :: RoleTy rt rsFin t req -> BumpAppRes rt rsFin t req (Just [])
    BARCon ::
        Is2 dc us ->
        Lookup rt dc drs ->
        RoleArgsTo rt rsFin us drs drsRest req ->
        t :~: tConApp dc us ->
        BumpAppRes rt rsFin t req (Just drsRest)

-- | Extract 'RoleTy' from a 'BumpAppRes'.
barToRoleTy :: BumpAppRes rt rsFin t req mdrs -> RoleTy rt rsFin t req
barToRoleTy (BARPlain r) = r
barToRoleTy (BAROver r) = r
barToRoleTy (BARCon _ l rat Refl) = RTDApp l (roleArgsFromTo rat)

-- | Extract the remaining declared-role tag of a 'BumpSpineRes'.
bumpSpineTag :: BumpSpineRes -> Maybe (List Role)
bumpSpineTag (MkBumpSpine mdrs _) = mdrs

-- | Check one spine step at a fixed point.
bumpAppStepOk ::
    foreach (rt :: RoleTable) (d :: Nat) (f :: Ty) (a :: Ty) (req :: Role) (rs :: List Role) (res :: BumpSpineRes) ->
    bumpApp rt d f req rs :~: res ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKind sig g f kf ->
    HasKind sig g a ka ->
    RolesLe (bumpSpineRoles (bumpAppStep rt d a req res)) rsFin ->
    BumpAppRes rt (prependNom d rsFin) (TApp f a) req (bumpSpineTag (bumpAppStep rt d a req res))
bumpAppStepOk rt d f a req rs (MkBumpSpine (Just (r : _)) rs1) eq sh cl hf ha le =
    let leF = rolesLeTrans (bumpTyMono rt d a (composeRole req r) rs1) le
        ra = bumpTyOk rt d a (composeRole req r) rs1 sh cl ha le
     in case eq of
            Refl -> case bumpAppOk rt d f req rs sh cl hf leF of
                BARCon (Is2 dc us) l rat Refl -> case applyTyArgsAppend (TCon dc) us [a] of
                    Refl -> BARCon (Is2 dc (appendTys us [a])) l (roleArgsToSnoc rat ra) Refl
bumpAppStepOk rt d f a req rs (MkBumpSpine (Just []) rs1) eq sh cl hf ha le =
    let leF = rolesLeTrans (bumpTyMono rt d a (composeRole req RNom) rs1) le
        ra = bumpTyOk rt d a (composeRole req RNom) rs1 sh cl ha le
     in case eq of
            Refl -> BAROver (RTApp (barToRoleTy (bumpAppOk rt d f req rs sh cl hf leF)) ra)
bumpAppStepOk rt d f a req rs (MkBumpSpine Nothing rs1) eq sh cl hf ha le =
    let leF = rolesLeTrans (bumpTyMono rt d a (composeRole req RNom) rs1) le
        ra = bumpTyOk rt d a (composeRole req RNom) rs1 sh cl ha le
     in case eq of
            Refl -> case bumpAppOk rt d f req rs sh cl hf leF of
                BARPlain rf -> BARPlain (RTApp rf ra)

-- | Soundness of 'bumpApp' at a fixed point.
bumpAppOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKind sig g t k ->
    RolesLe (bumpSpineRoles (bumpApp rt d t req rs)) rsFin ->
    BumpAppRes rt (prependNom d rsFin) t req (bumpSpineTag (bumpApp rt d t req rs))
bumpAppOk _ d (TVar x) req rs _ cl hk le = case hk of
    KVarT l -> case lookupBumpVar d x req rs cl l le of
        ExRoleGe lr g -> BARPlain (RTVar lr g)
    KVarTR l -> case lookupBumpVar d x req rs cl l le of
        ExRoleGe lr g -> BARPlain (RTVar lr g)
    KVarR l -> case lookupBumpVar d x req rs cl l le of
        ExRoleGe lr g -> BARPlain (RTVar lr g)
    KVarO l -> case lookupBumpVar d x req rs cl l le of
        ExRoleGe lr g -> BARPlain (RTVar lr g)
bumpAppOk rt d (TArr _ m mp a (TSolo b)) req rs sh cl (KArrSolo km kmp ha hb) le =
    let rs1 = bumpTy rt d a req rs
        rs2 = bumpTy rt d (TSolo b) req rs1
        rs3 = bumpTy rt d m RNom rs2
        le3 = rolesLeTrans (bumpTyMono rt d mp RNom rs3) le
        le2 = rolesLeTrans (bumpTyMono rt d m RNom rs2) le3
        le1 = rolesLeTrans (bumpTyMono rt d (TSolo b) req rs1) le2
     in BARPlain
            ( RTArr
                (bumpTyOk rt d m RNom rs2 sh cl km le3)
                (bumpTyOk rt d mp RNom rs3 sh cl kmp le)
                (bumpTyOk rt d a req rs sh cl ha le1)
                (bumpTyOk rt d (TSolo b) req rs1 sh cl (KSolo hb) le2)
            )
bumpAppOk rt d (TArr _ m mp a (TPrim p)) req rs sh cl (KArrPrim km kmp ha) le =
    let rs1 = bumpTy rt d a req rs
        rs2 = bumpTy rt d (TPrim p) req rs1
        rs3 = bumpTy rt d m RNom rs2
        le3 = rolesLeTrans (bumpTyMono rt d mp RNom rs3) le
        le2 = rolesLeTrans (bumpTyMono rt d m RNom rs2) le3
        le1 = rolesLeTrans (bumpTyMono rt d (TPrim p) req rs1) le2
     in BARPlain (RTArr (bumpTyOk rt d m RNom rs2 sh cl km le3) (bumpTyOk rt d mp RNom rs3 sh cl kmp le) (bumpTyOk rt d a req rs sh cl ha le1) RTPrim)
bumpAppOk rt d (TArr _ m mp a b) req rs sh cl (KArr km kmp ha hb) le =
    let rs1 = bumpTy rt d a req rs
        rs2 = bumpTy rt d b req rs1
        rs3 = bumpTy rt d m RNom rs2
        le3 = rolesLeTrans (bumpTyMono rt d mp RNom rs3) le
        le2 = rolesLeTrans (bumpTyMono rt d m RNom rs2) le3
        le1 = rolesLeTrans (bumpTyMono rt d b req rs1) le2
     in BARPlain
            ( RTArr
                (bumpTyOk rt d m RNom rs2 sh cl km le3)
                (bumpTyOk rt d mp RNom rs3 sh cl kmp le)
                (bumpTyOk rt d a req rs sh cl ha le1)
                (bumpTyOk rt d b req rs1 sh cl hb le2)
            )
bumpAppOk rt d (TAll _ m k b) req rs sh cl (KAll km wk hb) le =
    let rs1 = bumpKind rt d k rs
        rs2 = bumpTy rt (Succ d) b req rs1
        le2 = rolesLeTrans (bumpTyMono rt d m RNom rs2) le
        le1 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) le2
     in BARPlain
            ( RTAll
                (bumpTyOk rt d m RNom rs2 sh cl km le)
                (bumpKindOk rt d k rs sh cl wk le1)
                (bumpTyOk rt (Succ d) b req rs1 sh (CLCons cl) hb le2)
            )
bumpAppOk rt d (TExists _ k b) req rs sh cl (KExists wk hb) le =
    let rs1 = bumpKind rt d k rs
        le1 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) le
     in BARPlain
            ( RTExists
                (bumpKindOk rt d k rs sh cl wk le1)
                (bumpTyOk rt (Succ d) b req rs1 sh (CLCons cl) hb le)
            )
bumpAppOk rt d (TPi _ _ mp a b) req rs sh cl (KPi _ kmp ha hb) le =
    let rs1 = bumpTy rt d a RNom rs
        rs2 = bumpTy rt (Succ d) b req rs1
        le2 = rolesLeTrans (bumpTyMono rt d mp RNom rs2) le
        le1 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) le2
     in BARPlain
            ( RTPi
                (bumpTyOk rt d mp RNom rs2 sh cl kmp le)
                (bumpTyOk rt d a RNom rs sh cl ha le1)
                (bumpTyOk rt (Succ d) b req rs1 sh (CLCons cl) hb le2)
            )
bumpAppOk rt d (TCoArr t1 t2 b) req rs sh cl (KCoArr h1 h2 hb) le =
    let rs1 = bumpTy rt d t1 RNom rs
        rs2 = bumpTy rt d t2 RNom rs1
        le2 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d t2 RNom rs1) le2
     in BARPlain
            ( RTCoArr
                (bumpTyOk rt d t1 RNom rs sh cl h1 le1)
                (bumpTyOk rt d t2 RNom rs1 sh cl h2 le2)
                (bumpTyOk rt (Succ d) b req rs2 sh (CLCons cl) hb le)
            )
bumpAppOk rt d (TCoArrR t1 t2 b) req rs sh cl (KCoArrR h1 h2 hb) le =
    let rs1 = bumpTy rt d t1 req rs
        rs2 = bumpTy rt d t2 req rs1
        le2 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d t2 req rs1) le2
     in BARPlain
            ( RTCoArrR
                (bumpTyOk rt d t1 req rs sh cl h1 le1)
                (bumpTyOk rt d t2 req rs1 sh cl h2 le2)
                (bumpTyOk rt (Succ d) b req rs2 sh (CLCons cl) hb le)
            )
bumpAppOk _ _ TMatchability _ _ _ _ KMatchability _ = BARPlain RTMatchability
bumpAppOk _ _ TMultiplicity _ _ _ _ KMultiplicity _ = BARPlain RTMultiplicity
bumpAppOk _ _ TMultOne _ _ _ _ KMultOne _ = BARPlain RTMultOne
bumpAppOk _ _ TMultMany _ _ _ _ KMultMany _ = BARPlain RTMultMany
bumpAppOk rt d (TMultMul p q) _ rs sh cl (KMultMul hp hq) le =
    let rs1 = bumpTy rt d p RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d q RNom rs1) le
     in BARPlain (RTMultMul (bumpTyOk rt d p RNom rs sh cl hp le1) (bumpTyOk rt d q RNom rs1 sh cl hq le))
bumpAppOk _ _ TSize _ _ _ _ KSize _ = BARPlain RTSize
bumpAppOk _ _ TExtSize _ _ _ _ KExtSize _ = BARPlain RTExtSize
bumpAppOk _ _ TSize0 _ _ _ _ KSize0 _ = BARPlain RTSize0
bumpAppOk rt d (TSizeUp i) _ rs sh cl (KSizeUp hi) le =
    BARPlain (RTSizeUp (bumpTyOk rt d i RNom rs sh cl hi le))
bumpAppOk rt d (TSizeMax i j) _ rs sh cl (KSizeMax hi hj) le =
    let rs1 = bumpTy rt d i RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d j RNom rs1) le
     in BARPlain (RTSizeMax (bumpTyOk rt d i RNom rs sh cl hi le1) (bumpTyOk rt d j RNom rs1 sh cl hj le))
bumpAppOk rt d (TSizeFin i) _ rs sh cl (KSizeFin hi) le =
    BARPlain (RTSizeFin (bumpTyOk rt d i RNom rs sh cl hi le))
bumpAppOk _ _ TSizeInfty _ _ _ _ KSizeInfty _ = BARPlain RTSizeInfty
bumpAppOk rt d (TSizeLt _ i j) _ rs sh cl (KSizeLt hi hj) le =
    let rs1 = bumpTy rt d i RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d j RNom rs1) le
     in BARPlain (RTSizeLt (bumpTyOk rt d i RNom rs sh cl hi le1) (bumpTyOk rt d j RNom rs1 sh cl hj le))
bumpAppOk rt d (TSizeLe _ i j) _ rs sh cl (KSizeLe hi hj) le =
    let rs1 = bumpTy rt d i RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d j RNom rs1) le
     in BARPlain (RTSizeLe (bumpTyOk rt d i RNom rs sh cl hi le1) (bumpTyOk rt d j RNom rs1 sh cl hj le))
bumpAppOk rt d (TSizeSub a b) _ rs sh cl (KSizeSub ha hb) le =
    let rs1 = bumpTy rt d a RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d b RNom rs1) le
     in BARPlain (RTSizeSub (bumpTyOk rt d a RNom rs sh cl ha le1) (bumpTyOk rt d b RNom rs1 sh cl hb le))
bumpAppOk rt d (TDelayed _ i f) _ rs sh cl (KDelayed hi hf) le =
    let rs1 = bumpTy rt d i RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d f RNom rs1) le
     in BARPlain (RTDelayed (bumpTyOk rt d i RNom rs sh cl hi le1) (bumpTyOk rt d f RNom rs1 sh cl hf le))
bumpAppOk rt d (TSizeArr p b) req rs sh cl (KSizeArr hp hb) le =
    let rs1 = bumpTy rt d p RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d b req rs1) le
     in BARPlain (RTSizeArr (bumpTyOk rt d p RNom rs sh cl hp le1) (bumpTyOk rt d b req rs1 sh cl hb le))
bumpAppOk rt d (TSolo a) req rs sh cl (KSolo ka) le =
    BARPlain (RTSolo (bumpTyOk rt d a req rs sh cl ka le))
bumpAppOk _ _ (TPrim _) _ _ _ _ KPrim _ = BARPlain RTPrim
bumpAppOk rt _ (TCon dc) _ _ sh _ (KCon ld) _ = case shapeLookupAny sh ld of
    ShapeLookup lr _ -> case rolesOfLookup rt lr of
        Refl -> BARCon (Is2 dc []) lr RATNil Refl
bumpAppOk rt d (TApp f a) req rs sh cl (KApp hf ha _) le =
    bumpAppStepOk rt d f a req rs (bumpApp rt d f req rs) Refl sh cl hf ha le
bumpAppOk rt d (TCApp f _) req rs sh cl (KCApp hf _ _) le =
    BARPlain (RTCApp (bumpTyOk rt d f req rs sh cl hf le))
bumpAppOk rt d (TCast t _) req rs sh cl (KCast _ ht _) le =
    BARPlain (RTCast (bumpTyOk rt d t req rs sh cl ht le))
bumpAppOk rt d (TFam _ args) _ rs sh cl (KFamily _ ka) le = BARPlain (RTFamily (bumpKArgsTysOk rt d args RNom rs sh cl ka le))
bumpAppOk rt d (TPro _ _ ts fs) _ rs sh cl (KPro _ kts _ _ kfields) le =
    let rs1 = bumpTys rt d ts RNom rs
        le1 = rolesLeTrans (bumpTysMono rt d fs RNom rs1) le
     in BARPlain
            ( RTPro
                (bumpKArgsTysOk rt d ts RNom rs sh cl kts le1)
                (bumpTysOk rt d fs RNom rs1 sh cl kfields le)
            )
bumpAppOk rt d (THidden e) _ rs sh cl (KHidden _ he) le = BARPlain (RTHidden (bumpExprOk rt d e rs sh (ctxLenRel cl) he le))
bumpAppOk rt d (TTm e) _ rs sh cl (KTm he _) le =
    BARPlain (RTTm (bumpExprOk rt d e rs sh (ctxLenRel cl) he le))

-- | Soundness of 'bumpTyAct' at a fixed point.
bumpTyActOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKind sig g t k ->
    RolesLe (bumpTyAct rt d t req rs) rsFin ->
    RoleTy rt (prependNom d rsFin) t req
bumpTyActOk rt d t req rs sh cl hk le = barToRoleTy (bumpAppOk rt d t req rs sh cl hk le)

-- | Soundness of 'bumpTys' on 'KArgs' at a fixed point.
bumpKArgsTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    KArgs sig g us ks env ->
    RolesLe (bumpTys rt d us req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) us req
bumpKArgsTysOk _ _ [] _ _ _ _ KArgsNil _ = RTysNil
bumpKArgsTysOk rt d (u : us) req rs sh cl (KArgsCons hu hus) le =
    let rs1 = bumpTy rt d u req rs
        le1 = rolesLeTrans (bumpTysMono rt d us req rs1) le
     in RTysCons
            (bumpTyOk rt d u req rs sh cl hu le1)
            (bumpKArgsTysOk rt d us req rs1 sh cl hus le)

-- | Soundness of 'bumpTys' at a fixed point.
bumpTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    KFields sig g us fs env ->
    RolesLe (bumpTys rt d us req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) us req
bumpTysOk _ _ [] _ _ _ _ KFieldsNil _ = RTysNil
bumpTysOk rt d (u : us) req rs sh cl (KFieldsCons hu hus) le =
    let rs1 = bumpTy rt d u req rs
        le1 = rolesLeTrans (bumpTysMono rt d us req rs1) le
     in RTysCons
            (bumpTyOk rt d u req rs sh cl hu le1)
            (bumpTysOk rt d us req rs1 sh cl hus le)

-- | Soundness of 'bumpExpr' at a fixed point.
bumpExprOk ::
    foreach (rt :: RoleTable) (d :: Nat) (e :: Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasType sig g e a ->
    RolesLe (bumpExpr rt d e rs) rsFin ->
    RoleExpr rt (prependNom d rsFin) e
bumpExprOk _ _ (EMatch _) _ _ _ TyMatch _ = REMatch
bumpExprOk _ _ EMultOne _ _ _ TyMultOne _ = REMultOne
bumpExprOk _ _ EMultMany _ _ _ TyMultMany _ = REMultMany
bumpExprOk rt d (EMultMul p q) rs sh cl (TyMultMul dp dq) le =
    REMultMul
        (bumpExprOk rt d p rs sh cl dp (rolesLeTrans (bumpExprMono rt d q (bumpExpr rt d p rs)) le))
        (bumpExprOk rt d q (bumpExpr rt d p rs) sh cl dq le)
bumpExprOk _ _ ESize0 _ _ _ TySize0 _ = RESize0
bumpExprOk rt d (ESizeUp i) rs sh cl (TySizeUp di) le = RESizeUp (bumpExprOk rt d i rs sh cl di le)
bumpExprOk rt d (ESizeMax i j) rs sh cl (TySizeMax di dj) le =
    RESizeMax
        (bumpExprOk rt d i rs sh cl di (rolesLeTrans (bumpExprMono rt d j (bumpExpr rt d i rs)) le))
        (bumpExprOk rt d j (bumpExpr rt d i rs) sh cl dj le)
bumpExprOk rt d (ESizeFin i) rs sh cl (TySizeFin di) le = RESizeFin (bumpExprOk rt d i rs sh cl di le)
bumpExprOk _ _ ESizeInfty _ _ _ TySizeInfty _ = RESizeInfty
bumpExprOk _ d (EVar x) rs _ cl he le = case he of
    TyVar l -> case lookupBumpVar d x RNom rs cl l le of
        ExRoleGe lr g -> REVar lr g
    TyVarR l -> case lookupBumpVar d x RNom rs cl l le of
        ExRoleGe lr g -> REVar lr g
    TyVarTR l -> case lookupBumpVar d x RNom rs cl l le of
        ExRoleGe lr g -> REVar lr g
bumpExprOk rt d (ELam _ _ _ b) rs sh cl (TyLam _ _ hb _) le =
    RELam (bumpExprOk rt (Succ d) b rs sh (CLCons cl) hb le)
bumpExprOk rt d (ELamR _ vis _ _ b) rs sh cl (TyLamR _ _ _ hb) le =
    RELamR (bumpExprOk rt (Succ d) b rs sh (CLCons cl) hb le)
bumpExprOk rt d (ESolo e) rs sh cl (TySolo _ de) le =
    RESolo (bumpExprOk rt d e rs sh cl de le)
bumpExprOk rt d (ECaseSolo e arm) rs sh cl (TyCaseSolo _ de da _) le =
    let rs1 = bumpExpr rt d e rs
        le1 = rolesLeTrans (bumpExprMono rt d arm rs1) le
     in RECaseSolo (bumpExprOk rt d e rs sh cl de le1) (bumpExprOk rt d arm rs1 sh cl da le)
bumpExprOk rt d (EIntAdd _ a b) rs sh cl (TyIntAdd da db) le =
    let rs1 = bumpExpr rt d a rs
        le1 = rolesLeTrans (bumpExprMono rt d b rs1) le
     in REIntAdd (bumpExprOk rt d a rs sh cl da le1) (bumpExprOk rt d b rs1 sh cl db le)
bumpExprOk rt d (EApp f a) rs sh cl he le =
    let rs1 = bumpExpr rt d f rs
        le1 = rolesLeTrans (bumpExprMono rt d a rs1) le
     in case he of
            TyApp hf ha ->
                REApp
                    (bumpExprOk rt d f rs sh cl hf le1)
                    (bumpExprOk rt d a rs1 sh cl ha le)
            TyAppR hf ha ->
                REApp
                    (bumpExprOk rt d f rs sh cl hf le1)
                    (bumpExprOk rt d a rs1 sh cl ha le)
bumpExprOk rt d (ETLam _ _ b) rs sh cl (TyTLam _ _ hb) le =
    RETLam (bumpExprOk rt (Succ d) b rs sh (CLCons cl) hb le)
bumpExprOk rt d (ETApp e t) rs sh cl (TyTApp he ht) le =
    let rs1 = bumpExpr rt d e rs
        le1 = rolesLeTrans (bumpTyMono rt d t RNom rs1) le
     in RETApp
            (bumpExprOk rt d e rs sh cl he le1)
            (bumpTyOk rt d t RNom rs1 sh cl ht le)
bumpExprOk rt d (ECoLam _ _ b) rs sh cl (TyCoLam _ _ _ hb) le =
    RECoLam (bumpExprOk rt (Succ d) b rs sh (CLCons cl) hb le)
bumpExprOk rt d (ECoLamR _ _ b) rs sh cl (TyCoLamR _ _ _ hb) le =
    RECoLamR (bumpExprOk rt (Succ d) b rs sh (CLCons cl) hb le)
bumpExprOk rt d (ECoApp f _) rs sh cl (TyCoApp hf _) le =
    RECoApp (bumpExprOk rt d f rs sh cl hf le)
bumpExprOk rt d (ECoAppR f _) rs sh cl (TyCoAppR hf _) le =
    RECoAppR (bumpExprOk rt d f rs sh cl hf le)
bumpExprOk rt d (ECast e _) rs sh cl (TyCastSolo he _ _) le =
    RECast (bumpExprOk rt d e rs sh cl he le)
bumpExprOk rt d (ECastR e _) rs sh cl (TyCastRSolo he _ _) le =
    RECastR (bumpExprOk rt d e rs sh cl he le)
bumpExprOk rt d (ECast e _) rs sh cl (TyCastPrim he _) le =
    RECast (bumpExprOk rt d e rs sh cl he le)
bumpExprOk rt d (ECast e _) rs sh cl (TyCast he _ _) le =
    RECast (bumpExprOk rt d e rs sh cl he le)
bumpExprOk rt d (ECastR e _) rs sh cl (TyCastRPrim he _) le =
    RECastR (bumpExprOk rt d e rs sh cl he le)
bumpExprOk rt d (ECastR e _) rs sh cl (TyCastR he _ _) le =
    RECastR (bumpExprOk rt d e rs sh cl he le)
bumpExprOk rt d (ESubMult e _) rs sh cl (TySubMult he _) le =
    RESubMult (bumpExprOk rt d e rs sh cl he le)
bumpExprOk rt d (EPack _ w e) rs sh cl (TyPack _ hw he) le =
    let rs1 = bumpTy rt d w RNom rs
        le1 = rolesLeTrans (bumpExprMono rt d e rs1) le
     in REPack
            (bumpTyOk rt d w RNom rs sh cl hw le1)
            (bumpExprOk rt d e rs1 sh cl he le)
bumpExprOk rt d (EUnpack _ _ p _ b) rs sh cl (TyUnpack _ _ _ dp db) le =
    let rs1 = bumpExpr rt d p rs
        le1 = rolesLeTrans (bumpExprMono rt (Succ (Succ d)) b rs1) le
     in REUnpack (bumpExprOk rt d p rs sh cl dp le1) (bumpExprOk rt (Succ (Succ d)) b rs1 sh (CLCons (CLCons cl)) db le)
bumpExprOk rt d (EPrivateField _ _ cur) rs sh cl (TyPrivateField _ _ _ dq _) le = REPrivateField (bumpExprOk rt d cur rs sh cl dq le)
bumpExprOk rt d (EObservedField _ cur _) rs sh cl (TyObservedField _ dq _ _) le = REObservedField (bumpExprOk rt d cur rs sh cl dq le)
bumpExprOk rt d (EObservedCase _ p q _ arms) rs sh cl (TyObservedCase _ _ _ dp dq _ _ _ _ da) le =
    let rs1 = bumpExpr rt d p rs
        rs2 = bumpExpr rt d q rs1
        le2 = rolesLeTrans (bumpExprsMono rt (Succ (Succ d)) arms rs2) le
        le1 = rolesLeTrans (bumpExprMono rt d q rs1) le2
     in REObservedCase (bumpExprOk rt d p rs sh cl dp le1) (bumpExprOk rt d q rs1 sh cl dq le2) (bumpAltsOk rt (Succ (Succ d)) arms rs2 sh (CLCons (CLCons cl)) da le)
bumpExprOk rt d (EUnpackNested _ p _ arms) rs sh cl (TyUnpackNested _ _ _ dp _ _ _ da) le =
    let rs1 = bumpExpr rt d p rs
        le1 = rolesLeTrans (bumpExprsMono rt (Succ (Succ d)) arms rs1) le
     in REUnpackNested (bumpExprOk rt d p rs sh cl dp le1) (bumpAltsOk rt (Succ (Succ d)) arms rs1 sh (CLCons (CLCons cl)) da le)
bumpExprOk rt d (EUnpackCase _ p _ arms) rs sh cl (TyUnpackCase _ _ _ dp _ _ _ da) le =
    let rs1 = bumpExpr rt d p rs
        le1 = rolesLeTrans (bumpExprsMono rt (Succ d) arms rs1) le
     in REUnpackCase (bumpExprOk rt d p rs sh cl dp le1) (bumpAltsOk rt (Succ d) arms rs1 sh (CLCons cl) da le)
bumpExprOk rt d (EUnpackPack _ _ w e body) rs sh cl (TyUnpackPack _ _ (TyPack _ hw he) hb) le =
    let rs1 = bumpTy rt d w RNom rs
        rs2 = bumpExpr rt d e rs1
        le2 = rolesLeTrans (bumpExprMono rt (Succ (Succ d)) body rs2) le
        le1 = rolesLeTrans (bumpExprMono rt d e rs1) le2
     in REUnpackPack
            (bumpTyOk rt d w RNom rs sh cl hw le1)
            (bumpExprOk rt d e rs1 sh cl he le2)
            (bumpExprOk rt (Succ (Succ d)) body rs2 sh (CLCons (CLCons cl)) hb le)
bumpExprOk rt d (ECon _ _ _ _ xs _ es) rs sh cl (TyCon _ _ _ slOk) le =
    let rs1 = bumpTys rt d xs RNom rs
        le1 = rolesLeTrans (bumpExprsMono rt d es rs1) le
     in RECon
            (bumpSlotsOkXs rt d xs rs sh cl slOk le1)
            (bumpSlotsOkEs rt d es rs1 sh cl slOk le)
bumpExprOk rt d (ECaseMatch e _ m u) rs sh cl (TyCaseMatch he _ hm hu) le =
    let rs1 = bumpExpr rt d e rs
        rs2 = bumpExpr rt d m rs1
        le2 = rolesLeTrans (bumpExprMono rt d u rs2) le
        le1 = rolesLeTrans (bumpExprMono rt d m rs1) le2
     in RECaseMatch (bumpExprOk rt d e rs sh cl he le1) (bumpExprOk rt d m rs1 sh cl hm le2) (bumpExprOk rt d u rs2 sh cl hu le)
bumpExprOk rt d (ECaseLit e _ _ alts def) rs sh cl (TyCaseLit he _ _ ds hf) le =
    let rs1 = bumpExpr rt d e rs
        rs2 = bumpExprs rt (Succ d) alts rs1
        le2 = rolesLeTrans (bumpExprMono rt (Succ d) def rs2) le
        le1 = rolesLeTrans (bumpExprsMono rt (Succ d) alts rs1) le2
     in RECaseLit (bumpExprOk rt d e rs sh cl he le1) (bumpLitBranches rt (Succ d) alts rs1 sh (CLCons cl) ds le2) (bumpExprOk rt (Succ d) def rs2 sh (CLCons cl) hf le)
bumpExprOk rt d (ECase _ e _ alts) rs sh cl (TyCase _ he _ _ _ altsOk) le =
    let rs1 = bumpExpr rt d e rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in RECase
            (bumpExprOk rt d e rs sh cl he le1)
            (bumpAltsOk rt d alts rs1 sh cl altsOk le)
bumpExprOk rt d (ECaseR _ _ e _ _ alts) rs sh cl (TyCaseR _ he _ _ _ _ _ altsROk) le =
    let rs1 = bumpExpr rt d e rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in RECaseR
            (bumpExprOk rt d e rs sh cl he le1)
            (bumpAltsROk rt d alts rs1 sh cl altsROk le)
bumpExprOk rt d (ELet _ _ a b) rs sh cl (TyLet _ _ ha hb _ _) le =
    let rs1 = bumpExpr rt d a rs
        le1 = rolesLeTrans (bumpExprMono rt (Succ d) b rs1) le
     in RELet
            (bumpExprOk rt d a rs sh cl ha le1)
            (bumpExprOk rt (Succ d) b rs1 sh (CLCons cl) hb le)
bumpExprOk rt d (EFix _ e) rs sh cl (TyFix _ he) le =
    REFix (bumpExprOk rt (Succ d) e rs sh (CLCons cl) he le)
bumpExprOk _ _ (ETy _) _ _ _ he _ = case he of {}
bumpExprOk _ _ (ELit _) _ _ _ TyLit _ = RELit
bumpExprOk _ _ (EAbsurd _ _) _ _ _ (TyAbsurd _ _ _) _ = REAbsurd
bumpExprOk rt d (ESizeOrdLam _ b) rs sh cl (TySizeOrdLam _ _ _ _ hb) le =
    RESizeOrdLam (bumpExprOk rt (Succ d) b rs sh (CLCons cl) hb le)
bumpExprOk rt d (ESizeSubLam _ _ b) rs sh cl (TySizeSubLam _ _ _ _ hb) le =
    RESizeSubLam (bumpExprOk rt (Succ d) b rs sh (CLCons cl) hb le)
bumpExprOk rt d (ESizeOrdApp f _) rs sh cl (TySizeOrdApp hf _) le =
    RESizeOrdApp (bumpExprOk rt d f rs sh cl hf le)
bumpExprOk rt d (ESizeSubApp f _) rs sh cl (TySizeSubApp hf _) le =
    RESizeSubApp (bumpExprOk rt d f rs sh cl hf le)
bumpExprOk rt d (EDelay _ _ _ g) rs sh cl (TyDelay _ _ hg) le =
    REDelay (bumpExprOk rt d g rs sh cl hg le)
bumpExprOk rt d (EForce j _ e) rs sh cl (TyForce he hj _) le =
    let rs1 = bumpExpr rt d e rs
        le1 = rolesLeTrans (bumpTyMono rt d j RNom rs1) le
     in REForce (bumpTyOk rt d j RNom rs1 sh cl hj le) (bumpExprOk rt d e rs sh cl he le1)
bumpExprOk rt d (ECoerceSize e _) rs sh cl (TyCoerceSize he _) le =
    RECoerceSize (bumpExprOk rt d e rs sh cl he le)

-- | Soundness of 'bumpTys' on existential arguments from 'SlotsOk'.
bumpSlotsOkXs ::
    foreach (rt :: RoleTable) (d :: Nat) (xs :: List Ty) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    SlotsOk sig g slots xs kos es env ->
    RolesLe (bumpTys rt d xs RNom rs) rsFin ->
    RoleTys rt (prependNom d rsFin) xs RNom
bumpSlotsOkXs _ _ [] _ _ _ SlotsNil _ = RTysNil
bumpSlotsOkXs rt d (x : xs) rs sh cl (SlotsEx hx rest) le =
    let rs1 = bumpTy rt d x RNom rs
        le1 = rolesLeTrans (bumpTysMono rt d xs RNom rs1) le
     in RTysCons
            (bumpTyOk rt d x RNom rs sh cl hx le1)
            (bumpSlotsOkXs rt d xs rs1 sh cl rest le)
bumpSlotsOkXs rt d xs rs sh cl (SlotsEq _ rest) le = bumpSlotsOkXs rt d xs rs sh cl rest le
bumpSlotsOkXs rt d xs rs sh cl (SlotsEqR _ rest) le = bumpSlotsOkXs rt d xs rs sh cl rest le
bumpSlotsOkXs rt d xs rs sh cl (SlotsField _ rest) le = bumpSlotsOkXs rt d xs rs sh cl rest le
bumpSlotsOkXs rt d xs rs sh cl (SlotsPrim _ rest) le = bumpSlotsOkXs rt d xs rs sh cl rest le
bumpSlotsOkXs rt d xs rs sh cl (SlotsSizeOrd _ rest) le = bumpSlotsOkXs rt d xs rs sh cl rest le

-- | Soundness of 'bumpExprs' on field expressions from 'SlotsOk'.
bumpSlotsOkEs ::
    foreach (rt :: RoleTable) (d :: Nat) (es :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    SlotsOk sig g slots xs kos es env ->
    RolesLe (bumpExprs rt d es rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) es
bumpSlotsOkEs _ _ [] _ _ _ SlotsNil _ = REsNil
bumpSlotsOkEs rt d es rs sh cl (SlotsEx _ rest) le = bumpSlotsOkEs rt d es rs sh cl rest le
bumpSlotsOkEs rt d es rs sh cl (SlotsEq _ rest) le = bumpSlotsOkEs rt d es rs sh cl rest le
bumpSlotsOkEs rt d es rs sh cl (SlotsEqR _ rest) le = bumpSlotsOkEs rt d es rs sh cl rest le
bumpSlotsOkEs rt d es rs sh cl (SlotsSizeOrd _ rest) le = bumpSlotsOkEs rt d es rs sh cl rest le
bumpSlotsOkEs rt d (e : es) rs sh cl (SlotsField he rest) le =
    let rs1 = bumpExpr rt d e rs
        le1 = rolesLeTrans (bumpExprsMono rt d es rs1) le
     in REsCons
            (bumpExprOk rt d e rs sh cl he le1)
            (bumpSlotsOkEs rt d es rs1 sh cl rest le)
bumpSlotsOkEs rt d (e : es) rs sh cl (SlotsPrim he rest) le =
    let rs1 = bumpExpr rt d e rs
        le1 = rolesLeTrans (bumpExprsMono rt d es rs1) le
     in REsCons
            (bumpExprOk rt d e rs sh cl he le1)
            (bumpSlotsOkEs rt d es rs1 sh cl rest le)

-- | Soundness of 'bumpExprs' on ordinary match alternatives.
bumpAltsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (alts :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    AltsOk sig g q alts cs ts r ->
    RolesLe (bumpExprs rt d alts rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) alts
bumpAltsOk _ _ [] _ _ _ AltsNil _ = REsNil
bumpAltsOk rt d (alt : alts) rs sh cl (AltsCons _ halt rest) le =
    let rs1 = bumpExpr rt d alt rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in REsCons
            (bumpExprOk rt d alt rs sh cl halt le1)
            (bumpAltsOk rt d alts rs1 sh cl rest le)

-- | Soundness of 'bumpExprs' on retained match alternatives.
bumpAltsROk ::
    foreach (rt :: RoleTable) (d :: Nat) (alts :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    AltsROk sig g q alts cs ts i dc j r ->
    RolesLe (bumpExprs rt d alts rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) alts
bumpAltsROk _ _ [] _ _ _ AltsRNil _ = REsNil
bumpAltsROk rt d (alt : alts) rs sh cl (AltsRCons _ _ halt rest) le =
    let rs1 = bumpExpr rt d alt rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in REsCons
            (bumpExprOk rt d alt rs sh cl halt le1)
            (bumpAltsROk rt d alts rs1 sh cl rest le)

-- | Soundness of 'bumpKinds' at a fixed point.
bumpKindsOk ::
    foreach (rt :: RoleTable) (ks :: List Kind) (rs :: List Role) (rsRev :: List Role) (rsFin :: List Role) (rsRevFin :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen ps rsRevFin ->
    RoleLen ks rs ->
    RoleLen ks rsFin ->
    WfKinds sig ps ks ->
    RolesLe (bumpKinds rt ks rs rsRev) (revAppendRoles rsFin rsRevFin) ->
    RoleKinds rt rsFin ks rsRevFin
bumpKindsOk _ [] [] _ [] _ _ _ RLNil RLNil WfKindsNil _ = RKNil
bumpKindsOk rt (k : ks) (r : rs) rsRev (rFin : rsFin) rsRevFin sh cl (RLCons rl) (RLCons rlFin) (WfKindsCons wk _ rest) le =
    let rsRev1 = bumpKind rt Zero k rsRev
        leFull = rolesLeTrans (bumpKindsMono rt ks rs (r : rsRev1) (r : rsRev1) rl (rolesLeRefl (r : rsRev1))) le
     in case revAppendRolesSuffixLe rs rsFin (r : rsRev1) (rFin : rsRevFin) rl rlFin leFull of
            ListLECons _ leTail ->
                RKCons
                    (bumpKindOk rt Zero k rsRev sh cl wk leTail)
                    (bumpKindsOk rt ks rs (r : rsRev1) rsFin (rFin : rsRevFin) sh (CLCons cl) rl rlFin rest le)

-- | Soundness of 'bumpSlots' at a fixed point.
bumpSlotsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (slots :: List Slot) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen ps (prependNom d rsFin) ->
    WfSlots sig ps slots ->
    RolesLe (bumpSlots rt d slots rs) rsFin ->
    RoleSlots rt (prependNom d rsFin) slots
bumpSlotsOk _ _ [] _ _ _ WfSlotsNil _ = RSNil
bumpSlotsOk rt d (SEx k : slots) rs sh cl (WfSlotsEx wk _ rest) le =
    let rs1 = bumpKind rt d k rs
        le1 = rolesLeTrans (bumpSlotsMono rt (Succ d) slots rs1) le
     in RSEx
            (bumpKindOk rt d k rs sh cl wk le1)
            (bumpSlotsOk rt (Succ d) slots rs1 sh (CLCons cl) rest le)
bumpSlotsOk rt d (SEq (MkEqn l r) : slots) rs sh cl (WfSlotsEq hl hr _ _ rest) le =
    let rs1 = bumpTy rt d l RNom rs
        rs2 = bumpTy rt d r RNom rs1
        le2 = rolesLeTrans (bumpSlotsMono rt (Succ d) slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d r RNom rs1) le2
     in RSEq
            (bumpTyOk rt d l RNom rs sh cl hl le1)
            (bumpTyOk rt d r RNom rs1 sh cl hr le2)
            (bumpSlotsOk rt (Succ d) slots rs2 sh (CLCons cl) rest le)
bumpSlotsOk rt d (SEqR (MkEqn l r) : slots) rs sh cl (WfSlotsEqR hl hr _ _ rest) le =
    let rs1 = bumpTy rt d l RRep rs
        rs2 = bumpTy rt d r RRep rs1
        le2 = rolesLeTrans (bumpSlotsMono rt d slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d r RRep rs1) le2
     in RSEqR
            (bumpTyOk rt d l RRep rs sh cl hl le1)
            (bumpTyOk rt d r RRep rs1 sh cl hr le2)
            (bumpSlotsOk rt d slots rs2 sh cl rest le)
bumpSlotsOk rt d (SPrimField _ : slots) rs sh cl (WfSlotsPrim wf) le = RSPrim (bumpSlotsOk rt d slots rs sh cl wf le)
bumpSlotsOk rt d (SSizeOrd _ _ l r : slots) rs sh cl (WfSlotsSizeOrd hl hr _ _ rest) le =
    let rs1 = bumpTy rt d l RNom rs
        rs2 = bumpTy rt d r RNom rs1
        le2 = rolesLeTrans (bumpSlotsMono rt d slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d r RNom rs1) le2
     in RSSizeOrd
            (bumpTyOk rt d l RNom rs sh cl hl le1)
            (bumpTyOk rt d r RNom rs1 sh cl hr le2)
            (bumpSlotsOk rt d slots rs2 sh cl rest le)
bumpSlotsOk rt d (SField mp f : slots) rs sh cl (WfSlotsField hmp _ hf _ rest) le =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d f RRep rs1
        le2 = rolesLeTrans (bumpSlotsMono rt (Succ d) slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d f RRep rs1) le2
     in RSField
            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
            (bumpTyOk rt d f RRep rs1 sh cl hf le2)
            (bumpSlotsOk rt (Succ d) slots rs2 sh (CLCons cl) rest le)

-- | Soundness of 'bumpCons' at a fixed point.
bumpConsOk ::
    foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen (paramCtx ks) rsFin ->
    WfCons sig ks cs ->
    RolesLe (bumpCons rt cs rs) rsFin ->
    RoleCons rt rsFin cs
bumpConsOk _ [] _ _ _ WfConsNil _ = RCNil
bumpConsOk rt (MkCon slots : cs) rs sh cl (WfConsCons (WfCon wfs) rest) le =
    let rs1 = bumpSlots rt Zero slots rs
        le1 = rolesLeTrans (bumpConsMono rt cs rs1) le
     in RCCons
            (bumpSlotsOk rt Zero slots rs sh cl wfs le1)
            (bumpConsOk rt cs rs1 sh cl rest le)

-- | Soundness of 'stepDecls' at a fixed point.
stepDeclsOk ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    ShapeDecls sig rt ->
    ShapeDecls ds rts ->
    WfDecls sig ds ->
    RoleTableLe (stepDecls rt ds rts) rts ->
    RolesOk sig rt ds rts
stepDeclsOk _ [] [] _ SDNil WfDeclsNil ListLENil = RolesNil
stepDeclsOk rt (MkDecl ks cs : ds) (rs : rts) sh (SDDecl rl shRest) (WfDeclsCons wks wcs wds) (ListLECons le restLe) =
    let rs1 = bumpKinds rt ks rs []
        resRev = bumpCons rt cs rs1
     in case revRolesInvol resRev of
            Refl ->
                let leRev = revRolesLe le
                    leKinds = rolesLeTrans (bumpConsMono rt cs rs1) leRev
                 in RolesDecl
                        (bumpKindsOk rt ks rs [] rs [] sh CLNil rl rl wks leKinds)
                        (bumpConsOk rt cs rs1 sh (paramCtxLen ks rs rl) wcs leRev)
                        (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkCoDecl ks cs : ds) (rs : rts) sh (SDCoDecl rl shRest) (WfDeclsCoCons wks wcs wds) (ListLECons le restLe) =
    let rs1 = bumpKinds rt ks rs []
        resRev = bumpCons rt cs rs1
     in case revRolesInvol resRev of
            Refl ->
                let leRev = revRolesLe le
                    leKinds = rolesLeTrans (bumpConsMono rt cs rs1) leRev
                 in RolesCoDecl
                        (bumpKindsOk rt ks rs [] rs [] sh CLNil rl rl wks leKinds)
                        (bumpConsOk rt cs rs1 sh (paramCtxLen ks rs rl) wcs leRev)
                        (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkFamilyDecl ks _ _ : ds) (rs : rts) sh (SDFamily _ shRest) (WfDeclsFamily _ _ _ wds) (ListLECons le restLe) =
    case aboveNominal ks rs le of Refl -> RolesFamily (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkNewDecl ks rep : ds) (rs : rts) sh (SDNew rl shRest) (WfDeclsNew (WfNew wks hrep _) wds) (ListLECons le restLe) =
    let rs1 = bumpKinds rt ks rs []
        resRev = bumpTy rt Zero rep RRep rs1
     in case revRolesInvol resRev of
            Refl ->
                let leRev = revRolesLe le
                    leKinds = rolesLeTrans (bumpTyMono rt Zero rep RRep rs1) leRev
                 in RolesNew
                        (bumpKindsOk rt ks rs [] rs [] sh CLNil rl rl wks leKinds)
                        (bumpTyOk rt Zero rep RRep rs1 sh (paramCtxLen ks rs rl) hrep leRev)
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

-- | Infer nominal roles in each typed literal alternative.
bumpLitBranches ::
    foreach (rt :: RoleTable) (d :: Nat) (alts :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    LitBranches sig g ks alts r ->
    RolesLe (bumpExprs rt d alts rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) alts
bumpLitBranches _ _ [] _ _ _ LBNil _ = REsNil
bumpLitBranches rt d (alt : alts) rs sh cl (LBCons halt rest) le =
    let rs1 = bumpExpr rt d alt rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in REsCons
            (bumpExprOk rt d alt rs sh cl halt le1)
            (bumpLitBranches rt d alts rs1 sh cl rest le)
