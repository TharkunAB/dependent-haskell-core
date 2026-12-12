{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | AVW17-style type-shape approximation ('SkelTy'), strictly positive
functor compilation ('OpenSkel', 'PosCode'), and coercion invariance for
Slice 10a-1.

See Note [AVW17 type shapes and newtype height] and
Note [Strictly positive functor codes].
-}
module DHCore.Dep.Logical.Skeleton (
    -- * Type shapes and functor codes
    SkelTy (..),
    OpenSkel (..),
    PosCode (..),
    PosCompileRes (..),
    SlotsCompileRes (..),
    CompiledDecl (..),
    posResBases (..),
    posResCode (..),
    slotsResBases (..),
    slotsResCodes (..),
    declResBases (..),
    declResCodes (..),
    primFromTag (..),
    primFromTagTag (..),

    -- * Basic list and parameter utilities
    lenSig (..),
    keepParam (..),
    keepParamCons (..),
    keepParamList (..),
    maskParamCons (..),
    maskParamList (..),
    nthSkel (..),
    appendSkels (..),
    revAppendSkels (..),
    revSkels (..),
    appendOpenSkels (..),
    lenOpenSkels (..),
    maxNat (..),
    maxListNat (..),
    nthNat (..),
    revAppendNats (..),
    revNats (..),
    lookupDeclAt (..),

    -- * Type-shape erasure on erased terms ('U') and types ('Ty')
    skelUDeclApp (..),
    skelUDeclCase (..),
    skelUDeclNew (..),
    skelUArrBind (..),
    skelUNode1 (..),
    skelUBoxBind (..),
    skelUNode2 (..),
    skelUCoArrBind (..),
    skelUNode4 (..),
    skelUCoArrRBind (..),
    skelUNode11 (..),
    skelUSpine (..),
    skelUWith (..),
    skelUsWith (..),
    skelU0 (..),
    skel0 (..),

    -- * Open shapes and strictly positive functor compilation
    instOpenSkel (..),
    instOpenSkels (..),
    evalPosCode (..),
    KeptParamEnv,
    keptParamEnvAcc (..),
    keptParamEnv (..),
    nthOpenSkel (..),
    revAppendOpenSkels (..),
    revOpenSkels (..),
    openSkelUDeclApp (..),
    openSkelUDeclCase (..),
    openSkelUDeclNew (..),
    openSkelUArrBind (..),
    openSkelUNode1 (..),
    openSkelUBoxBind (..),
    openSkelUNode2 (..),
    openSkelUCoArrBind (..),
    openSkelUNode4 (..),
    openSkelUCoArrRBind (..),
    openSkelUNode11 (..),
    openSkelUSpine (..),
    openSkelUWith (..),
    orBool (..),
    mentionsDeclTy (..),
    wrapPosArr (..),
    wrapPosBox (..),
    wrapPosCoArr (..),
    wrapPosCoArrR (..),
    consSlotCode (..),
    consDeclCodes (..),
    compilePosTySelf (..),
    compilePosTySpine (..),
    compilePosTyBool (..),
    compilePosTy (..),
    compileSlots (..),
    compileCons (..),
    compileDecl (..),
    compileDeclCase (..),
    declBases (..),
    declCodes (..),

    -- * Declaration-bounded witnesses for SCT termination in NbE
    DeclBoundSkel (..),
    DeclBoundSkels (..),
    DeclBoundOpenSkel (..),
    DeclBoundOpenSkels (..),
    DeclBoundPosCode (..),
    DeclBoundPosCodes (..),
    DeclBoundConCodes (..),
    CompiledBoundedRes (..),
    declCompiledBounded (..),
    validUBounded (..),
    skel0Bounded (..),
    SlotsCodeMatch (..),
    CompiledSlotsRes (..),
    evalCompiledSlots (..),
    evalCompiledSlotsOpen (..),

    -- * Newtype unfolding height on 'U'
    uHeightDecl (..),
    uHeightDeclCase (..),
    uHeightDeclNew (..),
    uHeightArrBind (..),
    uHeightNode1 (..),
    uHeightBoxBind (..),
    uHeightNode2 (..),
    uHeightCoArrBind (..),
    uHeightNode4 (..),
    uHeightCoArrRBind (..),
    uHeightNode11 (..),
    uHeightSpine (..),
    uHeightWith (..),
    uHeightUs (..),
    uHeight0 (..),

    -- * Valid erased Level-0 type shapes and coercion invariance
    NoTypeVarCtx (..),
    noTypeVarLookup (..),
    ValidU (..),
    ValidUArgs (..),
    validUShift (..),
    validUArgsShift (..),
    validUSubst (..),
    validUArgsSubst (..),
    logicalKindToValidU (..),
    skelUConApp (..),
    skelUShift (..),
    skelUSubst (..),
    skelUEnvIndep (..),
    skelUWithDropShift (..),
    skelShift (..),
    skelSubstIndex (..),
    skelSubstIdxTy (..),
    skelSubstCo (..),
    skelSubstRCo (..),
    UnfoldNewtypeRes (..),
    unfoldNewtypeValidU (..),
    joinRepValidU (..),
    coPreservesSkel (..),
    rcoPreservesSkel (..),
    coPreservesSkelOpen (..),
    rcoPreservesSkelOpen (..),
    lookupAppendOpenLeft (..),
    lookupDeclAtSound (..),
    lookupLtLenSig (..),
    skelUFuelIndep (..),
    validUConAppEq (..),
    nthSkelInstOpen (..),
) where

import DHCore.Arith (LE (..), LTNat, leSuccR, leTrans, ltLeTrans)
import DHCore.Dep.Complete (completeN, completeR)
import DHCore.Dep.Context (Is (..), NoCoer (..), RolesDeclAt (..), RolesNewAt (..), lookupVal, rolesDeclAt, rolesNewAt, tConSpineSound, wfConAt)
import DHCore.Dep.Erase (
    eraseArgs (..),
    eraseE (..),
    eraseInstCo,
    eraseInstRCo,
    eraseInstTm,
    eraseInstTy,
    eraseRevTys,
    eraseShiftTy,
    eraseSubstParams,
    eraseSubstParamsD,
    eraseTConApp,
    eraseTy (..),
    eraseTyArgs,
    eraseTys (..),
    paramsWeakenU,
    primTypeTag (..),
    revAppendUs (..),
    revUs (..),
 )
import DHCore.Dep.Logical.Positivity (
    DeclBoundKind (..),
    DeclBoundTy (..),
    DeclBoundTys (..),
    LogicalParamKinds (..),
    LogicalSig,
    ParamEnv,
    StrictPosCon (..),
    StrictPosCons (..),
    StrictPosDecl (..),
    StrictPosSlots (..),
    StrictPosTy (..),
    UniformSelfArgs (..),
    noTopETy (..),
    noTopETyShift,
    paramEnv (..),
    paramEnvAcc (..),
    strictPosDeclAt,
 )
import DHCore.Dep.Logical.Typing (
    Level (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalWfSig (..),
 )
import DHCore.Dep.Meta (kindToKArgs)
import DHCore.Dep.Par (
    All2 (..),
    JoinRep,
    JoinRole (..),
    JoinRoleArgs (..),
    NodeJoinRepData (..),
    NodeJoinRepSucc (..),
    ParRep (..),
    bindJoinRep,
    joinNomToRep,
    joinRepStep,
    joinRepSym,
    joinRepTrans,
    nodeJoinRepData,
    nodeJoinRepDataSucc,
    nodeJoinRepSucc,
    parRoleArgsRefl,
    prefixLenU (..),
    sameLenU (..),
    uConSpineConApp,
 )
import DHCore.Dep.Prim (PrimTy (..))
import DHCore.Dep.Roles (LeastRoles (..), rolesOfLookup)
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Eqn (..),
    Lookup (..),
    Role (..),
    RoleTable,
    Sig,
    Slot (..),
    composeRole (..),
    declParams (..),
    lookupAlgInd (..),
    lookupUnique,
    revAppendRoles (..),
    revRoles (..),
    rolesOf (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo,
    TermMode (..),
    Ty (..),
    applyTyArgs (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    reflect (..),
    revTys (..),
    shiftTy (..),
    shiftTys (..),
    substParams (..),
    substParamsD (..),
    tConApp (..),
    tConSpine (..),
    tConSpineAcc (..),
    tyArgs (..),
 )
import DHCore.Dep.Typing (
    CoHas,
    Entry (..),
    HasKind (..),
    KArgs (..),
    LookupEntry (..),
    RCoHas,
    RoleArgs (..),
    RoleCons (..),
    RoleGe (..),
    RoleKinds (..),
    RoleSlots (..),
    RoleTy (..),
    RolesSig,
    SlotsOk (..),
    WfCon (..),
    WfCons (..),
    WfDecls (..),
    WfNew (..),
    WfSig,
    WfSlots (..),
    paramCtx (..),
    paramCtxAcc (..),
    shiftEntry (..),
 )
import DHCore.Dep.Untyped (
    U (..),
    applyTyU (..),
    nthU (..),
    shiftApplyTyU,
    shiftParamsU,
    shiftU (..),
    shiftUs (..),
    substApplyTyU,
    substParamsApplyTyU,
    substParamsU (..),
    substParamsUs (..),
    substU (..),
    substUs (..),
    uConApp (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Nat.Dependent.Properties (eqNatLTFalse, eqNatRefl)
import Data.Nat.Order.Dependent (leRefl)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [AVW17 type shapes and newtype height]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Abel, Vezzosi, and Winterhalter (ICFP 2017, "Normalization by
Evaluation for Sized Dependent Types"), the semantic domain of a Level-0
logical type is driven by its erased type shape ('SkelTy') computed directly
from coercion erasure ('eraseTy'):

  * Index terms (@KTy a@), phantom datatype parameters ('RPhant'), matchability
    metadata, and retained visibility flags are erased.
  * 'TArr' and 'TPi' share @UNode 1 Zero@ and map to 'SKArr'.
  * Strictly acyclic newtypes ('MkNewDecl') unfold using fuel @lenSig sig@
    and 'maskParamList', ignoring index and phantom parameters.

In 'joinRepValidU', unfolding a duplicating newtype such as
@newtype Endo a = MkEndo (a -> a)@ on @Endo (Endo Nat)@ preserves the count of
newtypes while strictly reducing the newtype nesting height 'uHeight0'. Passing
explicit 'Nat' upper bounds @(b1, b2)@ alongside @LE (uHeight0 u1) b1@ and
@LE (uHeight0 u2) b2@ gives GHC's size-change checker a direct structural
lexicographic measure @(b1, b2, v1)@.
-}

{- Note [Strictly positive functor codes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each strictly positive algebraic datatype @MkDecl ks cs@ at index @d@ compiles
to a pair ('CompiledDecl'):

  * @declBases sig rt d :: List OpenSkel@: the finite list of non-recursive
    open type shapes referenced by 'PCBase' and 'PCArr' in @d@'s constructors.
  * @declCodes sig rt d :: List (List PosCode)@: for each constructor, one
    strictly positive 'PosCode' per runtime field ('SField',
    'SPrimField').

New base shapes are appended at the end of the accumulator list, so earlier
indices never shift when later fields or constructors are compiled
('lookupAppendOpenLeft'). This layout keeps 'MuData' in
"DHCore.Dep.Logical.NbE" 100% strictly positive with zero mention of 'Red0'.
-}

-- | Erased type shape for Level-0 logical types.
data SkelTy
    = SKMatch
    | SKMult
    | SKPrim PrimTy
    | SKArr SkelTy SkelTy
    | SKBox SkelTy
    | SKCoArr SkelTy
    | SKCoArrR SkelTy
    | SKCon Nat (List SkelTy)
    deriving (Eq, Show)

-- | Open type shape with 'OSParam' variables for kept 'KType' parameters.
data OpenSkel
    = OSParam Nat
    | OSMatch
    | OSMult
    | OSPrim PrimTy
    | OSArr OpenSkel OpenSkel
    | OSBox OpenSkel
    | OSCoArr OpenSkel
    | OSCoArrR OpenSkel
    | OSCon Nat (List OpenSkel)
    deriving (Eq, Show)

-- | Strictly positive functor code for one runtime field of a constructor.
data PosCode
    = PCBase Nat
    | PCSelf
    | PCArr Nat PosCode
    | PCBox PosCode
    | PCCoArr PosCode
    | PCCoArrR PosCode
    deriving (Eq, Show)

-- | Compiled functor representation of one algebraic datatype declaration.
data CompiledDecl = MkCompiledDecl (List OpenSkel) (List (List PosCode))
    deriving (Eq, Show)

-- | Left inverse of 'primTypeTag'.
primFromTag :: Nat -> PrimTy
primFromTag Zero = PInt
primFromTag (Succ Zero) = PChar
primFromTag (Succ (Succ Zero)) = PWord
primFromTag (Succ (Succ (Succ Zero))) = PFloat
primFromTag (Succ (Succ (Succ (Succ Zero)))) = PDouble
primFromTag (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) = PUnit
primFromTag _ = PByteArray

-- | 'primFromTag' recovers every 'PrimTy' from 'primTypeTag'.
primFromTagTag :: foreach (p :: PrimTy) -> primFromTag (primTypeTag p) :~: p
primFromTagTag PInt = Refl
primFromTagTag PChar = Refl
primFromTagTag PWord = Refl
primFromTagTag PFloat = Refl
primFromTagTag PDouble = Refl
primFromTagTag PByteArray = Refl
primFromTagTag PUnit = Refl

-- | Number of declarations in a signature.
lenSig :: Sig -> Nat
lenSig [] = Zero
lenSig (_ : ds) = Succ (lenSig ds)

-- | Keep a declaration parameter in 'SkelTy' iff it has kind 'KType' and non-phantom role.
keepParam :: Kind -> Role -> Bool
keepParam KType RNom = True
keepParam KType RRep = True
keepParam _ _ = False

-- | Conditionally prepend an element to a list (avoids polymorphic @#guard:@ source table synthesis).
keepParamCons :: forall a. Bool -> a -> List a -> List a
keepParamCons True x xs = x : xs
keepParamCons False _ xs = xs

-- | Filter a list of argument values using 'keepParam'.
keepParamList :: forall a. List Kind -> List Role -> List a -> List a
keepParamList (k : ks) (r : rs) (x : xs) = keepParamCons (keepParam k r) x (keepParamList ks rs xs)
keepParamList _ _ _ = []

-- | Conditionally prepend either a value or a default element (avoids polymorphic @#guard:@ synthesis).
maskParamCons :: forall a. Bool -> a -> a -> List a -> List a
maskParamCons True _ x xs = x : xs
maskParamCons False def _ xs = def : xs

-- | Replace non-kept positions with a dummy value @def@.
maskParamList :: forall a. a -> List Kind -> List Role -> List a -> List a
maskParamList def (k : ks) (r : rs) (x : xs) = maskParamCons (keepParam k r) def x (maskParamList def ks rs xs)
maskParamList _ _ _ _ = []

-- | Index into a 'List SkelTy', defaulting to 'SKMatch' out of range.
nthSkel :: List SkelTy -> Nat -> SkelTy
nthSkel [] _ = SKMatch
nthSkel (s : _) Zero = s
nthSkel (_ : ss) (Succ n) = nthSkel ss n

-- | Append two 'SkelTy' lists.
appendSkels :: List SkelTy -> List SkelTy -> List SkelTy
appendSkels [] ys = ys
appendSkels (x : xs) ys = x : appendSkels xs ys

-- | Reverse-append two 'SkelTy' lists.
revAppendSkels :: List SkelTy -> List SkelTy -> List SkelTy
revAppendSkels [] acc = acc
revAppendSkels (s : ss) acc = revAppendSkels ss (s : acc)

-- | Reverse a 'SkelTy' list.
revSkels :: List SkelTy -> List SkelTy
revSkels ss = revAppendSkels ss []

-- | Append two 'OpenSkel' lists.
appendOpenSkels :: List OpenSkel -> List OpenSkel -> List OpenSkel
appendOpenSkels [] ys = ys
appendOpenSkels (x : xs) ys = x : appendOpenSkels xs ys

-- | Length of an 'OpenSkel' list.
lenOpenSkels :: List OpenSkel -> Nat
lenOpenSkels [] = Zero
lenOpenSkels (_ : xs) = Succ (lenOpenSkels xs)

-- | Maximum of two natural numbers.
maxNat :: Nat -> Nat -> Nat
maxNat Zero n = n
maxNat m Zero = m
maxNat (Succ m) (Succ n) = Succ (maxNat m n)

-- | Maximum of a list of natural numbers.
maxListNat :: List Nat -> Nat
maxListNat [] = Zero
maxListNat (n : ns) = maxNat n (maxListNat ns)

-- | Index into a 'List Nat', defaulting to 'Zero' out of range.
nthNat :: List Nat -> Nat -> Nat
nthNat [] _ = Zero
nthNat (n : _) Zero = n
nthNat (_ : ns) (Succ i) = nthNat ns i

-- | Reverse-append two 'Nat' lists.
revAppendNats :: List Nat -> List Nat -> List Nat
revAppendNats [] acc = acc
revAppendNats (n : ns) acc = revAppendNats ns (n : acc)

-- | Reverse a 'Nat' list.
revNats :: List Nat -> List Nat
revNats ns = revAppendNats ns []

-- | Look up declaration @d@ in @sig@.
lookupDeclAt :: Sig -> Nat -> Maybe Decl
lookupDeclAt [] _ = Nothing
lookupDeclAt (decl : _) Zero = Just decl
lookupDeclAt (_ : ds) (Succ d) = lookupDeclAt ds d

--------------------------------------------------------------------------------
-- Type-shape erasure on U
--------------------------------------------------------------------------------

-- | Unfold a newtype in 'skelUDeclCase' once fuel is inspected.
skelUDeclNew :: Nat -> Sig -> RoleTable -> Nat -> List SkelTy -> List Kind -> Ty -> SkelTy
skelUDeclNew Zero _ _ _ _ _ _ = SKMatch
skelUDeclNew (Succ fuel') sig rt d args ks rep =
    skelUWith sig rt fuel' (revSkels (maskParamList SKMatch ks (rolesOf rt d) args)) (eraseTy rep)

-- | Dispatch 'skelUDeclApp' on the looked-up declaration (avoids guarded call in mutual SCC).
skelUDeclCase :: Sig -> RoleTable -> Nat -> Nat -> List SkelTy -> Maybe Decl -> SkelTy
skelUDeclCase _ _ _ _ _ Nothing = SKMatch
skelUDeclCase _ _ _ _ _ (Just (MkFamilyDecl _ _ _)) = SKMatch
skelUDeclCase _ _ _ _ _ (Just (MkCoDecl _ _)) = SKMatch
skelUDeclCase _ rt _ d args (Just (MkDecl ks _)) = SKCon d (keepParamList ks (rolesOf rt d) args)
skelUDeclCase sig rt fuel d args (Just (MkNewDecl ks rep)) = skelUDeclNew fuel sig rt d args ks rep

-- | Compute the 'SkelTy' of a declaration application @uConApp d args@.
skelUDeclApp :: Sig -> RoleTable -> Nat -> Nat -> List SkelTy -> SkelTy
skelUDeclApp sig rt fuel d args = skelUDeclCase sig rt fuel d args (lookupDeclAt sig d)

-- | Walk a curried 'UTyApp'/'UNode Zero' spine while collecting argument shapes.
skelUSpine :: Sig -> RoleTable -> Nat -> List SkelTy -> U -> List SkelTy -> SkelTy
skelUSpine sig rt fuel _ (UNode Zero d []) acc = skelUDeclApp sig rt fuel d acc
skelUSpine sig rt fuel env (UTyApp f a) acc = skelUSpine sig rt fuel env f (skelUWith sig rt fuel env a : acc)
skelUSpine _ _ _ _ _ _ = SKMatch

-- | Helper matching the body binder of an arrow node in 'skelUWith'.
skelUArrBind :: Sig -> RoleTable -> Nat -> List SkelTy -> U -> U -> SkelTy
skelUArrBind sig rt fuel env a (UBind b) = SKArr (skelUWith sig rt fuel env a) (skelUWith sig rt fuel (SKMatch : env) b)
skelUArrBind _ _ _ _ _ _ = SKMatch

-- | Helper matching the 5-argument list spine of an arrow node in 'skelUWith'.
skelUNode1 :: Sig -> RoleTable -> Nat -> List SkelTy -> List U -> SkelTy
skelUNode1 sig rt fuel env (_ : _ : _ : a : b : []) = skelUArrBind sig rt fuel env a b
skelUNode1 _ _ _ _ _ = SKMatch

-- | Helper matching the kind and body binder of an index-forall node in 'skelUWith'.
skelUBoxBind :: Sig -> RoleTable -> Nat -> List SkelTy -> U -> U -> SkelTy
skelUBoxBind sig rt fuel env (UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) _) (UBind b) =
    SKBox (skelUWith sig rt fuel (SKMatch : env) b)
skelUBoxBind _ _ _ _ _ _ = SKMatch

-- | Helper matching the 3-argument list spine of an index-forall node in 'skelUWith'.
skelUNode2 :: Sig -> RoleTable -> Nat -> List SkelTy -> List U -> SkelTy
skelUNode2 sig rt fuel env (_ : k : b : []) = skelUBoxBind sig rt fuel env k b
skelUNode2 _ _ _ _ _ = SKMatch

-- | Helper matching the body binder of a nominal coercion arrow node in 'skelUWith'.
skelUCoArrBind :: Sig -> RoleTable -> Nat -> List SkelTy -> U -> SkelTy
skelUCoArrBind sig rt fuel env (UBind b) = SKCoArr (skelUWith sig rt fuel (SKMatch : env) b)
skelUCoArrBind _ _ _ _ _ = SKMatch

-- | Helper matching the 3-argument list spine of a nominal coercion arrow node in 'skelUWith'.
skelUNode4 :: Sig -> RoleTable -> Nat -> List SkelTy -> List U -> SkelTy
skelUNode4 sig rt fuel env (_ : _ : b : []) = skelUCoArrBind sig rt fuel env b
skelUNode4 _ _ _ _ _ = SKMatch

-- | Helper matching the body binder of a representational coercion arrow node in 'skelUWith'.
skelUCoArrRBind :: Sig -> RoleTable -> Nat -> List SkelTy -> U -> SkelTy
skelUCoArrRBind sig rt fuel env (UBind b) = SKCoArrR (skelUWith sig rt fuel (SKMatch : env) b)
skelUCoArrRBind _ _ _ _ _ = SKMatch

-- | Helper matching the 3-argument list spine of a representational coercion arrow node in 'skelUWith'.
skelUNode11 :: Sig -> RoleTable -> Nat -> List SkelTy -> List U -> SkelTy
skelUNode11 sig rt fuel env (_ : _ : b : []) = skelUCoArrRBind sig rt fuel env b
skelUNode11 _ _ _ _ _ = SKMatch

-- | Compute the erased type shape 'SkelTy' of an erased Level-0 type under fuel @fuel@ and variable environment @env@.
skelUWith :: Sig -> RoleTable -> Nat -> List SkelTy -> U -> SkelTy
skelUWith _ _ _ env (UVar x) = nthSkel env x
skelUWith sig rt fuel _ (UNode Zero d []) = skelUDeclApp sig rt fuel d []
skelUWith sig rt fuel env (UTyApp f a) = skelUSpine sig rt fuel env f [skelUWith sig rt fuel env a]
skelUWith sig rt fuel env (UNode (Succ Zero) _ as) = skelUNode1 sig rt fuel env as
skelUWith sig rt fuel env (UNode (Succ (Succ Zero)) _ as) = skelUNode2 sig rt fuel env as
skelUWith sig rt fuel env (UNode (Succ (Succ (Succ (Succ Zero)))) Zero as) = skelUNode4 sig rt fuel env as
skelUWith _ _ _ _ (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) datum []) =
    SKPrim (primFromTag datum)
skelUWith _ _ _ _ (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) Zero []) =
    SKMatch
skelUWith sig rt fuel env (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero as) =
    skelUNode11 sig rt fuel env as
skelUWith _ _ _ _ (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) Zero []) =
    SKMult
skelUWith _ _ _ _ _ = SKMatch

-- | Compute 'skelUWith' on each erased term in a list.
skelUsWith :: Sig -> RoleTable -> Nat -> List SkelTy -> List U -> List SkelTy
skelUsWith _ _ _ _ [] = []
skelUsWith sig rt fuel env (u : us) = skelUWith sig rt fuel env u : skelUsWith sig rt fuel env us

-- | Closed type-shape erasure on 'U' with full signature fuel.
skelU0 :: Sig -> RoleTable -> U -> SkelTy
skelU0 sig rt u = skelUWith sig rt (lenSig sig) [] u

-- | Closed Level-0 type-shape erasure on 'Ty'.
skel0 :: Sig -> RoleTable -> Ty -> SkelTy
skel0 sig rt t = skelU0 sig rt (eraseTy t)

--------------------------------------------------------------------------------
-- Open shapes and strictly positive functor compilation
--------------------------------------------------------------------------------

-- | Instantiate an 'OpenSkel' with concrete kept parameter shapes.
instOpenSkel :: List SkelTy -> OpenSkel -> SkelTy
instOpenSkel args (OSParam k) = nthSkel args k
instOpenSkel _ OSMatch = SKMatch
instOpenSkel _ OSMult = SKMult
instOpenSkel _ (OSPrim p) = SKPrim p
instOpenSkel args (OSArr a b) = SKArr (instOpenSkel args a) (instOpenSkel args b)
instOpenSkel args (OSBox b) = SKBox (instOpenSkel args b)
instOpenSkel args (OSCoArr b) = SKCoArr (instOpenSkel args b)
instOpenSkel args (OSCoArrR b) = SKCoArrR (instOpenSkel args b)
instOpenSkel args (OSCon d os) = SKCon d (instOpenSkels args os)

-- | Instantiate a list of 'OpenSkel's with concrete kept parameter shapes.
instOpenSkels :: List SkelTy -> List OpenSkel -> List SkelTy
instOpenSkels _ [] = []
instOpenSkels args (o : os) = instOpenSkel args o : instOpenSkels args os

-- | Evaluate a 'PosCode' to its closed 'SkelTy' given base shapes and self shape.
evalPosCode :: List SkelTy -> SkelTy -> PosCode -> SkelTy
evalPosCode bases _ (PCBase n) = nthSkel bases n
evalPosCode _ self PCSelf = self
evalPosCode bases self (PCArr n cod) = SKArr (nthSkel bases n) (evalPosCode bases self cod)
evalPosCode bases self (PCBox cod) = SKBox (evalPosCode bases self cod)
evalPosCode bases self (PCCoArr cod) = SKCoArr (evalPosCode bases self cod)
evalPosCode bases self (PCCoArrR cod) = SKCoArrR (evalPosCode bases self cod)

{- | De Bruijn map from declaration telescope variables to open shapes:
kept ('KType', non-'RPhant') parameters map to @OSParam k@; all other binders
map to @OSMatch@.
-}
type KeptParamEnv = List OpenSkel

-- | Build 'KeptParamEnv' in de Bruijn telescope order.
keptParamEnvAcc :: KeptParamEnv -> Nat -> List Kind -> List Role -> KeptParamEnv
keptParamEnvAcc acc k (ki : ks) (ri : rs) = case keepParam ki ri of
    True -> keptParamEnvAcc (OSParam k : acc) (Succ k) ks rs
    False -> keptParamEnvAcc (OSMatch : acc) k ks rs
keptParamEnvAcc acc _ _ _ = acc

-- | The de Bruijn 'KeptParamEnv' for a declaration's parameters and roles.
keptParamEnv :: List Kind -> List Role -> KeptParamEnv
keptParamEnv ks rs = keptParamEnvAcc [] Zero ks rs

-- | Index into a 'List OpenSkel', defaulting to 'OSMatch'.
nthOpenSkel :: List OpenSkel -> Nat -> OpenSkel
nthOpenSkel [] _ = OSMatch
nthOpenSkel (o : _) Zero = o
nthOpenSkel (_ : os) (Succ n) = nthOpenSkel os n

-- | Reverse-append two 'OpenSkel' lists.
revAppendOpenSkels :: List OpenSkel -> List OpenSkel -> List OpenSkel
revAppendOpenSkels [] acc = acc
revAppendOpenSkels (o : os) acc = revAppendOpenSkels os (o : acc)

-- | Reverse an 'OpenSkel' list.
revOpenSkels :: List OpenSkel -> List OpenSkel
revOpenSkels os = revAppendOpenSkels os []

-- | Unfold a newtype in 'openSkelUDeclCase' once fuel is inspected.
openSkelUDeclNew :: Nat -> Sig -> RoleTable -> Nat -> List OpenSkel -> List Kind -> Ty -> OpenSkel
openSkelUDeclNew Zero _ _ _ _ _ _ = OSMatch
openSkelUDeclNew (Succ fuel') sig rt d args ks rep =
    openSkelUWith sig rt fuel' (revOpenSkels (maskParamList OSMatch ks (rolesOf rt d) args)) (eraseTy rep)

-- | Dispatch 'openSkelUDeclApp' on the looked-up declaration (avoids guarded call in mutual SCC).
openSkelUDeclCase :: Sig -> RoleTable -> Nat -> Nat -> List OpenSkel -> Maybe Decl -> OpenSkel
openSkelUDeclCase _ _ _ _ _ Nothing = OSMatch
openSkelUDeclCase _ _ _ _ _ (Just (MkFamilyDecl _ _ _)) = OSMatch
openSkelUDeclCase _ _ _ _ _ (Just (MkCoDecl _ _)) = OSMatch
openSkelUDeclCase _ rt _ d args (Just (MkDecl ks _)) = OSCon d (keepParamList ks (rolesOf rt d) args)
openSkelUDeclCase sig rt fuel d args (Just (MkNewDecl ks rep)) = openSkelUDeclNew fuel sig rt d args ks rep

-- | Open shape of a declaration application @uConApp d args@.
openSkelUDeclApp :: Sig -> RoleTable -> Nat -> Nat -> List OpenSkel -> OpenSkel
openSkelUDeclApp sig rt fuel d args = openSkelUDeclCase sig rt fuel d args (lookupDeclAt sig d)

-- | Walk a curried 'UTyApp'/'UNode Zero' spine to build an 'OpenSkel'.
openSkelUSpine :: Sig -> RoleTable -> Nat -> KeptParamEnv -> U -> List OpenSkel -> OpenSkel
openSkelUSpine sig rt fuel _ (UNode Zero d []) acc = openSkelUDeclApp sig rt fuel d acc
openSkelUSpine sig rt fuel env (UTyApp f a) acc =
    openSkelUSpine sig rt fuel env f (openSkelUWith sig rt fuel env a : acc)
openSkelUSpine _ _ _ _ _ _ = OSMatch

-- | Helper matching the body binder of an arrow node in 'openSkelUWith'.
openSkelUArrBind :: Sig -> RoleTable -> Nat -> KeptParamEnv -> U -> U -> OpenSkel
openSkelUArrBind sig rt fuel env a (UBind b) = OSArr (openSkelUWith sig rt fuel env a) (openSkelUWith sig rt fuel (OSMatch : env) b)
openSkelUArrBind _ _ _ _ _ _ = OSMatch

-- | Helper matching the 5-argument list spine of an arrow node in 'openSkelUWith'.
openSkelUNode1 :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List U -> OpenSkel
openSkelUNode1 sig rt fuel env (_ : _ : _ : a : b : []) = openSkelUArrBind sig rt fuel env a b
openSkelUNode1 _ _ _ _ _ = OSMatch

-- | Helper matching the kind and body binder of an index-forall node in 'openSkelUWith'.
openSkelUBoxBind :: Sig -> RoleTable -> Nat -> KeptParamEnv -> U -> U -> OpenSkel
openSkelUBoxBind sig rt fuel env (UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) _) (UBind b) =
    OSBox (openSkelUWith sig rt fuel (OSMatch : env) b)
openSkelUBoxBind _ _ _ _ _ _ = OSMatch

-- | Helper matching the 3-argument list spine of an index-forall node in 'openSkelUWith'.
openSkelUNode2 :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List U -> OpenSkel
openSkelUNode2 sig rt fuel env (_ : k : b : []) = openSkelUBoxBind sig rt fuel env k b
openSkelUNode2 _ _ _ _ _ = OSMatch

-- | Helper matching the body binder of a nominal coercion arrow node in 'openSkelUWith'.
openSkelUCoArrBind :: Sig -> RoleTable -> Nat -> KeptParamEnv -> U -> OpenSkel
openSkelUCoArrBind sig rt fuel env (UBind b) = OSCoArr (openSkelUWith sig rt fuel (OSMatch : env) b)
openSkelUCoArrBind _ _ _ _ _ = OSMatch

-- | Helper matching the 3-argument list spine of a nominal coercion arrow node in 'openSkelUWith'.
openSkelUNode4 :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List U -> OpenSkel
openSkelUNode4 sig rt fuel env (_ : _ : b : []) = openSkelUCoArrBind sig rt fuel env b
openSkelUNode4 _ _ _ _ _ = OSMatch

-- | Helper matching the body binder of a representational coercion arrow node in 'openSkelUWith'.
openSkelUCoArrRBind :: Sig -> RoleTable -> Nat -> KeptParamEnv -> U -> OpenSkel
openSkelUCoArrRBind sig rt fuel env (UBind b) = OSCoArrR (openSkelUWith sig rt fuel (OSMatch : env) b)
openSkelUCoArrRBind _ _ _ _ _ = OSMatch

-- | Helper matching the 3-argument list spine of a representational coercion arrow node in 'openSkelUWith'.
openSkelUNode11 :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List U -> OpenSkel
openSkelUNode11 sig rt fuel env (_ : _ : b : []) = openSkelUCoArrRBind sig rt fuel env b
openSkelUNode11 _ _ _ _ _ = OSMatch

-- | Compute the 'OpenSkel' of an erased @d@-free field type under fuel @fuel@ and variable environment @env@.
openSkelUWith :: Sig -> RoleTable -> Nat -> KeptParamEnv -> U -> OpenSkel
openSkelUWith _ _ _ env (UVar x) = nthOpenSkel env x
openSkelUWith sig rt fuel _ (UNode Zero d []) = openSkelUDeclApp sig rt fuel d []
openSkelUWith sig rt fuel env (UTyApp f a) = openSkelUSpine sig rt fuel env f [openSkelUWith sig rt fuel env a]
openSkelUWith sig rt fuel env (UNode (Succ Zero) _ as) = openSkelUNode1 sig rt fuel env as
openSkelUWith sig rt fuel env (UNode (Succ (Succ Zero)) _ as) = openSkelUNode2 sig rt fuel env as
openSkelUWith sig rt fuel env (UNode (Succ (Succ (Succ (Succ Zero)))) Zero as) = openSkelUNode4 sig rt fuel env as
openSkelUWith _ _ _ _ (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) datum []) =
    OSPrim (primFromTag datum)
openSkelUWith _ _ _ _ (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) Zero []) =
    OSMatch
openSkelUWith sig rt fuel env (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero as) =
    openSkelUNode11 sig rt fuel env as
openSkelUWith _ _ _ _ (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) Zero []) =
    OSMult
openSkelUWith _ _ _ _ _ = OSMatch

-- | Boolean disjunction.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Test whether @t@ syntactically mentions datatype @d@ in a type position.
mentionsDeclTy :: Nat -> Ty -> Bool
mentionsDeclTy _ (TVar _) = False
mentionsDeclTy _ TMatchability = False
mentionsDeclTy _ TMultiplicity = False
mentionsDeclTy _ TMultOne = False
mentionsDeclTy _ TMultMany = False
mentionsDeclTy _ (TMultMul _ _) = False
mentionsDeclTy _ TSize = False
mentionsDeclTy _ TExtSize = False
mentionsDeclTy _ TSize0 = False
mentionsDeclTy _ (TSizeUp _) = False
mentionsDeclTy _ (TSizeMax _ _) = False
mentionsDeclTy _ (TSizeFin _) = False
mentionsDeclTy _ TSizeInfty = False
mentionsDeclTy _ (TSizeLt _ _ _) = False
mentionsDeclTy _ (TSizeLe _ _ _) = False
mentionsDeclTy _ (TSizeSub _ _) = False
mentionsDeclTy _ (TDelayed _ _ _) = False
mentionsDeclTy _ (TSizeArr _ _) = False
mentionsDeclTy _ (TPrim _) = False
mentionsDeclTy d (TSolo a) = mentionsDeclTy d a
mentionsDeclTy d (TArr _ _ _ a b) = orBool (mentionsDeclTy d a) (mentionsDeclTy d b)
mentionsDeclTy d (TPi _ _ _ a b) = orBool (mentionsDeclTy d a) (mentionsDeclTy d b)
mentionsDeclTy d (TAll _ _ _ b) = mentionsDeclTy d b
mentionsDeclTy d (TCoArr _ _ b) = mentionsDeclTy d b
mentionsDeclTy d (TCoArrR _ _ b) = mentionsDeclTy d b
mentionsDeclTy d (TCon d') = eqNat d' d
mentionsDeclTy d (TApp f a) = orBool (mentionsDeclTy d f) (mentionsDeclTy d a)
mentionsDeclTy _ (TFam _ _) = False
mentionsDeclTy _ (TExists _ _ _) = False
mentionsDeclTy _ (THidden _) = False
mentionsDeclTy _ (TCast _ _) = False
mentionsDeclTy _ (TCApp _ _) = False
mentionsDeclTy _ (TPro _ _ _ _) = False
mentionsDeclTy _ (TTm _) = False

-- | Intermediate state for compiling one field into a 'PosCode' and base list.
data PosCompileRes = MkPosCompileRes (List OpenSkel) PosCode
    deriving (Eq, Show)

-- | Intermediate state for compiling a constructor's runtime fields.
data SlotsCompileRes = MkSlotsCompileRes (List OpenSkel) (List PosCode)
    deriving (Eq, Show)

-- | Project the accumulated base list from 'PosCompileRes'.
posResBases :: PosCompileRes -> List OpenSkel
posResBases (MkPosCompileRes bases _) = bases

-- | Project the compiled 'PosCode' from 'PosCompileRes'.
posResCode :: PosCompileRes -> PosCode
posResCode (MkPosCompileRes _ cod) = cod

-- | Project the accumulated base list from 'SlotsCompileRes'.
slotsResBases :: SlotsCompileRes -> List OpenSkel
slotsResBases (MkSlotsCompileRes bases _) = bases

-- | Project the compiled field code list from 'SlotsCompileRes'.
slotsResCodes :: SlotsCompileRes -> List PosCode
slotsResCodes (MkSlotsCompileRes _ codes) = codes

-- | Project the accumulated base list from 'CompiledDecl'.
declResBases :: CompiledDecl -> List OpenSkel
declResBases (MkCompiledDecl bases _) = bases

-- | Project the compiled constructor code table from 'CompiledDecl'.
declResCodes :: CompiledDecl -> List (List PosCode)
declResCodes (MkCompiledDecl _ codes) = codes

-- | Wrap a 'PosCompileRes' code in 'PCArr'.
wrapPosArr :: Nat -> PosCompileRes -> PosCompileRes
wrapPosArr n (MkPosCompileRes bases cod) = MkPosCompileRes bases (PCArr n cod)

-- | Wrap a 'PosCompileRes' code in 'PCBox'.
wrapPosBox :: PosCompileRes -> PosCompileRes
wrapPosBox (MkPosCompileRes bases cod) = MkPosCompileRes bases (PCBox cod)

-- | Wrap a 'PosCompileRes' code in 'PCCoArr'.
wrapPosCoArr :: PosCompileRes -> PosCompileRes
wrapPosCoArr (MkPosCompileRes bases cod) = MkPosCompileRes bases (PCCoArr cod)

-- | Wrap a 'PosCompileRes' code in 'PCCoArrR'.
wrapPosCoArrR :: PosCompileRes -> PosCompileRes
wrapPosCoArrR (MkPosCompileRes bases cod) = MkPosCompileRes bases (PCCoArrR cod)

-- | Prepend one 'PosCode' to a 'SlotsCompileRes'.
consSlotCode :: PosCode -> SlotsCompileRes -> SlotsCompileRes
consSlotCode c (MkSlotsCompileRes bases cs) = MkSlotsCompileRes bases (c : cs)

-- | Prepend one constructor's field codes to a 'CompiledDecl'.
consDeclCodes :: List PosCode -> CompiledDecl -> CompiledDecl
consDeclCodes cs (MkCompiledDecl bases allCodes) = MkCompiledDecl bases (cs : allCodes)

-- | Finish a 'tConSpine' match in 'compilePosTy' on whether the head equals @d@.
compilePosTySelf :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List OpenSkel -> Ty -> Bool -> PosCompileRes
compilePosTySelf _ _ _ _ bases _ True = MkPosCompileRes bases PCSelf
compilePosTySelf sig rt d env bases t False =
    MkPosCompileRes
        (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy t)])
        (PCBase (lenOpenSkels bases))

-- | Dispatch 'compilePosTy' on 'tConSpine t'.
compilePosTySpine :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List OpenSkel -> Ty -> ConSpine -> PosCompileRes
compilePosTySpine sig rt d env bases t (IsConSpine d' _) =
    compilePosTySelf sig rt d env bases t (eqNat d' d)
compilePosTySpine sig rt d env bases (TArr _ _ _ a b) NoConSpine =
    wrapPosArr (lenOpenSkels bases) (compilePosTy sig rt d env (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy a)]) b)
compilePosTySpine sig rt d env bases (TPi _ _ _ a b) NoConSpine =
    wrapPosArr (lenOpenSkels bases) (compilePosTy sig rt d (OSMatch : env) (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy a)]) b)
compilePosTySpine sig rt d env bases (TAll _ _ (KTy _) b) NoConSpine =
    wrapPosBox (compilePosTy sig rt d (OSMatch : env) bases b)
compilePosTySpine sig rt d env bases (TCoArr _ _ b) NoConSpine =
    wrapPosCoArr (compilePosTy sig rt d (OSMatch : env) bases b)
compilePosTySpine sig rt d env bases (TCoArrR _ _ b) NoConSpine =
    wrapPosCoArrR (compilePosTy sig rt d (OSMatch : env) bases b)
compilePosTySpine sig rt d env bases t _ =
    MkPosCompileRes
        (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy t)])
        (PCBase (lenOpenSkels bases))

-- | Dispatch 'compilePosTy' on 'mentionsDeclTy d t'.
compilePosTyBool :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List OpenSkel -> Ty -> Bool -> PosCompileRes
compilePosTyBool sig rt d env bases t False =
    MkPosCompileRes
        (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy t)])
        (PCBase (lenOpenSkels bases))
compilePosTyBool sig rt d env bases t True =
    compilePosTySpine sig rt d env bases t (tConSpine t)

-- | Compile one strictly positive field type of declaration @d@ into a 'PosCode'.
compilePosTy :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List OpenSkel -> Ty -> PosCompileRes
compilePosTy sig rt d env bases t =
    compilePosTyBool sig rt d env bases t (mentionsDeclTy d t)

-- | Compile the runtime fields of one constructor telescope into 'PosCode's.
compileSlots :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List OpenSkel -> List Slot -> SlotsCompileRes
compileSlots _ _ _ _ bases [] = MkSlotsCompileRes bases []
compileSlots sig rt d env bases (SEx _ : slots) = compileSlots sig rt d (OSMatch : env) bases slots
compileSlots sig rt d env bases (SEq _ : slots) = compileSlots sig rt d (OSMatch : env) bases slots
compileSlots sig rt d env bases (SEqR _ : slots) = compileSlots sig rt d env bases slots
compileSlots sig rt d env bases (SSizeOrd _ _ _ _ : slots) = compileSlots sig rt d env bases slots
compileSlots sig rt d env bases (SPrimField p : slots) =
    consSlotCode
        (PCBase (lenOpenSkels bases))
        (compileSlots sig rt d env (appendOpenSkels bases [OSPrim p]) slots)
compileSlots sig rt d env bases (SField _ f : slots) =
    consSlotCode
        (posResCode (compilePosTy sig rt d env bases f))
        (compileSlots sig rt d (OSMatch : env) (posResBases (compilePosTy sig rt d env bases f)) slots)

-- | Compile all constructors of declaration @d@.
compileCons :: Sig -> RoleTable -> Nat -> KeptParamEnv -> List OpenSkel -> List Con -> CompiledDecl
compileCons _ _ _ _ bases [] = MkCompiledDecl bases []
compileCons sig rt d env bases (MkCon slots : cs) =
    consDeclCodes
        (slotsResCodes (compileSlots sig rt d env bases slots))
        (compileCons sig rt d env (slotsResBases (compileSlots sig rt d env bases slots)) cs)

-- | Dispatch 'compileDecl' on the looked-up declaration.
compileDeclCase :: Sig -> RoleTable -> Nat -> Maybe Decl -> CompiledDecl
compileDeclCase sig rt d (Just (MkDecl ks cs)) = compileCons sig rt d (keptParamEnv ks (rolesOf rt d)) [] cs
compileDeclCase _ _ _ _ = MkCompiledDecl [] []

-- | Compile declaration @d@ of @sig@ into its 'CompiledDecl'.
compileDecl :: Sig -> RoleTable -> Nat -> CompiledDecl
compileDecl sig rt d = compileDeclCase sig rt d (lookupDeclAt sig d)

-- | Non-recursive base 'OpenSkel's of algebraic datatype @d@.
declBases :: Sig -> RoleTable -> Nat -> List OpenSkel
declBases sig rt d = declResBases (compileDecl sig rt d)

-- | Strictly positive 'PosCode's per constructor of algebraic datatype @d@.
declCodes :: Sig -> RoleTable -> Nat -> List (List PosCode)
declCodes sig rt d = declResCodes (compileDecl sig rt d)

-- | Appending on the right preserves earlier lookups in an 'OpenSkel' list.
lookupAppendOpenLeft ::
    forall xs n o.
    foreach (ys :: List OpenSkel) ->
    Lookup xs n o ->
    Lookup (appendOpenSkels xs ys) n o
lookupAppendOpenLeft _ LHere = LHere
lookupAppendOpenLeft ys (LThere l) = LThere (lookupAppendOpenLeft ys l)

-- | Witness that every 'SKCon d' inside a 'SkelTy' satisfies @d < bound@.
type DeclBoundSkel :: Nat -> SkelTy -> Type
data DeclBoundSkel bound s where
    DBSKMatch :: DeclBoundSkel bound SKMatch
    DBSKMult :: DeclBoundSkel bound SKMult
    DBSKPrim :: DeclBoundSkel bound (SKPrim p)
    DBSKArr :: DeclBoundSkel bound a -> DeclBoundSkel bound b -> DeclBoundSkel bound (SKArr a b)
    DBSKBox :: DeclBoundSkel bound b -> DeclBoundSkel bound (SKBox b)
    DBSKCoArr :: DeclBoundSkel bound b -> DeclBoundSkel bound (SKCoArr b)
    DBSKCoArrR :: DeclBoundSkel bound b -> DeclBoundSkel bound (SKCoArrR b)
    DBSKCon :: LTNat d bound -> DeclBoundSkels bound args -> DeclBoundSkel bound (SKCon d args)

-- | 'DeclBoundSkel' on every element of a list.
type DeclBoundSkels :: Nat -> List SkelTy -> Type
data DeclBoundSkels bound ss where
    DBSKNil :: DeclBoundSkels bound []
    DBSKCons :: DeclBoundSkel bound s -> DeclBoundSkels bound ss -> DeclBoundSkels bound (s : ss)

-- | Witness that every 'OSCon d'' inside an 'OpenSkel' satisfies @d' < bound@.
type DeclBoundOpenSkel :: Nat -> OpenSkel -> Type
data DeclBoundOpenSkel bound os where
    DBOSParam :: DeclBoundOpenSkel bound (OSParam k)
    DBOSMatch :: DeclBoundOpenSkel bound OSMatch
    DBOSMult :: DeclBoundOpenSkel bound OSMult
    DBOSPrim :: DeclBoundOpenSkel bound (OSPrim p)
    DBOSArr ::
        DeclBoundOpenSkel bound a ->
        DeclBoundOpenSkel bound b ->
        DeclBoundOpenSkel bound (OSArr a b)
    DBOSBox ::
        DeclBoundOpenSkel bound b ->
        DeclBoundOpenSkel bound (OSBox b)
    DBOSCoArr ::
        DeclBoundOpenSkel bound b ->
        DeclBoundOpenSkel bound (OSCoArr b)
    DBOSCoArrR ::
        DeclBoundOpenSkel bound b ->
        DeclBoundOpenSkel bound (OSCoArrR b)
    DBOSCon ::
        LTNat d bound ->
        DeclBoundOpenSkels bound args ->
        DeclBoundOpenSkel bound (OSCon d args)

-- | 'DeclBoundOpenSkel' on every element of a list.
type DeclBoundOpenSkels :: Nat -> List OpenSkel -> Type
data DeclBoundOpenSkels bound oss where
    DBOSNil :: DeclBoundOpenSkels bound []
    DBOSCons ::
        DeclBoundOpenSkel bound o ->
        DeclBoundOpenSkels bound os ->
        DeclBoundOpenSkels bound (o : os)

-- | Witness that every index in a 'PosCode' resolves in @bases@.
type DeclBoundPosCode :: List OpenSkel -> PosCode -> Type
data DeclBoundPosCode bases code where
    DBPCBase :: Lookup bases n os -> DeclBoundPosCode bases (PCBase n)
    DBPCSelf :: DeclBoundPosCode bases PCSelf
    DBPCArr :: Lookup bases n os -> DeclBoundPosCode bases cod -> DeclBoundPosCode bases (PCArr n cod)
    DBPCBox :: DeclBoundPosCode bases cod -> DeclBoundPosCode bases (PCBox cod)
    DBPCCoArr :: DeclBoundPosCode bases cod -> DeclBoundPosCode bases (PCCoArr cod)
    DBPCCoArrR :: DeclBoundPosCode bases cod -> DeclBoundPosCode bases (PCCoArrR cod)

-- | 'DeclBoundPosCode' on a constructor's field codes.
type DeclBoundPosCodes :: List OpenSkel -> List PosCode -> Type
data DeclBoundPosCodes bases codes where
    DBPCsNil :: DeclBoundPosCodes bases []
    DBPCsCons :: DeclBoundPosCode bases c -> DeclBoundPosCodes bases cs -> DeclBoundPosCodes bases (c : cs)

-- | 'DeclBoundPosCodes' on all constructors of a datatype.
type DeclBoundConCodes :: List OpenSkel -> List (List PosCode) -> Type
data DeclBoundConCodes bases css where
    DBCCNil :: DeclBoundConCodes bases []
    DBCCCons :: DeclBoundPosCodes bases cs -> DeclBoundConCodes bases css -> DeclBoundConCodes bases (cs : css)

--------------------------------------------------------------------------------
-- Newtype unfolding height on U
--------------------------------------------------------------------------------

-- | Unfold a newtype in 'uHeightDeclCase' once fuel is inspected.
uHeightDeclNew :: Nat -> Sig -> RoleTable -> Nat -> List Nat -> List Kind -> Ty -> Nat
uHeightDeclNew Zero _ _ _ _ _ _ = Zero
uHeightDeclNew (Succ fuel') sig rt d argHeights ks rep =
    Succ (uHeightWith sig rt fuel' (revNats (maskParamList Zero ks (rolesOf rt d) argHeights)) (eraseTy rep))

-- | Dispatch 'uHeightDecl' on the looked-up declaration (avoids guarded call in mutual SCC).
uHeightDeclCase :: Sig -> RoleTable -> Nat -> Nat -> List Nat -> Maybe Decl -> Nat
uHeightDeclCase _ _ _ _ _ Nothing = Zero
uHeightDeclCase _ _ _ _ _ (Just (MkFamilyDecl _ _ _)) = Zero
uHeightDeclCase _ _ _ _ _ (Just (MkCoDecl _ _)) = Zero
uHeightDeclCase _ rt _ d argHeights (Just (MkDecl ks _)) = maxListNat (keepParamList ks (rolesOf rt d) argHeights)
uHeightDeclCase sig rt fuel d argHeights (Just (MkNewDecl ks rep)) = uHeightDeclNew fuel sig rt d argHeights ks rep

-- | Newtype unfolding height of a declaration application @uConApp d args@.
uHeightDecl :: Sig -> RoleTable -> Nat -> Nat -> List Nat -> Nat
uHeightDecl sig rt fuel d argHeights = uHeightDeclCase sig rt fuel d argHeights (lookupDeclAt sig d)

-- | Walk a curried 'UTyApp'/'UNode Zero' spine while collecting argument heights.
uHeightSpine :: Sig -> RoleTable -> Nat -> List Nat -> U -> List Nat -> Nat
uHeightSpine sig rt fuel _ (UNode Zero d []) acc = uHeightDecl sig rt fuel d acc
uHeightSpine sig rt fuel env (UTyApp f a) acc = uHeightSpine sig rt fuel env f (uHeightWith sig rt fuel env a : acc)
uHeightSpine _ _ _ _ _ _ = Zero

-- | Helper matching the body binder of an arrow node in 'uHeightWith'.
uHeightArrBind :: Sig -> RoleTable -> Nat -> List Nat -> U -> U -> Nat
uHeightArrBind sig rt fuel env a (UBind b) = maxNat (uHeightWith sig rt fuel env a) (uHeightWith sig rt fuel (Zero : env) b)
uHeightArrBind _ _ _ _ _ _ = Zero

-- | Helper matching the 5-argument list spine of an arrow node in 'uHeightWith'.
uHeightNode1 :: Sig -> RoleTable -> Nat -> List Nat -> List U -> Nat
uHeightNode1 sig rt fuel env (_ : _ : _ : a : b : []) = uHeightArrBind sig rt fuel env a b
uHeightNode1 _ _ _ _ _ = Zero

-- | Helper matching the kind and body binder of an index-forall node in 'uHeightWith'.
uHeightBoxBind :: Sig -> RoleTable -> Nat -> List Nat -> U -> U -> Nat
uHeightBoxBind sig rt fuel env (UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) _) (UBind b) =
    uHeightWith sig rt fuel (Zero : env) b
uHeightBoxBind _ _ _ _ _ _ = Zero

-- | Helper matching the 3-argument list spine of an index-forall node in 'uHeightWith'.
uHeightNode2 :: Sig -> RoleTable -> Nat -> List Nat -> List U -> Nat
uHeightNode2 sig rt fuel env (_ : k : b : []) = uHeightBoxBind sig rt fuel env k b
uHeightNode2 _ _ _ _ _ = Zero

-- | Helper matching the body binder of a nominal coercion arrow node in 'uHeightWith'.
uHeightCoArrBind :: Sig -> RoleTable -> Nat -> List Nat -> U -> Nat
uHeightCoArrBind sig rt fuel env (UBind b) = uHeightWith sig rt fuel (Zero : env) b
uHeightCoArrBind _ _ _ _ _ = Zero

-- | Helper matching the 3-argument list spine of a nominal coercion arrow node in 'uHeightWith'.
uHeightNode4 :: Sig -> RoleTable -> Nat -> List Nat -> List U -> Nat
uHeightNode4 sig rt fuel env (_ : _ : b : []) = uHeightCoArrBind sig rt fuel env b
uHeightNode4 _ _ _ _ _ = Zero

-- | Helper matching the body binder of a representational coercion arrow node in 'uHeightWith'.
uHeightCoArrRBind :: Sig -> RoleTable -> Nat -> List Nat -> U -> Nat
uHeightCoArrRBind sig rt fuel env (UBind b) = uHeightWith sig rt fuel (Zero : env) b
uHeightCoArrRBind _ _ _ _ _ = Zero

-- | Helper matching the 3-argument list spine of a representational coercion arrow node in 'uHeightWith'.
uHeightNode11 :: Sig -> RoleTable -> Nat -> List Nat -> List U -> Nat
uHeightNode11 sig rt fuel env (_ : _ : b : []) = uHeightCoArrRBind sig rt fuel env b
uHeightNode11 _ _ _ _ _ = Zero

-- | Newtype unfolding height of an erased Level-0 type under fuel @fuel@ and variable environment @env@.
uHeightWith :: Sig -> RoleTable -> Nat -> List Nat -> U -> Nat
uHeightWith _ _ _ env (UVar x) = nthNat env x
uHeightWith sig rt fuel _ (UNode Zero d []) = uHeightDecl sig rt fuel d []
uHeightWith sig rt fuel env (UTyApp f a) = uHeightSpine sig rt fuel env f [uHeightWith sig rt fuel env a]
uHeightWith sig rt fuel env (UNode (Succ Zero) _ as) = uHeightNode1 sig rt fuel env as
uHeightWith sig rt fuel env (UNode (Succ (Succ Zero)) _ as) = uHeightNode2 sig rt fuel env as
uHeightWith sig rt fuel env (UNode (Succ (Succ (Succ (Succ Zero)))) Zero as) = uHeightNode4 sig rt fuel env as
uHeightWith sig rt fuel env (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero as) =
    uHeightNode11 sig rt fuel env as
uHeightWith _ _ _ _ _ = Zero

-- | Compute 'uHeightWith' on each erased term in a list.
uHeightUs :: Sig -> RoleTable -> Nat -> List Nat -> List U -> List Nat
uHeightUs _ _ _ _ [] = []
uHeightUs sig rt fuel env (u : us) = uHeightWith sig rt fuel env u : uHeightUs sig rt fuel env us

-- | Closed newtype unfolding height on 'U' with full signature fuel.
uHeight0 :: Sig -> RoleTable -> U -> Nat
uHeight0 sig rt u = uHeightWith sig rt (lenSig sig) [] u

--------------------------------------------------------------------------------
-- Basic arithmetic and spine helpers
--------------------------------------------------------------------------------

-- | @m <= maxNat m n@.
leMaxL :: foreach (m :: Nat) (n :: Nat) -> LE m (maxNat m n)
leMaxL Zero _ = LEZero
leMaxL (Succ m) Zero = leRefl (Succ m)
leMaxL (Succ m) (Succ n) = LESucc (leMaxL m n)

-- | @n <= maxNat m n@.
leMaxR :: foreach (m :: Nat) (n :: Nat) -> LE n (maxNat m n)
leMaxR Zero n = leRefl n
leMaxR (Succ _) Zero = LEZero
leMaxR (Succ m) (Succ n) = LESucc (leMaxR m n)

-- | Right identity of 'appendSkels'.
appendSkelsNil :: foreach (xs :: List SkelTy) -> appendSkels xs [] :~: xs
appendSkelsNil [] = Refl
appendSkelsNil (_ : xs) = case appendSkelsNil xs of Refl -> Refl

-- | Append two 'Nat' lists.
appendNats :: List Nat -> List Nat -> List Nat
appendNats [] ys = ys
appendNats (x : xs) ys = x : appendNats xs ys

-- | Right identity of 'appendNats'.
appendNatsNil :: foreach (xs :: List Nat) -> appendNats xs [] :~: xs
appendNatsNil [] = Refl
appendNatsNil (_ : xs) = case appendNatsNil xs of Refl -> Refl

-- | 'skelUSpine' peels an 'applyTyU' chain cleanly.
skelUSpineApply ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (f :: U) (us :: List U) (acc :: List SkelTy) ->
    skelUSpine sig rt fuel env (applyTyU f us) acc
        :~: skelUSpine sig rt fuel env f (appendSkels (skelUsWith sig rt fuel env us) acc)
skelUSpineApply _ _ _ _ _ [] _ = Refl
skelUSpineApply sig rt fuel env f (u : us) acc = skelUSpineApply sig rt fuel env (UTyApp f u) us acc

-- | 'skelUWith' on a non-empty 'applyTyU' chain enters 'skelUSpine'.
skelUWithApplyCons ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (f :: U) (u :: U) (us :: List U) ->
    skelUWith sig rt fuel env (applyTyU f (u : us)) :~: skelUSpine sig rt fuel env (applyTyU f (u : us)) []
skelUWithApplyCons _ _ _ _ _ _ [] = Refl
skelUWithApplyCons sig rt fuel env f u (v : vs) = skelUWithApplyCons sig rt fuel env (UTyApp f u) v vs

-- | 'skelUWith' on @uConApp d us@ equals 'skelUDeclApp' on @skelUsWith us@.
skelUConApp ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List SkelTy) (d :: Nat) (us :: List U) ->
    skelUWith sig rt fuel env (uConApp d us)
        :~: skelUDeclApp sig rt fuel d (skelUsWith sig rt fuel env us)
skelUConApp _ _ _ _ _ [] = Refl
skelUConApp sig rt fuel env d (u : us) =
    case skelUWithApplyCons sig rt fuel env (UNode Zero d []) u us of
        Refl -> case skelUSpineApply sig rt fuel env (UTyApp (UNode Zero d []) u) us [] of
            Refl -> case appendSkelsNil (skelUsWith sig rt fuel env us) of
                Refl -> Refl

-- | 'uHeightSpine' peels an 'applyTyU' chain cleanly.
uHeightSpineApply ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List Nat) (f :: U) (us :: List U) (acc :: List Nat) ->
    uHeightSpine sig rt fuel env (applyTyU f us) acc
        :~: uHeightSpine sig rt fuel env f (appendNats (uHeightUs sig rt fuel env us) acc)
uHeightSpineApply _ _ _ _ _ [] _ = Refl
uHeightSpineApply sig rt fuel env f (u : us) acc = uHeightSpineApply sig rt fuel env (UTyApp f u) us acc

-- | 'uHeightWith' on a non-empty 'applyTyU' chain enters 'uHeightSpine'.
uHeightWithApplyCons ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List Nat) (f :: U) (u :: U) (us :: List U) ->
    uHeightWith sig rt fuel env (applyTyU f (u : us)) :~: uHeightSpine sig rt fuel env (applyTyU f (u : us)) []
uHeightWithApplyCons _ _ _ _ _ _ [] = Refl
uHeightWithApplyCons sig rt fuel env f u (v : vs) = uHeightWithApplyCons sig rt fuel env (UTyApp f u) v vs

-- | 'uHeightWith' on @uConApp d us@ equals 'uHeightDecl' on @uHeightUs us@.
uHeightConApp ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env :: List Nat) (d :: Nat) (us :: List U) ->
    uHeightWith sig rt fuel env (uConApp d us)
        :~: uHeightDecl sig rt fuel d (uHeightUs sig rt fuel env us)
uHeightConApp _ _ _ _ _ [] = Refl
uHeightConApp sig rt fuel env d (u : us) =
    case uHeightWithApplyCons sig rt fuel env (UNode Zero d []) u us of
        Refl -> case uHeightSpineApply sig rt fuel env (UTyApp (UNode Zero d []) u) us [] of
            Refl -> case appendNatsNil (uHeightUs sig rt fuel env us) of
                Refl -> Refl

-- | Looking up declaration @d@ in @sig@ agrees with 'Lookup'.
lookupDeclAtSound ::
    foreach (sig :: Sig) ->
    Lookup sig d decl ->
    lookupDeclAt sig d :~: Just decl
lookupDeclAtSound (_ : _) LHere = Refl
lookupDeclAtSound (_ : ds) (LThere l) = lookupDeclAtSound ds l
lookupDeclAtSound [] l = case l of {}

-- | Lookup in @sig@ implies @d < lenSig sig@.
lookupLtLenSig :: foreach (sig :: Sig) -> Lookup sig d decl -> LTNat d (lenSig sig)
lookupLtLenSig (_ : _) LHere = LESucc LEZero
lookupLtLenSig (_ : ds) (LThere l) = LESucc (lookupLtLenSig ds l)
lookupLtLenSig [] l = case l of {}

-- | Peel one 'LESucc' from @LTNat d (Succ f)@ to get @LE d f@.
invLTSucc' :: LTNat d (Succ f) -> LE d f
invLTSucc' (LESucc le) = le

-- | Witnessed result of 'lookupDeclAt'.
data DeclLookupRes (sig :: Sig) (d :: Nat) where
    DeclNotFound :: lookupDeclAt sig d :~: Nothing -> DeclLookupRes sig d
    DeclFound :: Lookup sig d decl -> lookupDeclAt sig d :~: Just decl -> DeclLookupRes sig d

-- | Construct 'DeclLookupRes' for any declaration index @d@ in @sig@.
lookupDeclAtWitness :: foreach (sig :: Sig) (d :: Nat) -> DeclLookupRes sig d
lookupDeclAtWitness [] _ = DeclNotFound Refl
lookupDeclAtWitness (_ : _) Zero = DeclFound LHere Refl
lookupDeclAtWitness (_ : ds) (Succ d) = case lookupDeclAtWitness ds d of
    DeclNotFound Refl -> DeclNotFound Refl
    DeclFound l Refl -> DeclFound (LThere l) Refl

-- | Classification of @eraseE e@ when @noTopETy e :~: True@.
type TermEraseHead :: U -> Type
data TermEraseHead u where
    TEHVar :: Is x -> TermEraseHead (UVar x)
    TEHLit :: TermEraseHead (ULit l)
    TEHLam :: TermEraseHead (ULam b)
    TEHPack :: TermEraseHead (UPack w e)
    TEHOpen :: TermEraseHead (UOpen p b)
    TEHApp :: TermEraseHead (UApp f a)
    TEHCon :: TermEraseHead (UCon d i as)
    TEHCase :: TermEraseHead (UCase e alts)
    TEHIntAdd :: TermEraseHead (UIntAdd w a b)
    TEHCaseLit :: TermEraseHead (UCaseLit e ks alts def)
    TEHCaseR :: TermEraseHead (UCaseR e alts)
    TEHFix :: TermEraseHead (UFix b)
    TEHMultOne :: TermEraseHead (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) Zero [])
    TEHMultMany :: TermEraseHead (UNode (Succ (Succ (Succ Zero))) Zero [])
    TEHMultMul :: TermEraseHead (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) Zero [UNom p, UNom q])
    TEHSize0 :: TermEraseHead (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) Zero [])
    TEHSizeUp :: TermEraseHead (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) Zero [UNom i])
    TEHSizeMax :: TermEraseHead (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) Zero [UNom i, UNom j])
    TEHSizeFin :: TermEraseHead (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) Zero [UNom i])
    TEHSizeInfty :: TermEraseHead (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) Zero [])
    TEHAbsurd :: TermEraseHead (UNode (Succ (Succ (Succ (Succ (Succ Zero))))) Zero [])

-- | Every expression satisfying 'noTopETy' erases to a 'TermEraseHead'.
termEraseHead :: foreach (e :: Expr) -> noTopETy e :~: True -> TermEraseHead (eraseE e)
termEraseHead (ETy _) eq = case eq of {}
termEraseHead (ECast e _) eq = termEraseHead e eq
termEraseHead (ECastR e _) eq = termEraseHead e eq
termEraseHead (ESubMult e _) eq = termEraseHead e eq
termEraseHead (ECoerceSize e _) eq = termEraseHead e eq
termEraseHead (EDelay _ _ _ g) eq = termEraseHead g eq
termEraseHead (EVar x) _ = TEHVar (Is x)
termEraseHead (EMatch _) _ = TEHCon
termEraseHead EMultOne _ = TEHMultOne
termEraseHead EMultMany _ = TEHMultMany
termEraseHead (EMultMul _ _) _ = TEHMultMul
termEraseHead ESize0 _ = TEHSize0
termEraseHead (ESizeUp _) _ = TEHSizeUp
termEraseHead (ESizeMax _ _) _ = TEHSizeMax
termEraseHead (ESizeFin _) _ = TEHSizeFin
termEraseHead ESizeInfty _ = TEHSizeInfty
termEraseHead (ESizeOrdLam _ _) _ = TEHLam
termEraseHead (ESizeSubLam _ _ _) _ = TEHLam
termEraseHead (ESizeOrdApp _ _) _ = TEHApp
termEraseHead (ESizeSubApp _ _) _ = TEHApp
termEraseHead (EForce _ _ _) _ = TEHApp
termEraseHead (ELam _ _ _ _) _ = TEHLam
termEraseHead (ELamR _ _ _ _ _) _ = TEHLam
termEraseHead (ESolo _) _ = TEHLam
termEraseHead (ECaseSolo _ _) _ = TEHApp
termEraseHead (EApp _ _) _ = TEHApp
termEraseHead (ETLam _ _ _) _ = TEHLam
termEraseHead (ETApp _ _) _ = TEHApp
termEraseHead (ECoLam _ _ _) _ = TEHLam
termEraseHead (ECoLamR _ _ _) _ = TEHLam
termEraseHead (EPack _ _ _) _ = TEHPack
termEraseHead (EUnpackPack _ _ _ _ _) _ = TEHApp
termEraseHead (EUnpackCase _ _ _ _) _ = TEHOpen
termEraseHead (EUnpackNested _ _ _ _) _ = TEHOpen
termEraseHead (EUnpack _ _ _ _ _) _ = TEHApp
termEraseHead (EPrivateField _ _ _) _ = TEHOpen
termEraseHead (EObservedCase _ _ _ _ _) _ = TEHCase
termEraseHead (EObservedField _ _ _) _ = TEHOpen
termEraseHead (ECoApp _ _) _ = TEHApp
termEraseHead (ECoAppR _ _) _ = TEHApp
termEraseHead (ECon _ _ _ _ _ _ _) _ = TEHCon
termEraseHead (ECase _ _ _ _) _ = TEHCase
termEraseHead (ECaseMatch _ _ _ _) _ = TEHCase
termEraseHead (EIntAdd _ _ _) _ = TEHIntAdd
termEraseHead (ECaseLit _ _ _ _ _) _ = TEHCaseLit
termEraseHead (ECaseR _ _ _ _ _ _) _ = TEHCaseR
termEraseHead (ELet _ _ _ _) _ = TEHApp
termEraseHead (EFix _ _) _ = TEHFix
termEraseHead (ELit _) _ = TEHLit
termEraseHead (EAbsurd _ _) _ = TEHAbsurd

-- | Look up a 'WfNew' derivation from 'WfSig'.
wfNewAt :: WfDecls sig ds -> Lookup ds d (MkNewDecl ks rep) -> WfNew sig ks rep
wfNewAt WfDeclsNil l = case l of {}
wfNewAt (WfDeclsNew wn _) LHere = wn
wfNewAt (WfDeclsNew _ wd) (LThere l) = wfNewAt wd l
wfNewAt (WfDeclsCons _ _ wd) (LThere l) = wfNewAt wd l
wfNewAt (WfDeclsCoCons _ _ wd) (LThere l) = wfNewAt wd l
wfNewAt (WfDeclsFamily _ _ _ wd) (LThere l) = wfNewAt wd l

-- | Look up a 'WfCon' list from 'WfSig' for an algebraic datatype.
wfDeclAt :: WfDecls sig ds -> Lookup ds d (MkDecl ks cs) -> WfCons sig ks cs
wfDeclAt WfDeclsNil l = case l of {}
wfDeclAt (WfDeclsCons _ wc _) LHere = wc
wfDeclAt (WfDeclsCons _ _ wd) (LThere l) = wfDeclAt wd l
wfDeclAt (WfDeclsCoCons _ _ wd) (LThere l) = wfDeclAt wd l
wfDeclAt (WfDeclsNew _ wd) (LThere l) = wfDeclAt wd l
wfDeclAt (WfDeclsFamily _ _ _ wd) (LThere l) = wfDeclAt wd l

-- | 'RoleKinds' fixes the lengths of the role list and parameter kind list to agree.
sameLenRoleKinds ::
    foreach (rs :: List Role) (ks :: List Kind) (us :: List U) ->
    RoleKinds rt rs ks rsRev ->
    ValidUArgs sig rt ks rs us ->
    sameLenU rs us :~: True
sameLenRoleKinds [] [] [] RKNil VUANil = Refl
sameLenRoleKinds (_ : rs) (_ : ks) (_ : us) (RKCons _ rk) (VUAKept _ _ _ rest) = sameLenRoleKinds rs ks us rk rest
sameLenRoleKinds (_ : rs) (_ : ks) (_ : us) (RKCons _ rk) (VUADrop _ rest) = sameLenRoleKinds rs ks us rk rest

-- | 'ValidUArgs' implies @prefixLenU rs us :~: True@.
validUArgsPrefixLen ::
    foreach (ks :: List Kind) (rs :: List Role) (us :: List U) ->
    ValidUArgs sig rt ks rs us ->
    prefixLenU rs us :~: True
validUArgsPrefixLen [] [] [] VUANil = Refl
validUArgsPrefixLen (_ : ks) (_ : rs) (_ : us) (VUAKept _ _ _ rest) = validUArgsPrefixLen ks rs us rest
validUArgsPrefixLen (_ : ks) (_ : rs) (_ : us) (VUADrop _ rest) = validUArgsPrefixLen ks rs us rest

--------------------------------------------------------------------------------
-- Fuel independence of skelUWith and uHeightWith on DeclBoundTy
--------------------------------------------------------------------------------

-- | Fuel independence of 'skelUWith' on erased declaration-bounded types.
skelUFuelIndep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (bound :: Nat) (f1 :: Nat) (f2 :: Nat) (env :: List SkelTy) (t :: Ty) ->
    LE bound f1 ->
    LE bound f2 ->
    DeclBoundTy bound t ->
    skelUWith sig rt f1 env (eraseTy t) :~: skelUWith sig rt f2 env (eraseTy t)
skelUFuelIndep _ _ _ _ _ _ _ _ _ _ DBVar = Refl
skelUFuelIndep _ _ _ _ _ _ _ _ _ _ DBMatch = Refl
skelUFuelIndep _ _ _ _ _ _ _ _ _ _ DBMultiplicity = Refl
skelUFuelIndep _ _ _ _ _ _ _ _ _ _ DBMultOne = Refl
skelUFuelIndep _ _ _ _ _ _ _ _ _ _ DBMultMany = Refl
skelUFuelIndep _ _ _ _ _ _ _ _ _ _ (DBMultMul _ _) = Refl
skelUFuelIndep _ _ _ _ _ _ _ _ _ _ DBPrim = Refl
skelUFuelIndep sig rt ls bound f1 f2 env (TArr _ _ _ a b) le1 le2 (DBArr _ _ da db) =
    case skelUFuelIndep sig rt ls bound f1 f2 env a le1 le2 da of
        Refl -> case skelUWithDropShift sig rt f1 [] SKMatch env (eraseTy b) of
            Refl -> case skelUWithDropShift sig rt f2 [] SKMatch env (eraseTy b) of
                Refl -> case skelUFuelIndep sig rt ls bound f1 f2 env b le1 le2 db of
                    Refl -> Refl
skelUFuelIndep sig rt ls bound f1 f2 env (TPi _ _ _ a b) le1 le2 (DBPi _ da db) =
    case skelUFuelIndep sig rt ls bound f1 f2 env a le1 le2 da of
        Refl -> case skelUFuelIndep sig rt ls bound f1 f2 (SKMatch : env) b le1 le2 db of
            Refl -> Refl
skelUFuelIndep sig rt ls bound f1 f2 env (TAll _ _ (KTy _) b) le1 le2 (DBAllIdx _ _ db) =
    case skelUFuelIndep sig rt ls bound f1 f2 (SKMatch : env) b le1 le2 db of
        Refl -> Refl
skelUFuelIndep sig rt ls bound f1 f2 env (TCoArr _ _ b) le1 le2 (DBCoArr _ _ db) =
    case skelUFuelIndep sig rt ls bound f1 f2 (SKMatch : env) b le1 le2 db of
        Refl -> Refl
skelUFuelIndep sig rt ls bound f1 f2 env (TCoArrR _ _ b) le1 le2 (DBCoArrR _ _ db) =
    case skelUFuelIndep sig rt ls bound f1 f2 (SKMatch : env) b le1 le2 db of
        Refl -> Refl
skelUFuelIndep sig rt ls bound f1 f2 _ (TCon d) le1 le2 (DBCon lt) =
    skelUDeclFuelIndep sig rt ls d [] f1 f2 (ltLeTrans lt le1) (ltLeTrans lt le2)
skelUFuelIndep sig rt ls bound f1 f2 env (TApp f a) le1 le2 (DBApp df da) =
    case skelUFuelIndep sig rt ls bound f1 f2 env a le1 le2 da of
        Refl -> skelUSpineFuelIndep sig rt ls bound f1 f2 env f [skelUWith sig rt f1 env (eraseTy a)] le1 le2 df
skelUFuelIndep _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ (DBPro _ _ _) = Refl
skelUFuelIndep _ _ _ _ _ _ _ (TTm e) _ _ (DBTm nt) = case termEraseHead e nt of
    TEHVar _ -> Refl
    TEHLit -> Refl
    TEHLam -> Refl
    TEHPack -> Refl
    TEHOpen -> Refl
    TEHApp -> Refl
    TEHCon -> Refl
    TEHCase -> Refl
    TEHIntAdd -> Refl
    TEHCaseLit -> Refl
    TEHCaseR -> Refl
    TEHFix -> Refl
    TEHMultOne -> Refl
    TEHMultMany -> Refl
    TEHMultMul -> Refl
    TEHSize0 -> Refl
    TEHSizeUp -> Refl
    TEHSizeMax -> Refl
    TEHSizeFin -> Refl
    TEHSizeInfty -> Refl
    TEHAbsurd -> Refl

-- | Shifting preserves 'DeclBoundTy'.
declBoundShiftTy :: foreach (c :: Nat) (t :: Ty) -> DeclBoundTy bound t -> DeclBoundTy bound (shiftTy c t)
declBoundShiftTy _ _ DBVar = DBVar
declBoundShiftTy _ _ DBMatch = DBMatch
declBoundShiftTy _ _ DBMultiplicity = DBMultiplicity
declBoundShiftTy _ _ DBMultOne = DBMultOne
declBoundShiftTy _ _ DBMultMany = DBMultMany
declBoundShiftTy c (TMultMul p q) (DBMultMul dp dq) =
    DBMultMul (declBoundShiftTy c p dp) (declBoundShiftTy c q dq)
declBoundShiftTy _ _ DBPrim = DBPrim
declBoundShiftTy c (TArr _ mf mp a b) (DBArr dmf dmp da db) =
    DBArr (declBoundShiftTy c mf dmf) (declBoundShiftTy c mp dmp) (declBoundShiftTy c a da) (declBoundShiftTy c b db)
declBoundShiftTy c (TPi _ _ mp a b) (DBPi dmp da db) =
    DBPi (declBoundShiftTy c mp dmp) (declBoundShiftTy c a da) (declBoundShiftTy (Succ c) b db)
declBoundShiftTy c (TAll _ mf (KTy a) b) (DBAllIdx dmf da db) =
    DBAllIdx (declBoundShiftTy c mf dmf) (declBoundShiftTy c a da) (declBoundShiftTy (Succ c) b db)
declBoundShiftTy c (TCoArr t1 t2 b) (DBCoArr d1 d2 db) =
    DBCoArr (declBoundShiftTy c t1 d1) (declBoundShiftTy c t2 d2) (declBoundShiftTy (Succ c) b db)
declBoundShiftTy c (TCoArrR t1 t2 b) (DBCoArrR d1 d2 db) =
    DBCoArrR (declBoundShiftTy c t1 d1) (declBoundShiftTy c t2 d2) (declBoundShiftTy (Succ c) b db)
declBoundShiftTy _ _ (DBCon lt) = DBCon lt
declBoundShiftTy c (TApp f a) (DBApp df da) = DBApp (declBoundShiftTy c f df) (declBoundShiftTy c a da)
declBoundShiftTy c (TPro _ _ ts fs) (DBPro lt dts dfs) =
    DBPro lt (declBoundShiftTys c ts dts) (declBoundShiftTys c fs dfs)
declBoundShiftTy c (TTm e) (DBTm nt) = DBTm (noTopETyShift c e nt)

-- | Shifting preserves 'DeclBoundTys'.
declBoundShiftTys :: foreach (c :: Nat) (ts :: List Ty) -> DeclBoundTys bound ts -> DeclBoundTys bound (shiftTys c ts)
declBoundShiftTys _ [] DBTysNil = DBTysNil
declBoundShiftTys c (t : ts) (DBTysCons dt dts) = DBTysCons (declBoundShiftTy c t dt) (declBoundShiftTys c ts dts)

-- | Helper for 'skelUFuelIndep' along a 'TApp' spine.
skelUSpineFuelIndep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (bound :: Nat) (f1 :: Nat) (f2 :: Nat) (env :: List SkelTy) (t :: Ty) (acc :: List SkelTy) ->
    LE bound f1 ->
    LE bound f2 ->
    DeclBoundTy bound t ->
    skelUSpine sig rt f1 env (eraseTy t) acc :~: skelUSpine sig rt f2 env (eraseTy t) acc
skelUSpineFuelIndep sig rt ls _ f1 f2 _ (TCon d) acc le1 le2 (DBCon lt) =
    skelUDeclFuelIndep sig rt ls d acc f1 f2 (ltLeTrans lt le1) (ltLeTrans lt le2)
skelUSpineFuelIndep sig rt ls bound f1 f2 env (TApp f a) acc le1 le2 (DBApp df da) =
    case skelUFuelIndep sig rt ls bound f1 f2 env a le1 le2 da of
        Refl -> skelUSpineFuelIndep sig rt ls bound f1 f2 env f (skelUWith sig rt f1 env (eraseTy a) : acc) le1 le2 df
skelUSpineFuelIndep _ _ _ _ _ _ _ (TVar _) _ _ _ DBVar = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ TMatchability _ _ _ DBMatch = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ TMultiplicity _ _ _ DBMultiplicity = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ TMultOne _ _ _ DBMultOne = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ TMultMany _ _ _ DBMultMany = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TMultMul _ _) _ _ _ (DBMultMul _ _) = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TPrim _) _ _ _ DBPrim = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TArr _ _ _ _ _) _ _ _ (DBArr _ _ _ _) = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TPi _ _ _ _ _) _ _ _ (DBPi _ _ _) = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TAll _ _ (KTy _) _) _ _ _ (DBAllIdx _ _ _) = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TCoArr _ _ _) _ _ _ (DBCoArr _ _ _) = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TCoArrR _ _ _) _ _ _ (DBCoArrR _ _ _) = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ _ (DBPro _ _ _) = Refl
skelUSpineFuelIndep _ _ _ _ _ _ _ (TTm e) _ _ _ (DBTm nt) = case termEraseHead e nt of
    TEHVar _ -> Refl
    TEHLit -> Refl
    TEHLam -> Refl
    TEHPack -> Refl
    TEHOpen -> Refl
    TEHApp -> Refl
    TEHCon -> Refl
    TEHCase -> Refl
    TEHIntAdd -> Refl
    TEHCaseLit -> Refl
    TEHCaseR -> Refl
    TEHFix -> Refl
    TEHMultOne -> Refl
    TEHMultMany -> Refl
    TEHMultMul -> Refl
    TEHSize0 -> Refl
    TEHSizeUp -> Refl
    TEHSizeMax -> Refl
    TEHSizeFin -> Refl
    TEHSizeInfty -> Refl
    TEHAbsurd -> Refl

-- | Helper for 'skelUFuelIndep' at a declaration head @d@.
skelUDeclFuelIndep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (d :: Nat) (args :: List SkelTy) (f1 :: Nat) (f2 :: Nat) ->
    LTNat d f1 ->
    LTNat d f2 ->
    skelUDeclApp sig rt f1 d args :~: skelUDeclApp sig rt f2 d args
skelUDeclFuelIndep sig rt ls d args f1 f2 lt1 lt2 = case lookupDeclAtWitness sig d of
    DeclNotFound Refl -> Refl
    DeclFound ld Refl -> case lookupVal sig ld of
        Is (MkDecl _ _) -> Refl
        Is (MkNewDecl ks rep) -> case strictPosDeclAt d ls ld of
            SPDeclNew _ drep -> case f1 of
                Zero -> case lt1 of {}
                Succ f1' -> case f2 of
                    Zero -> case lt2 of {}
                    Succ f2' ->
                        skelUFuelIndep
                            sig
                            rt
                            ls
                            d
                            f1'
                            f2'
                            (revSkels (maskParamList SKMatch ks (rolesOf rt d) args))
                            rep
                            (invLTSucc' lt1)
                            (invLTSucc' lt2)
                            drep
        Is (MkFamilyDecl _ _ _) -> case strictPosDeclAt d ls ld of {}
        Is (MkCoDecl _ _) -> case strictPosDeclAt d ls ld of {}

-- | Fuel independence of 'uHeightWith' on erased declaration-bounded types.
uHeightFuelIndep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (bound :: Nat) (f1 :: Nat) (f2 :: Nat) (env :: List Nat) (t :: Ty) ->
    LE bound f1 ->
    LE bound f2 ->
    DeclBoundTy bound t ->
    uHeightWith sig rt f1 env (eraseTy t) :~: uHeightWith sig rt f2 env (eraseTy t)
uHeightFuelIndep _ _ _ _ _ _ _ _ _ _ DBVar = Refl
uHeightFuelIndep _ _ _ _ _ _ _ _ _ _ DBMatch = Refl
uHeightFuelIndep _ _ _ _ _ _ _ _ _ _ DBMultiplicity = Refl
uHeightFuelIndep _ _ _ _ _ _ _ _ _ _ DBMultOne = Refl
uHeightFuelIndep _ _ _ _ _ _ _ _ _ _ DBMultMany = Refl
uHeightFuelIndep _ _ _ _ _ _ _ _ _ _ (DBMultMul _ _) = Refl
uHeightFuelIndep _ _ _ _ _ _ _ _ _ _ DBPrim = Refl
uHeightFuelIndep sig rt ls bound f1 f2 env (TArr _ _ _ a b) le1 le2 (DBArr _ _ da db) =
    case uHeightFuelIndep sig rt ls bound f1 f2 env a le1 le2 da of
        Refl -> case uHeightWithDropShift sig rt f1 [] Zero env (eraseTy b) of
            Refl -> case uHeightWithDropShift sig rt f2 [] Zero env (eraseTy b) of
                Refl -> case uHeightFuelIndep sig rt ls bound f1 f2 env b le1 le2 db of
                    Refl -> Refl
uHeightFuelIndep sig rt ls bound f1 f2 env (TPi _ _ _ a b) le1 le2 (DBPi _ da db) =
    case uHeightFuelIndep sig rt ls bound f1 f2 env a le1 le2 da of
        Refl -> case uHeightFuelIndep sig rt ls bound f1 f2 (Zero : env) b le1 le2 db of
            Refl -> Refl
uHeightFuelIndep sig rt ls bound f1 f2 env (TAll _ _ (KTy _) b) le1 le2 (DBAllIdx _ _ db) =
    uHeightFuelIndep sig rt ls bound f1 f2 (Zero : env) b le1 le2 db
uHeightFuelIndep sig rt ls bound f1 f2 env (TCoArr _ _ b) le1 le2 (DBCoArr _ _ db) =
    uHeightFuelIndep sig rt ls bound f1 f2 (Zero : env) b le1 le2 db
uHeightFuelIndep sig rt ls bound f1 f2 env (TCoArrR _ _ b) le1 le2 (DBCoArrR _ _ db) =
    uHeightFuelIndep sig rt ls bound f1 f2 (Zero : env) b le1 le2 db
uHeightFuelIndep sig rt ls bound f1 f2 _ (TCon d) le1 le2 (DBCon lt) =
    uHeightDeclFuelIndep sig rt ls d [] f1 f2 (ltLeTrans lt le1) (ltLeTrans lt le2)
uHeightFuelIndep sig rt ls bound f1 f2 env (TApp f a) le1 le2 (DBApp df da) =
    case uHeightFuelIndep sig rt ls bound f1 f2 env a le1 le2 da of
        Refl -> uHeightSpineFuelIndep sig rt ls bound f1 f2 env f [uHeightWith sig rt f1 env (eraseTy a)] le1 le2 df
uHeightFuelIndep _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ (DBPro _ _ _) = Refl
uHeightFuelIndep _ _ _ _ _ _ _ (TTm e) _ _ (DBTm nt) = case termEraseHead e nt of
    TEHVar _ -> Refl
    TEHLit -> Refl
    TEHLam -> Refl
    TEHPack -> Refl
    TEHOpen -> Refl
    TEHApp -> Refl
    TEHCon -> Refl
    TEHCase -> Refl
    TEHIntAdd -> Refl
    TEHCaseLit -> Refl
    TEHCaseR -> Refl
    TEHFix -> Refl
    TEHMultOne -> Refl
    TEHMultMany -> Refl
    TEHMultMul -> Refl
    TEHSize0 -> Refl
    TEHSizeUp -> Refl
    TEHSizeMax -> Refl
    TEHSizeFin -> Refl
    TEHSizeInfty -> Refl
    TEHAbsurd -> Refl

-- | Helper for 'uHeightFuelIndep' along a 'TApp' spine.
uHeightSpineFuelIndep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (bound :: Nat) (f1 :: Nat) (f2 :: Nat) (env :: List Nat) (t :: Ty) (acc :: List Nat) ->
    LE bound f1 ->
    LE bound f2 ->
    DeclBoundTy bound t ->
    uHeightSpine sig rt f1 env (eraseTy t) acc :~: uHeightSpine sig rt f2 env (eraseTy t) acc
uHeightSpineFuelIndep sig rt ls _ f1 f2 _ (TCon d) acc le1 le2 (DBCon lt) =
    uHeightDeclFuelIndep sig rt ls d acc f1 f2 (ltLeTrans lt le1) (ltLeTrans lt le2)
uHeightSpineFuelIndep sig rt ls bound f1 f2 env (TApp f a) acc le1 le2 (DBApp df da) =
    case uHeightFuelIndep sig rt ls bound f1 f2 env a le1 le2 da of
        Refl -> uHeightSpineFuelIndep sig rt ls bound f1 f2 env f (uHeightWith sig rt f1 env (eraseTy a) : acc) le1 le2 df
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TVar _) _ _ _ DBVar = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ TMatchability _ _ _ DBMatch = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ TMultiplicity _ _ _ DBMultiplicity = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ TMultOne _ _ _ DBMultOne = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ TMultMany _ _ _ DBMultMany = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TMultMul _ _) _ _ _ (DBMultMul _ _) = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TPrim _) _ _ _ DBPrim = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TArr _ _ _ _ _) _ _ _ (DBArr _ _ _ _) = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TPi _ _ _ _ _) _ _ _ (DBPi _ _ _) = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TAll _ _ (KTy _) _) _ _ _ (DBAllIdx _ _ _) = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TCoArr _ _ _) _ _ _ (DBCoArr _ _ _) = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TCoArrR _ _ _) _ _ _ (DBCoArrR _ _ _) = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ _ (DBPro _ _ _) = Refl
uHeightSpineFuelIndep _ _ _ _ _ _ _ (TTm e) _ _ _ (DBTm nt) = case termEraseHead e nt of
    TEHVar _ -> Refl
    TEHLit -> Refl
    TEHLam -> Refl
    TEHPack -> Refl
    TEHOpen -> Refl
    TEHApp -> Refl
    TEHCon -> Refl
    TEHCase -> Refl
    TEHIntAdd -> Refl
    TEHCaseLit -> Refl
    TEHCaseR -> Refl
    TEHFix -> Refl
    TEHMultOne -> Refl
    TEHMultMany -> Refl
    TEHMultMul -> Refl
    TEHSize0 -> Refl
    TEHSizeUp -> Refl
    TEHSizeMax -> Refl
    TEHSizeFin -> Refl
    TEHSizeInfty -> Refl
    TEHAbsurd -> Refl

-- | Helper for 'uHeightFuelIndep' at a declaration head @d@.
uHeightDeclFuelIndep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (d :: Nat) (args :: List Nat) (f1 :: Nat) (f2 :: Nat) ->
    LTNat d f1 ->
    LTNat d f2 ->
    uHeightDecl sig rt f1 d args :~: uHeightDecl sig rt f2 d args
uHeightDeclFuelIndep sig rt ls d args f1 f2 lt1 lt2 = case lookupDeclAtWitness sig d of
    DeclNotFound Refl -> Refl
    DeclFound ld Refl -> case lookupVal sig ld of
        Is (MkDecl _ _) -> Refl
        Is (MkNewDecl ks rep) -> case strictPosDeclAt d ls ld of
            SPDeclNew _ drep -> case f1 of
                Zero -> case lt1 of {}
                Succ f1' -> case f2 of
                    Zero -> case lt2 of {}
                    Succ f2' ->
                        case uHeightFuelIndep
                            sig
                            rt
                            ls
                            d
                            f1'
                            f2'
                            (revNats (maskParamList Zero ks (rolesOf rt d) args))
                            rep
                            (invLTSucc' lt1)
                            (invLTSucc' lt2)
                            drep of
                            Refl -> Refl
        Is (MkFamilyDecl _ _ _) -> case strictPosDeclAt d ls ld of {}
        Is (MkCoDecl _ _) -> case strictPosDeclAt d ls ld of {}

--------------------------------------------------------------------------------
-- Contexts without KType variables & ValidU
--------------------------------------------------------------------------------

-- | Witness that context @g@ contains no 'EType KType' entries.
type NoTypeVarCtx :: List Entry -> Type
data NoTypeVarCtx g where
    NTVNil :: NoTypeVarCtx []
    NTVTypeIdx :: NoTypeVarCtx g -> NoTypeVarCtx (EType (KTy a) : g)
    NTVTerm :: NoTypeVarCtx g -> NoTypeVarCtx (ETerm a : g)
    NTVRet :: NoTypeVarCtx g -> NoTypeVarCtx (ERet a : g)
    NTVTypeR :: NoTypeVarCtx g -> NoTypeVarCtx (ETypeR a : g)
    NTVCoer :: NoTypeVarCtx g -> NoTypeVarCtx (ECoer t1 t2 : g)
    NTVCoerR :: NoTypeVarCtx g -> NoTypeVarCtx (ECoerR t1 t2 : g)

-- | Proof that a context entry is not @EType KType@.
type IsNotTypeK :: Entry -> Type
data IsNotTypeK en where
    INTIdx :: IsNotTypeK (EType (KTy a))
    INTTerm :: IsNotTypeK (ETerm a)
    INTRet :: IsNotTypeK (ERet a)
    INTTypeR :: IsNotTypeK (ETypeR a)
    INTCoer :: IsNotTypeK (ECoer t1 t2)
    INTCoerR :: IsNotTypeK (ECoerR t1 t2)

-- | Shifting preserves 'IsNotTypeK'.
shiftIsNotTypeK :: IsNotTypeK en -> IsNotTypeK (shiftEntry Zero en)
shiftIsNotTypeK INTIdx = INTIdx
shiftIsNotTypeK INTTerm = INTTerm
shiftIsNotTypeK INTRet = INTRet
shiftIsNotTypeK INTTypeR = INTTypeR
shiftIsNotTypeK INTCoer = INTCoer
shiftIsNotTypeK INTCoerR = INTCoerR

-- | Every entry looked up in a 'NoTypeVarCtx' satisfies 'IsNotTypeK'.
noTypeVarIsNotTypeK :: NoTypeVarCtx g -> LookupEntry g x en -> IsNotTypeK en
noTypeVarIsNotTypeK NTVNil l = case l of {}
noTypeVarIsNotTypeK (NTVTypeIdx _) EHere = INTIdx
noTypeVarIsNotTypeK (NTVTerm _) EHere = INTTerm
noTypeVarIsNotTypeK (NTVRet _) EHere = INTRet
noTypeVarIsNotTypeK (NTVTypeR _) EHere = INTTypeR
noTypeVarIsNotTypeK (NTVCoer _) EHere = INTCoer
noTypeVarIsNotTypeK (NTVCoerR _) EHere = INTCoerR
noTypeVarIsNotTypeK (NTVTypeIdx rest) (EThere l) = shiftIsNotTypeK (noTypeVarIsNotTypeK rest l)
noTypeVarIsNotTypeK (NTVTerm rest) (EThere l) = shiftIsNotTypeK (noTypeVarIsNotTypeK rest l)
noTypeVarIsNotTypeK (NTVRet rest) (EThere l) = shiftIsNotTypeK (noTypeVarIsNotTypeK rest l)
noTypeVarIsNotTypeK (NTVTypeR rest) (EThere l) = shiftIsNotTypeK (noTypeVarIsNotTypeK rest l)
noTypeVarIsNotTypeK (NTVCoer rest) (EThere l) = shiftIsNotTypeK (noTypeVarIsNotTypeK rest l)
noTypeVarIsNotTypeK (NTVCoerR rest) (EThere l) = shiftIsNotTypeK (noTypeVarIsNotTypeK rest l)

-- | A context with 'NoTypeVarCtx' cannot bind an 'EType KType' variable.
noTypeVarLookup :: NoTypeVarCtx g -> LookupEntry g x (EType KType) -> a
noTypeVarLookup ntv l = case noTypeVarIsNotTypeK ntv l of {}

{- | Valid erased Level-0 type shape (closed in 'KType' variables; any 'UVar'
occurs only in erased index, coercion, or phantom positions).
-}
type ValidU :: Sig -> RoleTable -> U -> Type
data ValidU sig rt u where
    VUMatch ::
        ValidU sig rt (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) Zero [])
    VUMult ::
        ValidU sig rt (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) Zero [])
    VUPrim ::
        Is p ->
        ValidU sig rt (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) (primTypeTag p) [])
    VUArr ::
        Is a ->
        Is b ->
        ValidU sig rt a ->
        ValidU sig rt b ->
        ValidU sig rt (UNode (Succ Zero) d [vis, mf, mp, a, UBind b])
    VUBox ::
        Is b ->
        ValidU sig rt b ->
        ValidU sig rt (UNode (Succ (Succ Zero)) d [mf, UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) kargs, UBind b])
    VUCoArr ::
        Is b ->
        ValidU sig rt b ->
        ValidU sig rt (UNode (Succ (Succ (Succ (Succ Zero)))) Zero [t1, t2, UBind b])
    VUCoArrR ::
        Is b ->
        ValidU sig rt b ->
        ValidU sig rt (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero [t1, t2, UBind b])
    VUDecl ::
        Is d ->
        Is as ->
        Lookup sig d (MkDecl ks cs) ->
        ValidUArgs sig rt ks (rolesOf rt d) as ->
        ValidU sig rt (uConApp d as)
    VUNew ::
        Is d ->
        Is as ->
        Lookup sig d (MkNewDecl ks rep) ->
        ValidUArgs sig rt ks (rolesOf rt d) as ->
        ValidU sig rt (uConApp d as)

-- | Argument list witness for 'VUDecl' and 'VUNew'.
type ValidUArgs :: Sig -> RoleTable -> List Kind -> List Role -> List U -> Type
data ValidUArgs sig rt ks rs as where
    VUANil :: ValidUArgs sig rt [] [] []
    VUAKept ::
        Is a ->
        keepParam k r :~: True ->
        ValidU sig rt a ->
        ValidUArgs sig rt ks rs as ->
        ValidUArgs sig rt (k : ks) (r : rs) (a : as)
    VUADrop ::
        keepParam k r :~: False ->
        ValidUArgs sig rt ks rs as ->
        ValidUArgs sig rt (k : ks) (r : rs) (a : as)

-- | Shift a 'ValidU' derivation at cutoff @c@.
validUShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) ->
    ValidU sig rt u ->
    ValidU sig rt (shiftU c u)
validUShift _ _ _ VUMatch = VUMatch
validUShift _ _ _ VUMult = VUMult
validUShift _ _ _ (VUPrim (Is p)) = VUPrim (Is p)
validUShift sig rt c (VUArr (Is a) (Is b) va vb) =
    VUArr (Is (shiftU c a)) (Is (shiftU (Succ c) b)) (validUShift sig rt c va) (validUShift sig rt (Succ c) vb)
validUShift sig rt c (VUBox (Is b) vb) =
    VUBox (Is (shiftU (Succ c) b)) (validUShift sig rt (Succ c) vb)
validUShift sig rt c (VUCoArr (Is b) vb) =
    VUCoArr (Is (shiftU (Succ c) b)) (validUShift sig rt (Succ c) vb)
validUShift sig rt c (VUCoArrR (Is b) vb) =
    VUCoArrR (Is (shiftU (Succ c) b)) (validUShift sig rt (Succ c) vb)
validUShift sig rt c (VUDecl (Is d) (Is as) ld vargs) =
    case shiftApplyTyU c (UNode Zero d []) as of
        Refl -> VUDecl (Is d) (Is (shiftUs c as)) ld (validUArgsShift sig rt c vargs)
validUShift sig rt c (VUNew (Is d) (Is as) ld vargs) =
    case shiftApplyTyU c (UNode Zero d []) as of
        Refl -> VUNew (Is d) (Is (shiftUs c as)) ld (validUArgsShift sig rt c vargs)

-- | Shift 'ValidUArgs' at cutoff @c@.
validUArgsShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (c :: Nat) ->
    ValidUArgs sig rt ks rs as ->
    ValidUArgs sig rt ks rs (shiftUs c as)
validUArgsShift _ _ _ VUANil = VUANil
validUArgsShift sig rt c (VUAKept (Is a) eq va rest) =
    VUAKept (Is (shiftU c a)) eq (validUShift sig rt c va) (validUArgsShift sig rt c rest)
validUArgsShift sig rt c (VUADrop eq rest) =
    VUADrop eq (validUArgsShift sig rt c rest)

-- | Substitute any erased term @s@ at cutoff @c@ into a 'ValidU' derivation.
validUSubst ::
    foreach (c :: Nat) (s :: U) ->
    ValidU sig rt u ->
    ValidU sig rt (substU c s u)
validUSubst _ _ VUMatch = VUMatch
validUSubst _ _ VUMult = VUMult
validUSubst _ _ (VUPrim (Is p)) = VUPrim (Is p)
validUSubst c s (VUArr (Is a) (Is b) va vb) =
    VUArr (Is (substU c s a)) (Is (substU (Succ c) (shiftU Zero s) b)) (validUSubst c s va) (validUSubst (Succ c) (shiftU Zero s) vb)
validUSubst c s (VUBox (Is b) vb) =
    VUBox (Is (substU (Succ c) (shiftU Zero s) b)) (validUSubst (Succ c) (shiftU Zero s) vb)
validUSubst c s (VUCoArr (Is b) vb) =
    VUCoArr (Is (substU (Succ c) (shiftU Zero s) b)) (validUSubst (Succ c) (shiftU Zero s) vb)
validUSubst c s (VUCoArrR (Is b) vb) =
    VUCoArrR (Is (substU (Succ c) (shiftU Zero s) b)) (validUSubst (Succ c) (shiftU Zero s) vb)
validUSubst c s (VUDecl (Is d) (Is as) ld vargs) =
    case substApplyTyU c s (UNode Zero d []) as of
        Refl -> VUDecl (Is d) (Is (substUs c s as)) ld (validUArgsSubst c s vargs)
validUSubst c s (VUNew (Is d) (Is as) ld vargs) =
    case substApplyTyU c s (UNode Zero d []) as of
        Refl -> VUNew (Is d) (Is (substUs c s as)) ld (validUArgsSubst c s vargs)

-- | Substitute any erased term @s@ at cutoff @c@ into 'ValidUArgs'.
validUArgsSubst ::
    foreach (c :: Nat) (s :: U) ->
    ValidUArgs sig rt ks rs as ->
    ValidUArgs sig rt ks rs (substUs c s as)
validUArgsSubst _ _ VUANil = VUANil
validUArgsSubst c s (VUAKept (Is a) eq va rest) =
    VUAKept (Is (substU c s a)) eq (validUSubst c s va) (validUArgsSubst c s rest)
validUArgsSubst c s (VUADrop eq rest) =
    VUADrop eq (validUArgsSubst c s rest)

-- | Helper: shifting 'ValidUArgs' preserves 'keepParamList' on 'skelUsWith'.
skelUShiftKeep ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (env :: List SkelTy) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    keepParamList ks rs (skelUsWith sig rt fuel env (shiftUs c as))
        :~: keepParamList ks rs (skelUsWith sig rt fuel env as)
skelUShiftKeep _ _ _ _ _ [] [] [] VUANil = Refl
skelUShiftKeep sig rt fuel c env (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case skelUShift sig rt fuel c env va of
            Refl -> case skelUShiftKeep sig rt fuel c env ks rs as rest of
                Refl -> Refl
skelUShiftKeep sig rt fuel c env (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> skelUShiftKeep sig rt fuel c env ks rs as rest

-- | Helper: shifting 'ValidUArgs' preserves 'maskParamList' on 'skelUsWith'.
skelUShiftMask ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (env :: List SkelTy) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    maskParamList SKMatch ks rs (skelUsWith sig rt fuel env (shiftUs c as))
        :~: maskParamList SKMatch ks rs (skelUsWith sig rt fuel env as)
skelUShiftMask _ _ _ _ _ [] [] [] VUANil = Refl
skelUShiftMask sig rt fuel c env (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case skelUShift sig rt fuel c env va of
            Refl -> case skelUShiftMask sig rt fuel c env ks rs as rest of
                Refl -> Refl
skelUShiftMask sig rt fuel c env (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> case skelUShiftMask sig rt fuel c env ks rs as rest of
            Refl -> Refl

-- | Shifting a 'ValidU' term preserves 'skelUWith' under any environment @env@.
skelUShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (env :: List SkelTy) ->
    ValidU sig rt u ->
    skelUWith sig rt fuel env (shiftU c u) :~: skelUWith sig rt fuel env u
skelUShift _ _ _ _ _ VUMatch = Refl
skelUShift _ _ _ _ _ VUMult = Refl
skelUShift _ _ _ _ _ (VUPrim _) = Refl
skelUShift sig rt fuel c env (VUArr _ _ va vb) =
    case skelUShift sig rt fuel c env va of
        Refl -> case skelUShift sig rt fuel (Succ c) (SKMatch : env) vb of
            Refl -> Refl
skelUShift sig rt fuel c env (VUBox _ vb) =
    case skelUShift sig rt fuel (Succ c) (SKMatch : env) vb of
        Refl -> Refl
skelUShift sig rt fuel c env (VUCoArr _ vb) =
    case skelUShift sig rt fuel (Succ c) (SKMatch : env) vb of
        Refl -> Refl
skelUShift sig rt fuel c env (VUCoArrR _ vb) =
    case skelUShift sig rt fuel (Succ c) (SKMatch : env) vb of
        Refl -> Refl
skelUShift sig rt fuel c env (VUDecl (Is d) (Is as) ld vargs) =
    case shiftApplyTyU c (UNode Zero d []) as of
        Refl -> case skelUConApp sig rt fuel env d (shiftUs c as) of
            Refl -> case skelUConApp sig rt fuel env d as of
                Refl -> case lookupDeclAtSound sig ld of
                    Refl -> case lookupVal sig ld of
                        Is (MkDecl ks _) -> case skelUShiftKeep sig rt fuel c env ks (rolesOf rt d) as vargs of
                            Refl -> Refl
skelUShift sig rt fuel c env (VUNew (Is d) (Is as) ld vargs) =
    case shiftApplyTyU c (UNode Zero d []) as of
        Refl -> case skelUConApp sig rt fuel env d (shiftUs c as) of
            Refl -> case skelUConApp sig rt fuel env d as of
                Refl -> case lookupDeclAtSound sig ld of
                    Refl -> case lookupVal sig ld of
                        Is (MkNewDecl ks _) -> case fuel of
                            Zero -> Refl
                            Succ _ -> case skelUShiftMask sig rt fuel c env ks (rolesOf rt d) as vargs of
                                Refl -> Refl

-- | Helper: shifting 'ValidUArgs' preserves 'keepParamList' on 'uHeightUs'.
uHeightShiftKeep ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (env :: List Nat) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    keepParamList ks rs (uHeightUs sig rt fuel env (shiftUs c as))
        :~: keepParamList ks rs (uHeightUs sig rt fuel env as)
uHeightShiftKeep _ _ _ _ _ [] [] [] VUANil = Refl
uHeightShiftKeep sig rt fuel c env (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case uHeightShift sig rt fuel c env va of
            Refl -> case uHeightShiftKeep sig rt fuel c env ks rs as rest of
                Refl -> Refl
uHeightShiftKeep sig rt fuel c env (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> uHeightShiftKeep sig rt fuel c env ks rs as rest

-- | Helper: shifting 'ValidUArgs' preserves 'maskParamList' on 'uHeightUs'.
uHeightShiftMask ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (env :: List Nat) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    maskParamList Zero ks rs (uHeightUs sig rt fuel env (shiftUs c as))
        :~: maskParamList Zero ks rs (uHeightUs sig rt fuel env as)
uHeightShiftMask _ _ _ _ _ [] [] [] VUANil = Refl
uHeightShiftMask sig rt fuel c env (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case uHeightShift sig rt fuel c env va of
            Refl -> case uHeightShiftMask sig rt fuel c env ks rs as rest of
                Refl -> Refl
uHeightShiftMask sig rt fuel c env (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> case uHeightShiftMask sig rt fuel c env ks rs as rest of
            Refl -> Refl

-- | Shifting a 'ValidU' term preserves 'uHeightWith' under any environment @env@.
uHeightShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (env :: List Nat) ->
    ValidU sig rt u ->
    uHeightWith sig rt fuel env (shiftU c u) :~: uHeightWith sig rt fuel env u
uHeightShift _ _ _ _ _ VUMatch = Refl
uHeightShift _ _ _ _ _ VUMult = Refl
uHeightShift _ _ _ _ _ (VUPrim _) = Refl
uHeightShift sig rt fuel c env (VUArr _ _ va vb) =
    case uHeightShift sig rt fuel c env va of
        Refl -> case uHeightShift sig rt fuel (Succ c) (Zero : env) vb of
            Refl -> Refl
uHeightShift sig rt fuel c env (VUBox _ vb) = uHeightShift sig rt fuel (Succ c) (Zero : env) vb
uHeightShift sig rt fuel c env (VUCoArr _ vb) = uHeightShift sig rt fuel (Succ c) (Zero : env) vb
uHeightShift sig rt fuel c env (VUCoArrR _ vb) = uHeightShift sig rt fuel (Succ c) (Zero : env) vb
uHeightShift sig rt fuel c env (VUDecl (Is d) (Is as) ld vargs) =
    case shiftApplyTyU c (UNode Zero d []) as of
        Refl -> case uHeightConApp sig rt fuel env d (shiftUs c as) of
            Refl -> case uHeightConApp sig rt fuel env d as of
                Refl -> case lookupDeclAtSound sig ld of
                    Refl -> case lookupVal sig ld of
                        Is (MkDecl ks _) -> case uHeightShiftKeep sig rt fuel c env ks (rolesOf rt d) as vargs of
                            Refl -> Refl
uHeightShift sig rt fuel c env (VUNew (Is d) (Is as) ld vargs) =
    case shiftApplyTyU c (UNode Zero d []) as of
        Refl -> case uHeightConApp sig rt fuel env d (shiftUs c as) of
            Refl -> case uHeightConApp sig rt fuel env d as of
                Refl -> case lookupDeclAtSound sig ld of
                    Refl -> case lookupVal sig ld of
                        Is (MkNewDecl ks _) -> case fuel of
                            Zero -> Refl
                            Succ _ -> case uHeightShiftMask sig rt fuel c env ks (rolesOf rt d) as vargs of
                                Refl -> Refl

-- | Helper: substituting into 'ValidUArgs' preserves 'keepParamList' on 'skelUsWith'.
skelUSubstKeep ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (s :: U) (env :: List SkelTy) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    keepParamList ks rs (skelUsWith sig rt fuel env (substUs c s as))
        :~: keepParamList ks rs (skelUsWith sig rt fuel env as)
skelUSubstKeep _ _ _ _ _ _ [] [] [] VUANil = Refl
skelUSubstKeep sig rt fuel c s env (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case skelUSubst sig rt fuel c s env va of
            Refl -> case skelUSubstKeep sig rt fuel c s env ks rs as rest of
                Refl -> Refl
skelUSubstKeep sig rt fuel c s env (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> skelUSubstKeep sig rt fuel c s env ks rs as rest

-- | Helper: substituting into 'ValidUArgs' preserves 'maskParamList' on 'skelUsWith'.
skelUSubstMask ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (s :: U) (env :: List SkelTy) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    maskParamList SKMatch ks rs (skelUsWith sig rt fuel env (substUs c s as))
        :~: maskParamList SKMatch ks rs (skelUsWith sig rt fuel env as)
skelUSubstMask _ _ _ _ _ _ [] [] [] VUANil = Refl
skelUSubstMask sig rt fuel c s env (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case skelUSubst sig rt fuel c s env va of
            Refl -> case skelUSubstMask sig rt fuel c s env ks rs as rest of
                Refl -> Refl
skelUSubstMask sig rt fuel c s env (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> case skelUSubstMask sig rt fuel c s env ks rs as rest of
            Refl -> Refl

-- | Substituting any 'U' into a 'ValidU' term preserves 'skelUWith' under any environment @env@.
skelUSubst ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (c :: Nat) (s :: U) (env :: List SkelTy) ->
    ValidU sig rt u ->
    skelUWith sig rt fuel env (substU c s u) :~: skelUWith sig rt fuel env u
skelUSubst _ _ _ _ _ _ VUMatch = Refl
skelUSubst _ _ _ _ _ _ VUMult = Refl
skelUSubst _ _ _ _ _ _ (VUPrim _) = Refl
skelUSubst sig rt fuel c s env (VUArr _ _ va vb) =
    case skelUSubst sig rt fuel c s env va of
        Refl -> case skelUSubst sig rt fuel (Succ c) (shiftU Zero s) (SKMatch : env) vb of
            Refl -> Refl
skelUSubst sig rt fuel c s env (VUBox _ vb) =
    case skelUSubst sig rt fuel (Succ c) (shiftU Zero s) (SKMatch : env) vb of
        Refl -> Refl
skelUSubst sig rt fuel c s env (VUCoArr _ vb) =
    case skelUSubst sig rt fuel (Succ c) (shiftU Zero s) (SKMatch : env) vb of
        Refl -> Refl
skelUSubst sig rt fuel c s env (VUCoArrR _ vb) =
    case skelUSubst sig rt fuel (Succ c) (shiftU Zero s) (SKMatch : env) vb of
        Refl -> Refl
skelUSubst sig rt fuel c s env (VUDecl (Is d) (Is as) ld vargs) =
    case substApplyTyU c s (UNode Zero d []) as of
        Refl -> case skelUConApp sig rt fuel env d (substUs c s as) of
            Refl -> case skelUConApp sig rt fuel env d as of
                Refl -> case lookupDeclAtSound sig ld of
                    Refl -> case lookupVal sig ld of
                        Is (MkDecl ks _) -> case skelUSubstKeep sig rt fuel c s env ks (rolesOf rt d) as vargs of
                            Refl -> Refl
skelUSubst sig rt fuel c s env (VUNew (Is d) (Is as) ld vargs) =
    case substApplyTyU c s (UNode Zero d []) as of
        Refl -> case skelUConApp sig rt fuel env d (substUs c s as) of
            Refl -> case skelUConApp sig rt fuel env d as of
                Refl -> case lookupDeclAtSound sig ld of
                    Refl -> case lookupVal sig ld of
                        Is (MkNewDecl ks _) -> case fuel of
                            Zero -> Refl
                            Succ _ -> case skelUSubstMask sig rt fuel c s env ks (rolesOf rt d) as vargs of
                                Refl -> Refl

-- | Every 'ValidU' derivation is also environment-independent under 'skelUWith'.
skelUEnvIndep ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env1 :: List SkelTy) (env2 :: List SkelTy) ->
    ValidU sig rt u ->
    skelUWith sig rt fuel env1 u :~: skelUWith sig rt fuel env2 u
skelUEnvIndep _ _ _ _ _ VUMatch = Refl
skelUEnvIndep _ _ _ _ _ VUMult = Refl
skelUEnvIndep _ _ _ _ _ (VUPrim _) = Refl
skelUEnvIndep sig rt fuel env1 env2 (VUArr _ _ va vb) =
    case skelUEnvIndep sig rt fuel env1 env2 va of
        Refl -> case skelUEnvIndep sig rt fuel (SKMatch : env1) (SKMatch : env2) vb of
            Refl -> Refl
skelUEnvIndep sig rt fuel env1 env2 (VUBox _ vb) =
    case skelUEnvIndep sig rt fuel (SKMatch : env1) (SKMatch : env2) vb of
        Refl -> Refl
skelUEnvIndep sig rt fuel env1 env2 (VUCoArr _ vb) =
    case skelUEnvIndep sig rt fuel (SKMatch : env1) (SKMatch : env2) vb of
        Refl -> Refl
skelUEnvIndep sig rt fuel env1 env2 (VUCoArrR _ vb) =
    case skelUEnvIndep sig rt fuel (SKMatch : env1) (SKMatch : env2) vb of
        Refl -> Refl
skelUEnvIndep sig rt fuel env1 env2 (VUDecl (Is d) (Is as) ld vargs) =
    case skelUConApp sig rt fuel env1 d as of
        Refl -> case skelUConApp sig rt fuel env2 d as of
            Refl -> case lookupDeclAtSound sig ld of
                Refl -> case lookupVal sig ld of
                    Is (MkDecl ks _) -> case skelUEnvIndepKeep sig rt fuel env1 env2 ks (rolesOf rt d) as vargs of
                        Refl -> Refl
skelUEnvIndep sig rt fuel env1 env2 (VUNew (Is d) (Is as) ld vargs) =
    case skelUConApp sig rt fuel env1 d as of
        Refl -> case skelUConApp sig rt fuel env2 d as of
            Refl -> case lookupDeclAtSound sig ld of
                Refl -> case lookupVal sig ld of
                    Is (MkNewDecl ks _) -> case fuel of
                        Zero -> Refl
                        Succ _ -> case skelUEnvIndepMask sig rt fuel env1 env2 ks (rolesOf rt d) as vargs of
                            Refl -> Refl

-- | Helper for 'skelUEnvIndep' on 'keepParamList'.
skelUEnvIndepKeep ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env1 :: List SkelTy) (env2 :: List SkelTy) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    keepParamList ks rs (skelUsWith sig rt fuel env1 as)
        :~: keepParamList ks rs (skelUsWith sig rt fuel env2 as)
skelUEnvIndepKeep _ _ _ _ _ [] [] [] VUANil = Refl
skelUEnvIndepKeep sig rt fuel env1 env2 (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case skelUEnvIndep sig rt fuel env1 env2 va of
            Refl -> case skelUEnvIndepKeep sig rt fuel env1 env2 ks rs as rest of
                Refl -> Refl
skelUEnvIndepKeep sig rt fuel env1 env2 (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> skelUEnvIndepKeep sig rt fuel env1 env2 ks rs as rest

-- | Helper for 'skelUEnvIndep' on 'maskParamList'.
skelUEnvIndepMask ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env1 :: List SkelTy) (env2 :: List SkelTy) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    maskParamList SKMatch ks rs (skelUsWith sig rt fuel env1 as)
        :~: maskParamList SKMatch ks rs (skelUsWith sig rt fuel env2 as)
skelUEnvIndepMask _ _ _ _ _ [] [] [] VUANil = Refl
skelUEnvIndepMask sig rt fuel env1 env2 (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case skelUEnvIndep sig rt fuel env1 env2 va of
            Refl -> case skelUEnvIndepMask sig rt fuel env1 env2 ks rs as rest of
                Refl -> Refl
skelUEnvIndepMask sig rt fuel env1 env2 (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> case skelUEnvIndepMask sig rt fuel env1 env2 ks rs as rest of
            Refl -> Refl

-- | Convert a 'LogicalKArgs' derivation into 'ValidUArgs' given 'RoleKinds'.
logicalKArgsToValidU ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (ts :: List Ty) (ks :: List Kind) (rs :: List Role) ->
    NoTypeVarCtx g ->
    RoleKinds rt rs ks rsRev ->
    LogicalKArgs sig g ts ks env ->
    ValidUArgs sig rt ks rs (eraseTys ts)
logicalKArgsToValidU _ _ _ [] [] [] _ RKNil LKArgsNil = VUANil
logicalKArgsToValidU sig rt rsig (t : ts) (KType : ks) (r : rs) ntv (RKCons _ rk) (LKArgsType kt rest) =
    case r of
        RPhant -> VUADrop Refl (logicalKArgsToValidU sig rt rsig ts ks rs ntv rk rest)
        RRep -> VUAKept (Is (eraseTy t)) Refl (logicalKindToValidU sig rt rsig t ntv kt) (logicalKArgsToValidU sig rt rsig ts ks rs ntv rk rest)
        RNom -> VUAKept (Is (eraseTy t)) Refl (logicalKindToValidU sig rt rsig t ntv kt) (logicalKArgsToValidU sig rt rsig ts ks rs ntv rk rest)
logicalKArgsToValidU sig rt rsig (_ : ts) (KTy _ : ks) (r : rs) ntv (RKCons _ rk) (LKArgsIdx _ rest) =
    case r of
        RPhant -> VUADrop Refl (logicalKArgsToValidU sig rt rsig ts ks rs ntv rk rest)
        RRep -> VUADrop Refl (logicalKArgsToValidU sig rt rsig ts ks rs ntv rk rest)
        RNom -> VUADrop Refl (logicalKArgsToValidU sig rt rsig ts ks rs ntv rk rest)

-- | Convert any Level-0 'LogicalKind' derivation in a 'NoTypeVarCtx' into 'ValidU'.
logicalKindToValidU ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (t :: Ty) ->
    NoTypeVarCtx g ->
    LogicalKind sig g L0 t k ->
    ValidU sig rt (eraseTy t)
logicalKindToValidU _ _ _ _ ntv (LKVarT l) = noTypeVarLookup ntv l
logicalKindToValidU _ _ _ _ _ LKMatchability = VUMatch
logicalKindToValidU _ _ _ _ _ LKMultiplicity = VUMult
logicalKindToValidU _ _ _ (TPrim p) _ LKPrim = VUPrim (Is p)
logicalKindToValidU sig rt rsig (TArr _ _ _ a (TPrim p)) ntv (LKArrPrim _ _ ka) =
    VUArr
        (Is (eraseTy a))
        (Is (shiftU Zero (eraseTy (TPrim p))))
        (logicalKindToValidU sig rt rsig a ntv ka)
        (VUPrim (Is p))
logicalKindToValidU sig rt rsig (TArr _ _ _ a b) ntv (LKArr _ _ ka kb) =
    VUArr
        (Is (eraseTy a))
        (Is (shiftU Zero (eraseTy b)))
        (logicalKindToValidU sig rt rsig a ntv ka)
        (validUShift sig rt Zero (logicalKindToValidU sig rt rsig b ntv kb))
logicalKindToValidU sig rt rsig (TPi _ _ _ a b) ntv (LKPi _ _ ka kb) =
    VUArr
        (Is (eraseTy a))
        (Is (eraseTy b))
        (logicalKindToValidU sig rt rsig a ntv ka)
        (logicalKindToValidU sig rt rsig b (NTVRet ntv) kb)
logicalKindToValidU sig rt rsig (TAll _ _ k b) ntv (LKAllIdx _ lwik kb) = case k of
    KTy _ -> VUBox (Is (eraseTy b)) (logicalKindToValidU sig rt rsig b (NTVTypeIdx ntv) kb)
    KType -> case lwik of {}
    KUnboxed _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
logicalKindToValidU sig rt rsig (TCoArr _ _ b) ntv (LKCoArr _ _ kb) =
    VUCoArr (Is (eraseTy b)) (logicalKindToValidU sig rt rsig b (NTVCoer ntv) kb)
logicalKindToValidU sig rt rsig (TCoArrR _ _ b) ntv (LKCoArrR _ _ kb) =
    VUCoArrR (Is (eraseTy b)) (logicalKindToValidU sig rt rsig b (NTVCoerR ntv) kb)
logicalKindToValidU sig rt rsig _ ntv (LKConApp (Is d) (Is ts) ld lka) =
    case eraseTConApp d ts of
        Refl -> case lookupVal sig ld of
            Is (MkDecl ks _) -> case rolesDeclAt rsig ld of
                RolesDeclAt lr rk _ -> case rolesOfLookup rt lr of
                    Refl ->
                        VUDecl (Is d) (Is (eraseTys ts)) ld (logicalKArgsToValidU sig rt rsig ts ks (rolesOf rt d) ntv rk lka)
            Is (MkNewDecl ks _) -> case rolesNewAt rsig ld of
                RolesNewAt lr rk _ -> case rolesOfLookup rt lr of
                    Refl ->
                        VUNew (Is d) (Is (eraseTys ts)) ld (logicalKArgsToValidU sig rt rsig ts ks (rolesOf rt d) ntv rk lka)
            Is (MkFamilyDecl _ _ _) -> case (Refl :: False :~: True) of {}
            Is (MkCoDecl _ _) -> case (Refl :: False :~: True) of {}

-- | Shifting an 'L0' type in a 'NoTypeVarCtx' preserves 'skel0'.
skelShift ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (c :: Nat) (t :: Ty) ->
    NoTypeVarCtx g ->
    LogicalKind sig g L0 t k ->
    skel0 sig rt (shiftTy c t) :~: skel0 sig rt t
skelShift sig rt rsig c t ntv kt =
    case eraseShiftTy c t of
        Refl -> skelUShift sig rt (lenSig sig) c [] (logicalKindToValidU sig rt rsig t ntv kt)

-- | Substituting a retained term into an 'L0' codomain preserves 'skel0'.
skelSubstIndex ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (e :: Expr) (b :: Ty) ->
    NoTypeVarCtx (ERet a : g) ->
    LogicalKind sig (ERet a : g) L0 b k ->
    skel0 sig rt (instTm b e) :~: skel0 sig rt b
skelSubstIndex sig rt rsig e b ntv kb =
    case eraseInstTm b e of
        Refl -> skelUSubst sig rt (lenSig sig) Zero (eraseTy (TTm e)) [] (logicalKindToValidU sig rt rsig b ntv kb)

-- | Substituting an index type into an 'L0' body preserves 'skel0'.
skelSubstIdxTy ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (idx :: Ty) (b :: Ty) ->
    NoTypeVarCtx (EType (KTy a) : g) ->
    LogicalKind sig (EType (KTy a) : g) L0 b k ->
    skel0 sig rt (instTy b idx) :~: skel0 sig rt b
skelSubstIdxTy sig rt rsig idx b ntv kb =
    case eraseInstTy b idx of
        Refl -> skelUSubst sig rt (lenSig sig) Zero (eraseTy idx) [] (logicalKindToValidU sig rt rsig b ntv kb)

-- | Substituting a nominal coercion into an 'L0' body preserves 'skel0'.
skelSubstCo ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (co :: Co) (b :: Ty) ->
    NoTypeVarCtx (ECoer t1 t2 : g) ->
    LogicalKind sig (ECoer t1 t2 : g) L0 b k ->
    skel0 sig rt (instCo b co) :~: skel0 sig rt b
skelSubstCo sig rt rsig co b ntv kb =
    case eraseInstCo b co of
        Refl ->
            skelUSubst
                sig
                rt
                (lenSig sig)
                Zero
                (eraseTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                []
                (logicalKindToValidU sig rt rsig b ntv kb)

-- | Substituting a representational coercion into an 'L0' body preserves 'skel0'.
skelSubstRCo ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (rco :: RCo) (b :: Ty) ->
    NoTypeVarCtx (ECoerR t1 t2 : g) ->
    LogicalKind sig (ECoerR t1 t2 : g) L0 b k ->
    skel0 sig rt (instRCo b rco) :~: skel0 sig rt b
skelSubstRCo sig rt rsig rco b ntv kb =
    case eraseInstRCo b rco of
        Refl ->
            skelUSubst
                sig
                rt
                (lenSig sig)
                Zero
                (eraseTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                []
                (logicalKindToValidU sig rt rsig b ntv kb)

-- | 'skelU0' of an algebraic datatype application @uConApp d as@.
validUConAppEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) ->
    Lookup sig d (MkDecl ks cs) ->
    skelU0 sig rt (uConApp d as) :~: SKCon d (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] as))
validUConAppEq sig rt d as ld =
    case skelUConApp sig rt (lenSig sig) [] d as of
        Refl -> case lookupDeclAtSound sig ld of
            Refl -> Refl

--------------------------------------------------------------------------------
-- Newtype unfolding on ValidU via SubstEnvU
--------------------------------------------------------------------------------

-- | Witness that a context entry and role are dropped (not a kept 'KType' parameter).
type DropEntry :: Entry -> Role -> Type
data DropEntry en r where
    DEPhant :: DropEntry (EType KType) RPhant
    DEIdx :: DropEntry (EType (KTy a)) r
    DERet :: DropEntry (ERet a) r
    DETerm :: DropEntry (ETerm a) r
    DECoer :: DropEntry (ECoer t1 t2) r
    DECoerR :: DropEntry (ECoerR t1 t2) r
    DETypeR :: DropEntry (ETypeR a) r

-- | Parameter substitution environment tracking 'ValidU', 'skelU0', and 'uHeight0' simultaneously.
type SubstEnvU :: Sig -> RoleTable -> List Entry -> List Role -> List U -> List SkelTy -> List Nat -> Type
data SubstEnvU sig rt g rs us skels heights where
    SEUNil :: SubstEnvU sig rt [] [] [] [] []
    SEUKept ::
        Is u ->
        ValidU sig rt u ->
        skelU0 sig rt u :~: sk ->
        uHeight0 sig rt u :~: h ->
        SubstEnvU sig rt g rs us skels heights ->
        SubstEnvU sig rt (EType KType : g) (r : rs) (u : us) (sk : skels) (h : heights)
    SEUDrop ::
        DropEntry en r ->
        SubstEnvU sig rt g rs us skels heights ->
        SubstEnvU sig rt (en : g) (r : rs) (u : us) (SKMatch : skels) (Zero : heights)

-- | Shift every kept entry of a 'SubstEnvU' at index 0 (for stepping under 'UBind').
shiftSubstEnvU ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    SubstEnvU sig rt g rs us skels heights ->
    SubstEnvU sig rt g rs (shiftUs Zero us) skels heights
shiftSubstEnvU _ _ SEUNil = SEUNil
shiftSubstEnvU sig rt (SEUKept (Is u) vu eqSk eqH rest) =
    SEUKept
        (Is (shiftU Zero u))
        (validUShift sig rt Zero vu)
        (case skelUShift sig rt (lenSig sig) Zero [] vu of Refl -> eqSk)
        (case uHeightShift sig rt (lenSig sig) Zero [] vu of Refl -> eqH)
        (shiftSubstEnvU sig rt rest)
shiftSubstEnvU sig rt (SEUDrop de rest) = SEUDrop de (shiftSubstEnvU sig rt rest)

-- | Result of looking up a kept 'KType' variable in 'SubstEnvU'.
data SubstEnvHit (sig :: Sig) (rt :: RoleTable) (u :: U) (sk :: SkelTy) (h :: Nat) where
    SubstEnvHit ::
        Is u ->
        ValidU sig rt u ->
        skelU0 sig rt u :~: sk ->
        uHeight0 sig rt u :~: h ->
        SubstEnvHit sig rt u sk h

{- | Look up a 'KType' variable with role @>= RRep@ in 'SubstEnvU'.
| Classification of an entry looked up in 'SubstEnvU'.
-}
type SubstEntryInfo :: Sig -> RoleTable -> Entry -> U -> SkelTy -> Nat -> Type
data SubstEntryInfo sig rt en u sk h where
    SEIType :: SubstEnvHit sig rt u sk h -> SubstEntryInfo sig rt (EType KType) u sk h
    SEIOther :: IsNotTypeK en -> SubstEntryInfo sig rt en u sk h

-- | Shifting preserves 'SubstEntryInfo'.
shiftSubstEntryInfo ::
    SubstEntryInfo sig rt en u sk h ->
    SubstEntryInfo sig rt (shiftEntry Zero en) u sk h
shiftSubstEntryInfo (SEIType hit) = SEIType hit
shiftSubstEntryInfo (SEIOther ntk) = SEIOther (shiftIsNotTypeK ntk)

-- | Look up any entry in 'SubstEnvU', classifying it as 'EType KType' or non-'KType'.
lookupSubstEnvInfo ::
    LookupEntry g x en ->
    Lookup rs x r ->
    RoleGe r RRep ->
    SubstEnvU sig rt g rs us skels heights ->
    SubstEntryInfo sig rt en (nthU us x) (nthSkel skels x) (nthNat heights x)
lookupSubstEnvInfo EHere LHere _ (SEUKept iu vu eqSk eqH _) = SEIType (SubstEnvHit iu vu eqSk eqH)
lookupSubstEnvInfo EHere LHere rge (SEUDrop dd _) = case dd of
    DEPhant -> case rge of {}
    DEIdx -> SEIOther INTIdx
    DERet -> SEIOther INTRet
    DETerm -> SEIOther INTTerm
    DECoer -> SEIOther INTCoer
    DECoerR -> SEIOther INTCoerR
    DETypeR -> SEIOther INTTypeR
lookupSubstEnvInfo (EThere lx) (LThere lr) rge (SEUKept _ _ _ _ rest) =
    shiftSubstEntryInfo (lookupSubstEnvInfo lx lr rge rest)
lookupSubstEnvInfo (EThere lx) (LThere lr) rge (SEUDrop _ rest) =
    shiftSubstEntryInfo (lookupSubstEnvInfo lx lr rge rest)

-- | Look up a non-phantom 'KType' variable in 'SubstEnvU'.
lookupSubstEnvU ::
    LookupEntry g x (EType KType) ->
    Lookup rs x r ->
    RoleGe r RRep ->
    SubstEnvU sig rt g rs us skels heights ->
    SubstEnvHit sig rt (nthU us x) (nthSkel skels x) (nthNat heights x)
lookupSubstEnvU lx lr rge env = case lookupSubstEnvInfo lx lr rge env of
    SEIType hit -> hit
    SEIOther ntk -> case ntk of {}

-- | Build the reversed 'SubstEnvU' from 'ValidUArgs' and 'LogicalParamKinds'.
buildSubstEnvAcc ::
    forall bound gAcc rsAcc usAcc skAcc hAcc.
    foreach (sig :: Sig) (rt :: RoleTable) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    LogicalParamKinds bound ks ->
    ValidUArgs sig rt ks rs as ->
    SubstEnvU sig rt gAcc rsAcc usAcc skAcc hAcc ->
    SubstEnvU
        sig
        rt
        (paramCtxAcc gAcc ks)
        (revAppendRoles rs rsAcc)
        (revAppendUs as usAcc)
        (revAppendSkels (maskParamList SKMatch ks rs (skelUsWith sig rt (lenSig sig) [] as)) skAcc)
        (revAppendNats (maskParamList Zero ks rs (uHeightUs sig rt (lenSig sig) [] as)) hAcc)
buildSubstEnvAcc _ _ [] [] [] LPKNil VUANil acc = acc
buildSubstEnvAcc _ _ (KUnboxed _ : _) _ _ (LPKCons dbk _) _ _ = case dbk of {}
buildSubstEnvAcc _ _ (KFun _ _ _ : _) _ _ (LPKCons dbk _) _ _ = case dbk of {}
buildSubstEnvAcc _ _ (KCoFun _ _ _ : _) _ _ (LPKCons dbk _) _ _ = case dbk of {}
buildSubstEnvAcc sig rt (KType : ks) (r : rs) (a : as) (LPKCons DBKType lks) (VUAKept iu eq va rest) acc =
    case eq of
        Refl ->
            buildSubstEnvAcc
                sig
                rt
                ks
                rs
                as
                lks
                rest
                (SEUKept iu va Refl Refl acc :: SubstEnvU sig rt (EType KType : gAcc) (r : rsAcc) (a : usAcc) (skelU0 sig rt a : skAcc) (uHeight0 sig rt a : hAcc))
buildSubstEnvAcc sig rt (KType : ks) (RPhant : rs) (a : as) (LPKCons DBKType lks) (VUADrop eq rest) acc =
    case eq of
        Refl ->
            buildSubstEnvAcc
                sig
                rt
                ks
                rs
                as
                lks
                rest
                (SEUDrop DEPhant acc :: SubstEnvU sig rt (EType KType : gAcc) (RPhant : rsAcc) (a : usAcc) (SKMatch : skAcc) (Zero : hAcc))
buildSubstEnvAcc sig rt (KTy ty : ks) (r : rs) (a : as) (LPKCons (DBKTy _) lks) (VUADrop eq rest) acc =
    case eq of
        Refl ->
            buildSubstEnvAcc
                sig
                rt
                ks
                rs
                as
                lks
                rest
                (SEUDrop (DEIdx @ty) acc :: SubstEnvU sig rt (EType (KTy ty) : gAcc) (r : rsAcc) (a : usAcc) (SKMatch : skAcc) (Zero : hAcc))
buildSubstEnvAcc _ _ (KType : _) (RRep : _) (_ : _) (LPKCons DBKType _) (VUADrop eq _) _ = case eq of {}
buildSubstEnvAcc _ _ (KType : _) (RNom : _) (_ : _) (LPKCons DBKType _) (VUADrop eq _) _ = case eq of {}
buildSubstEnvAcc _ _ (KTy _ : _) (_ : _) (_ : _) (LPKCons (DBKTy _) _) (VUAKept _ eq _ _) _ = case eq of {}

--------------------------------------------------------------------------------
-- Environment independence for uHeightWith & shift-drop lemmas
--------------------------------------------------------------------------------

-- | Every 'ValidU' derivation is environment-independent under 'uHeightWith'.
uHeightEnvIndep ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env1 :: List Nat) (env2 :: List Nat) ->
    ValidU sig rt u ->
    uHeightWith sig rt fuel env1 u :~: uHeightWith sig rt fuel env2 u
uHeightEnvIndep _ _ _ _ _ VUMatch = Refl
uHeightEnvIndep _ _ _ _ _ VUMult = Refl
uHeightEnvIndep _ _ _ _ _ (VUPrim _) = Refl
uHeightEnvIndep sig rt fuel env1 env2 (VUArr _ _ va vb) =
    case uHeightEnvIndep sig rt fuel env1 env2 va of
        Refl -> case uHeightEnvIndep sig rt fuel (Zero : env1) (Zero : env2) vb of
            Refl -> Refl
uHeightEnvIndep sig rt fuel env1 env2 (VUBox _ vb) =
    uHeightEnvIndep sig rt fuel (Zero : env1) (Zero : env2) vb
uHeightEnvIndep sig rt fuel env1 env2 (VUCoArr _ vb) =
    uHeightEnvIndep sig rt fuel (Zero : env1) (Zero : env2) vb
uHeightEnvIndep sig rt fuel env1 env2 (VUCoArrR _ vb) =
    uHeightEnvIndep sig rt fuel (Zero : env1) (Zero : env2) vb
uHeightEnvIndep sig rt fuel env1 env2 (VUDecl (Is d) (Is as) ld vargs) =
    case uHeightConApp sig rt fuel env1 d as of
        Refl -> case uHeightConApp sig rt fuel env2 d as of
            Refl -> case lookupDeclAtSound sig ld of
                Refl -> case lookupVal sig ld of
                    Is (MkDecl ks _) -> case uHeightEnvIndepKeep sig rt fuel env1 env2 ks (rolesOf rt d) as vargs of
                        Refl -> Refl
uHeightEnvIndep sig rt fuel env1 env2 (VUNew (Is d) (Is as) ld vargs) =
    case uHeightConApp sig rt fuel env1 d as of
        Refl -> case uHeightConApp sig rt fuel env2 d as of
            Refl -> case lookupDeclAtSound sig ld of
                Refl -> case lookupVal sig ld of
                    Is (MkNewDecl ks _) -> case fuel of
                        Zero -> Refl
                        Succ _ -> case uHeightEnvIndepMask sig rt fuel env1 env2 ks (rolesOf rt d) as vargs of
                            Refl -> Refl

-- | Helper for 'uHeightEnvIndep' on 'keepParamList'.
uHeightEnvIndepKeep ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env1 :: List Nat) (env2 :: List Nat) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    keepParamList ks rs (uHeightUs sig rt fuel env1 as)
        :~: keepParamList ks rs (uHeightUs sig rt fuel env2 as)
uHeightEnvIndepKeep _ _ _ _ _ [] [] [] VUANil = Refl
uHeightEnvIndepKeep sig rt fuel env1 env2 (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case uHeightEnvIndep sig rt fuel env1 env2 va of
            Refl -> case uHeightEnvIndepKeep sig rt fuel env1 env2 ks rs as rest of
                Refl -> Refl
uHeightEnvIndepKeep sig rt fuel env1 env2 (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> uHeightEnvIndepKeep sig rt fuel env1 env2 ks rs as rest

-- | Helper for 'uHeightEnvIndep' on 'maskParamList'.
uHeightEnvIndepMask ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (env1 :: List Nat) (env2 :: List Nat) (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    maskParamList Zero ks rs (uHeightUs sig rt fuel env1 as)
        :~: maskParamList Zero ks rs (uHeightUs sig rt fuel env2 as)
uHeightEnvIndepMask _ _ _ _ _ [] [] [] VUANil = Refl
uHeightEnvIndepMask sig rt fuel env1 env2 (k : ks) (r : rs) (a : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> case uHeightEnvIndep sig rt fuel env1 env2 va of
            Refl -> case uHeightEnvIndepMask sig rt fuel env1 env2 ks rs as rest of
                Refl -> Refl
uHeightEnvIndepMask sig rt fuel env1 env2 (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> case uHeightEnvIndepMask sig rt fuel env1 env2 ks rs as rest of
            Refl -> Refl

-- | Length of a 'SkelTy' list.
lenSkels :: List SkelTy -> Nat
lenSkels [] = Zero
lenSkels (_ : xs) = Succ (lenSkels xs)

-- | Length of a 'Nat' list.
lenNats :: List Nat -> Nat
lenNats [] = Zero
lenNats (_ : xs) = Succ (lenNats xs)

-- | Shift a variable past an inserted entry in 'nthSkel'.
nthSkelShiftDrop ::
    foreach (pre :: List SkelTy) (s :: SkelTy) (post :: List SkelTy) (x :: Nat) ->
    nthSkel (appendSkels pre (s : post)) (shiftVar (lenSkels pre) x) :~: nthSkel (appendSkels pre post) x
nthSkelShiftDrop [] _ _ _ = Refl
nthSkelShiftDrop (_ : _) _ _ Zero = Refl
nthSkelShiftDrop (_ : pre) s post (Succ x) = nthSkelShiftDrop pre s post x

-- | Shift a variable past an inserted entry in 'nthNat'.
nthNatShiftDrop ::
    foreach (pre :: List Nat) (n :: Nat) (post :: List Nat) (x :: Nat) ->
    nthNat (appendNats pre (n : post)) (shiftVar (lenNats pre) x) :~: nthNat (appendNats pre post) x
nthNatShiftDrop [] _ _ _ = Refl
nthNatShiftDrop (_ : _) _ _ Zero = Refl
nthNatShiftDrop (_ : pre) n post (Succ x) = nthNatShiftDrop pre n post x

-- | Local 'shiftVar' mirroring 'DHCore.Dep.Untyped.shiftU' on 'UVar'.
shiftVar :: Nat -> Nat -> Nat
shiftVar Zero x = Succ x
shiftVar (Succ _) Zero = Zero
shiftVar (Succ c) (Succ x) = Succ (shiftVar c x)

-- | Shifting 'UVar x' agrees with 'shiftVar'.
shiftUVarEq :: foreach (c :: Nat) (x :: Nat) -> shiftU c (UVar x) :~: UVar (shiftVar c x)
shiftUVarEq Zero _ = Refl
shiftUVarEq (Succ _) Zero = Refl
shiftUVarEq (Succ c) (Succ x) = case shiftUVarEq c x of Refl -> Refl

-- | Inserting a dummy shape at @lenSkels pre@ cancels @shiftU (lenSkels pre)@ in 'skelUWith'.
skelUWithDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List SkelTy) (s :: SkelTy) (post :: List SkelTy) (u :: U) ->
    skelUWith sig rt f (appendSkels pre (s : post)) (shiftU (lenSkels pre) u)
        :~: skelUWith sig rt f (appendSkels pre post) u
skelUWithDropShift sig rt f pre s post (UVar x) =
    case shiftUVarEq (lenSkels pre) x of
        Refl -> nthSkelShiftDrop pre s post x
skelUWithDropShift _ _ _ _ _ _ (UVisibility _) = Refl
skelUWithDropShift _ _ _ _ _ _ (ULit _) = Refl
skelUWithDropShift _ _ _ _ _ _ (ULam _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UPack _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UOpen _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UApp _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UCon _ _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UBind _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UNom _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UCase _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UIntAdd _ _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UCaseLit _ _ _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UCaseR _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UFam _ _) = Refl
skelUWithDropShift _ _ _ _ _ _ (UFix _) = Refl
skelUWithDropShift sig rt f pre s post (UTyApp fn a) =
    case skelUWithDropShift sig rt f pre s post a of
        Refl ->
            skelUSpineDropShift
                sig
                rt
                f
                pre
                s
                post
                fn
                [skelUWith sig rt f (appendSkels pre post) a]
skelUWithDropShift sig rt f pre s post (UNode t d as) = case t of
    Zero -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ Zero -> case as of
        _ : _ : _ : a : UBind b : [] ->
            case skelUWithDropShift sig rt f pre s post a of
                Refl -> case skelUWithDropShift sig rt f (SKMatch : pre) s post b of
                    Refl -> Refl
        _ -> skelNodeNonArrDropShift sig rt f pre s post as
    Succ (Succ Zero) -> case as of
        _ : UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) _ : UBind b : [] ->
            case skelUWithDropShift sig rt f (SKMatch : pre) s post b of
                Refl -> Refl
        _ -> skelNodeNonBoxDropShift sig rt f pre s post as
    Succ (Succ (Succ Zero)) -> Refl
    Succ (Succ (Succ (Succ Zero))) -> case d of
        Zero -> case as of
            _ : _ : UBind b : [] ->
                case skelUWithDropShift sig rt f (SKMatch : pre) s post b of
                    Refl -> Refl
            _ -> skelNodeNonCoDropShift sig rt f pre s post as
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ Zero)))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ Zero))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) -> case d of
        Zero -> case as of
            [] -> Refl
            _ : _ -> Refl
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) -> case d of
        Zero -> case as of
            _ : _ : UBind b : [] ->
                case skelUWithDropShift sig rt f (SKMatch : pre) s post b of
                    Refl -> Refl
            _ -> skelNodeNonCoRDropShift sig rt f pre s post as
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) -> case d of
        Zero -> case as of
            [] -> Refl
            _ : _ -> Refl
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ _)))))))))))) -> Refl

-- | Helper for 'skelUWithDropShift' on non-'SKArr' shapes under tag 1.
skelNodeNonArrDropShift ::
    forall d.
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List SkelTy) (s :: SkelTy) (post :: List SkelTy) (as :: List U) ->
    skelUWith sig rt f (appendSkels pre (s : post)) (UNode (Succ Zero) d (shiftUs (lenSkels pre) as))
        :~: skelUWith sig rt f (appendSkels pre post) (UNode (Succ Zero) d as)
skelNodeNonArrDropShift _ _ _ _ _ _ [] = Refl
skelNodeNonArrDropShift _ _ _ _ _ _ [_] = Refl
skelNodeNonArrDropShift _ _ _ _ _ _ [_, _] = Refl
skelNodeNonArrDropShift _ _ _ _ _ _ [_, _, _] = Refl
skelNodeNonArrDropShift _ _ _ _ _ _ [_, _, _, _] = Refl
skelNodeNonArrDropShift sig rt f pre s post [_, _, _, a, b] = case b of
    UBind body -> case skelUWithDropShift sig rt f pre s post a of
        Refl -> case skelUWithDropShift sig rt f (SKMatch : pre) s post body of
            Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
skelNodeNonArrDropShift _ _ _ _ _ _ (_ : _ : _ : _ : _ : _ : _) = Refl

-- | Helper for 'skelUWithDropShift' on non-'SKBox' shapes under tag 2.
skelNodeNonBoxDropShift ::
    forall d.
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List SkelTy) (s :: SkelTy) (post :: List SkelTy) (as :: List U) ->
    skelUWith sig rt f (appendSkels pre (s : post)) (UNode (Succ (Succ Zero)) d (shiftUs (lenSkels pre) as))
        :~: skelUWith sig rt f (appendSkels pre post) (UNode (Succ (Succ Zero)) d as)
skelNodeNonBoxDropShift _ _ _ _ _ _ [] = Refl
skelNodeNonBoxDropShift _ _ _ _ _ _ [_] = Refl
skelNodeNonBoxDropShift _ _ _ _ _ _ [_, _] = Refl
skelNodeNonBoxDropShift sig rt f pre s post [_, k, b] = case k of
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) _ -> case b of
        UBind body -> case skelUWithDropShift sig rt f (SKMatch : pre) s post body of
            Refl -> Refl
        UVar _ -> Refl
        UVisibility _ -> Refl
        ULit _ -> Refl
        ULam _ -> Refl
        UPack _ _ -> Refl
        UOpen _ _ -> Refl
        UApp _ _ -> Refl
        UCon _ _ _ -> Refl
        UNode _ _ _ -> Refl
        UTyApp _ _ -> Refl
        UNom _ -> Refl
        UCase _ _ -> Refl
        UIntAdd _ _ _ -> Refl
        UCaseLit _ _ _ _ -> Refl
        UCaseR _ _ -> Refl
        UFam _ _ -> Refl
        UFix _ -> Refl
    UNode Zero _ _ -> Refl
    UNode (Succ Zero) _ _ -> Refl
    UNode (Succ (Succ Zero)) _ _ -> Refl
    UNode (Succ (Succ (Succ Zero))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ Zero)))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ Zero))))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ (Succ _)) _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ _))))))) _ _ -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UBind _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
skelNodeNonBoxDropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'skelUWithDropShift' on non-'SKCoArr' shapes under tag 4.
skelNodeNonCoDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List SkelTy) (s :: SkelTy) (post :: List SkelTy) (as :: List U) ->
    skelUWith sig rt f (appendSkels pre (s : post)) (UNode (Succ (Succ (Succ (Succ Zero)))) Zero (shiftUs (lenSkels pre) as))
        :~: skelUWith sig rt f (appendSkels pre post) (UNode (Succ (Succ (Succ (Succ Zero)))) Zero as)
skelNodeNonCoDropShift _ _ _ _ _ _ [] = Refl
skelNodeNonCoDropShift _ _ _ _ _ _ [_] = Refl
skelNodeNonCoDropShift _ _ _ _ _ _ [_, _] = Refl
skelNodeNonCoDropShift sig rt f pre s post [_, _, b] = case b of
    UBind body -> case skelUWithDropShift sig rt f (SKMatch : pre) s post body of
        Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
skelNodeNonCoDropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'skelUWithDropShift' on non-'SKCoArrR' shapes under tag 11.
skelNodeNonCoRDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List SkelTy) (s :: SkelTy) (post :: List SkelTy) (as :: List U) ->
    skelUWith sig rt f (appendSkels pre (s : post)) (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero (shiftUs (lenSkels pre) as))
        :~: skelUWith sig rt f (appendSkels pre post) (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero as)
skelNodeNonCoRDropShift _ _ _ _ _ _ [] = Refl
skelNodeNonCoRDropShift _ _ _ _ _ _ [_] = Refl
skelNodeNonCoRDropShift _ _ _ _ _ _ [_, _] = Refl
skelNodeNonCoRDropShift sig rt f pre s post [_, _, b] = case b of
    UBind body -> case skelUWithDropShift sig rt f (SKMatch : pre) s post body of
        Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
skelNodeNonCoRDropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'skelUWithDropShift' along a 'UTyApp' spine.
skelUSpineDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List SkelTy) (s :: SkelTy) (post :: List SkelTy) (fn :: U) (acc :: List SkelTy) ->
    skelUSpine sig rt f (appendSkels pre (s : post)) (shiftU (lenSkels pre) fn) acc
        :~: skelUSpine sig rt f (appendSkels pre post) fn acc
skelUSpineDropShift _ _ _ _ _ _ (UVar _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UVisibility _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (ULit _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (ULam _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UPack _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UOpen _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UApp _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UCon _ _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UBind _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UNom _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UCase _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UIntAdd _ _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UCaseLit _ _ _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UCaseR _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UFam _ _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UFix _) _ = Refl
skelUSpineDropShift _ _ _ _ _ _ (UNode t _ as) _ = case t of
    Zero -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ _ -> Refl
skelUSpineDropShift sig rt f pre s post (UTyApp fn a) acc =
    case skelUWithDropShift sig rt f pre s post a of
        Refl ->
            skelUSpineDropShift
                sig
                rt
                f
                pre
                s
                post
                fn
                (skelUWith sig rt f (appendSkels pre post) a : acc)

-- | Inserting a dummy height at @lenNats pre@ cancels @shiftU (lenNats pre)@ in 'uHeightWith'.
uHeightWithDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List Nat) (n :: Nat) (post :: List Nat) (u :: U) ->
    uHeightWith sig rt f (appendNats pre (n : post)) (shiftU (lenNats pre) u)
        :~: uHeightWith sig rt f (appendNats pre post) u
uHeightWithDropShift _ _ _ pre n post (UVar x) =
    case shiftUVarEq (lenNats pre) x of
        Refl -> nthNatShiftDrop pre n post x
uHeightWithDropShift _ _ _ _ _ _ (UVisibility _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (ULit _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (ULam _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UPack _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UOpen _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UApp _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UCon _ _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UBind _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UNom _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UCase _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UIntAdd _ _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UCaseLit _ _ _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UCaseR _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UFam _ _) = Refl
uHeightWithDropShift _ _ _ _ _ _ (UFix _) = Refl
uHeightWithDropShift sig rt f pre n post (UTyApp fn a) =
    case uHeightWithDropShift sig rt f pre n post a of
        Refl ->
            uHeightSpineDropShift
                sig
                rt
                f
                pre
                n
                post
                fn
                [uHeightWith sig rt f (appendNats pre post) a]
uHeightWithDropShift sig rt f pre n post (UNode t d as) = case t of
    Zero -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ Zero -> case as of
        _ : _ : _ : a : UBind b : [] ->
            case uHeightWithDropShift sig rt f pre n post a of
                Refl -> case uHeightWithDropShift sig rt f (Zero : pre) n post b of
                    Refl -> Refl
        _ -> uHeightNodeNonArrDropShift sig rt f pre n post as
    Succ (Succ Zero) -> case as of
        _ : UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) _ : UBind b : [] ->
            uHeightWithDropShift sig rt f (Zero : pre) n post b
        _ -> uHeightNodeNonBoxDropShift sig rt f pre n post as
    Succ (Succ (Succ Zero)) -> Refl
    Succ (Succ (Succ (Succ Zero))) -> case d of
        Zero -> case as of
            _ : _ : UBind b : [] -> uHeightWithDropShift sig rt f (Zero : pre) n post b
            _ -> uHeightNodeNonCoDropShift sig rt f pre n post as
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ Zero)))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ Zero))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) -> case d of
        Zero -> case as of
            _ : _ : UBind b : [] -> uHeightWithDropShift sig rt f (Zero : pre) n post b
            _ -> uHeightNodeNonCoRDropShift sig rt f pre n post as
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ _))))))))))) -> Refl

-- | Helper for 'uHeightWithDropShift' on non-arrow shapes under tag 1.
uHeightNodeNonArrDropShift ::
    forall d.
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List Nat) (n :: Nat) (post :: List Nat) (as :: List U) ->
    uHeightWith sig rt f (appendNats pre (n : post)) (UNode (Succ Zero) d (shiftUs (lenNats pre) as))
        :~: uHeightWith sig rt f (appendNats pre post) (UNode (Succ Zero) d as)
uHeightNodeNonArrDropShift _ _ _ _ _ _ [] = Refl
uHeightNodeNonArrDropShift _ _ _ _ _ _ [_] = Refl
uHeightNodeNonArrDropShift _ _ _ _ _ _ [_, _] = Refl
uHeightNodeNonArrDropShift _ _ _ _ _ _ [_, _, _] = Refl
uHeightNodeNonArrDropShift _ _ _ _ _ _ [_, _, _, _] = Refl
uHeightNodeNonArrDropShift sig rt f pre n post [_, _, _, a, b] = case b of
    UBind body -> case uHeightWithDropShift sig rt f pre n post a of
        Refl -> case uHeightWithDropShift sig rt f (Zero : pre) n post body of
            Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
uHeightNodeNonArrDropShift _ _ _ _ _ _ (_ : _ : _ : _ : _ : _ : _) = Refl

-- | Helper for 'uHeightWithDropShift' on non-box shapes under tag 2.
uHeightNodeNonBoxDropShift ::
    forall d.
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List Nat) (n :: Nat) (post :: List Nat) (as :: List U) ->
    uHeightWith sig rt f (appendNats pre (n : post)) (UNode (Succ (Succ Zero)) d (shiftUs (lenNats pre) as))
        :~: uHeightWith sig rt f (appendNats pre post) (UNode (Succ (Succ Zero)) d as)
uHeightNodeNonBoxDropShift _ _ _ _ _ _ [] = Refl
uHeightNodeNonBoxDropShift _ _ _ _ _ _ [_] = Refl
uHeightNodeNonBoxDropShift _ _ _ _ _ _ [_, _] = Refl
uHeightNodeNonBoxDropShift sig rt f pre n post [_, k, b] = case k of
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) _ -> case b of
        UBind body -> uHeightWithDropShift sig rt f (Zero : pre) n post body
        UVar _ -> Refl
        UVisibility _ -> Refl
        ULit _ -> Refl
        ULam _ -> Refl
        UPack _ _ -> Refl
        UOpen _ _ -> Refl
        UApp _ _ -> Refl
        UCon _ _ _ -> Refl
        UNode _ _ _ -> Refl
        UTyApp _ _ -> Refl
        UNom _ -> Refl
        UCase _ _ -> Refl
        UIntAdd _ _ _ -> Refl
        UCaseLit _ _ _ _ -> Refl
        UCaseR _ _ -> Refl
        UFam _ _ -> Refl
        UFix _ -> Refl
    UNode Zero _ _ -> Refl
    UNode (Succ Zero) _ _ -> Refl
    UNode (Succ (Succ Zero)) _ _ -> Refl
    UNode (Succ (Succ (Succ Zero))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ Zero)))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ Zero))))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ (Succ _)) _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ _))))))) _ _ -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UBind _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
uHeightNodeNonBoxDropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'uHeightWithDropShift' on non-coercion-arrow shapes under tag 4.
uHeightNodeNonCoDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List Nat) (n :: Nat) (post :: List Nat) (as :: List U) ->
    uHeightWith sig rt f (appendNats pre (n : post)) (UNode (Succ (Succ (Succ (Succ Zero)))) Zero (shiftUs (lenNats pre) as))
        :~: uHeightWith sig rt f (appendNats pre post) (UNode (Succ (Succ (Succ (Succ Zero)))) Zero as)
uHeightNodeNonCoDropShift _ _ _ _ _ _ [] = Refl
uHeightNodeNonCoDropShift _ _ _ _ _ _ [_] = Refl
uHeightNodeNonCoDropShift _ _ _ _ _ _ [_, _] = Refl
uHeightNodeNonCoDropShift sig rt f pre n post [_, _, b] = case b of
    UBind body -> uHeightWithDropShift sig rt f (Zero : pre) n post body
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
uHeightNodeNonCoDropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'uHeightWithDropShift' on non-rep-coercion-arrow shapes under tag 11.
uHeightNodeNonCoRDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List Nat) (n :: Nat) (post :: List Nat) (as :: List U) ->
    uHeightWith sig rt f (appendNats pre (n : post)) (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero (shiftUs (lenNats pre) as))
        :~: uHeightWith sig rt f (appendNats pre post) (UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) Zero as)
uHeightNodeNonCoRDropShift _ _ _ _ _ _ [] = Refl
uHeightNodeNonCoRDropShift _ _ _ _ _ _ [_] = Refl
uHeightNodeNonCoRDropShift _ _ _ _ _ _ [_, _] = Refl
uHeightNodeNonCoRDropShift sig rt f pre n post [_, _, b] = case b of
    UBind body -> uHeightWithDropShift sig rt f (Zero : pre) n post body
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
uHeightNodeNonCoRDropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'uHeightWithDropShift' along a 'UTyApp' spine.
uHeightSpineDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List Nat) (n :: Nat) (post :: List Nat) (fn :: U) (acc :: List Nat) ->
    uHeightSpine sig rt f (appendNats pre (n : post)) (shiftU (lenNats pre) fn) acc
        :~: uHeightSpine sig rt f (appendNats pre post) fn acc
uHeightSpineDropShift _ _ _ _ _ _ (UVar _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UVisibility _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (ULit _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (ULam _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UPack _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UOpen _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UApp _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UCon _ _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UBind _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UNom _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UCase _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UIntAdd _ _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UCaseLit _ _ _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UCaseR _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UFam _ _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UFix _) _ = Refl
uHeightSpineDropShift _ _ _ _ _ _ (UNode t _ as) _ = case t of
    Zero -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ _ -> Refl
uHeightSpineDropShift sig rt f pre n post (UTyApp fn a) acc =
    case uHeightWithDropShift sig rt f pre n post a of
        Refl ->
            uHeightSpineDropShift
                sig
                rt
                f
                pre
                n
                post
                fn
                (uHeightWith sig rt f (appendNats pre post) a : acc)

--------------------------------------------------------------------------------
-- Structural size on Ty for SCT-total newtype body unfolding
--------------------------------------------------------------------------------

-- | Addition on 'Nat'.
addNat :: Nat -> Nat -> Nat
addNat Zero n = n
addNat (Succ m) n = Succ (addNat m n)

-- | @m <= addNat m n@.
leAddL :: foreach (m :: Nat) (n :: Nat) -> LE m (addNat m n)
leAddL Zero _ = LEZero
leAddL (Succ m) n = LESucc (leAddL m n)

-- | @n <= addNat m n@.
leAddR :: foreach (m :: Nat) (n :: Nat) -> LE n (addNat m n)
leAddR Zero n = leRefl n
leAddR (Succ m) n = leSuccR (leAddR m n)

-- | Right identity of 'addNat'.
addNatZeroR :: foreach (m :: Nat) -> addNat m Zero :~: m
addNatZeroR Zero = Refl
addNatZeroR (Succ m) = case addNatZeroR m of Refl -> Refl

-- | Right successor law for 'addNat'.
addNatSuccR :: foreach (m :: Nat) (n :: Nat) -> addNat m (Succ n) :~: Succ (addNat m n)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ m) n = case addNatSuccR m n of Refl -> Refl

-- | Associativity of 'addNat'.
addNatAssoc :: foreach (a :: Nat) (b :: Nat) (c :: Nat) -> addNat (addNat a b) c :~: addNat a (addNat b c)
addNatAssoc Zero _ _ = Refl
addNatAssoc (Succ a) b c = case addNatAssoc a b c of Refl -> Refl

-- | Structural size of a type (always at least 1).
tySize :: Ty -> Nat
tySize (TVar _) = Succ Zero
tySize TMatchability = Succ Zero
tySize TMultiplicity = Succ Zero
tySize TMultOne = Succ Zero
tySize TMultMany = Succ Zero
tySize (TMultMul _ _) = Succ Zero
tySize (TPrim _) = Succ Zero
tySize (TArr _ _ _ a b) = Succ (addNat (tySize a) (tySize b))
tySize (TPi _ _ _ a b) = Succ (addNat (tySize a) (tySize b))
tySize (TAll _ _ _ b) = Succ (tySize b)
tySize (TCoArr _ _ b) = Succ (tySize b)
tySize (TCoArrR _ _ b) = Succ (tySize b)
tySize (TCon _) = Succ Zero
tySize (TApp f a) = Succ (addNat (tySize f) (tySize a))
tySize _ = Succ Zero

-- | Total structural size of an argument type list.
tyListSize :: List Ty -> Nat
tyListSize [] = Zero
tyListSize (t : ts) = Succ (addNat (tySize t) (tyListSize ts))

-- | 'tySize' of a curried spine @applyTyArgs f ts@.
tySizeApply :: foreach (f :: Ty) (ts :: List Ty) -> tySize (applyTyArgs f ts) :~: addNat (tySize f) (tyListSize ts)
tySizeApply f [] = case addNatZeroR (tySize f) of Refl -> Refl
tySizeApply f (t : ts) =
    case tySizeApply (TApp f t) ts of
        Refl -> case addNatAssoc (tySize f) (tySize t) (tyListSize ts) of
            Refl -> case addNatSuccR (tySize f) (addNat (tySize t) (tyListSize ts)) of
                Refl -> Refl

-- | 'tySize' of @tConApp d ts@ equals @Succ (tyListSize ts)@.
tySizeConApp :: foreach (d :: Nat) (ts :: List Ty) -> tySize (tConApp d ts) :~: Succ (tyListSize ts)
tySizeConApp d ts = tySizeApply (TCon d) ts

--------------------------------------------------------------------------------
-- Spine extraction and unfoldRepU
--------------------------------------------------------------------------------

-- | Transitivity of 'RoleGe'.
roleGeTrans :: RoleGe r1 r2 -> RoleGe r2 r3 -> RoleGe r1 r3
roleGeTrans RGNom RGNom = RGNom
roleGeTrans RGNom RGRep = RGNom
roleGeTrans RGNom RGPhant = RGPhant
roleGeTrans RGRep RGRep = RGRep
roleGeTrans RGRep RGPhant = RGPhant
roleGeTrans RGPhant RGPhant = RGPhant

-- | Composing two roles @>= RRep@ yields a role @>= RRep@.
composeRoleGeRep :: RoleGe req RRep -> RoleGe r RRep -> RoleGe (composeRole req r) RRep
composeRoleGeRep RGRep RGRep = RGRep
composeRoleGeRep RGRep RGNom = RGNom
composeRoleGeRep RGNom RGRep = RGNom
composeRoleGeRep RGNom RGNom = RGNom

-- | Result of instantiating a declaration-bounded body through 'SubstEnvU'.
data UnfoldRes (sig :: Sig) (rt :: RoleTable) (u :: U) (sk :: SkelTy) (h :: Nat) where
    UnfoldRes ::
        ValidU sig rt u ->
        skelU0 sig rt u :~: sk ->
        uHeight0 sig rt u :~: h ->
        UnfoldRes sig rt u sk h

-- | Decompose 'DeclBoundTy' along a curried constructor spine @applyTyArgs f ts@.
data DeclBoundSpine (bound :: Nat) (f :: Ty) (ts :: List Ty) where
    DeclBoundSpine ::
        DeclBoundTy bound f ->
        DeclBoundTys bound ts ->
        DeclBoundSpine bound f ts

-- | Split @DeclBoundTy bound (applyTyArgs f ts)@ into head and argument bounds.
splitDeclBound ::
    foreach (f :: Ty) (ts :: List Ty) ->
    DeclBoundTy bound (applyTyArgs f ts) ->
    DeclBoundSpine bound f ts
splitDeclBound _ [] db = DeclBoundSpine db DBTysNil
splitDeclBound f (t : ts) db = case splitDeclBound (TApp f t) ts db of
    DeclBoundSpine (DBApp df dt) dts -> DeclBoundSpine df (DBTysCons dt dts)

-- | Local append of type lists.
appendTys' :: List Ty -> List Ty -> List Ty
appendTys' [] ys = ys
appendTys' (x : xs) ys = x : appendTys' xs ys

-- | 'tConSpineAcc' peels 'applyTyArgs' guided structurally by 'RoleArgs'.
tConSpineAccApplyRA ::
    forall rt rs us drs req f acc.
    RoleArgs rt rs us drs req ->
    tConSpineAcc (applyTyArgs f us) acc :~: tConSpineAcc f (appendTys' us acc)
tConSpineAccApplyRA RANil = Refl
tConSpineAccApplyRA (RACons (_ :: RoleTy rt rs u (composeRole req r)) rest) =
    tConSpineAccApplyRA @rt @rs @_ @_ @req @(TApp f u) @acc rest

-- | Refute 'RTDApp' when the type does not have a 'TCon' spine.
rtdAppNotConSpine ::
    forall rt rs d0 us drs0 req a.
    tConSpine (tConApp d0 us) :~: NoConSpine ->
    Lookup rt d0 drs0 ->
    RoleArgs rt rs us drs0 req ->
    a
rtdAppNotConSpine eq _ rargs = case tConSpineAccApplyRA @rt @rs @us @drs0 @req @(TCon d0) @[] rargs of
    Refl -> case eq of {}

-- | Extract the runtime argument list from a 'tConSpine' equality witness.
extractConSpineTys ::
    foreach (t :: Ty) ->
    tConSpine t :~: IsConSpine d ts ->
    Is ts
extractConSpineTys t eq = case tConSpine t of
    IsConSpine _ ts -> case eq of Refl -> Is ts
    NoConSpine -> case eq of {}
    IsCastSpine -> case eq of {}

-- | Witness that a context entry is not a function-kinded type binder @EType (KFun ...)@.
type IsNotFunK :: Entry -> Type
data IsNotFunK en where
    INFType :: IsNotFunK (EType KType)
    INFIdx :: IsNotFunK (EType (KTy a))
    INFTerm :: IsNotFunK (ETerm a)
    INFRet :: IsNotFunK (ERet a)
    INFCoer :: IsNotFunK (ECoer t1 t2)
    INFCoerR :: IsNotFunK (ECoerR t1 t2)
    INFTypeR :: IsNotFunK (ETypeR a)

-- | Shifting preserves 'IsNotFunK'.
shiftIsNotFunK :: IsNotFunK en -> IsNotFunK (shiftEntry Zero en)
shiftIsNotFunK INFType = INFType
shiftIsNotFunK INFIdx = INFIdx
shiftIsNotFunK INFTerm = INFTerm
shiftIsNotFunK INFRet = INFRet
shiftIsNotFunK INFCoer = INFCoer
shiftIsNotFunK INFCoerR = INFCoerR
shiftIsNotFunK INFTypeR = INFTypeR

-- | Every entry in 'SubstEnvU' satisfies 'IsNotFunK'.
noFunVarIsNotFunK ::
    SubstEnvU sig rt g rs us skels heights ->
    LookupEntry g x en ->
    IsNotFunK en
noFunVarIsNotFunK SEUNil l = case l of {}
noFunVarIsNotFunK (SEUKept _ _ _ _ _) EHere = INFType
noFunVarIsNotFunK (SEUKept _ _ _ _ rest) (EThere l) = shiftIsNotFunK (noFunVarIsNotFunK rest l)
noFunVarIsNotFunK (SEUDrop dd _) EHere = case dd of
    DEPhant -> INFType
    DEIdx -> INFIdx
    DERet -> INFRet
    DETerm -> INFTerm
    DECoer -> INFCoer
    DECoerR -> INFCoerR
    DETypeR -> INFTypeR
noFunVarIsNotFunK (SEUDrop _ rest) (EThere l) = shiftIsNotFunK (noFunVarIsNotFunK rest l)

-- | No entry in 'SubstEnvU' has a function kind @KFun@.
noFunVarInEnv ::
    SubstEnvU sig rt g rs us skels heights ->
    LookupEntry g x (EType (KFun m k1 k2)) ->
    a
noFunVarInEnv env l = case noFunVarIsNotFunK env l of {}

-- | Constructor head extracted from a declaration-bounded kinding spine.
data ConHeadFound (sig :: Sig) (bound :: Nat) (u :: Ty) (acc :: List Ty) where
    ConHeadFound ::
        forall sig bound u acc decl.
        foreach (d :: Nat) (ts :: List Ty) ->
        Lookup sig d decl ->
        LTNat d bound ->
        tConSpineAcc u acc :~: IsConSpine d ts ->
        ConHeadFound sig bound u acc

-- | Extract the 'TCon' head from a declaration-bounded 'KFun' kinding derivation.
findConHeadFun ::
    foreach (u :: Ty) (acc :: List Ty) ->
    SubstEnvU sig rt g rs us skels heights ->
    HasKind sig g u (KFun m k1 k2) ->
    DeclBoundTy bound u ->
    ConHeadFound sig bound u acc
findConHeadFun (TCon d) acc _ (KCon ld) (DBCon lt) = ConHeadFound d acc ld lt Refl
findConHeadFun (TApp f a) acc env (KApp hf _ _) (DBApp df _) =
    case findConHeadFun f (a : acc) env hf df of
        ConHeadFound d ts ld lt eq -> ConHeadFound d ts ld lt eq
findConHeadFun (TVar _) _ env (KVarT l) DBVar = noFunVarInEnv env l

-- | Nominal 'RoleTy' on every type in a list.
type AllNomRole :: RoleTable -> List Role -> List Ty -> Type
data AllNomRole rt rs ts where
    ANRNil :: AllNomRole rt rs []
    ANRCons :: RoleTy rt rs t RNom -> AllNomRole rt rs ts -> AllNomRole rt rs (t : ts)

-- | Role demand on every argument of a constructor spine @tConApp d ts@.
type SpineRoleArgs :: RoleTable -> List Role -> List Role -> List Ty -> Type
data SpineRoleArgs rt rs drs ts where
    SRANil :: SpineRoleArgs rt rs [] []
    SRACons ::
        RoleGe req RRep ->
        RoleTy rt rs t (composeRole req r) ->
        SpineRoleArgs rt rs drs ts ->
        SpineRoleArgs rt rs (r : drs) (t : ts)
    SRAConsDrop ::
        SpineRoleArgs rt rs drs ts ->
        SpineRoleArgs rt rs (RPhant : drs) (t : ts)

-- | Convert 'AllNomRole' into 'SpineRoleArgs' guided by 'RoleKinds' and 'KArgs'.
allNomToSpine ::
    RoleKinds rt drs ks rsRev ->
    KArgs sig g ts ks env ->
    AllNomRole rt rs ts ->
    SpineRoleArgs rt rs drs ts
allNomToSpine RKNil KArgsNil ANRNil = SRANil
allNomToSpine (RKCons _ rk) (KArgsCons _ ka) (ANRCons rty rest) =
    SRACons RGNom rty (allNomToSpine rk ka rest)

-- | Combine a 'RoleArgs' prefix and an 'AllNomRole' suffix into 'SpineRoleArgs'.
combineRoleSpine ::
    RoleGe req RRep ->
    RoleArgs rt rs us drs req ->
    AllNomRole rt rs acc ->
    RoleKinds rt drs ks rsRev ->
    KArgs sig g (appendTys' us acc) ks env ->
    SpineRoleArgs rt rs drs (appendTys' us acc)
combineRoleSpine _ RANil nom rk ka = allNomToSpine rk ka nom
combineRoleSpine rge (RACons rty rest) nom (RKCons _ rk) (KArgsCons _ ka) =
    SRACons rge rty (combineRoleSpine rge rest nom rk ka)

-- | Walk an 'RTApp'/'RTDApp'/'RTCon' spine from the outside in to build 'SpineRoleArgs'.
extractRoleSpineAcc ::
    foreach (u :: Ty) (acc :: List Ty) ->
    tConSpineAcc u acc :~: IsConSpine d ts ->
    RoleGe req RRep ->
    RoleTy rt rs u req ->
    AllNomRole rt rs acc ->
    Lookup rt d drs ->
    RoleKinds rt drs ks rsRev ->
    KArgs sig g ts ks env ->
    SpineRoleArgs rt rs drs ts
extractRoleSpineAcc u acc eqSp rge rty nom ld rk ka = case rty of
    RTCon -> case eqSp of Refl -> allNomToSpine rk ka nom
    RTPhant -> case rge of {}
    RTApp rf ra -> case u of
        TApp f a -> case rge of
            RGRep -> extractRoleSpineAcc f (a : acc) eqSp RGRep rf (ANRCons ra nom) ld rk ka
            RGNom -> extractRoleSpineAcc f (a : acc) eqSp RGNom rf (ANRCons ra nom) ld rk ka
    RTDApp (ld' :: Lookup rt d0 drs0) rargs ->
        case tConSpineAccApplyRA @_ @_ @_ @_ @_ @(TCon d0) @acc rargs of
            Refl -> case eqSp of
                Refl -> case lookupUnique ld' ld of
                    Refl -> combineRoleSpine rge rargs nom rk ka
    RTVar _ _ -> case eqSp of {}
    RTMatchability -> case eqSp of {}
    RTMultiplicity -> case eqSp of {}
    RTMultOne -> case eqSp of {}
    RTMultMany -> case eqSp of {}
    RTMultMul _ _ -> case eqSp of {}
    RTSize -> case eqSp of {}
    RTExtSize -> case eqSp of {}
    RTSize0 -> case eqSp of {}
    RTSizeUp _ -> case eqSp of {}
    RTSizeMax _ _ -> case eqSp of {}
    RTSizeFin _ -> case eqSp of {}
    RTSizeInfty -> case eqSp of {}
    RTSizeLt _ _ -> case eqSp of {}
    RTSizeLe _ _ -> case eqSp of {}
    RTSizeSub _ _ -> case eqSp of {}
    RTDelayed _ _ -> case eqSp of {}
    RTSizeArr _ _ -> case eqSp of {}
    RTArr _ _ _ _ -> case eqSp of {}
    RTAll _ _ _ -> case eqSp of {}
    RTExists _ _ -> case eqSp of {}
    RTPi _ _ _ -> case eqSp of {}
    RTCoArr _ _ _ -> case eqSp of {}
    RTCoArrR _ _ _ -> case eqSp of {}
    RTSolo _ -> case eqSp of {}
    RTPrim -> case eqSp of {}
    RTCast _ -> case eqSp of {}
    RTCApp _ -> case eqSp of {}
    RTFamily _ -> case eqSp of {}
    RTPro _ _ -> case eqSp of {}
    RTHidden _ -> case eqSp of {}
    RTTm _ -> case eqSp of {}

-- | Result of evaluating argument lists through 'SubstEnvU'.
data UnfoldArgsRes (sig :: Sig) (rt :: RoleTable) (ks :: List Kind) (rs :: List Role) (us :: List U) (sks :: List SkelTy) (hs :: List Nat) where
    UnfoldArgsRes ::
        ValidUArgs sig rt ks rs us ->
        keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] us) :~: keepParamList ks rs sks ->
        maskParamList SKMatch ks rs (skelUsWith sig rt (lenSig sig) [] us) :~: maskParamList SKMatch ks rs sks ->
        keepParamList ks rs (uHeightUs sig rt (lenSig sig) [] us) :~: keepParamList ks rs hs ->
        maskParamList Zero ks rs (uHeightUs sig rt (lenSig sig) [] us) :~: maskParamList Zero ks rs hs ->
        UnfoldArgsRes sig rt ks rs us sks hs

-- | Instantiate a declaration-bounded type body through 'SubstEnvU'.
unfoldRepU ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (fuel :: Nat) (bound :: Nat) (t :: Ty) (us :: List U) (skels :: List SkelTy) (heights :: List Nat) ->
    LE (tySize t) fuel ->
    LE bound (lenSig sig) ->
    HasKind sig g t KType ->
    DeclBoundTy bound t ->
    RoleGe req RRep ->
    RoleTy rt rs t req ->
    SubstEnvU sig rt g rs us skels heights ->
    UnfoldRes
        sig
        rt
        (substParamsU us (eraseTy t))
        (skelUWith sig rt (lenSig sig) skels (eraseTy t))
        (uHeightWith sig rt (lenSig sig) heights (eraseTy t))
unfoldRepU _ _ _ _ Zero _ t _ _ _ le _ _ _ _ _ _ = case t of
    TVar _ -> case le of {}
    TMatchability -> case le of {}
    TMultiplicity -> case le of {}
    TMultOne -> case le of {}
    TMultMany -> case le of {}
    TMultMul _ _ -> case le of {}
    TSize -> case le of {}
    TExtSize -> case le of {}
    TSize0 -> case le of {}
    TSizeUp _ -> case le of {}
    TSizeMax _ _ -> case le of {}
    TSizeFin _ -> case le of {}
    TSizeInfty -> case le of {}
    TSizeLt _ _ _ -> case le of {}
    TSizeLe _ _ _ -> case le of {}
    TSizeSub _ _ -> case le of {}
    TDelayed _ _ _ -> case le of {}
    TSizeArr _ _ -> case le of {}
    TSolo _ -> case le of {}
    TPrim _ -> case le of {}
    TArr _ _ _ _ _ -> case le of {}
    TPi _ _ _ _ _ -> case le of {}
    TAll _ _ _ _ -> case le of {}
    TCoArr _ _ _ -> case le of {}
    TCoArrR _ _ _ -> case le of {}
    TCon _ -> case le of {}
    TApp _ _ -> case le of {}
    TFam _ _ -> case le of {}
    TExists _ _ _ -> case le of {}
    THidden _ -> case le of {}
    TCast _ _ -> case le of {}
    TCApp _ _ -> case le of {}
    TPro _ _ _ _ -> case le of {}
    TTm _ -> case le of {}
unfoldRepU _ _ _ _ (Succ _) _ (TVar _) _ _ _ _ _ (KVarT lx) DBVar rge rty env =
    case rty of
        RTPhant -> case rge of {}
        RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
        RTVar lr rge' -> case lookupSubstEnvU lx lr (roleGeTrans rge' rge) env of
            SubstEnvHit _ vu eqSk eqH -> UnfoldRes vu eqSk eqH
unfoldRepU _ _ _ _ (Succ _) _ TMatchability _ _ _ _ _ KMatchability DBMatch _ _ _ =
    UnfoldRes VUMatch Refl Refl
unfoldRepU _ _ _ _ (Succ _) _ TMultiplicity _ _ _ _ _ KMultiplicity DBMultiplicity _ _ _ =
    UnfoldRes VUMult Refl Refl
unfoldRepU _ _ _ _ (Succ _) _ (TArr _ _ _ _ (TSolo _)) _ _ _ _ _ KArrSolo{} (DBArr _ _ _ db) _ _ _ = case db of {}
unfoldRepU sig rt ls rsig (Succ fuel') bound (TArr _ _ _ a (TPrim p)) us skels heights (LESucc le) leB (KArrPrim _ _ ka) (DBArr _ _ da _) rge rty env =
    case rty of
        RTPhant -> case rge of {}
        RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
        RTArr _ _ ra _ ->
            case unfoldRepU sig rt ls rsig fuel' bound a us skels heights (leTrans (leAddL (tySize a) (Succ Zero)) le) leB ka da rge ra env of
                UnfoldRes va eqSkA eqHA ->
                    UnfoldRes
                        (VUArr (Is (substParamsU us (eraseTy a))) (Is (eraseTy (TPrim p))) va (VUPrim (Is p)))
                        (case eqSkA of Refl -> Refl)
                        (case eqHA of Refl -> Refl)
unfoldRepU sig rt ls rsig (Succ fuel') bound (TArr _ _ _ a b) us skels heights (LESucc le) leB (KArr _ _ ka kb) (DBArr _ _ da db) rge rty env =
    case rty of
        RTPhant -> case rge of {}
        RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
        RTArr _ _ ra rb ->
            case unfoldRepU sig rt ls rsig fuel' bound a us skels heights (leTrans (leAddL (tySize a) (tySize b)) le) leB ka da rge ra env of
                UnfoldRes va eqSkA eqHA ->
                    case unfoldRepU sig rt ls rsig fuel' bound b us skels heights (leTrans (leAddR (tySize a) (tySize b)) le) leB kb db rge rb env of
                        UnfoldRes vb eqSkB eqHB ->
                            case paramsWeakenU us (eraseTy b) of
                                Refl ->
                                    case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] (validUShift sig rt Zero vb) of
                                        Refl -> case skelUShift sig rt (lenSig sig) Zero [] vb of
                                            Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch skels (eraseTy b) of
                                                Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] (validUShift sig rt Zero vb) of
                                                    Refl -> case uHeightShift sig rt (lenSig sig) Zero [] vb of
                                                        Refl -> case uHeightWithDropShift sig rt (lenSig sig) [] Zero heights (eraseTy b) of
                                                            Refl ->
                                                                UnfoldRes
                                                                    ( VUArr
                                                                        (Is (substParamsU us (eraseTy a)))
                                                                        (Is (shiftU Zero (substParamsU us (eraseTy b))))
                                                                        va
                                                                        (validUShift sig rt Zero vb)
                                                                    )
                                                                    (case eqSkA of Refl -> case eqSkB of Refl -> Refl)
                                                                    (case eqHA of Refl -> case eqHB of Refl -> Refl)
unfoldRepU sig rt ls rsig (Succ fuel') bound (TPi _ _ _ a b) us skels heights (LESucc le) leB (KPi _ _ ka kb) (DBPi _ da db) rge rty env =
    case rty of
        RTPhant -> case rge of {}
        RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
        RTPi _ ra rb ->
            case unfoldRepU sig rt ls rsig fuel' bound a us skels heights (leTrans (leAddL (tySize a) (tySize b)) le) leB ka da RGNom ra env of
                UnfoldRes va eqSkA eqHA ->
                    case unfoldRepU
                        sig
                        rt
                        ls
                        rsig
                        fuel'
                        bound
                        b
                        (UVar Zero : shiftUs Zero us)
                        (SKMatch : skels)
                        (Zero : heights)
                        (leTrans (leAddR (tySize a) (tySize b)) le)
                        leB
                        kb
                        db
                        rge
                        rb
                        (SEUDrop DERet (shiftSubstEnvU sig rt env)) of
                        UnfoldRes vb eqSkB eqHB ->
                            case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb of
                                    Refl ->
                                        UnfoldRes
                                            ( VUArr
                                                (Is (substParamsU us (eraseTy a)))
                                                (Is (substParamsU (UVar Zero : shiftUs Zero us) (eraseTy b)))
                                                va
                                                vb
                                            )
                                            (case eqSkA of Refl -> case eqSkB of Refl -> Refl)
                                            (case eqHA of Refl -> case eqHB of Refl -> Refl)
unfoldRepU sig rt ls rsig (Succ fuel') bound (TAll _ _ (KTy _) b) us skels heights (LESucc le) leB (KAll _ _ kb) (DBAllIdx _ _ db) rge rty env =
    case rty of
        RTPhant -> case rge of {}
        RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
        RTAll _ _ rb ->
            case unfoldRepU
                sig
                rt
                ls
                rsig
                fuel'
                bound
                b
                (UVar Zero : shiftUs Zero us)
                (SKMatch : skels)
                (Zero : heights)
                le
                leB
                kb
                db
                rge
                rb
                (SEUDrop DEIdx (shiftSubstEnvU sig rt env)) of
                UnfoldRes vb eqSkB eqHB ->
                    case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                        Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb of
                            Refl ->
                                UnfoldRes
                                    (VUBox (Is (substParamsU (UVar Zero : shiftUs Zero us) (eraseTy b))) vb)
                                    (case eqSkB of Refl -> Refl)
                                    eqHB
unfoldRepU sig rt ls rsig (Succ fuel') bound (TCoArr _ _ b) us skels heights (LESucc le) leB (KCoArr _ _ kb) (DBCoArr _ _ db) rge rty env =
    case rty of
        RTPhant -> case rge of {}
        RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
        RTCoArr _ _ rb ->
            case unfoldRepU
                sig
                rt
                ls
                rsig
                fuel'
                bound
                b
                (UVar Zero : shiftUs Zero us)
                (SKMatch : skels)
                (Zero : heights)
                le
                leB
                kb
                db
                rge
                rb
                (SEUDrop DECoer (shiftSubstEnvU sig rt env)) of
                UnfoldRes vb eqSkB eqHB ->
                    case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                        Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb of
                            Refl ->
                                UnfoldRes
                                    (VUCoArr (Is (substParamsU (UVar Zero : shiftUs Zero us) (eraseTy b))) vb)
                                    (case eqSkB of Refl -> Refl)
                                    eqHB
unfoldRepU sig rt ls rsig (Succ fuel') bound (TCoArrR _ _ b) us skels heights (LESucc le) leB (KCoArrR _ _ kb) (DBCoArrR _ _ db) rge rty env =
    case rty of
        RTPhant -> case rge of {}
        RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
        RTCoArrR _ _ rb ->
            case unfoldRepU
                sig
                rt
                ls
                rsig
                fuel'
                bound
                b
                (UVar Zero : shiftUs Zero us)
                (SKMatch : skels)
                (Zero : heights)
                le
                leB
                kb
                db
                rge
                rb
                (SEUDrop DECoerR (shiftSubstEnvU sig rt env)) of
                UnfoldRes vb eqSkB eqHB ->
                    case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                        Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb of
                            Refl ->
                                UnfoldRes
                                    (VUCoArrR (Is (substParamsU (UVar Zero : shiftUs Zero us) (eraseTy b))) vb)
                                    (case eqSkB of Refl -> Refl)
                                    eqHB
unfoldRepU sig rt ls rsig (Succ fuel') bound (TCon d) us skels heights le leB hk db rge rty env =
    case hk of
        KCon ld ->
            unfoldConAppU sig rt ls rsig fuel' bound d [] us skels heights ld hk db rge rty Refl (case le of LESucc l -> l) leB env
unfoldRepU sig rt ls rsig (Succ fuel') bound (TApp f a) us skels heights le leB (KApp hf ha trk) (DBApp df da) rge rty env =
    case findConHeadFun f [a] env hf df of
        ConHeadFound d ts ld _ eqSp ->
            case tConSpineSound (TApp f a) eqSp of
                Refl ->
                    case tySizeConApp d ts of
                        Refl ->
                            case le of
                                LESucc leTs ->
                                    unfoldConAppU
                                        sig
                                        rt
                                        ls
                                        rsig
                                        fuel'
                                        bound
                                        d
                                        ts
                                        us
                                        skels
                                        heights
                                        ld
                                        (KApp hf ha trk)
                                        (DBApp df da)
                                        rge
                                        rty
                                        eqSp
                                        leTs
                                        leB
                                        env

-- | Substituting parameters into a nullary node leaves it unchanged.
substParamsUNodeNil ::
    foreach (us :: List U) (tag :: Nat) (datum :: Nat) ->
    substParamsU us (UNode tag datum []) :~: UNode tag datum []
substParamsUNodeNil [] _ _ = Refl
substParamsUNodeNil (_ : us) tag datum = substParamsUNodeNil us tag datum

-- | Congruence of 'skelUDeclCase' on a newtype along equal masked parameter shapes.
skelNewDeclCong ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (d :: Nat) (ks :: List Kind) (rep :: Ty) (a1 :: List SkelTy) (a2 :: List SkelTy) ->
    maskParamList SKMatch ks (rolesOf rt d) a1 :~: maskParamList SKMatch ks (rolesOf rt d) a2 ->
    skelUDeclCase sig rt fuel d a1 (Just (MkNewDecl ks rep))
        :~: skelUDeclCase sig rt fuel d a2 (Just (MkNewDecl ks rep))
skelNewDeclCong _ _ Zero _ _ _ _ _ _ = Refl
skelNewDeclCong _ _ (Succ _) _ _ _ _ _ Refl = Refl

-- | Congruence of 'uHeightDeclCase' on a newtype along equal masked parameter heights.
uHeightNewDeclCong ::
    foreach (sig :: Sig) (rt :: RoleTable) (fuel :: Nat) (d :: Nat) (ks :: List Kind) (rep :: Ty) (h1 :: List Nat) (h2 :: List Nat) ->
    maskParamList Zero ks (rolesOf rt d) h1 :~: maskParamList Zero ks (rolesOf rt d) h2 ->
    uHeightDeclCase sig rt fuel d h1 (Just (MkNewDecl ks rep))
        :~: uHeightDeclCase sig rt fuel d h2 (Just (MkNewDecl ks rep))
uHeightNewDeclCong _ _ Zero _ _ _ _ _ _ = Refl
uHeightNewDeclCong _ _ (Succ _) _ _ _ _ _ Refl = Refl

-- | Helper for 'unfoldRepU' on a saturated declaration application @tConApp d ts@.
unfoldConAppU ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (fuel :: Nat) (bound :: Nat) (d :: Nat) (ts :: List Ty) (us :: List U) (skels :: List SkelTy) (heights :: List Nat) ->
    Lookup sig d decl ->
    HasKind sig g (tConApp d ts) KType ->
    DeclBoundTy bound (tConApp d ts) ->
    RoleGe req RRep ->
    RoleTy rt rs (tConApp d ts) req ->
    tConSpine (tConApp d ts) :~: IsConSpine d ts ->
    LE (tyListSize ts) fuel ->
    LE bound (lenSig sig) ->
    SubstEnvU sig rt g rs us skels heights ->
    UnfoldRes
        sig
        rt
        (substParamsU us (eraseTy (tConApp d ts)))
        (skelUWith sig rt (lenSig sig) skels (eraseTy (tConApp d ts)))
        (uHeightWith sig rt (lenSig sig) heights (eraseTy (tConApp d ts)))
unfoldConAppU sig rt ls rsig fuel bound d ts us skels heights ld hk db rge rty eqSp leTs leB env =
    case eraseTConApp d ts of
        Refl -> case substParamsApplyTyU us (UNode Zero d []) (eraseTys ts) of
            Refl -> case substParamsUNodeNil us Zero d of
                Refl -> case splitDeclBound (TCon d) ts db of
                    DeclBoundSpine _ dbts -> case strictPosDeclAt d ls ld of
                        SPDeclData lks _ -> case lookupVal sig ld of
                            Is (MkDecl ks _) ->
                                case kindToKArgs (tConApp d ts) Refl (Is ks) ld hk eqSp of
                                    kargs -> case rolesDeclAt rsig ld of
                                        RolesDeclAt lr rk _ -> case rolesOfLookup rt lr of
                                            Refl ->
                                                case unfoldArgsU
                                                    sig
                                                    rt
                                                    ls
                                                    rsig
                                                    fuel
                                                    bound
                                                    ks
                                                    (rolesOf rt d)
                                                    ts
                                                    us
                                                    skels
                                                    heights
                                                    lks
                                                    kargs
                                                    dbts
                                                    (extractRoleSpineAcc (tConApp d ts) [] eqSp rge rty ANRNil lr rk kargs)
                                                    leTs
                                                    leB
                                                    env of
                                                    UnfoldArgsRes vargs eqKeepSk _ eqKeepH _ ->
                                                        case skelUConApp sig rt (lenSig sig) [] d (substParamsUs us (eraseTys ts)) of
                                                            Refl -> case skelUConApp sig rt (lenSig sig) skels d (eraseTys ts) of
                                                                Refl -> case uHeightConApp sig rt (lenSig sig) [] d (substParamsUs us (eraseTys ts)) of
                                                                    Refl -> case uHeightConApp sig rt (lenSig sig) heights d (eraseTys ts) of
                                                                        Refl -> case lookupDeclAtSound sig ld of
                                                                            Refl ->
                                                                                UnfoldRes
                                                                                    (VUDecl (Is d) (Is (substParamsUs us (eraseTys ts))) ld vargs)
                                                                                    (case eqKeepSk of Refl -> Refl)
                                                                                    (case eqKeepH of Refl -> Refl)
                        SPDeclNew lks _ -> case lookupVal sig ld of
                            Is (MkNewDecl ks rep) ->
                                case kindToKArgs (tConApp d ts) Refl (Is ks) ld hk eqSp of
                                    kargs -> case rolesNewAt rsig ld of
                                        RolesNewAt lr rk _ -> case rolesOfLookup rt lr of
                                            Refl ->
                                                case unfoldArgsU
                                                    sig
                                                    rt
                                                    ls
                                                    rsig
                                                    fuel
                                                    bound
                                                    ks
                                                    (rolesOf rt d)
                                                    ts
                                                    us
                                                    skels
                                                    heights
                                                    lks
                                                    kargs
                                                    dbts
                                                    (extractRoleSpineAcc (tConApp d ts) [] eqSp rge rty ANRNil lr rk kargs)
                                                    leTs
                                                    leB
                                                    env of
                                                    UnfoldArgsRes vargs _ eqMaskSk _ eqMaskH ->
                                                        case skelUConApp sig rt (lenSig sig) [] d (substParamsUs us (eraseTys ts)) of
                                                            Refl -> case skelUConApp sig rt (lenSig sig) skels d (eraseTys ts) of
                                                                Refl -> case uHeightConApp sig rt (lenSig sig) [] d (substParamsUs us (eraseTys ts)) of
                                                                    Refl -> case uHeightConApp sig rt (lenSig sig) heights d (eraseTys ts) of
                                                                        Refl -> case lookupDeclAtSound sig ld of
                                                                            Refl ->
                                                                                UnfoldRes
                                                                                    (VUNew (Is d) (Is (substParamsUs us (eraseTys ts))) ld vargs)
                                                                                    (skelNewDeclCong sig rt (lenSig sig) d ks rep (skelUsWith sig rt (lenSig sig) [] (substParamsUs us (eraseTys ts))) (skelUsWith sig rt (lenSig sig) skels (eraseTys ts)) eqMaskSk)
                                                                                    (uHeightNewDeclCong sig rt (lenSig sig) d ks rep (uHeightUs sig rt (lenSig sig) [] (substParamsUs us (eraseTys ts))) (uHeightUs sig rt (lenSig sig) heights (eraseTys ts)) eqMaskH)

-- | Instantiate a list of declaration arguments through 'SubstEnvU'.
unfoldArgsU ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (fuel :: Nat) (bound :: Nat) (ks :: List Kind) (drs :: List Role) (ts :: List Ty) (us :: List U) (skels :: List SkelTy) (heights :: List Nat) ->
    LogicalParamKinds d ks ->
    KArgs sig g ts ks kenv ->
    DeclBoundTys bound ts ->
    SpineRoleArgs rt rs drs ts ->
    LE (tyListSize ts) fuel ->
    LE bound (lenSig sig) ->
    SubstEnvU sig rt g rs us skels heights ->
    UnfoldArgsRes
        sig
        rt
        ks
        drs
        (substParamsUs us (eraseTys ts))
        (skelUsWith sig rt (lenSig sig) skels (eraseTys ts))
        (uHeightUs sig rt (lenSig sig) heights (eraseTys ts))
unfoldArgsU _ _ _ _ _ _ [] [] [] _ _ _ LPKNil KArgsNil DBTysNil SRANil _ _ _ =
    UnfoldArgsRes VUANil Refl Refl Refl Refl
unfoldArgsU _ _ _ _ _ _ (KUnboxed _ : _) _ _ _ _ _ (LPKCons dbk _) _ _ _ _ _ _ = case dbk of {}
unfoldArgsU _ _ _ _ _ _ (KFun _ _ _ : _) _ _ _ _ _ (LPKCons dbk _) _ _ _ _ _ _ = case dbk of {}
unfoldArgsU _ _ _ _ _ _ (KCoFun _ _ _ : _) _ _ _ _ _ (LPKCons dbk _) _ _ _ _ _ _ = case dbk of {}
unfoldArgsU sig rt ls rsig fuel bound (KType : ks) (r : drs) (t : ts) us skels heights (LPKCons DBKType lks) (KArgsCons kt krest) (DBTysCons dt dts) sra leTs leB env =
    case r of
        RPhant -> case sra of
            SRACons _ _ srest -> case unfoldArgsU sig rt ls rsig fuel bound ks drs ts us skels heights lks krest dts srest (leTrans (leSuccR (leAddR (tySize t) (tyListSize ts))) leTs) leB env of
                UnfoldArgsRes vrest eqKS eqMS eqKH eqMH ->
                    UnfoldArgsRes
                        (VUADrop Refl vrest)
                        eqKS
                        (case eqMS of Refl -> Refl)
                        eqKH
                        (case eqMH of Refl -> Refl)
            SRAConsDrop srest -> case unfoldArgsU sig rt ls rsig fuel bound ks drs ts us skels heights lks krest dts srest (leTrans (leSuccR (leAddR (tySize t) (tyListSize ts))) leTs) leB env of
                UnfoldArgsRes vrest eqKS eqMS eqKH eqMH ->
                    UnfoldArgsRes
                        (VUADrop Refl vrest)
                        eqKS
                        (case eqMS of Refl -> Refl)
                        eqKH
                        (case eqMH of Refl -> Refl)
        RRep -> case sra of
            SRACons rge rty srest ->
                case unfoldRepU sig rt ls rsig fuel bound t us skels heights (leTrans (leSuccR (leAddL (tySize t) (tyListSize ts))) leTs) leB kt dt (composeRoleGeRep rge RGRep) rty env of
                    UnfoldRes vt eqSkT eqHT ->
                        case unfoldArgsU sig rt ls rsig fuel bound ks drs ts us skels heights lks krest dts srest (leTrans (leSuccR (leAddR (tySize t) (tyListSize ts))) leTs) leB env of
                            UnfoldArgsRes vrest eqKS eqMS eqKH eqMH ->
                                UnfoldArgsRes
                                    (VUAKept (Is (substParamsU us (eraseTy t))) Refl vt vrest)
                                    (case eqSkT of Refl -> case eqKS of Refl -> Refl)
                                    (case eqSkT of Refl -> case eqMS of Refl -> Refl)
                                    (case eqHT of Refl -> case eqKH of Refl -> Refl)
                                    (case eqHT of Refl -> case eqMH of Refl -> Refl)
        RNom -> case sra of
            SRACons rge rty srest ->
                case unfoldRepU sig rt ls rsig fuel bound t us skels heights (leTrans (leSuccR (leAddL (tySize t) (tyListSize ts))) leTs) leB kt dt (composeRoleGeRep rge RGNom) rty env of
                    UnfoldRes vt eqSkT eqHT ->
                        case unfoldArgsU sig rt ls rsig fuel bound ks drs ts us skels heights lks krest dts srest (leTrans (leSuccR (leAddR (tySize t) (tyListSize ts))) leTs) leB env of
                            UnfoldArgsRes vrest eqKS eqMS eqKH eqMH ->
                                UnfoldArgsRes
                                    (VUAKept (Is (substParamsU us (eraseTy t))) Refl vt vrest)
                                    (case eqSkT of Refl -> case eqKS of Refl -> Refl)
                                    (case eqSkT of Refl -> case eqMS of Refl -> Refl)
                                    (case eqHT of Refl -> case eqKH of Refl -> Refl)
                                    (case eqHT of Refl -> case eqMH of Refl -> Refl)
unfoldArgsU sig rt ls rsig fuel bound (KTy _ : ks) (r : drs) (t : ts) us skels heights (LPKCons (DBKTy _) lks) (KArgsCons _ krest) (DBTysCons _ dts) sra leTs leB env =
    case r of
        RPhant -> case sra of
            SRACons _ _ srest -> case unfoldArgsU sig rt ls rsig fuel bound ks drs ts us skels heights lks krest dts srest (leTrans (leSuccR (leAddR (tySize t) (tyListSize ts))) leTs) leB env of
                UnfoldArgsRes vrest eqKS eqMS eqKH eqMH ->
                    UnfoldArgsRes (VUADrop Refl vrest) eqKS (case eqMS of Refl -> Refl) eqKH (case eqMH of Refl -> Refl)
            SRAConsDrop srest -> case unfoldArgsU sig rt ls rsig fuel bound ks drs ts us skels heights lks krest dts srest (leTrans (leSuccR (leAddR (tySize t) (tyListSize ts))) leTs) leB env of
                UnfoldArgsRes vrest eqKS eqMS eqKH eqMH ->
                    UnfoldArgsRes (VUADrop Refl vrest) eqKS (case eqMS of Refl -> Refl) eqKH (case eqMH of Refl -> Refl)
        RRep -> case sra of
            SRACons _ _ srest -> case unfoldArgsU sig rt ls rsig fuel bound ks drs ts us skels heights lks krest dts srest (leTrans (leSuccR (leAddR (tySize t) (tyListSize ts))) leTs) leB env of
                UnfoldArgsRes vrest eqKS eqMS eqKH eqMH ->
                    UnfoldArgsRes (VUADrop Refl vrest) eqKS (case eqMS of Refl -> Refl) eqKH (case eqMH of Refl -> Refl)
        RNom -> case sra of
            SRACons _ _ srest -> case unfoldArgsU sig rt ls rsig fuel bound ks drs ts us skels heights lks krest dts srest (leTrans (leSuccR (leAddR (tySize t) (tyListSize ts))) leTs) leB env of
                UnfoldArgsRes vrest eqKS eqMS eqKH eqMH ->
                    UnfoldArgsRes (VUADrop Refl vrest) eqKS (case eqMS of Refl -> Refl) eqKH (case eqMH of Refl -> Refl)

--------------------------------------------------------------------------------
-- Newtype unfolding and JoinRep shape invariance
--------------------------------------------------------------------------------

-- | Result of unfolding one top-level newtype 'VUNew' step on 'ValidU'.
data UnfoldNewtypeRes (sig :: Sig) (rt :: RoleTable) (u :: U) where
    UnfoldNewtypeRes ::
        Is u' ->
        ValidU sig rt u' ->
        JoinRep sig rt u u' ->
        skelU0 sig rt u :~: skelU0 sig rt u' ->
        uHeight0 sig rt u :~: Succ (uHeight0 sig rt u') ->
        UnfoldNewtypeRes sig rt u

-- | Unfold one strictly acyclic newtype application while preserving 'skelU0' and strictly dropping 'uHeight0'.
unfoldNewtypeValidU ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkNewDecl ks rep) ->
    ValidUArgs sig rt ks (rolesOf rt d) as ->
    UnfoldNewtypeRes sig rt (uConApp d as)
unfoldNewtypeValidU sig rt d as ws ls rsig ld vargs =
    case lookupVal sig ld of
        Is (MkNewDecl ks rep) ->
            case wfNewAt ws ld of
                WfNew _ hrep _ ->
                    case rolesNewAt rsig ld of
                        RolesNewAt lr rk rrep -> case rolesOfLookup rt lr of
                            Refl -> case strictPosDeclAt d ls ld of
                                SPDeclNew lks drep ->
                                    unfoldNewtypeFuel sig rt d as ks rep (lenSig sig) Refl ws ls rsig ld vargs hrep rk rrep lks drep

-- | Helper for 'unfoldNewtypeValidU' matching @lenSig sig@ by equations before building 'SubstEnvU'.
unfoldNewtypeFuel ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (as :: List U) (ks :: List Kind) (rep :: Ty) (fuel :: Nat) ->
    fuel :~: lenSig sig ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkNewDecl ks rep) ->
    ValidUArgs sig rt ks (rolesOf rt d) as ->
    HasKind sig (paramCtx ks) rep KType ->
    RoleKinds rt (rolesOf rt d) ks [] ->
    RoleTy rt (revRoles (rolesOf rt d)) rep RRep ->
    LogicalParamKinds d ks ->
    DeclBoundTy d rep ->
    UnfoldNewtypeRes sig rt (uConApp d as)
unfoldNewtypeFuel sig _ _ _ _ _ Zero eqFuel _ _ _ ld _ _ _ _ _ _ =
    case eqFuel of
        Refl -> case lookupLtLenSig sig ld of {}
unfoldNewtypeFuel sig rt d as ks rep (Succ f') eqFuel _ ls rsig ld vargs hrep rk rrep lks drep =
    case eqFuel of
        Refl ->
            let ltD = lookupLtLenSig sig ld
                leD = invLTSucc' ltD
                leDSig = leSuccR leD
                env = buildSubstEnvAcc sig rt ks (rolesOf rt d) as lks vargs SEUNil
             in case unfoldRepU sig rt ls rsig (tySize rep) d rep (revUs as) (revSkels (maskParamList SKMatch ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] as))) (revNats (maskParamList Zero ks (rolesOf rt d) (uHeightUs sig rt (lenSig sig) [] as))) (leRefl (tySize rep)) leDSig hrep drep RGRep rrep env of
                    UnfoldRes vrep eqSkRep eqHRep ->
                        let jr :: JoinRep sig rt (uConApp d as) (substParamsU (revUs as) (eraseTy rep))
                            jr =
                                joinRepStep
                                    ( PRNew
                                        (uConSpineConApp d as)
                                        ld
                                        (sameLenRoleKinds (rolesOf rt d) ks as rk vargs)
                                        (parRoleArgsRefl sig rt (rolesOf rt d) as (validUArgsPrefixLen ks (rolesOf rt d) as vargs))
                                    )
                         in case skelUConApp sig rt (lenSig sig) [] d as of
                                Refl -> case uHeightConApp sig rt (lenSig sig) [] d as of
                                    Refl -> case lookupDeclAtSound sig ld of
                                        Refl -> case skelUFuelIndep sig rt ls d f' (Succ f') (revSkels (maskParamList SKMatch ks (rolesOf rt d) (skelUsWith sig rt (Succ f') [] as))) rep leD leDSig drep of
                                            Refl -> case uHeightFuelIndep sig rt ls d f' (Succ f') (revNats (maskParamList Zero ks (rolesOf rt d) (uHeightUs sig rt (Succ f') [] as))) rep leD leDSig drep of
                                                Refl ->
                                                    UnfoldNewtypeRes
                                                        (Is (substParamsU (revUs as) (eraseTy rep)))
                                                        vrep
                                                        jr
                                                        (case eqSkRep of Refl -> Refl)
                                                        (case eqHRep of Refl -> Refl)

-- | Extract 'LE' bound for the left branch of 'maxNat'.
leMaxListHead :: foreach (m :: Nat) (n :: Nat) -> LE (maxNat m n) b -> LE m b
leMaxListHead m n le = leTrans (leMaxL m n) le

-- | Extract 'LE' bound for the right branch of 'maxNat'.
leMaxListTail :: foreach (m :: Nat) (n :: Nat) -> LE (maxNat m n) b -> LE n b
leMaxListTail m n le = leTrans (leMaxR m n) le

-- | Extract the child list of a 'UNode' given a propositional equality.
unNodeArgs :: foreach (u :: U) -> u :~: UNode tag datum as -> Is as
unNodeArgs (UNode _ _ as) Refl = Is as
unNodeArgs (UVar _) eq = case eq of {}
unNodeArgs (UTyApp _ _) eq = case eq of {}
unNodeArgs (UBind _) eq = case eq of {}

-- | Representational joinability preserves 'skelU0' on 'ValidU' derivations.
joinRepValidU ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (b1 :: Nat) (b2 :: Nat) (u1 :: U) (u2 :: U) ->
    ValidU sig rt u1 ->
    ValidU sig rt u2 ->
    LE (uHeight0 sig rt u1) b1 ->
    LE (uHeight0 sig rt u2) b2 ->
    JoinRep sig rt u1 u2 ->
    skelU0 sig rt u1 :~: skelU0 sig rt u2
joinRepValidU sig rt ws ls rsig b1 b2 _ u2 (VUNew (Is d) (Is as) ld vargs) v2 le1 le2 jr =
    case unfoldNewtypeValidU sig rt d as ws ls rsig ld vargs of
        UnfoldNewtypeRes (Is u1') v1' jr1 eqSk1 eqH1 ->
            case eqH1 of
                Refl -> case b1 of
                    Zero -> case le1 of {}
                    Succ b1' -> case le1 of
                        LESucc le1' ->
                            case joinRepValidU sig rt ws ls rsig b1' b2 u1' u2 v1' v2 le1' le2 (joinRepTrans sig rt rsig (uConApp d as) (joinRepSym jr1) jr) of
                                Refl -> eqSk1
joinRepValidU sig rt ws ls rsig b1 b2 u1 _ v1 (VUNew (Is d) (Is as) ld vargs) le1 le2 jr =
    case unfoldNewtypeValidU sig rt d as ws ls rsig ld vargs of
        UnfoldNewtypeRes (Is u2') v2' jr2 eqSk2 eqH2 ->
            case eqH2 of
                Refl -> case b2 of
                    Zero -> case le2 of {}
                    Succ b2' -> case le2 of
                        LESucc le2' ->
                            case joinRepValidU sig rt ws ls rsig b1 b2' u1 u2' v1 v2' le1 le2' (joinRepTrans sig rt rsig (uConApp d as) jr jr2) of
                                Refl -> case eqSk2 of Refl -> Refl
joinRepValidU _ _ _ _ _ _ _ _ _ VUMatch VUMatch _ _ _ = Refl
joinRepValidU _ _ _ _ _ _ _ _ _ VUMult VUMult _ _ _ = Refl
joinRepValidU sig rt _ _ _ _ _ _ _ (VUPrim _) (VUPrim _) _ _ jr =
    case nodeJoinRepSucc sig rt [] [] jr of
        NodeJoinRepSucc _ -> Refl
joinRepValidU sig rt ws ls rsig b1 b2 u1 u2 (VUArr (Is a1) (Is body1) va1 vb1) (VUArr (Is a2) (Is body2) va2 vb2) le1 le2 jr =
    case unNodeArgs u1 Refl of
        Is as1 -> case unNodeArgs u2 Refl of
            Is as2 ->
                case nodeJoinRepSucc sig rt as1 as2 jr of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 jra (ACons2 jrb ANil2))))) ->
                        case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb1 of
                            Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb2 of
                                Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb1 of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb2 of
                                        Refl ->
                                            case joinRepValidU
                                                sig
                                                rt
                                                ws
                                                ls
                                                rsig
                                                b1
                                                b2
                                                a1
                                                a2
                                                va1
                                                va2
                                                (leMaxListHead (uHeight0 sig rt a1) (uHeight0 sig rt body1) le1)
                                                (leMaxListHead (uHeight0 sig rt a2) (uHeight0 sig rt body2) le2)
                                                jra of
                                                Refl ->
                                                    case joinRepValidU
                                                        sig
                                                        rt
                                                        ws
                                                        ls
                                                        rsig
                                                        b1
                                                        b2
                                                        body1
                                                        body2
                                                        vb1
                                                        vb2
                                                        (leMaxListTail (uHeight0 sig rt a1) (uHeight0 sig rt body1) le1)
                                                        (leMaxListTail (uHeight0 sig rt a2) (uHeight0 sig rt body2) le2)
                                                        (bindJoinRep jrb) of
                                                        Refl -> Refl
joinRepValidU sig rt ws ls rsig b1 b2 u1 u2 (VUBox (Is body1) vb1) (VUBox (Is body2) vb2) le1 le2 jr =
    case unNodeArgs u1 Refl of
        Is as1 -> case unNodeArgs u2 Refl of
            Is as2 ->
                case nodeJoinRepSucc sig rt as1 as2 jr of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jrb ANil2))) ->
                        case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb1 of
                            Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb2 of
                                Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb1 of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb2 of
                                        Refl ->
                                            case joinRepValidU sig rt ws ls rsig b1 b2 body1 body2 vb1 vb2 le1 le2 (bindJoinRep jrb) of
                                                Refl -> Refl
joinRepValidU sig rt ws ls rsig b1 b2 u1 u2 (VUCoArr (Is body1) vb1) (VUCoArr (Is body2) vb2) le1 le2 jr =
    case unNodeArgs u1 Refl of
        Is as1 -> case unNodeArgs u2 Refl of
            Is as2 ->
                case nodeJoinRepSucc sig rt as1 as2 jr of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jrb ANil2))) ->
                        case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb1 of
                            Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb2 of
                                Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb1 of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb2 of
                                        Refl ->
                                            case joinRepValidU sig rt ws ls rsig b1 b2 body1 body2 vb1 vb2 le1 le2 (bindJoinRep jrb) of
                                                Refl -> Refl
joinRepValidU sig rt ws ls rsig b1 b2 u1 u2 (VUCoArrR (Is body1) vb1) (VUCoArrR (Is body2) vb2) le1 le2 jr =
    case unNodeArgs u1 Refl of
        Is as1 -> case unNodeArgs u2 Refl of
            Is as2 ->
                case nodeJoinRepSucc sig rt as1 as2 jr of
                    NodeJoinRepSucc (ACons2 _ (ACons2 _ (ACons2 jrb ANil2))) ->
                        case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb1 of
                            Refl -> case uHeightEnvIndep sig rt (lenSig sig) [Zero] [] vb2 of
                                Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb1 of
                                    Refl -> case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb2 of
                                        Refl ->
                                            case joinRepValidU sig rt ws ls rsig b1 b2 body1 body2 vb1 vb2 le1 le2 (bindJoinRep jrb) of
                                                Refl -> Refl
joinRepValidU sig rt ws ls rsig b1 b2 _ _ (VUDecl (Is d1) (Is as1) ld1 vargs1) (VUDecl (Is d2) (Is as2) ld2 vargs2) le1 le2 jr =
    case nodeJoinRepData sig rt d1 d2 as1 as2 (lookupAlgInd ld1) (lookupAlgInd ld2) jr of
        NodeJoinRepDataOver eqF1 _ ->
            case lookupVal sig ld1 of
                Is (MkDecl ks1 _) ->
                    case validUArgsPrefixLen ks1 (rolesOf rt d1) as1 vargs1 of
                        Refl -> case eqF1 of {}
        NodeJoinRepData jra ->
            case lookupUnique ld1 ld2 of
                Refl -> case lookupVal sig ld1 of
                    Is (MkDecl ks _) ->
                        case skelUConApp sig rt (lenSig sig) [] d1 as1 of
                            Refl -> case skelUConApp sig rt (lenSig sig) [] d1 as2 of
                                Refl -> case uHeightConApp sig rt (lenSig sig) [] d1 as1 of
                                    Refl -> case uHeightConApp sig rt (lenSig sig) [] d1 as2 of
                                        Refl -> case lookupDeclAtSound sig ld1 of
                                            Refl ->
                                                case joinRepValidUArgs sig rt ws ls rsig b1 b2 ks (rolesOf rt d1) as1 as2 vargs1 vargs2 le1 le2 jra of
                                                    Refl -> Refl
joinRepValidU sig rt _ _ _ _ _ _ u2 (VUDecl (Is d1) (Is as1) ld1 _) VUMatch _ _ jr = case unNodeArgs u2 Refl of Is bs -> nodeJoinRepDataSucc sig rt d1 as1 bs (lookupAlgInd ld1) jr
joinRepValidU sig rt _ _ _ _ _ _ u2 (VUDecl (Is d1) (Is as1) ld1 _) VUMult _ _ jr = case unNodeArgs u2 Refl of Is bs -> nodeJoinRepDataSucc sig rt d1 as1 bs (lookupAlgInd ld1) jr
joinRepValidU sig rt _ _ _ _ _ _ u2 (VUDecl (Is d1) (Is as1) ld1 _) (VUPrim _) _ _ jr = case unNodeArgs u2 Refl of Is bs -> nodeJoinRepDataSucc sig rt d1 as1 bs (lookupAlgInd ld1) jr
joinRepValidU sig rt _ _ _ _ _ _ u2 (VUDecl (Is d1) (Is as1) ld1 _) (VUArr _ _ _ _) _ _ jr = case unNodeArgs u2 Refl of Is bs -> nodeJoinRepDataSucc sig rt d1 as1 bs (lookupAlgInd ld1) jr
joinRepValidU sig rt _ _ _ _ _ _ u2 (VUDecl (Is d1) (Is as1) ld1 _) (VUBox _ _) _ _ jr = case unNodeArgs u2 Refl of Is bs -> nodeJoinRepDataSucc sig rt d1 as1 bs (lookupAlgInd ld1) jr
joinRepValidU sig rt _ _ _ _ _ _ u2 (VUDecl (Is d1) (Is as1) ld1 _) (VUCoArr _ _) _ _ jr = case unNodeArgs u2 Refl of Is bs -> nodeJoinRepDataSucc sig rt d1 as1 bs (lookupAlgInd ld1) jr
joinRepValidU sig rt _ _ _ _ _ _ u2 (VUDecl (Is d1) (Is as1) ld1 _) (VUCoArrR _ _) _ _ jr = case unNodeArgs u2 Refl of Is bs -> nodeJoinRepDataSucc sig rt d1 as1 bs (lookupAlgInd ld1) jr
joinRepValidU sig rt _ _ _ _ _ u1 _ VUMatch (VUDecl (Is d2) (Is as2) ld2 _) _ _ jr = case unNodeArgs u1 Refl of Is bs -> nodeJoinRepDataSucc sig rt d2 as2 bs (lookupAlgInd ld2) (joinRepSym jr)
joinRepValidU sig rt _ _ _ _ _ u1 _ VUMult (VUDecl (Is d2) (Is as2) ld2 _) _ _ jr = case unNodeArgs u1 Refl of Is bs -> nodeJoinRepDataSucc sig rt d2 as2 bs (lookupAlgInd ld2) (joinRepSym jr)
joinRepValidU sig rt _ _ _ _ _ u1 _ (VUPrim _) (VUDecl (Is d2) (Is as2) ld2 _) _ _ jr = case unNodeArgs u1 Refl of Is bs -> nodeJoinRepDataSucc sig rt d2 as2 bs (lookupAlgInd ld2) (joinRepSym jr)
joinRepValidU sig rt _ _ _ _ _ u1 _ (VUArr _ _ _ _) (VUDecl (Is d2) (Is as2) ld2 _) _ _ jr = case unNodeArgs u1 Refl of Is bs -> nodeJoinRepDataSucc sig rt d2 as2 bs (lookupAlgInd ld2) (joinRepSym jr)
joinRepValidU sig rt _ _ _ _ _ u1 _ (VUBox _ _) (VUDecl (Is d2) (Is as2) ld2 _) _ _ jr = case unNodeArgs u1 Refl of Is bs -> nodeJoinRepDataSucc sig rt d2 as2 bs (lookupAlgInd ld2) (joinRepSym jr)
joinRepValidU sig rt _ _ _ _ _ u1 _ (VUCoArr _ _) (VUDecl (Is d2) (Is as2) ld2 _) _ _ jr = case unNodeArgs u1 Refl of Is bs -> nodeJoinRepDataSucc sig rt d2 as2 bs (lookupAlgInd ld2) (joinRepSym jr)
joinRepValidU sig rt _ _ _ _ _ u1 _ (VUCoArrR _ _) (VUDecl (Is d2) (Is as2) ld2 _) _ _ jr = case unNodeArgs u1 Refl of Is bs -> nodeJoinRepDataSucc sig rt d2 as2 bs (lookupAlgInd ld2) (joinRepSym jr)
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMatch VUMult _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMatch (VUPrim _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMatch (VUArr _ _ _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMatch (VUBox _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMatch (VUCoArr _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMatch (VUCoArrR _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMult VUMatch _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMult (VUPrim _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMult (VUArr _ _ _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMult (VUBox _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMult (VUCoArr _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 VUMult (VUCoArrR _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUPrim _) VUMatch _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUPrim _) VUMult _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUPrim _) (VUArr _ _ _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUPrim _) (VUBox _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUPrim _) (VUCoArr _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUPrim _) (VUCoArrR _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUArr _ _ _ _) VUMatch _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUArr _ _ _ _) VUMult _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUArr _ _ _ _) (VUPrim _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUArr _ _ _ _) (VUBox _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUArr _ _ _ _) (VUCoArr _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUArr _ _ _ _) (VUCoArrR _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUBox _ _) VUMatch _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUBox _ _) VUMult _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUBox _ _) (VUPrim _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUBox _ _) (VUArr _ _ _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUBox _ _) (VUCoArr _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUBox _ _) (VUCoArrR _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArr _ _) VUMatch _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArr _ _) VUMult _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArr _ _) (VUPrim _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArr _ _) (VUArr _ _ _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArr _ _) (VUBox _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArr _ _) (VUCoArrR _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArrR _ _) VUMatch _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArrR _ _) VUMult _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArrR _ _) (VUPrim _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArrR _ _) (VUArr _ _ _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArrR _ _) (VUBox _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}
joinRepValidU sig rt _ _ _ _ _ u1 u2 (VUCoArrR _ _) (VUCoArr _ _) _ _ jr = case unNodeArgs u1 Refl of Is as1 -> case unNodeArgs u2 Refl of Is as2 -> case nodeJoinRepSucc sig rt as1 as2 jr of {}

-- | Helper for 'joinRepValidU' across algebraic datatype argument lists.
joinRepValidUArgs ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (b1 :: Nat) (b2 :: Nat) (ks :: List Kind) (rs :: List Role) (as1 :: List U) (as2 :: List U) ->
    ValidUArgs sig rt ks rs as1 ->
    ValidUArgs sig rt ks rs as2 ->
    LE (maxListNat (keepParamList ks rs (uHeightUs sig rt (lenSig sig) [] as1))) b1 ->
    LE (maxListNat (keepParamList ks rs (uHeightUs sig rt (lenSig sig) [] as2))) b2 ->
    JoinRoleArgs sig rt rs as1 as2 ->
    keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] as1)
        :~: keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] as2)
joinRepValidUArgs _ _ _ _ _ _ _ [] [] [] [] VUANil VUANil _ _ JRANil = Refl
joinRepValidUArgs sig rt ws ls rsig b1 b2 (k : ks) (r : rs) (a1 : as1) (a2 : as2) (VUAKept (Is _) eq1 va1 rest1) (VUAKept (Is _) eq2 va2 rest2) le1 le2 (JRACons jrole jrest) =
    case eq1 of
        Refl ->
            let jra = case jrole of
                    JRNom jn -> joinNomToRep sig rt a1 a2 jn
                    JRRep jr -> jr
             in case joinRepValidU
                    sig
                    rt
                    ws
                    ls
                    rsig
                    b1
                    b2
                    a1
                    a2
                    va1
                    va2
                    (leMaxListHead (uHeight0 sig rt a1) (maxListNat (keepParamList ks rs (uHeightUs sig rt (lenSig sig) [] as1))) le1)
                    (leMaxListHead (uHeight0 sig rt a2) (maxListNat (keepParamList ks rs (uHeightUs sig rt (lenSig sig) [] as2))) le2)
                    jra of
                    Refl ->
                        case joinRepValidUArgs
                            sig
                            rt
                            ws
                            ls
                            rsig
                            b1
                            b2
                            ks
                            rs
                            as1
                            as2
                            rest1
                            rest2
                            (leMaxListTail (uHeight0 sig rt a1) (maxListNat (keepParamList ks rs (uHeightUs sig rt (lenSig sig) [] as1))) le1)
                            (leMaxListTail (uHeight0 sig rt a2) (maxListNat (keepParamList ks rs (uHeightUs sig rt (lenSig sig) [] as2))) le2)
                            jrest of
                            Refl -> Refl
joinRepValidUArgs sig rt ws ls rsig b1 b2 (k : ks) (r : rs) (_ : as1) (_ : as2) (VUADrop eq1 rest1) (VUADrop _ rest2) le1 le2 (JRACons _ jrest) =
    case eq1 of
        Refl -> joinRepValidUArgs sig rt ws ls rsig b1 b2 ks rs as1 as2 rest1 rest2 le1 le2 jrest
joinRepValidUArgs _ _ _ _ _ _ _ (_ : _) (_ : _) (_ : _) (_ : _) (VUAKept _ eq1 _ _) (VUADrop eq2 _) _ _ _ =
    case eq1 of Refl -> case eq2 of {}
joinRepValidUArgs _ _ _ _ _ _ _ (_ : _) (_ : _) (_ : _) (_ : _) (VUADrop eq1 _) (VUAKept _ eq2 _ _) _ _ _ =
    case eq1 of Refl -> case eq2 of {}

-- | Closed nominal coercions preserve 'skel0' between Level-0 logical types.
coPreservesSkel ::
    foreach (sig :: Sig) (rt :: RoleTable) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    LogicalKind sig [] L0 t1 k1 ->
    LogicalKind sig [] L0 t2 k2 ->
    CoHas sig [] co t1 t2 ->
    skel0 sig rt t1 :~: skel0 sig rt t2
coPreservesSkel sig rt co t1 t2 ws ls lr = coPreservesSkelOpen sig rt [] co t1 t2 ws ls lr NCNil NTVNil

{- | Nominal coercions preserve 'skel0' between Level-0 logical types, in a
context without coercion variables and without type variables of kind
'KType'.
-}
coPreservesSkelOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    NoTypeVarCtx g ->
    LogicalKind sig g L0 t1 k1 ->
    LogicalKind sig g L0 t2 k2 ->
    CoHas sig g co t1 t2 ->
    skel0 sig rt t1 :~: skel0 sig rt t2
coPreservesSkelOpen sig rt g co t1 t2 ws ls lr@(MkLeastRoles rsig _) nc ntv kt1 kt2 hco =
    joinRepValidU
        sig
        rt
        ws
        ls
        rsig
        (uHeight0 sig rt (eraseTy t1))
        (uHeight0 sig rt (eraseTy t2))
        (eraseTy t1)
        (eraseTy t2)
        (logicalKindToValidU sig rt rsig t1 ntv kt1)
        (logicalKindToValidU sig rt rsig t2 ntv kt2)
        (leRefl (uHeight0 sig rt (eraseTy t1)))
        (leRefl (uHeight0 sig rt (eraseTy t2)))
        (joinNomToRep sig rt (eraseTy t1) (eraseTy t2) (completeN sig rt g co ws lr nc hco))

-- | Closed representational coercions preserve 'skel0' between Level-0 logical types.
rcoPreservesSkel ::
    foreach (sig :: Sig) (rt :: RoleTable) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    LogicalKind sig [] L0 t1 k1 ->
    LogicalKind sig [] L0 t2 k2 ->
    RCoHas sig [] rco t1 t2 ->
    skel0 sig rt t1 :~: skel0 sig rt t2
rcoPreservesSkel sig rt rco t1 t2 ws ls lr = rcoPreservesSkelOpen sig rt [] rco t1 t2 ws ls lr NCNil NTVNil

{- | Representational coercions preserve 'skel0' between Level-0 logical
types, in a context without coercion variables and without type variables
of kind 'KType'.
-}
rcoPreservesSkelOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    NoTypeVarCtx g ->
    LogicalKind sig g L0 t1 k1 ->
    LogicalKind sig g L0 t2 k2 ->
    RCoHas sig g rco t1 t2 ->
    skel0 sig rt t1 :~: skel0 sig rt t2
rcoPreservesSkelOpen sig rt g rco t1 t2 ws ls lr@(MkLeastRoles rsig _) nc ntv kt1 kt2 hrco =
    joinRepValidU
        sig
        rt
        ws
        ls
        rsig
        (uHeight0 sig rt (eraseTy t1))
        (uHeight0 sig rt (eraseTy t2))
        (eraseTy t1)
        (eraseTy t2)
        (logicalKindToValidU sig rt rsig t1 ntv kt1)
        (logicalKindToValidU sig rt rsig t2 ntv kt2)
        (leRefl (uHeight0 sig rt (eraseTy t1)))
        (leRefl (uHeight0 sig rt (eraseTy t2)))
        (completeR sig rt g rco ws lr nc hrco)

--------------------------------------------------------------------------------
-- Declaration-boundedness of SkelTy, OpenSkel, and compiled PosCodes
--------------------------------------------------------------------------------

-- | Looking up in 'DeclBoundSkels' yields a 'DeclBoundSkel'.
nthSkelBounded ::
    foreach (env :: List SkelTy) (x :: Nat) ->
    DeclBoundSkels bound env ->
    DeclBoundSkel bound (nthSkel env x)
nthSkelBounded [] _ DBSKNil = DBSKMatch
nthSkelBounded (_ : _) Zero (DBSKCons db _) = db
nthSkelBounded (_ : xs) (Succ x) (DBSKCons _ dbs) = nthSkelBounded xs x dbs

-- | 'keepParamList' preserves 'DeclBoundSkels'.
keepParamBoundedSkel ::
    foreach (ks :: List Kind) (rs :: List Role) (ss :: List SkelTy) ->
    DeclBoundSkels bound ss ->
    DeclBoundSkels bound (keepParamList ks rs ss)
keepParamBoundedSkel (k : ks) (r : rs) (_ : ss) (DBSKCons db rest) = case keepParam k r of
    True -> DBSKCons db (keepParamBoundedSkel ks rs ss rest)
    False -> keepParamBoundedSkel ks rs ss rest
keepParamBoundedSkel [] _ _ _ = DBSKNil
keepParamBoundedSkel (_ : _) [] _ _ = DBSKNil
keepParamBoundedSkel (_ : _) (_ : _) [] DBSKNil = DBSKNil

-- | 'maskParamList' preserves 'DeclBoundSkels'.
maskParamBoundedSkel ::
    foreach (ks :: List Kind) (rs :: List Role) (ss :: List SkelTy) ->
    DeclBoundSkels bound ss ->
    DeclBoundSkels bound (maskParamList SKMatch ks rs ss)
maskParamBoundedSkel (k : ks) (r : rs) (_ : ss) (DBSKCons db rest) = case keepParam k r of
    True -> DBSKCons db (maskParamBoundedSkel ks rs ss rest)
    False -> DBSKCons DBSKMatch (maskParamBoundedSkel ks rs ss rest)
maskParamBoundedSkel [] _ _ _ = DBSKNil
maskParamBoundedSkel (_ : _) [] _ _ = DBSKNil
maskParamBoundedSkel (_ : _) (_ : _) [] DBSKNil = DBSKNil

-- | 'revAppendSkels' preserves 'DeclBoundSkels'.
revAppendBoundedSkel ::
    foreach (ss :: List SkelTy) (acc :: List SkelTy) ->
    DeclBoundSkels bound ss ->
    DeclBoundSkels bound acc ->
    DeclBoundSkels bound (revAppendSkels ss acc)
revAppendBoundedSkel [] _ DBSKNil acc = acc
revAppendBoundedSkel (s : ss) acc (DBSKCons db rest) dacc =
    revAppendBoundedSkel ss (s : acc) rest (DBSKCons db dacc)

-- | 'skelUWith' on a declaration-bounded erased type produces a declaration-bounded 'SkelTy'.
skelUWithBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (fuel :: Nat) (boundTy :: Nat) (boundOut :: Nat) (env :: List SkelTy) (t :: Ty) ->
    LE boundTy fuel ->
    LE boundTy boundOut ->
    DeclBoundSkels boundOut env ->
    DeclBoundTy boundTy t ->
    DeclBoundSkel boundOut (skelUWith sig rt fuel env (eraseTy t))
skelUWithBounded _ _ _ _ _ _ env (TVar x) _ _ denv DBVar = nthSkelBounded env x denv
skelUWithBounded _ _ _ _ _ _ _ TMatchability _ _ _ DBMatch = DBSKMatch
skelUWithBounded _ _ _ _ _ _ _ TMultiplicity _ _ _ DBMultiplicity = DBSKMult
skelUWithBounded _ _ _ _ _ _ _ TMultOne _ _ _ DBMultOne = DBSKMatch
skelUWithBounded _ _ _ _ _ _ _ TMultMany _ _ _ DBMultMany = DBSKMatch
skelUWithBounded _ _ _ _ _ _ _ (TMultMul _ _) _ _ _ (DBMultMul _ _) = DBSKMatch
skelUWithBounded _ _ _ _ _ _ _ (TPrim _) _ _ _ DBPrim = DBSKPrim
skelUWithBounded sig rt ls fuel bTy bOut env (TArr _ _ _ a b) leF leO denv (DBArr _ _ da db) =
    case skelUWithDropShift sig rt fuel [] SKMatch env (eraseTy b) of
        Refl ->
            DBSKArr
                (skelUWithBounded sig rt ls fuel bTy bOut env a leF leO denv da)
                (skelUWithBounded sig rt ls fuel bTy bOut env b leF leO denv db)
skelUWithBounded sig rt ls fuel bTy bOut env (TPi _ _ _ a b) leF leO denv (DBPi _ da db) =
    DBSKArr
        (skelUWithBounded sig rt ls fuel bTy bOut env a leF leO denv da)
        (skelUWithBounded sig rt ls fuel bTy bOut (SKMatch : env) b leF leO (DBSKCons DBSKMatch denv) db)
skelUWithBounded sig rt ls fuel bTy bOut env (TAll _ _ (KTy _) b) leF leO denv (DBAllIdx _ _ db) =
    DBSKBox (skelUWithBounded sig rt ls fuel bTy bOut (SKMatch : env) b leF leO (DBSKCons DBSKMatch denv) db)
skelUWithBounded sig rt ls fuel bTy bOut env (TCoArr _ _ b) leF leO denv (DBCoArr _ _ db) =
    DBSKCoArr (skelUWithBounded sig rt ls fuel bTy bOut (SKMatch : env) b leF leO (DBSKCons DBSKMatch denv) db)
skelUWithBounded sig rt ls fuel bTy bOut env (TCoArrR _ _ b) leF leO denv (DBCoArrR _ _ db) =
    DBSKCoArrR (skelUWithBounded sig rt ls fuel bTy bOut (SKMatch : env) b leF leO (DBSKCons DBSKMatch denv) db)
skelUWithBounded sig rt ls fuel _ bOut _ (TCon d) leF leO _ (DBCon lt) =
    skelUDeclBounded sig rt ls fuel d bOut [] (ltLeTrans lt leF) (ltLeTrans lt leO) DBSKNil
skelUWithBounded sig rt ls fuel bTy bOut env (TApp f a) leF leO denv (DBApp df da) =
    skelUSpineBounded
        sig
        rt
        ls
        fuel
        bTy
        bOut
        env
        f
        [skelUWith sig rt fuel env (eraseTy a)]
        leF
        leO
        denv
        df
        (DBSKCons (skelUWithBounded sig rt ls fuel bTy bOut env a leF leO denv da) DBSKNil)
skelUWithBounded _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ _ (DBPro _ _ _) = DBSKMatch
skelUWithBounded _ _ _ _ _ _ env (TTm e) _ _ denv (DBTm nt) = case termEraseHead e nt of
    TEHVar (Is x) -> nthSkelBounded env x denv
    TEHLit -> DBSKMatch
    TEHLam -> DBSKMatch
    TEHPack -> DBSKMatch
    TEHOpen -> DBSKMatch
    TEHApp -> DBSKMatch
    TEHCon -> DBSKMatch
    TEHCase -> DBSKMatch
    TEHIntAdd -> DBSKMatch
    TEHCaseLit -> DBSKMatch
    TEHCaseR -> DBSKMatch
    TEHFix -> DBSKMatch
    TEHMultOne -> DBSKMatch
    TEHMultMany -> DBSKMatch
    TEHMultMul -> DBSKMatch
    TEHSize0 -> DBSKMatch
    TEHSizeUp -> DBSKMatch
    TEHSizeMax -> DBSKMatch
    TEHSizeFin -> DBSKMatch
    TEHSizeInfty -> DBSKMatch
    TEHAbsurd -> DBSKMatch

-- | Spine helper for 'skelUWithBounded'.
skelUSpineBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (fuel :: Nat) (boundTy :: Nat) (boundOut :: Nat) (env :: List SkelTy) (f :: Ty) (acc :: List SkelTy) ->
    LE boundTy fuel ->
    LE boundTy boundOut ->
    DeclBoundSkels boundOut env ->
    DeclBoundTy boundTy f ->
    DeclBoundSkels boundOut acc ->
    DeclBoundSkel boundOut (skelUSpine sig rt fuel env (eraseTy f) acc)
skelUSpineBounded sig rt ls fuel _ bOut _ (TCon d) acc leF leO _ (DBCon lt) dacc =
    skelUDeclBounded sig rt ls fuel d bOut acc (ltLeTrans lt leF) (ltLeTrans lt leO) dacc
skelUSpineBounded sig rt ls fuel bTy bOut env (TApp f a) acc leF leO denv (DBApp df da) dacc =
    skelUSpineBounded
        sig
        rt
        ls
        fuel
        bTy
        bOut
        env
        f
        (skelUWith sig rt fuel env (eraseTy a) : acc)
        leF
        leO
        denv
        df
        (DBSKCons (skelUWithBounded sig rt ls fuel bTy bOut env a leF leO denv da) dacc)
skelUSpineBounded _ _ _ _ _ _ _ (TVar _) _ _ _ _ DBVar _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ TMatchability _ _ _ _ DBMatch _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ TMultiplicity _ _ _ _ DBMultiplicity _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ TMultOne _ _ _ _ DBMultOne _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ TMultMany _ _ _ _ DBMultMany _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TMultMul _ _) _ _ _ _ (DBMultMul _ _) _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TPrim _) _ _ _ _ DBPrim _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TArr _ _ _ _ _) _ _ _ _ (DBArr _ _ _ _) _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TPi _ _ _ _ _) _ _ _ _ (DBPi _ _ _) _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TAll _ _ (KTy _) _) _ _ _ _ (DBAllIdx _ _ _) _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TCoArr _ _ _) _ _ _ _ (DBCoArr _ _ _) _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TCoArrR _ _ _) _ _ _ _ (DBCoArrR _ _ _) _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ _ _ (DBPro _ _ _) _ = DBSKMatch
skelUSpineBounded _ _ _ _ _ _ _ (TTm e) _ _ _ _ (DBTm nt) _ = case termEraseHead e nt of
    TEHVar _ -> DBSKMatch
    TEHLit -> DBSKMatch
    TEHLam -> DBSKMatch
    TEHPack -> DBSKMatch
    TEHOpen -> DBSKMatch
    TEHApp -> DBSKMatch
    TEHCon -> DBSKMatch
    TEHCase -> DBSKMatch
    TEHIntAdd -> DBSKMatch
    TEHCaseLit -> DBSKMatch
    TEHCaseR -> DBSKMatch
    TEHFix -> DBSKMatch
    TEHMultOne -> DBSKMatch
    TEHMultMany -> DBSKMatch
    TEHMultMul -> DBSKMatch
    TEHSize0 -> DBSKMatch
    TEHSizeUp -> DBSKMatch
    TEHSizeMax -> DBSKMatch
    TEHSizeFin -> DBSKMatch
    TEHSizeInfty -> DBSKMatch
    TEHAbsurd -> DBSKMatch

-- | Declaration-head helper for 'skelUWithBounded'.
skelUDeclBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (fuel :: Nat) (d :: Nat) (boundOut :: Nat) (args :: List SkelTy) ->
    LTNat d fuel ->
    LTNat d boundOut ->
    DeclBoundSkels boundOut args ->
    DeclBoundSkel boundOut (skelUDeclApp sig rt fuel d args)
skelUDeclBounded sig rt ls fuel d bOut args ltF ltO dargs = case lookupDeclAtWitness sig d of
    DeclNotFound Refl -> DBSKMatch
    DeclFound ld Refl -> case lookupVal sig ld of
        Is (MkDecl ks _) -> DBSKCon ltO (keepParamBoundedSkel ks (rolesOf rt d) args dargs)
        Is (MkNewDecl ks rep) -> case fuel of
            Zero -> case ltF of {}
            Succ fuel' -> case strictPosDeclAt d ls ld of
                SPDeclNew _ drep ->
                    skelUWithBounded
                        sig
                        rt
                        ls
                        fuel'
                        d
                        bOut
                        (revSkels (maskParamList SKMatch ks (rolesOf rt d) args))
                        rep
                        (invLTSucc' ltF)
                        (ltToLe ltO)
                        (revAppendBoundedSkel (maskParamList SKMatch ks (rolesOf rt d) args) [] (maskParamBoundedSkel ks (rolesOf rt d) args dargs) DBSKNil)
                        drep
        Is (MkFamilyDecl _ _ _) -> case strictPosDeclAt d ls ld of {}
        Is (MkCoDecl _ _) -> case strictPosDeclAt d ls ld of {}

-- | Convert @LTNat m n@ to @LE m n@.
ltToLe :: LTNat m n -> LE m n
ltToLe (LESucc le) = leSuccR le

-- | Every 'ValidU' derivation has a declaration-bounded 'skelU0' below @lenSig sig@.
validUBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    ValidU sig rt u ->
    DeclBoundSkel (lenSig sig) (skelU0 sig rt u)
validUBounded _ _ _ VUMatch = DBSKMatch
validUBounded _ _ _ VUMult = DBSKMult
validUBounded _ _ _ (VUPrim _) = DBSKPrim
validUBounded sig rt ls (VUArr _ _ va vb) =
    case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
        Refl -> DBSKArr (validUBounded sig rt ls va) (validUBounded sig rt ls vb)
validUBounded sig rt ls (VUBox _ vb) =
    case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
        Refl -> DBSKBox (validUBounded sig rt ls vb)
validUBounded sig rt ls (VUCoArr _ vb) =
    case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
        Refl -> DBSKCoArr (validUBounded sig rt ls vb)
validUBounded sig rt ls (VUCoArrR _ vb) =
    case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
        Refl -> DBSKCoArrR (validUBounded sig rt ls vb)
validUBounded sig rt ls (VUDecl (Is d) (Is as) ld vargs) =
    case skelUConApp sig rt (lenSig sig) [] d as of
        Refl -> case lookupDeclAtSound sig ld of
            Refl -> case lookupVal sig ld of
                Is (MkDecl ks _) -> DBSKCon (lookupLtLenSig sig ld) (validUArgsBoundedKeep sig rt ls ks (rolesOf rt d) as vargs)
validUBounded sig rt ls (VUNew (Is d) (Is as) ld vargs) =
    case skelUConApp sig rt (lenSig sig) [] d as of
        Refl -> case lookupDeclAtSound sig ld of
            Refl -> case lookupVal sig ld of
                Is (MkNewDecl ks rep) ->
                    validUBoundedNewFuel sig rt ls d ks rep as (lenSig sig) Refl ld vargs

-- | Helper for 'validUBounded' on 'VUNew' matching @lenSig sig@ by equations.
validUBoundedNewFuel ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (d :: Nat) (ks :: List Kind) (rep :: Ty) (as :: List U) (fuel :: Nat) ->
    fuel :~: lenSig sig ->
    Lookup sig d (MkNewDecl ks rep) ->
    ValidUArgs sig rt ks (rolesOf rt d) as ->
    DeclBoundSkel (lenSig sig) (skelUDeclCase sig rt (lenSig sig) d (skelUsWith sig rt (lenSig sig) [] as) (Just (MkNewDecl ks rep)))
validUBoundedNewFuel sig _ _ _ _ _ _ Zero Refl ld _ = case lookupLtLenSig sig ld of {}
validUBoundedNewFuel sig rt ls d ks rep as (Succ f') Refl ld vargs =
    case strictPosDeclAt d ls ld of
        SPDeclNew _ drep ->
            let ltD = lookupLtLenSig sig ld
             in skelUWithBounded
                    sig
                    rt
                    ls
                    f'
                    d
                    (Succ f')
                    (revSkels (maskParamList SKMatch ks (rolesOf rt d) (skelUsWith sig rt (Succ f') [] as)))
                    rep
                    (invLTSucc' ltD)
                    (ltToLe ltD)
                    (revAppendBoundedSkel (maskParamList SKMatch ks (rolesOf rt d) (skelUsWith sig rt (Succ f') [] as)) [] (validUArgsBoundedMask sig rt ls ks (rolesOf rt d) as vargs) DBSKNil)
                    drep

-- | Helper for 'validUBounded' on 'keepParamList'.
validUArgsBoundedKeep ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    DeclBoundSkels (lenSig sig) (keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] as))
validUArgsBoundedKeep _ _ _ [] [] [] VUANil = DBSKNil
validUArgsBoundedKeep sig rt ls (k : ks) (r : rs) (_ : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> DBSKCons (validUBounded sig rt ls va) (validUArgsBoundedKeep sig rt ls ks rs as rest)
validUArgsBoundedKeep sig rt ls (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> validUArgsBoundedKeep sig rt ls ks rs as rest

-- | Helper for 'validUBounded' on 'maskParamList'.
validUArgsBoundedMask ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (ks :: List Kind) (rs :: List Role) (as :: List U) ->
    ValidUArgs sig rt ks rs as ->
    DeclBoundSkels (lenSig sig) (maskParamList SKMatch ks rs (skelUsWith sig rt (lenSig sig) [] as))
validUArgsBoundedMask _ _ _ [] [] [] VUANil = DBSKNil
validUArgsBoundedMask sig rt ls (k : ks) (r : rs) (_ : as) (VUAKept _ eq va rest) =
    case eq of
        Refl -> DBSKCons (validUBounded sig rt ls va) (validUArgsBoundedMask sig rt ls ks rs as rest)
validUArgsBoundedMask sig rt ls (k : ks) (r : rs) (_ : as) (VUADrop eq rest) =
    case eq of
        Refl -> DBSKCons DBSKMatch (validUArgsBoundedMask sig rt ls ks rs as rest)

-- | Every closed Level-0 logical type has a declaration-bounded 'skel0'.
skel0Bounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (t :: Ty) ->
    LogicalKind sig [] L0 t k ->
    DeclBoundSkel (lenSig sig) (skel0 sig rt t)
skel0Bounded sig rt ls rsig t kt = validUBounded sig rt ls (logicalKindToValidU sig rt rsig t NTVNil kt)

-- | Looking up in 'DeclBoundOpenSkels' yields a 'DeclBoundOpenSkel'.
nthOpenSkelBounded ::
    foreach (env :: List OpenSkel) (x :: Nat) ->
    DeclBoundOpenSkels bound env ->
    DeclBoundOpenSkel bound (nthOpenSkel env x)
nthOpenSkelBounded [] _ DBOSNil = DBOSMatch
nthOpenSkelBounded (_ : _) Zero (DBOSCons db _) = db
nthOpenSkelBounded (_ : xs) (Succ x) (DBOSCons _ dbs) = nthOpenSkelBounded xs x dbs

-- | 'keepParamList' preserves 'DeclBoundOpenSkels'.
keepParamBoundedOpen ::
    foreach (ks :: List Kind) (rs :: List Role) (os :: List OpenSkel) ->
    DeclBoundOpenSkels bound os ->
    DeclBoundOpenSkels bound (keepParamList ks rs os)
keepParamBoundedOpen (k : ks) (r : rs) (_ : os) (DBOSCons db rest) = case keepParam k r of
    True -> DBOSCons db (keepParamBoundedOpen ks rs os rest)
    False -> keepParamBoundedOpen ks rs os rest
keepParamBoundedOpen [] _ _ _ = DBOSNil
keepParamBoundedOpen (_ : _) [] _ _ = DBOSNil
keepParamBoundedOpen (_ : _) (_ : _) [] DBOSNil = DBOSNil

-- | 'maskParamList' preserves 'DeclBoundOpenSkels'.
maskParamBoundedOpen ::
    foreach (ks :: List Kind) (rs :: List Role) (os :: List OpenSkel) ->
    DeclBoundOpenSkels bound os ->
    DeclBoundOpenSkels bound (maskParamList OSMatch ks rs os)
maskParamBoundedOpen (k : ks) (r : rs) (_ : os) (DBOSCons db rest) = case keepParam k r of
    True -> DBOSCons db (maskParamBoundedOpen ks rs os rest)
    False -> DBOSCons DBOSMatch (maskParamBoundedOpen ks rs os rest)
maskParamBoundedOpen [] _ _ _ = DBOSNil
maskParamBoundedOpen (_ : _) [] _ _ = DBOSNil
maskParamBoundedOpen (_ : _) (_ : _) [] DBOSNil = DBOSNil

-- | 'revAppendOpenSkels' preserves 'DeclBoundOpenSkels'.
revAppendBoundedOpen ::
    foreach (os :: List OpenSkel) (acc :: List OpenSkel) ->
    DeclBoundOpenSkels bound os ->
    DeclBoundOpenSkels bound acc ->
    DeclBoundOpenSkels bound (revAppendOpenSkels os acc)
revAppendBoundedOpen [] _ DBOSNil acc = acc
revAppendBoundedOpen (o : os) acc (DBOSCons db rest) dacc =
    revAppendBoundedOpen os (o : acc) rest (DBOSCons db dacc)

-- | 'appendOpenSkels' preserves 'DeclBoundOpenSkels'.
appendBoundedOpen ::
    foreach (xs :: List OpenSkel) (ys :: List OpenSkel) ->
    DeclBoundOpenSkels bound xs ->
    DeclBoundOpenSkels bound ys ->
    DeclBoundOpenSkels bound (appendOpenSkels xs ys)
appendBoundedOpen [] _ DBOSNil dys = dys
appendBoundedOpen (_ : xs) ys (DBOSCons db dxs) dys = DBOSCons db (appendBoundedOpen xs ys dxs dys)

-- | 'keptParamEnvAcc' is declaration-bounded for any @bound@.
keptParamEnvAccBounded ::
    foreach (acc :: KeptParamEnv) (k :: Nat) (ks :: List Kind) (rs :: List Role) ->
    DeclBoundOpenSkels bound acc ->
    DeclBoundOpenSkels bound (keptParamEnvAcc acc k ks rs)
keptParamEnvAccBounded acc k (ki : ks) (ri : rs) dacc = case keepParam ki ri of
    True -> keptParamEnvAccBounded (OSParam k : acc) (Succ k) ks rs (DBOSCons DBOSParam dacc)
    False -> keptParamEnvAccBounded (OSMatch : acc) k ks rs (DBOSCons DBOSMatch dacc)
keptParamEnvAccBounded _ _ [] _ dacc = dacc
keptParamEnvAccBounded _ _ (_ : _) [] dacc = dacc

-- | Shift a variable past an inserted entry in 'nthOpenSkel'.
nthOpenSkelShiftDrop ::
    foreach (pre :: List OpenSkel) (s :: OpenSkel) (post :: List OpenSkel) (x :: Nat) ->
    nthOpenSkel (appendOpenSkels pre (s : post)) (shiftVar (lenOpenSkels pre) x)
        :~: nthOpenSkel (appendOpenSkels pre post) x
nthOpenSkelShiftDrop [] _ _ _ = Refl
nthOpenSkelShiftDrop (_ : _) _ _ Zero = Refl
nthOpenSkelShiftDrop (_ : pre) s post (Succ x) = nthOpenSkelShiftDrop pre s post x

-- | Inserting a dummy open shape at @lenOpenSkels pre@ cancels @shiftU (lenOpenSkels pre)@ in 'openSkelUWith'.
openSkelUWithDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List OpenSkel) (s :: OpenSkel) (post :: List OpenSkel) (u :: U) ->
    openSkelUWith sig rt f (appendOpenSkels pre (s : post)) (shiftU (lenOpenSkels pre) u)
        :~: openSkelUWith sig rt f (appendOpenSkels pre post) u
openSkelUWithDropShift _ _ _ pre s post (UVar x) =
    case shiftUVarEq (lenOpenSkels pre) x of
        Refl -> nthOpenSkelShiftDrop pre s post x
openSkelUWithDropShift _ _ _ _ _ _ (UVisibility _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (ULit _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (ULam _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UPack _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UOpen _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UApp _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UCon _ _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UBind _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UNom _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UCase _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UIntAdd _ _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UCaseLit _ _ _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UCaseR _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UFam _ _) = Refl
openSkelUWithDropShift _ _ _ _ _ _ (UFix _) = Refl
openSkelUWithDropShift sig rt f pre s post (UTyApp fn a) =
    case openSkelUWithDropShift sig rt f pre s post a of
        Refl ->
            openSkelUSpineDropShift
                sig
                rt
                f
                pre
                s
                post
                fn
                [openSkelUWith sig rt f (appendOpenSkels pre post) a]
openSkelUWithDropShift sig rt f pre s post (UNode t d as) = case t of
    Zero -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ Zero -> openSkelNode1DropShift sig rt f pre s post as
    Succ (Succ Zero) -> openSkelNode2DropShift sig rt f pre s post as
    Succ (Succ (Succ Zero)) -> Refl
    Succ (Succ (Succ (Succ Zero))) -> case d of
        Zero -> openSkelNode4DropShift sig rt f pre s post as
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ Zero)))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ Zero))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) -> case d of
        Zero -> case as of
            [] -> Refl
            _ : _ -> Refl
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) -> case d of
        Zero -> openSkelNode11DropShift sig rt f pre s post as
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) -> case d of
        Zero -> case as of
            [] -> Refl
            _ : _ -> Refl
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ _)))))))))))) -> Refl

-- | Helper for 'openSkelUWithDropShift' on tag 1 ('openSkelUNode1').
openSkelNode1DropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List OpenSkel) (s :: OpenSkel) (post :: List OpenSkel) (as :: List U) ->
    openSkelUNode1 sig rt f (appendOpenSkels pre (s : post)) (shiftUs (lenOpenSkels pre) as)
        :~: openSkelUNode1 sig rt f (appendOpenSkels pre post) as
openSkelNode1DropShift _ _ _ _ _ _ [] = Refl
openSkelNode1DropShift _ _ _ _ _ _ [_] = Refl
openSkelNode1DropShift _ _ _ _ _ _ [_, _] = Refl
openSkelNode1DropShift _ _ _ _ _ _ [_, _, _] = Refl
openSkelNode1DropShift _ _ _ _ _ _ [_, _, _, _] = Refl
openSkelNode1DropShift sig rt f pre s post [_, _, _, a, b] = case b of
    UBind body -> case openSkelUWithDropShift sig rt f pre s post a of
        Refl -> case openSkelUWithDropShift sig rt f (OSMatch : pre) s post body of
            Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
    UTyApp _ _ -> Refl
    UNode _ _ _ -> Refl
openSkelNode1DropShift _ _ _ _ _ _ (_ : _ : _ : _ : _ : _ : _) = Refl

-- | Helper for 'openSkelUWithDropShift' on tag 2 ('openSkelUNode2').
openSkelNode2DropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List OpenSkel) (s :: OpenSkel) (post :: List OpenSkel) (as :: List U) ->
    openSkelUNode2 sig rt f (appendOpenSkels pre (s : post)) (shiftUs (lenOpenSkels pre) as)
        :~: openSkelUNode2 sig rt f (appendOpenSkels pre post) as
openSkelNode2DropShift _ _ _ _ _ _ [] = Refl
openSkelNode2DropShift _ _ _ _ _ _ [_] = Refl
openSkelNode2DropShift _ _ _ _ _ _ [_, _] = Refl
openSkelNode2DropShift sig rt f pre s post [_, k, b] = case k of
    UNode t d _ -> case t of
        Zero -> Refl
        Succ Zero -> Refl
        Succ (Succ Zero) -> Refl
        Succ (Succ (Succ Zero)) -> Refl
        Succ (Succ (Succ (Succ Zero))) -> Refl
        Succ (Succ (Succ (Succ (Succ Zero)))) -> Refl
        Succ (Succ (Succ (Succ (Succ (Succ Zero))))) -> case d of
            Zero -> Refl
            Succ Zero -> case b of
                UBind body -> case openSkelUWithDropShift sig rt f (OSMatch : pre) s post body of
                    Refl -> Refl
                UVar _ -> Refl
                UVisibility _ -> Refl
                ULit _ -> Refl
                ULam _ -> Refl
                UPack _ _ -> Refl
                UOpen _ _ -> Refl
                UApp _ _ -> Refl
                UCon _ _ _ -> Refl
                UNom _ -> Refl
                UCase _ _ -> Refl
                UIntAdd _ _ _ -> Refl
                UCaseLit _ _ _ _ -> Refl
                UCaseR _ _ -> Refl
                UFam _ _ -> Refl
                UFix _ -> Refl
                UTyApp _ _ -> Refl
                UNode _ _ _ -> Refl
            Succ (Succ _) -> Refl
        Succ (Succ (Succ (Succ (Succ (Succ (Succ _)))))) -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UBind _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
    UTyApp _ _ -> Refl
openSkelNode2DropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'openSkelUWithDropShift' on tag 4 ('openSkelUNode4').
openSkelNode4DropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List OpenSkel) (s :: OpenSkel) (post :: List OpenSkel) (as :: List U) ->
    openSkelUNode4 sig rt f (appendOpenSkels pre (s : post)) (shiftUs (lenOpenSkels pre) as)
        :~: openSkelUNode4 sig rt f (appendOpenSkels pre post) as
openSkelNode4DropShift _ _ _ _ _ _ [] = Refl
openSkelNode4DropShift _ _ _ _ _ _ [_] = Refl
openSkelNode4DropShift _ _ _ _ _ _ [_, _] = Refl
openSkelNode4DropShift sig rt f pre s post [_, _, b] = case b of
    UBind body -> case openSkelUWithDropShift sig rt f (OSMatch : pre) s post body of
        Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
    UTyApp _ _ -> Refl
    UNode _ _ _ -> Refl
openSkelNode4DropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'openSkelUWithDropShift' on tag 11 ('openSkelUNode11').
openSkelNode11DropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List OpenSkel) (s :: OpenSkel) (post :: List OpenSkel) (as :: List U) ->
    openSkelUNode11 sig rt f (appendOpenSkels pre (s : post)) (shiftUs (lenOpenSkels pre) as)
        :~: openSkelUNode11 sig rt f (appendOpenSkels pre post) as
openSkelNode11DropShift _ _ _ _ _ _ [] = Refl
openSkelNode11DropShift _ _ _ _ _ _ [_] = Refl
openSkelNode11DropShift _ _ _ _ _ _ [_, _] = Refl
openSkelNode11DropShift sig rt f pre s post [_, _, b] = case b of
    UBind body -> case openSkelUWithDropShift sig rt f (OSMatch : pre) s post body of
        Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
    UTyApp _ _ -> Refl
    UNode _ _ _ -> Refl
openSkelNode11DropShift _ _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'openSkelUWithDropShift' along a 'UTyApp' spine.
openSkelUSpineDropShift ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (pre :: List OpenSkel) (s :: OpenSkel) (post :: List OpenSkel) (fn :: U) (acc :: List OpenSkel) ->
    openSkelUSpine sig rt f (appendOpenSkels pre (s : post)) (shiftU (lenOpenSkels pre) fn) acc
        :~: openSkelUSpine sig rt f (appendOpenSkels pre post) fn acc
openSkelUSpineDropShift _ _ _ _ _ _ (UVar _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UVisibility _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (ULit _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (ULam _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UPack _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UOpen _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UApp _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UCon _ _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UBind _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UNom _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UCase _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UIntAdd _ _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UCaseLit _ _ _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UCaseR _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UFam _ _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UFix _) _ = Refl
openSkelUSpineDropShift _ _ _ _ _ _ (UNode t _ as) _ = case t of
    Zero -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ _ -> Refl
openSkelUSpineDropShift sig rt f pre s post (UTyApp fn a) acc =
    case openSkelUWithDropShift sig rt f pre s post a of
        Refl ->
            openSkelUSpineDropShift
                sig
                rt
                f
                pre
                s
                post
                fn
                (openSkelUWith sig rt f (appendOpenSkels pre post) a : acc)

-- | 'openSkelUWith' on a declaration-bounded erased type produces a 'DeclBoundOpenSkel'.
openSkelUWithBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (fuel :: Nat) (boundTy :: Nat) (boundOut :: Nat) (env :: KeptParamEnv) (t :: Ty) ->
    LE boundTy fuel ->
    LE boundTy boundOut ->
    DeclBoundOpenSkels boundOut env ->
    DeclBoundTy boundTy t ->
    DeclBoundOpenSkel boundOut (openSkelUWith sig rt fuel env (eraseTy t))
openSkelUWithBounded _ _ _ _ _ _ env (TVar x) _ _ denv DBVar = nthOpenSkelBounded env x denv
openSkelUWithBounded _ _ _ _ _ _ _ TMatchability _ _ _ DBMatch = DBOSMatch
openSkelUWithBounded _ _ _ _ _ _ _ TMultiplicity _ _ _ DBMultiplicity = DBOSMult
openSkelUWithBounded _ _ _ _ _ _ _ TMultOne _ _ _ DBMultOne = DBOSMatch
openSkelUWithBounded _ _ _ _ _ _ _ TMultMany _ _ _ DBMultMany = DBOSMatch
openSkelUWithBounded _ _ _ _ _ _ _ (TMultMul _ _) _ _ _ (DBMultMul _ _) = DBOSMatch
openSkelUWithBounded _ _ _ _ _ _ _ (TPrim _) _ _ _ DBPrim = DBOSPrim
openSkelUWithBounded sig rt ls fuel bTy bOut env (TArr _ _ _ a b) leF leO denv (DBArr _ _ da db) =
    case openSkelUWithDropShift sig rt fuel [] OSMatch env (eraseTy b) of
        Refl ->
            DBOSArr
                (openSkelUWithBounded sig rt ls fuel bTy bOut env a leF leO denv da)
                (openSkelUWithBounded sig rt ls fuel bTy bOut env b leF leO denv db)
openSkelUWithBounded sig rt ls fuel bTy bOut env (TPi _ _ _ a b) leF leO denv (DBPi _ da db) =
    DBOSArr
        (openSkelUWithBounded sig rt ls fuel bTy bOut env a leF leO denv da)
        (openSkelUWithBounded sig rt ls fuel bTy bOut (OSMatch : env) b leF leO (DBOSCons DBOSMatch denv) db)
openSkelUWithBounded sig rt ls fuel bTy bOut env (TAll _ _ (KTy _) b) leF leO denv (DBAllIdx _ _ db) =
    DBOSBox (openSkelUWithBounded sig rt ls fuel bTy bOut (OSMatch : env) b leF leO (DBOSCons DBOSMatch denv) db)
openSkelUWithBounded sig rt ls fuel bTy bOut env (TCoArr _ _ b) leF leO denv (DBCoArr _ _ db) =
    DBOSCoArr (openSkelUWithBounded sig rt ls fuel bTy bOut (OSMatch : env) b leF leO (DBOSCons DBOSMatch denv) db)
openSkelUWithBounded sig rt ls fuel bTy bOut env (TCoArrR _ _ b) leF leO denv (DBCoArrR _ _ db) =
    DBOSCoArrR (openSkelUWithBounded sig rt ls fuel bTy bOut (OSMatch : env) b leF leO (DBOSCons DBOSMatch denv) db)
openSkelUWithBounded sig rt ls fuel _ bOut _ (TCon d) leF leO _ (DBCon lt) =
    openSkelUDeclBounded sig rt ls fuel d bOut [] (ltLeTrans lt leF) (ltLeTrans lt leO) DBOSNil
openSkelUWithBounded sig rt ls fuel bTy bOut env (TApp f a) leF leO denv (DBApp df da) =
    openSkelUSpineBounded
        sig
        rt
        ls
        fuel
        bTy
        bOut
        env
        f
        [openSkelUWith sig rt fuel env (eraseTy a)]
        leF
        leO
        denv
        df
        (DBOSCons (openSkelUWithBounded sig rt ls fuel bTy bOut env a leF leO denv da) DBOSNil)
openSkelUWithBounded _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ _ (DBPro _ _ _) = DBOSMatch
openSkelUWithBounded _ _ _ _ _ _ env (TTm e) _ _ denv (DBTm nt) = case termEraseHead e nt of
    TEHVar (Is x) -> nthOpenSkelBounded env x denv
    TEHLit -> DBOSMatch
    TEHLam -> DBOSMatch
    TEHPack -> DBOSMatch
    TEHOpen -> DBOSMatch
    TEHApp -> DBOSMatch
    TEHCon -> DBOSMatch
    TEHCase -> DBOSMatch
    TEHIntAdd -> DBOSMatch
    TEHCaseLit -> DBOSMatch
    TEHCaseR -> DBOSMatch
    TEHFix -> DBOSMatch
    TEHMultOne -> DBOSMatch
    TEHMultMany -> DBOSMatch
    TEHMultMul -> DBOSMatch
    TEHSize0 -> DBOSMatch
    TEHSizeUp -> DBOSMatch
    TEHSizeMax -> DBOSMatch
    TEHSizeFin -> DBOSMatch
    TEHSizeInfty -> DBOSMatch
    TEHAbsurd -> DBOSMatch

-- | Spine helper for 'openSkelUWithBounded'.
openSkelUSpineBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (fuel :: Nat) (boundTy :: Nat) (boundOut :: Nat) (env :: KeptParamEnv) (f :: Ty) (acc :: List OpenSkel) ->
    LE boundTy fuel ->
    LE boundTy boundOut ->
    DeclBoundOpenSkels boundOut env ->
    DeclBoundTy boundTy f ->
    DeclBoundOpenSkels boundOut acc ->
    DeclBoundOpenSkel boundOut (openSkelUSpine sig rt fuel env (eraseTy f) acc)
openSkelUSpineBounded sig rt ls fuel _ bOut _ (TCon d) acc leF leO _ (DBCon lt) dacc =
    openSkelUDeclBounded sig rt ls fuel d bOut acc (ltLeTrans lt leF) (ltLeTrans lt leO) dacc
openSkelUSpineBounded sig rt ls fuel bTy bOut env (TApp f a) acc leF leO denv (DBApp df da) dacc =
    openSkelUSpineBounded
        sig
        rt
        ls
        fuel
        bTy
        bOut
        env
        f
        (openSkelUWith sig rt fuel env (eraseTy a) : acc)
        leF
        leO
        denv
        df
        (DBOSCons (openSkelUWithBounded sig rt ls fuel bTy bOut env a leF leO denv da) dacc)
openSkelUSpineBounded _ _ _ _ _ _ _ (TVar _) _ _ _ _ DBVar _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ TMatchability _ _ _ _ DBMatch _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ TMultiplicity _ _ _ _ DBMultiplicity _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ TMultOne _ _ _ _ DBMultOne _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ TMultMany _ _ _ _ DBMultMany _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TMultMul _ _) _ _ _ _ (DBMultMul _ _) _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TPrim _) _ _ _ _ DBPrim _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TArr _ _ _ _ _) _ _ _ _ (DBArr _ _ _ _) _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TPi _ _ _ _ _) _ _ _ _ (DBPi _ _ _) _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TAll _ _ (KTy _) _) _ _ _ _ (DBAllIdx _ _ _) _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TCoArr _ _ _) _ _ _ _ (DBCoArr _ _ _) _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TCoArrR _ _ _) _ _ _ _ (DBCoArrR _ _ _) _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TPro _ _ _ _) _ _ _ _ (DBPro _ _ _) _ = DBOSMatch
openSkelUSpineBounded _ _ _ _ _ _ _ (TTm e) _ _ _ _ (DBTm nt) _ = case termEraseHead e nt of
    TEHVar _ -> DBOSMatch
    TEHLit -> DBOSMatch
    TEHLam -> DBOSMatch
    TEHPack -> DBOSMatch
    TEHOpen -> DBOSMatch
    TEHApp -> DBOSMatch
    TEHCon -> DBOSMatch
    TEHCase -> DBOSMatch
    TEHIntAdd -> DBOSMatch
    TEHCaseLit -> DBOSMatch
    TEHCaseR -> DBOSMatch
    TEHFix -> DBOSMatch
    TEHMultOne -> DBOSMatch
    TEHMultMany -> DBOSMatch
    TEHMultMul -> DBOSMatch
    TEHSize0 -> DBOSMatch
    TEHSizeUp -> DBOSMatch
    TEHSizeMax -> DBOSMatch
    TEHSizeFin -> DBOSMatch
    TEHSizeInfty -> DBOSMatch
    TEHAbsurd -> DBOSMatch

-- | Declaration-head helper for 'openSkelUWithBounded'.
openSkelUDeclBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (fuel :: Nat) (d :: Nat) (boundOut :: Nat) (args :: List OpenSkel) ->
    LTNat d fuel ->
    LTNat d boundOut ->
    DeclBoundOpenSkels boundOut args ->
    DeclBoundOpenSkel boundOut (openSkelUDeclApp sig rt fuel d args)
openSkelUDeclBounded sig rt ls fuel d bOut args ltF ltO dargs = case lookupDeclAtWitness sig d of
    DeclNotFound Refl -> DBOSMatch
    DeclFound ld Refl -> case lookupVal sig ld of
        Is (MkDecl ks _) -> DBOSCon ltO (keepParamBoundedOpen ks (rolesOf rt d) args dargs)
        Is (MkNewDecl ks rep) -> case fuel of
            Zero -> case ltF of {}
            Succ fuel' -> case strictPosDeclAt d ls ld of
                SPDeclNew _ drep ->
                    openSkelUWithBounded
                        sig
                        rt
                        ls
                        fuel'
                        d
                        bOut
                        (revOpenSkels (maskParamList OSMatch ks (rolesOf rt d) args))
                        rep
                        (invLTSucc' ltF)
                        (ltToLe ltO)
                        (revAppendBoundedOpen (maskParamList OSMatch ks (rolesOf rt d) args) [] (maskParamBoundedOpen ks (rolesOf rt d) args dargs) DBOSNil)
                        drep
        Is (MkFamilyDecl _ _ _) -> case strictPosDeclAt d ls ld of {}
        Is (MkCoDecl _ _) -> case strictPosDeclAt d ls ld of {}

-- | Looking up an appended element at @lenOpenSkels xs@ succeeds.
lookupAppendHere ::
    foreach (xs :: List OpenSkel) (o :: OpenSkel) ->
    Lookup (appendOpenSkels xs [o]) (lenOpenSkels xs) o
lookupAppendHere [] _ = LHere
lookupAppendHere (_ : xs) o = LThere (lookupAppendHere xs o)

-- | Witness that @ys@ extends @xs@ on the right: @ys :~: appendOpenSkels xs suf@.
data ExtendsOpen (xs :: List OpenSkel) (ys :: List OpenSkel) where
    ExtendsOpen ::
        foreach (suf :: List OpenSkel) ->
        ys :~: appendOpenSkels xs suf ->
        ExtendsOpen xs ys

-- | Reflexivity of 'ExtendsOpen'.
extendsOpenRefl :: foreach (xs :: List OpenSkel) -> ExtendsOpen xs xs
extendsOpenRefl xs = case appendOpenSkelsNil xs of Refl -> ExtendsOpen [] Refl

-- | Right identity of 'appendOpenSkels'.
appendOpenSkelsNil :: foreach (xs :: List OpenSkel) -> appendOpenSkels xs [] :~: xs
appendOpenSkelsNil [] = Refl
appendOpenSkelsNil (_ : xs) = case appendOpenSkelsNil xs of Refl -> Refl

-- | Associativity of 'appendOpenSkels'.
appendOpenSkelsAssoc ::
    foreach (xs :: List OpenSkel) (ys :: List OpenSkel) (zs :: List OpenSkel) ->
    appendOpenSkels (appendOpenSkels xs ys) zs :~: appendOpenSkels xs (appendOpenSkels ys zs)
appendOpenSkelsAssoc [] _ _ = Refl
appendOpenSkelsAssoc (_ : xs) ys zs = case appendOpenSkelsAssoc xs ys zs of Refl -> Refl

-- | Transitivity of 'ExtendsOpen'.
extendsOpenTrans ::
    foreach (xs :: List OpenSkel) (ys :: List OpenSkel) (zs :: List OpenSkel) ->
    ExtendsOpen xs ys ->
    ExtendsOpen ys zs ->
    ExtendsOpen xs zs
extendsOpenTrans xs _ _ (ExtendsOpen suf1 Refl) (ExtendsOpen suf2 Refl) =
    ExtendsOpen (appendOpenSkels suf1 suf2) (appendOpenSkelsAssoc xs suf1 suf2)

-- | Lift a 'Lookup' along 'ExtendsOpen'.
liftLookupExt :: ExtendsOpen xs ys -> Lookup xs n o -> Lookup ys n o
liftLookupExt (ExtendsOpen suf Refl) l = lookupAppendOpenLeft suf l

-- | Lift 'DeclBoundPosCode' along 'ExtendsOpen'.
liftDBPC :: ExtendsOpen xs ys -> DeclBoundPosCode xs c -> DeclBoundPosCode ys c
liftDBPC ext (DBPCBase l) = DBPCBase (liftLookupExt ext l)
liftDBPC _ DBPCSelf = DBPCSelf
liftDBPC ext (DBPCArr l c) = DBPCArr (liftLookupExt ext l) (liftDBPC ext c)
liftDBPC ext (DBPCBox c) = DBPCBox (liftDBPC ext c)
liftDBPC ext (DBPCCoArr c) = DBPCCoArr (liftDBPC ext c)
liftDBPC ext (DBPCCoArrR c) = DBPCCoArrR (liftDBPC ext c)

-- | Lift 'DeclBoundPosCodes' along 'ExtendsOpen'.
liftDBPCs :: ExtendsOpen xs ys -> DeclBoundPosCodes xs cs -> DeclBoundPosCodes ys cs
liftDBPCs _ DBPCsNil = DBPCsNil
liftDBPCs ext (DBPCsCons c cs) = DBPCsCons (liftDBPC ext c) (liftDBPCs ext cs)

-- | Lift 'DeclBoundConCodes' along 'ExtendsOpen'.
liftDBCC :: ExtendsOpen xs ys -> DeclBoundConCodes xs css -> DeclBoundConCodes ys css
liftDBCC _ DBCCNil = DBCCNil
liftDBCC ext (DBCCCons cs css) = DBCCCons (liftDBPCs ext cs) (liftDBCC ext css)

-- | A declaration-bounded type below @d@ does not syntactically mention @d@.
declBoundNotMentions ::
    foreach (d :: Nat) (t :: Ty) ->
    DeclBoundTy d t ->
    mentionsDeclTy d t :~: False
declBoundNotMentions _ _ DBVar = Refl
declBoundNotMentions _ _ DBMatch = Refl
declBoundNotMentions _ _ DBMultiplicity = Refl
declBoundNotMentions _ _ DBMultOne = Refl
declBoundNotMentions _ _ DBMultMany = Refl
declBoundNotMentions _ _ (DBMultMul _ _) = Refl
declBoundNotMentions _ _ DBPrim = Refl
declBoundNotMentions d (TArr _ _ _ a b) (DBArr _ _ da db) =
    case declBoundNotMentions d a da of
        Refl -> declBoundNotMentions d b db
declBoundNotMentions d (TPi _ _ _ a b) (DBPi _ da db) =
    case declBoundNotMentions d a da of
        Refl -> declBoundNotMentions d b db
declBoundNotMentions d (TAll _ _ (KTy _) b) (DBAllIdx _ _ db) = declBoundNotMentions d b db
declBoundNotMentions d (TCoArr _ _ b) (DBCoArr _ _ db) = declBoundNotMentions d b db
declBoundNotMentions d (TCoArrR _ _ b) (DBCoArrR _ _ db) = declBoundNotMentions d b db
declBoundNotMentions d (TCon d') (DBCon lt) = eqNatLTFalse d' d lt
declBoundNotMentions d (TApp f a) (DBApp df da) =
    case declBoundNotMentions d f df of
        Refl -> declBoundNotMentions d a da
declBoundNotMentions _ (TPro _ _ _ _) (DBPro _ _ _) = Refl
declBoundNotMentions _ (TTm _) (DBTm _) = Refl

-- | If @f@ mentions @d@, then @applyTyArgs f ts@ also mentions @d@.
mentionsDeclApply ::
    foreach (d :: Nat) (f :: Ty) (ts :: List Ty) ->
    mentionsDeclTy d f :~: True ->
    mentionsDeclTy d (applyTyArgs f ts) :~: True
mentionsDeclApply _ _ [] eq = eq
mentionsDeclApply d f (t : ts) eq =
    mentionsDeclApply d (TApp f t) ts (case eq of Refl -> Refl)

-- | A strictly positive type that does not mention @d@ is 'DeclBoundTy' below @d@.
strictPosNoMentionsBound ::
    foreach (d :: Nat) (t :: Ty) ->
    StrictPosTy d ks penv t ->
    mentionsDeclTy d t :~: False ->
    DeclBoundTy d t
strictPosNoMentionsBound _ _ (SPBase dt) _ = dt
strictPosNoMentionsBound d t (SPSelf eqSp _) eqF =
    case extractConSpineTys t eqSp of
        Is ts -> case tConSpineSound t eqSp of
            Refl -> case mentionsDeclApply d (TCon d) ts (eqNatRefl d) of
                eqT -> case eqT of Refl -> case eqF of {}
strictPosNoMentionsBound d (TArr _ _ _ a b) (SPArr dmf dmp da spb) eqF =
    case declBoundNotMentions d a da of
        Refl -> DBArr dmf dmp da (strictPosNoMentionsBound d b spb eqF)
strictPosNoMentionsBound d (TPi _ _ _ a b) (SPPi dmp da spb) eqF =
    case declBoundNotMentions d a da of
        Refl -> DBPi dmp da (strictPosNoMentionsBound d b spb eqF)
strictPosNoMentionsBound d (TAll _ _ (KTy _) b) (SPAllIdx dmf da spb) eqF =
    DBAllIdx dmf da (strictPosNoMentionsBound d b spb eqF)
strictPosNoMentionsBound d (TCoArr _ _ b) (SPCoArr d1 d2 spb) eqF =
    DBCoArr d1 d2 (strictPosNoMentionsBound d b spb eqF)
strictPosNoMentionsBound d (TCoArrR _ _ b) (SPCoArrR d1 d2 spb) eqF =
    DBCoArrR d1 d2 (strictPosNoMentionsBound d b spb eqF)

-- | Boundedness result for 'compilePosTy'.
data CompilePosBounded (d :: Nat) (bases :: List OpenSkel) (res :: PosCompileRes) where
    CompilePosBounded ::
        Is bases' ->
        ExtendsOpen bases bases' ->
        DeclBoundOpenSkels d bases' ->
        DeclBoundPosCode bases' code ->
        CompilePosBounded d bases (MkPosCompileRes bases' code)

-- | 'compilePosTy' produces bounded open shapes and a valid 'PosCode' extending @bases@.
compilePosTyBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (d :: Nat) (env :: KeptParamEnv) (bases :: List OpenSkel) (t :: Ty) ->
    DeclBoundOpenSkels d env ->
    DeclBoundOpenSkels d bases ->
    StrictPosTy d ks penv t ->
    CompilePosBounded d bases (compilePosTy sig rt d env bases t)
compilePosTyBounded sig rt ls d env bases t denv dbases spt =
    compilePosTyBoundedBool sig rt ls d env bases t denv dbases spt (mentionsDeclTy d t) Refl

-- | Helper for 'compilePosTyBounded' dispatching on @mentionsDeclTy d t@ by equations.
compilePosTyBoundedBool ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (d :: Nat) (env :: KeptParamEnv) (bases :: List OpenSkel) (t :: Ty) ->
    DeclBoundOpenSkels d env ->
    DeclBoundOpenSkels d bases ->
    StrictPosTy d ks penv t ->
    foreach (m :: Bool) ->
    m :~: mentionsDeclTy d t ->
    CompilePosBounded d bases (compilePosTy sig rt d env bases t)
compilePosTyBoundedBool sig rt ls d env bases t denv dbases spt False Refl =
    CompilePosBounded
        (Is (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy t)]))
        (ExtendsOpen [openSkelUWith sig rt d env (eraseTy t)] Refl)
        ( appendBoundedOpen
            bases
            [openSkelUWith sig rt d env (eraseTy t)]
            dbases
            (DBOSCons (openSkelUWithBounded sig rt ls d d d env t (leRefl d) (leRefl d) denv (strictPosNoMentionsBound d t spt Refl)) DBOSNil)
        )
        (DBPCBase (lookupAppendHere bases (openSkelUWith sig rt d env (eraseTy t))))
compilePosTyBoundedBool sig rt ls d env bases t denv dbases spt True Refl =
    case spt of
        SPBase dt -> case declBoundNotMentions d t dt of {}
        SPSelf eqSp _ -> case eqSp of
            Refl -> case eqNatRefl d of
                Refl -> CompilePosBounded (Is bases) (extendsOpenRefl bases) dbases DBPCSelf
        SPArr _ _ da spb -> case t of
            TArr _ _ _ a b ->
                case compilePosTyBounded
                    sig
                    rt
                    ls
                    d
                    env
                    (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy a)])
                    b
                    denv
                    ( appendBoundedOpen
                        bases
                        [openSkelUWith sig rt d env (eraseTy a)]
                        dbases
                        (DBOSCons (openSkelUWithBounded sig rt ls d d d env a (leRefl d) (leRefl d) denv da) DBOSNil)
                    )
                    spb of
                    CompilePosBounded (Is bases2) ext2 dbases2 dcod ->
                        CompilePosBounded
                            (Is bases2)
                            (extendsOpenTrans bases (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy a)]) bases2 (ExtendsOpen [openSkelUWith sig rt d env (eraseTy a)] Refl) ext2)
                            dbases2
                            (DBPCArr (liftLookupExt ext2 (lookupAppendHere bases (openSkelUWith sig rt d env (eraseTy a)))) dcod)
        SPPi _ da spb -> case t of
            TPi _ _ _ a b ->
                case compilePosTyBounded
                    sig
                    rt
                    ls
                    d
                    (OSMatch : env)
                    (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy a)])
                    b
                    (DBOSCons DBOSMatch denv)
                    ( appendBoundedOpen
                        bases
                        [openSkelUWith sig rt d env (eraseTy a)]
                        dbases
                        (DBOSCons (openSkelUWithBounded sig rt ls d d d env a (leRefl d) (leRefl d) denv da) DBOSNil)
                    )
                    spb of
                    CompilePosBounded (Is bases2) ext2 dbases2 dcod ->
                        CompilePosBounded
                            (Is bases2)
                            (extendsOpenTrans bases (appendOpenSkels bases [openSkelUWith sig rt d env (eraseTy a)]) bases2 (ExtendsOpen [openSkelUWith sig rt d env (eraseTy a)] Refl) ext2)
                            dbases2
                            (DBPCArr (liftLookupExt ext2 (lookupAppendHere bases (openSkelUWith sig rt d env (eraseTy a)))) dcod)
        SPAllIdx _ _ spb -> case t of
            TAll _ _ (KTy _) b ->
                case compilePosTyBounded sig rt ls d (OSMatch : env) bases b (DBOSCons DBOSMatch denv) dbases spb of
                    CompilePosBounded (Is bases1) ext dbases1 dcod -> CompilePosBounded (Is bases1) ext dbases1 (DBPCBox dcod)
        SPCoArr _ _ spb -> case t of
            TCoArr _ _ b ->
                case compilePosTyBounded sig rt ls d (OSMatch : env) bases b (DBOSCons DBOSMatch denv) dbases spb of
                    CompilePosBounded (Is bases1) ext dbases1 dcod -> CompilePosBounded (Is bases1) ext dbases1 (DBPCCoArr dcod)
        SPCoArrR _ _ spb -> case t of
            TCoArrR _ _ b ->
                case compilePosTyBounded sig rt ls d (OSMatch : env) bases b (DBOSCons DBOSMatch denv) dbases spb of
                    CompilePosBounded (Is bases1) ext dbases1 dcod -> CompilePosBounded (Is bases1) ext dbases1 (DBPCCoArrR dcod)

-- | Boundedness result for 'compileSlots'.
data CompileSlotsBounded (d :: Nat) (bases :: List OpenSkel) (res :: SlotsCompileRes) where
    CompileSlotsBounded ::
        Is bases' ->
        ExtendsOpen bases bases' ->
        DeclBoundOpenSkels d bases' ->
        DeclBoundPosCodes bases' codes ->
        CompileSlotsBounded d bases (MkSlotsCompileRes bases' codes)

-- | 'compileSlots' preserves declaration bounds and extends @bases@.
compileSlotsBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (d :: Nat) (env :: KeptParamEnv) (bases :: List OpenSkel) (slots :: List Slot) ->
    DeclBoundOpenSkels d env ->
    DeclBoundOpenSkels d bases ->
    StrictPosSlots d ks penv slots ->
    CompileSlotsBounded d bases (compileSlots sig rt d env bases slots)
compileSlotsBounded _ _ _ _ _ bases [] _ dbases SPSNil =
    CompileSlotsBounded (Is bases) (extendsOpenRefl bases) dbases DBPCsNil
compileSlotsBounded sig rt ls d env bases (SEx (KTy _) : slots) denv dbases (SPSExIdx _ rest) =
    compileSlotsBounded sig rt ls d (OSMatch : env) bases slots (DBOSCons DBOSMatch denv) dbases rest
compileSlotsBounded sig rt ls d env bases (SEq (MkEqn _ _) : slots) denv dbases (SPSEq _ _ rest) =
    compileSlotsBounded sig rt ls d (OSMatch : env) bases slots (DBOSCons DBOSMatch denv) dbases rest
compileSlotsBounded sig rt ls d env bases (SEqR (MkEqn _ _) : slots) denv dbases (SPSEqR _ _ rest) =
    compileSlotsBounded sig rt ls d env bases slots denv dbases rest
compileSlotsBounded sig rt ls d env bases (SPrimField p : slots) denv dbases (SPSPrim rest) =
    case compileSlotsBounded sig rt ls d env (appendOpenSkels bases [OSPrim p]) slots denv (appendBoundedOpen bases [OSPrim p] dbases (DBOSCons DBOSPrim DBOSNil)) rest of
        CompileSlotsBounded (Is bases2) ext2 dbases2 dcodes ->
            CompileSlotsBounded
                (Is bases2)
                (extendsOpenTrans bases (appendOpenSkels bases [OSPrim p]) bases2 (ExtendsOpen [OSPrim p] Refl) ext2)
                dbases2
                (DBPCsCons (DBPCBase (liftLookupExt ext2 (lookupAppendHere bases (OSPrim p)))) dcodes)
compileSlotsBounded sig rt ls d env bases (SField _ f : slots) denv dbases (SPSField _ spf rest) =
    case compilePosTyBounded sig rt ls d env bases f denv dbases spf of
        CompilePosBounded (Is bases1) ext1 dbases1 dcod ->
            case compileSlotsBounded sig rt ls d (OSMatch : env) bases1 slots (DBOSCons DBOSMatch denv) dbases1 rest of
                CompileSlotsBounded (Is bases2) ext2 dbases2 dcodes ->
                    CompileSlotsBounded
                        (Is bases2)
                        (extendsOpenTrans bases bases1 bases2 ext1 ext2)
                        dbases2
                        (DBPCsCons (liftDBPC ext2 dcod) dcodes)

-- | Boundedness result for 'compileCons'.
data CompileConsBounded (d :: Nat) (bases :: List OpenSkel) (res :: CompiledDecl) where
    CompileConsBounded ::
        Is bases' ->
        ExtendsOpen bases bases' ->
        DeclBoundOpenSkels d bases' ->
        DeclBoundConCodes bases' allCodes ->
        CompileConsBounded d bases (MkCompiledDecl bases' allCodes)

-- | 'compileCons' produces declaration-bounded bases and valid constructor codes.
compileConsBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    foreach (d :: Nat) (env :: KeptParamEnv) (bases :: List OpenSkel) (cs :: List Con) ->
    DeclBoundOpenSkels d env ->
    DeclBoundOpenSkels d bases ->
    StrictPosCons d ks cs ->
    CompileConsBounded d bases (compileCons sig rt d env bases cs)
compileConsBounded _ _ _ _ _ bases [] _ dbases SPConsNil =
    CompileConsBounded (Is bases) (extendsOpenRefl bases) dbases DBCCNil
compileConsBounded sig rt ls d env bases (MkCon slots : cs) denv dbases (SPConsCons (StrictPosCon sps) rest) =
    case compileSlotsBounded sig rt ls d env bases slots denv dbases sps of
        CompileSlotsBounded (Is bases1) ext1 dbases1 dcodes ->
            case compileConsBounded sig rt ls d env bases1 cs denv dbases1 rest of
                CompileConsBounded (Is bases2) ext2 dbases2 dall ->
                    CompileConsBounded
                        (Is bases2)
                        (extendsOpenTrans bases bases1 bases2 ext1 ext2)
                        dbases2
                        (DBCCCons (liftDBPCs ext2 dcodes) dall)

-- | Boundedness summary for a compiled algebraic datatype declaration @d@.
data CompiledBoundedRes (sig :: Sig) (rt :: RoleTable) (d :: Nat) where
    CompiledBoundedRes ::
        DeclBoundOpenSkels d (declBases sig rt d) ->
        DeclBoundConCodes (declBases sig rt d) (declCodes sig rt d) ->
        CompiledBoundedRes sig rt d

-- | Every algebraic datatype in a 'LogicalSig' compiles to declaration-bounded bases and valid codes.
declCompiledBounded ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    LogicalSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    CompiledBoundedRes sig rt d
declCompiledBounded sig rt d ls ld =
    case lookupDeclAtSound sig ld of
        Refl -> case lookupVal sig ld of
            Is (MkDecl ks cs) -> case strictPosDeclAt d ls ld of
                SPDeclData _ spcs ->
                    case compileConsBounded sig rt ls d (keptParamEnv ks (rolesOf rt d)) [] cs (keptParamEnvAccBounded [] Zero ks (rolesOf rt d) DBOSNil) DBOSNil spcs of
                        CompileConsBounded _ _ dbases dall -> CompiledBoundedRes dbases dall

--------------------------------------------------------------------------------
-- Soundness of compiled PosCodes on constructor fields (evalCompiledSlots)
--------------------------------------------------------------------------------

-- | Looking up in 'instOpenSkels' yields 'instOpenSkel'.
nthSkelInstOpen ::
    foreach (args :: List SkelTy) (os :: List OpenSkel) (n :: Nat) ->
    Lookup os n o ->
    nthSkel (instOpenSkels args os) n :~: instOpenSkel args o
nthSkelInstOpen _ (_ : _) Zero LHere = Refl
nthSkelInstOpen args (_ : os) (Succ n) (LThere l) = nthSkelInstOpen args os n l

-- | 'instOpenSkel' distributes over 'nthOpenSkel'.
instNthOpenSkel ::
    foreach (args :: List SkelTy) (env :: List OpenSkel) (x :: Nat) ->
    instOpenSkel args (nthOpenSkel env x) :~: nthSkel (instOpenSkels args env) x
instNthOpenSkel _ [] _ = Refl
instNthOpenSkel _ (_ : _) Zero = Refl
instNthOpenSkel args (_ : env) (Succ x) = instNthOpenSkel args env x

-- | 'instOpenSkels' commutes with 'keepParamList'.
instOpenKeepParam ::
    foreach (args :: List SkelTy) (ks :: List Kind) (rs :: List Role) (os :: List OpenSkel) ->
    instOpenSkels args (keepParamList ks rs os) :~: keepParamList ks rs (instOpenSkels args os)
instOpenKeepParam args (k : ks) (r : rs) (o : os) = case keepParam k r of
    True -> case instOpenKeepParam args ks rs os of Refl -> Refl
    False -> instOpenKeepParam args ks rs os
instOpenKeepParam _ [] _ _ = Refl
instOpenKeepParam _ (_ : _) [] _ = Refl
instOpenKeepParam _ (_ : _) (_ : _) [] = Refl

-- | 'instOpenSkels' commutes with 'maskParamList'.
instOpenMaskParam ::
    foreach (args :: List SkelTy) (ks :: List Kind) (rs :: List Role) (os :: List OpenSkel) ->
    instOpenSkels args (maskParamList OSMatch ks rs os) :~: maskParamList SKMatch ks rs (instOpenSkels args os)
instOpenMaskParam args (k : ks) (r : rs) (o : os) = case keepParam k r of
    True -> case instOpenMaskParam args ks rs os of Refl -> Refl
    False -> case instOpenMaskParam args ks rs os of Refl -> Refl
instOpenMaskParam _ [] _ _ = Refl
instOpenMaskParam _ (_ : _) [] _ = Refl
instOpenMaskParam _ (_ : _) (_ : _) [] = Refl

-- | 'instOpenSkels' commutes with 'revAppendOpenSkels'.
instOpenRevAppend ::
    foreach (args :: List SkelTy) (os :: List OpenSkel) (acc :: List OpenSkel) ->
    instOpenSkels args (revAppendOpenSkels os acc) :~: revAppendSkels (instOpenSkels args os) (instOpenSkels args acc)
instOpenRevAppend _ [] _ = Refl
instOpenRevAppend args (o : os) acc = instOpenRevAppend args os (o : acc)

-- | 'instOpenSkels' commutes with 'appendOpenSkels'.
instOpenAppend ::
    foreach (args :: List SkelTy) (xs :: List OpenSkel) (ys :: List OpenSkel) ->
    instOpenSkels args (appendOpenSkels xs ys) :~: appendSkels (instOpenSkels args xs) (instOpenSkels args ys)
instOpenAppend _ [] _ = Refl
instOpenAppend args (_ : xs) ys = case instOpenAppend args xs ys of Refl -> Refl

-- | 'instOpenSkel' commutes with 'openSkelUWith'.
instOpenSkelCommute ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (args :: List SkelTy) (env :: KeptParamEnv) (u :: U) ->
    instOpenSkel args (openSkelUWith sig rt f env u)
        :~: skelUWith sig rt f (instOpenSkels args env) u
instOpenSkelCommute _ _ _ args env (UVar x) = instNthOpenSkel args env x
instOpenSkelCommute _ _ _ _ _ (UVisibility _) = Refl
instOpenSkelCommute _ _ _ _ _ (ULit _) = Refl
instOpenSkelCommute _ _ _ _ _ (ULam _) = Refl
instOpenSkelCommute _ _ _ _ _ (UPack _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UOpen _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UApp _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UCon _ _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UBind _) = Refl
instOpenSkelCommute _ _ _ _ _ (UNom _) = Refl
instOpenSkelCommute _ _ _ _ _ (UCase _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UIntAdd _ _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UCaseLit _ _ _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UCaseR _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UFam _ _) = Refl
instOpenSkelCommute _ _ _ _ _ (UFix _) = Refl
instOpenSkelCommute sig rt f args env (UTyApp fn a) =
    case instOpenSkelCommute sig rt f args env a of
        Refl -> instOpenSkelSpineCommute sig rt f args env fn [openSkelUWith sig rt f env a]
instOpenSkelCommute sig rt f args env (UNode t d as) = case t of
    Zero -> case as of
        [] -> instOpenSkelDeclCommute sig rt f args d []
        _ : _ -> Refl
    Succ Zero -> instOpenNode1Commute sig rt f args env as
    Succ (Succ Zero) -> instOpenNode2Commute sig rt f args env as
    Succ (Succ (Succ Zero)) -> Refl
    Succ (Succ (Succ (Succ Zero))) -> case d of
        Zero -> instOpenNode4Commute sig rt f args env as
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ Zero)))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ Zero))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) -> case as of
        [] -> Refl
        _ : _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) -> case d of
        Zero -> case as of
            [] -> Refl
            _ : _ -> Refl
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) -> case d of
        Zero -> instOpenNode11Commute sig rt f args env as
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) -> case d of
        Zero -> case as of
            [] -> Refl
            _ : _ -> Refl
        Succ _ -> Refl
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ _)))))))))))) -> Refl

-- | Helper for 'instOpenSkelCommute' on arrow nodes (tag 1).
instOpenNode1Commute ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (args :: List SkelTy) (env :: KeptParamEnv) (as :: List U) ->
    instOpenSkel args (openSkelUNode1 sig rt f env as) :~: skelUNode1 sig rt f (instOpenSkels args env) as
instOpenNode1Commute _ _ _ _ _ [] = Refl
instOpenNode1Commute _ _ _ _ _ [_] = Refl
instOpenNode1Commute _ _ _ _ _ [_, _] = Refl
instOpenNode1Commute _ _ _ _ _ [_, _, _] = Refl
instOpenNode1Commute _ _ _ _ _ [_, _, _, _] = Refl
instOpenNode1Commute sig rt f args env [_, _, _, a, b] = case b of
    UBind body -> case instOpenSkelCommute sig rt f args env a of
        Refl -> case instOpenSkelCommute sig rt f args (OSMatch : env) body of
            Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
instOpenNode1Commute _ _ _ _ _ (_ : _ : _ : _ : _ : _ : _) = Refl

-- | Helper for 'instOpenSkelCommute' on index-forall nodes (tag 2).
instOpenNode2Commute ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (args :: List SkelTy) (env :: KeptParamEnv) (as :: List U) ->
    instOpenSkel args (openSkelUNode2 sig rt f env as) :~: skelUNode2 sig rt f (instOpenSkels args env) as
instOpenNode2Commute _ _ _ _ _ [] = Refl
instOpenNode2Commute _ _ _ _ _ [_] = Refl
instOpenNode2Commute _ _ _ _ _ [_, _] = Refl
instOpenNode2Commute sig rt f args env [_, k, b] = case k of
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ Zero) _ -> case b of
        UBind body -> case instOpenSkelCommute sig rt f args (OSMatch : env) body of
            Refl -> Refl
        UVar _ -> Refl
        UVisibility _ -> Refl
        ULit _ -> Refl
        ULam _ -> Refl
        UPack _ _ -> Refl
        UOpen _ _ -> Refl
        UApp _ _ -> Refl
        UCon _ _ _ -> Refl
        UNode _ _ _ -> Refl
        UTyApp _ _ -> Refl
        UNom _ -> Refl
        UCase _ _ -> Refl
        UIntAdd _ _ _ -> Refl
        UCaseLit _ _ _ _ -> Refl
        UCaseR _ _ -> Refl
        UFam _ _ -> Refl
        UFix _ -> Refl
    UNode Zero _ _ -> Refl
    UNode (Succ Zero) _ _ -> Refl
    UNode (Succ (Succ Zero)) _ _ -> Refl
    UNode (Succ (Succ (Succ Zero))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ Zero)))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ Zero))))) _ _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (Succ (Succ _)) _ -> Refl
    UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ _))))))) _ _ -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UBind _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
instOpenNode2Commute _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'instOpenSkelCommute' on nominal coercion-arrow nodes (tag 4).
instOpenNode4Commute ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (args :: List SkelTy) (env :: KeptParamEnv) (as :: List U) ->
    instOpenSkel args (openSkelUNode4 sig rt f env as) :~: skelUNode4 sig rt f (instOpenSkels args env) as
instOpenNode4Commute _ _ _ _ _ [] = Refl
instOpenNode4Commute _ _ _ _ _ [_] = Refl
instOpenNode4Commute _ _ _ _ _ [_, _] = Refl
instOpenNode4Commute sig rt f args env [_, _, b] = case b of
    UBind body -> case instOpenSkelCommute sig rt f args (OSMatch : env) body of
        Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
instOpenNode4Commute _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Helper for 'instOpenSkelCommute' on representational coercion-arrow nodes (tag 11).
instOpenNode11Commute ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (args :: List SkelTy) (env :: KeptParamEnv) (as :: List U) ->
    instOpenSkel args (openSkelUNode11 sig rt f env as) :~: skelUNode11 sig rt f (instOpenSkels args env) as
instOpenNode11Commute _ _ _ _ _ [] = Refl
instOpenNode11Commute _ _ _ _ _ [_] = Refl
instOpenNode11Commute _ _ _ _ _ [_, _] = Refl
instOpenNode11Commute sig rt f args env [_, _, b] = case b of
    UBind body -> case instOpenSkelCommute sig rt f args (OSMatch : env) body of
        Refl -> Refl
    UVar _ -> Refl
    UVisibility _ -> Refl
    ULit _ -> Refl
    ULam _ -> Refl
    UPack _ _ -> Refl
    UOpen _ _ -> Refl
    UApp _ _ -> Refl
    UCon _ _ _ -> Refl
    UNode _ _ _ -> Refl
    UTyApp _ _ -> Refl
    UNom _ -> Refl
    UCase _ _ -> Refl
    UIntAdd _ _ _ -> Refl
    UCaseLit _ _ _ _ -> Refl
    UCaseR _ _ -> Refl
    UFam _ _ -> Refl
    UFix _ -> Refl
instOpenNode11Commute _ _ _ _ _ (_ : _ : _ : _ : _) = Refl

-- | Spine helper for 'instOpenSkelCommute'.
instOpenSkelSpineCommute ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (args :: List SkelTy) (env :: KeptParamEnv) (fn :: U) (acc :: List OpenSkel) ->
    instOpenSkel args (openSkelUSpine sig rt f env fn acc)
        :~: skelUSpine sig rt f (instOpenSkels args env) fn (instOpenSkels args acc)
instOpenSkelSpineCommute _ _ _ _ _ (UVar _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UVisibility _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (ULit _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (ULam _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UPack _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UOpen _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UApp _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UCon _ _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UBind _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UNom _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UCase _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UIntAdd _ _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UCaseLit _ _ _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UCaseR _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UFam _ _) _ = Refl
instOpenSkelSpineCommute _ _ _ _ _ (UFix _) _ = Refl
instOpenSkelSpineCommute sig rt f args _ (UNode t d as) acc = case t of
    Zero -> case as of
        [] -> instOpenSkelDeclCommute sig rt f args d acc
        _ : _ -> Refl
    Succ _ -> Refl
instOpenSkelSpineCommute sig rt f args env (UTyApp fn a) acc =
    case instOpenSkelCommute sig rt f args env a of
        Refl -> instOpenSkelSpineCommute sig rt f args env fn (openSkelUWith sig rt f env a : acc)

-- | Declaration-head helper for 'instOpenSkelCommute'.
instOpenSkelDeclCommute ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (args :: List SkelTy) (d :: Nat) (dargs :: List OpenSkel) ->
    instOpenSkel args (openSkelUDeclApp sig rt f d dargs)
        :~: skelUDeclApp sig rt f d (instOpenSkels args dargs)
instOpenSkelDeclCommute sig rt f args d dargs =
    instOpenSkelDeclCommuteCase sig rt f args d dargs (lookupDeclAt sig d) Refl

-- | Dispatch 'instOpenSkelDeclCommute' on @lookupDeclAt sig d@ by equations.
instOpenSkelDeclCommuteCase ::
    foreach (sig :: Sig) (rt :: RoleTable) (f :: Nat) (args :: List SkelTy) (d :: Nat) (dargs :: List OpenSkel) (mb :: Maybe Decl) ->
    mb :~: lookupDeclAt sig d ->
    instOpenSkel args (openSkelUDeclApp sig rt f d dargs)
        :~: skelUDeclApp sig rt f d (instOpenSkels args dargs)
instOpenSkelDeclCommuteCase _ _ _ _ _ _ Nothing Refl = Refl
instOpenSkelDeclCommuteCase _ _ _ _ _ _ (Just (MkFamilyDecl _ _ _)) Refl = Refl
instOpenSkelDeclCommuteCase _ _ _ _ _ _ (Just (MkCoDecl _ _)) Refl = Refl
instOpenSkelDeclCommuteCase _ rt _ args d dargs (Just (MkDecl ks _)) Refl =
    case instOpenKeepParam args ks (rolesOf rt d) dargs of Refl -> Refl
instOpenSkelDeclCommuteCase _ _ Zero _ _ _ (Just (MkNewDecl _ _)) Refl = Refl
instOpenSkelDeclCommuteCase sig rt (Succ f') args d dargs (Just (MkNewDecl ks rep)) Refl =
    case instOpenSkelCommute sig rt f' args (revOpenSkels (maskParamList OSMatch ks (rolesOf rt d) dargs)) (eraseTy rep) of
        Refl -> case instOpenRevAppend args (maskParamList OSMatch ks (rolesOf rt d) dargs) [] of
            Refl -> case instOpenMaskParam args ks (rolesOf rt d) dargs of
                Refl -> Refl

-- | Append-snoc associativity for 'SkelTy' lists.
appendSkelsSnoc ::
    foreach (pre :: List SkelTy) (s :: SkelTy) (suf :: List SkelTy) ->
    appendSkels pre (s : suf) :~: appendSkels (appendSkels pre [s]) suf
appendSkelsSnoc [] _ _ = Refl
appendSkelsSnoc (_ : pre) s suf = case appendSkelsSnoc pre s suf of Refl -> Refl

-- | Length of @appendSkels pre [s]@ equals @Succ (lenSkels pre)@.
lenSkelsSnoc :: foreach (pre :: List SkelTy) (s :: SkelTy) -> lenSkels (appendSkels pre [s]) :~: Succ (lenSkels pre)
lenSkelsSnoc [] _ = Refl
lenSkelsSnoc (_ : pre) s = case lenSkelsSnoc pre s of Refl -> Refl

-- | Indexing at @lenSkels pre@ in @appendSkels pre (s : suf)@ yields @s@.
nthSkelAppendHere ::
    foreach (pre :: List SkelTy) (s :: SkelTy) (suf :: List SkelTy) ->
    nthSkel (appendSkels pre (s : suf)) (lenSkels pre) :~: s
nthSkelAppendHere [] _ _ = Refl
nthSkelAppendHere (_ : pre) s suf = nthSkelAppendHere pre s suf

-- | Length-witnessed instantiation of 'keptParamEnvAcc' driven by 'ValidUArgs'.
instKeptParamEnvValid ::
    foreach (sig :: Sig) (rt :: RoleTable) (pre :: List SkelTy) (ks :: List Kind) (rs :: List Role) (as :: List U) (acc :: KeptParamEnv) ->
    ValidUArgs sig rt ks rs as ->
    instOpenSkels (appendSkels pre (keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] as))) (keptParamEnvAcc acc (lenSkels pre) ks rs)
        :~: revAppendSkels (maskParamList SKMatch ks rs (skelUsWith sig rt (lenSig sig) [] as)) (instOpenSkels (appendSkels pre (keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] as))) acc)
instKeptParamEnvValid _ _ _ [] [] [] _ VUANil = Refl
instKeptParamEnvValid sig rt pre (k : ks) (r : rs) (a : as) acc (VUAKept _ eq _ rest) =
    case eq of
        Refl ->
            case appendSkelsSnoc pre (skelUWith sig rt (lenSig sig) [] a) (keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] as)) of
                Refl -> case lenSkelsSnoc pre (skelUWith sig rt (lenSig sig) [] a) of
                    Refl -> case nthSkelAppendHere pre (skelUWith sig rt (lenSig sig) [] a) (keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] as)) of
                        Refl ->
                            case instKeptParamEnvValid sig rt (appendSkels pre [skelUWith sig rt (lenSig sig) [] a]) ks rs as (OSParam (lenSkels pre) : acc) rest of
                                Refl -> Refl
instKeptParamEnvValid sig rt pre (k : ks) (r : rs) (_ : as) acc (VUADrop eq rest) =
    case eq of
        Refl -> instKeptParamEnvValid sig rt pre ks rs as (OSMatch : acc) rest

-- | Parameter-shape environment aligning 'ParamEnv' with closed 'KType' parameter shapes.
type ParamSkelEnv :: Sig -> RoleTable -> ParamEnv -> List U -> List SkelTy -> Type
data ParamSkelEnv sig rt penv us typeSkels where
    PSENil :: ParamSkelEnv sig rt [] [] typeSkels
    PSEJust ::
        Lookup typeSkels k sk ->
        ValidU sig rt u ->
        skelU0 sig rt u :~: sk ->
        ParamSkelEnv sig rt penv us typeSkels ->
        ParamSkelEnv sig rt (Just k : penv) (u : us) typeSkels
    PSENothing ::
        ParamSkelEnv sig rt penv us typeSkels ->
        ParamSkelEnv sig rt (Nothing : penv) (u : us) typeSkels

-- | Shift every 'ValidU' in 'ParamSkelEnv' at index 0.
shiftParamSkelEnv ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    ParamSkelEnv sig rt penv us typeSkels ->
    ParamSkelEnv sig rt penv (shiftUs Zero us) typeSkels
shiftParamSkelEnv _ _ PSENil = PSENil
shiftParamSkelEnv sig rt (PSEJust lk vu eqSk rest) =
    PSEJust
        lk
        (validUShift sig rt Zero vu)
        (case skelUShift sig rt (lenSig sig) Zero [] vu of Refl -> eqSk)
        (shiftParamSkelEnv sig rt rest)
shiftParamSkelEnv sig rt (PSENothing rest) = PSENothing (shiftParamSkelEnv sig rt rest)

-- | Result of looking up @Just k@ in 'ParamSkelEnv'.
data ParamSkelHit (sig :: Sig) (rt :: RoleTable) (u :: U) (typeSkels :: List SkelTy) (k :: Nat) where
    ParamSkelHit ::
        Lookup typeSkels k sk ->
        ValidU sig rt u ->
        skelU0 sig rt u :~: sk ->
        ParamSkelHit sig rt u typeSkels k

-- | Look up a 'Just k' entry in 'ParamSkelEnv'.
lookupParamSkelEnv ::
    Lookup penv x (Just k) ->
    ParamSkelEnv sig rt penv us typeSkels ->
    ParamSkelHit sig rt (nthU us x) typeSkels k
lookupParamSkelEnv LHere (PSEJust lk vu eqSk _) = ParamSkelHit lk vu eqSk
lookupParamSkelEnv (LThere l) (PSEJust _ _ _ rest) = lookupParamSkelEnv l rest
lookupParamSkelEnv (LThere l) (PSENothing rest) = lookupParamSkelEnv l rest

-- | Collect the 'skel0' of every 'KType' parameter in source order.
typeParamSkels :: Sig -> RoleTable -> List Kind -> List U -> List SkelTy
typeParamSkels sig rt (KType : ks) (u : us) = skelU0 sig rt u : typeParamSkels sig rt ks us
typeParamSkels sig rt (_ : ks) (_ : us) = typeParamSkels sig rt ks us
typeParamSkels _ _ _ _ = []

-- | Build 'ParamSkelEnv' in de Bruijn telescope order from 'LogicalKArgs'.
buildParamSkelEnvAcc ::
    forall g kenv pAcc uAcc.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    NoTypeVarCtx g ->
    foreach (pre :: List SkelTy) (ks :: List Kind) (ts :: List Ty) ->
    LogicalKArgs sig g ts ks kenv ->
    ParamSkelEnv sig rt pAcc uAcc (appendSkels pre (typeParamSkels sig rt ks (eraseTys ts))) ->
    ParamSkelEnv sig rt (paramEnvAcc pAcc (lenSkels pre) ks) (revAppendUs (eraseTys ts) uAcc) (appendSkels pre (typeParamSkels sig rt ks (eraseTys ts)))
buildParamSkelEnvAcc _ _ _ _ _ [] [] LKArgsNil acc = acc
buildParamSkelEnvAcc sig rt rsig ntv pre (KType : ks) (t : ts) (LKArgsType kt rest) acc =
    case appendSkelsSnoc pre (skelU0 sig rt (eraseTy t)) (typeParamSkels sig rt ks (eraseTys ts)) of
        Refl -> case lenSkelsSnoc pre (skelU0 sig rt (eraseTy t)) of
            Refl ->
                buildParamSkelEnvAcc
                    sig
                    rt
                    rsig
                    ntv
                    (appendSkels pre [skelU0 sig rt (eraseTy t)])
                    ks
                    ts
                    rest
                    (PSEJust (lookupAppendSkelHere pre (skelU0 sig rt (eraseTy t)) (typeParamSkels sig rt ks (eraseTys ts))) (logicalKindToValidU sig rt rsig t ntv kt) Refl acc)
buildParamSkelEnvAcc sig rt rsig ntv pre (KTy _ : ks) (t : ts) (LKArgsIdx _ rest) acc =
    buildParamSkelEnvAcc sig rt rsig ntv pre ks ts rest (PSENothing acc :: ParamSkelEnv sig rt (Nothing : pAcc) (eraseTy t : uAcc) (appendSkels pre (typeParamSkels sig rt ks (eraseTys ts))))

-- | Lookup at @lenSkels pre@ in @appendSkels pre (s : suf)@.
lookupAppendSkelHere ::
    foreach (pre :: List SkelTy) (s :: SkelTy) (suf :: List SkelTy) ->
    Lookup (appendSkels pre (s : suf)) (lenSkels pre) s
lookupAppendSkelHere [] _ _ = LHere
lookupAppendSkelHere (_ : pre) s suf = LThere (lookupAppendSkelHere pre s suf)

-- | Uniform recursive arguments reproduce the exact kept parameter shapes of the outer application.
uniformSelfKeepEq ::
    foreach (sig :: Sig) (rt :: RoleTable) (outEnv :: List SkelTy) (pre :: List SkelTy) (ks :: List Kind) (rs :: List Role) (ts0 :: List U) (tsRec :: List Ty) ->
    ParamSkelEnv sig rt penv slotUs (appendSkels pre (typeParamSkels sig rt ks ts0)) ->
    ValidUArgs sig rt ks rs ts0 ->
    UniformSelfArgs d penv ks (lenSkels pre) tsRec ->
    keepParamList ks rs (skelUsWith sig rt (lenSig sig) outEnv (substParamsUs slotUs (eraseTys tsRec)))
        :~: keepParamList ks rs (skelUsWith sig rt (lenSig sig) [] ts0)
uniformSelfKeepEq _ _ _ _ [] [] [] [] _ VUANil USANil = Refl
uniformSelfKeepEq sig rt outEnv pre (KType : ks) (r : rs) (u0 : ts0) (TVar x : tsRec) pse vargs (USAType lx urest) =
    case vargs of
        VUAKept _ eqKeep _ vrest -> case eqKeep of
            Refl -> case lookupParamSkelEnv lx pse of
                ParamSkelHit lk vu eqSk ->
                    case lookupUnique lk (lookupAppendSkelHere pre (skelU0 sig rt u0) (typeParamSkels sig rt ks ts0)) of
                        Refl -> case skelUEnvIndep sig rt (lenSig sig) outEnv [] vu of
                            Refl -> case appendSkelsSnoc pre (skelU0 sig rt u0) (typeParamSkels sig rt ks ts0) of
                                Refl -> case lenSkelsSnoc pre (skelU0 sig rt u0) of
                                    Refl -> case uniformSelfKeepEq sig rt outEnv (appendSkels pre [skelU0 sig rt u0]) ks rs ts0 tsRec pse vrest urest of
                                        Refl -> case eqSk of Refl -> Refl
        VUADrop eqDrop vrest -> case eqDrop of
            Refl -> case appendSkelsSnoc pre (skelU0 sig rt u0) (typeParamSkels sig rt ks ts0) of
                Refl -> case lenSkelsSnoc pre (skelU0 sig rt u0) of
                    Refl -> uniformSelfKeepEq sig rt outEnv (appendSkels pre [skelU0 sig rt u0]) ks rs ts0 tsRec pse vrest urest
uniformSelfKeepEq sig rt outEnv pre (KTy _ : ks) (r : rs) (_ : ts0) (_ : tsRec) pse vargs (USAIdx _ urest) =
    case vargs of
        VUAKept _ eqKeep _ _ -> case eqKeep of {}
        VUADrop eqDrop vrest -> case eqDrop of
            Refl -> uniformSelfKeepEq sig rt outEnv pre ks rs ts0 tsRec pse vrest urest

-- | Lift 'evalPosCode' across an 'ExtendsOpen' extension of @bases@.
evalPosCodeExt ::
    foreach (args :: List SkelTy) (self :: SkelTy) (bases :: List OpenSkel) (bases' :: List OpenSkel) ->
    ExtendsOpen bases bases' ->
    DeclBoundPosCode bases code ->
    evalPosCode (instOpenSkels args bases') self code :~: evalPosCode (instOpenSkels args bases) self code
evalPosCodeExt args _ bases bases' ext (DBPCBase l) =
    case lookupIndex l of
        Is n -> case nthSkelInstOpen args bases' n (liftLookupExt ext l) of
            Refl -> case nthSkelInstOpen args bases n l of Refl -> Refl
evalPosCodeExt _ _ _ _ _ DBPCSelf = Refl
evalPosCodeExt args self bases bases' ext (DBPCArr l dcod) =
    case lookupIndex l of
        Is n -> case nthSkelInstOpen args bases' n (liftLookupExt ext l) of
            Refl -> case nthSkelInstOpen args bases n l of
                Refl -> case evalPosCodeExt args self bases bases' ext dcod of Refl -> Refl
evalPosCodeExt args self bases bases' ext (DBPCBox dcod) = case evalPosCodeExt args self bases bases' ext dcod of Refl -> Refl
evalPosCodeExt args self bases bases' ext (DBPCCoArr dcod) = case evalPosCodeExt args self bases bases' ext dcod of Refl -> Refl
evalPosCodeExt args self bases bases' ext (DBPCCoArrR dcod) = case evalPosCodeExt args self bases bases' ext dcod of Refl -> Refl

-- | Extract the index @n@ retained in a 'Lookup'.
lookupIndex :: Lookup xs n x -> Is n
lookupIndex LHere = Is Zero
lookupIndex (LThere l) = case lookupIndex l of Is n -> Is (Succ n)

-- | Key soundness theorem for 'compilePosTy': evaluating the compiled 'PosCode' equals 'skelUWith' of the substituted field type.
evalPosCodeSound ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (ks :: List Kind) (ts0 :: List U) (kenv :: KeptParamEnv) (bases :: List OpenSkel) (t :: Ty) (outEnv :: List SkelTy) (slotUs :: List U) (heights :: List Nat) ->
    Lookup sig d (MkDecl ks cs) ->
    ValidUArgs sig rt ks (rolesOf rt d) ts0 ->
    HasKind sig g t KType ->
    RoleGe req RRep ->
    RoleTy rt rs t req ->
    StrictPosTy d ks penv t ->
    SubstEnvU sig rt g rs slotUs (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv) heights ->
    ParamSkelEnv sig rt penv slotUs (typeParamSkels sig rt ks ts0) ->
    DeclBoundOpenSkels d kenv ->
    DeclBoundOpenSkels d bases ->
    skelUWith sig rt (lenSig sig) outEnv (substParamsU slotUs (eraseTy t))
        :~: evalPosCode
                ( instOpenSkels
                    (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0))
                    (posResBases (compilePosTy sig rt d kenv bases t))
                )
                (SKCon d (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)))
                (posResCode (compilePosTy sig rt d kenv bases t))
evalPosCodeSound sig rt ls rsig d ks ts0 kenv bases t outEnv slotUs heights ld vargs0 hk rge rty spt senv pse dkenv dbases =
    evalPosCodeSoundBool sig rt ls rsig d ks ts0 kenv bases t outEnv slotUs heights ld vargs0 hk rge rty spt senv pse dkenv dbases (mentionsDeclTy d t) Refl

-- | Helper for 'evalPosCodeSound' dispatching on @mentionsDeclTy d t@ by equations.
evalPosCodeSoundBool ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (ks :: List Kind) (ts0 :: List U) (kenv :: KeptParamEnv) (bases :: List OpenSkel) (t :: Ty) (outEnv :: List SkelTy) (slotUs :: List U) (heights :: List Nat) ->
    Lookup sig d (MkDecl ks cs) ->
    ValidUArgs sig rt ks (rolesOf rt d) ts0 ->
    HasKind sig g t KType ->
    RoleGe req RRep ->
    RoleTy rt rs t req ->
    StrictPosTy d ks penv t ->
    SubstEnvU sig rt g rs slotUs (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv) heights ->
    ParamSkelEnv sig rt penv slotUs (typeParamSkels sig rt ks ts0) ->
    DeclBoundOpenSkels d kenv ->
    DeclBoundOpenSkels d bases ->
    foreach (m :: Bool) ->
    m :~: mentionsDeclTy d t ->
    skelUWith sig rt (lenSig sig) outEnv (substParamsU slotUs (eraseTy t))
        :~: evalPosCode
                ( instOpenSkels
                    (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0))
                    (posResBases (compilePosTy sig rt d kenv bases t))
                )
                (SKCon d (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)))
                (posResCode (compilePosTy sig rt d kenv bases t))
evalPosCodeSoundBool sig rt ls rsig d ks ts0 kenv bases t outEnv slotUs heights ld vargs0 hk rge rty spt senv pse dkenv dbases False Refl =
    case unfoldRepU
        sig
        rt
        ls
        rsig
        (tySize t)
        d
        t
        slotUs
        (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv)
        heights
        (leRefl (tySize t))
        (ltToLe (lookupLtLenSig sig ld))
        hk
        (strictPosNoMentionsBound d t spt Refl)
        rge
        rty
        senv of
        UnfoldRes vt eqSkT _ ->
            case skelUEnvIndep sig rt (lenSig sig) outEnv [] vt of
                Refl -> case eqSkT of
                    Refl -> case skelUFuelIndep sig rt ls d (lenSig sig) d (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv) t (ltToLe (lookupLtLenSig sig ld)) (leRefl d) (strictPosNoMentionsBound d t spt Refl) of
                        Refl -> case instOpenSkelCommute sig rt d (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv (eraseTy t) of
                            Refl -> case nthSkelInstOpen (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) (appendOpenSkels bases [openSkelUWith sig rt d kenv (eraseTy t)]) (lenOpenSkels bases) (lookupAppendHere bases (openSkelUWith sig rt d kenv (eraseTy t))) of
                                Refl -> Refl
evalPosCodeSoundBool sig rt ls rsig d ks ts0 kenv bases t outEnv slotUs heights ld vargs0 hk rge rty spt senv pse dkenv dbases True Refl =
    case spt of
        SPBase dt -> case declBoundNotMentions d t dt of {}
        SPSelf eqSp usa -> case eqSp of
            Refl -> case eqNatRefl d of
                Refl ->
                    let eqPos :: compilePosTy sig rt d kenv bases t :~: MkPosCompileRes bases PCSelf
                        eqPos = Refl
                     in case eqPos of
                            Refl -> case extractConSpineTys t eqSp of
                                Is tsRec -> case tConSpineSound t eqSp of
                                    Refl -> case eraseTConApp d tsRec of
                                        Refl -> case substParamsApplyTyU slotUs (UNode Zero d []) (eraseTys tsRec) of
                                            Refl -> case substParamsUNodeNil slotUs Zero d of
                                                Refl -> case skelUConApp sig rt (lenSig sig) outEnv d (substParamsUs slotUs (eraseTys tsRec)) of
                                                    Refl -> case lookupDeclAtSound sig ld of
                                                        Refl -> case uniformSelfKeepEq sig rt outEnv [] ks (rolesOf rt d) ts0 tsRec pse vargs0 usa of
                                                            Refl -> Refl
        SPArr _ _ da spb -> case t of
            TArr _ _ _ a b -> case hk of
                KArrSolo{} -> case spb of
                    SPBase db -> case db of {}
                    SPSelf eqSp _ -> case eqSp of {}
                KArrPrim _ _ _ -> case declBoundNotMentions d a da of {}
                KArr _ _ ka kb -> case rty of
                    RTPhant -> case rge of {}
                    RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
                    RTArr _ _ ra rb ->
                        case compilePosTyBounded
                            sig
                            rt
                            ls
                            d
                            kenv
                            (appendOpenSkels bases [openSkelUWith sig rt d kenv (eraseTy a)])
                            b
                            dkenv
                            (appendBoundedOpen bases [openSkelUWith sig rt d kenv (eraseTy a)] dbases (DBOSCons (openSkelUWithBounded sig rt ls d d d kenv a (leRefl d) (leRefl d) dkenv da) DBOSNil))
                            spb of
                            CompilePosBounded (Is bases2) ext2 _ _ ->
                                case unfoldRepU
                                    sig
                                    rt
                                    ls
                                    rsig
                                    (tySize a)
                                    d
                                    a
                                    slotUs
                                    (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv)
                                    heights
                                    (leRefl (tySize a))
                                    (ltToLe (lookupLtLenSig sig ld))
                                    ka
                                    da
                                    rge
                                    ra
                                    senv of
                                    UnfoldRes va eqSkA _ ->
                                        case skelUEnvIndep sig rt (lenSig sig) outEnv [] va of
                                            Refl -> case eqSkA of
                                                Refl -> case skelUFuelIndep sig rt ls d (lenSig sig) d (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv) a (ltToLe (lookupLtLenSig sig ld)) (leRefl d) da of
                                                    Refl -> case instOpenSkelCommute sig rt d (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv (eraseTy a) of
                                                        Refl -> case nthSkelInstOpen (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) bases2 (lenOpenSkels bases) (liftLookupExt ext2 (lookupAppendHere bases (openSkelUWith sig rt d kenv (eraseTy a)))) of
                                                            Refl -> case paramsWeakenU slotUs (eraseTy b) of
                                                                Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch outEnv (substParamsU slotUs (eraseTy b)) of
                                                                    Refl ->
                                                                        case evalPosCodeSound
                                                                            sig
                                                                            rt
                                                                            ls
                                                                            rsig
                                                                            d
                                                                            ks
                                                                            ts0
                                                                            kenv
                                                                            (appendOpenSkels bases [openSkelUWith sig rt d kenv (eraseTy a)])
                                                                            b
                                                                            outEnv
                                                                            slotUs
                                                                            heights
                                                                            ld
                                                                            vargs0
                                                                            kb
                                                                            rge
                                                                            rb
                                                                            spb
                                                                            senv
                                                                            pse
                                                                            dkenv
                                                                            (appendBoundedOpen bases [openSkelUWith sig rt d kenv (eraseTy a)] dbases (DBOSCons (openSkelUWithBounded sig rt ls d d d kenv a (leRefl d) (leRefl d) dkenv da) DBOSNil)) of
                                                                            Refl -> Refl
        SPPi _ da spb -> case t of
            TPi _ _ _ a b -> case hk of
                KPi _ _ ka kb -> case rty of
                    RTPhant -> case rge of {}
                    RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
                    RTPi _ ra rb ->
                        case compilePosTyBounded
                            sig
                            rt
                            ls
                            d
                            (OSMatch : kenv)
                            (appendOpenSkels bases [openSkelUWith sig rt d kenv (eraseTy a)])
                            b
                            (DBOSCons DBOSMatch dkenv)
                            (appendBoundedOpen bases [openSkelUWith sig rt d kenv (eraseTy a)] dbases (DBOSCons (openSkelUWithBounded sig rt ls d d d kenv a (leRefl d) (leRefl d) dkenv da) DBOSNil))
                            spb of
                            CompilePosBounded (Is bases2) ext2 _ _ ->
                                case unfoldRepU
                                    sig
                                    rt
                                    ls
                                    rsig
                                    (tySize a)
                                    d
                                    a
                                    slotUs
                                    (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv)
                                    heights
                                    (leRefl (tySize a))
                                    (ltToLe (lookupLtLenSig sig ld))
                                    ka
                                    da
                                    RGNom
                                    ra
                                    senv of
                                    UnfoldRes va eqSkA _ ->
                                        case skelUEnvIndep sig rt (lenSig sig) outEnv [] va of
                                            Refl -> case eqSkA of
                                                Refl -> case skelUFuelIndep sig rt ls d (lenSig sig) d (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv) a (ltToLe (lookupLtLenSig sig ld)) (leRefl d) da of
                                                    Refl -> case instOpenSkelCommute sig rt d (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv (eraseTy a) of
                                                        Refl -> case nthSkelInstOpen (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) bases2 (lenOpenSkels bases) (liftLookupExt ext2 (lookupAppendHere bases (openSkelUWith sig rt d kenv (eraseTy a)))) of
                                                            Refl ->
                                                                case evalPosCodeSound
                                                                    sig
                                                                    rt
                                                                    ls
                                                                    rsig
                                                                    d
                                                                    ks
                                                                    ts0
                                                                    (OSMatch : kenv)
                                                                    (appendOpenSkels bases [openSkelUWith sig rt d kenv (eraseTy a)])
                                                                    b
                                                                    (SKMatch : outEnv)
                                                                    (UVar Zero : shiftUs Zero slotUs)
                                                                    (Zero : heights)
                                                                    ld
                                                                    vargs0
                                                                    kb
                                                                    rge
                                                                    rb
                                                                    spb
                                                                    (SEUDrop DERet (shiftSubstEnvU sig rt senv))
                                                                    (PSENothing (shiftParamSkelEnv sig rt pse))
                                                                    (DBOSCons DBOSMatch dkenv)
                                                                    (appendBoundedOpen bases [openSkelUWith sig rt d kenv (eraseTy a)] dbases (DBOSCons (openSkelUWithBounded sig rt ls d d d kenv a (leRefl d) (leRefl d) dkenv da) DBOSNil)) of
                                                                    Refl -> Refl
        SPAllIdx _ _ spb -> case t of
            TAll _ _ (KTy _) b -> case hk of
                KAll _ _ kb -> case rty of
                    RTPhant -> case rge of {}
                    RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
                    RTAll _ _ rb ->
                        case compilePosTyBounded sig rt ls d (OSMatch : kenv) bases b (DBOSCons DBOSMatch dkenv) dbases spb of
                            CompilePosBounded _ _ _ _ ->
                                case evalPosCodeSound
                                    sig
                                    rt
                                    ls
                                    rsig
                                    d
                                    ks
                                    ts0
                                    (OSMatch : kenv)
                                    bases
                                    b
                                    (SKMatch : outEnv)
                                    (UVar Zero : shiftUs Zero slotUs)
                                    (Zero : heights)
                                    ld
                                    vargs0
                                    kb
                                    rge
                                    rb
                                    spb
                                    (SEUDrop DEIdx (shiftSubstEnvU sig rt senv))
                                    (PSENothing (shiftParamSkelEnv sig rt pse))
                                    (DBOSCons DBOSMatch dkenv)
                                    dbases of
                                    Refl -> Refl
        SPCoArr _ _ spb -> case t of
            TCoArr _ _ b -> case hk of
                KCoArr _ _ kb -> case rty of
                    RTPhant -> case rge of {}
                    RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
                    RTCoArr _ _ rb ->
                        case compilePosTyBounded sig rt ls d (OSMatch : kenv) bases b (DBOSCons DBOSMatch dkenv) dbases spb of
                            CompilePosBounded _ _ _ _ ->
                                case evalPosCodeSound
                                    sig
                                    rt
                                    ls
                                    rsig
                                    d
                                    ks
                                    ts0
                                    (OSMatch : kenv)
                                    bases
                                    b
                                    (SKMatch : outEnv)
                                    (UVar Zero : shiftUs Zero slotUs)
                                    (Zero : heights)
                                    ld
                                    vargs0
                                    kb
                                    rge
                                    rb
                                    spb
                                    (SEUDrop DECoer (shiftSubstEnvU sig rt senv))
                                    (PSENothing (shiftParamSkelEnv sig rt pse))
                                    (DBOSCons DBOSMatch dkenv)
                                    dbases of
                                    Refl -> Refl
        SPCoArrR _ _ spb -> case t of
            TCoArrR _ _ b -> case hk of
                KCoArrR _ _ kb -> case rty of
                    RTPhant -> case rge of {}
                    RTDApp ld' rargs -> rtdAppNotConSpine Refl ld' rargs
                    RTCoArrR _ _ rb ->
                        case compilePosTyBounded sig rt ls d (OSMatch : kenv) bases b (DBOSCons DBOSMatch dkenv) dbases spb of
                            CompilePosBounded _ _ _ _ ->
                                case evalPosCodeSound
                                    sig
                                    rt
                                    ls
                                    rsig
                                    d
                                    ks
                                    ts0
                                    (OSMatch : kenv)
                                    bases
                                    b
                                    (SKMatch : outEnv)
                                    (UVar Zero : shiftUs Zero slotUs)
                                    (Zero : heights)
                                    ld
                                    vargs0
                                    kb
                                    rge
                                    rb
                                    spb
                                    (SEUDrop DECoerR (shiftSubstEnvU sig rt senv))
                                    (PSENothing (shiftParamSkelEnv sig rt pse))
                                    (DBOSCons DBOSMatch dkenv)
                                    dbases of
                                    Refl -> Refl

-- | Lockstep witness matching a constructor's runtime slots against its compiled 'PosCode's and closed field shapes.
type SlotsCodeMatch :: Sig -> RoleTable -> Nat -> List SkelTy -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> List PosCode -> Type
data SlotsCodeMatch sig rt d keptArgs slots xs kos es env codes where
    SCMNil :: SlotsCodeMatch sig rt d keptArgs [] [] [] [] env []
    SCMEx ::
        SlotsCodeMatch sig rt d keptArgs slots xs kos es (ArgTy x : env) codes ->
        SlotsCodeMatch sig rt d keptArgs (SEx (KTy a) : slots) (x : xs) kos es env codes
    SCMEq ::
        SlotsCodeMatch sig rt d keptArgs slots xs kos es (ArgCo ko : env) codes ->
        SlotsCodeMatch sig rt d keptArgs (SEq (MkEqn l r) : slots) xs (RANom ko : kos) es env codes
    SCMEqR ::
        SlotsCodeMatch sig rt d keptArgs slots xs kos es env codes ->
        SlotsCodeMatch sig rt d keptArgs (SEqR (MkEqn l r) : slots) xs (RARep ko : kos) es env codes
    SCMPrim ::
        DeclBoundPosCode (declBases sig rt d) code ->
        skel0 sig rt (TPrim p) :~: evalPosCode (instOpenSkels keptArgs (declBases sig rt d)) (SKCon d keptArgs) code ->
        SlotsCodeMatch sig rt d keptArgs slots xs kos es env codes ->
        SlotsCodeMatch sig rt d keptArgs (SPrimField p : slots) xs kos (e : es) env (code : codes)
    SCMField ::
        DeclBoundPosCode (declBases sig rt d) code ->
        skel0 sig rt (substParamsD Zero env f) :~: evalPosCode (instOpenSkels keptArgs (declBases sig rt d)) (SKCon d keptArgs) code ->
        SlotsCodeMatch sig rt d keptArgs slots xs kos es (ArgTy (reflect e) : env) codes ->
        SlotsCodeMatch sig rt d keptArgs (SField mp f : slots) xs kos (e : es) env (code : codes)

-- | Result of compiling and matching constructor @i@ of datatype @d@.
data CompiledSlotsRes (sig :: Sig) (rt :: RoleTable) (d :: Nat) (i :: Nat) (ks :: List Kind) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) where
    CompiledSlotsRes ::
        forall sig rt d i ks ts slots xs kos es.
        foreach (conCodes :: List PosCode) ->
        Lookup (declCodes sig rt d) i conCodes ->
        SlotsCodeMatch
            sig
            rt
            d
            (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts)))
            slots
            xs
            kos
            es
            (tyArgs (revTys ts))
            conCodes ->
        CompiledSlotsRes sig rt d i ks ts slots xs kos es

-- | Helper walking one constructor's slots to build 'SlotsCodeMatch'.
evalCompiledSlotsWalk ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (ks :: List Kind) (ts0 :: List U) (kenv :: KeptParamEnv) (bases :: List OpenSkel) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (slotEnv :: List Arg) (heights :: List Nat) ->
    Lookup sig d (MkDecl ks cs) ->
    ValidUArgs sig rt ks (rolesOf rt d) ts0 ->
    ExtendsOpen
        (slotsResBases (compileSlots sig rt d kenv bases slots))
        (declBases sig rt d) ->
    WfSlots sig g slots ->
    RoleSlots rt rs slots ->
    StrictPosSlots d ks penv slots ->
    SlotsOk sig gs slots xs kos es slotEnv ->
    SubstEnvU sig rt g rs (eraseArgs slotEnv) (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) kenv) heights ->
    ParamSkelEnv sig rt penv (eraseArgs slotEnv) (typeParamSkels sig rt ks ts0) ->
    DeclBoundOpenSkels d kenv ->
    DeclBoundOpenSkels d bases ->
    SlotsCodeMatch
        sig
        rt
        d
        (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0))
        slots
        xs
        kos
        es
        slotEnv
        (slotsResCodes (compileSlots sig rt d kenv bases slots))
evalCompiledSlotsWalk _ _ _ _ _ _ _ _ _ [] [] [] [] _ _ _ _ _ WfSlotsNil RSNil SPSNil SlotsNil _ _ _ _ = SCMNil
evalCompiledSlotsWalk sig rt ls rsig d ks ts0 kenv bases (SEx (KTy _) : slots) (x : xs) kos es slotEnv heights ld vargs0 extEnd (WfSlotsEx _ _ wrest) (RSEx _ rrest) (SPSExIdx _ srest) (SlotsEx _ okrest) senv pse dkenv dbases =
    SCMEx
        ( evalCompiledSlotsWalk
            sig
            rt
            ls
            rsig
            d
            ks
            ts0
            (OSMatch : kenv)
            bases
            slots
            xs
            kos
            es
            (ArgTy x : slotEnv)
            (Zero : heights)
            ld
            vargs0
            extEnd
            wrest
            rrest
            srest
            okrest
            (SEUDrop DEIdx senv)
            (PSENothing pse)
            (DBOSCons DBOSMatch dkenv)
            dbases
        )
evalCompiledSlotsWalk sig rt ls rsig d ks ts0 kenv bases (SEq (MkEqn _ _) : slots) xs (RANom ko : kos) es slotEnv heights ld vargs0 extEnd (WfSlotsEq _ _ _ _ wrest) (RSEq _ _ rrest) (SPSEq _ _ srest) (SlotsEq _ okrest) senv pse dkenv dbases =
    SCMEq
        ( evalCompiledSlotsWalk
            sig
            rt
            ls
            rsig
            d
            ks
            ts0
            (OSMatch : kenv)
            bases
            slots
            xs
            kos
            es
            (ArgCo ko : slotEnv)
            (Zero : heights)
            ld
            vargs0
            extEnd
            wrest
            rrest
            srest
            okrest
            (SEUDrop DECoer senv)
            (PSENothing pse)
            (DBOSCons DBOSMatch dkenv)
            dbases
        )
evalCompiledSlotsWalk sig rt ls rsig d ks ts0 kenv bases (SEqR (MkEqn _ _) : slots) xs (RARep _ : kos) es slotEnv heights ld vargs0 extEnd (WfSlotsEqR _ _ _ _ wrest) (RSEqR _ _ rrest) (SPSEqR _ _ srest) (SlotsEqR _ okrest) senv pse dkenv dbases =
    SCMEqR
        ( evalCompiledSlotsWalk
            sig
            rt
            ls
            rsig
            d
            ks
            ts0
            kenv
            bases
            slots
            xs
            kos
            es
            slotEnv
            heights
            ld
            vargs0
            extEnd
            wrest
            rrest
            srest
            okrest
            senv
            pse
            dkenv
            dbases
        )
evalCompiledSlotsWalk sig rt ls rsig d ks ts0 kenv bases (SPrimField p : slots) xs kos (_ : es) slotEnv heights ld vargs0 extEnd (WfSlotsPrim wrest) (RSPrim rrest) (SPSPrim srest) (SlotsPrim _ okrest) senv pse dkenv dbases =
    case compileSlotsBounded sig rt ls d kenv (appendOpenSkels bases [OSPrim p]) slots dkenv (appendBoundedOpen bases [OSPrim p] dbases (DBOSCons DBOSPrim DBOSNil)) srest of
        CompileSlotsBounded (Is basesEnd) extRest _ _ ->
            let lHere = liftLookupExt (extendsOpenTrans (appendOpenSkels bases [OSPrim p]) basesEnd (declBases sig rt d) extRest extEnd) (lookupAppendHere bases (OSPrim p))
             in SCMPrim
                    (DBPCBase lHere)
                    ( case primFromTagTag p of
                        Refl -> case nthSkelInstOpen (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) (declBases sig rt d) (lenOpenSkels bases) lHere of
                            Refl -> Refl
                    )
                    (evalCompiledSlotsWalk sig rt ls rsig d ks ts0 kenv (appendOpenSkels bases [OSPrim p]) slots xs kos es slotEnv heights ld vargs0 extEnd wrest rrest srest okrest senv pse dkenv (appendBoundedOpen bases [OSPrim p] dbases (DBOSCons DBOSPrim DBOSNil)))
evalCompiledSlotsWalk sig rt ls rsig d ks ts0 kenv bases (SField _ f : slots) xs kos (e : es) slotEnv heights ld vargs0 extEnd (WfSlotsField _ _ hf _ wrest) (RSField _ rf rrest) (SPSField _ spf srest) (SlotsField _ okrest) senv pse dkenv dbases =
    case compilePosTyBounded sig rt ls d kenv bases f dkenv dbases spf of
        CompilePosBounded (Is bases1) _ dbases1 dcod ->
            case compileSlotsBounded sig rt ls d (OSMatch : kenv) bases1 slots (DBOSCons DBOSMatch dkenv) dbases1 srest of
                CompileSlotsBounded (Is basesEnd) extRest _ _ ->
                    let extFull = extendsOpenTrans bases1 basesEnd (declBases sig rt d) extRest extEnd
                     in SCMField
                            (liftDBPC extFull dcod)
                            ( case eraseSubstParamsD Zero slotEnv f of
                                Refl -> case evalPosCodeSound sig rt ls rsig d ks ts0 kenv bases f [] (eraseArgs slotEnv) heights ld vargs0 hf RGRep rf spf senv pse dkenv dbases of
                                    Refl -> case evalPosCodeExt (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0)) (SKCon d (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] ts0))) bases1 (declBases sig rt d) extFull dcod of
                                        Refl -> Refl
                            )
                            ( evalCompiledSlotsWalk
                                sig
                                rt
                                ls
                                rsig
                                d
                                ks
                                ts0
                                (OSMatch : kenv)
                                bases1
                                slots
                                xs
                                kos
                                es
                                (ArgTy (reflect e) : slotEnv)
                                (Zero : heights)
                                ld
                                vargs0
                                extEnd
                                wrest
                                rrest
                                srest
                                okrest
                                (SEUDrop DERet senv)
                                (PSENothing pse)
                                (DBOSCons DBOSMatch dkenv)
                                dbases1
                            )

-- | Walk constructors @cs@ to reach constructor @i@ and produce 'CompiledSlotsRes'.
evalCompiledConsWalk ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (i :: Nat) (ks :: List Kind) (ts :: List Ty) (kenv :: KeptParamEnv) (bases :: List OpenSkel) (cs :: List Con) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (heights :: List Nat) ->
    Lookup sig d (MkDecl ks csAll) ->
    Lookup cs i (MkCon slots) ->
    ValidUArgs sig rt ks (rolesOf rt d) (eraseTys ts) ->
    ExtendsOpen
        (declResBases (compileCons sig rt d kenv bases cs))
        (declBases sig rt d) ->
    WfCons sig ks cs ->
    RoleCons rt (revRoles (rolesOf rt d)) cs ->
    StrictPosCons d ks cs ->
    SlotsOk sig gs slots xs kos es (tyArgs (revTys ts)) ->
    SubstEnvU sig rt (paramCtx ks) (revRoles (rolesOf rt d)) (eraseArgs (tyArgs (revTys ts))) (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts))) kenv) heights ->
    ParamSkelEnv sig rt (paramEnv ks) (eraseArgs (tyArgs (revTys ts))) (typeParamSkels sig rt ks (eraseTys ts)) ->
    DeclBoundOpenSkels d kenv ->
    DeclBoundOpenSkels d bases ->
    CompiledSlotsRes'
        sig
        rt
        d
        i
        ks
        ts
        slots
        xs
        kos
        es
        (declResCodes (compileCons sig rt d kenv bases cs))
evalCompiledConsWalk sig rt ls rsig d Zero ks ts kenv bases (MkCon slots : csRest) _ xs kos es heights ld LHere vargs0 extAll (WfConsCons (WfCon wfSlots) _) (RCCons rslots _) (SPConsCons (StrictPosCon sps) spRest) ok senv pse dkenv dbases =
    case compileSlotsBounded sig rt ls d kenv bases slots dkenv dbases sps of
        CompileSlotsBounded (Is bases1) _ dbases1 _ ->
            case compileConsBounded sig rt ls d kenv bases1 csRest dkenv dbases1 spRest of
                CompileConsBounded (Is basesEnd) extRest _ _ ->
                    CompiledSlotsRes'
                        (slotsResCodes (compileSlots sig rt d kenv bases slots))
                        LHere
                        ( evalCompiledSlotsWalk
                            sig
                            rt
                            ls
                            rsig
                            d
                            ks
                            (eraseTys ts)
                            kenv
                            bases
                            slots
                            xs
                            kos
                            es
                            (tyArgs (revTys ts))
                            heights
                            ld
                            vargs0
                            (extendsOpenTrans bases1 basesEnd (declBases sig rt d) extRest extAll)
                            wfSlots
                            rslots
                            sps
                            ok
                            senv
                            pse
                            dkenv
                            dbases
                        )
evalCompiledConsWalk sig rt ls rsig d (Succ i) ks ts kenv bases (MkCon slots0 : csRest) slots xs kos es heights ld (LThere lcon) vargs0 extAll (WfConsCons _ wcrest) (RCCons _ rcrest) (SPConsCons (StrictPosCon sps0) spRest) ok senv pse dkenv dbases =
    case compileSlotsBounded sig rt ls d kenv bases slots0 dkenv dbases sps0 of
        CompileSlotsBounded (Is bases1) _ dbases1 _ ->
            case compileConsBounded sig rt ls d kenv bases1 csRest dkenv dbases1 spRest of
                CompileConsBounded _ _ _ _ ->
                    case evalCompiledConsWalk sig rt ls rsig d i ks ts kenv bases1 csRest slots xs kos es heights ld lcon vargs0 extAll wcrest rcrest spRest ok senv pse dkenv dbases1 of
                        CompiledSlotsRes' conCodes lcode scm -> CompiledSlotsRes' conCodes (LThere lcode) scm

-- | Intermediate helper packaging 'Lookup' into an arbitrary constructor code list.
data CompiledSlotsRes' (sig :: Sig) (rt :: RoleTable) (d :: Nat) (i :: Nat) (ks :: List Kind) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (allCodes :: List (List PosCode)) where
    CompiledSlotsRes' ::
        forall sig rt d i ks ts slots xs kos es allCodes.
        foreach (conCodes :: List PosCode) ->
        Lookup allCodes i conCodes ->
        SlotsCodeMatch
            sig
            rt
            d
            (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts)))
            slots
            xs
            kos
            es
            (tyArgs (revTys ts))
            conCodes ->
        CompiledSlotsRes' sig rt d i ks ts slots xs kos es allCodes

-- | Compile and match constructor @i@ of algebraic datatype @d@ against its closed field shapes.
evalCompiledSlots ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (i :: Nat) (ks :: List Kind) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs i (MkCon slots) ->
    LogicalKArgs sig [] ts ks [] ->
    SlotsOk sig [] slots xs kos es (tyArgs (revTys ts)) ->
    CompiledSlotsRes sig rt d i ks ts slots xs kos es
evalCompiledSlots sig rt d i ks ts slots xs kos es ws ls rsig ld lcon lka ok =
    evalCompiledSlotsOpen sig rt d i ks ts slots xs kos es ws ls rsig NTVNil ld lcon lka ok

-- | 'evalCompiledSlots' in a context without type variables.
evalCompiledSlotsOpen ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (i :: Nat) (ks :: List Kind) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    NoTypeVarCtx g ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs i (MkCon slots) ->
    LogicalKArgs sig g ts ks [] ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
    CompiledSlotsRes sig rt d i ks ts slots xs kos es
evalCompiledSlotsOpen sig rt d i ks ts slots xs kos es ws ls rsig ntv ld lcon lka ok =
    case lookupDeclAtSound sig ld of
        Refl -> case lookupVal sig ld of
            Is (MkDecl _ cs) ->
                case rolesDeclAt rsig ld of
                    RolesDeclAt lr rk rcons -> case rolesOfLookup rt lr of
                        Refl -> case strictPosDeclAt d ls ld of
                            SPDeclData lks spcs ->
                                case eraseTyArgs (revTys ts) of
                                    Refl -> case eraseRevTys ts of
                                        Refl ->
                                            case instKeptParamEnvValid
                                                sig
                                                rt
                                                []
                                                ks
                                                (rolesOf rt d)
                                                (eraseTys ts)
                                                []
                                                (logicalKArgsToValidU sig rt rsig ts ks (rolesOf rt d) ntv rk lka) of
                                                Refl ->
                                                    case evalCompiledConsWalk
                                                        sig
                                                        rt
                                                        ls
                                                        rsig
                                                        d
                                                        i
                                                        ks
                                                        ts
                                                        (keptParamEnv ks (rolesOf rt d))
                                                        []
                                                        cs
                                                        slots
                                                        xs
                                                        kos
                                                        es
                                                        (revNats (maskParamList Zero ks (rolesOf rt d) (uHeightUs sig rt (lenSig sig) [] (eraseTys ts))))
                                                        ld
                                                        lcon
                                                        (logicalKArgsToValidU sig rt rsig ts ks (rolesOf rt d) ntv rk lka)
                                                        (extendsOpenRefl (declBases sig rt d))
                                                        (wfDeclAt ws ld)
                                                        rcons
                                                        spcs
                                                        ok
                                                        (buildSubstEnvAcc sig rt ks (rolesOf rt d) (eraseTys ts) lks (logicalKArgsToValidU sig rt rsig ts ks (rolesOf rt d) ntv rk lka) SEUNil)
                                                        (buildParamSkelEnvAcc sig rt rsig ntv [] ks ts lka PSENil)
                                                        (keptParamEnvAccBounded [] Zero ks (rolesOf rt d) DBOSNil)
                                                        DBOSNil of
                                                        CompiledSlotsRes' conCodes lcode scm -> CompiledSlotsRes conCodes lcode scm
