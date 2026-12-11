{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The binary erasure relation between closed logical terms and runtime
terms, by skeleton, with its closure lemmas. See Note [The erasure
relation].
-}
module DHCore.Dep.Logical.Open.EraseRel (
    -- * Source values
    SrcVal (..),
    expandSrcVal,
    castSrcVal,
    castArrVal,
    castBoxVal,
    castCoArrVal,
    castCoArrRVal,
    castConVal,

    -- * The relation
    RelMatch (..),
    RelMult (..),
    RelPrim (..),
    RelArr (..),
    RelBox (..),
    RelCoArr (..),
    RelCoArrR (..),
    AtE,
    InterpPosE (..),
    InterpFieldsE (..),
    MuDataE (..),
    RelE0,
    RelE0List,

    -- * Positive codes
    mapRelArr,
    mapRelBox,
    mapRelCoArr,
    mapRelCoArrR,
    PredEqE (..),
    atRelE0List,
    toInterpPosE,
    fromInterpPosE,

    -- * Closure
    relCast,
    relExpandS,
    relExpandR,

    -- * Level 1
    RelE1 (..),
    relE1ExpandS,
    relE1ExpandR,
    relE1ToRelE0,

    -- * Erasure with proof cases
    ProofErased (..),
    PEList (..),
    peErase,
) where

import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.EraseThm (RStepsTo, RTerm (..), eraseTerm (..), eraseTerms (..), rApplyOrd (..), substRTerm (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), logicalKindSubst (..), tConAppAbsurd (..))
import DHCore.Dep.Logical.Open.Regularity (appLamRArg)
import DHCore.Dep.Logical.Open.Relation (
    ArrValO (..),
    BareArrValO (..),
    BoxValO (..),
    CastToRep (..),
    CoArrRValO (..),
    CoArrValO (..),
    ConValO (..),
    NonConBare (..),
    NonConTarget (..),
    bareToArrVal,
    expandArrVal,
    expandConVal,
    lookupIdx,
    lookupInstOpenSkels,
    replaceCastStack,
 )
import DHCore.Dep.Logical.Open.Steps (CastStack (..), OuterCast (..), ncsToSteps, stepsTrans, wrapOC (..))
import DHCore.Dep.Logical.Skeleton (
    DeclBoundPosCode (..),
    NoTypeVarCtx (..),
    PosCode (..),
    SkelTy (..),
    declBases (..),
    declCodes (..),
    evalPosCode (..),
    instOpenSkels (..),
    lenSig (..),
    logicalKindToValidU,
    nthSkelInstOpen,
    skel0 (..),
    skelSubstCo,
    skelSubstIdxTy,
    skelSubstIndex,
    skelSubstRCo,
    skelUEnvIndep,
    skelUWith (..),
    skelUWithDropShift,
 )
import DHCore.Dep.Logical.Typing (
    Level (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalHasType (..),
    LogicalKind (..),
    LogicalLitBranches (..),
    LogicalRuntimeType (..),
    LogicalSlotsOk (..),
 )
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Prim (PrimTy, litType (..))
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Subst (Hit (..), SubstAt (..))
import DHCore.Dep.Syntax hiding (RCoApp)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [The erasure relation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'RelE0' relates a closed logical term @e@ to a runtime term @r@ at a
skeleton. It is the counterpart of graded's relation @®@ (Abel,
Danielsson and Eriksson, graded-type-theory, module
Graded.Erasure.LogicalRelation): a source term on the left, a target term
on the right, defined by the type. Here the type is the skeleton
('skel0'), as for the unary relation 'Red0O' ("DHCore.Dep.Logical.Open.Relation").

The relation is closed. The source context is empty, so there are no
worlds and no neutral forms. Each case holds a source value witness and a
runtime value witness:

  * 'SKMatch', 'SKMult', 'SKPrim': the source reaches the value @v@, bare
    or under one representational cast ('SrcVal'), and the runtime term
    reaches the erasure of @v@. 'SrcVal' has @v@ in its index, because the
    runtime value must be the erasure of the same value. The unary
    witnesses ('MatchValO', 'MultValO', 'PrimValO') hide @v@. The
    relation at 'SKMult' does not relate the factors of 'EMultMul': no
    eliminator reads a multiplicity, and 'SKMult' is not first order.
  * 'SKArr', 'SKBox', 'SKCoArr', 'SKCoArrR': the source witness is the
    unary one at the empty context ('ArrValO' and the others), the
    runtime term reaches the runtime abstraction, and a field relates the
    applications. The field applies the bare source abstraction, as
    'RedArrO' does; an elimination of a cast abstraction pushes the cast
    and uses the cast closure on both sides of the field. A type or
    coercion argument is 'RAbsurd' at runtime ('RSUnbox', 'RSCoBeta').
    The field of 'RelArr' takes 'Is' for both arguments: the
    fundamental lemma computes with the runtime argument.
  * 'SKCon': 'MuDataE', the binary counterpart of 'MuDataO'. The source
    reaches a constructor through cast layers ('ConValO'), and the
    runtime term reaches 'RCon' with the same datatype (shifted by one,
    as in 'eraseTerm'), the same constructor and the same slot order.
    'FieldsReady' on the runtime side is the premise of 'RSCase' and
    'RSCaseR', as 'CVBare' holds it on the source side. The fields are
    related pointwise by 'InterpFieldsE'. 'MuDataE' is strictly positive
    in the same way as 'MuDataO'.

The closure lemmas need no premise, because both sides are value
witnesses. 'relCast' adds one cast layer on the source side; the runtime
term does not change, because 'eraseTerm' removes casts. It takes the
cast as an 'OuterCast', so one lemma covers the nominal and the
representational cast. 'relExpandS' and 'relExpandR' expand one side
along a reduction. The source side takes 'NonCastSteps', because
'ConValO' records the cast layers itself ('expandConVal').
-}

-- | A closed source term that reaches the value @v@, bare or under one representational cast.
type SrcVal :: Sig -> Expr -> Expr -> Type
data SrcVal sig e v where
    SVBare :: StepsTo sig [] e v -> SrcVal sig e v
    SVCast :: Is r0 -> StepsTo sig [] e (ECastR v r0) -> SrcVal sig e v

-- | Backward expansion of a 'SrcVal'.
expandSrcVal :: StepsTo sig [] e1 e2 -> SrcVal sig e2 v -> SrcVal sig e1 v
expandSrcVal s (SVBare st) = SVBare (stepsTrans s st)
expandSrcVal s (SVCast ir0 st) = SVCast ir0 (stepsTrans s st)

-- | One outer cast of a 'SrcVal' at a non-constructor value.
castSrcVal :: foreach (sig :: Sig) (e :: Expr) (oc :: OuterCast) -> NonConBare v -> SrcVal sig e v -> SrcVal sig (wrapOC oc e) v
castSrcVal sig e oc ncb (SVBare st) = case replaceCastStack sig [] e CSNone oc st (NCTBare ncb) of
    CastToRep ir st' -> SVCast ir st'
castSrcVal sig e oc ncb (SVCast ir0 st) = case replaceCastStack sig [] e CSNone oc st (NCTCast ir0 ncb) of
    CastToRep ir st' -> SVCast ir st'

-- | One outer cast of an 'ArrValO' at the empty context.
castArrVal :: foreach (sig :: Sig) (e :: Expr) (oc :: OuterCast) -> ArrValO sig [] e lam -> ArrValO sig [] (wrapOC oc e) lam
castArrVal sig e oc av = case av of
    AVBareLam itm imp ia ib st -> case replaceCastStack sig [] e CSNone oc st (NCTBare (NCBLam itm imp ia ib)) of
        CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
    AVBareLamR itm ivis imp ia ib st -> case replaceCastStack sig [] e CSNone oc st (NCTBare (NCBLamR itm ivis imp ia ib)) of
        CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
    AVCastLam itm imp ia ib ir0 st -> case replaceCastStack sig [] e CSNone oc st (NCTCast ir0 (NCBLam itm imp ia ib)) of
        CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
    AVCastLamR itm ivis imp ia ib ir0 st -> case replaceCastStack sig [] e CSNone oc st (NCTCast ir0 (NCBLamR itm ivis imp ia ib)) of
        CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'

-- | One outer cast of a 'BoxValO' at the empty context.
castBoxVal :: foreach (sig :: Sig) (e :: Expr) (oc :: OuterCast) -> BoxValO sig [] e lam -> BoxValO sig [] (wrapOC oc e) lam
castBoxVal sig e oc bv = case bv of
    BVBare itm ia@(Is a) ib st -> case replaceCastStack sig [] e CSNone oc st (NCTBare (NCBTLam itm (Is (KTy a)) ib)) of
        CastToRep ir st' -> BVCast itm ia ib ir st'
    BVCast itm ia@(Is a) ib ir0 st -> case replaceCastStack sig [] e CSNone oc st (NCTCast ir0 (NCBTLam itm (Is (KTy a)) ib)) of
        CastToRep ir st' -> BVCast itm ia ib ir st'

-- | One outer cast of a 'CoArrValO' at the empty context.
castCoArrVal :: foreach (sig :: Sig) (e :: Expr) (oc :: OuterCast) -> CoArrValO sig [] e lam -> CoArrValO sig [] (wrapOC oc e) lam
castCoArrVal sig e oc cv = case cv of
    CAVBare it1 it2 ib st -> case replaceCastStack sig [] e CSNone oc st (NCTBare (NCBCoLam it1 it2 ib)) of
        CastToRep ir st' -> CAVCast it1 it2 ib ir st'
    CAVCast it1 it2 ib ir0 st -> case replaceCastStack sig [] e CSNone oc st (NCTCast ir0 (NCBCoLam it1 it2 ib)) of
        CastToRep ir st' -> CAVCast it1 it2 ib ir st'

-- | One outer cast of a 'CoArrRValO' at the empty context.
castCoArrRVal :: foreach (sig :: Sig) (e :: Expr) (oc :: OuterCast) -> CoArrRValO sig [] e lam -> CoArrRValO sig [] (wrapOC oc e) lam
castCoArrRVal sig e oc cv = case cv of
    CARBare it1 it2 ib st -> case replaceCastStack sig [] e CSNone oc st (NCTBare (NCBCoLamR it1 it2 ib)) of
        CastToRep ir st' -> CARCast it1 it2 ib ir st'
    CARCast it1 it2 ib ir0 st -> case replaceCastStack sig [] e CSNone oc st (NCTCast ir0 (NCBCoLamR it1 it2 ib)) of
        CastToRep ir st' -> CARCast it1 it2 ib ir st'

-- | One outer cast of a 'ConValO': a new cast layer.
castConVal :: foreach (e :: Expr) (oc :: OuterCast) -> ConValO sig d g e j ts ord xs kos es -> ConValO sig d g (wrapOC oc e) j ts ord xs kos es
castConVal e (OCNom co) cv = CVNom e co cv NCSRefl
castConVal e (OCRep rco) cv = CVRep e rco cv NCSRefl

-- | The relation at 'SKMatch'.
type RelMatch :: Sig -> Expr -> RTerm -> Type
data RelMatch sig e r where
    RelMatch :: Is m -> SrcVal sig e (EMatch m) -> RStepsTo r (RCon Zero (matchFlagTag m) [] []) -> RelMatch sig e r

-- | The relation at 'SKMult'. It does not relate the factors of 'EMultMul'.
type RelMult :: Sig -> Expr -> RTerm -> Type
data RelMult sig e r where
    RelMultOne :: SrcVal sig e EMultOne -> RStepsTo r (RCon Zero (Succ (Succ Zero)) [] []) -> RelMult sig e r
    RelMultMany :: SrcVal sig e EMultMany -> RStepsTo r (RCon Zero (Succ (Succ (Succ Zero))) [] []) -> RelMult sig e r
    RelMultMul ::
        Is p ->
        Is q ->
        SrcVal sig e (EMultMul p q) ->
        RStepsTo r (RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [rp, rq]) ->
        RelMult sig e r

-- | The relation at 'SKPrim'.
type RelPrim :: Sig -> PrimTy -> Expr -> RTerm -> Type
data RelPrim sig p e r where
    RelPrim :: Is l -> litType l :~: p -> SrcVal sig e (ELit l) -> RStepsTo r (RLit l) -> RelPrim sig p e r

-- | The relation at 'SKArr', with a field on the bare source abstraction.
type RelArr :: Sig -> (Expr -> RTerm -> Type) -> (Expr -> RTerm -> Type) -> Expr -> RTerm -> Type
data RelArr sig pa pb e r where
    RelArr ::
        ArrValO sig [] e lam ->
        RStepsTo r (RLam rb) ->
        ( forall (u :: Expr) (ru :: RTerm) (res :: Ty).
          Is u ->
          Is ru ->
          HasType sig [] (EApp lam u) res ->
          pa u ru ->
          pb (EApp lam u) (substRTerm Zero ru rb)
        ) ->
        RelArr sig pa pb e r

-- | The relation at 'SKBox'. The runtime argument is 'RAbsurd'.
type RelBox :: Sig -> (Expr -> RTerm -> Type) -> Expr -> RTerm -> Type
data RelBox sig pb e r where
    RelBox ::
        BoxValO sig [] e lam ->
        RStepsTo r (RBox rb) ->
        ( forall (t :: Ty) (res :: Ty).
          Is t ->
          HasType sig [] (ETApp lam t) res ->
          pb (ETApp lam t) (substRTerm Zero RAbsurd rb)
        ) ->
        RelBox sig pb e r

-- | The relation at 'SKCoArr'. The runtime argument is 'RAbsurd'.
type RelCoArr :: Sig -> (Expr -> RTerm -> Type) -> Expr -> RTerm -> Type
data RelCoArr sig pb e r where
    RelCoArr ::
        CoArrValO sig [] e lam ->
        RStepsTo r (RCoLam rb) ->
        ( forall (co :: Co) (res :: Ty).
          Is co ->
          HasType sig [] (ECoApp lam co) res ->
          pb (ECoApp lam co) (substRTerm Zero RAbsurd rb)
        ) ->
        RelCoArr sig pb e r

-- | The relation at 'SKCoArrR'. The runtime argument is 'RAbsurd'.
type RelCoArrR :: Sig -> (Expr -> RTerm -> Type) -> Expr -> RTerm -> Type
data RelCoArrR sig pb e r where
    RelCoArrR ::
        CoArrRValO sig [] e lam ->
        RStepsTo r (RCoLam rb) ->
        ( forall (rco :: RCo) (res :: Ty).
          Is rco ->
          HasType sig [] (ECoAppR lam rco) res ->
          pb (ECoAppR lam rco) (substRTerm Zero RAbsurd rb)
        ) ->
        RelCoArrR sig pb e r

-- | The relation of the base parameter @n@ of a datatype, as 'AtO'.
type family AtE (sig :: Sig) (env :: List (Expr -> RTerm -> Type)) (n :: Nat) :: Expr -> RTerm -> Type where
    AtE _ (p : _) Zero = p
    AtE sig (_ : ps) (Succ n) = AtE sig ps n
    AtE sig [] _ = RelMatch sig

-- | Strictly positive binary interpretation of one 'PosCode' field, as 'InterpPosO'.
type InterpPosE :: Sig -> List (Expr -> RTerm -> Type) -> (Expr -> RTerm -> Type) -> PosCode -> Expr -> RTerm -> Type
data InterpPosE sig env self code e r where
    IPBaseE :: Is n -> AtE sig env n e r -> InterpPosE sig env self (PCBase n) e r
    IPSelfE :: self e r -> InterpPosE sig env self PCSelf e r
    IPArrE :: RelArr sig (AtE sig env n) (InterpPosE sig env self cod) e r -> InterpPosE sig env self (PCArr n cod) e r
    IPBoxE :: RelBox sig (InterpPosE sig env self cod) e r -> InterpPosE sig env self (PCBox cod) e r
    IPCoArrE :: RelCoArr sig (InterpPosE sig env self cod) e r -> InterpPosE sig env self (PCCoArr cod) e r
    IPCoArrRE :: RelCoArrR sig (InterpPosE sig env self cod) e r -> InterpPosE sig env self (PCCoArrR cod) e r

-- | Pointwise 'InterpPosE' across the source and runtime fields of a constructor.
type InterpFieldsE :: Sig -> List (Expr -> RTerm -> Type) -> (Expr -> RTerm -> Type) -> List PosCode -> List Expr -> List RTerm -> Type
data InterpFieldsE sig env self codes es rs where
    IFNilE :: InterpFieldsE sig env self [] [] []
    IFConsE ::
        InterpPosE sig env self code e r ->
        InterpFieldsE sig env self codes es rs ->
        InterpFieldsE sig env self (code : codes) (e : es) (r : rs)

-- | The binary counterpart of 'MuDataO', without a neutral constructor. See Note [The erasure relation].
type MuDataE :: Sig -> RoleTable -> Nat -> List (Expr -> RTerm -> Type) -> List (List PosCode) -> Expr -> RTerm -> Type
data MuDataE sig rt d env codes e r where
    MkMuDataE ::
        forall sig rt d env codes e r.
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rs :: List RTerm) (conCodes :: List PosCode) ->
        Lookup codes j conCodes ->
        ConValO sig d [] e j ts ord xs kos es ->
        RStepsTo r (RCon (Succ d) j ord rs) ->
        FieldsReady RLit ord rs ->
        InterpFieldsE sig env (MuDataE sig rt d env codes) conCodes es rs ->
        MuDataE sig rt d env codes e r

-- | The binary erasure relation by skeleton. See Note [The erasure relation].
type family RelE0 (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) :: Expr -> RTerm -> Type where
    RelE0 sig _ SKMatch = RelMatch sig
    RelE0 sig _ SKMult = RelMult sig
    RelE0 sig _ (SKPrim p) = RelPrim sig p
    RelE0 sig rt (SKArr a b) = RelArr sig (RelE0 sig rt a) (RelE0 sig rt b)
    RelE0 sig rt (SKBox b) = RelBox sig (RelE0 sig rt b)
    RelE0 sig rt (SKCoArr b) = RelCoArr sig (RelE0 sig rt b)
    RelE0 sig rt (SKCoArrR b) = RelCoArrR sig (RelE0 sig rt b)
    RelE0 sig rt (SKCon d args) =
        MuDataE sig rt d (RelE0List sig rt (instOpenSkels args (declBases sig rt d))) (declCodes sig rt d)

-- | Map 'RelE0' over a list of skeletons.
type family RelE0List (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) :: List (Expr -> RTerm -> Type) where
    RelE0List _ _ [] = []
    RelE0List sig rt (s : ss) = RelE0 sig rt s : RelE0List sig rt ss

-- | Covariant functoriality of 'RelArr' in its codomain.
mapRelArr :: (forall (x :: Expr) (y :: RTerm). pb1 x y -> pb2 x y) -> RelArr sig pa pb1 e r -> RelArr sig pa pb2 e r
mapRelArr f (RelArr av rst fn) = RelArr av rst (\iu iru d pu -> f (fn iu iru d pu))

-- | Covariant functoriality of 'RelBox'.
mapRelBox :: (forall (x :: Expr) (y :: RTerm). pb1 x y -> pb2 x y) -> RelBox sig pb1 e r -> RelBox sig pb2 e r
mapRelBox f (RelBox bv rst fn) = RelBox bv rst (\it d -> f (fn it d))

-- | Covariant functoriality of 'RelCoArr'.
mapRelCoArr :: (forall (x :: Expr) (y :: RTerm). pb1 x y -> pb2 x y) -> RelCoArr sig pb1 e r -> RelCoArr sig pb2 e r
mapRelCoArr f (RelCoArr cv rst fn) = RelCoArr cv rst (\ic d -> f (fn ic d))

-- | Covariant functoriality of 'RelCoArrR'.
mapRelCoArrR :: (forall (x :: Expr) (y :: RTerm). pb1 x y -> pb2 x y) -> RelCoArrR sig pb1 e r -> RelCoArrR sig pb2 e r
mapRelCoArrR f (RelCoArrR cv rst fn) = RelCoArrR cv rst (\ic d -> f (fn ic d))

-- | Equality of two binary predicates.
type PredEqE :: (Expr -> RTerm -> Type) -> (Expr -> RTerm -> Type) -> Type
data PredEqE p q where
    PredReflE :: PredEqE p p

-- | Looking up @s@ at index @n@ in @ss@ identifies @AtE sig (RelE0List sig rt ss) n@ with @RelE0 sig rt s@.
atRelE0List ::
    forall sig rt ss n s.
    Lookup ss n s ->
    PredEqE (AtE sig (RelE0List sig rt ss) n) (RelE0 sig rt s)
atRelE0List LHere = PredReflE
atRelE0List (LThere l) = atRelE0List @sig @rt l

-- | Convert 'RelE0' at @evalPosCode@ into 'InterpPosE' (structural on 'DeclBoundPosCode'), as 'toInterpPos'.
toInterpPosE ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List SkelTy) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    RelE0 sig rt (evalPosCode (instOpenSkels args (declBases sig rt d)) (SKCon d args) code) e r ->
    InterpPosE sig (RelE0List sig rt (instOpenSkels args (declBases sig rt d))) (RelE0 sig rt (SKCon d args)) code e r
toInterpPosE sig rt d args (DBPCBase l) rel =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRelE0List @sig @rt (lookupInstOpenSkels args l) of
                PredReflE -> IPBaseE (Is n) rel
toInterpPosE _ _ _ _ DBPCSelf rel = IPSelfE rel
toInterpPosE sig rt d args (DBPCArr l dcod) rel =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRelE0List @sig @rt (lookupInstOpenSkels args l) of
                PredReflE -> IPArrE (mapRelArr (toInterpPosE sig rt d args dcod) rel)
toInterpPosE sig rt d args (DBPCBox dcod) rel = IPBoxE (mapRelBox (toInterpPosE sig rt d args dcod) rel)
toInterpPosE sig rt d args (DBPCCoArr dcod) rel = IPCoArrE (mapRelCoArr (toInterpPosE sig rt d args dcod) rel)
toInterpPosE sig rt d args (DBPCCoArrR dcod) rel = IPCoArrRE (mapRelCoArrR (toInterpPosE sig rt d args dcod) rel)

-- | Convert 'InterpPosE' back into 'RelE0' at @evalPosCode@ (structural on 'DeclBoundPosCode'), as 'fromInterpPos'.
fromInterpPosE ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List SkelTy) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    InterpPosE sig (RelE0List sig rt (instOpenSkels args (declBases sig rt d))) (RelE0 sig rt (SKCon d args)) code e r ->
    RelE0 sig rt (evalPosCode (instOpenSkels args (declBases sig rt d)) (SKCon d args) code) e r
fromInterpPosE sig rt d args (DBPCBase l) (IPBaseE _ rel) =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRelE0List @sig @rt (lookupInstOpenSkels args l) of
                PredReflE -> rel
fromInterpPosE _ _ _ _ DBPCSelf (IPSelfE rel) = rel
fromInterpPosE sig rt d args (DBPCArr l dcod) (IPArrE rel) =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRelE0List @sig @rt (lookupInstOpenSkels args l) of
                PredReflE -> mapRelArr (fromInterpPosE sig rt d args dcod) rel
fromInterpPosE sig rt d args (DBPCBox dcod) (IPBoxE rel) = mapRelBox (fromInterpPosE sig rt d args dcod) rel
fromInterpPosE sig rt d args (DBPCCoArr dcod) (IPCoArrE rel) = mapRelCoArr (fromInterpPosE sig rt d args dcod) rel
fromInterpPosE sig rt d args (DBPCCoArrR dcod) (IPCoArrRE rel) = mapRelCoArrR (fromInterpPosE sig rt d args dcod) rel

-- | One outer cast on the source side. The runtime term does not change. See Note [The erasure relation].
relCast ::
    foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) (e :: Expr) (oc :: OuterCast) ->
    RelE0 sig rt s e r ->
    RelE0 sig rt s (wrapOC oc e) r
relCast sig _ SKMatch e oc (RelMatch im sv rst) = RelMatch im (castSrcVal sig e oc (NCBMatch im) sv) rst
relCast sig _ SKMult e oc rel = case rel of
    RelMultOne sv rst -> RelMultOne (castSrcVal sig e oc NCBMultOne sv) rst
    RelMultMany sv rst -> RelMultMany (castSrcVal sig e oc NCBMultMany sv) rst
    RelMultMul ip iq sv rst -> RelMultMul ip iq (castSrcVal sig e oc (NCBMultMul ip iq) sv) rst
relCast sig _ (SKPrim _) e oc (RelPrim il eq sv rst) = RelPrim il eq (castSrcVal sig e oc (NCBLit il) sv) rst
relCast sig _ (SKArr _ _) e oc (RelArr av rst fn) = RelArr (castArrVal sig e oc av) rst fn
relCast sig _ (SKBox _) e oc (RelBox bv rst fn) = RelBox (castBoxVal sig e oc bv) rst fn
relCast sig _ (SKCoArr _) e oc (RelCoArr cv rst fn) = RelCoArr (castCoArrVal sig e oc cv) rst fn
relCast sig _ (SKCoArrR _) e oc (RelCoArrR cv rst fn) = RelCoArrR (castCoArrRVal sig e oc cv) rst fn
relCast _ _ (SKCon _ _) e oc (MkMuDataE j ts ord xs kos es rs codes lcode cv rst rdy ifs) =
    MkMuDataE j ts ord xs kos es rs codes lcode (castConVal e oc cv) rst rdy ifs

-- | Backward expansion on the source side along a non-cast trace.
relExpandS ::
    foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) ->
    NonCastSteps sig [] e1 e2 ->
    RelE0 sig rt s e2 r ->
    RelE0 sig rt s e1 r
relExpandS _ _ SKMatch s (RelMatch im sv rst) = RelMatch im (expandSrcVal (ncsToSteps s) sv) rst
relExpandS _ _ SKMult s rel = case rel of
    RelMultOne sv rst -> RelMultOne (expandSrcVal (ncsToSteps s) sv) rst
    RelMultMany sv rst -> RelMultMany (expandSrcVal (ncsToSteps s) sv) rst
    RelMultMul ip iq sv rst -> RelMultMul ip iq (expandSrcVal (ncsToSteps s) sv) rst
relExpandS _ _ (SKPrim _) s (RelPrim il eq sv rst) = RelPrim il eq (expandSrcVal (ncsToSteps s) sv) rst
relExpandS _ _ (SKArr _ _) s (RelArr av rst fn) = RelArr (expandArrVal (ncsToSteps s) av) rst fn
relExpandS _ _ (SKBox _) s (RelBox bv rst fn) =
    RelBox
        ( case bv of
            BVBare itm ia ib st -> BVBare itm ia ib (stepsTrans (ncsToSteps s) st)
            BVCast itm ia ib ir0 st -> BVCast itm ia ib ir0 (stepsTrans (ncsToSteps s) st)
        )
        rst
        fn
relExpandS _ _ (SKCoArr _) s (RelCoArr cv rst fn) =
    RelCoArr
        ( case cv of
            CAVBare it1 it2 ib st -> CAVBare it1 it2 ib (stepsTrans (ncsToSteps s) st)
            CAVCast it1 it2 ib ir0 st -> CAVCast it1 it2 ib ir0 (stepsTrans (ncsToSteps s) st)
        )
        rst
        fn
relExpandS _ _ (SKCoArrR _) s (RelCoArrR cv rst fn) =
    RelCoArrR
        ( case cv of
            CARBare it1 it2 ib st -> CARBare it1 it2 ib (stepsTrans (ncsToSteps s) st)
            CARCast it1 it2 ib ir0 st -> CARCast it1 it2 ib ir0 (stepsTrans (ncsToSteps s) st)
        )
        rst
        fn
relExpandS _ _ (SKCon _ _) s (MkMuDataE j ts ord xs kos es rs codes lcode cv rst rdy ifs) =
    MkMuDataE j ts ord xs kos es rs codes lcode (expandConVal s cv) rst rdy ifs

-- | Backward expansion on the runtime side.
relExpandR ::
    foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) ->
    RStepsTo r1 r2 ->
    RelE0 sig rt s e r2 ->
    RelE0 sig rt s e r1
relExpandR _ _ SKMatch s (RelMatch im sv rst) = RelMatch im sv (starTrans s rst)
relExpandR _ _ SKMult s rel = case rel of
    RelMultOne sv rst -> RelMultOne sv (starTrans s rst)
    RelMultMany sv rst -> RelMultMany sv (starTrans s rst)
    RelMultMul ip iq sv rst -> RelMultMul ip iq sv (starTrans s rst)
relExpandR _ _ (SKPrim _) s (RelPrim il eq sv rst) = RelPrim il eq sv (starTrans s rst)
relExpandR _ _ (SKArr _ _) s (RelArr av rst fn) = RelArr av (starTrans s rst) fn
relExpandR _ _ (SKBox _) s (RelBox bv rst fn) = RelBox bv (starTrans s rst) fn
relExpandR _ _ (SKCoArr _) s (RelCoArr cv rst fn) = RelCoArr cv (starTrans s rst) fn
relExpandR _ _ (SKCoArrR _) s (RelCoArrR cv rst fn) = RelCoArrR cv (starTrans s rst) fn
relExpandR _ _ (SKCon _ _) s (MkMuDataE j ts ord xs kos es rs codes lcode cv rst rdy ifs) =
    MkMuDataE j ts ord xs kos es rs codes lcode cv (starTrans s rst) rdy ifs

{- Note [The erasure relation at Level 1]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'RelE1' relates a closed logical term at Level 1 to a runtime term. It is
'DHCore.Dep.Logical.NbE.Red1' with a runtime side, as 'RelE0' is 'Red0'
with a runtime side. It is indexed by the closed type, not by a skeleton,
because a Level 1 type can quantify over a type ('TAll' at 'KType'), and
a skeleton does not show that.

  * 'RE1Base' holds a Level 0 runtime type and the Level 0 relation at
    its skeleton.
  * The other constructors relate a bare source abstraction to a runtime
    abstraction, after 'eraseTerm': a type abstraction erases to 'RBox',
    a term abstraction to 'RLam', and a coercion abstraction to 'RCoLam'.
    The field relates each application to the runtime body under the
    runtime argument: 'RAbsurd' for a type or a coercion ('RSUnbox',
    'RSCoBeta'), and the related runtime argument for a term ('RSBeta').
    This is the form of 'RelBox', 'RelArr' and 'RelCoArr' at Level 0.

'RelE1' occurs only in the results of its fields. 'RelE0' occurs in the
argument of the 'RE1Arr' and 'RE1Pi' fields, but 'RelE0' does not mention
'RelE1'. This is the layering of 'Red1' over 'Red0'.

'relE1ToRelE0' is the projection at a Level 0 runtime type. It copies
'DHCore.Dep.Logical.NbE.red1ToRed0' and keeps the runtime side of each
field. A variable that a Level 1 'ELet' binds can occur at Level 0, so
the fundamental lemma needs the projection at 'LTyVar'.
-}

-- | The binary relation at Level 1. See Note [The erasure relation at Level 1].
type RelE1 :: Sig -> RoleTable -> Ty -> Expr -> RTerm -> Type
data RelE1 sig rt t e r where
    RE1Base ::
        LogicalRuntimeType sig [] L0 t ->
        RelE0 sig rt (skel0 sig rt t) e r ->
        RelE1 sig rt t e r
    RE1AllType ::
        Is tm ->
        Is body ->
        StepsTo sig [] e (ETLam tm KType body) ->
        RStepsTo r (RBox rb) ->
        ( forall (u :: Ty) (res :: Ty).
          Is u ->
          LogicalKind sig [] L0 u KType ->
          HasType sig [] (ETApp (ETLam tm KType body) u) res ->
          RelE1 sig rt (instTy b u) (ETApp (ETLam tm KType body) u) (substRTerm Zero RAbsurd rb)
        ) ->
        RelE1 sig rt (TAll tm mf KType b) e r
    RE1AllIdx ::
        Is tm ->
        Is body ->
        StepsTo sig [] e (ETLam tm (KTy a) body) ->
        RStepsTo r (RBox rb) ->
        ( forall (t :: Ty) (res :: Ty).
          Is t ->
          HasKind sig [] t (KTy a) ->
          HasType sig [] (ETApp (ETLam tm (KTy a) body) t) res ->
          RelE1 sig rt (instTy b t) (ETApp (ETLam tm (KTy a) body) t) (substRTerm Zero RAbsurd rb)
        ) ->
        RelE1 sig rt (TAll tm mf (KTy a) b) e r
    RE1Arr ::
        Is lam ->
        BareArrValO sig [] e lam ->
        RStepsTo r (RLam rb) ->
        ( forall (u :: Expr) (ru :: RTerm) (res :: Ty).
          Is u ->
          Is ru ->
          HasType sig [] (EApp lam u) res ->
          RelE0 sig rt (skel0 sig rt a) u ru ->
          RelE1 sig rt b (EApp lam u) (substRTerm Zero ru rb)
        ) ->
        RelE1 sig rt (TArr tm mf mp a b) e r
    RE1Pi ::
        Is tm ->
        Is body ->
        StepsTo sig [] e (ELamR tm vis mp a body) ->
        RStepsTo r (RLam rb) ->
        ( forall (u :: Expr) (ru :: RTerm) (res :: Ty).
          Is u ->
          Is ru ->
          HasType sig [] (EApp (ELamR tm vis mp a body) u) res ->
          RelE0 sig rt (skel0 sig rt a) u ru ->
          RelE1 sig rt (instTm b u) (EApp (ELamR tm vis mp a body) u) (substRTerm Zero ru rb)
        ) ->
        RelE1 sig rt (TPi tm vis mp a b) e r
    RE1CoArr ::
        Is body ->
        StepsTo sig [] e (ECoLam t1 t2 body) ->
        RStepsTo r (RCoLam rb) ->
        ( forall (co :: Co) (res :: Ty).
          Is co ->
          CoHas sig [] co t1 t2 ->
          HasType sig [] (ECoApp (ECoLam t1 t2 body) co) res ->
          RelE1 sig rt (instCo b co) (ECoApp (ECoLam t1 t2 body) co) (substRTerm Zero RAbsurd rb)
        ) ->
        RelE1 sig rt (TCoArr t1 t2 b) e r
    RE1CoArrR ::
        Is body ->
        StepsTo sig [] e (ECoLamR t1 t2 body) ->
        RStepsTo r (RCoLam rb) ->
        ( forall (rco :: RCo) (res :: Ty).
          Is rco ->
          RCoHas sig [] rco t1 t2 ->
          HasType sig [] (ECoAppR (ECoLamR t1 t2 body) rco) res ->
          RelE1 sig rt (instRCo b rco) (ECoAppR (ECoLamR t1 t2 body) rco) (substRTerm Zero RAbsurd rb)
        ) ->
        RelE1 sig rt (TCoArrR t1 t2 b) e r

-- | Backward expansion of a 'BareArrValO'.
expandBareArrVal :: StepsTo sig [] e1 e2 -> BareArrValO sig [] e2 lam -> BareArrValO sig [] e1 lam
expandBareArrVal s (BAVLam itm imp ia ib st) = BAVLam itm imp ia ib (stepsTrans s st)
expandBareArrVal s (BAVLamR itm ivis imp ia ib st) = BAVLamR itm ivis imp ia ib (stepsTrans s st)

-- | Backward expansion of 'RelE1' on the source side.
relE1ExpandS ::
    foreach (sig :: Sig) (rt :: RoleTable) (t :: Ty) ->
    NonCastSteps sig [] e1 e2 ->
    RelE1 sig rt t e2 r ->
    RelE1 sig rt t e1 r
relE1ExpandS sig rt t s (RE1Base lrt rel) = RE1Base lrt (relExpandS sig rt (skel0 sig rt t) s rel)
relE1ExpandS _ _ _ s (RE1AllType itm ib st rst fn) = RE1AllType itm ib (stepsTrans (ncsToSteps s) st) rst fn
relE1ExpandS _ _ _ s (RE1AllIdx itm ib st rst fn) = RE1AllIdx itm ib (stepsTrans (ncsToSteps s) st) rst fn
relE1ExpandS _ _ _ s (RE1Arr il bav rst fn) = RE1Arr il (expandBareArrVal (ncsToSteps s) bav) rst fn
relE1ExpandS _ _ _ s (RE1Pi itm ib st rst fn) = RE1Pi itm ib (stepsTrans (ncsToSteps s) st) rst fn
relE1ExpandS _ _ _ s (RE1CoArr ib st rst fn) = RE1CoArr ib (stepsTrans (ncsToSteps s) st) rst fn
relE1ExpandS _ _ _ s (RE1CoArrR ib st rst fn) = RE1CoArrR ib (stepsTrans (ncsToSteps s) st) rst fn

-- | Backward expansion of 'RelE1' on the runtime side.
relE1ExpandR ::
    foreach (sig :: Sig) (rt :: RoleTable) (t :: Ty) ->
    RStepsTo r1 r2 ->
    RelE1 sig rt t e r2 ->
    RelE1 sig rt t e r1
relE1ExpandR sig rt t s (RE1Base lrt rel) = RE1Base lrt (relExpandR sig rt (skel0 sig rt t) s rel)
relE1ExpandR _ _ _ s (RE1AllType itm ib st rst fn) = RE1AllType itm ib st (starTrans s rst) fn
relE1ExpandR _ _ _ s (RE1AllIdx itm ib st rst fn) = RE1AllIdx itm ib st (starTrans s rst) fn
relE1ExpandR _ _ _ s (RE1Arr il bav rst fn) = RE1Arr il bav (starTrans s rst) fn
relE1ExpandR _ _ _ s (RE1Pi itm ib st rst fn) = RE1Pi itm ib st (starTrans s rst) fn
relE1ExpandR _ _ _ s (RE1CoArr ib st rst fn) = RE1CoArr ib st (starTrans s rst) fn
relE1ExpandR _ _ _ s (RE1CoArrR ib st rst fn) = RE1CoArrR ib st (starTrans s rst) fn

{- | Project 'RelE1' at a Level 0 runtime type to 'RelE0' (structural on the
type). See Note [The erasure relation at Level 1].
-}
relE1ToRelE0 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (t :: Ty) (s :: SkelTy) (e :: Expr) ->
    s :~: skel0 sig rt t ->
    LogicalRuntimeType sig [] L0 t ->
    RelE1 sig rt t e r ->
    RelE0 sig rt s e r
relE1ToRelE0 _ _ _ _ _ _ Refl _ (RE1Base _ rel) = rel
relE1ToRelE0 _ _ _ _ _ _ _ lrt (RE1AllType _ _ _ _ _) = case lrt of
    LLiftedResult k -> case k of
        LKAllIdx _ wk _ -> case wk of {}
        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
relE1ToRelE0 sig rt rsig (TAll _ _ (KTy a) b) _ _ eq lrt (RE1AllIdx (Is tm) (Is body) st rst fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKAllIdx _ _ kb -> case eq of
                Refl ->
                    RelBox
                        (BVBare (Is tm) (Is a) (Is body) st)
                        rst
                        ( \(Is u) dTApp -> case dTApp of
                            TyTApp (TyTLam _ _ _) ku ->
                                let vb = logicalKindToValidU sig rt rsig b (NTVTypeIdx NTVNil) kb
                                    kbInst = case kindedCanon u ku of
                                        Refl ->
                                            logicalKindSubst
                                                sig
                                                Zero
                                                [EType (KTy a)]
                                                []
                                                (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                                (unreflect u)
                                                b
                                                (SZ (Is (EType (KTy a))) (HitType (Is u) ku))
                                                LTHIdx
                                                kb
                                    eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                        Refl -> case skelSubstIdxTy sig rt rsig u b (NTVTypeIdx NTVNil) kb of
                                            Refl -> Refl
                                 in relE1ToRelE0
                                        sig
                                        rt
                                        rsig
                                        (instTy b u)
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                        (ETApp (ETLam tm (KTy a) body) u)
                                        eqSkel
                                        (LLiftedResult kbInst)
                                        (fn (Is u) ku dTApp)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
relE1ToRelE0 sig rt rsig (TArr _ _ _ _ b) _ _ eq lrt (RE1Arr (Is lam) bav rst fn) =
    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy b) of
        Refl -> case eq of
            Refl ->
                let lrtB = case lrt of
                        LLiftedResult k -> case k of
                            LKArr _ _ _ kb -> LLiftedResult kb
                            LKArrPrim _ _ _ -> LPrimitiveResult
                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                 in RelArr
                        (bareToArrVal bav)
                        rst
                        ( \(Is u) iru dApp rel ->
                            relE1ToRelE0 sig rt rsig b (skel0 sig rt b) (EApp lam u) Refl lrtB (fn (Is u) iru dApp rel)
                        )
relE1ToRelE0 sig rt rsig (TPi _ vis mp a b) _ _ eq lrt (RE1Pi (Is tm) (Is body) st rst fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKPi _ _ _ kb -> case eq of
                Refl ->
                    RelArr
                        (AVBareLamR (Is tm) (Is vis) (Is mp) (Is a) (Is body) st)
                        rst
                        ( \(Is u) iru dApp rel ->
                            let du = appLamRArg sig [] tm vis mp a body dApp
                                vb = logicalKindToValidU sig rt rsig b (NTVRet NTVNil) kb
                                kbInst =
                                    logicalKindSubst
                                        sig
                                        Zero
                                        [ERet a]
                                        []
                                        (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                        u
                                        b
                                        (SZ (Is (ERet a)) (HitRet (Is u) du))
                                        LTHRet
                                        kb
                                eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                    Refl -> case skelSubstIndex sig rt rsig u b (NTVRet NTVNil) kb of
                                        Refl -> Refl
                             in relE1ToRelE0
                                    sig
                                    rt
                                    rsig
                                    (instTm b u)
                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                    (EApp (ELamR tm vis mp a body) u)
                                    eqSkel
                                    (LLiftedResult kbInst)
                                    (fn (Is u) iru dApp rel)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
relE1ToRelE0 sig rt rsig (TCoArr t1 t2 b) _ _ eq lrt (RE1CoArr (Is body) st rst fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKCoArr _ _ kb -> case eq of
                Refl ->
                    RelCoArr
                        (CAVBare (Is t1) (Is t2) (Is body) st)
                        rst
                        ( \(Is co) dCoApp -> case dCoApp of
                            TyCoApp (TyCoLam _ _ _ _) hco ->
                                let vb = logicalKindToValidU sig rt rsig b (NTVCoer NTVNil) kb
                                    kbInst =
                                        logicalKindSubst
                                            sig
                                            Zero
                                            [ECoer t1 t2]
                                            []
                                            (RANom co)
                                            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                            b
                                            (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) hco))
                                            LTHCoer
                                            kb
                                    eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                        Refl -> case skelSubstCo sig rt rsig co b (NTVCoer NTVNil) kb of
                                            Refl -> Refl
                                 in relE1ToRelE0
                                        sig
                                        rt
                                        rsig
                                        (instCo b co)
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                        (ECoApp (ECoLam t1 t2 body) co)
                                        eqSkel
                                        (LLiftedResult kbInst)
                                        (fn (Is co) hco dCoApp)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
relE1ToRelE0 sig rt rsig (TCoArrR t1 t2 b) _ _ eq lrt (RE1CoArrR (Is body) st rst fn) =
    case lrt of
        LLiftedResult k -> case k of
            LKCoArrR _ _ kb -> case eq of
                Refl ->
                    RelCoArrR
                        (CARBare (Is t1) (Is t2) (Is body) st)
                        rst
                        ( \(Is rco) dCoAppR -> case dCoAppR of
                            TyCoAppR (TyCoLamR _ _ _ _) hrco ->
                                let vb = logicalKindToValidU sig rt rsig b (NTVCoerR NTVNil) kb
                                    kbInst =
                                        logicalKindSubst
                                            sig
                                            Zero
                                            [ECoerR t1 t2]
                                            []
                                            (RARep rco)
                                            (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                            b
                                            (SZ (Is (ECoerR t1 t2)) (HitRep (Is rco) hrco))
                                            LTHCoerR
                                            kb
                                    eqSkel = case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb of
                                        Refl -> case skelSubstRCo sig rt rsig rco b (NTVCoerR NTVNil) kb of
                                            Refl -> Refl
                                 in relE1ToRelE0
                                        sig
                                        rt
                                        rsig
                                        (instRCo b rco)
                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy b))
                                        (ECoAppR (ECoLamR t1 t2 body) rco)
                                        eqSkel
                                        (LLiftedResult kbInst)
                                        (fn (Is rco) hrco dCoAppR)
                        )
            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl

{- Note [Erasure with proof cases]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
@ProofErased sig e r@ says that the runtime term @r@ is an erasure of the
logical term @e@. Each logical term former has one constructor, with the
runtime former that 'eraseTerm' gives. So @ProofErased sig e (eraseTerm e)@
holds for each logical term ('peErase'), and the statement for 'eraseTerm'
is a special case of the statement for 'ProofErased'.

'PECaseProof' adds Pass C1: it removes the scrutinee of an 'ECase' with
one alternative. The runtime term applies the erased alternative to no
fields, @rApplyOrd ord ra []@. This gives the markers 'RUnbox' and
'RCoApp' for the type and coercion slots of the constructor.

'ProofErased' has no context index and holds no typing. The C1 condition
is a condition on the typing of the scrutinee, and the fundamental lemma
checks it at the 'LTyCase' node of the derivation that it walks: the case
has exactly one alternative, so 'LogicalAltsOk' gives exactly one
constructor @MkCon slots@; @slots@ has no 'SField' and no 'SPrimField';
and @ord@ is @slotOrder slots@. A failed check gives no result
(C1Mismatch), before any substitution. See Note [Erasure soundness] in
"DHCore.Dep.Logical.Open.EraseSound" for the form of the theorem and the
fail-closed use in the pipeline.

A copy of the typing inside 'ProofErased' does not work. The copy would
need a context index, and at each binder the context of the copy must be
equal to the context of the derivation. The arms of 'ECaseLit' bind
@ETerm (TPrim p)@, and the term does not record @p@. So the lemma would
need @p@ of the copy to be equal to @p@ of the derivation. That needs
uniqueness of types, and the dependent typing does not have it (only the
plain kernel has 'typeUnique', in "DHCore.Check").

'PECaseProof' keeps the erasure @rp@ of the scrutinee, although the
runtime term does not use it. The fundamental lemma recurses on
@ProofErased sig p rp@ for the source side of the scrutinee, so the
recursion stays structural.

'PEFix' is a leaf. It has no sub-proof for the body of the fixed point,
and its runtime term is @RFix (eraseTerm e)@. Thus Pass C1 does not
remove a proof case inside a fixed point. A sub-proof would need shift
and substitution lemmas for 'ProofErased' through 'natFixN'. The leaf is
sound: 'fundE' gives no result for it ('FixPoint'), so the pipeline is
fail-closed for a term with a fixed point. PLAN.md (Slice 15, D1, step 3)
gives 'PEFix' a sub-proof; this module uses the leaf form.
-}

-- | The runtime term @r@ is an erasure of the logical term @e@. See Note [Erasure with proof cases].
type ProofErased :: Sig -> Expr -> RTerm -> Type
data ProofErased sig e r where
    PEVar :: ProofErased sig (EVar x) (RVar x)
    PEMatch :: ProofErased sig (EMatch m) (RCon Zero (matchFlagTag m) [] [])
    PEMultOne :: ProofErased sig EMultOne (RCon Zero (Succ (Succ Zero)) [] [])
    PEMultMany :: ProofErased sig EMultMany (RCon Zero (Succ (Succ (Succ Zero))) [] [])
    PEMultMul ::
        ProofErased sig p rp ->
        ProofErased sig q rq ->
        ProofErased sig (EMultMul p q) (RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [rp, rq])
    PELit :: ProofErased sig (ELit l) (RLit l)
    PELam :: ProofErased sig b rb -> ProofErased sig (ELam tm mp a b) (RLam rb)
    PELamR :: ProofErased sig b rb -> ProofErased sig (ELamR tm vis mp a b) (RLam rb)
    PEApp :: ProofErased sig f rf -> ProofErased sig u ru -> ProofErased sig (EApp f u) (RApp rf ru)
    PETLam :: ProofErased sig b rb -> ProofErased sig (ETLam tm k b) (RBox rb)
    PETApp :: ProofErased sig f rf -> ProofErased sig (ETApp f t) (RUnbox rf)
    PECoLam :: ProofErased sig b rb -> ProofErased sig (ECoLam t1 t2 b) (RCoLam rb)
    PECoLamR :: ProofErased sig b rb -> ProofErased sig (ECoLamR t1 t2 b) (RCoLam rb)
    PECoApp :: ProofErased sig f rf -> ProofErased sig (ECoApp f co) (RCoApp rf)
    PECoAppR :: ProofErased sig f rf -> ProofErased sig (ECoAppR f rco) (RCoApp rf)
    PECast :: ProofErased sig e r -> ProofErased sig (ECast e co) r
    PECastR :: ProofErased sig e r -> ProofErased sig (ECastR e rco) r
    PECon :: PEList sig es rs -> ProofErased sig (ECon d i ts ord xs kos es) (RCon (Succ d) i ord rs)
    PECaseMatch ::
        ProofErased sig e re ->
        ProofErased sig m rm ->
        ProofErased sig u ru ->
        ProofErased sig (ECaseMatch e t m u) (RCase re [rm, ru])
    PECaseLit ::
        ProofErased sig e re ->
        PEList sig arms rarms ->
        ProofErased sig def rdef ->
        ProofErased sig (ECaseLit e t keys arms def) (RCaseLit re keys rarms rdef)
    PECase :: ProofErased sig e re -> PEList sig alts ralts -> ProofErased sig (ECase q e t alts) (RCase re ralts)
    PECaseR :: ProofErased sig e re -> PEList sig alts ralts -> ProofErased sig (ECaseR q i e co t alts) (RCaseR re ralts)
    PELet :: ProofErased sig e re -> ProofErased sig b rb -> ProofErased sig (ELet mp a e b) (RLet re rb)
    PEAbsurd :: ProofErased sig (EAbsurd t co) RAbsurd
    PEFix :: ProofErased sig (EFix a e) (RFix (eraseTerm e))
    PECaseProof ::
        foreach (ord :: List SlotTag) ->
        ProofErased sig p rp ->
        ProofErased sig alt ra ->
        ProofErased sig (ECase q p t [alt]) (rApplyOrd ord ra [])

-- | Pointwise 'ProofErased' on a list of terms.
type PEList :: Sig -> List Expr -> List RTerm -> Type
data PEList sig es rs where
    PENil :: PEList sig [] []
    PECons :: ProofErased sig e r -> PEList sig es rs -> PEList sig (e : es) (r : rs)

-- | 'eraseTerm' is an erasure of each logical term. See Note [Erasure with proof cases].
peErase :: LogicalHasType sig g lvl e a -> ProofErased sig e (eraseTerm e)
peErase (LTyVar _ _) = PEVar
peErase (LTyVarR _ _) = PEVar
peErase (LTyVarTR _ _) = PEVar
peErase LTyMatch = PEMatch
peErase LTyMultOne = PEMultOne
peErase LTyMultMany = PEMultMany
peErase (LTyMultMul dp dq) = PEMultMul (peErase dp) (peErase dq)
peErase LTyLit = PELit
peErase (LTyLam _ _ de _) = PELam (peErase de)
peErase (LTyLamR _ _ _ de) = PELamR (peErase de)
peErase (LTyApp df de) = PEApp (peErase df) (peErase de)
peErase (LTyAppR df de) = PEApp (peErase df) (peErase de)
peErase (LTyTLamIdx _ _ de) = PETLam (peErase de)
peErase (LTyTAppIdx de _) = PETApp (peErase de)
peErase (LTyTLamType _ de) = PETLam (peErase de)
peErase (LTyTAppType de _) = PETApp (peErase de)
peErase (LTyCoLam _ _ _ de) = PECoLam (peErase de)
peErase (LTyCoLamR _ _ _ de) = PECoLamR (peErase de)
peErase (LTyCoApp de _) = PECoApp (peErase de)
peErase (LTyCoAppR de _) = PECoAppR (peErase de)
peErase (LTyCastPrim de _) = PECast (peErase de)
peErase (LTyCast de _ _) = PECast (peErase de)
peErase (LTyCastRPrim de _) = PECastR (peErase de)
peErase (LTyCastR de _ _) = PECastR (peErase de)
peErase (LTyCon _ _ _ dslots) = PECon (peSlots dslots)
peErase (LTyCaseMatch de _ dm du) = PECaseMatch (peErase de) (peErase dm) (peErase du)
peErase (LTyCaseLit de _ _ dlits ddef) = PECaseLit (peErase de) (peLits dlits) (peErase ddef)
peErase (LTyCase _ de _ _ _ dalts) = PECase (peErase de) (peAlts dalts)
peErase (LTyCaseR _ de _ _ _ _ _ dalts) = PECaseR (peErase de) (peAltsR dalts)
peErase (LTyLet _ _ de db _ _) = PELet (peErase de) (peErase db)
peErase (LTyAbsurd _ _ _) = PEAbsurd
peErase (LTyFixNat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = PEFix
peErase (LTyFixNatR{}) = PEFix
peErase (LTyFixData{}) = PEFix
peErase (LTy0To1 d0) = peErase d0

-- | 'peErase' on the runtime fields of a constructor.
peSlots :: LogicalSlotsOk sig g slots xs kos es env -> PEList sig es (eraseTerms es)
peSlots LSlotsNil = PENil
peSlots (LSlotsExIdx _ rest) = peSlots rest
peSlots (LSlotsEq _ rest) = peSlots rest
peSlots (LSlotsEqR _ rest) = peSlots rest
peSlots (LSlotsPrim de rest) = PECons (peErase de) (peSlots rest)
peSlots (LSlotsField de rest) = PECons (peErase de) (peSlots rest)

-- | 'peErase' on the arms of a literal case.
peLits :: LogicalLitBranches sig g lvl ks es t -> PEList sig es (eraseTerms es)
peLits LLBNil = PENil
peLits (LLBCons de rest) = PECons (peErase de) (peLits rest)

-- | 'peErase' on the alternatives of a case.
peAlts :: LogicalAltsOk sig g q alts cs ts r -> PEList sig alts (eraseTerms alts)
peAlts LAltsNil = PENil
peAlts (LAltsCons _ de rest) = PECons (peErase de) (peAlts rest)

-- | 'peErase' on the alternatives of a dependent case.
peAltsR :: LogicalAltsROk sig g q alts cs ts i d j r -> PEList sig alts (eraseTerms alts)
peAltsR LAltsRNil = PENil
peAltsR (LAltsRCons _ _ de rest) = PECons (peErase de) (peAltsR rest)
