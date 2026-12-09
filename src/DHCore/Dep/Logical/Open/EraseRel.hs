{-# LANGUAGE DependentTypes #-}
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

    -- * Closure
    relCast,
    relExpandS,
    relExpandR,
) where

import DHCore.Dep.EraseThm (RStepsTo, RTerm (..), substRTerm (..))
import DHCore.Dep.Logical.Open.Relation (
    ArrValO (..),
    BoxValO (..),
    CastToRep (..),
    CoArrRValO (..),
    CoArrValO (..),
    ConValO (..),
    NonConBare (..),
    NonConTarget (..),
    expandArrVal,
    expandConVal,
    replaceCastStack,
 )
import DHCore.Dep.Logical.Open.Steps (CastStack (..), OuterCast (..), ncsToSteps, stepsTrans, wrapOC (..))
import DHCore.Dep.Logical.Skeleton (PosCode (..), SkelTy (..), declBases (..), declCodes (..), instOpenSkels (..))
import DHCore.Dep.Prim (PrimTy, litType (..))
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starTrans)
import Data.Type.Equality ((:~:))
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
