{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The open reducibility relation of Slice 13b-3 (step 13b-3b): Sections 2
and 3 of "DHCore.Dep.Logical.NbE" with a context index, neutral
constructors and Kripke fields.

See Note [Slice 13b-3 design] in "DHCore.Dep.Logical.KripkeProbe" and
Note [The open relation].
-}
module DHCore.Dep.Logical.Open.Relation (
    -- * Worlds
    World (..),
    worldId,
    worldComp,
    worldOk,
    worldWk,
    worldNoTypeVar,
    worldNoCoer,
    worldTarget,
    extTarget,

    -- * Level-0 combinators
    PredEq (..),
    CastClosedO (..),
    MatchValO (..),
    RedMatchO,
    MultValO (..),
    RedMultO,
    PrimValO (..),
    RedPrimO,
    ArrValO (..),
    RedArrO (..),
    BoxValO (..),
    RedBoxO (..),
    CoArrValO (..),
    RedCoArrO (..),
    CoArrRValO (..),
    RedCoArrRO (..),
    NonConBare (..),
    NonConTarget (..),
    CastToRep (..),
    conNeverReachesNonCon,
    castStepBare,
    replaceCastStack,
    castClosedMatch,
    castClosedMult,
    castClosedPrim,
    castClosedArr,
    castClosedBox,
    castClosedCoArr,
    castClosedCoArrR,
    expandArrVal,
    mapRedArr,
    mapRedBox,
    mapRedCoArr,
    mapRedCoArrR,

    -- * Data, Level 0 and Level 1
    AtO,
    ConValO (..),
    expandConVal,
    InterpPosO (..),
    InterpFieldsO (..),
    MuDataO (..),
    Red0O,
    Red0ListO,
    BareArrValO (..),
    bareToArrVal,
    Red1O (..),
    RedAtO,
    atRed0List,
    lookupInstOpenSkels,
    lookupIdx,
    toInterpPos,
    fromInterpPos,
    red0Expand,
    red1Expand,
) where

import DHCore.Dep.Context (NoCoer)
import DHCore.Dep.Logical.Neutral (NeVal (..), expandNeVal)
import DHCore.Dep.Logical.Open.Steps
import DHCore.Dep.Logical.Skeleton (
    DeclBoundPosCode (..),
    NoTypeVarCtx,
    OpenSkel,
    PosCode (..),
    SkelTy (..),
    declBases (..),
    declCodes (..),
    evalPosCode (..),
    instOpenSkel (..),
    instOpenSkels (..),
    nthSkelInstOpen,
    skel0 (..),
 )
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind, LogicalRuntimeType, LogicalWfCtx)
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), WkOk, compWk (..), compWkExt, wkEAt (..), wkExtOk, wkOkWk (..), wkTyAt (..))
import DHCore.Dep.Prim (PrimTy, litType (..))
import DHCore.Dep.Sig
import DHCore.Dep.Step
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [The open relation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module copies Sections 2 and 3 of "DHCore.Dep.Logical.NbE". It does
not change that module. Each predicate has the kind
@List Entry -> Expr -> Type@: the context is an index. The changes from
the closed relation are these:

  * Each trace is a reduction in the context @g@ ('StepsTo' and
    'NonCastSteps' at @g@).
  * Each Level-0 combinator, 'MuDataO' and 'Red1O' has a neutral
    constructor. It takes a 'NeVal', a neutral reduct behind a stack of
    casts. See Note [Neutral reducts with cast layers] in
    "DHCore.Dep.Logical.Neutral". The cast closure of a neutral
    constructor adds one layer.
  * Each elimination field is a Kripke field. It quantifies over a
    'World' @w@ from @g@ to @g'@ and applies the weakened reduct
    @wkEAt w Zero lam@. The premises of the closed field move to @g'@.
  * 'CastClosedO' holds at one context. 'replaceCastStack' needs the
    context, because 'stepTarget' retains it.

The worlds are extensions, and a world gives three facts about its target
@g'@: 'LogicalWfCtx', 'NoTypeVarCtx' and 'NoCoer'. 'skelWk' needs
'NoTypeVarCtx'. The open progress theorem ('progressOpen') needs 'NoCoer':
a coercion variable can make a typed cast stuck. For example, with
@ECoer (TCon d1 []) (TCon d2 [])@ in the context and @d1 /= d2@, a
constructor of @d1@ cast by the variable takes no step ('SPush' needs the
datatype @d1@ on the right, and 'SCastCon' needs a cast spine), and it is
neither a value nor neutral. The proofs use a world only through
'worldId', 'worldComp', 'worldOk', 'worldWk', 'worldNoTypeVar',
'worldNoCoer' and 'worldTarget'.
-}

-- | A Kripke world: an extension from @g@ to @g'@, and the facts about @g'@. See Note [The open relation].
type World :: Sig -> Wk -> List Entry -> List Entry -> Type
data World sig w g' g where
    World :: WkExt w g' g -> LogicalWfCtx sig g' -> NoTypeVarCtx g' -> NoCoer g' -> World sig w g' g

-- | The identity world.
worldId :: LogicalWfCtx sig g -> NoTypeVarCtx g -> NoCoer g -> World sig WkId g g
worldId wf ntv nc = World ExtId wf ntv nc

-- | The composition of two worlds.
worldComp :: World sig w1 g2 g1 -> World sig w2 g1 g -> World sig (compWk w1 w2) g2 g
worldComp (World we1 wf ntv nc) (World we2 _ _ _) = World (compWkExt we1 we2) wf ntv nc

-- | A world is a 'WkOk'.
worldOk :: World sig w g' g -> WkOk w g' g
worldOk (World we _ _ _) = wkExtOk we

-- | The weakening of a world.
worldWk :: World sig w g' g -> Is w
worldWk wd = wkOkWk (worldOk wd)

-- | The target of a world has no type variable of kind 'KType'.
worldNoTypeVar :: World sig w g' g -> NoTypeVarCtx g'
worldNoTypeVar (World _ _ ntv _) = ntv

-- | The target of a world has no coercion variable.
worldNoCoer :: World sig w g' g -> NoCoer g'
worldNoCoer (World _ _ _ nc) = nc

-- | The target context of a world, as a value.
worldTarget :: foreach (g :: List Entry) -> World sig w g' g -> Is g'
worldTarget g (World we _ _ _) = extTarget g we

-- | The target context of an extension, as a value.
extTarget :: foreach (g :: List Entry) -> WkExt w g' g -> Is g'
extTarget g ExtId = Is g
extTarget g (ExtStep en we) = case extTarget g we of
    Is g1 -> Is (en : g1)

-- | Predicate-level equality witness on @(List Entry -> Expr -> Type)@.
type PredEq :: (List Entry -> Expr -> Type) -> (List Entry -> Expr -> Type) -> Type
data PredEq p q where
    PredRefl :: PredEq p p

-- | Closure of a predicate at the context @g@ under nominal and representational casts.
type CastClosedO :: Sig -> List Entry -> (List Entry -> Expr -> Type) -> Type
data CastClosedO sig g p where
    CastClosedO ::
        ( forall (e :: Expr) (co :: Co) (t1 :: Ty) (t2 :: Ty).
          Is e ->
          Is co ->
          HasType sig g e t1 ->
          CoHas sig g co t1 t2 ->
          HasType sig g (ECast e co) t2 ->
          p g e ->
          p g (ECast e co)
        ) ->
        ( forall (e :: Expr) (rco :: RCo) (t1 :: Ty) (t2 :: Ty).
          Is e ->
          Is rco ->
          HasType sig g e t1 ->
          RCoHas sig g rco t1 t2 ->
          HasType sig g (ECastR e rco) t2 ->
          p g e ->
          p g (ECastR e rco)
        ) ->
        CastClosedO sig g p

-- | Value witness for 'SKMatch' (bare 'EMatch', cast 'CRVMatch', or neutral).
type MatchValO :: Sig -> List Entry -> Expr -> Type
data MatchValO sig g e where
    MVBare :: Is m -> StepsTo sig g e (EMatch m) -> MatchValO sig g e
    MVCast :: Is m -> Is r0 -> StepsTo sig g e (ECastR (EMatch m) r0) -> MatchValO sig g e
    MVNe :: NeVal sig g e -> MatchValO sig g e

-- | Level-0 semantic predicate for 'SKMatch'.
type RedMatchO sig = MatchValO sig

-- | Value witness for 'SKMult' (bare 'EMult*', cast 'CRVMult*', or neutral).
type MultValO :: Sig -> List Entry -> Expr -> Type
data MultValO sig g e where
    MLVOneBare :: StepsTo sig g e EMultOne -> MultValO sig g e
    MLVOneCast :: Is r0 -> StepsTo sig g e (ECastR EMultOne r0) -> MultValO sig g e
    MLVManyBare :: StepsTo sig g e EMultMany -> MultValO sig g e
    MLVManyCast :: Is r0 -> StepsTo sig g e (ECastR EMultMany r0) -> MultValO sig g e
    MLVMulBare :: Is p -> Is q -> StepsTo sig g e (EMultMul p q) -> MultValO sig g e
    MLVMulCast :: Is p -> Is q -> Is r0 -> StepsTo sig g e (ECastR (EMultMul p q) r0) -> MultValO sig g e
    MLVNe :: NeVal sig g e -> MultValO sig g e

-- | Level-0 semantic predicate for 'SKMult'.
type RedMultO sig = MultValO sig

-- | Value witness for 'SKPrim' (bare 'ELit', cast 'CRVLit', or neutral).
type PrimValO :: Sig -> PrimTy -> List Entry -> Expr -> Type
data PrimValO sig p g e where
    PVBare :: Is l -> litType l :~: p -> StepsTo sig g e (ELit l) -> PrimValO sig p g e
    PVCast :: Is l -> Is r0 -> litType l :~: p -> StepsTo sig g e (ECastR (ELit l) r0) -> PrimValO sig p g e
    PVNe :: NeVal sig g e -> PrimValO sig p g e

-- | Level-0 semantic predicate for 'SKPrim'.
type RedPrimO sig p = PrimValO sig p

-- | Value witness for 'SKArr' pointing to the underlying bare lambda.
type ArrValO :: Sig -> List Entry -> Expr -> Expr -> Type
data ArrValO sig g e lam where
    AVBareLam :: Is tm -> Is mp -> Is a -> Is b -> StepsTo sig g e (ELam tm mp a b) -> ArrValO sig g e (ELam tm mp a b)
    AVBareLamR :: Is tm -> Is vis -> Is mp -> Is a -> Is b -> StepsTo sig g e (ELamR tm vis mp a b) -> ArrValO sig g e (ELamR tm vis mp a b)
    AVCastLam :: Is tm -> Is mp -> Is a -> Is b -> Is r0 -> StepsTo sig g e (ECastR (ELam tm mp a b) r0) -> ArrValO sig g e (ELam tm mp a b)
    AVCastLamR :: Is tm -> Is vis -> Is mp -> Is a -> Is b -> Is r0 -> StepsTo sig g e (ECastR (ELamR tm vis mp a b) r0) -> ArrValO sig g e (ELamR tm vis mp a b)

-- | Level-0 semantic predicate for 'SKArr', with a Kripke field. See Note [The open relation].
type RedArrO :: Sig -> (List Entry -> Expr -> Type) -> (List Entry -> Expr -> Type) -> List Entry -> Expr -> Type
data RedArrO sig pa pb g e where
    RedArrO ::
        Is lam ->
        ArrValO sig g e lam ->
        ( forall (w :: Wk) (g' :: List Entry) (u :: Expr) (res :: Ty).
          World sig w g' g ->
          Is u ->
          HasType sig g' (EApp (wkEAt w Zero lam) u) res ->
          pa g' u ->
          pb g' (EApp (wkEAt w Zero lam) u)
        ) ->
        RedArrO sig pa pb g e
    RANe :: NeVal sig g e -> RedArrO sig pa pb g e

-- | Value witness for 'SKBox' pointing to the underlying bare index-type lambda.
type BoxValO :: Sig -> List Entry -> Expr -> Expr -> Type
data BoxValO sig g e lam where
    BVBare :: Is tm -> Is a -> Is b -> StepsTo sig g e (ETLam tm (KTy a) b) -> BoxValO sig g e (ETLam tm (KTy a) b)
    BVCast :: Is tm -> Is a -> Is b -> Is r0 -> StepsTo sig g e (ECastR (ETLam tm (KTy a) b) r0) -> BoxValO sig g e (ETLam tm (KTy a) b)

-- | Level-0 semantic predicate for 'SKBox', with a Kripke field.
type RedBoxO :: Sig -> (List Entry -> Expr -> Type) -> List Entry -> Expr -> Type
data RedBoxO sig pb g e where
    RedBoxO ::
        Is lam ->
        BoxValO sig g e lam ->
        ( forall (w :: Wk) (g' :: List Entry) (t :: Ty) (res :: Ty).
          World sig w g' g ->
          Is t ->
          HasType sig g' (ETApp (wkEAt w Zero lam) t) res ->
          pb g' (ETApp (wkEAt w Zero lam) t)
        ) ->
        RedBoxO sig pb g e
    RBNe :: NeVal sig g e -> RedBoxO sig pb g e

-- | Value witness for 'SKCoArr' pointing to the underlying bare coercion lambda.
type CoArrValO :: Sig -> List Entry -> Expr -> Expr -> Type
data CoArrValO sig g e lam where
    CAVBare :: Is t1 -> Is t2 -> Is b -> StepsTo sig g e (ECoLam t1 t2 b) -> CoArrValO sig g e (ECoLam t1 t2 b)
    CAVCast :: Is t1 -> Is t2 -> Is b -> Is r0 -> StepsTo sig g e (ECastR (ECoLam t1 t2 b) r0) -> CoArrValO sig g e (ECoLam t1 t2 b)

-- | Level-0 semantic predicate for 'SKCoArr', with a Kripke field.
type RedCoArrO :: Sig -> (List Entry -> Expr -> Type) -> List Entry -> Expr -> Type
data RedCoArrO sig pb g e where
    RedCoArrO ::
        Is lam ->
        CoArrValO sig g e lam ->
        ( forall (w :: Wk) (g' :: List Entry) (co :: Co) (res :: Ty).
          World sig w g' g ->
          Is co ->
          HasType sig g' (ECoApp (wkEAt w Zero lam) co) res ->
          pb g' (ECoApp (wkEAt w Zero lam) co)
        ) ->
        RedCoArrO sig pb g e
    RCNe :: NeVal sig g e -> RedCoArrO sig pb g e

-- | Value witness for 'SKCoArrR' pointing to the underlying bare representational coercion lambda.
type CoArrRValO :: Sig -> List Entry -> Expr -> Expr -> Type
data CoArrRValO sig g e lam where
    CARBare :: Is t1 -> Is t2 -> Is b -> StepsTo sig g e (ECoLamR t1 t2 b) -> CoArrRValO sig g e (ECoLamR t1 t2 b)
    CARCast :: Is t1 -> Is t2 -> Is b -> Is r0 -> StepsTo sig g e (ECastR (ECoLamR t1 t2 b) r0) -> CoArrRValO sig g e (ECoLamR t1 t2 b)

-- | Level-0 semantic predicate for 'SKCoArrR', with a Kripke field.
type RedCoArrRO :: Sig -> (List Entry -> Expr -> Type) -> List Entry -> Expr -> Type
data RedCoArrRO sig pb g e where
    RedCoArrRO ::
        Is lam ->
        CoArrRValO sig g e lam ->
        ( forall (w :: Wk) (g' :: List Entry) (rco :: RCo) (res :: Ty).
          World sig w g' g ->
          Is rco ->
          HasType sig g' (ECoAppR (wkEAt w Zero lam) rco) res ->
          pb g' (ECoAppR (wkEAt w Zero lam) rco)
        ) ->
        RedCoArrRO sig pb g e
    RCRNe :: NeVal sig g e -> RedCoArrRO sig pb g e

-- | Non-constructor bare values whose casts downgrade to 'VCastR' without pushing.
type NonConBare :: Expr -> Type
data NonConBare v where
    NCBMatch :: Is m -> NonConBare (EMatch m)
    NCBMultOne :: NonConBare EMultOne
    NCBMultMany :: NonConBare EMultMany
    NCBMultMul :: Is p -> Is q -> NonConBare (EMultMul p q)
    NCBLit :: Is l -> NonConBare (ELit l)
    NCBLam :: Is tm -> Is mp -> Is a -> Is b -> NonConBare (ELam tm mp a b)
    NCBLamR :: Is tm -> Is vis -> Is mp -> Is a -> Is b -> NonConBare (ELamR tm vis mp a b)
    NCBTLam :: Is tm -> Is k -> Is b -> NonConBare (ETLam tm k b)
    NCBCoLam :: Is t1 -> Is t2 -> Is b -> NonConBare (ECoLam t1 t2 b)
    NCBCoLamR :: Is t1 -> Is t2 -> Is b -> NonConBare (ECoLamR t1 t2 b)

-- | A target expression that is either a bare non-constructor value or a representational cast of one.
type NonConTarget :: Expr -> Expr -> Type
data NonConTarget target v where
    NCTBare :: NonConBare v -> NonConTarget v v
    NCTCast :: Is r0 -> NonConBare v -> NonConTarget (ECastR v r0) v

-- | Result of fusing an outer cast with a trace to a non-constructor value.
type CastToRep :: Sig -> List Entry -> Expr -> Expr -> Type
data CastToRep sig g e v where
    CastToRep :: Is r' -> StepsTo sig g e (ECastR v r') -> CastToRep sig g e v

-- | A constructor expression can never step to a non-constructor value or cast of one.
conNeverReachesNonCon ::
    StepsTo sig g (ECon d j ts ord xs kos es) target ->
    NonConTarget target v ->
    a
conNeverReachesNonCon StarRefl (NCTBare ncb) = case ncb of {}
conNeverReachesNonCon (StarStep (SConField _) rest) nct = conNeverReachesNonCon rest nct

-- | Step a bare non-constructor value under an 'OuterCast' to @ECastR v r'@.
castStepBare :: foreach (oc :: OuterCast) -> NonConBare v -> CastToRep sig g (wrapOC oc v) v
castStepBare (OCNom c) (NCBMatch _) = CastToRep (Is (RCoSub c)) (stepsSingle SCastMatch)
castStepBare (OCNom c) NCBMultOne = CastToRep (Is (RCoSub c)) (stepsSingle SCastMultOne)
castStepBare (OCNom c) NCBMultMany = CastToRep (Is (RCoSub c)) (stepsSingle SCastMultMany)
castStepBare (OCNom c) (NCBMultMul _ _) = CastToRep (Is (RCoSub c)) (stepsSingle SCastMultMul)
castStepBare (OCNom c) (NCBLit _) = CastToRep (Is (RCoSub c)) (stepsSingle SCastLit)
castStepBare (OCNom c) (NCBLam _ _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVLam))
castStepBare (OCNom c) (NCBLamR _ _ _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVLamR))
castStepBare (OCNom c) (NCBTLam _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVTLam))
castStepBare (OCNom c) (NCBCoLam _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVCoLam))
castStepBare (OCNom c) (NCBCoLamR _ _ _) = CastToRep (Is (RCoSub c)) (stepsSingle (SCastLam LVCoLamR))
castStepBare (OCRep r) _ = CastToRep (Is r) StarRefl

-- | Replace any leading 'CastStack' with an 'OuterCast' on a trace to a non-constructor value.
replaceCastStack ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (cs1 :: CastStack) (oc2 :: OuterCast) ->
    StepsTo sig g (wrapCS cs1 e) target ->
    NonConTarget target v ->
    CastToRep sig g (wrapOC oc2 e) v
replaceCastStack _ _ _ CSNone oc2 StarRefl (NCTBare ncb) = castStepBare oc2 ncb
replaceCastStack _ _ _ CSNone (OCNom c2) StarRefl (NCTCast (Is r0) _) =
    CastToRep (Is (RCoTrans r0 (RCoSub c2))) (stepsSingle SCastNomR)
replaceCastStack _ _ _ CSNone (OCRep r2) StarRefl (NCTCast (Is r0) _) =
    CastToRep (Is (RCoTrans r0 r2)) (stepsSingle SCastRTrans)
replaceCastStack _ _ _ (CSNom _) _ StarRefl (NCTBare ncb) = case ncb of {}
replaceCastStack _ _ _ (CSRep _) _ StarRefl (NCTBare ncb) = case ncb of {}
replaceCastStack _ _ _ (CSRep _) oc2 StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceCastStack sig g e CSNone oc2 (StarStep s rest) nct = case castView e of
    NotCast eq -> case stepTarget sig g e s of
        Is e1 -> case oc2 of
            OCNom c2 -> case replaceCastStack sig g e1 CSNone (OCNom c2) rest nct of
                CastToRep ir st' -> CastToRep ir (StarStep (SCastCong eq s) st')
            OCRep r2 -> case replaceCastStack sig g e1 CSNone (OCRep r2) rest nct of
                CastToRep ir st' -> CastToRep ir (StarStep (SCastRCong eq s) st')
    IsNomCast e0 c0 -> case oc2 of
        OCNom c2 -> case replaceNomStep sig g e0 c0 (OCNom (CoTrans c0 c2)) s rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastTrans st')
        OCRep r2 -> case replaceNomStep sig g e0 c0 (OCRep (RCoTrans (RCoSub c0) r2)) s rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRNom st')
    IsRepCast e0 r0 -> case oc2 of
        OCNom c2 -> case replaceRepStep sig g e0 r0 (OCRep (RCoTrans r0 (RCoSub c2))) s rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastNomR st')
        OCRep r2 -> case replaceRepStep sig g e0 r0 (OCRep (RCoTrans r0 r2)) s rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRTrans st')
replaceCastStack sig g e (CSNom c0) oc2 (StarStep s rest) nct = replaceNomStep sig g e c0 oc2 s rest nct
replaceCastStack sig g e (CSRep r0) oc2 (StarStep s rest) nct = replaceRepStep sig g e r0 oc2 s rest nct

-- | Step case of 'replaceCastStack' when the source trace begins at @ECast e c0@.
replaceNomStep ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (c0 :: Co) (oc2 :: OuterCast) ->
    Step sig g (ECast e c0) e1 ->
    StepsTo sig g e1 target ->
    NonConTarget target v ->
    CastToRep sig g (wrapOC oc2 e) v
replaceNomStep sig g e c0 oc2 (SCastCong eq0 s0) rest nct = case stepTarget sig g e s0 of
    Is e' -> case oc2 of
        OCNom c2 -> case replaceCastStack sig g e' (CSNom c0) (OCNom c2) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep (SCastCong eq0 s0) st')
        OCRep r2 -> case replaceCastStack sig g e' (CSNom c0) (OCRep r2) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep (SCastRCong eq0 s0) st')
replaceNomStep sig g e c0 oc2 SCastTrans rest nct = case e of
    ECast e0 c1 -> case oc2 of
        OCNom c2 -> case replaceCastStack sig g e0 (CSNom (CoTrans c1 c0)) (OCNom (CoTrans c1 c2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastTrans st')
        OCRep r2 -> case replaceCastStack sig g e0 (CSNom (CoTrans c1 c0)) (OCRep (RCoTrans (RCoSub c1) r2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRNom st')
replaceNomStep sig g e c0 oc2 SCastNomR rest nct = case e of
    ECastR e0 r1 -> case oc2 of
        OCNom c2 -> case replaceCastStack sig g e0 (CSRep (RCoTrans r1 (RCoSub c0))) (OCRep (RCoTrans r1 (RCoSub c2))) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastNomR st')
        OCRep r2 -> case replaceCastStack sig g e0 (CSRep (RCoTrans r1 (RCoSub c0))) (OCRep (RCoTrans r1 r2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRTrans st')
replaceNomStep _ _ _ _ _ SCastMatch StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ oc2 SCastMatch StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ _ SCastMatch (StarStep sBad _) _ = valueNoStep (VCastR CRVMatch) sBad
replaceNomStep _ _ _ _ _ SCastMultOne StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ oc2 SCastMultOne StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ _ SCastMultOne (StarStep sBad _) _ = valueNoStep (VCastR CRVMultOne) sBad
replaceNomStep _ _ _ _ _ SCastMultMany StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ oc2 SCastMultMany StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ _ SCastMultMany (StarStep sBad _) _ = valueNoStep (VCastR CRVMultMany) sBad
replaceNomStep _ _ _ _ _ SCastMultMul StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ oc2 SCastMultMul StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ _ SCastMultMul (StarStep sBad _) _ = valueNoStep (VCastR CRVMultMul) sBad
replaceNomStep _ _ _ _ _ SCastSolo StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSolo StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSolo (StarStep sBad _) _ = valueNoStep (VCastR CRVSolo) sBad
replaceNomStep _ _ _ _ _ SCastSize0 StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSize0 StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSize0 (StarStep sBad _) _ = valueNoStep (VCastR CRVSize0) sBad
replaceNomStep _ _ _ _ _ SCastSizeUp StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSizeUp StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSizeUp (StarStep sBad _) _ = valueNoStep (VCastR CRVSizeUp) sBad
replaceNomStep _ _ _ _ _ SCastSizeMax StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSizeMax StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSizeMax (StarStep sBad _) _ = valueNoStep (VCastR CRVSizeMax) sBad
replaceNomStep _ _ _ _ _ SCastSizeFin StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSizeFin StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSizeFin (StarStep sBad _) _ = valueNoStep (VCastR CRVSizeFin) sBad
replaceNomStep _ _ _ _ _ SCastSizeInfty StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSizeInfty StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastSizeInfty (StarStep sBad _) _ = valueNoStep (VCastR CRVSizeInfty) sBad
replaceNomStep _ _ _ _ _ SCastDelay StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastDelay StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ SCastDelay (StarStep sBad _) _ = valueNoStep (VCastR CRVDelay) sBad
replaceNomStep _ _ _ _ _ (SCastCoerceSize _ _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ (SCastCoerceSize _ _) StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ (SCastCoerceSize eqA vv) (StarStep sBad _) _ = valueNoStep (VCastR (CRVCoerceSize eqA vv)) sBad
replaceNomStep _ _ _ _ _ SCastLit StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ oc2 SCastLit StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ _ SCastLit (StarStep sBad _) _ = valueNoStep (VCastR CRVLit) sBad
replaceNomStep _ _ _ _ _ (SCastLam _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ oc2 (SCastLam _) StarRefl (NCTCast _ ncb) = castStepBare oc2 ncb
replaceNomStep _ _ _ _ _ (SCastLam lv) (StarStep sBad _) _ = valueNoStep (VCastR (CRVLam lv)) sBad
replaceNomStep _ _ _ _ _ (SCastPack _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ (SCastPack _) StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ (SCastPack vp) (StarStep sBad _) _ = valueNoStep (VCastR (CRVPack vp)) sBad
replaceNomStep _ _ _ _ _ (SCastSubMult _ _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ (SCastSubMult _ _) StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ (SCastSubMult eqA vv) (StarStep sBad _) _ = valueNoStep (VCastR (CRVSubMult eqA vv)) sBad
replaceNomStep _ _ _ _ _ (SCastCon _ _ _) StarRefl (NCTBare ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ (SCastCon _ _ _) StarRefl (NCTCast _ ncb) = case ncb of {}
replaceNomStep _ _ _ _ _ (SCastCon ready hco eqSp) (StarStep sBad _) _ = valueNoStep (VCastR (CRVCast ready (RCSub hco) eqSp)) sBad
replaceNomStep _ _ _ _ _ (SPush _ _ _ _ _) rest nct = conNeverReachesNonCon rest nct

-- | Step case of 'replaceCastStack' when the source trace begins at @ECastR e r0@.
replaceRepStep ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (r0 :: RCo) (oc2 :: OuterCast) ->
    Step sig g (ECastR e r0) e1 ->
    StepsTo sig g e1 target ->
    NonConTarget target v ->
    CastToRep sig g (wrapOC oc2 e) v
replaceRepStep sig g e r0 oc2 (SCastRCong eq0 s0) rest nct = case stepTarget sig g e s0 of
    Is e' -> case oc2 of
        OCNom c2 -> case replaceCastStack sig g e' (CSRep r0) (OCNom c2) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep (SCastCong eq0 s0) st')
        OCRep r2 -> case replaceCastStack sig g e' (CSRep r0) (OCRep r2) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep (SCastRCong eq0 s0) st')
replaceRepStep sig g e r0 oc2 SCastRNom rest nct = case e of
    ECast e0 c1 -> case oc2 of
        OCNom c2 -> case replaceCastStack sig g e0 (CSRep (RCoTrans (RCoSub c1) r0)) (OCNom (CoTrans c1 c2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastTrans st')
        OCRep r2 -> case replaceCastStack sig g e0 (CSRep (RCoTrans (RCoSub c1) r0)) (OCRep (RCoTrans (RCoSub c1) r2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRNom st')
replaceRepStep sig g e r0 oc2 SCastRTrans rest nct = case e of
    ECastR e0 r1 -> case oc2 of
        OCNom c2 -> case replaceCastStack sig g e0 (CSRep (RCoTrans r1 r0)) (OCRep (RCoTrans r1 (RCoSub c2))) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastNomR st')
        OCRep r2 -> case replaceCastStack sig g e0 (CSRep (RCoTrans r1 r0)) (OCRep (RCoTrans r1 r2)) rest nct of
            CastToRep ir st' -> CastToRep ir (StarStep SCastRTrans st')
replaceRepStep _ _ _ _ _ (SPushRCon _ _ _) rest nct = conNeverReachesNonCon rest nct

-- | Zero-premise cast closure for 'RedMatchO'.
castClosedMatch :: foreach (sig :: Sig) (g :: List Entry) -> CastClosedO sig g (RedMatchO sig)
castClosedMatch sig g =
    CastClosedO
        ( \(Is e) (Is co) _ _ _ mv -> case mv of
            MVNe nv -> MVNe (NVNom e co nv NCSRefl)
            MVBare im st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare (NCBMatch im)) of
                CastToRep ir st' -> MVCast im ir st'
            MVCast im ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 (NCBMatch im)) of
                CastToRep ir st' -> MVCast im ir st'
        )
        ( \(Is e) (Is rco) _ _ _ mv -> case mv of
            MVNe nv -> MVNe (NVRep e rco nv NCSRefl)
            MVBare im st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare (NCBMatch im)) of
                CastToRep ir st' -> MVCast im ir st'
            MVCast im ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 (NCBMatch im)) of
                CastToRep ir st' -> MVCast im ir st'
        )

-- | Zero-premise cast closure for 'RedMultO'.
castClosedMult :: foreach (sig :: Sig) (g :: List Entry) -> CastClosedO sig g (RedMultO sig)
castClosedMult sig g =
    CastClosedO
        ( \(Is e) (Is co) _ _ _ mv -> case mv of
            MLVNe nv -> MLVNe (NVNom e co nv NCSRefl)
            MLVOneBare st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare NCBMultOne) of
                CastToRep ir st' -> MLVOneCast ir st'
            MLVOneCast ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 NCBMultOne) of
                CastToRep ir st' -> MLVOneCast ir st'
            MLVManyBare st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare NCBMultMany) of
                CastToRep ir st' -> MLVManyCast ir st'
            MLVManyCast ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 NCBMultMany) of
                CastToRep ir st' -> MLVManyCast ir st'
            MLVMulBare ip iq st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare (NCBMultMul ip iq)) of
                CastToRep ir st' -> MLVMulCast ip iq ir st'
            MLVMulCast ip iq ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 (NCBMultMul ip iq)) of
                CastToRep ir st' -> MLVMulCast ip iq ir st'
        )
        ( \(Is e) (Is rco) _ _ _ mv -> case mv of
            MLVNe nv -> MLVNe (NVRep e rco nv NCSRefl)
            MLVOneBare st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare NCBMultOne) of
                CastToRep ir st' -> MLVOneCast ir st'
            MLVOneCast ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 NCBMultOne) of
                CastToRep ir st' -> MLVOneCast ir st'
            MLVManyBare st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare NCBMultMany) of
                CastToRep ir st' -> MLVManyCast ir st'
            MLVManyCast ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 NCBMultMany) of
                CastToRep ir st' -> MLVManyCast ir st'
            MLVMulBare ip iq st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare (NCBMultMul ip iq)) of
                CastToRep ir st' -> MLVMulCast ip iq ir st'
            MLVMulCast ip iq ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 (NCBMultMul ip iq)) of
                CastToRep ir st' -> MLVMulCast ip iq ir st'
        )

-- | Zero-premise cast closure for 'RedPrimO'.
castClosedPrim :: foreach (sig :: Sig) (g :: List Entry) -> CastClosedO sig g (RedPrimO sig p)
castClosedPrim sig g =
    CastClosedO
        ( \(Is e) (Is co) _ _ _ pv -> case pv of
            PVNe nv -> PVNe (NVNom e co nv NCSRefl)
            PVBare il eq st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare (NCBLit il)) of
                CastToRep ir st' -> PVCast il ir eq st'
            PVCast il ir0 eq st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 (NCBLit il)) of
                CastToRep ir st' -> PVCast il ir eq st'
        )
        ( \(Is e) (Is rco) _ _ _ pv -> case pv of
            PVNe nv -> PVNe (NVRep e rco nv NCSRefl)
            PVBare il eq st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare (NCBLit il)) of
                CastToRep ir st' -> PVCast il ir eq st'
            PVCast il ir0 eq st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 (NCBLit il)) of
                CastToRep ir st' -> PVCast il ir eq st'
        )

-- | Zero-premise cast closure for 'RedArrO'.
castClosedArr :: foreach (sig :: Sig) (g :: List Entry) -> CastClosedO sig g (RedArrO sig pa pb)
castClosedArr sig g =
    CastClosedO
        ( \(Is e) (Is co) _ _ _ r -> case r of
            RANe nv -> RANe (NVNom e co nv NCSRefl)
            RedArrO lam av fn ->
                RedArrO
                    lam
                    ( case av of
                        AVBareLam itm imp ia ib st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare (NCBLam itm imp ia ib)) of
                            CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
                        AVBareLamR itm ivis imp ia ib st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare (NCBLamR itm ivis imp ia ib)) of
                            CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
                        AVCastLam itm imp ia ib ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 (NCBLam itm imp ia ib)) of
                            CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
                        AVCastLamR itm ivis imp ia ib ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 (NCBLamR itm ivis imp ia ib)) of
                            CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
                    )
                    fn
        )
        ( \(Is e) (Is rco) _ _ _ r -> case r of
            RANe nv -> RANe (NVRep e rco nv NCSRefl)
            RedArrO lam av fn ->
                RedArrO
                    lam
                    ( case av of
                        AVBareLam itm imp ia ib st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare (NCBLam itm imp ia ib)) of
                            CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
                        AVBareLamR itm ivis imp ia ib st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare (NCBLamR itm ivis imp ia ib)) of
                            CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
                        AVCastLam itm imp ia ib ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 (NCBLam itm imp ia ib)) of
                            CastToRep ir st' -> AVCastLam itm imp ia ib ir st'
                        AVCastLamR itm ivis imp ia ib ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 (NCBLamR itm ivis imp ia ib)) of
                            CastToRep ir st' -> AVCastLamR itm ivis imp ia ib ir st'
                    )
                    fn
        )

-- | Zero-premise cast closure for 'RedBoxO'.
castClosedBox :: foreach (sig :: Sig) (g :: List Entry) -> CastClosedO sig g (RedBoxO sig pb)
castClosedBox sig g =
    CastClosedO
        ( \(Is e) (Is co) _ _ _ r -> case r of
            RBNe nv -> RBNe (NVNom e co nv NCSRefl)
            RedBoxO lam bv fn ->
                RedBoxO
                    lam
                    ( case bv of
                        BVBare itm ia@(Is a) ib st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare (NCBTLam itm (Is (KTy a)) ib)) of
                            CastToRep ir st' -> BVCast itm ia ib ir st'
                        BVCast itm ia@(Is a) ib ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 (NCBTLam itm (Is (KTy a)) ib)) of
                            CastToRep ir st' -> BVCast itm ia ib ir st'
                    )
                    fn
        )
        ( \(Is e) (Is rco) _ _ _ r -> case r of
            RBNe nv -> RBNe (NVRep e rco nv NCSRefl)
            RedBoxO lam bv fn ->
                RedBoxO
                    lam
                    ( case bv of
                        BVBare itm ia@(Is a) ib st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare (NCBTLam itm (Is (KTy a)) ib)) of
                            CastToRep ir st' -> BVCast itm ia ib ir st'
                        BVCast itm ia@(Is a) ib ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 (NCBTLam itm (Is (KTy a)) ib)) of
                            CastToRep ir st' -> BVCast itm ia ib ir st'
                    )
                    fn
        )

-- | Zero-premise cast closure for 'RedCoArrO'.
castClosedCoArr :: foreach (sig :: Sig) (g :: List Entry) -> CastClosedO sig g (RedCoArrO sig pb)
castClosedCoArr sig g =
    CastClosedO
        ( \(Is e) (Is co) _ _ _ r -> case r of
            RCNe nv -> RCNe (NVNom e co nv NCSRefl)
            RedCoArrO lam cv fn ->
                RedCoArrO
                    lam
                    ( case cv of
                        CAVBare it1 it2 ib st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare (NCBCoLam it1 it2 ib)) of
                            CastToRep ir st' -> CAVCast it1 it2 ib ir st'
                        CAVCast it1 it2 ib ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 (NCBCoLam it1 it2 ib)) of
                            CastToRep ir st' -> CAVCast it1 it2 ib ir st'
                    )
                    fn
        )
        ( \(Is e) (Is rco) _ _ _ r -> case r of
            RCNe nv -> RCNe (NVRep e rco nv NCSRefl)
            RedCoArrO lam cv fn ->
                RedCoArrO
                    lam
                    ( case cv of
                        CAVBare it1 it2 ib st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare (NCBCoLam it1 it2 ib)) of
                            CastToRep ir st' -> CAVCast it1 it2 ib ir st'
                        CAVCast it1 it2 ib ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 (NCBCoLam it1 it2 ib)) of
                            CastToRep ir st' -> CAVCast it1 it2 ib ir st'
                    )
                    fn
        )

-- | Zero-premise cast closure for 'RedCoArrRO'.
castClosedCoArrR :: foreach (sig :: Sig) (g :: List Entry) -> CastClosedO sig g (RedCoArrRO sig pb)
castClosedCoArrR sig g =
    CastClosedO
        ( \(Is e) (Is co) _ _ _ r -> case r of
            RCRNe nv -> RCRNe (NVNom e co nv NCSRefl)
            RedCoArrRO lam cv fn ->
                RedCoArrRO
                    lam
                    ( case cv of
                        CARBare it1 it2 ib st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTBare (NCBCoLamR it1 it2 ib)) of
                            CastToRep ir st' -> CARCast it1 it2 ib ir st'
                        CARCast it1 it2 ib ir0 st -> case replaceCastStack sig g e CSNone (OCNom co) st (NCTCast ir0 (NCBCoLamR it1 it2 ib)) of
                            CastToRep ir st' -> CARCast it1 it2 ib ir st'
                    )
                    fn
        )
        ( \(Is e) (Is rco) _ _ _ r -> case r of
            RCRNe nv -> RCRNe (NVRep e rco nv NCSRefl)
            RedCoArrRO lam cv fn ->
                RedCoArrRO
                    lam
                    ( case cv of
                        CARBare it1 it2 ib st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTBare (NCBCoLamR it1 it2 ib)) of
                            CastToRep ir st' -> CARCast it1 it2 ib ir st'
                        CARCast it1 it2 ib ir0 st -> case replaceCastStack sig g e CSNone (OCRep rco) st (NCTCast ir0 (NCBCoLamR it1 it2 ib)) of
                            CastToRep ir st' -> CARCast it1 it2 ib ir st'
                    )
                    fn
        )

-- | Backward expansion of 'ArrValO'.
expandArrVal :: StepsTo sig g e1 e2 -> ArrValO sig g e2 lam -> ArrValO sig g e1 lam
expandArrVal s (AVBareLam itm imp ia ib st) = AVBareLam itm imp ia ib (stepsTrans s st)
expandArrVal s (AVBareLamR itm ivis imp ia ib st) = AVBareLamR itm ivis imp ia ib (stepsTrans s st)
expandArrVal s (AVCastLam itm imp ia ib ir0 st) = AVCastLam itm imp ia ib ir0 (stepsTrans s st)
expandArrVal s (AVCastLamR itm ivis imp ia ib ir0 st) = AVCastLamR itm ivis imp ia ib ir0 (stepsTrans s st)

-- | Covariant functoriality of 'RedArrO' in its codomain.
mapRedArr :: (forall (g0 :: List Entry) (x :: Expr). pb1 g0 x -> pb2 g0 x) -> RedArrO sig pa pb1 g e -> RedArrO sig pa pb2 g e
mapRedArr f (RedArrO lam av fn) = RedArrO lam av (\wd iu d pu -> f (fn wd iu d pu))
mapRedArr _ (RANe nv) = RANe nv

-- | Covariant functoriality of 'RedBoxO' in its codomain.
mapRedBox :: (forall (g0 :: List Entry) (x :: Expr). pb1 g0 x -> pb2 g0 x) -> RedBoxO sig pb1 g e -> RedBoxO sig pb2 g e
mapRedBox f (RedBoxO lam bv fn) = RedBoxO lam bv (\wd it d -> f (fn wd it d))
mapRedBox _ (RBNe nv) = RBNe nv

-- | Covariant functoriality of 'RedCoArrO' in its codomain.
mapRedCoArr :: (forall (g0 :: List Entry) (x :: Expr). pb1 g0 x -> pb2 g0 x) -> RedCoArrO sig pb1 g e -> RedCoArrO sig pb2 g e
mapRedCoArr f (RedCoArrO lam cv fn) = RedCoArrO lam cv (\wd ic d -> f (fn wd ic d))
mapRedCoArr _ (RCNe nv) = RCNe nv

-- | Covariant functoriality of 'RedCoArrRO' in its codomain.
mapRedCoArrR :: (forall (g0 :: List Entry) (x :: Expr). pb1 g0 x -> pb2 g0 x) -> RedCoArrRO sig pb1 g e -> RedCoArrRO sig pb2 g e
mapRedCoArrR f (RedCoArrRO lam cv fn) = RedCoArrRO lam cv (\wd ic d -> f (fn wd ic d))
mapRedCoArrR _ (RCRNe nv) = RCRNe nv

-- | Predicate lookup into a list of context-indexed semantic predicates (never mentions 'Red0O').
type family AtO (sig :: Sig) (env :: List (List Entry -> Expr -> Type)) (n :: Nat) :: List Entry -> Expr -> Type where
    AtO _ (p : _) Zero = p
    AtO sig (_ : ps) (Succ n) = AtO sig ps n
    AtO sig [] _ = RedMatchO sig

-- | Value witness for an algebraic datatype constructor (bare or behind a fused cast stack).
type ConValO :: Sig -> Nat -> List Entry -> Expr -> Nat -> List Ty -> List SlotTag -> List Ty -> List RArg -> List Expr -> Type
data ConValO sig d g e j ts ord xs kos es where
    CVBare ::
        NonCastSteps sig g e (ECon d j ts ord xs kos es) ->
        FieldsReady ELit ord es ->
        ConValO sig d g e j ts ord xs kos es
    CVNom ::
        foreach (e0 :: Expr) (c0 :: Co) ->
        ConValO sig d g e0 j ts ord xs kos es ->
        NonCastSteps sig g e (ECast e0 c0) ->
        ConValO sig d g e j ts ord xs kos es
    CVRep ::
        foreach (e0 :: Expr) (r0 :: RCo) ->
        ConValO sig d g e0 j ts ord xs kos es ->
        NonCastSteps sig g e (ECastR e0 r0) ->
        ConValO sig d g e j ts ord xs kos es

-- | Backward expansion on 'ConValO' along a non-cast trace.
expandConVal ::
    NonCastSteps sig g e1 e2 ->
    ConValO sig d g e2 j ts ord xs kos es ->
    ConValO sig d g e1 j ts ord xs kos es
expandConVal s (CVBare ncs rdy) = CVBare (ncsTrans s ncs) rdy
expandConVal s (CVNom e0 c0 cv0 ncs) = CVNom e0 c0 cv0 (ncsTrans s ncs)
expandConVal s (CVRep e0 r0 cv0 ncs) = CVRep e0 r0 cv0 (ncsTrans s ncs)

-- | Strictly positive interpretation of one 'PosCode' field.
type InterpPosO :: Sig -> List (List Entry -> Expr -> Type) -> (List Entry -> Expr -> Type) -> PosCode -> List Entry -> Expr -> Type
data InterpPosO sig env self code g e where
    IPBase :: Is n -> AtO sig env n g e -> InterpPosO sig env self (PCBase n) g e
    IPSelf :: self g e -> InterpPosO sig env self PCSelf g e
    IPArr :: RedArrO sig (AtO sig env n) (InterpPosO sig env self cod) g e -> InterpPosO sig env self (PCArr n cod) g e
    IPBox :: RedBoxO sig (InterpPosO sig env self cod) g e -> InterpPosO sig env self (PCBox cod) g e
    IPCoArr :: RedCoArrO sig (InterpPosO sig env self cod) g e -> InterpPosO sig env self (PCCoArr cod) g e
    IPCoArrR :: RedCoArrRO sig (InterpPosO sig env self cod) g e -> InterpPosO sig env self (PCCoArrR cod) g e

-- | Pointwise 'InterpPosO' across a constructor's runtime fields.
type InterpFieldsO :: Sig -> List (List Entry -> Expr -> Type) -> (List Entry -> Expr -> Type) -> List PosCode -> List Entry -> List Expr -> Type
data InterpFieldsO sig env self codes g es where
    IFNil :: InterpFieldsO sig env self [] g []
    IFCons ::
        InterpPosO sig env self code g e ->
        InterpFieldsO sig env self codes g es ->
        InterpFieldsO sig env self (code : codes) g (e : es)

-- | Strictly positive inductive semantic domain for algebraic datatype @d@, with a neutral constructor.
type MuDataO :: Sig -> RoleTable -> Nat -> List (List Entry -> Expr -> Type) -> List (List PosCode) -> List Entry -> Expr -> Type
data MuDataO sig rt d env codes g e where
    MkMuData ::
        forall sig rt d env codes g e.
        foreach (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (conCodes :: List PosCode) ->
        Lookup codes j conCodes ->
        ConValO sig d g e j ts ord xs kos es ->
        InterpFieldsO sig env (MuDataO sig rt d env codes) conCodes g es ->
        MuDataO sig rt d env codes g e
    MuNe :: NeVal sig g e -> MuDataO sig rt d env codes g e

-- | Saturated Level-0 reducibility predicate family driven by 'SkelTy'.
type family Red0O (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) :: List Entry -> Expr -> Type where
    Red0O sig _ SKMatch = RedMatchO sig
    Red0O sig _ SKMult = RedMultO sig
    Red0O sig _ (SKPrim p) = RedPrimO sig p
    Red0O sig rt (SKArr a b) = RedArrO sig (Red0O sig rt a) (Red0O sig rt b)
    Red0O sig rt (SKBox b) = RedBoxO sig (Red0O sig rt b)
    Red0O sig rt (SKCoArr b) = RedCoArrO sig (Red0O sig rt b)
    Red0O sig rt (SKCoArrR b) = RedCoArrRO sig (Red0O sig rt b)
    Red0O sig rt (SKCon d args) =
        MuDataO sig rt d (Red0ListO sig rt (instOpenSkels args (declBases sig rt d))) (declCodes sig rt d)

-- | Map 'Red0O' over a list of 'SkelTy's.
type family Red0ListO (sig :: Sig) (rt :: RoleTable) (ss :: List SkelTy) :: List (List Entry -> Expr -> Type) where
    Red0ListO _ _ [] = []
    Red0ListO sig rt (s : ss) = Red0O sig rt s : Red0ListO sig rt ss

-- | Bare lambda value witness for Level-1 non-dependent function types @TArr mf mp a b@.
type BareArrValO :: Sig -> List Entry -> Expr -> Expr -> Type
data BareArrValO sig g e lam where
    BAVLam :: Is tm -> Is mp -> Is a -> Is body -> StepsTo sig g e (ELam tm mp a body) -> BareArrValO sig g e (ELam tm mp a body)
    BAVLamR :: Is tm -> Is vis -> Is mp -> Is a -> Is body -> StepsTo sig g e (ELamR tm vis mp a body) -> BareArrValO sig g e (ELamR tm vis mp a body)

-- | Convert a 'BareArrValO' into a Level-0 'ArrValO'.
bareToArrVal :: BareArrValO sig g e lam -> ArrValO sig g e lam
bareToArrVal (BAVLam itm imp ia ib st) = AVBareLam itm imp ia ib st
bareToArrVal (BAVLamR itm ivis imp ia ib st) = AVBareLamR itm ivis imp ia ib st

{- | Strictly positive Level-1 reducibility GADT layered strictly above
'Red0O', with Kripke fields and a neutral constructor. See Note [The open
relation].
-}
type Red1O :: Sig -> RoleTable -> Ty -> List Entry -> Expr -> Type
data Red1O sig rt t g e where
    R1Base ::
        LogicalRuntimeType sig g L0 t ->
        Red0O sig rt (skel0 sig rt t) g e ->
        Red1O sig rt t g e
    R1AllType ::
        Is tm ->
        Is body ->
        StepsTo sig g e (ETLam tm KType body) ->
        ( forall (w :: Wk) (g' :: List Entry) (u :: Ty) (res :: Ty).
          World sig w g' g ->
          Is u ->
          LogicalKind sig g' L0 u KType ->
          HasType sig g' (ETApp (wkEAt w Zero (ETLam tm KType body)) u) res ->
          Red1O sig rt (instTy (wkTyAt w (Succ Zero) b) u) g' (ETApp (wkEAt w Zero (ETLam tm KType body)) u)
        ) ->
        Red1O sig rt (TAll tm mf KType b) g e
    R1AllIdx ::
        Is tm ->
        Is body ->
        StepsTo sig g e (ETLam tm (KTy a) body) ->
        ( forall (w :: Wk) (g' :: List Entry) (t :: Ty) (res :: Ty).
          World sig w g' g ->
          Is t ->
          HasKind sig g' t (KTy (wkTyAt w Zero a)) ->
          HasType sig g' (ETApp (wkEAt w Zero (ETLam tm (KTy a) body)) t) res ->
          Red1O sig rt (instTy (wkTyAt w (Succ Zero) b) t) g' (ETApp (wkEAt w Zero (ETLam tm (KTy a) body)) t)
        ) ->
        Red1O sig rt (TAll tm mf (KTy a) b) g e
    R1Arr ::
        Is lam ->
        BareArrValO sig g e lam ->
        LogicalKind sig g L0 a KType ->
        ( forall (w :: Wk) (g' :: List Entry) (u :: Expr) (res :: Ty).
          World sig w g' g ->
          Is u ->
          HasType sig g' (EApp (wkEAt w Zero lam) u) res ->
          Red0O sig rt (skel0 sig rt a) g' u ->
          Red1O sig rt (wkTyAt w Zero b) g' (EApp (wkEAt w Zero lam) u)
        ) ->
        Red1O sig rt (TArr tm mf mp a b) g e
    R1Pi ::
        Is tm ->
        Is body ->
        StepsTo sig g e (ELamR tm vis mp a body) ->
        LogicalKind sig g L0 a KType ->
        ( forall (w :: Wk) (g' :: List Entry) (u :: Expr) (res :: Ty).
          World sig w g' g ->
          Is u ->
          HasType sig g' (EApp (wkEAt w Zero (ELamR tm vis mp a body)) u) res ->
          Red0O sig rt (skel0 sig rt a) g' u ->
          Red1O sig rt (instTm (wkTyAt w (Succ Zero) b) u) g' (EApp (wkEAt w Zero (ELamR tm vis mp a body)) u)
        ) ->
        Red1O sig rt (TPi tm vis mp a b) g e
    R1CoArr ::
        Is body ->
        StepsTo sig g e (ECoLam t1 t2 body) ->
        ( forall (w :: Wk) (g' :: List Entry) (co :: Co) (res :: Ty).
          World sig w g' g ->
          Is co ->
          CoHas sig g' co (wkTyAt w Zero t1) (wkTyAt w Zero t2) ->
          HasType sig g' (ECoApp (wkEAt w Zero (ECoLam t1 t2 body)) co) res ->
          Red1O sig rt (instCo (wkTyAt w (Succ Zero) b) co) g' (ECoApp (wkEAt w Zero (ECoLam t1 t2 body)) co)
        ) ->
        Red1O sig rt (TCoArr t1 t2 b) g e
    R1CoArrR ::
        Is body ->
        StepsTo sig g e (ECoLamR t1 t2 body) ->
        ( forall (w :: Wk) (g' :: List Entry) (rco :: RCo) (res :: Ty).
          World sig w g' g ->
          Is rco ->
          RCoHas sig g' rco (wkTyAt w Zero t1) (wkTyAt w Zero t2) ->
          HasType sig g' (ECoAppR (wkEAt w Zero (ECoLamR t1 t2 body)) rco) res ->
          Red1O sig rt (instRCo (wkTyAt w (Succ Zero) b) rco) g' (ECoAppR (wkEAt w Zero (ECoLamR t1 t2 body)) rco)
        ) ->
        Red1O sig rt (TCoArrR t1 t2 b) g e
    R1Ne :: NeVal sig g e -> Red1O sig rt t g e

-- | Unified reducibility predicate indexed by 'Level'.
type family RedAtO (sig :: Sig) (rt :: RoleTable) (lvl :: Level) (t :: Ty) :: List Entry -> Expr -> Type where
    RedAtO sig rt L0 t = Red0O sig rt (skel0 sig rt t)
    RedAtO sig rt L1 t = Red1O sig rt t

-- | Looking up @s@ at index @n@ in @ss@ identifies @AtO sig (Red0ListO sig rt ss) n@ with @Red0O sig rt s@.
atRed0List ::
    forall sig rt ss n s.
    Lookup ss n s ->
    PredEq (AtO sig (Red0ListO sig rt ss) n) (Red0O sig rt s)
atRed0List LHere = PredRefl
atRed0List (LThere l) = atRed0List @sig @rt l

-- | 'instOpenSkels' preserves 'Lookup'.
lookupInstOpenSkels ::
    foreach (args :: List SkelTy) ->
    Lookup os n o ->
    Lookup (instOpenSkels args os) n (instOpenSkel args o)
lookupInstOpenSkels _ LHere = LHere
lookupInstOpenSkels args (LThere l) = LThere (lookupInstOpenSkels args l)

-- | Extract index @n@ from a 'Lookup' witness.
lookupIdx :: Lookup xs n x -> Is n
lookupIdx LHere = Is Zero
lookupIdx (LThere l) = case lookupIdx l of Is n -> Is (Succ n)

-- | Convert 'Red0O' at @evalPosCode@ into 'InterpPosO' (structural on 'DeclBoundPosCode').
toInterpPos ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List SkelTy) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    Red0O sig rt (evalPosCode (instOpenSkels args (declBases sig rt d)) (SKCon d args) code) g e ->
    InterpPosO sig (Red0ListO sig rt (instOpenSkels args (declBases sig rt d))) (Red0O sig rt (SKCon d args)) code g e
toInterpPos sig rt d args (DBPCBase l) r =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRed0List @sig @rt (lookupInstOpenSkels args l) of
                PredRefl -> IPBase (Is n) r
toInterpPos _ _ _ _ DBPCSelf r = IPSelf r
toInterpPos sig rt d args (DBPCArr l dcod) r =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRed0List @sig @rt (lookupInstOpenSkels args l) of
                PredRefl -> IPArr (mapRedArr (toInterpPos sig rt d args dcod) r)
toInterpPos sig rt d args (DBPCBox dcod) r = IPBox (mapRedBox (toInterpPos sig rt d args dcod) r)
toInterpPos sig rt d args (DBPCCoArr dcod) r = IPCoArr (mapRedCoArr (toInterpPos sig rt d args dcod) r)
toInterpPos sig rt d args (DBPCCoArrR dcod) r = IPCoArrR (mapRedCoArrR (toInterpPos sig rt d args dcod) r)

-- | Convert 'InterpPosO' back into 'Red0O' at @evalPosCode@ (structural on 'DeclBoundPosCode').
fromInterpPos ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List SkelTy) ->
    DeclBoundPosCode (declBases sig rt d) code ->
    InterpPosO sig (Red0ListO sig rt (instOpenSkels args (declBases sig rt d))) (Red0O sig rt (SKCon d args)) code g e ->
    Red0O sig rt (evalPosCode (instOpenSkels args (declBases sig rt d)) (SKCon d args) code) g e
fromInterpPos sig rt d args (DBPCBase l) (IPBase _ r) =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRed0List @sig @rt (lookupInstOpenSkels args l) of
                PredRefl -> r
fromInterpPos _ _ _ _ DBPCSelf (IPSelf r) = r
fromInterpPos sig rt d args (DBPCArr l dcod) (IPArr r) =
    case lookupIdx l of
        Is n -> case nthSkelInstOpen args (declBases sig rt d) n l of
            Refl -> case atRed0List @sig @rt (lookupInstOpenSkels args l) of
                PredRefl -> mapRedArr (fromInterpPos sig rt d args dcod) r
fromInterpPos sig rt d args (DBPCBox dcod) (IPBox r) = mapRedBox (fromInterpPos sig rt d args dcod) r
fromInterpPos sig rt d args (DBPCCoArr dcod) (IPCoArr r) = mapRedCoArr (fromInterpPos sig rt d args dcod) r
fromInterpPos sig rt d args (DBPCCoArrR dcod) (IPCoArrR r) = mapRedCoArrR (fromInterpPos sig rt d args dcod) r

-- | Backward expansion of any 'Red0O' witness along a non-cast trace (structural on 'SkelTy').
red0Expand ::
    foreach (sig :: Sig) (rt :: RoleTable) (s :: SkelTy) ->
    NonCastSteps sig g e1 e2 ->
    Red0O sig rt s g e2 ->
    Red0O sig rt s g e1
red0Expand _ _ SKMatch s (MVBare m st) = MVBare m (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMatch s (MVCast m r0 st) = MVCast m r0 (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMatch s (MVNe nv) = MVNe (expandNeVal s nv)
red0Expand _ _ SKMult s (MLVOneBare st) = MLVOneBare (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVOneCast r0 st) = MLVOneCast r0 (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVManyBare st) = MLVManyBare (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVManyCast r0 st) = MLVManyCast r0 (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVMulBare ip iq st) = MLVMulBare ip iq (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVMulCast ip iq r0 st) = MLVMulCast ip iq r0 (stepsTrans (ncsToSteps s) st)
red0Expand _ _ SKMult s (MLVNe nv) = MLVNe (expandNeVal s nv)
red0Expand _ _ (SKPrim _) s (PVBare l eq st) = PVBare l eq (stepsTrans (ncsToSteps s) st)
red0Expand _ _ (SKPrim _) s (PVCast l r0 eq st) = PVCast l r0 eq (stepsTrans (ncsToSteps s) st)
red0Expand _ _ (SKPrim _) s (PVNe nv) = PVNe (expandNeVal s nv)
red0Expand _ _ (SKArr _ _) s (RedArrO lam av fn) = RedArrO lam (expandArrVal (ncsToSteps s) av) fn
red0Expand _ _ (SKArr _ _) s (RANe nv) = RANe (expandNeVal s nv)
red0Expand _ _ (SKBox _) s (RedBoxO lam bv fn) =
    RedBoxO lam (case bv of BVBare itm ia ib st -> BVBare itm ia ib (stepsTrans (ncsToSteps s) st); BVCast itm ia ib ir0 st -> BVCast itm ia ib ir0 (stepsTrans (ncsToSteps s) st)) fn
red0Expand _ _ (SKBox _) s (RBNe nv) = RBNe (expandNeVal s nv)
red0Expand _ _ (SKCoArr _) s (RedCoArrO lam cv fn) =
    RedCoArrO lam (case cv of CAVBare it1 it2 ib st -> CAVBare it1 it2 ib (stepsTrans (ncsToSteps s) st); CAVCast it1 it2 ib ir0 st -> CAVCast it1 it2 ib ir0 (stepsTrans (ncsToSteps s) st)) fn
red0Expand _ _ (SKCoArr _) s (RCNe nv) = RCNe (expandNeVal s nv)
red0Expand _ _ (SKCoArrR _) s (RedCoArrRO lam cv fn) =
    RedCoArrRO lam (case cv of CARBare it1 it2 ib st -> CARBare it1 it2 ib (stepsTrans (ncsToSteps s) st); CARCast it1 it2 ib ir0 st -> CARCast it1 it2 ib ir0 (stepsTrans (ncsToSteps s) st)) fn
red0Expand _ _ (SKCoArrR _) s (RCRNe nv) = RCRNe (expandNeVal s nv)
red0Expand _ _ (SKCon _ _) s (MkMuData j ts ord xs kos es codes lcode cv ifields) =
    MkMuData j ts ord xs kos es codes lcode (expandConVal s cv) ifields
red0Expand _ _ (SKCon _ _) s (MuNe nv) = MuNe (expandNeVal s nv)

-- | Backward expansion of any 'Red1O' witness along a non-cast trace.
red1Expand ::
    foreach (sig :: Sig) (rt :: RoleTable) (t :: Ty) ->
    NonCastSteps sig g e1 e2 ->
    Red1O sig rt t g e2 ->
    Red1O sig rt t g e1
red1Expand sig rt t s (R1Base lrt r0) = R1Base lrt (red0Expand sig rt (skel0 sig rt t) s r0)
red1Expand _ _ _ s (R1AllType itm ibody st fn) = R1AllType itm ibody (stepsTrans (ncsToSteps s) st) fn
red1Expand _ _ _ s (R1AllIdx itm ibody st fn) = R1AllIdx itm ibody (stepsTrans (ncsToSteps s) st) fn
red1Expand _ _ _ s (R1Arr ilam bav ka fn) =
    R1Arr
        ilam
        ( case bav of
            BAVLam itm imp ia ib st -> BAVLam itm imp ia ib (stepsTrans (ncsToSteps s) st)
            BAVLamR itm ivis imp ia ib st -> BAVLamR itm ivis imp ia ib (stepsTrans (ncsToSteps s) st)
        )
        ka
        fn
red1Expand _ _ _ s (R1Pi itm ibody st ka fn) = R1Pi itm ibody (stepsTrans (ncsToSteps s) st) ka fn
red1Expand _ _ _ s (R1CoArr ibody st fn) = R1CoArr ibody (stepsTrans (ncsToSteps s) st) fn
red1Expand _ _ _ s (R1CoArrR ibody st fn) = R1CoArrR ibody (stepsTrans (ncsToSteps s) st) fn
red1Expand _ _ _ s (R1Ne nv) = R1Ne (expandNeVal s nv)
