{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Operational helpers for the open relation of Slice 13b-3: Section 1 of
"DHCore.Dep.Logical.NbE" at a general context @g@ in place of @[]@.

See Note [Slice 13b-3 design] in "DHCore.Dep.Logical.KripkeProbe".
-}
module DHCore.Dep.Logical.Open.Steps (
    -- * Traces
    ncsSingle,
    ncsToSteps,
    ncsTrans,
    liftCastNonCast,
    liftCastRNonCast,
    stepsTrans,
    stepsSingle,
    preserveSteps,
    preserveNcs,
    stepsStepFwd,

    -- * Cast stacks
    CastStack (..),
    wrapCS (..),
    OuterCast (..),
    wrapOC (..),

    -- * Congruences
    stepsAppL,
    stepsTAppL,
    stepsCoAppL,
    stepsCoAppRL,
    stepsCaseScrut,
    stepsCaseMatchScrut,
    stepsCaseLitScrut,
    CaseRScrutSteps (..),
    stepsCaseRScrut,

    -- * Constructor fields
    FieldSteps (..),
    fieldStepsToCon,
    fieldStepsTrans,
    fieldStepsErased,
    fieldStepsLazy,
    fieldStepsPrim,
    fieldStepsHere,
    fieldStepsDropCast,
    readyKpushEs,
    readyPushEsOrdR,
) where

import DHCore.Dep.Preserve (preserveOpen, stepReflect)
import DHCore.Dep.Rel (relWk, relWkStep)
import DHCore.Dep.Sig
import DHCore.Dep.Step
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldStep (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Single-step 'NonCastSteps' trace.
ncsSingle :: isCast e :~: False -> Step sig g e e' -> NonCastSteps sig g e e'
ncsSingle eq st = NCSStep eq st NCSRefl

-- | Forget the non-cast invariant to recover 'StepsTo'.
ncsToSteps :: NonCastSteps sig g a b -> StepsTo sig g a b
ncsToSteps NCSRefl = StarRefl
ncsToSteps (NCSStep _ st rest) = StarStep st (ncsToSteps rest)

-- | Concatenate two 'NonCastSteps' traces.
ncsTrans :: NonCastSteps sig g a b -> NonCastSteps sig g b c -> NonCastSteps sig g a c
ncsTrans NCSRefl q = q
ncsTrans (NCSStep eq st rest) q = NCSStep eq st (ncsTrans rest q)

-- | Lift 'NonCastSteps' into 'ECast' via 'SCastCong'.
liftCastNonCast :: foreach (co :: Co) -> NonCastSteps sig g a b -> StepsTo sig g (ECast a co) (ECast b co)
liftCastNonCast _ NCSRefl = StarRefl
liftCastNonCast co (NCSStep eq st rest) = StarStep (SCastCong eq st) (liftCastNonCast co rest)

-- | Lift 'NonCastSteps' into 'ECastR' via 'SCastRCong'.
liftCastRNonCast :: foreach (rco :: RCo) -> NonCastSteps sig g a b -> StepsTo sig g (ECastR a rco) (ECastR b rco)
liftCastRNonCast _ NCSRefl = StarRefl
liftCastRNonCast rco (NCSStep eq st rest) = StarStep (SCastRCong eq st) (liftCastRNonCast rco rest)

-- | Concatenate two multi-step reduction sequences.
stepsTrans :: StepsTo sig g a b -> StepsTo sig g b c -> StepsTo sig g a c
stepsTrans StarRefl q = q
stepsTrans (StarStep s p) q = StarStep s (stepsTrans p q)

-- | One step lifted to 'StepsTo'.
stepsSingle :: Step sig g a b -> StepsTo sig g a b
stepsSingle s = StarStep s StarRefl

-- | Multi-step preservation for closed typed expressions.
preserveSteps ::
    forall a.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) ->
    HasType sig g e a ->
    StepsTo sig g e v ->
    HasType sig g v a
preserveSteps _ _ _ _ _ de StarRefl = de
preserveSteps sig g ws e v de (StarStep st rest) =
    case stepTarget sig g e st of
        Is e1 -> preserveSteps sig g ws e1 v (preserveOpen sig g ws e de st) rest

-- | Multi-step preservation along a 'NonCastSteps' trace.
preserveNcs ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) (v :: Expr) ->
    HasType sig g e a ->
    NonCastSteps sig g e v ->
    HasType sig g v a
preserveNcs sig g ws e v de s = preserveSteps sig g ws e v de (ncsToSteps s)

-- | Deterministic forward step on a reduction to a value.
stepsStepFwd :: StepsTo sig g e v -> Value sig g v -> Step sig g e e' -> StepsTo sig g e' v
stepsStepFwd StarRefl vv st = valueNoStep vv st
stepsStepFwd (StarStep st1 rest) _ st2 = case stepUnique st1 st2 of Refl -> rest

-- | A zero- or one-layer cast wrapper around an expression.
data CastStack
    = CSNone
    | CSNom Co
    | CSRep RCo
    deriving (Eq, Show)

-- | Apply a 'CastStack' to an expression.
wrapCS :: CastStack -> Expr -> Expr
wrapCS CSNone e = e
wrapCS (CSNom c) e = ECast e c
wrapCS (CSRep r) e = ECastR e r

-- | A non-empty single-layer outer cast wrapper.
data OuterCast
    = OCNom Co
    | OCRep RCo
    deriving (Eq, Show)

-- | Apply an 'OuterCast' to an expression.
wrapOC :: OuterCast -> Expr -> Expr
wrapOC (OCNom c) e = ECast e c
wrapOC (OCRep r) e = ECastR e r

-- | Lift 'StepsTo' into the function position of 'EApp'.
stepsAppL :: StepsTo sig g f f' -> NonCastSteps sig g (EApp f u) (EApp f' u)
stepsAppL StarRefl = NCSRefl
stepsAppL (StarStep s rest) = NCSStep Refl (SAppL s) (stepsAppL rest)

-- | Lift 'StepsTo' into the function position of 'ETApp'.
stepsTAppL :: StepsTo sig g f f' -> NonCastSteps sig g (ETApp f t) (ETApp f' t)
stepsTAppL StarRefl = NCSRefl
stepsTAppL (StarStep s rest) = NCSStep Refl (STAppL s) (stepsTAppL rest)

-- | Lift 'StepsTo' into the function position of 'ECoApp'.
stepsCoAppL :: StepsTo sig g f f' -> NonCastSteps sig g (ECoApp f co) (ECoApp f' co)
stepsCoAppL StarRefl = NCSRefl
stepsCoAppL (StarStep s rest) = NCSStep Refl (SCoAppL s) (stepsCoAppL rest)

-- | Lift 'StepsTo' into the function position of 'ECoAppR'.
stepsCoAppRL :: StepsTo sig g f f' -> NonCastSteps sig g (ECoAppR f rco) (ECoAppR f' rco)
stepsCoAppRL StarRefl = NCSRefl
stepsCoAppRL (StarStep s rest) = NCSStep Refl (SCoAppLR s) (stepsCoAppRL rest)

-- | Lift 'StepsTo' into the scrutinee of 'ECase'.
stepsCaseScrut :: StepsTo sig g e e' -> NonCastSteps sig g (ECase q e r alts) (ECase q e' r alts)
stepsCaseScrut StarRefl = NCSRefl
stepsCaseScrut (StarStep s rest) = NCSStep Refl (SCaseScrut s) (stepsCaseScrut rest)

-- | Lift 'StepsTo' into the scrutinee of 'ECaseMatch'.
stepsCaseMatchScrut :: StepsTo sig g e e' -> NonCastSteps sig g (ECaseMatch e r m u) (ECaseMatch e' r m u)
stepsCaseMatchScrut StarRefl = NCSRefl
stepsCaseMatchScrut (StarStep s rest) = NCSStep Refl (SCaseMatchScrut s) (stepsCaseMatchScrut rest)

-- | Lift 'StepsTo' into the scrutinee of 'ECaseLit'.
stepsCaseLitScrut :: StepsTo sig g e e' -> NonCastSteps sig g (ECaseLit e r ks arms def) (ECaseLit e' r ks arms def)
stepsCaseLitScrut StarRefl = NCSRefl
stepsCaseLitScrut (StarStep s rest) = NCSStep Refl (SCaseLitScrut s) (stepsCaseLitScrut rest)

-- | Result of stepping the scrutinee of 'ECaseR' while accumulating 'CoStep' coercions.
data CaseRScrutSteps (sig :: Sig) (g :: List Entry) (q :: Ty) (i :: Ty) (e :: Expr) (v :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) where
    CaseRScrutSteps ::
        foreach (co' :: Co) ->
        CoHas sig g co' i (reflect v) ->
        NonCastSteps sig g (ECaseR q i e co r alts) (ECaseR q i v co' r alts) ->
        CaseRScrutSteps sig g q i e v co r alts

-- | Lift 'StepsTo' into the scrutinee of 'ECaseR'.
stepsCaseRScrut ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (i :: Ty) (e :: Expr) (v :: Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    WfSig sig ->
    HasType sig g e a ->
    CoHas sig g co i (reflect e) ->
    StepsTo sig g e v ->
    CaseRScrutSteps sig g q i e v co r alts
stepsCaseRScrut _ _ _ _ _ _ co _ _ _ _ hco StarRefl = CaseRScrutSteps co hco NCSRefl
stepsCaseRScrut sig g q i e v co r alts ws de hco (StarStep st rest) =
    case stepTarget sig g e st of
        Is e1 -> case stepReflect e st of
            Refl ->
                let de1 = preserveOpen sig g ws e de st
                 in case stepsCaseRScrut
                        sig
                        g
                        q
                        i
                        e1
                        v
                        (CoTrans co (CoStep e e1))
                        r
                        alts
                        ws
                        de1
                        (CTrans hco (CStep (relWkStep g st) (relWk g de1) (relWk g de)))
                        rest of
                        CaseRScrutSteps co' hco' stepsRest ->
                            CaseRScrutSteps co' hco' (NCSStep Refl (SCaseRScrut st) stepsRest)

-- | Generic lift of a sequence of 'FieldStep's on constructor fields.
type FieldSteps :: Sig -> List Entry -> List SlotTag -> List Expr -> List Expr -> Type
data FieldSteps sig g ord es es' where
    FSRefl :: FieldSteps sig g ord es es
    FSStep :: FieldStep ELit (PrimFieldReduction sig g) ord es es1 -> FieldSteps sig g ord es1 es' -> FieldSteps sig g ord es es'

-- | Convert 'FieldSteps' into 'NonCastSteps' on 'ECon'.
fieldStepsToCon ::
    FieldSteps sig g ord es es' ->
    NonCastSteps sig g (ECon d i ts ord xs kos es) (ECon d i ts ord xs kos es')
fieldStepsToCon FSRefl = NCSRefl
fieldStepsToCon (FSStep fs rest) = NCSStep Refl (SConField fs) (fieldStepsToCon rest)

-- | Concatenate two 'FieldSteps'.
fieldStepsTrans :: FieldSteps sig g ord a b -> FieldSteps sig g ord b c -> FieldSteps sig g ord a c
fieldStepsTrans FSRefl q = q
fieldStepsTrans (FSStep s p) q = FSStep s (fieldStepsTrans p q)

-- | Lift 'FieldSteps' past an erased slot tag.
fieldStepsErased :: ErasedSlot t -> FieldSteps sig g ord es es' -> FieldSteps sig g (t : ord) es es'
fieldStepsErased _ FSRefl = FSRefl
fieldStepsErased er (FSStep s rest) = FSStep (FieldPastErased er s) (fieldStepsErased er rest)

-- | Lift 'FieldSteps' past a lazy slot tag.
fieldStepsLazy :: LazySlot t -> FieldSteps sig g ord es es' -> FieldSteps sig g (t : ord) (e : es) (e : es')
fieldStepsLazy _ FSRefl = FSRefl
fieldStepsLazy lz (FSStep s rest) = FSStep (FieldPastLazy lz s) (fieldStepsLazy lz rest)

-- | Lift 'FieldSteps' past an already-ready primitive literal field.
fieldStepsPrim :: FieldSteps sig g ord es es' -> FieldSteps sig g (TagPrim : ord) (ELit l : es) (ELit l : es')
fieldStepsPrim FSRefl = FSRefl
fieldStepsPrim (FSStep s rest) = FSStep (FieldPastPrim s) (fieldStepsPrim rest)

-- | Lift 'StepsTo' on the head primitive field into 'FieldSteps'.
fieldStepsHere :: StepsTo sig g x y -> FieldSteps sig g (TagPrim : ord) (x : es) (y : es)
fieldStepsHere StarRefl = FSRefl
fieldStepsHere (StarStep s rest) = FSStep (FieldHere (FieldReduces s)) (fieldStepsHere rest)

-- | One 'FieldSteps' dropping an observed cast on a primitive literal field.
fieldStepsDropCast ::
    RCoHas sig g r0 (TPrim (litType l)) (TPrim (litType l)) ->
    FieldSteps sig g (TagPrim : ord) (ECastR (ELit l) r0 : es) (ELit l : es)
fieldStepsDropCast hrco = FSStep (FieldHere (FieldDropsCast hrco)) FSRefl

-- | 'kpushEs' preserves 'FieldsReady ELit'.
readyKpushEs ::
    foreach (slots :: List Slot) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es slotEnv ->
    FieldsReady ELit (slotOrder slots) es ->
    FieldsReady ELit (slotOrder slots) (kpushEs slots c xs kos es)
readyKpushEs [] _ [] [] [] SlotsNil ReadyEnd = ReadyEnd
readyKpushEs (SEx KType : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTy r -> ReadyErased EraseTy (readyKpushEs slots (CoInst c (CoRefl x)) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEx (KUnboxed _) : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTy r -> ReadyErased EraseTy (readyKpushEs slots (CoInst c (CoRefl x)) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEx (KTy _) : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTyK r -> ReadyErased EraseTyK (readyKpushEs slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEx (KFun _ _ _) : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTyArr r -> ReadyErased EraseTyArr (readyKpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es (SlotsEx _ ok) rdy = case rdy of
    ReadyErased EraseTyArr r -> ReadyErased EraseTyArr (readyKpushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEq _ : slots) c xs (ko : kos) es (SlotsEq _ ok) rdy = case rdy of
    ReadyErased EraseCo r -> ReadyErased EraseCo (readyKpushEs slots (kpushNextEq c ko) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SEqR _ : slots) c xs (_ : kos) es (SlotsEqR _ ok) rdy = case rdy of
    ReadyErased EraseCo r -> ReadyErased EraseCo (readyKpushEs slots (CoCod (CoCod c)) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es (SlotsSizeOrd _ ok) rdy = case rdy of
    ReadyErased EraseCo r -> ReadyErased EraseCo (readyKpushEs slots (CoSizeArrCod c) xs kos es ok r)
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SPrimField _ : slots) c xs kos (_ : es) (SlotsPrim _ ok) rdy = case rdy of
    ReadyPrim r -> ReadyPrim (readyKpushEs slots c xs kos es ok r)
    ReadyErased er _ -> case er of {}
    ReadyLazy lz _ -> case lz of {}
readyKpushEs (SField _ _ : slots) c xs kos (e : es) (SlotsField _ ok) rdy = case rdy of
    ReadyLazy LazyTm r -> ReadyLazy LazyTm (readyKpushEs slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es ok r)
    ReadyErased er _ -> case er of {}

-- | 'pushEsOrdR' preserves 'FieldsReady ELit'.
readyPushEsOrdR ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    FieldsReady ELit ord es ->
    FieldsReady ELit ord (pushEsOrdR ord j rco xs k kos es kos0 es0)
readyPushEsOrdR [] _ _ _ _ _ _ _ _ ReadyEnd = ReadyEnd
readyPushEsOrdR (_ : ord) j rco xs k kos es kos0 es0 (ReadyErased er r) = case er of
    EraseTy -> ReadyErased EraseTy (readyPushEsOrdR ord j rco xs k kos es kos0 es0 r)
    EraseTyK -> ReadyErased EraseTyK (readyPushEsOrdR ord j rco xs (Succ k) kos es kos0 es0 r)
    EraseTyArr -> ReadyErased EraseTyArr (readyPushEsOrdR ord j rco xs (Succ k) kos es kos0 es0 r)
    EraseCo -> case kos of
        [] -> ReadyErased EraseCo (readyPushEsOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0 r)
        _ : kos' -> ReadyErased EraseCo (readyPushEsOrdR ord j rco xs (Succ (Succ k)) kos' es kos0 es0 r)
readyPushEsOrdR (_ : ord) j rco xs k kos (_ : es) kos0 es0 (ReadyLazy lz r) = case lz of
    LazyTm -> ReadyLazy LazyTm (readyPushEsOrdR ord j rco xs (Succ k) kos es kos0 es0 r)
readyPushEsOrdR (_ : ord) j rco xs k kos (_ : es) kos0 es0 (ReadyPrim r) =
    ReadyPrim (readyPushEsOrdR ord j rco xs (Succ k) kos es kos0 es0 r)

--------------------------------------------------------------------------------
