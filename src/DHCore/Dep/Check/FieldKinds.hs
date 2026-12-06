{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Instantiate a checked field declaration with the prefix used by the source constructor.
module DHCore.Dep.Check.FieldKinds (FieldKind (..), fieldKind, rightFieldKind, Project, nomProjection, repProjection) where

import Control.Applicative ((<|>))
import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Check.Declarations (instantiateKind)
import DHCore.Dep.Context (kindOfD, wfConAt, wfDeclAt)
import DHCore.Dep.Ends (pushEsOrd (..), pushEsOrdR (..), pushKosOrd (..), pushKosOrdR (..), pushXsOrd (..), pushXsOrdR (..))
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Meta (unreflectTyping)
import DHCore.Dep.Prim (primRep (..))
import DHCore.Dep.Rel (relWkCo, relWkKind)
import DHCore.Dep.Sig (instSlotAt (..), lookupVal, slotOrder (..))
import DHCore.Dep.Subst (Hit (..), SubstAt (..), kindSubst)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Kinding of the selected field, including an equation at a primitive or index kind.
data FieldKind sig g t where
    FieldKind :: HasKind sig g t k -> FieldKind sig g t

{- Note [Kinding a selected constructor slot]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A saved field type can depend on datatype parameters, existential witnesses,
nominal equality coercions, and earlier retained terms. An equation side can
also have an unboxed or index kind. Store the selected type in both domains of
a nominal coercion arrow. Its KCoArr proof keeps the original kind while the
arrow has kind KType. Close the earlier witnesses with TAll, earlier nominal
equalities with TCoArr, and earlier retained terms with TPi. The declaration
service can then instantiate the datatype parameters. Opening each remaining
binder uses the typing of its input.

For a pushed prefix, specialize the same schema at both datatype endpoints.
The earlier SlotAt proof selects the nominal or representational equality
that the operational push inserts. At the final coercion arrow, compare its
stored type with the requested field endpoint before returning its kind.
-}

-- | A closed-over prefix with a lifted result. The inner coercion arrow stores the selected kind.
data Schema sig ps where
    Schema :: foreach (t :: Ty) -> HasKind sig ps t KType -> Schema sig ps

selectType :: foreach (t :: Ty) -> HasKind sig ps t k -> Schema sig ps
selectType t h = Schema (TCoArr t t TMatchability) (KCoArr h h KMatchability)

typeBinder :: foreach (k :: Kind) -> WfKind sig ps k -> Schema sig (EType k : ps) -> Schema sig ps
typeBinder k wk (Schema body h) = Schema (TAll (TTm (EMatch Unmatchable)) k body) (KAll (KTm TyMatch Refl) wk h)

coerBinder :: foreach (l :: Ty) (r :: Ty) -> HasKind sig ps l k -> HasKind sig ps r k -> Schema sig (ECoer l r : ps) -> Schema sig ps
coerBinder l r kl kr (Schema body h) = Schema (TCoArr l r body) (KCoArr kl kr h)

termBinder :: foreach (a :: Ty) -> HasKind sig ps a KType -> Schema sig (ERet a : ps) -> Schema sig ps
termBinder a ka (Schema body h) = Schema (TPi Specified a body) (KPi Refl ka h)

-- | Close only the type, nominal equality, and retained term slots before the requested field.
slotSchema :: foreach (slots :: List Slot) -> SlotAt slots k f r -> WfSlots sig ps slots -> Schema sig ps
slotSchema [] sa _ = case sa of {}
slotSchema (SEx k : slots) sa (WfSlotsEx wk _ rest) = case sa of
    SAExTThere s -> typeBinder k wk (slotSchema slots s rest)
    SAExUThere _ -> case wk of {}
    SAExKThere s -> typeBinder k wk (slotSchema slots s rest)
    SAExArrThere s -> typeBinder k wk (slotSchema slots s rest)
    SAExKHere -> case k of
        KTy a -> case wk of
            WfKTy ka -> selectType a ka
            WfKPrimIndex -> selectType a KPrim
    SAExArrHere -> selectType (TAll (TTm (EMatch Unmatchable)) k unitBody) (KAll (KTm TyMatch Refl) wk (KAll (KTm TyMatch Refl) WfKType (KArr (KTm TyMatch Refl) (KVarT EHere) (KVarT EHere))))
slotSchema (SEq (MkEqn l r) : slots) sa (WfSlotsEq kl kr _ _ rest) = case sa of
    SAEqL -> selectType l kl
    SAEqR -> selectType r kr
    SAEqThere s -> coerBinder l r kl kr (slotSchema slots s rest)
slotSchema (SEqR (MkEqn l r) : slots) sa (WfSlotsEqR kl kr _ _ rest) = case sa of
    SAEqLRep -> selectType l kl
    SAEqRRep -> selectType r kr
    SAEqThereRep s -> slotSchema slots s rest
slotSchema (SPrimField _ : slots) (SAPrimThere s) (WfSlotsPrim rest) = slotSchema slots s rest
slotSchema (SField f : slots) sa (WfSlotsField kf _ rest) = case sa of
    SAFieldHere -> selectType f kf
    SAFieldThere s -> slotSchema slots s rest
slotSchema (SRField f : slots) sa (WfSlotsFieldR kf _ rest) = case sa of
    SAFieldRHere -> selectType f kf
    SAFieldRThere s -> termBinder f kf (slotSchema slots s rest)

-- | A projection for a type or term binder in the original constructor.
data Projection sig g where
    NomProjection :: Is c -> Is2 a b -> CoHas sig g c a b -> Projection sig g
    RepProjection :: Is c -> Is2 a b -> RCoHas sig g c a b -> Projection sig g

type Project sig g slots = forall f. foreach (idx :: Nat) (r :: Role) -> SlotAt slots idx f r -> Maybe (Projection sig g)

-- | The supplied witnesses before the requested field, in application order.
data Inputs sig g where
    EndInputs :: Inputs sig g
    TypeInput :: foreach (x :: Ty) (k :: Kind) -> HasKind sig g x k -> Maybe (Projection sig g) -> Inputs sig g -> Inputs sig g
    CoInput :: foreach (c :: Co) (l :: Ty) (r :: Ty) -> CoHas sig g c l r -> Maybe (Projection sig g) -> Maybe (Projection sig g) -> Inputs sig g -> Inputs sig g
    TermInput :: foreach (e :: Expr) (a :: Ty) -> HasType sig g e a -> Maybe (Projection sig g) -> Inputs sig g -> Inputs sig g

prefix ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotAt slots k f r -> SlotsOk sig g slots xs kos es env -> Project sig g slots -> Inputs sig g
prefix _ _ [] _ _ _ _ sa _ _ = case sa of {}
prefix sig g (SEx _ : slots) env (x : xs) kos es sa (SlotsEx kx rest) at =
    let more :: forall pos field demand. SlotAt slots pos field demand -> Maybe (Projection sig g) -> Project sig g slots -> Inputs sig g
        more s cast below = case kindOfD sig g x kx of Is k -> TypeInput x k kx cast (prefix sig g slots (ArgTy x : env) xs kos es s rest below)
     in case sa of
            SAExKHere -> EndInputs
            SAExArrHere -> EndInputs
            SAExTThere s -> more s Nothing (\i r p -> at i r (SAExTThere p))
            SAExUThere s -> more s Nothing (\i r p -> at i r (SAExUThere p))
            SAExKThere s -> more s (at Zero RNom SAExKHere) (\i r p -> at (Succ i) r (SAExKThere p))
            SAExArrThere s -> more s (at Zero RNom SAExArrHere) (\i r p -> at (Succ i) r (SAExArrThere p))
prefix sig g (SEq (MkEqn l r) : slots) env xs (RANom c : kos) es sa (SlotsEq dc rest) at = case sa of
    SAEqL -> EndInputs
    SAEqR -> EndInputs
    SAEqThere s ->
        CoInput
            c
            (substParamsD Zero env l)
            (substParamsD Zero env r)
            dc
            (at Zero RNom SAEqL)
            (at (Succ Zero) RNom SAEqR)
            (prefix sig g slots (ArgCo c : env) xs kos es s rest (\i role p -> at (Succ (Succ i)) role (SAEqThere p)))
prefix sig g (SEqR _ : slots) env xs (RARep _ : kos) es sa (SlotsEqR _ rest) at = case sa of
    SAEqLRep -> EndInputs
    SAEqRRep -> EndInputs
    SAEqThereRep s -> prefix sig g slots env xs kos es s rest (\i r p -> at (Succ (Succ i)) r (SAEqThereRep p))
prefix sig g (SPrimField _ : slots) env xs kos (_ : es) (SAPrimThere s) (SlotsPrim _ rest) at = prefix sig g slots env xs kos es s rest (\i r p -> at (Succ i) r (SAPrimThere p))
prefix sig g (SField _ : slots) env xs kos (_ : es) sa (SlotsField _ rest) at = case sa of
    SAFieldHere -> EndInputs
    SAFieldThere s -> prefix sig g slots env xs kos es s rest (\i r p -> at (Succ i) r (SAFieldThere p))
prefix sig g (SRField f : slots) env xs kos (e : es) sa (SlotsFieldR de rest) at = case sa of
    SAFieldRHere -> EndInputs
    SAFieldRThere s -> TermInput e (substParamsD Zero env f) de (at Zero RRep SAFieldRHere) (prefix sig g slots (ArgTy (reflect e) : env) xs kos es s rest (\i r p -> at (Succ i) r (SAFieldRThere p)))

-- | A substituted witness at the requested kind.
data Witness sig g k where
    Witness :: foreach (x :: Ty) -> HasKind sig g x k -> Witness sig g k

-- | A term after transport to its destination field type.
data ValueAt sig g a where
    ValueAt :: foreach (e :: Expr) -> HasType sig g e a -> ValueAt sig g a

-- | Check both runtime representations of an inserted term-index cast.
indexSort :: foreach (a :: Ty) -> WfKind sig g (KTy a) -> Kind
indexSort a wk = case wk of
    WfKTy _ -> KType
    WfKPrimIndex -> case a of TPrim p -> KUnboxed (primRep p)

indexWitness :: foreach (g :: List Entry) (a :: Ty) (b :: Ty) (x :: Ty) (c :: Co) -> WfKind sig g (KTy a) -> WfKind sig g (KTy b) -> HasKind sig g x (KTy a) -> CoHas sig g c a b -> Maybe (Witness sig g (KTy b))
indexWitness g a b x c wa wb kx dc =
    if sameSort (indexSort a wa) (indexSort b wb)
        then
            let value = unreflectTyping g x kx
                claim = relWkCo g dc
                e = ECast (unreflect x) c
             in case wb of
                    WfKTy kb -> Just (Witness (TTm e) (KTm (TyCast value claim (relWkKind g kb)) Refl))
                    WfKPrimIndex -> Just (Witness (TTm e) (KTm (TyCastPrim value claim) Refl))
        else Nothing

-- | Compare runtime sorts before constructing the destination cast.
sameSort :: Kind -> Kind -> Bool
sameSort a b = case eqKind a b of
    Just Refl -> True
    Nothing -> False

castWitness :: foreach (g :: List Entry) (k :: Kind) (j :: Kind) (x :: Ty) -> WfKind sig g k -> WfKind sig g j -> HasKind sig g x k -> Maybe (Projection sig g) -> Maybe (Witness sig g j)
castWitness g k j x wa wb kx cast = case cast of
    Nothing -> eqKind k j >>=? \Refl -> Just (Witness x kx)
    Just (NomProjection (Is c) (Is2 l r) d) -> case k of
        KTy a -> case j of
            KTy b -> eqTy a l >>=? \Refl -> eqTy b r >>=? \Refl -> indexWitness g a b x c wa wb kx d
            _ -> Nothing
        KFun _ _ _ -> case j of
            KFun _ _ _ -> case l of
                TAll _ lk _ -> case r of
                    TAll _ rk _ -> eqKind k lk >>=? \Refl -> eqKind j rk >>=? \Refl -> Just (Witness (TCast x (RCoSym (RCoSub c))) (KCast kx (RCSym (RCSub d))))
                    _ -> Nothing
                _ -> Nothing
            _ -> Nothing
        _ -> Nothing
    Just (RepProjection _ _ _) -> Nothing

castValue :: foreach (a :: Ty) (b :: Ty) (e :: Expr) -> HasType sig g e a -> HasKind sig g b KType -> Maybe (Projection sig g) -> Maybe (ValueAt sig g b)
castValue a b e de _ Nothing = eqTy a b >>=? \Refl -> Just (ValueAt e de)
castValue a b e de kb (Just (NomProjection (Is c) (Is2 l r) d)) = eqTy a l >>=? \Refl -> eqTy b r >>=? \Refl -> Just (ValueAt (ECast e c) (TyCast de d kb))
castValue a b e de kb (Just (RepProjection (Is c) (Is2 l r) d)) = eqTy a l >>=? \Refl -> eqTy b r >>=? \Refl -> Just (ValueAt (ECastR e c) (TyCastR de d kb))

-- | A nominal coercion after transport to its destination endpoints.
data CoAt sig g l r where
    CoAt :: foreach (c :: Co) -> CoHas sig g c l r -> CoAt sig g l r

castCoer ::
    foreach (sl :: Ty) (sr :: Ty) (dl :: Ty) (dr :: Ty) (c :: Co) ->
    CoHas sig g c sl sr ->
    Maybe (Projection sig g) ->
    Maybe (Projection sig g) ->
    Maybe (CoAt sig g dl dr)
castCoer sl sr dl dr c dc Nothing Nothing =
    eqTy sl dl >>=? \Refl -> eqTy sr dr >>=? \Refl -> Just (CoAt c dc)
castCoer sl sr dl dr c dc (Just (NomProjection (Is cL) (Is2 l1 l2) dL)) (Just (NomProjection (Is cR) (Is2 r1 r2) dR)) =
    eqTy sl l1 >>=? \Refl ->
        eqTy dl l2 >>=? \Refl ->
            eqTy sr r1 >>=? \Refl ->
                eqTy dr r2 >>=? \Refl ->
                    Just (CoAt (CoTrans (CoSym cL) (CoTrans c cR)) (CTrans (CSym dL) (CTrans dc dR)))
castCoer _ _ _ _ _ _ _ _ = Nothing

openType :: foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (b :: Ty) (x :: Ty) -> HasKind sig (EType k : g) b KType -> HasKind sig g x k -> HasKind sig g (instTy b x) KType
openType sig g k b x kb kx = kindSubst sig Zero (EType k : g) g (RANom (replCo (typeRepl x))) (unreflect x) b (SZ (Is (EType k)) (HitType (Is x) kx)) kb

openCoer :: foreach (sig :: Sig) (g :: List Entry) (l :: Ty) (r :: Ty) (b :: Ty) (c :: Co) -> HasKind sig (ECoer l r : g) b KType -> CoHas sig g c l r -> HasKind sig g (instCo b c) KType
openCoer sig g l r b c kb dc = kindSubst sig Zero (ECoer l r : g) g (RANom c) (ETy unitBody) b (SZ (Is (ECoer l r)) (HitCoer (Is c) dc)) kb

openTerm :: foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) (e :: Expr) -> HasKind sig (ERet a : g) b KType -> HasType sig g e a -> HasKind sig g (instTm b e) KType
openTerm sig g a b e kb de = kindSubst sig Zero (ERet a : g) g (RANom (replCo (termRepl e))) e b (SZ (Is (ERet a)) (HitRet (Is e) de)) kb

-- | Open the source and destination schemas in lockstep. Each cast uses the proof of its own earlier slot.
pushPrefix :: foreach (sig :: Sig) (g :: List Entry) (source :: Ty) (dest :: Ty) (want :: Ty) -> HasKind sig g source KType -> HasKind sig g dest KType -> Inputs sig g -> Maybe (FieldKind sig g want)
pushPrefix _ _ _ (TCoArr t _ _) want _ (KCoArr kt _ _) EndInputs = eqTy t want >>=? \Refl -> Just (FieldKind kt)
pushPrefix sig g (TAll _ s a) (TAll _ d b) want (KAll _ ws hsa) (KAll _ wd hdb) (TypeInput x k kx cast rest) =
    eqKind s k >>=? \Refl ->
        castWitness g s d x ws wd kx cast >>=? \(Witness y ky) ->
            pushPrefix sig g (instTy a x) (instTy b y) want (openType sig g s a x hsa kx) (openType sig g d b y hdb ky) rest
pushPrefix sig g (TCoArr sl sr a) (TCoArr dl dr b) want (KCoArr _ _ hsa) (KCoArr _ _ hdb) (CoInput c l r dc castL castR rest) =
    eqTy sl l >>=? \Refl ->
        eqTy sr r >>=? \Refl ->
            castCoer sl sr dl dr c dc castL castR >>=? \(CoAt c' dc') ->
                pushPrefix sig g (instCo a c) (instCo b c') want (openCoer sig g sl sr a c hsa dc) (openCoer sig g dl dr b c' hdb dc') rest
pushPrefix sig g (TPi _ s a) (TPi _ d b) want (KPi _ _ hsa) (KPi _ kd hdb) (TermInput e t de cast rest) =
    eqTy s t >>=? \Refl ->
        castValue s d e de kd cast >>=? \(ValueAt f df) ->
            pushPrefix sig g (instTm a e) (instTm b f) want (openTerm sig g s a e hsa de) (openTerm sig g d b f hdb df) rest
pushPrefix _ _ _ _ _ _ _ _ = Nothing

applyPrefix :: foreach (sig :: Sig) (g :: List Entry) (schema :: Ty) (want :: Ty) -> HasKind sig g schema KType -> Inputs sig g -> Maybe (FieldKind sig g want)
applyPrefix _ _ (TCoArr t _ _) want (KCoArr kt _ _) EndInputs = eqTy t want >>=? \Refl -> Just (FieldKind kt)
applyPrefix sig g (TAll _ dom b) want (KAll _ _ kb) (TypeInput x k kx _ rest) =
    eqKind dom k >>=? \Refl ->
        applyPrefix sig g (instTy b x) want (openType sig g dom b x kb kx) rest
applyPrefix sig g (TCoArr dl dr b) want (KCoArr _ _ kb) (CoInput c l r dc _ _ rest) =
    eqTy dl l >>=? \Refl ->
        eqTy dr r >>=? \Refl ->
            applyPrefix sig g (instCo b c) want (openCoer sig g dl dr b c kb dc) rest
applyPrefix sig g (TPi _ dom b) want (KPi _ _ kb) (TermInput e a de _ rest) =
    eqTy dom a >>=? \Refl ->
        applyPrefix sig g (instTm b e) want (openTerm sig g dom b e kb de) rest
applyPrefix _ _ _ _ _ _ = Nothing

paramKinds :: WfDecls sig ds -> Lookup ds d (MkDecl ks cs) -> WfKinds sig [] ks
paramKinds WfDeclsNil l = case l of {}
paramKinds (WfDeclsCons wk _ _) LHere = wk
paramKinds (WfDeclsCons _ _ tailDecls) (LThere l) = paramKinds tailDecls l
paramKinds (WfDeclsNew _ tailDecls) (LThere l) = paramKinds tailDecls l
paramKinds (WfDeclsFamily _ _ _ tailDecls) (LThere l) = paramKinds tailDecls l

{- | Specialize the declared telescope using checked type arguments and the original source prefix.
The final equality checks that these witnesses give the requested endpoint.
-}
fieldKind ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (want :: Ty) ->
    WfSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    SlotAt slots k f r ->
    KArgs sig g ts ks [] ->
    SlotsOk sig g slots xs kos es env ->
    Maybe (FieldKind sig g want)
fieldKind sig g ts env xs kos es want ws ld lc sa ka checked = case lookupVal sig ld of
    Is (MkDecl ks cs) -> case lookupVal cs lc of
        Is (MkCon slots) -> case wfConAt (wfDeclAt ws ld) lc of
            WfCon telescope -> case slotSchema slots sa telescope of
                Schema generic proof ->
                    instantiateKind sig g ks ts generic (paramKinds ws ld) proof ka >>=? \hk ->
                        applyPrefix sig g (substParams (revTys ts) generic) want hk (prefix sig g slots env xs kos es sa checked (\_ _ _ -> Nothing))

-- | Specialize the same declaration at both parameter environments before pushing its prefix.
rightFieldKind :: foreach (sig :: Sig) (g :: List Entry) (as :: List Ty) (bs :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (want :: Ty) -> WfSig sig -> Lookup sig d (MkDecl ks cs) -> Lookup cs j (MkCon slots) -> SlotAt slots k f r -> Maybe (KArgs sig g as ks []) -> KArgs sig g bs ks [] -> SlotsOk sig g slots xs kos es (tyArgs (revTys as)) -> Project sig g slots -> Maybe (FieldKind sig g want)
rightFieldKind sig g as bs xs kos es want ws ld lc sa ka kb ok project = case lookupVal sig ld of
    Is (MkDecl ks cs) -> case lookupVal cs lc of
        Is (MkCon slots) -> case wfConAt (wfDeclAt ws ld) lc of
            WfCon telescope -> case slotSchema slots sa telescope of
                Schema generic proof ->
                    let wk = paramKinds ws ld
                        inputs = prefix sig g slots (tyArgs (revTys as)) xs kos es sa ok project
                        target = substParams (revTys bs) generic
                     in instantiateKind sig g ks bs generic wk proof kb >>=? \hr ->
                            applyPrefix sig g target want hr inputs
                                <|> ( ka >>=? \sourceArgs ->
                                        instantiateKind sig g ks as generic wk proof sourceArgs >>=? \hl ->
                                            pushPrefix sig g (substParams (revTys as) generic) target want hl hr inputs
                                    )

-- | Project an earlier slot of the same nominal coercion.
nomProjection :: foreach (slots :: List Slot) (j :: Nat) (c :: Co) (as :: List Ty) (bs :: List Ty) (xs :: List Ty) (ks :: List RArg) (es :: List Expr) -> CoHas sig g c l r -> tConSpine l :~: IsConSpine d as -> tConSpine r :~: IsConSpine d bs -> Lookup sig d (MkDecl ps cs) -> Lookup cs j (MkCon slots) -> SlotsOk sig g slots xs ks es (tyArgs (revTys as)) -> Project sig g slots
nomProjection slots j c as bs xs ks es dc le re ld lc ok n _ sa =
    let ord = slotOrder slots
     in case Is (instSlotAt slots n (tyArgs (revTys as)) xs ks es) of
            Is (Just a) -> case Is (instSlotAt slots n (tyArgs (revTys bs)) (pushXsOrd ord j c xs Zero xs ks es) (pushKosOrd ord j c xs Zero ks es ks es) (pushEsOrd ord j c xs Zero ks es ks es)) of
                Is (Just b) -> Just (NomProjection (Is (CoField j n xs ks es c)) (Is2 a b) (CField dc le re ld lc sa ok Refl Refl))
                _ -> Nothing
            _ -> Nothing

-- | Project an earlier slot at its required role from a representational coercion.
repProjection :: foreach (slots :: List Slot) (j :: Nat) (c :: RCo) (as :: List Ty) (bs :: List Ty) (xs :: List Ty) (ks :: List RArg) (es :: List Expr) -> RCoHas sig g c l r -> tConSpine l :~: IsConSpine d as -> tConSpine r :~: IsConSpine d bs -> Lookup sig d (MkDecl ps cs) -> Lookup cs j (MkCon slots) -> sameLenKinds ps as :~: True -> SlotsOk sig g slots xs ks es (tyArgs (revTys as)) -> Project sig g slots
repProjection slots j c as bs xs ks es dc le re ld lc sl ok n roleTag sa =
    let ord = slotOrder slots
     in case Is (instSlotAt slots n (tyArgs (revTys as)) xs ks es) of
            Is (Just a) -> case Is (instSlotAt slots n (tyArgs (revTys bs)) (pushXsOrdR ord j c xs Zero xs ks es) (pushKosOrdR ord j c xs Zero ks es ks es) (pushEsOrdR ord j c xs Zero ks es ks es)) of
                Is (Just b) -> case roleTag of
                    RNom -> Just (NomProjection (Is (CoFieldR j n xs ks es c)) (Is2 a b) (CFieldR dc le re ld lc sl sa ok Refl Refl))
                    RRep -> Just (RepProjection (Is (RCoField j n xs ks es c)) (Is2 a b) (RCField dc le re ld lc sl sa ok Refl Refl))
                    RPhant -> Nothing
                _ -> Nothing
            _ -> Nothing
