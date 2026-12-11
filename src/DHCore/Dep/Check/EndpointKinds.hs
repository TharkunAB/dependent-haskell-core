{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Recover endpoint kinds from coercion evidence in the original typing context.
module DHCore.Dep.Check.EndpointKinds (FoundEntry (..), SynthKind (..), kindFromEntry, termFromKind, Entries, End (..), localEnd, kcoEnd, nominalEnd, repEnd, appKind, functionKind, instKind, instantiateForall, instantiateForallBody, instantiateFun, instantiateNomCo, fromField, rightField, NthOrigin (..), nthOrigin, projectSpine, projectPromoted, canonical, funDomain, funMultKind, arrCodomain, indexDomain) where

import Control.Applicative ((<|>))
import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Check.Declarations (EndKinds (..), familyKinds, newtypeKinds)
import DHCore.Dep.Check.FieldKinds (FieldKind (..), Project, fieldKind, repProjection, rightFieldKind)
import DHCore.Dep.Check.RetainedKinds (castBodyKind, castCoArrBodyKind, domainKind, multKind, retainedKind)
import DHCore.Dep.Context (coEnds, funParts, isConSpineVal, kcoEnds, kindOfD, rcoEnds, tConSpineSound, typeOfD)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Fresh (FreshDecision (..), freshDecisionTy, letIndexAdjustLamBody)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.LocalContext (WfCtx, WfEntry (..), lookupEntryWf)
import DHCore.Dep.Meta (kArgsToKind, kindToKArgs, unreflectTyping)
import DHCore.Dep.Prim (UnliftedRep (ZeroBitRep), primRep (..))
import DHCore.Dep.Rel (relWkCo, relWkKCo, relWkKind, relWkWfKind)
import DHCore.Dep.Retained (FunView (..), canonicalRetained, lowerFresh, mkRetFun)
import DHCore.Dep.Sig (AlgDecl (..), Found (..), LookupAlg (..), lookupAt, lookupVal, typeRetKindDec)
import DHCore.Dep.Subst (Hit (..), SubstAt (..), adjustAllBodyKind, adjustCoFunBodyWfKind, adjustCoLamBodyTy, adjustFixBodyTy, adjustFunBodyWfKind, adjustLamBodyTyFresh, adjustLamRBodyTy, adjustTLamBodyTy, kindSubst)
import DHCore.Dep.Syntax hiding (instKind)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | An entry with its types raised into the use context.
data FoundEntry (g :: List Entry) (x :: Nat) where
    FoundEntry :: foreach (en :: Entry) -> LookupEntry g x en -> FoundEntry g x

-- | A type with its synthesized kind.
data SynthKind (sig :: Sig) (g :: List Entry) (t :: Ty) where
    SynthKind :: foreach (k :: Kind) -> HasKind sig g t k -> SynthKind sig g t

-- | Kinding of a variable supplied by its existing context entry.
kindFromEntry :: FoundEntry g x -> Maybe (SynthKind sig g (TVar x))
kindFromEntry (FoundEntry en l) = case en of
    EType k -> Just (SynthKind k (KVarT l))
    ETypeR a -> Just (SynthKind (KTy a) (KVarTR l))
    ERet a -> Just (SynthKind (KTy a) (KVarR l))
    ETerm a -> Just (SynthKind (KTy a) (KVarO l))
    ECoer _ _ -> Nothing
    ECoerR _ _ -> Nothing
    ESizeOrd _ -> Nothing
    ESizeSub _ _ -> Nothing

-- | Check whether every entry in @g@ is already relevant (@relCtx g == g@).
ctxAlreadyRel :: foreach (g :: List Entry) -> Maybe (relCtx g :~: g)
ctxAlreadyRel [] = Just Refl
ctxAlreadyRel (EType KType : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (EType (KUnboxed rep) : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (EType (KTy _) : _) = Nothing
ctxAlreadyRel (EType (KFun m k1 k2) : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (EType (KCoFun t1 t2 k) : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ETypeR a : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ERet a : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ECoer t1 t2 : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ECoerR t1 t2 : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ETerm a : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ESizeOrd _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl
ctxAlreadyRel (ESizeSub _ _ : g) = ctxAlreadyRel g >>=? \Refl -> Just Refl

-- | Recover a term derivation in @g@ when a value-kinded type is already relevant in @g@.
termFromKind :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (a :: Ty) -> HasKind sig g t (KTy a) -> Maybe (HasType sig g (unreflect t) a)
termFromKind _ _ (TVar _) _ (KVarTR l) = Just (TyVarTR l)
termFromKind _ _ (TVar _) _ (KVarR l) = Just (TyVarR l)
termFromKind _ _ (TVar _) _ (KVarO l) = Just (TyVar l)
termFromKind _ _ (TTm (EMatch _)) _ (KTm TyMatch Refl) = Just TyMatch
termFromKind _ _ TMultOne _ KMultOne = Just TyMultOne
termFromKind _ _ TMultMany _ KMultMany = Just TyMultMany
termFromKind sig g (TMultMul p q) _ (KMultMul hp hq) =
    termFromKind sig g p TMultiplicity hp >>=? \dp ->
        termFromKind sig g q TMultiplicity hq >>=? \dq -> Just (TyMultMul dp dq)
termFromKind _ _ TSize0 _ KSize0 = Just TySize0
termFromKind sig g (TSizeUp i) _ (KSizeUp hi) =
    termFromKind sig g i TSize hi >>=? \di -> Just (TySizeUp di)
termFromKind sig g (TSizeMax i j) _ (KSizeMax hi hj) =
    termFromKind sig g i TSize hi >>=? \di ->
        termFromKind sig g j TSize hj >>=? \dj -> Just (TySizeMax di dj)
termFromKind sig g (TSizeFin i) _ (KSizeFin hi) =
    termFromKind sig g i TSize hi >>=? \di -> Just (TySizeFin di)
termFromKind _ _ TSizeInfty _ KSizeInfty = Just TySizeInfty
termFromKind _ _ (TTm (ELit _)) _ (KTm TyLit Refl) = Just TyLit
termFromKind _ g t _ kt = ctxAlreadyRel g >>=? \Refl -> Just (unreflectTyping g t kt)

-- | Recover an unreflected endpoint term for 'CInstR', including a 'CoGRefl' cast under an irrelevant context.
endTerm ::
    foreach (sig :: Sig) (g :: List Entry) (arg :: Co) (t :: Ty) (a :: Ty) ->
    CoHas sig g arg u v ->
    HasKind sig g t (KTy a) ->
    End u v t ->
    Maybe (SynthKind sig g a) ->
    Maybe (HasType sig g (unreflect t) a)
endTerm sig g (CoGRefl t1 c1) _ b (CGRefl kt1 dc1 _) kt RightEnd dom =
    termFromKind sig g (TTm (ECast (unreflect t1) c1)) b kt
        <|> ( case coEnds sig g c1 dc1 of
                Is2 a1 a2 ->
                    eqTy a2 b >>=? \Refl ->
                        termFromKind sig g t1 a1 kt1 >>=? \de1 ->
                            dom >>=? \case
                                SynthKind KType kb -> Just (TyCast de1 dc1 kb)
                                _ -> Nothing
            )
endTerm sig g _ t a _ kt _ _ = termFromKind sig g t a kt

-- | Select one endpoint without checking an unused intermediate type.
type End :: forall k. k -> k -> k -> Type
data End a b result where
    LeftEnd :: End a b a
    RightEnd :: End a b b

type Entries = foreach (g :: List Entry) (i :: Nat) -> Maybe (FoundEntry g i)

choose :: End a b out -> f a -> f b -> f out
choose LeftEnd l _ = l
choose RightEnd _ r = r

reverseEnd :: End a b out -> End b a out
reverseEnd LeftEnd = RightEnd
reverseEnd RightEnd = LeftEnd

lifted :: End a b out -> EndKinds sig g a b -> SynthKind sig g out
lifted end (EndKinds a b) = choose end (SynthKind KType a) (SynthKind KType b)

-- | Apply a checked function to an argument at its actual domain.
appKind :: foreach (a :: Ty) -> SynthKind sig g f -> SynthKind sig g a -> Maybe (SynthKind sig g (TApp f a))
appKind a (SynthKind (KFun _ dom cod) f) (SynthKind k x) =
    eqKind dom k >>=? \Refl ->
        typeRetKindDec cod >>=? \trk -> Just (SynthKind (substKind Zero (typeRepl a) cod) (KApp f x trk))
appKind _ _ _ = Nothing

-- | Reflexivity alone does not establish a kind. Inspect only canonical syntax.
canonical :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) (t :: Ty) -> Maybe (SynthKind sig g t)
canonical _ entries g (TVar x) = entries g x >>=? kindFromEntry
canonical _ _ _ TMatchability = Just (SynthKind KType KMatchability)
canonical _ _ _ TMultiplicity = Just (SynthKind KType KMultiplicity)
canonical _ _ _ TMultOne = Just (SynthKind (KTy TMultiplicity) KMultOne)
canonical _ _ _ TMultMany = Just (SynthKind (KTy TMultiplicity) KMultMany)
canonical sig entries g (TMultMul p q) =
    canonical sig entries g p >>=? \case
        SynthKind (KTy TMultiplicity) hp ->
            canonical sig entries g q >>=? \case
                SynthKind (KTy TMultiplicity) hq -> Just (SynthKind (KTy TMultiplicity) (KMultMul hp hq))
                _ -> Nothing
        _ -> Nothing
canonical _ _ _ TSize = Just (SynthKind KType KSize)
canonical _ _ _ TExtSize = Just (SynthKind KType KExtSize)
canonical _ _ _ TSize0 = Just (SynthKind (KTy TSize) KSize0)
canonical sig entries g (TSolo a) = case canonical sig entries g a of
    Just (SynthKind KType ka) -> Just (SynthKind (KUnboxed LiftedSoloRep) (KSolo ka))
    _ -> Nothing
canonical sig entries g (TSizeUp i) =
    canonical sig entries g i >>=? \case
        SynthKind (KTy TSize) hi -> Just (SynthKind (KTy TSize) (KSizeUp hi))
        _ -> Nothing
canonical sig entries g (TSizeMax i j) =
    canonical sig entries g i >>=? \case
        SynthKind (KTy TSize) hi ->
            canonical sig entries g j >>=? \case
                SynthKind (KTy TSize) hj -> Just (SynthKind (KTy TSize) (KSizeMax hi hj))
                _ -> Nothing
        _ -> Nothing
canonical sig entries g (TSizeFin i) =
    canonical sig entries g i >>=? \case
        SynthKind (KTy TSize) hi -> Just (SynthKind (KTy TExtSize) (KSizeFin hi))
        _ -> Nothing
canonical _ _ _ TSizeInfty = Just (SynthKind (KTy TExtSize) KSizeInfty)
canonical sig entries g (TSizeLt s i j) =
    canonical sig entries g i >>=? \case
        SynthKind (KTy TSize) hi ->
            canonical sig entries g j >>=? \(SynthKind kj hj) ->
                eqKind (sizeSortKind s) kj >>=? \Refl -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeLt hi hj))
        _ -> Nothing
canonical sig entries g (TSizeLe s i j) =
    canonical sig entries g i >>=? \(SynthKind ki hi) ->
        eqKind (sizeSortKind s) ki >>=? \Refl ->
            canonical sig entries g j >>=? \(SynthKind kj hj) ->
                eqKind (sizeSortKind s) kj >>=? \Refl -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeLe hi hj))
canonical sig entries g (TSizeSub a b) =
    canonical sig entries g a >>=? \case
        SynthKind KType ha ->
            canonical sig entries g b >>=? \case
                SynthKind KType hb -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeSub ha hb))
                _ -> Nothing
        _ -> Nothing
canonical sig entries g (TDelayed s i f) =
    canonical sig entries g i >>=? \(SynthKind ki hi) ->
        eqKind (sizeSortKind s) ki >>=? \Refl ->
            canonical sig entries g f >>=? \case
                SynthKind (KFun _ (KTy TSize) KType) hf -> Just (SynthKind KType (KDelayed hi hf))
                _ -> Nothing
canonical sig entries g (TSizeArr p b) =
    canonical sig entries g p >>=? \case
        SynthKind (KUnboxed ZeroBitRep) hp ->
            canonical sig entries g b >>=? \case
                SynthKind KType hb -> Just (SynthKind KType (KSizeArr hp hb))
                _ -> Nothing
        _ -> Nothing
canonical _ _ _ (TPrim p) = Just (SynthKind (KUnboxed (primRep p)) KPrim)
canonical _ _ _ (TTm (EMatch _)) = Just (SynthKind (KTy TMatchability) (KTm TyMatch Refl))
canonical sig _ _ (TCon d) =
    lookupAt sig d >>=? \(Found decl ld) -> case Is (rigidDecl decl) of
        Is True -> Just (SynthKind (substParamsKind [] (declKind (declParams decl))) (KCon ld))
        Is False -> Nothing
canonical sig entries g (TApp f a) = canonical sig entries g f >>=? \kf -> canonical sig entries g a >>=? appKind a kf
canonical sig entries g (TArr _ m mp a b) =
    canonical sig entries g m >>=? \case
        SynthKind (KTy TMatchability) flag ->
            canonical sig entries g mp >>=? \case
                SynthKind (KTy TMultiplicity) kmp -> canonical sig entries g a >>=? \ka -> canonical sig entries g b >>=? arrow flag kmp ka
                _ -> Nothing
        _ -> Nothing
canonical sig entries g (TPi tm vis mp a b) =
    canonicalRetained tm vis mp a b >>=? \ok ->
        canonical sig entries g mp >>=? \case
            SynthKind (KTy TMultiplicity) kmp ->
                canonical sig entries g a >>=? \ka ->
                    canonical sig entries (ERet a : g) b >>=? \kb -> case (ka, kb) of
                        (SynthKind KType da, SynthKind KType db) -> Just (SynthKind KType (KPi ok kmp da db))
                        _ -> Nothing
            _ -> Nothing
canonical sig entries g (TCoArr a b r) =
    canonical sig entries g a >>=? \(SynthKind _ da) ->
        canonical sig entries g b >>=? \(SynthKind _ db) ->
            canonical sig entries (ECoer a b : g) r >>=? \case
                SynthKind KType dr -> Just (SynthKind KType (KCoArr da db dr))
                _ -> Nothing
canonical sig entries g (TCoArrR a b r) =
    canonical sig entries g a >>=? \ka ->
        canonical sig entries g b >>=? \kb ->
            canonical sig entries (ECoerR a b : g) r >>=? \kr -> case (ka, kb, kr) of
                (SynthKind KType da, SynthKind KType db, SynthKind KType dr) -> Just (SynthKind KType (KCoArrR da db dr))
                _ -> Nothing
canonical sig entries g (TFam f as) =
    lookupAt sig f >>=? \(Found decl ld) -> case decl of
        MkFamilyDecl ks _ _ -> canonicalArgs sig entries g as ks [] >>=? \ka -> Just (SynthKind KType (KFamily ld ka))
        _ -> Nothing
canonical _ _ _ _ = Nothing

-- | Reflexive kind coercions inspect canonical kind syntax.
canonicalWfKind :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) (k :: Kind) -> Maybe (WfKind sig g k)
canonicalWfKind _ _ _ KType = Just WfKType
canonicalWfKind _ _ _ (KUnboxed _) = Nothing
canonicalWfKind _ _ _ (KTy (TPrim _)) = Just WfKPrimIndex
canonicalWfKind sig entries g (KTy a) =
    canonical sig entries g a >>=? \case
        SynthKind KType da -> Just (WfKTy da)
        _ -> Nothing
canonicalWfKind sig entries g (KFun m k1 k2) =
    canonical sig entries g m >>=? \case
        SynthKind (KTy TMatchability) dm ->
            canonicalWfKind sig entries g k1 >>=? \wk1 ->
                canonicalWfKind sig entries (EType k1 : g) k2 >>=? \wk2 ->
                    typeRetKindDec k2 >>=? \trk -> Just (WfKFun dm wk1 wk2 trk)
        _ -> Nothing
canonicalWfKind sig entries g (KCoFun t1 t2 k) =
    canonical sig entries g t1 >>=? \(SynthKind _ dt1) ->
        canonical sig entries g t2 >>=? \(SynthKind _ dt2) ->
            canonicalWfKind sig entries (ECoer t1 t2 : g) k >>=? \wk ->
                typeRetKindDec k >>=? \trk -> Just (WfKCoFun dt1 dt2 wk trk)

-- | Check a family head's arguments without expanding any equation.
canonicalArgs :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) (as :: List Ty) (ks :: List Kind) (env :: List Ty) -> Maybe (KArgs sig g as ks env)
canonicalArgs _ _ _ [] [] _ = Just KArgsNil
canonicalArgs sig entries g (a : as) (k : ks) env =
    canonical sig entries g a >>=? \(SynthKind j ka) ->
        eqKind (substParamsKind env k) j >>=? \Refl ->
            canonicalArgs sig entries g as ks (a : env) >>=? \rest -> Just (KArgsCons ka rest)
canonicalArgs _ _ _ _ _ _ = Nothing

allKind :: HasKind sig g mf (KTy TMatchability) -> WfKind sig g k -> SynthKind sig (EType k : g) a -> Maybe (SynthKind sig g (TAll tm mf k a))
allKind m wk (SynthKind KType a) = Just (SynthKind KType (KAll m wk a))
allKind _ _ _ = Nothing

-- | Substitute the checked argument into an open body's kinding derivation.
instKind ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (body :: Ty) (t :: Ty) ->
    HasKind sig g t k -> SynthKind sig g (TAll tm m k body) -> SynthKind sig g (instTy body t)
instKind sig g k body t kt (SynthKind _ (KAll _ _ hb)) =
    SynthKind
        KType
        ( kindSubst
            sig
            Zero
            (EType k : g)
            g
            (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
            (unreflect t)
            body
            (SZ (Is (EType k)) (HitType (Is t) kt))
            hb
        )

arrow :: HasKind sig g mf (KTy TMatchability) -> HasKind sig g mp (KTy TMultiplicity) -> SynthKind sig g a -> SynthKind sig g b -> Maybe (SynthKind sig g (TArr tm mf mp a b))
arrow m mp (SynthKind KType a) (SynthKind KType b) = Just (SynthKind KType (KArr m mp a b))
arrow m mp (SynthKind KType a) (SynthKind _ (KSolo kb)) = Just (SynthKind KType (KArrSolo m mp a kb))
arrow m mp (SynthKind KType a) (SynthKind _ KPrim) = Just (SynthKind KType (KArrPrim m mp a))
arrow _ _ _ _ = Nothing

stored :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> HasKind sig g t k -> SynthKind sig g t
stored sig g t h = case kindOfD sig g t h of Is k -> SynthKind k h

functionKind :: foreach (sig :: Sig) (g :: List Entry) (f :: Ty) -> SynthKind sig g (TApp f x) -> SynthKind sig g f
functionKind sig g f (SynthKind _ (KApp hf _ _)) = stored sig g f hf

-- | A typed matchable head already has its own kind, even when the argument lacks one.
projectFunction :: foreach (sig :: Sig) (g :: List Entry) (f :: Ty) -> MatchHead sig g f -> Maybe (SynthKind sig g (TApp f x)) -> Maybe (SynthKind sig g f)
projectFunction sig g f (MHTyped hf) _ = Just (stored sig g f hf)
projectFunction sig g f (MHRigid _) app = functionKind sig g f <$> app

argumentKind :: foreach (sig :: Sig) (g :: List Entry) (x :: Ty) -> SynthKind sig g (TApp f x) -> SynthKind sig g x
argumentKind sig g x (SynthKind _ (KApp _ hx _)) = stored sig g x hx

funDomain :: FunView t tm mp a b -> SynthKind sig g t -> SynthKind sig g a
funDomain view (SynthKind _ kt) = SynthKind KType (domainKind view kt)

funMultKind :: FunView t tm mp a b -> SynthKind sig g t -> SynthKind sig g mp
funMultKind view (SynthKind _ kt) = SynthKind (KTy TMultiplicity) (multKind view kt)

arrCodomain :: foreach (b :: Ty) -> SynthKind sig g (TArr tm m mp a b) -> SynthKind sig g b
arrCodomain b (SynthKind _ hk) = case hk of
    KArr _ _ _ kb -> SynthKind KType kb
    KArrSolo _ _ _ kf -> SynthKind (KUnboxed LiftedSoloRep) (KSolo kf)
    KArrPrim _ _ _ -> case b of TPrim p -> SynthKind (KUnboxed (primRep p)) KPrim

indexDomain :: foreach (a :: Ty) -> SynthKind sig g (TAll tm m (KTy a) b) -> SynthKind sig g a
indexDomain a (SynthKind _ (KAll _ wk _)) = case wk of
    WfKTy ka -> SynthKind KType ka
    WfKPrimIndex -> case a of TPrim p -> SynthKind (KUnboxed (primRep p)) KPrim

{- | Substitute the checked binder into the body's kind and its type.
An independent body can have a kind even if the binder has no inhabitant.
-}
instantiateBody ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) (en :: Entry) (b :: Ty) (q :: RArg) (e :: Expr) ->
    Maybe (Hit sig g q e en) -> Maybe (SynthKind sig (en : g) b) -> Maybe (SynthKind sig g (substTy Zero (cohEvidence q e) b))
instantiateBody sig entries g en b q e hit known = independent <|> checked
  where
    checked =
        hit >>=? \h ->
            (known <|> canonical sig entries (en : g) b) >>=? \(SynthKind k kb) ->
                Just (SynthKind (substKind Zero (cohEvidence q e) k) (kindSubst sig Zero (en : g) g q e b (SZ (Is en) h) kb))
    independent = case freshDecisionTy Zero b of
        Mentioned _ -> Nothing
        ProvenFresh p -> case lowerFresh b p of
            Refl -> case substShiftTy Zero (cohEvidence q e) (lowerTy b) of
                Refl -> canonical sig entries g (lowerTy b)

-- | Use the checked kind of a forall body or infer it in its own binder.
instantiateForall ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) (k :: Kind) (b :: Ty) (t :: Ty) ->
    Maybe (HasKind sig g t k) -> Maybe (SynthKind sig g (TAll tm m k b)) -> Maybe (SynthKind sig g (instTy b t))
instantiateForall sig entries g k b t kt whole =
    instantiateForallBody sig entries g k b t kt (whole >>=? \(SynthKind _ (KAll _ _ kb)) -> Just (SynthKind KType kb))

-- | Instantiate a forall body whose kind is given directly. The body need not have kind 'KType'.
instantiateForallBody ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) (k :: Kind) (b :: Ty) (t :: Ty) ->
    Maybe (HasKind sig g t k) -> Maybe (SynthKind sig (EType k : g) b) -> Maybe (SynthKind sig g (instTy b t))
instantiateForallBody sig entries g k b t kt known =
    instantiateBody
        sig
        entries
        g
        (EType k)
        b
        (RANom (replCo (termRepl (unreflect t))))
        (unreflect t)
        (HitType (Is t) <$> kt)
        known

-- | An inserted cast must also pass the checker's source representation check.
castTarget :: Maybe (SynthKind sig g src) -> Maybe (SynthKind sig g dst) -> Maybe (WfKind sig g (KTy dst))
castTarget src dst =
    src >>=? \(SynthKind k _) ->
        dst >>=? \(SynthKind j d) ->
            eqKind k j >>=? \Refl -> case j of
                KType -> Just (WfKTy d)
                KUnboxed _ -> case d of
                    KPrim -> Just WfKPrimIndex
                    _ -> Nothing
                _ -> Nothing

-- | Transport an index in the relevant context, including a primitive index.
castIndexKind ::
    foreach (g :: List Entry) (t :: Ty) (c :: RCo) ->
    HasKind sig g t (KTy a2) ->
    RCoHas sig g c (TAll tm1 m (KTy a) b) (TAll tm2 m2 (KTy a2) b2) ->
    Maybe (WfKind sig g (KTy a)) ->
    Maybe (HasKind sig g (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom c))))) (KTy a))
castIndexKind g t c kt d target =
    let source = unreflectTyping g t kt
        equality = relWkCo g (CSym (CKindDom (KCAllDom d)))
     in target >>=? \case
            WfKTy ka -> Just (KTm (TyCast source equality (relWkKind g ka)) Refl)
            WfKPrimIndex -> Just (KTm (TyCastPrim source equality) Refl)

-- | The application cast can target a concrete primitive under a raw local assumption.
castArgument :: HasType sig g e src -> RCoHas sig g c src dst -> Maybe (SynthKind sig g src) -> Maybe (SynthKind sig g dst) -> Maybe (HasType sig g (ECastR e c) dst)
castArgument de dc src dst =
    castTarget src dst >>=? \case
        WfKTy kd -> Just (TyCastR de dc kd)
        WfKPrimIndex -> Just (TyCastRPrim de dc)

domainAt :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) (f :: Ty) -> FunView f tm mp a b -> Maybe (SynthKind sig g f) -> Maybe (SynthKind sig g a)
domainAt sig entries g f view whole = case funParts f view of
    Is2 a _ -> (funDomain view <$> whole) <|> canonical sig entries g a

-- | Ordinary codomains keep their own kind. A retained codomain substitutes the term.
instantiateFun ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) (f :: Ty) ->
    FunView f tm mp a b ->
    foreach (e :: Expr) ->
    Maybe (SynthKind sig g f) -> (Maybe (SynthKind sig g a) -> Maybe (HasType sig g e a)) -> Maybe (SynthKind sig g (instTm b e))
instantiateFun sig entries g (TArr _ _ _ _ b) OrdinaryFun e whole _ = case substShiftTy Zero (termRepl e) b of
    Refl -> (arrCodomain b <$> whole) <|> canonical sig entries g b
instantiateFun sig entries g (TPi _ _ _ a b) RetainedFun e whole argument =
    let domain = (funDomain RetainedFun <$> whole) <|> canonical sig entries g a
        body = whole >>=? \(SynthKind _ (KPi _ _ _ kb)) -> Just (SynthKind KType kb)
     in instantiateBody sig entries g (ERet a) b (RANom (replCo (termRepl e))) e (HitRet (Is e) <$> argument domain) body

-- | Instantiate a nominal equality binder with its checked evidence.
instantiateNomCo ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) (a :: Ty) (z :: Ty) (b :: Ty) (c :: Co) ->
    CoHas sig g c a z -> Maybe (SynthKind sig g (TCoArr a z b)) -> Maybe (SynthKind sig g (instCo b c))
instantiateNomCo sig entries g a z b c dc whole =
    instantiateBody
        sig
        entries
        g
        (ECoer a z)
        b
        (RANom c)
        (replE (coerRepl c))
        (Just (HitCoer (Is c) dc))
        (whole >>=? \(SynthKind _ (KCoArr _ _ kb)) -> Just (SynthKind KType kb))

-- | Instantiate a representational equality binder with its checked evidence.
instantiateRepCo ::
    foreach (sig :: Sig) ->
    Entries ->
    foreach (g :: List Entry) (a :: Ty) (z :: Ty) (b :: Ty) (c :: RCo) ->
    RCoHas sig g c a z -> Maybe (SynthKind sig g (TCoArrR a z b)) -> Maybe (SynthKind sig g (instRCo b c))
instantiateRepCo sig entries g a z b c dc whole =
    instantiateBody
        sig
        entries
        g
        (ECoerR a z)
        b
        (RARep c)
        (replE (repRepl c))
        (Just (HitRep (Is c) dc))
        (whole >>=? \(SynthKind _ (KCoArrR _ _ kb)) -> Just (SynthKind KType kb))

-- | The input coercion and the demanded side of a constructor argument.
data NthOrigin sig g t where
    NthOrigin :: Is c -> CoHas sig g c a b -> End a b t -> NthOrigin sig g t

argOrigin :: foreach (sig :: Sig) (g :: List Entry) (i :: Nat) (cs :: List Co) (want :: Ty) -> CoArgs sig g cs as bs -> End as bs chosen -> Maybe (NthOrigin sig g want)
argOrigin _ _ _ [] _ CoArgsNil _ = Nothing
argOrigin sig g Zero (c : _) want (CoArgsCons h _) LeftEnd = case coEnds sig g c h of
    Is2 a _ -> eqTy a want >>=? \Refl -> Just (NthOrigin (Is c) h LeftEnd)
argOrigin sig g Zero (c : _) want (CoArgsCons h _) RightEnd = case coEnds sig g c h of
    Is2 _ b -> eqTy b want >>=? \Refl -> Just (NthOrigin (Is c) h RightEnd)
argOrigin sig g (Succ i) (_ : cs) want (CoArgsCons _ rest) LeftEnd = argOrigin sig g i cs want rest LeftEnd
argOrigin sig g (Succ i) (_ : cs) want (CoArgsCons _ rest) RightEnd = argOrigin sig g i cs want rest RightEnd

-- | Preserve the selected raw argument through symmetry and transitivity.
nthOrigin :: foreach (sig :: Sig) (g :: List Entry) (i :: Nat) (c :: Co) (want :: Ty) -> CoHas sig g c a b -> End a b chosen -> Maybe (NthOrigin sig g want)
nthOrigin sig g i (CoSym c) want (CSym h) end = nthOrigin sig g i c want h (reverseEnd end)
nthOrigin sig g i (CoTrans c _) want (CTrans h _) LeftEnd = nthOrigin sig g i c want h LeftEnd
nthOrigin sig g i (CoTrans _ c) want (CTrans _ h) RightEnd = nthOrigin sig g i c want h RightEnd
nthOrigin sig g i (CoCon _ cs) want (CCon hs _ _) LeftEnd = argOrigin sig g i cs want hs LeftEnd
nthOrigin sig g i (CoCon _ cs) want (CCon hs _ _) RightEnd = argOrigin sig g i cs want hs RightEnd
nthOrigin sig g i (CoPro _ _ _ cs) want (CPro hs _ _) LeftEnd = argOrigin sig g i cs want hs LeftEnd
nthOrigin sig g i (CoPro _ _ _ cs) want (CPro hs _ _) RightEnd = argOrigin sig g i cs want hs RightEnd
nthOrigin _ _ _ _ _ _ _ = Nothing

{- Note [The source of a projected coercion]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A projection may demand one argument while a sibling has no kind.
'nthOrigin' returns the source coercion for the declaration checker.
'originKind' follows that same path inside the recursive kind extractor.
Matching the argument list there keeps the recursive call on a visible subterm.
-}

-- | Follow the source syntax so recursive endpoint demands decrease on a real coercion child.
originKind :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) (i :: Nat) (c :: Co) (want :: Ty) -> CoHas sig g c a b -> End a b chosen -> Maybe (SynthKind sig g want)
originKind sig entries ws g i (CoSym c) want (CSym h) end = originKind sig entries ws g i c want h (reverseEnd end)
originKind sig entries ws g i (CoTrans c _) want (CTrans h _) LeftEnd = originKind sig entries ws g i c want h LeftEnd
originKind sig entries ws g i (CoTrans _ c) want (CTrans _ h) RightEnd = originKind sig entries ws g i c want h RightEnd
originKind sig entries ws g i (CoCon _ cs) want (CCon hs _ _) LeftEnd = argKindAt sig entries ws g i cs want hs LeftEnd
originKind sig entries ws g i (CoCon _ cs) want (CCon hs _ _) RightEnd = argKindAt sig entries ws g i cs want hs RightEnd
originKind sig entries ws g i (CoPro _ _ _ cs) want (CPro hs _ _) LeftEnd = argKindAt sig entries ws g i cs want hs LeftEnd
originKind sig entries ws g i (CoPro _ _ _ cs) want (CPro hs _ _) RightEnd = argKindAt sig entries ws g i cs want hs RightEnd
originKind _ _ _ _ _ _ _ _ _ = Nothing

argKindAt :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) (i :: Nat) (cs :: List Co) (want :: Ty) -> CoArgs sig g cs as bs -> End as bs chosen -> Maybe (SynthKind sig g want)
argKindAt _ _ _ _ _ [] _ CoArgsNil _ = Nothing
argKindAt sig entries ws g Zero (c : _) want (CoArgsCons h _) LeftEnd = case coEnds sig g c h of
    Is2 a _ -> eqTy a want >>=? \Refl -> nominalEnd sig entries ws g c h LeftEnd
argKindAt sig entries ws g Zero (c : _) want (CoArgsCons h _) RightEnd = case coEnds sig g c h of
    Is2 _ b -> eqTy b want >>=? \Refl -> nominalEnd sig entries ws g c h RightEnd
argKindAt sig entries ws g (Succ i) (_ : cs) want (CoArgsCons _ hs) LeftEnd = argKindAt sig entries ws g i cs want hs LeftEnd
argKindAt sig entries ws g (Succ i) (_ : cs) want (CoArgsCons _ hs) RightEnd = argKindAt sig entries ws g i cs want hs RightEnd

algDeclParams :: AlgDecl decl ks cs -> declParams decl :~: ks
algDeclParams AlgInd = Refl
algDeclParams AlgCo = Refl

algVal :: foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is2 ks cs
algVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of MkDecl ks cs -> Is2 ks cs
        AlgCo -> case decl of MkCoDecl ks cs -> Is2 ks cs

{- | Instantiate a declared slot against the requested datatype's arguments.
The prefix evidence describes the supplied fields before any cast pushes.
-}
fromField ::
    foreach (sig :: Sig) (g :: List Entry) (src :: Ty) (u :: Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (want :: Ty) ->
    WfSig sig ->
    tConSpine src :~: IsConSpine d ts1 ->
    tConSpine u :~: IsConSpine d ts ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    SlotAt slots k f r ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts1)) ->
    Maybe (SynthKind sig g u) ->
    Maybe (SynthKind sig g want)
fromField sig g src u xs kos es want ws left side ldAlg@(LookupAlg ld alg) lc sa ok wrapped = case isConSpineVal (tConSpine src) left of
    Is2 _ ts1 -> case isConSpineVal (tConSpine u) side of
        Is2 _ ts -> case algVal sig ldAlg of
            Is2 ks _ ->
                wrapped >>=? \case
                    SynthKind KType hk -> fieldKind sig g ts (tyArgs (revTys ts1)) xs kos es want ws ldAlg lc sa (kindToKArgs u (algDeclParams alg) (Is ks) ld hk side) ok >>=? \(FieldKind kw) -> Just (stored sig g want kw)
                    _ -> Nothing

-- | Transport the checked prefix through the earlier slot projections under its actual local context.
rightField ::
    foreach (sig :: Sig) (g :: List Entry) (src :: Ty) (dst :: Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (want :: Ty) ->
    WfSig sig ->
    tConSpine src :~: IsConSpine d as ->
    tConSpine dst :~: IsConSpine d bs ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    SlotAt slots k f r ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys as)) ->
    Maybe (SynthKind sig g src) ->
    Maybe (SynthKind sig g dst) ->
    (Is slots -> Is as -> Is bs -> Project sig g slots) ->
    Maybe (SynthKind sig g want)
rightField sig g src dst xs kos es want ws le re ldAlg@(LookupAlg ld alg) lc sa ok source target project = case isConSpineVal (tConSpine src) le of
    Is2 _ as -> case isConSpineVal (tConSpine dst) re of
        Is2 _ bs -> case algVal sig ldAlg of
            Is2 ks cs -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    target >>=? \case
                        SynthKind KType hr ->
                            let sourceArgs :: Maybe (KArgs sig g as ks [])
                                sourceArgs = case eqTy src dst of
                                    Just Refl -> Just (kindToKArgs src (algDeclParams alg) (Is ks) ld hr le)
                                    Nothing ->
                                        source >>=? \case
                                            SynthKind KType hl -> Just (kindToKArgs src (algDeclParams alg) (Is ks) ld hl le)
                                            _ -> Nothing
                             in rightFieldKind sig g as bs xs kos es want ws ldAlg lc sa sourceArgs (kindToKArgs dst (algDeclParams alg) (Is ks) ld hr re) ok (project (Is slots) (Is as) (Is bs)) >>=? \(FieldKind kw) -> Just (stored sig g want kw)
                        _ -> Nothing

-- | Invert the checked applications that follow the requested function head.
spineHead :: foreach (sig :: Sig) (g :: List Entry) (f :: Ty) (ts :: List Ty) -> SynthKind sig g (applyTyArgs f ts) -> SynthKind sig g f
spineHead _ _ _ [] h = h
spineHead sig g f (a : as) h = functionKind sig g f (spineHead sig g (TApp f a) as h)

-- | Select one kind from a checked curried application, including an unsaturated one.
spineArg :: foreach (sig :: Sig) (g :: List Entry) (f :: Ty) (ts :: List Ty) -> Lookup ts i a -> SynthKind sig g (applyTyArgs f ts) -> SynthKind sig g a
spineArg sig g f (a : as) LHere h = argumentKind sig g a (spineHead sig g (TApp f a) as h)
spineArg sig g f (a : as) (LThere l) h = spineArg sig g (TApp f a) as l h
spineArg _ _ _ [] l _ = case l of {}

-- | Read the exact field kind from a checked promoted constructor.
promotedArg :: foreach (sig :: Sig) (g :: List Entry) (fs :: List Ty) -> Lookup fs i a -> KFields sig g fs ts env -> SynthKind sig g a
promotedArg sig g (a : _) LHere (KFieldsCons h _) = stored sig g a h
promotedArg sig g (_ : fs) (LThere l) (KFieldsCons _ hs) = promotedArg sig g fs l hs
promotedArg _ _ [] l _ = case l of {}

{- | Follow a projected local equality to the endpoint kind stored in the checked context.
Symmetry changes the selected side. Transitivity skips the other proof.
-}
localEnd :: foreach (sig :: Sig) (g :: List Entry) -> WfCtx sig g -> foreach (c :: Co) (t :: Ty) -> CoHas sig g c a b -> End a b t -> Maybe (SynthKind sig g t)
localEnd sig g wg (CoVar _) t (CVar l) LeftEnd = case lookupEntryWf sig g wg l of
    NomEntry ka _ -> Just (stored sig g t ka)
localEnd sig g wg (CoVar _) t (CVar l) RightEnd = case lookupEntryWf sig g wg l of
    NomEntry _ kb -> Just (stored sig g t kb)
localEnd sig g wg (CoSym c) t (CSym h) end = localEnd sig g wg c t h (reverseEnd end)
localEnd sig g wg (CoTrans c _) t (CTrans h _) LeftEnd = localEnd sig g wg c t h LeftEnd
localEnd sig g wg (CoTrans _ c) t (CTrans _ h) RightEnd = localEnd sig g wg c t h RightEnd
localEnd sig g wg (CoNth _ c) _ (CNthCon h le _ l _) LeftEnd = case coEnds sig g c h of
    Is2 u _ ->
        localEnd sig g wg c u h LeftEnd >>=? \whole -> case isConSpineVal (tConSpine u) le of
            Is2 d ts -> case tConSpineSound u le of Refl -> Just (spineArg sig g (TCon d) ts l whole)
localEnd sig g wg (CoNth _ c) _ (CNthCon h _ re _ l) RightEnd = case coEnds sig g c h of
    Is2 _ u ->
        localEnd sig g wg c u h RightEnd >>=? \whole -> case isConSpineVal (tConSpine u) re of
            Is2 d ts -> case tConSpineSound u re of Refl -> Just (spineArg sig g (TCon d) ts l whole)
localEnd sig g wg (CoNth _ c) _ (CNthPro h l _) LeftEnd = case coEnds sig g c h of
    Is2 u@(TPro _ _ _ fs) _ -> localEnd sig g wg c u h LeftEnd >>=? \(SynthKind _ (KPro _ _ _ _ hs)) -> Just (promotedArg sig g fs l hs)
localEnd sig g wg (CoNth _ c) _ (CNthPro h _ l) RightEnd = case coEnds sig g c h of
    Is2 _ u@(TPro _ _ _ fs) -> localEnd sig g wg c u h RightEnd >>=? \(SynthKind _ (KPro _ _ _ _ hs)) -> Just (promotedArg sig g fs l hs)
localEnd _ _ _ _ _ _ _ = Nothing

-- | A projection requests one argument of the spine, even when another argument lacks a kind.
projectSpine :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) (u :: Ty) -> tConSpine u :~: IsConSpine d ts -> Lookup ts i a -> Maybe (SynthKind sig g u) -> Maybe (SynthKind sig g a)
projectSpine sig entries g u eq l whole = case isConSpineVal (tConSpine u) eq of
    Is2 d ts -> case tConSpineSound u eq of
        Refl ->
            (spineArg sig g (TCon d) ts l <$> whole) <|> case lookupVal ts l of
                Is a -> canonical sig entries g a

-- | Recover a field kind from a checked promoted constructor or its canonical type.
projectPromoted :: foreach (sig :: Sig) -> Entries -> foreach (g :: List Entry) (fs :: List Ty) -> Lookup fs i a -> Maybe (SynthKind sig g (TPro d j ts fs)) -> Maybe (SynthKind sig g a)
projectPromoted sig entries g fs l whole =
    (whole >>=? \(SynthKind _ (KPro _ _ _ _ hs)) -> Just (promotedArg sig g fs l hs)) <|> case lookupVal fs l of
        Is a -> canonical sig entries g a

-- | Apply the selected constructor arguments in declaration order.
nomSpine ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) (cs :: List Co) ->
    CoArgs sig g cs as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
nomSpine _ _ _ _ [] CoArgsNil _ kf LeftEnd = Just kf
nomSpine _ _ _ _ [] CoArgsNil _ kf RightEnd = Just kf
nomSpine sig entries ws g (c : cs) (CoArgsCons h rest) f kf LeftEnd = case coEnds sig g c h of
    Is2 a _ -> nominalEnd sig entries ws g c h LeftEnd >>=? appKind a kf >>=? \k -> nomSpine sig entries ws g cs rest (TApp f a) k LeftEnd
nomSpine sig entries ws g (c : cs) (CoArgsCons h rest) f kf RightEnd = case coEnds sig g c h of
    Is2 _ b -> nominalEnd sig entries ws g c h RightEnd >>=? appKind b kf >>=? \k -> nomSpine sig entries ws g cs rest (TApp f b) k RightEnd

-- | Apply the selected constructor arguments in declaration order.
repSpine ::
    foreach (sig :: Sig) ->
    Entries ->
    Maybe (WfSig sig) ->
    foreach (g :: List Entry) (cs :: List RArg) ->
    RCoArgs sig g cs rs as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
repSpine _ _ _ _ [] RCoArgsNil _ kf LeftEnd = Just kf
repSpine _ _ _ _ [] RCoArgsNil _ kf RightEnd = Just kf
repSpine sig entries ws g (RANom c : cs) (RCoArgsNom h rest) f kf LeftEnd = case coEnds sig g c h of
    Is2 a _ -> nominalEnd sig entries ws g c h LeftEnd >>=? appKind a kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g (RANom c : cs) (RCoArgsNom h rest) f kf RightEnd = case coEnds sig g c h of
    Is2 _ b -> nominalEnd sig entries ws g c h RightEnd >>=? appKind b kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f b) k RightEnd
repSpine sig entries ws g (RARep c : cs) (RCoArgsRep h rest) f kf LeftEnd = case rcoEnds sig g c h of
    Is2 a _ -> repEnd sig entries ws g c h LeftEnd >>=? appKind a kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g (RARep c : cs) (RCoArgsRep h rest) f kf RightEnd = case rcoEnds sig g c h of
    Is2 _ b -> repEnd sig entries ws g c h RightEnd >>=? appKind b kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f b) k RightEnd
repSpine sig entries ws g (RAPhant a _ : cs) (RCoArgsPhant rest) f kf LeftEnd = canonical sig entries g a >>=? appKind a kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f a) k LeftEnd
repSpine sig entries ws g (RAPhant _ b : cs) (RCoArgsPhant rest) f kf RightEnd = canonical sig entries g b >>=? appKind b kf >>=? \k -> repSpine sig entries ws g cs rest (TApp f b) k RightEnd

-- | Recover a kind coercion endpoint's well-formedness from its demanded premises.
kcoEnd :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) (kco :: KCo) -> KCoHas sig g kco k1 k2 -> End k1 k2 out -> Maybe (WfKind sig g out)
kcoEnd sig entries _ g (KCoRefl k) (KCRefl _) end = canonicalWfKind sig entries g k >>=? \wk -> Just (choose end wk wk)
kcoEnd sig entries ws g (KCoSym kc) (KCSym d) end = kcoEnd sig entries ws g kc d (reverseEnd end)
kcoEnd sig entries ws g (KCoTrans a _) (KCTrans da _) LeftEnd = kcoEnd sig entries ws g a da LeftEnd
kcoEnd sig entries ws g (KCoTrans _ b) (KCTrans _ db) RightEnd = kcoEnd sig entries ws g b db RightEnd
kcoEnd _ _ _ _ (KCoTy _) (KCTy wk1 _ _) LeftEnd = Just wk1
kcoEnd _ _ _ _ (KCoTy _) (KCTy _ wk2 _) RightEnd = Just wk2
kcoEnd _ _ _ _ (KCoFunK _ _ _) (KCFun _ _ km1 _ _ wk1 _ wkb1 _ trk1 _ _) LeftEnd = Just (WfKFun km1 wk1 wkb1 trk1)
kcoEnd sig _ _ g (KCoFunK _ kc1 kc2) (KCFun skt _ _ km2 d1 wk1 wk2 _ wkb2 _ trk2 d2) RightEnd = case kcoEnds sig g kc1 d1 of
    Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) kc2 d2 of
        Is2 _ k2b -> Just (WfKFun km2 wk2 (adjustFunBodyWfKind sig g k1a k2a kc1 k2b skt wk1 d1 wkb2) (typeRetKindAdjust k1a kc1 k2b trk2))
kcoEnd _ _ _ _ (KCoCoFun _ _ _) (KCCoFun kt1 ks1 _ _ wkb1 _ trk1 _ _ _ _ _) LeftEnd = Just (WfKCoFun kt1 ks1 wkb1 trk1)
kcoEnd sig _ _ g (KCoCoFun e1 e2 kc) (KCCoFun _ _ kt2 ks2 _ wkb2 _ trk2 d1 d2 dk _) RightEnd = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case kcoEnds sig (ECoer t1 s1 : g) kc dk of
            Is2 _ kb2 ->
                Just
                    ( WfKCoFun
                        kt2
                        ks2
                        (adjustCoFunBodyWfKind sig g t1 s1 t2 s2 e1 e2 kb2 d1 d2 wkb2)
                        (typeRetKindInstCo kb2 (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))) trk2)
                    )
kcoEnd sig entries ws g (KCoAllDom rco) (KCAllDom d) LeftEnd = repEnd sig entries ws g rco d LeftEnd >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk
kcoEnd sig entries ws g (KCoAllDom rco) (KCAllDom d) RightEnd = repEnd sig entries ws g rco d RightEnd >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk

-- | Recover a nominal endpoint kind from its demanded premises.
nominalEnd :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) (co :: Co) -> CoHas sig g co t u -> End t u out -> Maybe (SynthKind sig g out)
nominalEnd sig entries ws g (CoCon d cs) (CCon ds _ _) LeftEnd = canonical sig entries g (TCon d) >>=? \kf -> nomSpine sig entries ws g cs ds (TCon d) kf LeftEnd
nominalEnd sig entries ws g (CoCon d cs) (CCon ds _ _) RightEnd = canonical sig entries g (TCon d) >>=? \kf -> nomSpine sig entries ws g cs ds (TCon d) kf RightEnd
nominalEnd sig entries _ g (CoRefl t) (CRefl _) end = canonical sig entries g t >>=? \k -> Just (choose end k k)
nominalEnd sig entries ws g (CoSym c) (CSym d) end = nominalEnd sig entries ws g c d (reverseEnd end)
nominalEnd sig entries ws g (CoTrans a _) (CTrans da _) LeftEnd = nominalEnd sig entries ws g a da LeftEnd
nominalEnd sig entries ws g (CoTrans _ b) (CTrans _ db) RightEnd = nominalEnd sig entries ws g b db RightEnd
nominalEnd sig _ (Just ws) g (CoFamily f _ ts _) (CFamily ld li ka _) end = lifted end <$> familyKinds sig g f ts ws ld li ka
nominalEnd _ _ _ _ (CoFamilyCong _ _) (CFamilyCong ld _ a b) end = Just (lifted end (EndKinds (KFamily ld a) (KFamily ld b)))
nominalEnd sig entries ws g (CoAppL c) (CAppL l _ d) LeftEnd = case coEnds sig g c d of
    Is2 (TApp z _) _ -> projectFunction sig g z l (nominalEnd sig entries ws g c d LeftEnd)
nominalEnd sig entries ws g (CoAppL c) (CAppL _ r d) RightEnd = case coEnds sig g c d of
    Is2 _ (TApp z _) -> projectFunction sig g z r (nominalEnd sig entries ws g c d RightEnd)
nominalEnd sig entries ws g (CoAppR c) (CAppR _ _ d) LeftEnd = case coEnds sig g c d of
    Is2 (TApp _ z) _ -> argumentKind sig g z <$> nominalEnd sig entries ws g c d LeftEnd
nominalEnd sig entries ws g (CoAppR c) (CAppR _ _ d) RightEnd = case coEnds sig g c d of
    Is2 _ (TApp _ z) -> argumentKind sig g z <$> nominalEnd sig entries ws g c d RightEnd
nominalEnd sig _ _ g c@(CoApp _ _) d@(CApp _ _ l _) LeftEnd = case coEnds sig g c d of Is2 t _ -> Just (stored sig g t l)
nominalEnd sig _ _ g c@(CoCApp _ _ _) d@(CCApp _ l _) LeftEnd = case coEnds sig g c d of Is2 t _ -> Just (stored sig g t l)
nominalEnd sig entries ws g (CoMultMul c1 c2) (CMultMul d1 d2) LeftEnd =
    nominalEnd sig entries ws g c1 d1 LeftEnd >>=? \case
        SynthKind (KTy TMultiplicity) k1 ->
            nominalEnd sig entries ws g c2 d2 LeftEnd >>=? \case
                SynthKind (KTy TMultiplicity) k2 -> Just (SynthKind (KTy TMultiplicity) (KMultMul k1 k2))
                _ -> Nothing
        _ -> Nothing
nominalEnd sig entries ws g (CoMultMul c1 c2) (CMultMul d1 d2) RightEnd =
    nominalEnd sig entries ws g c1 d1 RightEnd >>=? \case
        SynthKind (KTy TMultiplicity) k1 ->
            nominalEnd sig entries ws g c2 d2 RightEnd >>=? \case
                SynthKind (KTy TMultiplicity) k2 -> Just (SynthKind (KTy TMultiplicity) (KMultMul k1 k2))
                _ -> Nothing
        _ -> Nothing
nominalEnd sig entries ws g (CoSelMult c) (CSelMult view _ d) LeftEnd = funMultKind view <$> nominalEnd sig entries ws g c d LeftEnd
nominalEnd sig entries ws g (CoSelMult c) (CSelMult _ view d) RightEnd = funMultKind view <$> nominalEnd sig entries ws g c d RightEnd
nominalEnd sig entries ws g (CoSelMultR c) (CSelMultR view _ d) LeftEnd = funMultKind view <$> repEnd sig entries ws g c d LeftEnd
nominalEnd sig entries ws g (CoSelMultR c) (CSelMultR _ view d) RightEnd = funMultKind view <$> repEnd sig entries ws g c d RightEnd
nominalEnd sig entries ws g (CoArr _ _ cpi a b) (CArr m dcpi da db) LeftEnd =
    nominalEnd sig entries ws g cpi dcpi LeftEnd >>=? \case
        SynthKind (KTy TMultiplicity) kmp -> nominalEnd sig entries ws g a da LeftEnd >>=? \ka -> nominalEnd sig entries ws g b db LeftEnd >>=? arrow m kmp ka
        _ -> Nothing
nominalEnd sig entries ws g (CoAll _ _ k c) (CAll m wk d) LeftEnd = nominalEnd sig entries ws (EType k : g) c d LeftEnd >>=? allKind m wk
nominalEnd sig entries ws g (CoInst c arg) (CInst d darg kt1 _) LeftEnd = case coEnds sig g c d of
    Is2 (TAll _ _ k body) _ -> case coEnds sig g arg darg of
        Is2 t1 _ -> instantiateForall sig entries g k body t1 (Just kt1) (nominalEnd sig entries ws g c d LeftEnd)
nominalEnd sig entries ws g (CoInstR c arg) (CInstR d darg kt1 _) LeftEnd = case coEnds sig g c d of
    Is2 f@(TPi _ _ _ a1 _) _ -> case coEnds sig g arg darg of
        Is2 t1 _ -> instantiateFun sig entries g f RetainedFun (unreflect t1) (nominalEnd sig entries ws g c d LeftEnd) (endTerm sig g arg t1 a1 darg kt1 LeftEnd)
nominalEnd sig entries ws g (CoCoInst c c1 _) (CCoInst d d1 _) LeftEnd = case coEnds sig g c d of
    Is2 (TCoArr a z b) _ -> instantiateNomCo sig entries g a z b c1 d1 (nominalEnd sig entries ws g c d LeftEnd)
nominalEnd sig _ _ g c@(CoApp _ _) d@(CApp _ _ _ r) RightEnd = case coEnds sig g c d of Is2 _ t -> Just (stored sig g t r)
nominalEnd sig _ _ g c@(CoCApp _ _ _) d@(CCApp _ _ r) RightEnd = case coEnds sig g c d of Is2 _ t -> Just (stored sig g t r)
nominalEnd sig entries ws g (CoArr _ _ cpi a b) (CArr m dcpi da db) RightEnd =
    nominalEnd sig entries ws g cpi dcpi RightEnd >>=? \case
        SynthKind (KTy TMultiplicity) kmp -> nominalEnd sig entries ws g a da RightEnd >>=? \ka -> nominalEnd sig entries ws g b db RightEnd >>=? arrow m kmp ka
        _ -> Nothing
nominalEnd sig entries ws g (CoAll _ _ k c) (CAll m wk d) RightEnd = nominalEnd sig entries ws (EType k : g) c d RightEnd >>=? allKind m wk
nominalEnd sig entries ws g (CoInst c arg) (CInst d darg _ kt2) RightEnd = case coEnds sig g c d of
    Is2 _ (TAll _ _ k body) -> case coEnds sig g arg darg of
        Is2 _ t2 -> instantiateForall sig entries g k body t2 (Just kt2) (nominalEnd sig entries ws g c d RightEnd)
nominalEnd sig entries ws g (CoInstR c arg) (CInstR d darg _ kt2) RightEnd = case coEnds sig g c d of
    Is2 _ f@(TPi _ _ _ a2 _) -> case coEnds sig g arg darg of
        Is2 _ t2 -> instantiateFun sig entries g f RetainedFun (unreflect t2) (nominalEnd sig entries ws g c d RightEnd) (endTerm sig g arg t2 a2 darg kt2 RightEnd)
nominalEnd sig entries ws g (CoCoInst c _ c2) (CCoInst d _ d2) RightEnd = case coEnds sig g c d of
    Is2 _ (TCoArr a z b) -> instantiateNomCo sig entries g a z b c2 d2 (nominalEnd sig entries ws g c d RightEnd)
nominalEnd _ _ _ _ (CoExists _ _) (CExists _ (KAll _ wk a) (KAll _ wj b)) end = Just (lifted end (EndKinds (KExists wk a) (KExists wj b)))
nominalEnd _ _ _ _ (CoAllD _ _ _ _) (CAllD _ _ km1 _ _ wk1 _ kb1 _ _) LeftEnd = Just (SynthKind KType (KAll km1 wk1 kb1))
nominalEnd sig _ _ g (CoAllD _ _ kco cb) (CAllD skt _ _ km2 dk wk1 wk2 _ kb2 db) RightEnd = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
        Is2 _ b2 -> Just (SynthKind KType (KAll km2 wk2 (adjustAllBodyKind sig g k1 k2 kco b2 skt wk1 dk kb2)))
nominalEnd sig _ _ g (CoGReflFun h _) (CGReflFun (KCast _ kh _)) LeftEnd = Just (stored sig g h kh)
nominalEnd sig _ _ g (CoGReflFun h c) (CGReflFun kt) RightEnd = Just (stored sig g (TCast h c) kt)
nominalEnd sig _ _ g (CoGRefl t _) (CGRefl kt _ _) LeftEnd = Just (stored sig g t kt)
nominalEnd sig _ _ g (CoPi tm vl _ mp a c) (CPi _ kmp ka kb _ d) LeftEnd = case coEnds sig (ERet a : g) c d of
    Is2 b _ -> Just (SynthKind KType (retainedKind sig g tm vl mp a b kmp ka kb))
nominalEnd sig _ _ g (CoPiD tm vl _ cpi c c2) (CPiD _ dcpi kmp1 _ dc ka _ kb _ d) LeftEnd = case coEnds sig g cpi dcpi of
    Is2 mp1 _ -> case coEnds sig g c dc of
        Is2 a _ -> case coEnds sig (ERet a : g) c2 d of
            Is2 b _ -> Just (SynthKind KType (retainedKind sig g tm vl mp1 a b kmp1 ka kb))
nominalEnd _ _ _ _ (CoCoArr _ _ _) (CCoArr kt1 ks1 _ _ kb1 _ _ _ _ _) LeftEnd = Just (SynthKind KType (KCoArr kt1 ks1 kb1))
nominalEnd sig entries ws g (CoPiDom c) (CPiDom d) LeftEnd = funDomain RetainedFun <$> nominalEnd sig entries ws g c d LeftEnd
nominalEnd sig entries ws g (CoDom c) (CDom view _ d) LeftEnd = funDomain view <$> nominalEnd sig entries ws g c d LeftEnd
nominalEnd sig entries ws g (CoCod c) (CCod d) LeftEnd = case coEnds sig g c d of
    Is2 (TArr _ _ _ _ b) _ -> arrCodomain b <$> nominalEnd sig entries ws g c d LeftEnd
nominalEnd sig entries ws g (CoKindDom kco) (CKindDom dk) LeftEnd = case kcoEnds sig g kco dk of
    Is2 (KTy a) _ ->
        kcoEnd sig entries ws g kco dk LeftEnd >>=? \case
            WfKTy ka -> Just (SynthKind KType ka)
            WfKPrimIndex -> case a of TPrim p -> Just (SynthKind (KUnboxed (primRep p)) KPrim)
nominalEnd sig entries ws g (CoCoArrL c) (CCoArrL d) LeftEnd = case rcoEnds sig g c d of
    Is2 (TCoArr t _ _) _ -> repEnd sig entries ws g c d LeftEnd >>=? \(SynthKind _ (KCoArr kt _ _)) -> Just (stored sig g t kt)
nominalEnd sig entries ws g (CoCoArrR c) (CCoArrR d) LeftEnd = case rcoEnds sig g c d of
    Is2 (TCoArr _ t _) _ -> repEnd sig entries ws g c d LeftEnd >>=? \(SynthKind _ (KCoArr _ kt _)) -> Just (stored sig g t kt)
nominalEnd sig _ _ g (CoPi tm _ vr mp a c) (CPi _ kmp ka _ kb d) RightEnd = case coEnds sig (ERet a : g) c d of
    Is2 _ b -> Just (SynthKind KType (retainedKind sig g tm vr mp a b kmp ka kb))
nominalEnd sig _ _ g (CoPiD tm _ vr cpi c c2) (CPiD _ dcpi _ kmp2 dc ka ka' _ kb d) RightEnd = case coEnds sig g cpi dcpi of
    Is2 _ mp2 -> case coEnds sig g c dc of
        Is2 a a' -> case coEnds sig (ERet a : g) c2 d of
            Is2 _ b -> Just (SynthKind KType (retainedKind sig g tm vr mp2 a' (instTm (shiftTy (Succ Zero) b) (ECast (EVar Zero) (CoSym (shiftCo Zero c)))) kmp2 ka' (castBodyKind sig g a a' c b dc ka kb)))
nominalEnd sig _ _ g (CoCoArr e1 e2 b) (CCoArr _ _ kt2 ks2 _ kb2 d1 d2 db _) RightEnd = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) b db of
            Is2 _ b2 -> Just (SynthKind KType (KCoArr kt2 ks2 (castCoArrBodyKind sig g t1 s1 t2 s2 e1 e2 b2 d1 d2 kb2)))
nominalEnd sig entries ws g (CoPiDom c) (CPiDom d) RightEnd = funDomain RetainedFun <$> nominalEnd sig entries ws g c d RightEnd
nominalEnd sig entries ws g (CoDom c) (CDom _ view d) RightEnd = funDomain view <$> nominalEnd sig entries ws g c d RightEnd
nominalEnd sig entries ws g (CoCod c) (CCod d) RightEnd = case coEnds sig g c d of
    Is2 _ (TArr _ _ _ _ b) -> arrCodomain b <$> nominalEnd sig entries ws g c d RightEnd
nominalEnd sig entries ws g (CoKindDom kco) (CKindDom dk) RightEnd = case kcoEnds sig g kco dk of
    Is2 _ (KTy a) ->
        kcoEnd sig entries ws g kco dk RightEnd >>=? \case
            WfKTy ka -> Just (SynthKind KType ka)
            WfKPrimIndex -> case a of TPrim p -> Just (SynthKind (KUnboxed (primRep p)) KPrim)
nominalEnd sig entries ws g (CoCoArrL c) (CCoArrL d) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TCoArr t _ _) -> repEnd sig entries ws g c d RightEnd >>=? \(SynthKind _ (KCoArr kt _ _)) -> Just (stored sig g t kt)
nominalEnd sig entries ws g (CoCoArrR c) (CCoArrR d) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TCoArr _ t _) -> repEnd sig entries ws g c d RightEnd >>=? \(SynthKind _ (KCoArr _ kt _)) -> Just (stored sig g t kt)
nominalEnd sig entries ws g (CoNth i c) (CNthCon d eq _ l _) LeftEnd = case coEnds sig g c d of
    Is2 u _ -> case isConSpineVal (tConSpine u) eq of
        Is2 _ ts -> case lookupVal ts l of
            Is want -> originKind sig entries ws g i c want d LeftEnd <|> projectSpine sig entries g u eq l (nominalEnd sig entries ws g c d LeftEnd)
nominalEnd sig entries ws g (CoNth i c) (CNthCon d _ eq _ l) RightEnd = case coEnds sig g c d of
    Is2 _ u -> case isConSpineVal (tConSpine u) eq of
        Is2 _ ts -> case lookupVal ts l of
            Is want -> originKind sig entries ws g i c want d RightEnd <|> projectSpine sig entries g u eq l (nominalEnd sig entries ws g c d RightEnd)
nominalEnd sig entries ws g (CoNth i c) (CNthPro d l _) LeftEnd = case coEnds sig g c d of
    Is2 (TPro _ _ _ fs) _ -> case lookupVal fs l of
        Is want -> originKind sig entries ws g i c want d LeftEnd <|> projectPromoted sig entries g fs l (nominalEnd sig entries ws g c d LeftEnd)
nominalEnd sig entries ws g (CoNth i c) (CNthPro d _ l) RightEnd = case coEnds sig g c d of
    Is2 _ (TPro _ _ _ fs) -> case lookupVal fs l of
        Is want -> originKind sig entries ws g i c want d RightEnd <|> projectPromoted sig entries g fs l (nominalEnd sig entries ws g c d RightEnd)
nominalEnd sig entries (Just ws) g c@(CoFieldR _ _ xs kos es operand) h@(CFieldR d le _ ld lc _ sa ok _ _) LeftEnd = case rcoEnds sig g operand d of
    Is2 l _ -> case coEnds sig g c h of
        Is2 want _ -> fromField sig g l l xs kos es want ws le le ld lc sa ok (repEnd sig entries (Just ws) g operand d LeftEnd)
nominalEnd sig entries (Just ws) g c@(CoFieldR j _ xs kos es operand) h@(CFieldR d le re ld lc sl sa ok _ _) RightEnd = case rcoEnds sig g operand d of
    Is2 l r -> case coEnds sig g c h of
        Is2 _ want ->
            rightField
                sig
                g
                l
                r
                xs
                kos
                es
                want
                ws
                le
                re
                ld
                lc
                sa
                ok
                (repEnd sig entries (Just ws) g operand d LeftEnd)
                (repEnd sig entries (Just ws) g operand d RightEnd)
                (\(Is slots) (Is as) (Is bs) -> repProjection slots j operand as bs xs kos es d le re ld lc sl ok)
nominalEnd sig _ _ g c@(CoCase _ _ _ _) d@(CCase _ _ _ l _) LeftEnd = case coEnds sig g c d of
    Is2 (TTm e) _ -> case typeOfD sig (relCtx g) e l of Is t -> Just (SynthKind (KTy t) (KTm l Refl))
nominalEnd sig _ _ g c@(CoCase _ _ _ _) d@(CCase _ _ _ _ r) RightEnd = case coEnds sig g c d of
    Is2 _ (TTm e) -> case typeOfD sig (relCtx g) e r of Is t -> Just (SynthKind (KTy t) (KTm r Refl))
nominalEnd sig _ _ g c@(CoCaseR _ _ _ _ _ _ _) d@(CCaseR _ _ _ _ l _) LeftEnd = case coEnds sig g c d of
    Is2 (TTm e) _ -> case typeOfD sig (relCtx g) e l of Is t -> Just (SynthKind (KTy t) (KTm l Refl))
nominalEnd sig _ _ g c@(CoCaseR _ _ _ _ _ _ _) d@(CCaseR _ _ _ _ _ r) RightEnd = case coEnds sig g c d of
    Is2 _ (TTm e) -> case typeOfD sig (relCtx g) e r of Is t -> Just (SynthKind (KTy t) (KTm r Refl))
nominalEnd sig _ _ g (CoStep _ e) (CStep _ d _) RightEnd = case typeOfD sig (relCtx g) e d of
    Is t -> eqTy (reflect e) (TTm e) >>=? \Refl -> Just (SynthKind (KTy t) (KTm d Refl))
nominalEnd sig _ _ g (CoLam tm mp ca cb) (CLam kmp da ka1 _ db du1 fr1 _ _) LeftEnd = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 _ -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
            Is r1 -> Just (SynthKind (KTy (TArr tm (TTm (EMatch Unmatchable)) mp a1 (lowerTy r1))) (KTm (TyLam (relWkKind g kmp) (relWkKind g ka1) du1 fr1) Refl))
nominalEnd sig _ _ g (CoLam tm mp ca cb) (CLam kmp da ka1 ka2 db _ _ du2 fr2) RightEnd = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 _ u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
            Is r2 -> Just (SynthKind (KTy (TArr tm (TTm (EMatch Unmatchable)) mp a2 (lowerTy r2))) (KTm (TyLam (relWkKind g kmp) (relWkKind g ka2) (adjustLamBodyTyFresh sig g a1 a2 ca (unreflect u2) r2 da ka1 du2 fr2) fr2) Refl))
nominalEnd sig _ _ g (CoLamR tm vl _ mp ca cb) (CLamR _ kmp da ka1 _ db kr1 du1 _ _) LeftEnd = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig (ERet a1 : g) cb db of
        Is2 u1 _ -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u1) du1 of
            Is r1 -> Just (SynthKind (KTy (mkRetFun tm vl mp a1 r1)) (KTm (TyLamR (relWkKind g kmp) (relWkKind g ka1) kr1 du1) Refl))
nominalEnd sig _ _ g (CoLamR tm _ vr mp ca cb) (CLamR _ kmp da ka1 ka2 db _ _ kr2 du2) RightEnd = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
        Is2 _ u2 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u2) du2 of
            Is r2 ->
                let r2' = instTm (shiftTy (Succ Zero) r2) (ECast (EVar Zero) (CoSym (shiftCo Zero ca)))
                    kr2' = castBodyKind sig (relCtx g) a1 a2 ca r2 (relWkCo g da) (relWkKind g ka1) kr2
                    du2' = adjustLamRBodyTy sig g a1 a2 ca (unreflect u2) r2 da ka1 du2
                 in Just (SynthKind (KTy (mkRetFun tm vr mp a2 r2')) (KTm (TyLamR (relWkKind g kmp) (relWkKind g ka2) kr2' du2') Refl))
nominalEnd sig _ _ g (CoTLam tm kco cb) (CTLam _ dk wk1 _ db kr1 du1 _ _) LeftEnd = case kcoEnds sig g kco dk of
    Is2 k1 _ -> case coEnds sig (EType k1 : g) cb db of
        Is2 u1 _ -> case typeOfD sig (EType k1 : relCtx g) (unreflect u1) du1 of
            Is r1 -> Just (SynthKind (KTy (TAll tm (TTm (EMatch Unmatchable)) k1 r1)) (KTm (TyTLam (relWkWfKind g wk1) kr1 du1) Refl))
nominalEnd sig _ _ g (CoTLam tm kco cb) (CTLam skt dk wk1 wk2 db _ _ kr2 du2) RightEnd = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
        Is2 _ u2 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u2) du2 of
            Is r2 ->
                let kr2' = adjustAllBodyKind sig (relCtx g) k1 k2 kco r2 skt (relWkWfKind g wk1) (relWkKCo g dk) kr2
                    du2' = adjustTLamBodyTy sig g k1 k2 kco (unreflect u2) r2 skt wk1 dk du2
                 in Just (SynthKind (KTy (TAll tm (TTm (EMatch Unmatchable)) k2 (adjustAllBody k1 kco r2))) (KTm (TyTLam (relWkWfKind g wk2) kr2' du2') Refl))
nominalEnd sig _ _ g (CoCoLam e1 e2 cb) (CCoLam kt1 ks1 _ _ d1 d2 db _ kr1 du1 _ _) LeftEnd = case coEnds sig g e1 d1 of
    Is2 t1 _ -> case coEnds sig g e2 d2 of
        Is2 s1 _ -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 u1 _ -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 of
                Is r1 -> Just (SynthKind (KTy (TCoArr t1 s1 r1)) (KTm (TyCoLam (relWkKind g kt1) (relWkKind g ks1) kr1 du1) Refl))
nominalEnd sig _ _ g (CoCoLam e1 e2 cb) (CCoLam _ _ kt2 ks2 d1 d2 db _ _ _ kr2 du2) RightEnd = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 _ u2 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                Is r2 ->
                    let eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                        kr2' = castCoArrBodyKind sig (relCtx g) t1 s1 t2 s2 e1 e2 r2 (relWkCo g d1) (relWkCo g d2) kr2
                        du2' = adjustCoLamBodyTy sig g t1 s1 t2 s2 e1 e2 (unreflect u2) r2 d1 d2 du2
                     in Just (SynthKind (KTy (TCoArr t2 s2 (instCo (shiftTy (Succ Zero) r2) eta))) (KTm (TyCoLam (relWkKind g kt2) (relWkKind g ks2) kr2' du2') Refl))
nominalEnd sig _ _ g (CoFix ca _) (CFix da ka1 _ _ du1 _) LeftEnd = case coEnds sig g ca da of
    Is2 a1 _ -> Just (SynthKind (KTy a1) (KTm (TyFix (relWkKind g ka1) du1) Refl))
nominalEnd sig _ _ g (CoFix ca cb) (CFix da ka1 ka2 db _ du2) RightEnd = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 _ u2 -> Just (SynthKind (KTy a2) (KTm (TyFix (relWkKind g ka2) (adjustFixBodyTy sig g a1 a2 ca (unreflect u2) da ka1 ka2 du2)) Refl))
nominalEnd sig _ _ g (CoLet mp ca _ cb) (CLet kmp da ka1 _ _ dv1 _ db du1 fr1 li1 _ _ _) LeftEnd = case coEnds sig g ca da of
    Is2 a1 _ -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 _ -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
            Is r1 -> Just (SynthKind (KTy (lowerTy r1)) (KTm (TyLet (relWkKind g kmp) (relWkKind g ka1) dv1 du1 fr1 li1) Refl))
nominalEnd sig _ _ g (CoLet mp ca _ cb) (CLet kmp da ka1 ka2 _ _ dv2 db _ _ _ du2 fr2 li2) RightEnd = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 _ u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
            Is r2 -> Just (SynthKind (KTy (lowerTy r2)) (KTm (TyLet (relWkKind g kmp) (relWkKind g ka2) dv2 (adjustLamBodyTyFresh sig g a1 a2 ca (unreflect u2) r2 da ka1 du2 fr2) fr2 (letIndexAdjustLamBody ca mp (unreflect u2) li2)) Refl))
nominalEnd sig _ _ g (CoAbsurd dr _ _) (CAbsurd ddr kr1 _ dc1 ap1 _ _) LeftEnd = case coEnds sig g dr ddr of
    Is2 r1 _ -> Just (SynthKind (KTy r1) (KTm (TyAbsurd dc1 ap1 (relWkKind g kr1)) Refl))
nominalEnd sig _ _ g (CoAbsurd dr _ _) (CAbsurd ddr _ kr2 _ _ dc2 ap2) RightEnd = case coEnds sig g dr ddr of
    Is2 _ r2 -> Just (SynthKind (KTy r2) (KTm (TyAbsurd dc2 ap2 (relWkKind g kr2)) Refl))
nominalEnd sig entries ws g (CoSizeUp c) (CSizeUp d) LeftEnd =
    nominalEnd sig entries ws g c d LeftEnd >>=? \case
        SynthKind (KTy TSize) ki -> Just (SynthKind (KTy TSize) (KSizeUp ki))
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeUp c) (CSizeUp d) RightEnd =
    nominalEnd sig entries ws g c d RightEnd >>=? \case
        SynthKind (KTy TSize) ki -> Just (SynthKind (KTy TSize) (KSizeUp ki))
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeUpDom c) (CSizeUpDom d) LeftEnd =
    nominalEnd sig entries ws g c d LeftEnd >>=? \case
        SynthKind (KTy TSize) (KSizeUp ki) -> Just (SynthKind (KTy TSize) ki)
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeUpDom c) (CSizeUpDom d) RightEnd =
    nominalEnd sig entries ws g c d RightEnd >>=? \case
        SynthKind (KTy TSize) (KSizeUp ki) -> Just (SynthKind (KTy TSize) ki)
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeMax c1 c2) (CSizeMax d1 d2) LeftEnd =
    nominalEnd sig entries ws g c1 d1 LeftEnd >>=? \case
        SynthKind (KTy TSize) k1 ->
            nominalEnd sig entries ws g c2 d2 LeftEnd >>=? \case
                SynthKind (KTy TSize) k2 -> Just (SynthKind (KTy TSize) (KSizeMax k1 k2))
                _ -> Nothing
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeMax c1 c2) (CSizeMax d1 d2) RightEnd =
    nominalEnd sig entries ws g c1 d1 RightEnd >>=? \case
        SynthKind (KTy TSize) k1 ->
            nominalEnd sig entries ws g c2 d2 RightEnd >>=? \case
                SynthKind (KTy TSize) k2 -> Just (SynthKind (KTy TSize) (KSizeMax k1 k2))
                _ -> Nothing
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeFin c) (CSizeFin d) LeftEnd =
    nominalEnd sig entries ws g c d LeftEnd >>=? \case
        SynthKind (KTy TSize) ki -> Just (SynthKind (KTy TExtSize) (KSizeFin ki))
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeFin c) (CSizeFin d) RightEnd =
    nominalEnd sig entries ws g c d RightEnd >>=? \case
        SynthKind (KTy TSize) ki -> Just (SynthKind (KTy TExtSize) (KSizeFin ki))
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeFinDom c) (CSizeFinDom d) LeftEnd =
    nominalEnd sig entries ws g c d LeftEnd >>=? \case
        SynthKind (KTy TExtSize) (KSizeFin ki) -> Just (SynthKind (KTy TSize) ki)
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeFinDom c) (CSizeFinDom d) RightEnd =
    nominalEnd sig entries ws g c d RightEnd >>=? \case
        SynthKind (KTy TExtSize) (KSizeFin ki) -> Just (SynthKind (KTy TSize) ki)
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeLt s c1 c2) (CSizeLt d1 d2) LeftEnd =
    nominalEnd sig entries ws g c1 d1 LeftEnd >>=? \case
        SynthKind (KTy TSize) k1 ->
            nominalEnd sig entries ws g c2 d2 LeftEnd >>=? \(SynthKind k2j k2) ->
                eqKind (sizeSortKind s) k2j >>=? \Refl -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeLt k1 k2))
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeLt s c1 c2) (CSizeLt d1 d2) RightEnd =
    nominalEnd sig entries ws g c1 d1 RightEnd >>=? \case
        SynthKind (KTy TSize) k1 ->
            nominalEnd sig entries ws g c2 d2 RightEnd >>=? \(SynthKind k2j k2) ->
                eqKind (sizeSortKind s) k2j >>=? \Refl -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeLt k1 k2))
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeLe s c1 c2) (CSizeLe d1 d2) LeftEnd =
    nominalEnd sig entries ws g c1 d1 LeftEnd >>=? \(SynthKind k1j k1) ->
        eqKind (sizeSortKind s) k1j >>=? \Refl ->
            nominalEnd sig entries ws g c2 d2 LeftEnd >>=? \(SynthKind k2j k2) ->
                eqKind (sizeSortKind s) k2j >>=? \Refl -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeLe k1 k2))
nominalEnd sig entries ws g (CoSizeLe s c1 c2) (CSizeLe d1 d2) RightEnd =
    nominalEnd sig entries ws g c1 d1 RightEnd >>=? \(SynthKind k1j k1) ->
        eqKind (sizeSortKind s) k1j >>=? \Refl ->
            nominalEnd sig entries ws g c2 d2 RightEnd >>=? \(SynthKind k2j k2) ->
                eqKind (sizeSortKind s) k2j >>=? \Refl -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeLe k1 k2))
nominalEnd sig entries ws g (CoSizeOrdL c) (CSizeOrdLtL d) LeftEnd =
    nominalEnd sig entries ws g c d LeftEnd >>=? \case
        SynthKind _ (KSizeLt ki _) -> Just (SynthKind (KTy TSize) ki)
nominalEnd sig entries ws g (CoSizeOrdL c) (CSizeOrdLtL d) RightEnd =
    nominalEnd sig entries ws g c d RightEnd >>=? \case
        SynthKind _ (KSizeLt ki _) -> Just (SynthKind (KTy TSize) ki)
nominalEnd sig entries ws g (CoSizeOrdR c) (CSizeOrdLtR d) LeftEnd = case coEnds sig g c d of
    Is2 (TSizeLt s1 _ _) _ ->
        nominalEnd sig entries ws g c d LeftEnd >>=? \case
            SynthKind _ (KSizeLt _ kj) -> Just (SynthKind (sizeSortKind s1) kj)
nominalEnd sig entries ws g (CoSizeOrdR c) (CSizeOrdLtR d) RightEnd = case coEnds sig g c d of
    Is2 _ (TSizeLt s2 _ _) ->
        nominalEnd sig entries ws g c d RightEnd >>=? \case
            SynthKind _ (KSizeLt _ kj) -> Just (SynthKind (sizeSortKind s2) kj)
nominalEnd sig entries ws g (CoSizeOrdL c) (CSizeOrdLeL d) LeftEnd = case coEnds sig g c d of
    Is2 (TSizeLe s1 _ _) _ ->
        nominalEnd sig entries ws g c d LeftEnd >>=? \case
            SynthKind _ (KSizeLe ki _) -> Just (SynthKind (sizeSortKind s1) ki)
nominalEnd sig entries ws g (CoSizeOrdL c) (CSizeOrdLeL d) RightEnd = case coEnds sig g c d of
    Is2 _ (TSizeLe s2 _ _) ->
        nominalEnd sig entries ws g c d RightEnd >>=? \case
            SynthKind _ (KSizeLe ki _) -> Just (SynthKind (sizeSortKind s2) ki)
nominalEnd sig entries ws g (CoSizeOrdR c) (CSizeOrdLeR d) LeftEnd = case coEnds sig g c d of
    Is2 (TSizeLe s1 _ _) _ ->
        nominalEnd sig entries ws g c d LeftEnd >>=? \case
            SynthKind _ (KSizeLe _ kj) -> Just (SynthKind (sizeSortKind s1) kj)
nominalEnd sig entries ws g (CoSizeOrdR c) (CSizeOrdLeR d) RightEnd = case coEnds sig g c d of
    Is2 _ (TSizeLe s2 _ _) ->
        nominalEnd sig entries ws g c d RightEnd >>=? \case
            SynthKind _ (KSizeLe _ kj) -> Just (SynthKind (sizeSortKind s2) kj)
nominalEnd sig entries ws g (CoSizeSub c1 c2) (CSizeSub d1 d2) LeftEnd =
    nominalEnd sig entries ws g c1 d1 LeftEnd >>=? \case
        SynthKind KType k1 ->
            nominalEnd sig entries ws g c2 d2 LeftEnd >>=? \case
                SynthKind KType k2 -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeSub k1 k2))
                _ -> Nothing
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeSub c1 c2) (CSizeSub d1 d2) RightEnd =
    nominalEnd sig entries ws g c1 d1 RightEnd >>=? \case
        SynthKind KType k1 ->
            nominalEnd sig entries ws g c2 d2 RightEnd >>=? \case
                SynthKind KType k2 -> Just (SynthKind (KUnboxed ZeroBitRep) (KSizeSub k1 k2))
                _ -> Nothing
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeSubL c) (CSizeSubL d) LeftEnd =
    nominalEnd sig entries ws g c d LeftEnd >>=? \case
        SynthKind _ (KSizeSub ka _) -> Just (SynthKind KType ka)
nominalEnd sig entries ws g (CoSizeSubL c) (CSizeSubL d) RightEnd =
    nominalEnd sig entries ws g c d RightEnd >>=? \case
        SynthKind _ (KSizeSub ka _) -> Just (SynthKind KType ka)
nominalEnd sig entries ws g (CoSizeSubR c) (CSizeSubR d) LeftEnd =
    nominalEnd sig entries ws g c d LeftEnd >>=? \case
        SynthKind _ (KSizeSub _ kb) -> Just (SynthKind KType kb)
nominalEnd sig entries ws g (CoSizeSubR c) (CSizeSubR d) RightEnd =
    nominalEnd sig entries ws g c d RightEnd >>=? \case
        SynthKind _ (KSizeSub _ kb) -> Just (SynthKind KType kb)
nominalEnd sig entries ws g (CoDelayed s c1 c2) (CDelayed d1 d2) LeftEnd =
    nominalEnd sig entries ws g c1 d1 LeftEnd >>=? \(SynthKind k1j k1) ->
        eqKind (sizeSortKind s) k1j >>=? \Refl ->
            nominalEnd sig entries ws g c2 d2 LeftEnd >>=? \case
                SynthKind (KFun _ (KTy TSize) KType) k2 -> Just (SynthKind KType (KDelayed k1 k2))
                _ -> Nothing
nominalEnd sig entries ws g (CoDelayed s c1 c2) (CDelayed d1 d2) RightEnd =
    nominalEnd sig entries ws g c1 d1 RightEnd >>=? \(SynthKind k1j k1) ->
        eqKind (sizeSortKind s) k1j >>=? \Refl ->
            nominalEnd sig entries ws g c2 d2 RightEnd >>=? \case
                SynthKind (KFun _ (KTy TSize) KType) k2 -> Just (SynthKind KType (KDelayed k1 k2))
                _ -> Nothing
nominalEnd sig entries ws g (CoDelayedSize r) (CDelayedSize d) LeftEnd = case rcoEnds sig g r d of
    Is2 (TDelayed s1 _ _) _ ->
        repEnd sig entries ws g r d LeftEnd >>=? \case
            SynthKind KType (KDelayed ki _) -> Just (SynthKind (sizeSortKind s1) ki)
            _ -> Nothing
nominalEnd sig entries ws g (CoDelayedSize r) (CDelayedSize d) RightEnd = case rcoEnds sig g r d of
    Is2 _ (TDelayed s2 _ _) ->
        repEnd sig entries ws g r d RightEnd >>=? \case
            SynthKind KType (KDelayed ki _) -> Just (SynthKind (sizeSortKind s2) ki)
            _ -> Nothing
nominalEnd sig entries ws g (CoDelayedFn r) (CDelayedFn d) LeftEnd = case rcoEnds sig g r d of
    Is2 (TDelayed _ _ f1) _ ->
        repEnd sig entries ws g r d LeftEnd >>=? \case
            SynthKind KType (KDelayed _ kf) -> Just (stored sig g f1 kf)
            _ -> Nothing
nominalEnd sig entries ws g (CoDelayedFn r) (CDelayedFn d) RightEnd = case rcoEnds sig g r d of
    Is2 _ (TDelayed _ _ f2) ->
        repEnd sig entries ws g r d RightEnd >>=? \case
            SynthKind KType (KDelayed _ kf) -> Just (stored sig g f2 kf)
            _ -> Nothing
nominalEnd sig entries ws g (CoSizeArr c1 c2) (CSizeArr d1 d2) LeftEnd =
    nominalEnd sig entries ws g c1 d1 LeftEnd >>=? \case
        SynthKind (KUnboxed ZeroBitRep) kp ->
            nominalEnd sig entries ws g c2 d2 LeftEnd >>=? \case
                SynthKind KType kb -> Just (SynthKind KType (KSizeArr kp kb))
                _ -> Nothing
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeArr c1 c2) (CSizeArr d1 d2) RightEnd =
    nominalEnd sig entries ws g c1 d1 RightEnd >>=? \case
        SynthKind (KUnboxed ZeroBitRep) kp ->
            nominalEnd sig entries ws g c2 d2 RightEnd >>=? \case
                SynthKind KType kb -> Just (SynthKind KType (KSizeArr kp kb))
                _ -> Nothing
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeArrDom r) (CSizeArrDom d) LeftEnd =
    repEnd sig entries ws g r d LeftEnd >>=? \case
        SynthKind KType (KSizeArr kp _) -> Just (SynthKind (KUnboxed ZeroBitRep) kp)
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeArrDom r) (CSizeArrDom d) RightEnd =
    repEnd sig entries ws g r d RightEnd >>=? \case
        SynthKind KType (KSizeArr kp _) -> Just (SynthKind (KUnboxed ZeroBitRep) kp)
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeArrCod c) (CSizeArrCod d) LeftEnd =
    nominalEnd sig entries ws g c d LeftEnd >>=? \case
        SynthKind KType (KSizeArr _ kb) -> Just (SynthKind KType kb)
        _ -> Nothing
nominalEnd sig entries ws g (CoSizeArrCod c) (CSizeArrCod d) RightEnd =
    nominalEnd sig entries ws g c d RightEnd >>=? \case
        SynthKind KType (KSizeArr _ kb) -> Just (SynthKind KType kb)
        _ -> Nothing
nominalEnd _ _ _ _ _ _ _ = Nothing

-- | Recover a representational endpoint kind from its demanded premises.
repEnd :: foreach (sig :: Sig) -> Entries -> Maybe (WfSig sig) -> foreach (g :: List Entry) (co :: RCo) -> RCoHas sig g co t u -> End t u out -> Maybe (SynthKind sig g out)
repEnd sig entries ws g (RCoCon d cs) (RCCon _ _ ds _ _) LeftEnd = canonical sig entries g (TCon d) >>=? \kf -> repSpine sig entries ws g cs ds (TCon d) kf LeftEnd
repEnd sig entries ws g (RCoCon d cs) (RCCon _ _ ds _ _) RightEnd = canonical sig entries g (TCon d) >>=? \kf -> repSpine sig entries ws g cs ds (TCon d) kf RightEnd
repEnd sig entries _ g (RCoRefl t) (RCRefl _) end = canonical sig entries g t >>=? \k -> Just (choose end k k)
repEnd sig entries ws g (RCoSym c) (RCSym d) end = repEnd sig entries ws g c d (reverseEnd end)
repEnd sig entries ws g (RCoTrans a _) (RCTrans da _) LeftEnd = repEnd sig entries ws g a da LeftEnd
repEnd sig entries ws g (RCoTrans _ b) (RCTrans _ db) RightEnd = repEnd sig entries ws g b db RightEnd
repEnd sig entries ws g (RCoSub c) (RCSub d) end = nominalEnd sig entries ws g c d end
repEnd sig _ _ _ (RCoNew d ts) (RCNew ld ka) LeftEnd = case lookupVal sig ld of
    Is (MkNewDecl ks _) -> Just (SynthKind KType (kArgsToKind d ts ks Refl ld ka))
repEnd sig _ (Just ws) g (RCoNew d ts) (RCNew ld ka) RightEnd = lifted RightEnd <$> newtypeKinds sig g d ts ws ld ka
repEnd sig _ _ g c@(RCoApp _ _) d@(RCApp _ _ l _) LeftEnd = case rcoEnds sig g c d of Is2 t _ -> Just (stored sig g t l)
repEnd sig entries ws g (RCoArr _ _ cpi a b) (RCArr m dcpi da db) LeftEnd =
    nominalEnd sig entries ws g cpi dcpi LeftEnd >>=? \case
        SynthKind (KTy TMultiplicity) kmp -> repEnd sig entries ws g a da LeftEnd >>=? \ka -> repEnd sig entries ws g b db LeftEnd >>=? arrow m kmp ka
        _ -> Nothing
repEnd sig entries ws g (RCoAll _ _ k c) (RCAll m wk d) LeftEnd = repEnd sig entries ws (EType k : g) c d LeftEnd >>=? allKind m wk
repEnd sig entries ws g (RCoInst c t) (RCInst d kt) LeftEnd = case rcoEnds sig g c d of
    Is2 (TAll _ _ k body) _ -> instKind sig g k body t kt <$> repEnd sig entries ws g c d LeftEnd
repEnd sig _ _ g c@(RCoApp _ _) d@(RCApp _ _ _ r) RightEnd = case rcoEnds sig g c d of Is2 _ t -> Just (stored sig g t r)
repEnd sig entries ws g (RCoArr _ _ cpi a b) (RCArr m dcpi da db) RightEnd =
    nominalEnd sig entries ws g cpi dcpi RightEnd >>=? \case
        SynthKind (KTy TMultiplicity) kmp -> repEnd sig entries ws g a da RightEnd >>=? \ka -> repEnd sig entries ws g b db RightEnd >>=? arrow m kmp ka
        _ -> Nothing
repEnd sig entries ws g (RCoAll _ _ k c) (RCAll m wk d) RightEnd = repEnd sig entries ws (EType k : g) c d RightEnd >>=? allKind m wk
repEnd sig entries ws g (RCoInst c t) (RCInst d kt) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TAll _ _ k body) -> instKind sig g k body t kt <$> repEnd sig entries ws g c d RightEnd
repEnd _ _ _ _ (RCoExists _ _) (RCExists _ (KAll _ wk a) (KAll _ wj b)) end = Just (lifted end (EndKinds (KExists wk a) (KExists wj b)))
repEnd _ _ _ _ (RCoAllD _ _ _ _) (RCAllD _ _ km1 _ _ wk1 _ kb1 _ _) LeftEnd = Just (SynthKind KType (KAll km1 wk1 kb1))
repEnd sig _ _ g (RCoAllD _ _ kco rb) (RCAllD skt _ _ km2 dk wk1 wk2 _ kb2 db) RightEnd = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case rcoEnds sig (EType k1 : g) rb db of
        Is2 _ b2 -> Just (SynthKind KType (KAll km2 wk2 (adjustAllBodyKind sig g k1 k2 kco b2 skt wk1 dk kb2)))
repEnd sig _ _ g (RCoPi tm vl _ mp a c) (RCPi _ kmp ka kb _ d) LeftEnd = case rcoEnds sig (ERet a : g) c d of
    Is2 b _ -> Just (SynthKind KType (retainedKind sig g tm vl mp a b kmp ka kb))
repEnd sig _ _ g (RCoPiD tm vl _ cpi c c2) (RCPiD _ dcpi kmp1 _ dc ka _ kb _ d) LeftEnd = case coEnds sig g cpi dcpi of
    Is2 mp1 _ -> case coEnds sig g c dc of
        Is2 a _ -> case rcoEnds sig (ERet a : g) c2 d of
            Is2 b _ -> Just (SynthKind KType (retainedKind sig g tm vl mp1 a b kmp1 ka kb))
repEnd sig entries ws g (RCoPiDom c) (RCPiDom d) LeftEnd = funDomain RetainedFun <$> repEnd sig entries ws g c d LeftEnd
repEnd sig entries ws g (RCoFunDom c) (RCFunDom view _ d) LeftEnd = funDomain view <$> repEnd sig entries ws g c d LeftEnd
repEnd sig entries ws g (RCoDom c) (RCDom d) LeftEnd = funDomain OrdinaryFun <$> repEnd sig entries ws g c d LeftEnd
repEnd _ _ _ _ (RCoSoloField _) (RCSoloField ka _ _) LeftEnd = Just (SynthKind KType ka)
repEnd sig entries ws g (RCoCod c) (RCCod d) LeftEnd = case rcoEnds sig g c d of
    Is2 (TArr _ _ _ _ b) _ -> arrCodomain b <$> repEnd sig entries ws g c d LeftEnd
repEnd sig entries ws g (RCoRCoArrL c) (RCCoArrLR d) LeftEnd = repEnd sig entries ws g c d LeftEnd >>=? \(SynthKind _ (KCoArrR kt _ _)) -> Just (SynthKind KType kt)
repEnd sig entries ws g (RCoRCoArrR c) (RCCoArrRR d) LeftEnd = repEnd sig entries ws g c d LeftEnd >>=? \(SynthKind _ (KCoArrR _ kt _)) -> Just (SynthKind KType kt)
repEnd sig _ _ g (RCoPi tm _ vr mp a c) (RCPi _ kmp ka _ kb d) RightEnd = case rcoEnds sig (ERet a : g) c d of
    Is2 _ b -> Just (SynthKind KType (retainedKind sig g tm vr mp a b kmp ka kb))
repEnd sig _ _ g (RCoPiD tm _ vr cpi c c2) (RCPiD _ dcpi _ kmp2 dc ka ka' _ kb d) RightEnd = case coEnds sig g cpi dcpi of
    Is2 _ mp2 -> case coEnds sig g c dc of
        Is2 a a' -> case rcoEnds sig (ERet a : g) c2 d of
            Is2 _ b -> Just (SynthKind KType (retainedKind sig g tm vr mp2 a' (instTm (shiftTy (Succ Zero) b) (ECast (EVar Zero) (CoSym (shiftCo Zero c)))) kmp2 ka' (castBodyKind sig g a a' c b dc ka kb)))
repEnd sig entries ws g (RCoPiDom c) (RCPiDom d) RightEnd = funDomain RetainedFun <$> repEnd sig entries ws g c d RightEnd
repEnd sig entries ws g (RCoFunDom c) (RCFunDom _ view d) RightEnd = funDomain view <$> repEnd sig entries ws g c d RightEnd
repEnd sig entries ws g (RCoDom c) (RCDom d) RightEnd = funDomain OrdinaryFun <$> repEnd sig entries ws g c d RightEnd
repEnd _ _ _ _ (RCoSoloField _) (RCSoloField _ kb _) RightEnd = Just (SynthKind KType kb)
repEnd sig entries ws g (RCoCod c) (RCCod d) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TArr _ _ _ _ b) -> arrCodomain b <$> repEnd sig entries ws g c d RightEnd
repEnd sig entries ws g (RCoRCoArrL c) (RCCoArrLR d) RightEnd = repEnd sig entries ws g c d RightEnd >>=? \(SynthKind _ (KCoArrR kt _ _)) -> Just (SynthKind KType kt)
repEnd sig entries ws g (RCoRCoArrR c) (RCCoArrRR d) RightEnd = repEnd sig entries ws g c d RightEnd >>=? \(SynthKind _ (KCoArrR _ kt _)) -> Just (SynthKind KType kt)
repEnd sig entries ws g (RCoInstK c t) (RCInstK d kt) LeftEnd = case rcoEnds sig g c d of
    Is2 (TAll _ _ (KTy a) b) (TAll _ _ (KTy a2) _) ->
        let whole = repEnd sig entries ws g c d LeftEnd
            target = (indexDomain a <$> whole) <|> canonical sig entries g a
            source = (indexDomain a2 <$> repEnd sig entries ws g c d RightEnd) <|> canonical sig entries g a2
         in instantiateForall sig entries g (KTy a) b (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom c))))) (castIndexKind g t c kt d (castTarget source target)) whole
repEnd sig entries ws g (RCoInstK c t) (RCInstK d kt) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TAll _ _ k b) -> instantiateForall sig entries g k b t (Just kt) (repEnd sig entries ws g c d RightEnd)
repEnd sig entries ws g (RCoInstArr c t) (RCInstArr shk d kt) LeftEnd = case rcoEnds sig g c d of
    Is2 (TAll _ _ k b) _ -> instantiateForall sig entries g k b (TCast t (KCoSym (KCoAllDom c))) (Just (KCast (symSameHigherKind shk) kt (KCSym (KCAllDom d)))) (repEnd sig entries ws g c d LeftEnd)
repEnd sig entries ws g (RCoInstArr c t) (RCInstArr _ d kt) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TAll _ _ k b) -> instantiateForall sig entries g k b t (Just kt) (repEnd sig entries ws g c d RightEnd)
repEnd sig entries ws g (RCoFunInst c e) (RCFunInst v1 v2 d de) LeftEnd = case rcoEnds sig g c d of
    Is2 f z -> instantiateFun sig entries g f v1 (ECastR e (RCoSym (RCoFunDom c))) (repEnd sig entries ws g c d LeftEnd) (castArgument de (RCSym (RCFunDom v1 v2 d)) (domainAt sig entries g z v2 (repEnd sig entries ws g c d RightEnd)))
repEnd sig entries ws g (RCoFunInst c e) (RCFunInst _ v2 d de) RightEnd = case rcoEnds sig g c d of
    Is2 _ f -> instantiateFun sig entries g f v2 e (repEnd sig entries ws g c d RightEnd) (const (Just de))
repEnd sig entries ws g (RCoInstR c e) (RCInstR d de) LeftEnd = case rcoEnds sig g c d of
    Is2 f z -> instantiateFun sig entries g f RetainedFun (ECastR e (RCoSym (RCoPiDom c))) (repEnd sig entries ws g c d LeftEnd) (castArgument de (RCSym (RCPiDom d)) (domainAt sig entries g z RetainedFun (repEnd sig entries ws g c d RightEnd)))
repEnd sig entries ws g (RCoInstR c e) (RCInstR d de) RightEnd = case rcoEnds sig g c d of
    Is2 _ f -> instantiateFun sig entries g f RetainedFun e (repEnd sig entries ws g c d RightEnd) (const (Just de))
repEnd sig entries ws g (RCoCoInst c co) (RCCoInst d dc) LeftEnd = case rcoEnds sig g c d of
    Is2 (TCoArr a z b) _ -> instantiateNomCo sig entries g a z b (CoTrans (CoCoArrL c) (CoTrans co (CoSym (CoCoArrR c)))) (CTrans (CCoArrL d) (CTrans dc (CSym (CCoArrR d)))) (repEnd sig entries ws g c d LeftEnd)
repEnd sig entries ws g (RCoCoInst c co) (RCCoInst d dc) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TCoArr a z b) -> instantiateNomCo sig entries g a z b co dc (repEnd sig entries ws g c d RightEnd)
repEnd sig entries ws g (RCoRCoInst c co) (RCCoInstR d dc) LeftEnd = case rcoEnds sig g c d of
    Is2 (TCoArrR a z b) _ -> instantiateRepCo sig entries g a z b (RCoTrans (RCoRCoArrL c) (RCoTrans co (RCoSym (RCoRCoArrR c)))) (RCTrans (RCCoArrLR d) (RCTrans dc (RCSym (RCCoArrRR d)))) (repEnd sig entries ws g c d LeftEnd)
repEnd sig entries ws g (RCoRCoInst c co) (RCCoInstR d dc) RightEnd = case rcoEnds sig g c d of
    Is2 _ (TCoArrR a z b) -> instantiateRepCo sig entries g a z b co dc (repEnd sig entries ws g c d RightEnd)
repEnd sig entries (Just ws) g c@(RCoField _ _ xs kos es operand) h@(RCField d le _ ld lc _ sa ok _ _) LeftEnd = case rcoEnds sig g operand d of
    Is2 l _ -> case rcoEnds sig g c h of
        Is2 want _ -> fromField sig g l l xs kos es want ws le le ld lc sa ok (repEnd sig entries (Just ws) g operand d LeftEnd)
repEnd sig entries (Just ws) g c@(RCoField j _ xs kos es operand) h@(RCField d le re ld lc sl sa ok _ _) RightEnd = case rcoEnds sig g operand d of
    Is2 l r -> case rcoEnds sig g c h of
        Is2 _ want ->
            rightField
                sig
                g
                l
                r
                xs
                kos
                es
                want
                ws
                le
                re
                ld
                lc
                sa
                ok
                (repEnd sig entries (Just ws) g operand d LeftEnd)
                (repEnd sig entries (Just ws) g operand d RightEnd)
                (\(Is slots) (Is as) (Is bs) -> repProjection slots j operand as bs xs kos es d le re ld lc sl ok)
repEnd sig entries ws g (RCoSizeArr c1 r2) (RCSizeArr d1 d2) LeftEnd =
    nominalEnd sig entries ws g c1 d1 LeftEnd >>=? \case
        SynthKind (KUnboxed ZeroBitRep) kp ->
            repEnd sig entries ws g r2 d2 LeftEnd >>=? \case
                SynthKind KType kb -> Just (SynthKind KType (KSizeArr kp kb))
                _ -> Nothing
        _ -> Nothing
repEnd sig entries ws g (RCoSizeArr c1 r2) (RCSizeArr d1 d2) RightEnd =
    nominalEnd sig entries ws g c1 d1 RightEnd >>=? \case
        SynthKind (KUnboxed ZeroBitRep) kp ->
            repEnd sig entries ws g r2 d2 RightEnd >>=? \case
                SynthKind KType kb -> Just (SynthKind KType (KSizeArr kp kb))
                _ -> Nothing
        _ -> Nothing
repEnd sig entries ws g (RCoSizeArrCod r) (RCSizeArrCod d) LeftEnd =
    repEnd sig entries ws g r d LeftEnd >>=? \case
        SynthKind KType (KSizeArr _ kb) -> Just (SynthKind KType kb)
        _ -> Nothing
repEnd sig entries ws g (RCoSizeArrCod r) (RCSizeArrCod d) RightEnd =
    repEnd sig entries ws g r d RightEnd >>=? \case
        SynthKind KType (KSizeArr _ kb) -> Just (SynthKind KType kb)
        _ -> Nothing
repEnd _ _ _ _ _ _ _ = Nothing
