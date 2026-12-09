{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Nominal congruence (lifting an equality @gamma : s1 ~ s2@ across a type
context) for the second kernel (Eisenberg's thesis, Appendix C, Theorem C.90).

See Note [Congruence fragment and Pico C.90].
-}
module DHCore.Dep.AppendixC.Congruence (
    -- * Fresh-substitution invariance corollaries
    freshSubstEqK (..),
    freshSubstEqTy (..),
    freshSubstEqTys (..),
    freshSubstEqE (..),
    FreshEntry (..),
    freshSubstEqEntry (..),

    -- * Paired substitution environments for lifting
    LiftEnv (..),
    liftEnvZero (..),
    liftEnvZeroRet (..),
    liftEnvZeroTypeR (..),
    liftEnvUnder (..),

    -- * Supported congruence fragment and Theorem C.90
    LiftTy (..),
    LiftTys (..),
    LiftedCo (..),
    LiftedCos (..),
    liftCo (..),
    liftCos (..),
    liftCoZero (..),
    liftCoZeroRet (..),
) where

import DHCore.Arith (LE (..), thickEq)
import DHCore.Dep.AppendixC.Strengthen.Syntax (
    DummyCoArg,
    dummyCoArg (..),
    shiftEInj,
    shiftKindInj,
    shiftSubstFreshE,
    shiftSubstFreshK,
    shiftSubstFreshTy,
    shiftSubstFreshTys,
    shiftTyInj,
    shiftTysInj,
 )
import DHCore.Dep.Context (Insert (..), Is (..), lookupVal)
import DHCore.Dep.Fresh (FreshE, FreshK, FreshTy, FreshTys)
import DHCore.Dep.Lemmas (shiftShiftTy, shiftSubstTy, substShiftTy)
import DHCore.Dep.Meta (kindedCanon, typedCanon)
import DHCore.Dep.Params (shiftUnreflect, substUnreflect, substUnreflects)
import DHCore.Dep.Reflect (shiftReflect)
import DHCore.Dep.Retained (SameRetVis (..), mkRetFun (..), substRetFun)
import DHCore.Dep.StepLemmas (substApplyTyArgs, substCall, substCallE)
import DHCore.Dep.Subst (
    Hit (..),
    SubstAt (..),
    apartSubst,
    coSubst,
    kargsSubst,
    kindSubst,
    relSub,
    tySubst,
    under,
    wfKindSubst,
 )
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    Repl (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    applyArgs (..),
    caseTerm (..),
    castKindVar (..),
    reflect (..),
    retainedCaseTerm (..),
    shiftCo (..),
    shiftRepl (..),
    shiftTy (..),
    substCo (..),
    substE (..),
    substKind (..),
    substTy (..),
    substTys (..),
    tConApp (..),
    typeRepl (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    Apart,
    CoArgs (..),
    CoHas (..),
    Decl (..),
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs,
    KCoHas (..),
    Lookup,
    SameKindTag (..),
    Sig,
    TypeRetKind (..),
    WfKind (..),
    relCtx (..),
    sameKindTagRefl (..),
    shiftEntry (..),
    substEntry (..),
 )
import DHCore.Dep.Weaken (coWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Congruence fragment and Pico C.90]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Eisenberg's thesis (Appendix C, Theorem C.90, "(Almost) Congruence", pages
264–267), lifting @gamma : s1 ~ s2@ through an arbitrary type @tau@ relies on:

  1. Pico's relaxed coercion judgment @|-*co@ (dropping @c #~ eta@);
  2. Pico's erasure-based coherence rule @Co_Coh@ (@sigma3 ~ sigma4@ whenever
     their erasures agree) to cancel domain casts under dependent binders;
  3. Coercion congruence constructors for coercion arrows (@Co_PiCo@) and
     expression forms (@Co_Lam@, @Co_Let@, @Co_Fix@, @Co_Case@).

Our kernel keeps 'CoHas' syntax-directed and intentionally omits @Co_Coh@,
@Co_PiCo@, @Co_Lam@, @Co_Let@, and @Co_Fix@. Within our kernel's nominal
coercion calculus, 'LiftTy' characterizes the exact syntactic congruence
fragment backed by 'CoHas':

  * closed/fresh subterms ('LTClosed', via 'CRefl' and 'freshSubstEqTy');
  * the substituted variable itself ('LTVarHit', via @gamma@);
  * algebraic and newtype spines ('LTCon', via 'CCon');
  * type-family applications ('LTFam', via 'CFamilyCong');
  * curried type applications at a fresh result kind ('LTApp', via 'CApp');
  * ordinary arrows with fresh matchability ('LTArr', via 'CArr');
  * universal quantifiers with fresh matchability and kind ('LTAll', via
    'CAll'), plus matchability-varying and index-domain-varying universals
    with closed bodies ('LTAllFunFlag', 'LTAllIndexDom');
  * existentials with fresh witness kind ('LTExists', via 'CExists' + 'CAll');
  * retained functions with fresh domain ('LTPi', via 'CPi');
  * promoted constructors with fresh type arguments ('LTPro', via 'CPro');
  * expression calls with fresh function head ('LTCall', via 'CCall');
  * ordinary and retained case expressions in types ('LTCase', 'LTCaseR',
    via 'CCase' and 'CCaseR').

Coercion binders ('TCoArr', 'TCoArrR'), domain-varying dependent binders
(which require @Co_Coh@ to cancel @CoPiD@'s cast), and lambda/let/fix
expression forms remain outside this nominal fragment (matching the coercion
binder restriction of Theorem C.90 and the deferred congruence rules in
PLAN.md).
-}

--------------------------------------------------------------------------------
-- Fresh-substitution invariance
--------------------------------------------------------------------------------

-- | Substituting two different replacements for a fresh variable in a kind gives equal results.
freshSubstEqK ::
    foreach (c :: Nat) (s1 :: Repl) (s2 :: Repl) (k :: Kind) ->
    FreshK c k ->
    substKind c s1 k :~: substKind c s2 k
freshSubstEqK c s1 s2 k fr = case shiftSubstFreshK c s1 k fr of
    Refl -> case shiftSubstFreshK c s2 k fr of
        Refl -> shiftKindInj c (substKind c s1 k) (substKind c s2 k) Refl

-- | Substituting two different replacements for a fresh variable in a type gives equal results.
freshSubstEqTy ::
    foreach (c :: Nat) (s1 :: Repl) (s2 :: Repl) (t :: Ty) ->
    FreshTy c t ->
    substTy c s1 t :~: substTy c s2 t
freshSubstEqTy c s1 s2 t fr = case shiftSubstFreshTy c s1 t fr of
    Refl -> case shiftSubstFreshTy c s2 t fr of
        Refl -> shiftTyInj c (substTy c s1 t) (substTy c s2 t) Refl

-- | Substituting two different replacements for a fresh variable in a type list gives equal results.
freshSubstEqTys ::
    foreach (c :: Nat) (s1 :: Repl) (s2 :: Repl) (ts :: List Ty) ->
    FreshTys c ts ->
    substTys c s1 ts :~: substTys c s2 ts
freshSubstEqTys c s1 s2 ts fr = case shiftSubstFreshTys c s1 ts fr of
    Refl -> case shiftSubstFreshTys c s2 ts fr of
        Refl -> shiftTysInj c (substTys c s1 ts) (substTys c s2 ts) Refl

-- | Substituting two different replacements for a fresh variable in an expression gives equal results.
freshSubstEqE ::
    foreach (c :: Nat) (s1 :: Repl) (s2 :: Repl) (e :: Expr) ->
    FreshE c e ->
    substE c s1 e :~: substE c s2 e
freshSubstEqE c s1 s2 e fr = case shiftSubstFreshE c s1 e fr of
    Refl -> case shiftSubstFreshE c s2 e fr of
        Refl -> shiftEInj c (substE c s1 e) (substE c s2 e) Refl

-- | Freshness of variable @c@ in a context entry.
type FreshEntry :: Nat -> Entry -> Type
data FreshEntry c en where
    FEType :: FreshK c k -> FreshEntry c (EType k)
    FETerm :: FreshTy c a -> FreshEntry c (ETerm a)
    FERet :: FreshTy c a -> FreshEntry c (ERet a)
    FETypeR :: FreshTy c a -> FreshEntry c (ETypeR a)
    FECoer :: FreshTy c a -> FreshTy c b -> FreshEntry c (ECoer a b)
    FECoerR :: FreshTy c a -> FreshTy c b -> FreshEntry c (ECoerR a b)

-- | Substituting two different replacements for a fresh variable in an entry gives equal entries.
freshSubstEqEntry ::
    foreach (c :: Nat) (s1 :: Repl) (s2 :: Repl) (en :: Entry) ->
    FreshEntry c en ->
    substEntry c s1 en :~: substEntry c s2 en
freshSubstEqEntry c s1 s2 (EType k) (FEType fr) = case freshSubstEqK c s1 s2 k fr of
    Refl -> Refl
freshSubstEqEntry c s1 s2 (ETerm a) (FETerm fr) = case freshSubstEqTy c s1 s2 a fr of
    Refl -> Refl
freshSubstEqEntry c s1 s2 (ERet a) (FERet fr) = case freshSubstEqTy c s1 s2 a fr of
    Refl -> Refl
freshSubstEqEntry c s1 s2 (ETypeR a) (FETypeR fr) = case freshSubstEqTy c s1 s2 a fr of
    Refl -> Refl
freshSubstEqEntry c s1 s2 (ECoer a b) (FECoer fa fb) = case freshSubstEqTy c s1 s2 a fa of
    Refl -> case freshSubstEqTy c s1 s2 b fb of
        Refl -> Refl
freshSubstEqEntry c s1 s2 (ECoerR a b) (FECoerR fa fb) = case freshSubstEqTy c s1 s2 a fa of
    Refl -> case freshSubstEqTy c s1 s2 b fb of
        Refl -> Refl

--------------------------------------------------------------------------------
-- Internal helpers for shifting replacements and relaxing SubstAt
--------------------------------------------------------------------------------

-- | Shifting preserves canonical type reflection.
shiftCanon ::
    foreach (c :: Nat) (s :: Ty) ->
    reflect (unreflect s) :~: s ->
    reflect (unreflect (shiftTy c s)) :~: shiftTy c s
shiftCanon c s eq = case shiftUnreflect c s of
    Refl -> case shiftReflect c (unreflect s) of
        Refl -> case eq of
            Refl -> Refl

-- | Shifting 'typeRepl' commutes with shifting the type.
shiftTypeRepl ::
    foreach (c :: Nat) (s :: Ty) ->
    shiftRepl c (typeRepl s) :~: typeRepl (shiftTy c s)
shiftTypeRepl c s = case shiftReflect c (unreflect s) of
    Refl -> case shiftUnreflect c s of
        Refl -> Refl

-- | Reflexivity of 'SameRetVis'.
sameRetVisRefl :: foreach (v :: RetVis) -> SameRetVis v v
sameRetVisRefl Required = BothRequired
sameRetVisRefl Specified = BothSpecified
sameRetVisRefl Inferred = BothInferred
sameRetVisRefl Dictionary = BothDictionary

--------------------------------------------------------------------------------
-- Paired substitution environments
--------------------------------------------------------------------------------

{- | Paired substitution environment relating @s1@ and @s2@ via @gamma@ at
variable position @c@, where both substitutions target the same context @g'@.
-}
type LiftEnv :: Sig -> Nat -> List Entry -> List Entry -> Ty -> Ty -> Co -> Entry -> Type
data LiftEnv sig c g g' s1 s2 gamma h where
    LiftEnv ::
        reflect (unreflect s1) :~: s1 ->
        reflect (unreflect s2) :~: s2 ->
        SubstAt sig c g g' DummyCoArg (unreflect s1) h ->
        SubstAt sig c g g' DummyCoArg (unreflect s2) h ->
        CoHas sig g' gamma s1 s2 ->
        LiftEnv sig c g g' s1 s2 gamma h

-- | Build a top-level 'LiftEnv' at @Zero@ for an irrelevant type binder @EType k@.
liftEnvZero ::
    foreach (sig :: Sig) (g :: List Entry) (s1 :: Ty) (s2 :: Ty) (gamma :: Co) (k :: Kind) ->
    HasKind sig g s1 k ->
    HasKind sig g s2 k ->
    CoHas sig g gamma s1 s2 ->
    LiftEnv sig Zero (EType k : g) g s1 s2 gamma (EType k)
liftEnvZero _ _ s1 s2 _ k hs1 hs2 dgamma =
    LiftEnv
        (kindedCanon s1 hs1)
        (kindedCanon s2 hs2)
        (SZ (Is (EType k)) (HitType (Is s1) hs1))
        (SZ (Is (EType k)) (HitType (Is s2) hs2))
        dgamma

-- | Build a top-level 'LiftEnv' at @Zero@ for a retained term binder @ERet a@.
liftEnvZeroRet ::
    foreach (sig :: Sig) (g :: List Entry) (e1 :: Expr) (e2 :: Expr) (gamma :: Co) (a :: Ty) ->
    HasType sig g e1 a ->
    HasType sig g e2 a ->
    CoHas sig g gamma (reflect e1) (reflect e2) ->
    LiftEnv sig Zero (ERet a : g) g (reflect e1) (reflect e2) gamma (ERet a)
liftEnvZeroRet sig _ e1 e2 _ a de1 de2 dgamma =
    case typedCanon sig e1 de1 of
        Refl -> case typedCanon sig e2 de2 of
            Refl ->
                LiftEnv
                    Refl
                    Refl
                    (SZ (Is (ERet a)) (HitRet (Is e1) de1))
                    (SZ (Is (ERet a)) (HitRet (Is e2) de2))
                    dgamma

-- | Build a top-level 'LiftEnv' at @Zero@ for a relevant type binder @ETypeR a@.
liftEnvZeroTypeR ::
    foreach (sig :: Sig) (g :: List Entry) (s1 :: Ty) (s2 :: Ty) (gamma :: Co) (a :: Ty) ->
    HasKind sig g s1 (KTy a) ->
    HasType sig g (unreflect s1) a ->
    HasKind sig g s2 (KTy a) ->
    HasType sig g (unreflect s2) a ->
    CoHas sig g gamma s1 s2 ->
    LiftEnv sig Zero (ETypeR a : g) g s1 s2 gamma (ETypeR a)
liftEnvZeroTypeR _ _ s1 s2 _ a hs1 de1 hs2 de2 dgamma =
    LiftEnv
        (kindedCanon s1 hs1)
        (kindedCanon s2 hs2)
        (SZ (Is (ETypeR a)) (HitTypeR (Is s1) hs1 de1))
        (SZ (Is (ETypeR a)) (HitTypeR (Is s2) hs2 de2))
        dgamma

-- | Move a 'LiftEnv' under one fresh context entry @b@.
liftEnvUnder ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (s1 :: Ty) (s2 :: Ty) (gamma :: Co) (b :: Entry) ->
    FreshEntry c b ->
    LiftEnv sig c g g' s1 s2 gamma h ->
    LiftEnv
        sig
        (Succ c)
        (b : g)
        (substEntry c (typeRepl s1) b : g')
        (shiftTy Zero s1)
        (shiftTy Zero s2)
        (shiftCo Zero gamma)
        (shiftEntry Zero h)
liftEnvUnder sig c _ g' s1 s2 gamma b frB (LiftEnv c1 c2 sub1 sub2 dgamma) =
    case freshSubstEqEntry c (typeRepl s1) (typeRepl s2) b frB of
        Refl -> case shiftUnreflect Zero s1 of
            Refl -> case shiftUnreflect Zero s2 of
                Refl ->
                    LiftEnv
                        (shiftCanon Zero s1 c1)
                        (shiftCanon Zero s2 c2)
                        (under @b sig c g' sub1)
                        (under @b sig c g' sub2)
                        (coWk sig Zero g' gamma InsZ dgamma)

--------------------------------------------------------------------------------
-- Supported nominal congruence fragment and Theorem C.90
--------------------------------------------------------------------------------

{- | Witness that a type @t@ belongs to the nominal congruence fragment of the
second kernel with respect to variable position @c@.
See Note [Congruence fragment and Pico C.90].
-}
type LiftTy :: Sig -> Nat -> List Entry -> Ty -> Type
data LiftTy sig c g t where
    LTClosed :: FreshTy c t -> HasKind sig g t k -> LiftTy sig c g t
    LTVarHit :: LiftTy sig c g (TVar c)
    LTCon ::
        Is d ->
        Is ts ->
        Is k ->
        HasKind sig g (tConApp d ts) k ->
        FreshK c k ->
        LiftTys sig c g ts ->
        LiftTy sig c g (tConApp d ts)
    LTFam ::
        Is f ->
        Is args ->
        Lookup sig f (MkFamilyDecl ks mode rules) ->
        KArgs sig g args ks [] ->
        LiftTys sig c g args ->
        LiftTy sig c g (TFam f args)
    LTApp ::
        Is k ->
        HasKind sig g (TApp f a) k ->
        FreshK c k ->
        LiftTy sig c g f ->
        LiftTy sig c g a ->
        LiftTy sig c g (TApp f a)
    LTArr ::
        HasKind sig g mf (KTy TMatchability) ->
        FreshTy c mf ->
        LiftTy sig c g mp ->
        LiftTy sig c g a ->
        LiftTy sig c g b ->
        LiftTy sig c g (TArr tm mf mp a b)
    LTMultMul ::
        LiftTy sig c g p ->
        LiftTy sig c g q ->
        LiftTy sig c g (TMultMul p q)
    LTAll ::
        HasKind sig g mf (KTy TMatchability) ->
        FreshTy c mf ->
        WfKind sig g k ->
        FreshK c k ->
        LiftTy sig (Succ c) (EType k : g) b ->
        LiftTy sig c g (TAll tm mf k b)
    LTAllFunFlag ::
        Is r ->
        FreshTy c mf ->
        FreshK c a ->
        FreshK (Succ c) b ->
        FreshTy c r ->
        HasKind sig g r KType ->
        HasKind sig g (TAll tm mf (KFun m a b) (shiftTy Zero r)) KType ->
        LiftTy sig c g m ->
        LiftTy sig c g (TAll tm mf (KFun m a b) (shiftTy Zero r))
    LTAllIndexDom ::
        Is r ->
        FreshTy c mf ->
        FreshTy c m ->
        FreshTy c r ->
        HasKind sig g r KType ->
        HasKind sig g (TAll tm mf (KFun m (KTy a) KType) (shiftTy Zero r)) KType ->
        LiftTy sig c g a ->
        LiftTy sig c g (TAll tm mf (KFun m (KTy a) KType) (shiftTy Zero r))
    LTExists ::
        WfKind sig g k ->
        FreshK c k ->
        HasKind sig (EType k : g) b KType ->
        LiftTy sig (Succ c) (EType k : g) b ->
        LiftTy sig c g (TExists flag k b)
    LTPi ::
        mkRetFun tm vis mp a b :~: TPi tm vis mp a b ->
        HasKind sig g mp (KTy TMultiplicity) ->
        FreshTy c mp ->
        HasKind sig g a KType ->
        FreshTy c a ->
        HasKind sig (ERet a : g) b KType ->
        LiftTy sig (Succ c) (ERet a : g) b ->
        LiftTy sig c g (TPi tm vis mp a b)
    LTPro ::
        Is d ->
        Is i ->
        Is ts ->
        Is fs ->
        Is k ->
        HasKind sig g (TPro d i ts fs) k ->
        FreshK c k ->
        FreshTys c ts ->
        LiftTys sig c g fs ->
        LiftTy sig c g (TPro d i ts fs)
    LTCall ::
        Is f ->
        Is args ->
        FreshE c f ->
        HasType sig (relCtx g) (applyArgs f (unreflects args)) a ->
        LiftTys sig c g args ->
        LiftTy sig c g (reflect (applyArgs f (unreflects args)))
    LTCase ::
        Is q ->
        Is r ->
        Is scrut ->
        Is alts ->
        FreshTy c q ->
        HasType sig (relCtx g) (caseTerm q r scrut alts) r ->
        LiftTy sig c g r ->
        LiftTy sig c g scrut ->
        LiftTys sig c g alts ->
        LiftTy sig c g (TTm (caseTerm q r scrut alts))
    LTCaseR ::
        Is q ->
        Is i ->
        Is k ->
        Is r ->
        Is scrut ->
        Is alts ->
        FreshTy c q ->
        HasType sig (relCtx g) (retainedCaseTerm q i k r scrut alts) r ->
        LiftTy sig c g i ->
        LiftTy sig c g r ->
        LiftTy sig c g scrut ->
        LiftTys sig c g alts ->
        LiftTy sig c g (TTm (retainedCaseTerm q i k r scrut alts))
    LTTLam ::
        Is k ->
        Is body ->
        Is r ->
        WfKind sig g k ->
        FreshK c k ->
        HasKind sig (EType k : relCtx g) r KType ->
        HasType sig (EType k : relCtx g) (unreflect body) r ->
        LiftTy sig (Succ c) (EType k : g) body ->
        LiftTy sig c g (TTm (ETLam tm k (unreflect body)))
    LTAbsurd ::
        Is r ->
        Is co ->
        HasKind sig g r KType ->
        CoHas sig (relCtx g) co t1 t2 ->
        Apart t1 t2 ->
        LiftTy sig c g r ->
        LiftTy sig c g (TTm (EAbsurd r co))

-- | Pointwise 'LiftTy' on a list of types.
type LiftTys :: Sig -> Nat -> List Entry -> List Ty -> Type
data LiftTys sig c g ts where
    LTysNil :: LiftTys sig c g []
    LTysCons :: LiftTy sig c g t -> LiftTys sig c g ts -> LiftTys sig c g (t : ts)

-- | Existentially packed nominal coercion witnessing @t1 ~ t2@.
type LiftedCo :: Sig -> List Entry -> Ty -> Ty -> Type
data LiftedCo sig g t1 t2 where
    LiftedCo :: Is eta -> CoHas sig g eta t1 t2 -> LiftedCo sig g t1 t2

-- | Existentially packed nominal coercion list witnessing @ts1 ~ ts2@.
type LiftedCos :: Sig -> List Entry -> List Ty -> List Ty -> Type
data LiftedCos sig g ts1 ts2 where
    LiftedCos :: Is etas -> CoArgs sig g etas ts1 ts2 -> LiftedCos sig g ts1 ts2

-- | Theorem C.90 ((Almost) Congruence) across the nominal congruence fragment.
liftCo ::
    foreach
        (sig :: Sig)
        (c :: Nat)
        (g :: List Entry)
        (g' :: List Entry)
        (s1 :: Ty)
        (s2 :: Ty)
        (gamma :: Co)
        (t :: Ty) ->
    LiftEnv sig c g g' s1 s2 gamma h ->
    LiftTy sig c g t ->
    LiftedCo sig g' (substTy c (typeRepl s1) t) (substTy c (typeRepl s2) t)
liftCo sig c g g' s1 s2 _ t (LiftEnv _ _ sub1 _ _) (LTClosed fr kt) =
    case freshSubstEqTy c (typeRepl s1) (typeRepl s2) t fr of
        Refl -> LiftedCo (Is (CoRefl (substTy c (typeRepl s1) t))) (CRefl (kindSubst sig c g g' dummyCoArg (unreflect s1) t sub1 kt))
liftCo _ c _ _ s1 s2 gamma _ (LiftEnv c1 c2 _ _ dgamma) LTVarHit =
    case thickEq c of
        Refl -> case c1 of
            Refl -> case c2 of
                Refl -> LiftedCo (Is gamma) dgamma
liftCo sig c g g' s1 s2 gamma _ env@(LiftEnv _ _ sub1 sub2 _) (LTCon (Is d) (Is ts) (Is k) kc frK lts) =
    case freshSubstEqK c (typeRepl s1) (typeRepl s2) k frK of
        Refl -> case substApplyTyArgs c (typeRepl s1) (TCon d) ts of
            Refl -> case substApplyTyArgs c (typeRepl s2) (TCon d) ts of
                Refl -> case liftCos sig c g g' s1 s2 gamma ts env lts of
                    LiftedCos (Is etas) dcs ->
                        LiftedCo
                            (Is (CoCon d etas))
                            ( CCon
                                dcs
                                (kindSubst sig c g g' dummyCoArg (unreflect s1) (tConApp d ts) sub1 kc)
                                (kindSubst sig c g g' dummyCoArg (unreflect s2) (tConApp d ts) sub2 kc)
                            )
liftCo sig c g g' s1 s2 gamma _ env@(LiftEnv _ _ sub1 sub2 _) (LTFam (Is f) (Is args) lf ka lts) =
    case lookupVal sig lf of
        Is (MkFamilyDecl ks _ _) -> case liftCos sig c g g' s1 s2 gamma args env lts of
            LiftedCos (Is etas) dcs ->
                LiftedCo
                    (Is (CoFamilyCong f etas))
                    ( CFamilyCong
                        lf
                        dcs
                        (kargsSubst sig c g g' dummyCoArg (unreflect s1) args ks [] sub1 ka)
                        (kargsSubst sig c g g' dummyCoArg (unreflect s2) args ks [] sub2 ka)
                    )
liftCo sig c g g' s1 s2 gamma (TApp f a) env@(LiftEnv _ _ sub1 sub2 _) (LTApp (Is k) kfa frK lf la) =
    case freshSubstEqK c (typeRepl s1) (typeRepl s2) k frK of
        Refl -> case liftCo sig c g g' s1 s2 gamma f env lf of
            LiftedCo (Is ef) df -> case liftCo sig c g g' s1 s2 gamma a env la of
                LiftedCo (Is ea) da ->
                    LiftedCo
                        (Is (CoApp ef ea))
                        ( CApp
                            df
                            da
                            (kindSubst sig c g g' dummyCoArg (unreflect s1) (TApp f a) sub1 kfa)
                            (kindSubst sig c g g' dummyCoArg (unreflect s2) (TApp f a) sub2 kfa)
                        )
liftCo sig c g g' s1 s2 gamma (TArr tm mf mp a b) env@(LiftEnv _ _ sub1 _ _) (LTArr kmf frMf lmp la lb) =
    case freshSubstEqTy c (typeRepl s1) (typeRepl s2) mf frMf of
        Refl -> case liftCo sig c g g' s1 s2 gamma mp env lmp of
            LiftedCo (Is emp) dmp -> case liftCo sig c g g' s1 s2 gamma a env la of
                LiftedCo (Is ea) da -> case liftCo sig c g g' s1 s2 gamma b env lb of
                    LiftedCo (Is eb) db ->
                        LiftedCo
                            (Is (CoArr tm (substTy c (typeRepl s1) mf) emp ea eb))
                            ( CArr
                                (kindSubst sig c g g' dummyCoArg (unreflect s1) mf sub1 kmf)
                                dmp
                                da
                                db
                            )
liftCo sig c g g' s1 s2 gamma (TMultMul p q) env (LTMultMul lp lq) =
    case liftCo sig c g g' s1 s2 gamma p env lp of
        LiftedCo (Is ep) dp -> case liftCo sig c g g' s1 s2 gamma q env lq of
            LiftedCo (Is eq) dq -> LiftedCo (Is (CoMultMul ep eq)) (CMultMul dp dq)
liftCo sig c g g' s1 s2 gamma (TAll tm mf k b) env@(LiftEnv _ _ sub1 _ _) (LTAll kmf frMf wk frK lb) =
    case freshSubstEqTy c (typeRepl s1) (typeRepl s2) mf frMf of
        Refl -> case freshSubstEqK c (typeRepl s1) (typeRepl s2) k frK of
            Refl -> case shiftTypeRepl Zero s1 of
                Refl -> case shiftTypeRepl Zero s2 of
                    Refl ->
                        case liftCo
                            sig
                            (Succ c)
                            (EType k : g)
                            (EType (substKind c (typeRepl s1) k) : g')
                            (shiftTy Zero s1)
                            (shiftTy Zero s2)
                            (shiftCo Zero gamma)
                            b
                            (liftEnvUnder sig c g g' s1 s2 gamma (EType k) (FEType frK) env)
                            lb of
                            LiftedCo (Is eb) db ->
                                LiftedCo
                                    (Is (CoAll tm (substTy c (typeRepl s1) mf) (substKind c (typeRepl s1) k) eb))
                                    ( CAll
                                        (kindSubst sig c g g' dummyCoArg (unreflect s1) mf sub1 kmf)
                                        (wfKindSubst sig c g g' dummyCoArg (unreflect s1) k sub1 wk)
                                        db
                                    )
liftCo sig c g g' s1 s2 gamma (TAll tm mf (KFun m a b) _) env@(LiftEnv _ _ sub1 sub2 _) (LTAllFunFlag (Is r) frMf frA frB frR _ kAll lm) =
    case shiftSubstTy Zero c LEZero (typeRepl s1) r of
        Refl -> case shiftSubstTy Zero c LEZero (typeRepl s2) r of
            Refl -> case freshSubstEqTy c (typeRepl s1) (typeRepl s2) mf frMf of
                Refl -> case freshSubstEqK c (typeRepl s1) (typeRepl s2) a frA of
                    Refl -> case freshSubstEqK (Succ c) (shiftRepl Zero (typeRepl s1)) (shiftRepl Zero (typeRepl s2)) b frB of
                        Refl -> case freshSubstEqTy c (typeRepl s1) (typeRepl s2) r frR of
                            Refl -> case liftCo sig c g g' s1 s2 gamma m env lm of
                                LiftedCo (Is em) dm ->
                                    let mf' = substTy c (typeRepl s1) mf
                                        m1' = substTy c (typeRepl s1) m
                                        a' = substKind c (typeRepl s1) a
                                        b' = substKind (Succ c) (shiftRepl Zero (typeRepl s1)) b
                                        r' = substTy c (typeRepl s1) r
                                        kco = KCoFunK em (KCoRefl a') (KCoRefl b')
                                        co = CoAllD tm (CoRefl mf') kco (CoRefl (shiftTy Zero r'))
                                     in case kindSubst sig c g g' dummyCoArg (unreflect s1) (TAll tm mf (KFun m a b) (shiftTy Zero r)) sub1 kAll of
                                            KAll kmf1 wk1@(WfKFun km1 wka wkb trk) kb1 ->
                                                case kindSubst sig c g g' dummyCoArg (unreflect s2) (TAll tm mf (KFun m a b) (shiftTy Zero r)) sub2 kAll of
                                                    KAll _ wk2@(WfKFun km2 _ _ _) _ ->
                                                        case shiftShiftTy (LEZero :: LE Zero Zero) r' of
                                                            Refl -> case substShiftTy Zero (typeRepl (castKindVar (KFun m1' a' b') kco)) (shiftTy Zero r') of
                                                                Refl ->
                                                                    let dkco = KCFun (sameKindTagRefl a') dm km1 km2 (KCRefl wka) wka wka wkb wkb trk trk (KCRefl wkb)
                                                                     in LiftedCo (Is co) (CAllD SKFun (CRefl kmf1) kmf1 kmf1 dkco wk1 wk2 kb1 kb1 (CRefl kb1))
liftCo sig c g g' s1 s2 gamma (TAll tm mf (KFun m (KTy a) KType) _) env@(LiftEnv _ _ sub1 sub2 _) (LTAllIndexDom (Is r) frMf frM frR _ kAll la) =
    case shiftSubstTy Zero c LEZero (typeRepl s1) r of
        Refl -> case shiftSubstTy Zero c LEZero (typeRepl s2) r of
            Refl -> case freshSubstEqTy c (typeRepl s1) (typeRepl s2) mf frMf of
                Refl -> case freshSubstEqTy c (typeRepl s1) (typeRepl s2) m frM of
                    Refl -> case freshSubstEqTy c (typeRepl s1) (typeRepl s2) r frR of
                        Refl -> case liftCo sig c g g' s1 s2 gamma a env la of
                            LiftedCo (Is ea) da ->
                                let mf' = substTy c (typeRepl s1) mf
                                    m' = substTy c (typeRepl s1) m
                                    a1' = substTy c (typeRepl s1) a
                                    r' = substTy c (typeRepl s1) r
                                    kco = KCoFunK (CoRefl m') (KCoTy ea) (KCoRefl KType)
                                    co = CoAllD tm (CoRefl mf') kco (CoRefl (shiftTy Zero r'))
                                 in case kindSubst sig c g g' dummyCoArg (unreflect s1) (TAll tm mf (KFun m (KTy a) KType) (shiftTy Zero r)) sub1 kAll of
                                        KAll kmf1 wk1@(WfKFun km1 wka1 WfKType TRKType) kb1 ->
                                            case kindSubst sig c g g' dummyCoArg (unreflect s2) (TAll tm mf (KFun m (KTy a) KType) (shiftTy Zero r)) sub2 kAll of
                                                KAll _ wk2@(WfKFun _ wka2 _ _) _ ->
                                                    case shiftShiftTy (LEZero :: LE Zero Zero) r' of
                                                        Refl -> case substShiftTy Zero (typeRepl (castKindVar (KFun m' (KTy a1') KType) kco)) (shiftTy Zero r') of
                                                            Refl ->
                                                                let dkco = KCFun SKTy (CRefl km1) km1 km1 (KCTy wka1 wka2 da) wka1 wka2 WfKType WfKType TRKType TRKType (KCRefl WfKType)
                                                                 in LiftedCo (Is co) (CAllD SKFun (CRefl kmf1) kmf1 kmf1 dkco wk1 wk2 kb1 kb1 (CRefl kb1))
liftCo sig c g g' s1 s2 gamma (TExists flag k b) env@(LiftEnv _ _ sub1 sub2 _) (LTExists wk frK kb lb) =
    case freshSubstEqK c (typeRepl s1) (typeRepl s2) k frK of
        Refl -> case shiftTypeRepl Zero s1 of
            Refl -> case shiftTypeRepl Zero s2 of
                Refl ->
                    case liftEnvUnder sig c g g' s1 s2 gamma (EType k) (FEType frK) env of
                        env'@(LiftEnv _ _ sub1' sub2' _) ->
                            case liftCo
                                sig
                                (Succ c)
                                (EType k : g)
                                (EType (substKind c (typeRepl s1) k) : g')
                                (shiftTy Zero s1)
                                (shiftTy Zero s2)
                                (shiftCo Zero gamma)
                                b
                                env'
                                lb of
                                LiftedCo (Is eb) db ->
                                    let wk' = wfKindSubst sig c g g' dummyCoArg (unreflect s1) k sub1 wk
                                        kb1 = kindSubst sig (Succ c) (EType k : g) (EType (substKind c (typeRepl s1) k) : g') dummyCoArg (unreflect (shiftTy Zero s1)) b sub1' kb
                                        kb2 = kindSubst sig (Succ c) (EType k : g) (EType (substKind c (typeRepl s1) k) : g') dummyCoArg (unreflect (shiftTy Zero s2)) b sub2' kb
                                     in LiftedCo
                                            (Is (CoExists flag (CoAll ModeP (TTm (EMatch Unmatchable)) (substKind c (typeRepl s1) k) eb)))
                                            ( CExists
                                                (CAll (KTm TyMatch Refl) wk' db)
                                                (KAll (KTm TyMatch Refl) wk' kb1)
                                                (KAll (KTm TyMatch Refl) wk' kb2)
                                            )
liftCo sig c g g' s1 s2 gamma (TPi tm vis mp a b) env@(LiftEnv _ _ sub1 sub2 _) (LTPi eqPi kmp frMp ka frA kb lb) =
    case freshSubstEqTy c (typeRepl s1) (typeRepl s2) mp frMp of
        Refl -> case freshSubstEqTy c (typeRepl s1) (typeRepl s2) a frA of
            Refl -> case shiftTypeRepl Zero s1 of
                Refl -> case shiftTypeRepl Zero s2 of
                    Refl ->
                        case liftEnvUnder sig c g g' s1 s2 gamma (ERet a) (FERet frA) env of
                            env'@(LiftEnv _ _ sub1' sub2' _) ->
                                case liftCo
                                    sig
                                    (Succ c)
                                    (ERet a : g)
                                    (ERet (substTy c (typeRepl s1) a) : g')
                                    (shiftTy Zero s1)
                                    (shiftTy Zero s2)
                                    (shiftCo Zero gamma)
                                    b
                                    env'
                                    lb of
                                    LiftedCo (Is eb) db -> case eqPi of
                                        Refl -> case substRetFun c (typeRepl s1) tm vis mp a b of
                                            Refl -> case substRetFun c (typeRepl s2) tm vis mp a b of
                                                Refl ->
                                                    let kmp' = kindSubst sig c g g' dummyCoArg (unreflect s1) mp sub1 kmp
                                                        ka' = kindSubst sig c g g' dummyCoArg (unreflect s1) a sub1 ka
                                                        kb1 = kindSubst sig (Succ c) (ERet a : g) (ERet (substTy c (typeRepl s1) a) : g') dummyCoArg (unreflect (shiftTy Zero s1)) b sub1' kb
                                                        kb2 = kindSubst sig (Succ c) (ERet a : g) (ERet (substTy c (typeRepl s1) a) : g') dummyCoArg (unreflect (shiftTy Zero s2)) b sub2' kb
                                                     in LiftedCo
                                                            (Is (CoPi tm vis vis (substTy c (typeRepl s1) mp) (substTy c (typeRepl s1) a) eb))
                                                            (CPi (sameRetVisRefl vis) kmp' ka' kb1 kb2 db)
liftCo sig c g g' s1 s2 gamma _ env@(LiftEnv _ _ sub1 sub2 _) (LTPro (Is d) (Is i) (Is ts) (Is fs) (Is k) kc frK frTs lfs) =
    case freshSubstEqK c (typeRepl s1) (typeRepl s2) k frK of
        Refl -> case freshSubstEqTys c (typeRepl s1) (typeRepl s2) ts frTs of
            Refl -> case liftCos sig c g g' s1 s2 gamma fs env lfs of
                LiftedCos (Is etas) dcs ->
                    LiftedCo
                        (Is (CoPro d i (substTys c (typeRepl s1) ts) etas))
                        ( CPro
                            dcs
                            (kindSubst sig c g g' dummyCoArg (unreflect s1) (TPro d i ts fs) sub1 kc)
                            (kindSubst sig c g g' dummyCoArg (unreflect s2) (TPro d i ts fs) sub2 kc)
                        )
liftCo sig c g g' s1 s2 gamma _ env@(LiftEnv c1 c2 sub1 sub2 _) (LTCall (Is f) (Is args) frF dcall largs) =
    case freshSubstEqE c (typeRepl s1) (typeRepl s2) f frF of
        Refl -> case c1 of
            Refl -> case c2 of
                Refl -> case substCall c dummyCoArg (unreflect s1) Refl f args of
                    Refl -> case substCall c dummyCoArg (unreflect s2) Refl f args of
                        Refl -> case liftCos sig c g g' s1 s2 gamma args env largs of
                            LiftedCos (Is etas) dcs -> case substCallE c dummyCoArg (unreflect s1) Refl f args of
                                Refl -> case substCallE c dummyCoArg (unreflect s2) Refl f args of
                                    Refl ->
                                        let dc1 = tySubst sig c (relCtx g) (relCtx g') dummyCoArg (unreflect s1) (applyArgs f (unreflects args)) (relSub g g' sub1) dcall
                                            dc2 = tySubst sig c (relCtx g) (relCtx g') dummyCoArg (unreflect s2) (applyArgs f (unreflects args)) (relSub g g' sub2) dcall
                                         in LiftedCo (Is (CoCall (substE c (typeRepl s1) f) etas)) (CCall dcs dc1 dc2)
liftCo sig c g g' s1 s2 gamma _ env@(LiftEnv c1 c2 sub1 sub2 _) (LTCase (Is q) (Is r) (Is scrut) (Is alts) frQ dcase lr lscrut lalts) =
    case freshSubstEqTy c (typeRepl s1) (typeRepl s2) q frQ of
        Refl -> case c1 of
            Refl -> case c2 of
                Refl -> case substUnreflect c dummyCoArg (unreflect s1) scrut Refl of
                    Refl -> case substUnreflect c dummyCoArg (unreflect s2) scrut Refl of
                        Refl -> case substUnreflects c dummyCoArg (unreflect s1) alts Refl of
                            Refl -> case substUnreflects c dummyCoArg (unreflect s2) alts Refl of
                                Refl -> case liftCo sig c g g' s1 s2 gamma r env lr of
                                    LiftedCo (Is er) dr -> case liftCo sig c g g' s1 s2 gamma scrut env lscrut of
                                        LiftedCo (Is es) ds -> case liftCos sig c g g' s1 s2 gamma alts env lalts of
                                            LiftedCos (Is ea) da ->
                                                let q' = substTy c (typeRepl s1) q
                                                    dc1 = tySubst sig c (relCtx g) (relCtx g') dummyCoArg (unreflect s1) (caseTerm q r scrut alts) (relSub g g' sub1) dcase
                                                    dc2 = tySubst sig c (relCtx g) (relCtx g') dummyCoArg (unreflect s2) (caseTerm q r scrut alts) (relSub g g' sub2) dcase
                                                 in LiftedCo (Is (CoCase q' er es ea)) (CCase dr ds da dc1 dc2)
liftCo sig c g g' s1 s2 gamma _ env@(LiftEnv c1 c2 sub1 sub2 _) (LTCaseR (Is q) (Is i) (Is k) (Is r) (Is scrut) (Is alts) frQ dcase li lr lscrut lalts) =
    case freshSubstEqTy c (typeRepl s1) (typeRepl s2) q frQ of
        Refl -> case c1 of
            Refl -> case c2 of
                Refl -> case substUnreflect c dummyCoArg (unreflect s1) scrut Refl of
                    Refl -> case substUnreflect c dummyCoArg (unreflect s2) scrut Refl of
                        Refl -> case substUnreflects c dummyCoArg (unreflect s1) alts Refl of
                            Refl -> case substUnreflects c dummyCoArg (unreflect s2) alts Refl of
                                Refl -> case liftCo sig c g g' s1 s2 gamma i env li of
                                    LiftedCo (Is ei) di -> case liftCo sig c g g' s1 s2 gamma r env lr of
                                        LiftedCo (Is er) dr -> case liftCo sig c g g' s1 s2 gamma scrut env lscrut of
                                            LiftedCo (Is es) ds -> case liftCos sig c g g' s1 s2 gamma alts env lalts of
                                                LiftedCos (Is ea) da ->
                                                    let q' = substTy c (typeRepl s1) q
                                                        k1 = substCo c (typeRepl s1) k
                                                        k2 = substCo c (typeRepl s2) k
                                                        dc1 = tySubst sig c (relCtx g) (relCtx g') dummyCoArg (unreflect s1) (retainedCaseTerm q i k r scrut alts) (relSub g g' sub1) dcase
                                                        dc2 = tySubst sig c (relCtx g) (relCtx g') dummyCoArg (unreflect s2) (retainedCaseTerm q i k r scrut alts) (relSub g g' sub2) dcase
                                                     in LiftedCo (Is (CoCaseR q' ei k1 k2 er es ea)) (CCaseR di dr ds da dc1 dc2)
liftCo sig c g g' s1 s2 gamma (TTm (ETLam tm _ _)) env@(LiftEnv _ _ sub1 sub2 _) (LTTLam (Is k) (Is body) (Is r) wk frK kr dbody lbody) =
    case freshSubstEqK c (typeRepl s1) (typeRepl s2) k frK of
        Refl -> case shiftTypeRepl Zero s1 of
            Refl -> case shiftTypeRepl Zero s2 of
                Refl ->
                    case liftEnvUnder sig c g g' s1 s2 gamma (EType k) (FEType frK) env of
                        env'@(LiftEnv c1' c2' _ _ _) ->
                            case c1' of
                                Refl -> case c2' of
                                    Refl -> case substUnreflect (Succ c) dummyCoArg (unreflect (shiftTy Zero s1)) body Refl of
                                        Refl -> case substUnreflect (Succ c) dummyCoArg (unreflect (shiftTy Zero s2)) body Refl of
                                            Refl ->
                                                case liftCo
                                                    sig
                                                    (Succ c)
                                                    (EType k : g)
                                                    (EType (substKind c (typeRepl s1) k) : g')
                                                    (shiftTy Zero s1)
                                                    (shiftTy Zero s2)
                                                    (shiftCo Zero gamma)
                                                    body
                                                    env'
                                                    lbody of
                                                    LiftedCo (Is eb) db ->
                                                        let k' = substKind c (typeRepl s1) k
                                                            wk' = wfKindSubst sig c g g' dummyCoArg (unreflect s1) k sub1 wk
                                                            kr1 = kindSubst sig (Succ c) (EType k : relCtx g) (EType k' : relCtx g') dummyCoArg (unreflect (shiftTy Zero s1)) r (under sig c (relCtx g') (relSub g g' sub1)) kr
                                                            du1 = tySubst sig (Succ c) (EType k : relCtx g) (EType k' : relCtx g') dummyCoArg (unreflect (shiftTy Zero s1)) (unreflect body) (under sig c (relCtx g') (relSub g g' sub1)) dbody
                                                            kr2 = kindSubst sig (Succ c) (EType k : relCtx g) (EType k' : relCtx g') dummyCoArg (unreflect (shiftTy Zero s2)) r (under sig c (relCtx g') (relSub g g' sub2)) kr
                                                            du2 = tySubst sig (Succ c) (EType k : relCtx g) (EType k' : relCtx g') dummyCoArg (unreflect (shiftTy Zero s2)) (unreflect body) (under sig c (relCtx g') (relSub g g' sub2)) dbody
                                                         in LiftedCo
                                                                (Is (CoTLam tm (KCoRefl k') eb))
                                                                (CTLam (sameKindTagRefl k') (KCRefl wk') wk' wk' db kr1 du1 kr2 du2)
liftCo sig c g g' s1 s2 gamma _ env@(LiftEnv _ _ sub1 sub2 _) (LTAbsurd (Is r) (Is co) kr dco ap lr) =
    case liftCo sig c g g' s1 s2 gamma r env lr of
        LiftedCo (Is er) dr ->
            let kr1 = kindSubst sig c g g' dummyCoArg (unreflect s1) r sub1 kr
                kr2 = kindSubst sig c g g' dummyCoArg (unreflect s2) r sub2 kr
                co1 = substCo c (typeRepl s1) co
                co2 = substCo c (typeRepl s2) co
                dc1 = coSubst sig c (relCtx g) (relCtx g') dummyCoArg (unreflect s1) co (relSub g g' sub1) dco
                dc2 = coSubst sig c (relCtx g) (relCtx g') dummyCoArg (unreflect s2) co (relSub g g' sub2) dco
             in LiftedCo
                    (Is (CoAbsurd er co1 co2))
                    (CAbsurd dr kr1 kr2 dc1 (apartSubst @c @(typeRepl s1) ap) dc2 (apartSubst @c @(typeRepl s2) ap))

-- | Pointwise 'liftCo' on a list of types.
liftCos ::
    foreach
        (sig :: Sig)
        (c :: Nat)
        (g :: List Entry)
        (g' :: List Entry)
        (s1 :: Ty)
        (s2 :: Ty)
        (gamma :: Co)
        (ts :: List Ty) ->
    LiftEnv sig c g g' s1 s2 gamma h ->
    LiftTys sig c g ts ->
    LiftedCos sig g' (substTys c (typeRepl s1) ts) (substTys c (typeRepl s2) ts)
liftCos _ _ _ _ _ _ _ [] _ LTysNil = LiftedCos (Is []) CoArgsNil
liftCos sig c g g' s1 s2 gamma (t : ts) env (LTysCons lt lts) =
    case liftCo sig c g g' s1 s2 gamma t env lt of
        LiftedCo (Is et) dt -> case liftCos sig c g g' s1 s2 gamma ts env lts of
            LiftedCos (Is ets) dts -> LiftedCos (Is (et : ets)) (CoArgsCons dt dts)

-- | Top-level specialization of Theorem C.90 at position @Zero@ for an irrelevant type variable.
liftCoZero ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (s1 :: Ty) (s2 :: Ty) (gamma :: Co) (t :: Ty) ->
    HasKind sig g s1 k ->
    HasKind sig g s2 k ->
    CoHas sig g gamma s1 s2 ->
    LiftTy sig Zero (EType k : g) t ->
    LiftedCo sig g (substTy Zero (typeRepl s1) t) (substTy Zero (typeRepl s2) t)
liftCoZero sig g k s1 s2 gamma t hs1 hs2 dgamma lt =
    liftCo sig Zero (EType k : g) g s1 s2 gamma t (liftEnvZero sig g s1 s2 gamma k hs1 hs2 dgamma) lt

-- | Top-level specialization of Theorem C.90 at position @Zero@ for a retained term variable.
liftCoZeroRet ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (e1 :: Expr) (e2 :: Expr) (gamma :: Co) (t :: Ty) ->
    HasType sig g e1 a ->
    HasType sig g e2 a ->
    CoHas sig g gamma (reflect e1) (reflect e2) ->
    LiftTy sig Zero (ERet a : g) t ->
    LiftedCo sig g (substTy Zero (typeRepl (reflect e1)) t) (substTy Zero (typeRepl (reflect e2)) t)
liftCoZeroRet sig g a e1 e2 gamma t de1 de2 dgamma lt =
    liftCo sig Zero (ERet a : g) g (reflect e1) (reflect e2) gamma t (liftEnvZeroRet sig g e1 e2 gamma a de1 de2 dgamma) lt
