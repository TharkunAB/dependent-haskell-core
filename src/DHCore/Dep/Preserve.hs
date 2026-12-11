{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Preservation for the second kernel (Pico Theorem C.46): a contextual step
keeps the type of an expression in every context @g@, without a coercion-free
assumption and without depending on consistency ("DHCore.Dep.Complete").
See Note [Preservation of the push].
-}
module DHCore.Dep.Preserve (
    SplitAppKind (..),
    AppChain (..),
    splitAppKind (..),
    stepReflect (..),
    preserveOpen (..),
    preserve (..),
    observeCase,
    observeCaseR,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (freshIndepTy)
import DHCore.Dep.Indexed (indexTypeScope)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Indexed.Fixed (fixedBoundK, fixedK, fixedTy, recoverK)
import DHCore.Dep.Lemmas (shiftSubstTy, substShiftTy, substShiftTys)
import DHCore.Dep.Meta (applyAlt, applyFunction, applyGAlt, fieldsOfAllTagTm, kindedCanon, reflectKind, typedCanon, unreflectTyping)
import DHCore.Dep.Params (
    AllCanonArgs,
    addNatSuccR,
    addNatZeroR,
    shiftReplNCoh,
    substParamsEqIterKind,
    substParamsEqIterTy,
    substParamsInstDK,
    substShiftArgs,
 )
import qualified DHCore.Dep.Params as Params
import DHCore.Dep.Preserve.Inversion (
    AppChain (..),
    SplitAppKind (..),
    splitAppKind (..),
 )
import DHCore.Dep.Preserve.Open (openVisible)
import DHCore.Dep.Preserve.Package (pushedPackageTypingOpen)
import DHCore.Dep.Preserve.PackageCase (openCaseAtWitness, openNestedAtWitness, openObserved)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Reflect (shiftCohRepl)
import DHCore.Dep.Rel (relWk, relWkCo, relWkKind, relWkRCo, relWkStep)
import DHCore.Dep.Retained (RetFunView (..), retFunView, retFunction)
import DHCore.Dep.Sig (
    AlgDecl (..),
    AlgEq (..),
    LookupAlg (..),
    galtTy,
    instSlotAt (..),
    lookupAlgUnique,
    lookupUnique,
    slotOrder (..),
 )
import DHCore.Dep.Step
import DHCore.Dep.StepLemmas (
    applyOrdSlotOrder,
    applySlotsFields,
    pushEsOrdRSlotOrder,
    pushKosOrdRSlotOrder,
    pushXsOrdRSlotOrder,
 )
import DHCore.Dep.StrictFields
import DHCore.Dep.Subst
import DHCore.Dep.Syntax
import DHCore.Dep.Trace (observedTerminal, remainingTrace)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Preservation of the push]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The step 'SPush' takes a nominal cast with a coercion @co@ (typed in @g@ by
the premise of 'SPush') from a constructor @ECon d j ts (slotOrder slots) xs
kos es@ to the constructor at the right type of @co@ (Note [The push into a
GADT constructor] in "DHCore.Dep.Step"). Unconditional endpoint uniqueness
('coUnique' / 'rcoUnique') identifies the target datatype spine @TCon d ts2@
directly from the coercion typing premise in any context @g@, without
consistency or @NoCoer g@.

For nominal 'SPush', 'kpushParamsOk' instantiates @CoRefl (conPushTy ks
slots)@ across the universal parameters via @CoInst@ and @CoNth@, producing a
coercion between the left and right 'slotsPushTy' telescopes. 'pushSlotsOk'
then walks @slots@ left to right, projecting each slot's coercion ('CoKindDom',
'KCoAllDom', 'CoCoArrL', 'CoCoArrR', 'CoDom', 'CoPiDom'), casting dependent existentials,
equations, and fields, and advancing the coercion with 'CoInst', 'CoInstR',
'CoCoInst', 'CoCod', 'CoGRefl', and 'CoGReflFun' (Pico Figure 5.14).

For representational 'SPushRCon', 'pushSlotsOkR' walks the telescope with a
'SlotPrefix' for each side and 'CFieldR'/'RCField', because representational
and phantom parameters cannot instantiate through 'CoNth' and 'CoInst'.
'paramsKind' instantiates each slot type by iterating 'kindSubst' over the
'EnvOk' telescope and bridging to 'substParams' through 'substParamsEqIterTy'
in "DHCore.Dep.Params".
-}

-- | Extract the parameter-kind well-formedness of an algebraic declaration from 'WfSig'.
wfKindsAt :: WfDecls sig ds -> LookupAlg ds d ks cs -> WfKinds sig [] ks
wfKindsAt wd (LookupAlg LHere alg) = case alg of
    AlgInd -> case wd of
        WfDeclsCons wk _ _ -> wk
    AlgCo -> case wd of
        WfDeclsCoCons wk _ _ -> wk
wfKindsAt wd (LookupAlg (LThere l) alg) = case wd of
    WfDeclsCons _ _ wd' -> wfKindsAt wd' (LookupAlg l alg)
    WfDeclsCoCons _ _ wd' -> wfKindsAt wd' (LookupAlg l alg)
    WfDeclsNew _ wd' -> wfKindsAt wd' (LookupAlg l alg)
    WfDeclsFamily _ _ _ wd' -> wfKindsAt wd' (LookupAlg l alg)

-- | Well-kinded/well-typed parameter and slot environment against a reversed telescope context.
type EnvOk :: Sig -> List Entry -> List Entry -> List Arg -> Type
data EnvOk sig g ps env where
    EnvNil :: EnvOk sig g [] []
    EnvType ::
        HasKind sig g t (substParamsKindD Zero env k) ->
        I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k ->
        EnvOk sig g ps env ->
        EnvOk sig g (EType k : ps) (ArgTy t : env)
    EnvRet ::
        Is e ->
        HasType sig g e (substParamsD Zero env f) ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
        EnvOk sig g ps env ->
        EnvOk sig g (ERet f : ps) (ArgTy (reflect e) : env)
    EnvCo ::
        Is co ->
        CoHas sig g co (substParamsD Zero env l) (substParamsD Zero env r) ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) l ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) r ->
        EnvOk sig g ps env ->
        EnvOk sig g (ECoer l r : ps) (ArgCo co : env)

-- | Widen a kind scoped with zero coercion variables to allow up to @n@ coercion variables.
widenImageK ::
    foreach (n :: Nat) (k :: Kind) ->
    I.ImageK (I.Bounds Zero n) k ->
    I.ImageK (I.Bounds n n) k
widenImageK n _ (I.ImageK (Is k0) Refl) = recoverK n (I.forgetK k0) (fixedBoundK Zero n LEZero k0)

-- | Accumulate 'KArgs' and 'WfKinds' into an 'EnvOk' over 'paramCtxAcc' and 'revAppendTys'.
kargsToEnvOk ::
    forall sig g ts env.
    foreach (ps :: List Entry) (ks :: List Kind) ->
    WfKinds sig ps ks ->
    EnvOk sig g ps (tyArgs env) ->
    KArgs sig g ts ks env ->
    EnvOk sig g (paramCtxAcc ps ks) (tyArgs (revAppendTys ts env))
kargsToEnvOk _ [] WfKindsNil eok KArgsNil = eok
kargsToEnvOk ps (k : ks) (WfKindsCons _ scK restWf) eok (KArgsCons kt rest) =
    kargsToEnvOk @sig @g (EType k : ps) ks restWf (EnvType kt (widenImageK (lenCtx ps) k scK) eok) rest

-- | The lengths of the telescope context and environment in 'EnvOk' match.
envLenEq :: EnvOk sig g ps env -> lenCtx ps :~: lenArgs env
envLenEq EnvNil = Refl
envLenEq (EnvType _ _ eok) = case envLenEq eok of Refl -> Refl
envLenEq (EnvRet _ _ _ eok) = case envLenEq eok of Refl -> Refl
envLenEq (EnvCo _ _ _ _ eok) = case envLenEq eok of Refl -> Refl

-- | Every type in an 'EnvOk' environment is canonical.
envAllCanon :: foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (env :: List Arg) -> EnvOk sig g ps env -> AllCanonArgs env
envAllCanon _ _ [] [] EnvNil = Params.ACANil
envAllCanon sig g (_ : ps) (ArgTy t : env) (EnvType kt _ eok) = Params.ACATy (kindedCanon t kt) (envAllCanon sig g ps env eok)
envAllCanon sig g (_ : ps) (ArgTy _ : env) (EnvRet (Is e) de _ eok) = case typedCanon sig e de of
    Refl -> Params.ACATy Refl (envAllCanon sig g ps env eok)
envAllCanon sig g (_ : ps) (ArgCo _ : env) (EnvCo _ _ _ _ eok) = Params.ACACo (envAllCanon sig g ps env eok)

-- | Append two contexts.
appendCtx :: List Entry -> List Entry -> List Entry
appendCtx [] ps = ps
appendCtx (en : loc) ps = en : appendCtx loc ps

-- | Append an empty context on the right.
appendCtxNil :: foreach (loc :: List Entry) -> appendCtx loc [] :~: loc
appendCtxNil [] = Refl
appendCtxNil (_ : loc) = case appendCtxNil loc of Refl -> Refl

-- | Append one entry to the end of a context.
snocCtx :: List Entry -> Entry -> List Entry
snocCtx [] b = [b]
snocCtx (en : loc) b = en : snocCtx loc b

-- | Length of 'snocCtx'.
lenCtxSnoc :: foreach (loc :: List Entry) (b :: Entry) -> lenCtx (snocCtx loc b) :~: Succ (lenCtx loc)
lenCtxSnoc [] _ = Refl
lenCtxSnoc (_ : loc) b = case lenCtxSnoc loc b of Refl -> Refl

-- | Associativity of 'snocCtx' and 'appendCtx'.
appendCtxSnoc :: foreach (loc :: List Entry) (b :: Entry) (ps :: List Entry) -> appendCtx (snocCtx loc b) ps :~: appendCtx loc (b : ps)
appendCtxSnoc [] _ _ = Refl
appendCtxSnoc (_ : loc) b ps = case appendCtxSnoc loc b ps of Refl -> Refl

-- | Shift a context entry @n@ times at position 0.
shiftEntryN :: Nat -> Entry -> Entry
shiftEntryN Zero en = en
shiftEntryN (Succ n) en = shiftEntry Zero (shiftEntryN n en)

-- | Substitute @s@ for the entry immediately below @loc@.
substCtx :: List Entry -> Repl -> List Entry
substCtx [] _ = []
substCtx (en : loc) s = substEntry (lenCtx loc) (shiftReplN (lenCtx loc) s) en : substCtx loc s

-- | Iterated single-variable substitution on a context entry.
iterSubstEntry :: Nat -> List Arg -> Entry -> Entry
iterSubstEntry d ts (EType k) = EType (iterSubstKind d ts k)
iterSubstEntry d ts (ETerm a) = ETerm (iterSubstTy d ts a)
iterSubstEntry d ts (ERet a) = ERet (iterSubstTy d ts a)
iterSubstEntry d ts (ECoer t1 t2) = ECoer (iterSubstTy d ts t1) (iterSubstTy d ts t2)
iterSubstEntry d ts (ECoerR t1 t2) = ECoerR (iterSubstTy d ts t1) (iterSubstTy d ts t2)
iterSubstEntry d ts (ETypeR a) = ETypeR (iterSubstTy d ts a)
iterSubstEntry d ts (ESizeOrd p) = ESizeOrd (iterSubstTy d ts p)
iterSubstEntry d ts (ESizeSub a b) = ESizeSub (iterSubstTy d ts a) (iterSubstTy d ts b)

-- | Empty list leaves 'iterSubstEntry' unchanged.
iterSubstEntryNil :: foreach (d :: Nat) (en :: Entry) -> iterSubstEntry d [] en :~: en
iterSubstEntryNil _ (EType _) = Refl
iterSubstEntryNil _ (ETerm _) = Refl
iterSubstEntryNil _ (ERet _) = Refl
iterSubstEntryNil _ (ECoer _ _) = Refl
iterSubstEntryNil _ (ECoerR _ _) = Refl
iterSubstEntryNil _ (ETypeR _) = Refl
iterSubstEntryNil _ (ESizeOrd _) = Refl
iterSubstEntryNil _ (ESizeSub _ _) = Refl

-- | One step of 'iterSubstEntry'.
substEntryIter ::
    foreach (d :: Nat) (u :: Arg) (us :: List Arg) (en :: Entry) ->
    substEntry d (shiftReplN d (argRepl u)) (iterSubstEntry (Succ d) us en) :~: iterSubstEntry d (u : us) en
substEntryIter _ _ _ (EType _) = Refl
substEntryIter _ _ _ (ETerm _) = Refl
substEntryIter _ _ _ (ERet _) = Refl
substEntryIter _ _ _ (ECoer _ _) = Refl
substEntryIter _ _ _ (ECoerR _ _) = Refl
substEntryIter _ _ _ (ETypeR _) = Refl
substEntryIter _ _ _ (ESizeOrd _) = Refl
substEntryIter _ _ _ (ESizeSub _ _) = Refl

-- | Iterated single-variable substitution on a local context prefix at base depth @d@.
iterSubstCtx :: Nat -> List Entry -> List Arg -> List Entry
iterSubstCtx _ [] _ = []
iterSubstCtx d (en : loc) ts = iterSubstEntry (addNat (lenCtx loc) d) ts en : iterSubstCtx d loc ts

-- | Empty list leaves 'iterSubstCtx' unchanged.
iterSubstCtxNil :: foreach (d :: Nat) (loc :: List Entry) -> iterSubstCtx d loc [] :~: loc
iterSubstCtxNil _ [] = Refl
iterSubstCtxNil d (en : loc) = case iterSubstEntryNil (addNat (lenCtx loc) d) en of
    Refl -> case iterSubstCtxNil d loc of Refl -> Refl

-- | 'iterSubstCtx' preserves context length.
lenIterSubstCtx :: foreach (d :: Nat) (loc :: List Entry) (ts :: List Arg) -> lenCtx (iterSubstCtx d loc ts) :~: lenCtx loc
lenIterSubstCtx _ [] _ = Refl
lenIterSubstCtx d (_ : loc) ts = case lenIterSubstCtx d loc ts of Refl -> Refl

-- | 'iterSubstCtx' distributes over 'snocCtx'.
iterSubstSnocCtx ::
    foreach (d :: Nat) (loc :: List Entry) (b :: Entry) (ts :: List Arg) ->
    iterSubstCtx d (snocCtx loc b) ts :~: snocCtx (iterSubstCtx (Succ d) loc ts) (iterSubstEntry d ts b)
iterSubstSnocCtx _ [] _ _ = Refl
iterSubstSnocCtx d (_ : loc) b ts = case lenCtxSnoc loc b of
    Refl -> case addNatSuccR (lenCtx loc) d of
        Refl -> case iterSubstSnocCtx d loc b ts of Refl -> Refl

-- | One 'substCtx' step advances 'iterSubstCtx' by one environment entry.
substCtxIter ::
    foreach (loc :: List Entry) (u :: Arg) (us :: List Arg) ->
    substCtx (iterSubstCtx (Succ Zero) loc us) (argRepl u) :~: iterSubstCtx Zero loc (u : us)
substCtxIter [] _ _ = Refl
substCtxIter (en : loc) u us = case lenIterSubstCtx (Succ Zero) loc us of
    Refl -> case addNatZeroR (lenCtx loc) of
        Refl -> case addNatSuccR (lenCtx loc) Zero of
            Refl -> case substEntryIter (lenCtx loc) u us en of
                Refl -> case substCtxIter loc u us of Refl -> Refl

-- | 'iterSubstKind' leaves 'KType' unchanged.
iterSubstKindKType :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstKind d ts KType :~: KType
iterSubstKindKType _ [] = Refl
iterSubstKindKType d (_ : ts) = case iterSubstKindKType (Succ d) ts of Refl -> Refl

-- | 'iterSubstKind' leaves a closed size-sort kind unchanged.
iterSubstKindSizeSort :: foreach (d :: Nat) (ts :: List Arg) (s :: SizeSort) -> iterSubstKind d ts (sizeSortKind s) :~: sizeSortKind s
iterSubstKindSizeSort _ [] _ = Refl
iterSubstKindSizeSort d (_ : ts) SortSize = case iterSubstKindSizeSort (Succ d) ts SortSize of Refl -> Refl
iterSubstKindSizeSort d (_ : ts) SortExtSize = case iterSubstKindSizeSort (Succ d) ts SortExtSize of Refl -> Refl

-- | 'iterSubstKind' leaves a closed size-order left kind unchanged.
iterSubstKindSizeOrdLeft ::
    foreach (d :: Nat) (ts :: List Arg) (rel :: SizeOrdRel) (s :: SizeSort) ->
    iterSubstKind d ts (sizeOrdLeftKind rel s) :~: sizeOrdLeftKind rel s
iterSubstKindSizeOrdLeft d ts SizeLt _ = iterSubstKindSizeSort d ts SortSize
iterSubstKindSizeOrdLeft d ts SizeLe s = iterSubstKindSizeSort d ts s

-- | Insert an entry at the bottom of a scoped telescope prefix without shifting any prefix entry.
insertBottom ::
    forall sig g tail e.
    foreach (ps :: List Entry) (env :: List Arg) ->
    EnvOk sig g ps env ->
    Insert (lenCtx ps) e (appendCtx ps tail) (appendCtx ps (e : tail))
insertBottom [] [] EnvNil = InsZ
insertBottom (_ : ps) (_ : env) (EnvType _ (I.ImageK (Is k0) Refl) eok) =
    case fixedK (lenCtx ps) k0 of
        Refl -> InsS (insertBottom @sig @g @tail @e ps env eok)
insertBottom (_ : ps) (_ : env) (EnvRet _ _ (I.ImageTy (Is f0) Refl) eok) =
    case fixedTy (lenCtx ps) f0 of
        Refl -> InsS (insertBottom @sig @g @tail @e ps env eok)
insertBottom (_ : ps) (_ : env) (EnvCo _ _ (I.ImageTy (Is l0) Refl) (I.ImageTy (Is r0) Refl) eok) =
    case fixedTy (lenCtx ps) l0 of
        Refl -> case fixedTy (lenCtx ps) r0 of
            Refl -> InsS (insertBottom @sig @g @tail @e ps env eok)

-- | Weaken a scoped declaration kinding derivation by appending a base context @tail@ at the bottom.
wkBottomKind ::
    foreach (sig :: Sig) (g :: List Entry) (tail :: List Entry) (ps :: List Entry) (env :: List Arg) (f :: Ty) ->
    EnvOk sig g ps env ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f KType ->
    HasKind sig (appendCtx ps tail) f KType
wkBottomKind _ _ [] ps _ _ _ _ hk = case appendCtxNil ps of Refl -> hk
wkBottomKind sig g (e : tail') ps env f eok sc@(I.ImageTy (Is f0) Refl) hk =
    let hk' = wkBottomKind sig g tail' ps env f eok sc hk
     in case fixedTy (lenCtx ps) f0 of
            Refl -> kindWk @e sig (lenCtx ps) (appendCtx ps tail') f (insertBottom @sig @g @tail' @e ps env eok) hk'

-- | Weaken a scoped size-sort kinding derivation by appending a base context @tail@ at the bottom.
wkBottomSizeSortKind ::
    foreach (sig :: Sig) (g :: List Entry) (tail :: List Entry) (ps :: List Entry) (env :: List Arg) (f :: Ty) (s :: SizeSort) ->
    EnvOk sig g ps env ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f (sizeSortKind s) ->
    HasKind sig (appendCtx ps tail) f (sizeSortKind s)
wkBottomSizeSortKind _ _ [] ps _ _ _ _ _ hk = case appendCtxNil ps of Refl -> hk
wkBottomSizeSortKind sig g (e : tail') ps env f s eok sc@(I.ImageTy (Is f0) Refl) hk =
    let hk' = wkBottomSizeSortKind sig g tail' ps env f s eok sc hk
     in case fixedTy (lenCtx ps) f0 of
            Refl -> case s of
                SortSize -> kindWk @e sig (lenCtx ps) (appendCtx ps tail') f (insertBottom @sig @g @tail' @e ps env eok) hk'
                SortExtSize -> kindWk @e sig (lenCtx ps) (appendCtx ps tail') f (insertBottom @sig @g @tail' @e ps env eok) hk'

-- | Lift a base substitution 'Hit' across a local prefix @loc@.
liftSub ::
    forall h0.
    foreach (sig :: Sig) (g :: List Entry) (k0 :: RArg) (e0 :: Expr) (loc :: List Entry) ->
    Is h0 ->
    Hit sig g k0 e0 h0 ->
    SubstAt
        sig
        (lenCtx loc)
        (appendCtx loc (h0 : g))
        (appendCtx (substCtx loc (cohEvidence k0 e0)) g)
        (shiftEvidenceN (lenCtx loc) k0)
        (shiftEN (lenCtx loc) e0)
        (shiftEntryN (lenCtx loc) h0)
liftSub _ _ _ _ [] ih hit = SZ ih hit
liftSub sig g k0 e0 (_ : loc) ih hit = case shiftReplNCoh (lenCtx loc) k0 e0 of
    Refl -> under sig (lenCtx loc) (appendCtx (substCtx loc (cohEvidence k0 e0)) g) (liftSub sig g k0 e0 loc ih hit)

-- | Instantiate a kinding derivation across a telescope environment 'EnvOk' over base context @g@.
envSubstKind ::
    forall k.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (env :: List Arg) (loc :: List Entry) (f :: Ty) ->
    EnvOk sig g ps env ->
    HasKind sig (appendCtx loc (appendCtx ps g)) f k ->
    HasKind sig (appendCtx (iterSubstCtx Zero loc env) g) (iterSubstTy (lenCtx loc) env f) (iterSubstKind (lenCtx loc) env k)
envSubstKind _ _ [] [] loc _ EnvNil hk = case iterSubstCtxNil Zero loc of
    Refl -> hk
envSubstKind sig g (EType k0 : ps) (ArgTy t0 : env) loc f (EnvType kt scK eok) hk =
    case appendCtxSnoc loc (EType k0) (appendCtx ps g) of
        Refl ->
            let hk1 = envSubstKind sig g ps env (snocCtx loc (EType k0)) f eok hk
             in case lenCtxSnoc loc (EType k0) of
                    Refl -> case iterSubstSnocCtx Zero loc (EType k0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterKind env k0 (envAllCanon sig g ps env eok) scK of
                                Refl ->
                                    let loc1 = iterSubstCtx (Succ Zero) loc env
                                        sub =
                                            liftSub
                                                sig
                                                g
                                                (RANom (CoRefl unitBody))
                                                (unreflect t0)
                                                loc1
                                                (Is (EType (substParamsKindD Zero env k0)))
                                                (HitType (Is t0) kt)
                                     in case appendCtxSnoc loc1 (EType (substParamsKindD Zero env k0)) g of
                                            Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                Refl -> case shiftReplNCoh (lenCtx loc) (RANom (CoRefl unitBody)) (unreflect t0) of
                                                    Refl -> case substCtxIter loc (ArgTy t0) env of
                                                        Refl ->
                                                            kindSubst
                                                                sig
                                                                (lenCtx loc)
                                                                (appendCtx loc1 (EType (substParamsKindD Zero env k0) : g))
                                                                (appendCtx (substCtx loc1 (typeRepl t0)) g)
                                                                (shiftEvidenceN (lenCtx loc) (RANom (CoRefl unitBody)))
                                                                (shiftEN (lenCtx loc) (unreflect t0))
                                                                (iterSubstTy (Succ (lenCtx loc)) env f)
                                                                sub
                                                                hk1
envSubstKind sig g (ERet f0 : ps) (ArgTy _ : env) loc f (EnvRet (Is e0) de scF eok) hk =
    case appendCtxSnoc loc (ERet f0) (appendCtx ps g) of
        Refl ->
            let hk1 = envSubstKind sig g ps env (snocCtx loc (ERet f0)) f eok hk
             in case lenCtxSnoc loc (ERet f0) of
                    Refl -> case iterSubstSnocCtx Zero loc (ERet f0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterTy env f0 (envAllCanon sig g ps env eok) scF of
                                Refl -> case typedCanon sig e0 de of
                                    Refl ->
                                        let loc1 = iterSubstCtx (Succ Zero) loc env
                                            sub =
                                                liftSub
                                                    sig
                                                    g
                                                    (RANom (CoRefl unitBody))
                                                    e0
                                                    loc1
                                                    (Is (ERet (substParamsD Zero env f0)))
                                                    (HitRet (Is e0) de)
                                         in case appendCtxSnoc loc1 (ERet (substParamsD Zero env f0)) g of
                                                Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                    Refl -> case shiftReplNCoh (lenCtx loc) (RANom (CoRefl unitBody)) e0 of
                                                        Refl -> case substCtxIter loc (ArgTy (reflect e0)) env of
                                                            Refl ->
                                                                kindSubst
                                                                    sig
                                                                    (lenCtx loc)
                                                                    (appendCtx loc1 (ERet (substParamsD Zero env f0) : g))
                                                                    (appendCtx (substCtx loc1 (termRepl e0)) g)
                                                                    (shiftEvidenceN (lenCtx loc) (RANom (CoRefl unitBody)))
                                                                    (shiftEN (lenCtx loc) e0)
                                                                    (iterSubstTy (Succ (lenCtx loc)) env f)
                                                                    sub
                                                                    hk1
envSubstKind sig g (ECoer l0 r0 : ps) (ArgCo c0 : env) loc f (EnvCo (Is _) dc scL scR eok) hk =
    case appendCtxSnoc loc (ECoer l0 r0) (appendCtx ps g) of
        Refl ->
            let hk1 = envSubstKind sig g ps env (snocCtx loc (ECoer l0 r0)) f eok hk
             in case lenCtxSnoc loc (ECoer l0 r0) of
                    Refl -> case iterSubstSnocCtx Zero loc (ECoer l0 r0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterTy env l0 (envAllCanon sig g ps env eok) scL of
                                Refl -> case substParamsEqIterTy env r0 (envAllCanon sig g ps env eok) scR of
                                    Refl ->
                                        let loc1 = iterSubstCtx (Succ Zero) loc env
                                            sub =
                                                liftSub
                                                    sig
                                                    g
                                                    (RANom c0)
                                                    (ETy unitBody)
                                                    loc1
                                                    (Is (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0)))
                                                    (HitCoer (Is c0) dc)
                                         in case appendCtxSnoc loc1 (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0)) g of
                                                Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                    Refl -> case shiftReplNCoh (lenCtx loc) (RANom c0) (ETy unitBody) of
                                                        Refl -> case substCtxIter loc (ArgCo c0) env of
                                                            Refl ->
                                                                kindSubst
                                                                    sig
                                                                    (lenCtx loc)
                                                                    (appendCtx loc1 (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0) : g))
                                                                    (appendCtx (substCtx loc1 (coerRepl c0)) g)
                                                                    (shiftEvidenceN (lenCtx loc) (RANom c0))
                                                                    (shiftEN (lenCtx loc) (ETy unitBody))
                                                                    (iterSubstTy (Succ (lenCtx loc)) env f)
                                                                    sub
                                                                    hk1

{- | A scoped slot type at well-kinded/well-typed arguments in @g@ is well
kinded. See Note [Preservation of the push].
-}
paramsKind ::
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) ->
    EnvOk sig g ps ts ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f KType ->
    HasKind sig g (substParamsD Zero ts f) KType
paramsKind sig g ps ts f eok scF hk =
    case envLenEq eok of
        Refl -> case substParamsEqIterTy ts f (envAllCanon sig g ps ts eok) scF of
            Refl -> case iterSubstKindKType Zero ts of
                Refl -> envSubstKind sig g ps ts [] f eok (wkBottomKind sig g g ps ts f eok scF hk)

-- | Instantiate the type of an erased existential index in a constructor slot.
paramsIndexKind ::
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) ->
    EnvOk sig g ps ts ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    WfKind sig ps (KTy f) ->
    WfKind sig g (KTy (substParamsD Zero ts f))
paramsIndexKind _ _ _ _ (TPrim _) _ _ WfKPrimIndex = WfKPrimIndex
paramsIndexKind sig g ps ts f eok sc (WfKTy kf) = WfKTy (paramsKind sig g ps ts f eok sc kf)

-- | Instantiate a scoped size-sort kinding derivation across a telescope environment.
paramsSizeSortKind ::
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) (s :: SizeSort) ->
    EnvOk sig g ps ts ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f (sizeSortKind s) ->
    HasKind sig g (substParamsD Zero ts f) (sizeSortKind s)
paramsSizeSortKind sig g ps ts f s eok scF hk =
    case envLenEq eok of
        Refl -> case substParamsEqIterTy ts f (envAllCanon sig g ps ts eok) scF of
            Refl -> case iterSubstKindSizeSort Zero ts s of
                Refl -> envSubstKind sig g ps ts [] f eok (wkBottomSizeSortKind sig g g ps ts f s eok scF hk)

-- | Instantiate a scoped size-order left-operand kinding derivation across a telescope environment.
paramsSizeOrdLeftKind ::
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) (rel :: SizeOrdRel) (s :: SizeSort) ->
    EnvOk sig g ps ts ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f (sizeOrdLeftKind rel s) ->
    HasKind sig g (substParamsD Zero ts f) (sizeOrdLeftKind rel s)
paramsSizeOrdLeftKind sig g ps ts f SizeLt _ eok scF hk = paramsSizeSortKind sig g ps ts f SortSize eok scF hk
paramsSizeOrdLeftKind sig g ps ts f SizeLe s eok scF hk = paramsSizeSortKind sig g ps ts f s eok scF hk

-- | Tail-recursive addition of a prefix slot-type offset @k@ and a local offset @m@.
plusR :: Nat -> Nat -> Nat
plusR Zero m = m
plusR (Succ k) m = plusR k (Succ m)

-- | A successor on the second argument of 'plusR' moves to the result.
plusRSuccR :: foreach (k :: Nat) (m :: Nat) -> plusR k (Succ m) :~: Succ (plusR k m)
plusRSuccR Zero _ = Refl
plusRSuccR (Succ k) m = plusRSuccR k (Succ m)

-- | Zero is a right unit of 'plusR'.
plusRZero :: foreach (k :: Nat) -> plusR k Zero :~: k
plusRZero Zero = Refl
plusRZero (Succ k) = case plusRSuccR k Zero of
    Refl -> case plusRZero k of
        Refl -> Refl

{- | Witness that @(slots, env, xs, kos, es)@ is reached from @(allSlots, env0, xs0, kos0, es0)@
after consuming a prefix of slots occupying @k@ slot-type indices.
-}
type SlotPrefix :: Nat -> List Slot -> List Arg -> List Ty -> List RArg -> List Expr -> List Slot -> List Arg -> List Ty -> List RArg -> List Expr -> Type
data SlotPrefix k allSlots env0 xs0 kos0 es0 slots env xs kos es where
    SPZ :: SlotPrefix Zero slots env xs kos es slots env xs kos es
    SPExT ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEx KType : slots) env (x : xs) kos es ->
        SlotPrefix k allSlots env0 xs0 kos0 es0 slots (ArgTy x : env) xs kos es
    SPExK ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEx (KTy a) : slots) env (x : xs) kos es ->
        SlotPrefix (Succ k) allSlots env0 xs0 kos0 es0 slots (ArgTy x : env) xs kos es
    SPExArr ::
        HigherKind k0 ->
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEx k0 : slots) env (x : xs) kos es ->
        SlotPrefix (Succ k) allSlots env0 xs0 kos0 es0 slots (ArgTy x : env) xs kos es
    SPEq ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEq (MkEqn l r) : slots) env xs (RANom c : kos) es ->
        SlotPrefix (Succ (Succ k)) allSlots env0 xs0 kos0 es0 slots (ArgCo c : env) xs kos es
    SPEqRep ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEqR (MkEqn l r) : slots) env xs (c : kos) es ->
        SlotPrefix (Succ (Succ k)) allSlots env0 xs0 kos0 es0 slots env xs kos es
    SPField ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SField mp f : slots) env xs kos (e : es) ->
        SlotPrefix (Succ k) allSlots env0 xs0 kos0 es0 slots (ArgTy (reflect e) : env) xs kos es
    SPPrim ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SPrimField p : slots) env xs kos (e : es) ->
        SlotPrefix (Succ k) allSlots env0 xs0 kos0 es0 slots env xs kos es
    SPSizeOrd ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SSizeOrd rel s l r : slots) env xs (c : kos) es ->
        SlotPrefix (Succ (Succ k)) allSlots env0 xs0 kos0 es0 slots env xs kos es

-- | Lift a local 'SlotAt' across a consumed 'SlotPrefix'.
spSlotAt ::
    SlotPrefix k allSlots env0 xs0 kos0 es0 slots env xs kos es ->
    SlotAt slots m f r ->
    SlotAt allSlots (plusR k m) f r
spSlotAt SPZ sa = sa
spSlotAt (SPExT sp) sa = spSlotAt sp (SAExTThere sa)
spSlotAt (SPExK sp) sa = spSlotAt sp (SAExKThere sa)
spSlotAt (SPExArr hk sp) sa = spSlotAt sp (SAExArrThere hk sa)
spSlotAt (SPEq sp) sa = spSlotAt sp (SAEqThere sa)
spSlotAt (SPEqRep sp) sa = spSlotAt sp (SAEqThereRep sa)
spSlotAt (SPField sp) sa = spSlotAt sp (SAFieldThere sa)
spSlotAt (SPPrim sp) sa = spSlotAt sp (SAPrimThere sa)
spSlotAt (SPSizeOrd sp) sa = spSlotAt sp (SASizeOrdThere sa)

-- | 'instSlotAt' at offset @plusR k m@ of the full telescope agrees with local offset @m@.
spInst ::
    SlotPrefix k allSlots env0 xs0 kos0 es0 slots env xs kos es ->
    foreach (m :: Nat) ->
    instSlotAt allSlots (plusR k m) env0 xs0 kos0 es0 :~: instSlotAt slots m env xs kos es
spInst SPZ _ = Refl
spInst (SPExT sp) m = spInst sp m
spInst (SPExK sp) m = spInst sp (Succ m)
spInst (SPExArr HKFun sp) m = spInst sp (Succ m)
spInst (SPExArr HKCoFun sp) m = spInst sp (Succ m)
spInst (SPEq sp) m = spInst sp (Succ (Succ m))
spInst (SPEqRep sp) m = spInst sp (Succ (Succ m))
spInst (SPField sp) m = spInst sp (Succ m)
spInst (SPPrim sp) m = spInst sp (Succ m)
spInst (SPSizeOrd sp) m = spInst sp (Succ (Succ m))

-- | Convert an 'AppChain' over @substParamsKind env (declKind ks)@ into 'KArgs'.
appChainToKArgs ::
    forall sig g.
    foreach (f :: Ty) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    AppChain sig g f (substParamsKind env (declKind ks)) ts KType ->
    KArgs sig g ts ks env
appChainToKArgs _ [] [] _ ACNil = KArgsNil
appChainToKArgs f (t : ts) (k0 : ks) env (ACCons ka _ rest) =
    case kindedCanon t ka of
        Refl -> case substParamsInstDK Zero (unreflect t) Refl (ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env)) Refl (declKind ks) of
            Refl -> case substShiftArgs Zero (typeRepl t) (tyArgs env) of
                Refl -> KArgsCons ka (appChainToKArgs (TApp f t) ts ks (t : env) rest)
appChainToKArgs _ (_ : _) [] _ ac = case ac of {}
appChainToKArgs _ [] (_ : _) _ ac = case ac of {}

-- | 'tConSpineAcc' on 'applyTyArgs' driven by 'KArgs' (needs no retained argument list).
tConSpineAccKArgs ::
    forall sig g f ts ks env acc.
    KArgs sig g ts ks env ->
    tConSpineAcc (applyTyArgs f ts) acc :~: tConSpineAcc f (appendTys ts acc)
tConSpineAccKArgs KArgsNil = Refl
tConSpineAccKArgs (KArgsCons (_ :: HasKind sig g t kt) rest) =
    tConSpineAccKArgs @_ @_ @(TApp f t) @_ @_ @_ @acc rest

-- | Right identity of 'appendTys' driven by 'KArgs'.
appendTysNilKArgs ::
    forall sig g ts ks env.
    KArgs sig g ts ks env ->
    appendTys ts [] :~: ts
appendTysNilKArgs KArgsNil = Refl
appendTysNilKArgs (KArgsCons _ rest) = case appendTysNilKArgs rest of Refl -> Refl

-- | Injectivity witness for 'tConApp'.
data ConAppEq (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) where
    ConAppEq :: ConAppEq d ts d ts

-- | Injectivity of 'tConApp', driven by 'LookupAlg' and 'KArgs' for the second head and argument list.
tConAppInjKArgs ::
    forall sig g d1 ts1 d2 ks2 cs2 ts2 env2.
    foreach (d1 :: Nat) (ts1 :: List Ty) ->
    LookupAlg sig d2 ks2 cs2 ->
    KArgs sig g ts2 ks2 env2 ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    ConAppEq d1 ts1 d2 ts2
tConAppInjKArgs d1 ts1 _ ka2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineAccKArgs @_ @_ @(TCon d2) @_ @_ @_ @[] ka2 of
        Refl -> case appendTysNilKArgs ka2 of
            Refl -> case eq of
                Refl -> ConAppEq

-- | 'KArgs' witnesses 'sameLenKinds'.
kargsSameLenKinds :: KArgs sig g ts ks env -> sameLenKinds ks ts :~: True
kargsSameLenKinds KArgsNil = Refl
kargsSameLenKinds (KArgsCons _ rest) = kargsSameLenKinds rest

-- | 'iterSubstKind' distributes over 'KTy'.
iterSubstKindKTy :: foreach (d :: Nat) (ts :: List Arg) (f :: Ty) -> iterSubstKind d ts (KTy f) :~: KTy (iterSubstTy d ts f)
iterSubstKindKTy _ [] _ = Refl
iterSubstKindKTy d (_ : ts) f = case iterSubstKindKTy (Succ d) ts f of Refl -> Refl

-- | 'iterSubstKind' distributes over 'KFun'.
iterSubstKindKFun ::
    foreach (d :: Nat) (ts :: List Arg) (m :: Ty) (k1 :: Kind) (k2 :: Kind) ->
    iterSubstKind d ts (KFun m k1 k2) :~: KFun (iterSubstTy d ts m) (iterSubstKind d ts k1) (iterSubstKind (Succ d) ts k2)
iterSubstKindKFun _ [] _ _ _ = Refl
iterSubstKindKFun d (_ : ts) m k1 k2 = case iterSubstKindKFun (Succ d) ts m k1 k2 of Refl -> Refl

-- | 'iterSubstKind' distributes over 'KCoFun'.
iterSubstKindKCoFun ::
    foreach (d :: Nat) (ts :: List Arg) (t1 :: Ty) (t2 :: Ty) (k :: Kind) ->
    iterSubstKind d ts (KCoFun t1 t2 k) :~: KCoFun (iterSubstTy d ts t1) (iterSubstTy d ts t2) (iterSubstKind (Succ d) ts k)
iterSubstKindKCoFun _ [] _ _ _ = Refl
iterSubstKindKCoFun d (_ : ts) t1 t2 k = case iterSubstKindKCoFun (Succ d) ts t1 t2 k of Refl -> Refl

-- | 'iterSubstTy' leaves the closed unmatchable flag unchanged.
iterSubstUnm :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstTy d ts (TTm (EMatch Unmatchable)) :~: TTm (EMatch Unmatchable)
iterSubstUnm _ [] = Refl
iterSubstUnm d (_ : ts) = case iterSubstUnm (Succ d) ts of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TAll'.
iterSubstTAll ::
    forall (tm :: TermMode).
    foreach (d :: Nat) (ts :: List Arg) (m :: Ty) (k :: Kind) (b :: Ty) ->
    iterSubstTy d ts (TAll tm m k b) :~: TAll tm (iterSubstTy d ts m) (iterSubstKind d ts k) (iterSubstTy (Succ d) ts b)
iterSubstTAll _ [] _ _ _ = Refl
iterSubstTAll d (_ : ts) m k b = case iterSubstTAll @tm (Succ d) ts m k b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TArr'.
iterSubstTArr ::
    forall (tm :: TermMode).
    foreach (d :: Nat) (ts :: List Arg) (m :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    iterSubstTy d ts (TArr tm m mp a b) :~: TArr tm (iterSubstTy d ts m) (iterSubstTy d ts mp) (iterSubstTy d ts a) (iterSubstTy d ts b)
iterSubstTArr _ [] _ _ _ _ = Refl
iterSubstTArr d (_ : ts) m mp a b = case iterSubstTArr @tm (Succ d) ts m mp a b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TPi'.
iterSubstTPi ::
    forall (tm :: TermMode).
    foreach (d :: Nat) (ts :: List Arg) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    iterSubstTy d ts (TPi tm vis mp a b) :~: TPi tm vis (iterSubstTy d ts mp) (iterSubstTy d ts a) (iterSubstTy (Succ d) ts b)
iterSubstTPi _ [] _ _ _ _ = Refl
iterSubstTPi d (_ : ts) vis mp a b = case iterSubstTPi @tm (Succ d) ts vis mp a b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TCoArr'.
iterSubstTCoArr ::
    foreach (d :: Nat) (ts :: List Arg) (l :: Ty) (r :: Ty) (b :: Ty) ->
    iterSubstTy d ts (TCoArr l r b) :~: TCoArr (iterSubstTy d ts l) (iterSubstTy d ts r) (iterSubstTy (Succ d) ts b)
iterSubstTCoArr _ [] _ _ _ = Refl
iterSubstTCoArr d (_ : ts) l r b = case iterSubstTCoArr (Succ d) ts l r b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TSizeArr'.
iterSubstTSizeArr ::
    foreach (d :: Nat) (ts :: List Arg) (p :: Ty) (b :: Ty) ->
    iterSubstTy d ts (TSizeArr p b) :~: TSizeArr (iterSubstTy d ts p) (iterSubstTy d ts b)
iterSubstTSizeArr _ [] _ _ = Refl
iterSubstTSizeArr d (_ : ts) p b = case iterSubstTSizeArr (Succ d) ts p b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'sizeOrdPred'.
iterSubstSizeOrdPred ::
    foreach (d :: Nat) (ts :: List Arg) (rel :: SizeOrdRel) (s :: SizeSort) (l :: Ty) (r :: Ty) ->
    iterSubstTy d ts (sizeOrdPred rel s l r) :~: sizeOrdPred rel s (iterSubstTy d ts l) (iterSubstTy d ts r)
iterSubstSizeOrdPred _ [] _ _ _ _ = Refl
iterSubstSizeOrdPred d (_ : ts) SizeLt s l r = case iterSubstSizeOrdPred (Succ d) ts SizeLt s l r of Refl -> Refl
iterSubstSizeOrdPred d (_ : ts) SizeLe s l r = case iterSubstSizeOrdPred (Succ d) ts SizeLe s l r of Refl -> Refl

-- | A well-formed slot telescope produces a scoped 'slotsPushTy'.
slotsPushTyImage ::
    foreach (sig :: Sig) (ps :: List Entry) (slots :: List Slot) ->
    WfSlots sig ps slots ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) (slotsPushTy slots)
slotsPushTyImage _ _ [] WfSlotsNil = I.ImageTy (Is I.TMatchability) Refl
slotsPushTyImage sig ps (SEx k : slots) (WfSlotsEx _ (I.ImageK (Is k0) Refl) wf) =
    case slotsPushTyImage sig (EType k : ps) slots wf of
        I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TAll ModeP (I.TTm (I.EMatch Unmatchable)) k0 b0)) Refl
slotsPushTyImage sig ps (SEq (MkEqn l rt) : slots) (WfSlotsEq _ _ (I.ImageTy (Is l0) Refl) (I.ImageTy (Is r0) Refl) wf) =
    case slotsPushTyImage sig (ECoer l rt : ps) slots wf of
        I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TCoArr l0 r0 b0)) Refl
slotsPushTyImage sig ps (SEqR _ : slots) (WfSlotsEqR _ _ (I.ImageTy (Is l0) Refl) (I.ImageTy (Is r0) Refl) wf) =
    case slotsPushTyImage sig ps slots wf of
        I.ImageTy (Is b0) Refl ->
            I.ImageTy (Is (I.TArr ModeP (I.TTm (I.EMatch Unmatchable)) I.TMultMany l0 (I.TArr ModeP (I.TTm (I.EMatch Unmatchable)) I.TMultMany r0 b0))) Refl
slotsPushTyImage sig ps (SPrimField _ : slots) (WfSlotsPrim wf) =
    slotsPushTyImage sig ps slots wf
slotsPushTyImage sig ps (SSizeOrd rel s _ _ : slots) (WfSlotsSizeOrd _ _ (I.ImageTy (Is l0) Refl) (I.ImageTy (Is r0) Refl) wf) =
    case slotsPushTyImage sig ps slots wf of
        I.ImageTy (Is b0) Refl -> case rel of
            SizeLt -> I.ImageTy (Is (I.TSizeArr (I.TSizeLt s l0 r0) b0)) Refl
            SizeLe -> I.ImageTy (Is (I.TSizeArr (I.TSizeLe s l0 r0) b0)) Refl
slotsPushTyImage sig ps (SField _ f : slots) (WfSlotsField _ (I.ImageTy (Is mp0) Refl) _ (I.ImageTy (Is f0) Refl) wf) =
    case slotsPushTyImage sig (ERet f : ps) slots wf of
        I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TPi ModeP Specified mp0 f0 b0)) Refl

-- | A well-formed constructor declaration produces a scoped 'conPushTy'.
conPushTyImage ::
    foreach (sig :: Sig) (ps :: List Entry) (ks :: List Kind) (slots :: List Slot) ->
    WfKinds sig ps ks ->
    WfSlots sig (paramCtxAcc ps ks) slots ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) (conPushTy ks slots)
conPushTyImage sig ps [] slots WfKindsNil wf = slotsPushTyImage sig ps slots wf
conPushTyImage sig ps (k : ks) slots (WfKindsCons _ scK wfKs) wfSlots =
    case widenImageK (lenCtx ps) k scK of
        I.ImageK (Is k0) Refl -> case conPushTyImage sig (EType k : ps) ks slots wfKs wfSlots of
            I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TAll ModeP (I.TTm (I.EMatch Unmatchable)) k0 b0)) Refl

-- | A well-formed slot telescope produces a well-kinded 'slotsPushTy'.
slotsPushTyKind ::
    foreach (sig :: Sig) (ps :: List Entry) (slots :: List Slot) ->
    WfSlots sig ps slots ->
    HasKind sig ps (slotsPushTy slots) KType
slotsPushTyKind _ _ [] WfSlotsNil = KMatchability
slotsPushTyKind sig ps (SEx k : slots) (WfSlotsEx wk _ wf) =
    KAll (KTm TyMatch Refl) wk (slotsPushTyKind sig (EType k : ps) slots wf)
slotsPushTyKind sig ps (SEq (MkEqn l rt) : slots) (WfSlotsEq hl hr _ _ wf) =
    KCoArr hl hr (slotsPushTyKind sig (ECoer l rt : ps) slots wf)
slotsPushTyKind sig ps (SEqR _ : slots) (WfSlotsEqR hl hr _ _ wf) =
    KArr (KTm TyMatch Refl) KMultMany hl (KArr (KTm TyMatch Refl) KMultMany hr (slotsPushTyKind sig ps slots wf))
slotsPushTyKind sig ps (SPrimField _ : slots) (WfSlotsPrim wf) = slotsPushTyKind sig ps slots wf
slotsPushTyKind sig ps (SSizeOrd rel _ _ _ : slots) (WfSlotsSizeOrd hl hr _ _ wf) = case rel of
    SizeLt -> KSizeArr (KSizeLt hl hr) (slotsPushTyKind sig ps slots wf)
    SizeLe -> KSizeArr (KSizeLe hl hr) (slotsPushTyKind sig ps slots wf)
slotsPushTyKind sig ps (SField _ f : slots) (WfSlotsField hm _ hf _ wf) =
    KPi Refl hm hf (slotsPushTyKind sig (ERet f : ps) slots wf)

-- | A well-formed constructor declaration produces a well-kinded 'conPushTy'.
conPushTyKind ::
    foreach (sig :: Sig) (ps :: List Entry) (ks :: List Kind) (slots :: List Slot) ->
    WfKinds sig ps ks ->
    WfSlots sig (paramCtxAcc ps ks) slots ->
    HasKind sig ps (conPushTy ks slots) KType
conPushTyKind sig ps [] slots WfKindsNil wf = slotsPushTyKind sig ps slots wf
conPushTyKind sig ps (k : ks) slots (WfKindsCons wk _ wfKs) wfSlots =
    KAll (KTm TyMatch Refl) wk (conPushTyKind sig (EType k : ps) ks slots wfKs wfSlots)

-- | Witness that @suf@ is the suffix of @ts@ starting at position @i@.
type SuffixLookup :: List Ty -> Nat -> List Ty -> Type
data SuffixLookup ts i suf where
    SLNil :: SuffixLookup ts i []
    SLCons :: Lookup ts i t -> SuffixLookup ts (Succ i) suf -> SuffixLookup ts i (t : suf)

-- | Shift a 'SuffixLookup' under one cons cell.
liftSuffixLookup :: SuffixLookup ts i suf -> SuffixLookup (x : ts) (Succ i) suf
liftSuffixLookup SLNil = SLNil
liftSuffixLookup (SLCons l rest) = SLCons (LThere l) (liftSuffixLookup rest)

-- | Build the full 'SuffixLookup' for a list starting at @Zero@.
mkSuffixLookup :: foreach (ts :: List Ty) -> SuffixLookup ts Zero ts
mkSuffixLookup [] = SLNil
mkSuffixLookup (_ : ts) = SLCons LHere (liftSuffixLookup (mkSuffixLookup ts))

-- | Instantiate the nominal constructor push coercion across universal parameters.
kpushParamsOk ::
    forall d ts1 ts2 u1 u2.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ks :: List Kind) (slots :: List Slot) (co :: Co) (c :: Co) (i :: Nat) (rem1 :: List Ty) (rem2 :: List Ty) (env1 :: List Ty) (env2 :: List Ty) ->
    CoHas sig g co u1 u2 ->
    tConSpine u1 :~: IsConSpine d ts1 ->
    tConSpine u2 :~: IsConSpine d ts2 ->
    SuffixLookup ts1 i rem1 ->
    SuffixLookup ts2 i rem2 ->
    WfKinds sig ps ks ->
    EnvOk sig g ps (tyArgs env1) ->
    EnvOk sig g ps (tyArgs env2) ->
    KArgs sig g rem1 ks env1 ->
    KArgs sig g rem2 ks env2 ->
    CoHas sig g c (iterSubstTy Zero (tyArgs env1) (conPushTy ks slots)) (iterSubstTy Zero (tyArgs env2) (conPushTy ks slots)) ->
    CoHas
        sig
        g
        (kpushParams ks co c i)
        (iterSubstTy Zero (tyArgs (revAppendTys rem1 env1)) (slotsPushTy slots))
        (iterSubstTy Zero (tyArgs (revAppendTys rem2 env2)) (slotsPushTy slots))
kpushParamsOk _ _ _ [] _ _ _ _ [] [] _ _ _ _ _ SLNil SLNil WfKindsNil _ _ KArgsNil KArgsNil dc = dc
kpushParamsOk sig g ps (k : ks) slots co c i (t1 : rem1) (t2 : rem2) env1 env2 dco eqSp1 eqSp2 (SLCons l1 sl1) (SLCons l2 sl2) (WfKindsCons _ scK wfKs) eok1 eok2 (KArgsCons hk1 ka1) (KArgsCons hk2 ka2) dc =
    let scKw = widenImageK (lenCtx ps) k scK
     in case iterSubstTAll @ModeP Zero (tyArgs env1) (TTm (EMatch Unmatchable)) k (conPushTy ks slots) of
            Refl -> case iterSubstTAll @ModeP Zero (tyArgs env2) (TTm (EMatch Unmatchable)) k (conPushTy ks slots) of
                Refl -> case iterSubstUnm Zero (tyArgs env1) of
                    Refl -> case iterSubstUnm Zero (tyArgs env2) of
                        Refl -> case envLenEq eok1 of
                            Refl -> case envLenEq eok2 of
                                Refl -> case substParamsEqIterKind (tyArgs env1) k (envAllCanon sig g ps (tyArgs env1) eok1) scKw of
                                    Refl -> case substParamsEqIterKind (tyArgs env2) k (envAllCanon sig g ps (tyArgs env2) eok2) scKw of
                                        Refl ->
                                            kpushParamsOk
                                                sig
                                                g
                                                (EType k : ps)
                                                ks
                                                slots
                                                co
                                                (CoInst c (CoNth i co))
                                                (Succ i)
                                                rem1
                                                rem2
                                                (t1 : env1)
                                                (t2 : env2)
                                                dco
                                                eqSp1
                                                eqSp2
                                                sl1
                                                sl2
                                                wfKs
                                                (EnvType hk1 scKw eok1)
                                                (EnvType hk2 scKw eok2)
                                                ka1
                                                ka2
                                                (CInst dc (CNthCon dco eqSp1 eqSp2 l1 l2) hk1 hk2)

{- | The pushed arguments of a constructor under a nominal coercion via Pico's
@build_kpush_co@ (thesis, Section 5.9, Figure 5.14). See Note [Preservation of the push].
-}
pushSlotsOk ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env1 :: List Arg) (env2 :: List Arg) (ps :: List Entry) ->
    EnvOk sig g ps env1 ->
    EnvOk sig g ps env2 ->
    CoHas sig g c (iterSubstTy Zero env1 (slotsPushTy slots)) (iterSubstTy Zero env2 (slotsPushTy slots)) ->
    WfSlots sig ps slots ->
    SlotsOk sig g slots xs kos es env1 ->
    SlotsOk sig g slots (kpushXs slots c xs kos es) (kpushKos slots c xs kos es) (kpushEs slots c xs kos es) env2
pushSlotsOk _ _ [] _ [] [] [] _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOk _ _ (SEx (KUnboxed _) : _) _ _ _ _ _ _ _ _ _ _ (WfSlotsEx wk _ _) _ = case wk of {}
pushSlotsOk sig g (SEx KType : slots) c (x : xs) kos es env1 env2 ps eok1 eok2 dc (WfSlotsEx WfKType sc wf) (SlotsEx kx rest) =
    case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) KType (slotsPushTy slots) of
        Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) KType (slotsPushTy slots) of
            Refl -> case iterSubstKindKType Zero env1 of
                Refl -> case iterSubstKindKType Zero env2 of
                    Refl ->
                        SlotsEx
                            kx
                            ( pushSlotsOk
                                sig
                                g
                                slots
                                (CoInst c (CoRefl x))
                                xs
                                kos
                                es
                                (ArgTy x : env1)
                                (ArgTy x : env2)
                                (EType KType : ps)
                                (EnvType kx sc eok1)
                                (EnvType kx sc eok2)
                                (CInst dc (CRefl kx) kx kx)
                                wf
                                rest
                            )
pushSlotsOk sig g (SEx (KTy f) : slots) c (x : xs) kos es env1 env2 ps eok1 eok2 dc (WfSlotsEx wk sc wf) (SlotsEx kx rest) =
    case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) (KTy f) (slotsPushTy slots) of
        Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) (KTy f) (slotsPushTy slots) of
            Refl -> case iterSubstKindKTy Zero env1 f of
                Refl -> case iterSubstKindKTy Zero env2 f of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterTy env1 f (envAllCanon sig g ps env1 eok1) (indexTypeScope sc) of
                                Refl -> case substParamsEqIterTy env2 f (envAllCanon sig g ps env2 eok2) (indexTypeScope sc) of
                                    Refl ->
                                        let kco = CKindDom (KCAllDom (RCSub dc))
                                            wk2 = case paramsIndexKind sig g ps env2 f eok2 (indexTypeScope sc) wk of
                                                WfKPrimIndex -> WfKPrimIndex
                                                WfKTy ka -> WfKTy (relWkKind g ka)
                                            kx' = KTm (castIndex wk2 (unreflectTyping g x kx) (relWkCo g kco)) Refl
                                            x' = TTm (ECast (unreflect x) (CoKindDom (KCoAllDom (RCoSub c))))
                                         in SlotsEx
                                                kx'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c)))))
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy x : env1)
                                                    (ArgTy x' : env2)
                                                    (EType (KTy f) : ps)
                                                    (EnvType kx sc eok1)
                                                    (EnvType kx' sc eok2)
                                                    (CInst dc (CGRefl kx kco kx') kx kx')
                                                    wf
                                                    rest
                                                )
pushSlotsOk sig g (SEx (KFun m k1 k2) : slots) c (x : xs) kos es env1 env2 ps eok1 eok2 dc (WfSlotsEx (WfKFun _ _ _ _) scK wf) (SlotsEx kx rest) =
    case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) (KFun m k1 k2) (slotsPushTy slots) of
        Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) (KFun m k1 k2) (slotsPushTy slots) of
            Refl -> case iterSubstKindKFun Zero env1 m k1 k2 of
                Refl -> case iterSubstKindKFun Zero env2 m k1 k2 of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterKind env1 (KFun m k1 k2) (envAllCanon sig g ps env1 eok1) scK of
                                Refl -> case substParamsEqIterKind env2 (KFun m k1 k2) (envAllCanon sig g ps env2 eok2) scK of
                                    Refl ->
                                        let kx' = KCast SHKFun kx (KCAllDom (RCSub dc))
                                            x' = TCast x (KCoAllDom (RCoSub c))
                                         in SlotsEx
                                                kx'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c))))
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy x : env1)
                                                    (ArgTy x' : env2)
                                                    (EType (KFun m k1 k2) : ps)
                                                    (EnvType kx scK eok1)
                                                    (EnvType kx' scK eok2)
                                                    (CInst dc (CGReflFun kx') kx kx')
                                                    wf
                                                    rest
                                                )
pushSlotsOk sig g (SEx (KCoFun t1 t2 k) : slots) c (x : xs) kos es env1 env2 ps eok1 eok2 dc (WfSlotsEx (WfKCoFun _ _ _ _) scK wf) (SlotsEx kx rest) =
    case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) (KCoFun t1 t2 k) (slotsPushTy slots) of
        Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) (KCoFun t1 t2 k) (slotsPushTy slots) of
            Refl -> case iterSubstKindKCoFun Zero env1 t1 t2 k of
                Refl -> case iterSubstKindKCoFun Zero env2 t1 t2 k of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterKind env1 (KCoFun t1 t2 k) (envAllCanon sig g ps env1 eok1) scK of
                                Refl -> case substParamsEqIterKind env2 (KCoFun t1 t2 k) (envAllCanon sig g ps env2 eok2) scK of
                                    Refl ->
                                        let kx' = KCast SHKCoFun kx (KCAllDom (RCSub dc))
                                            x' = TCast x (KCoAllDom (RCoSub c))
                                         in SlotsEx
                                                kx'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c))))
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy x : env1)
                                                    (ArgTy x' : env2)
                                                    (EType (KCoFun t1 t2 k) : ps)
                                                    (EnvType kx scK eok1)
                                                    (EnvType kx' scK eok2)
                                                    (CInst dc (CGReflFun kx') kx kx')
                                                    wf
                                                    rest
                                                )
pushSlotsOk sig g (SEq (MkEqn l rt) : slots) c xs (RANom ko : kos) es env1 env2 ps eok1 eok2 dc (WfSlotsEq _ _ scL scR wf) (SlotsEq dk rest) =
    case iterSubstTCoArr Zero env1 l rt (slotsPushTy slots) of
        Refl -> case iterSubstTCoArr Zero env2 l rt (slotsPushTy slots) of
            Refl -> case envLenEq eok1 of
                Refl -> case envLenEq eok2 of
                    Refl -> case substParamsEqIterTy env1 l (envAllCanon sig g ps env1 eok1) scL of
                        Refl -> case substParamsEqIterTy env1 rt (envAllCanon sig g ps env1 eok1) scR of
                            Refl -> case substParamsEqIterTy env2 l (envAllCanon sig g ps env2 eok2) scL of
                                Refl -> case substParamsEqIterTy env2 rt (envAllCanon sig g ps env2 eok2) scR of
                                    Refl ->
                                        let cL = CCoArrL (RCSub dc)
                                            cR = CCoArrR (RCSub dc)
                                            ko' = CoTrans (CoSym (CoCoArrL (RCoSub c))) (CoTrans ko (CoCoArrR (RCoSub c)))
                                            dk' = CTrans (CSym cL) (CTrans dk cR)
                                         in SlotsEq
                                                dk'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoCoInst c ko ko')
                                                    xs
                                                    kos
                                                    es
                                                    (ArgCo ko : env1)
                                                    (ArgCo ko' : env2)
                                                    (ECoer l rt : ps)
                                                    (EnvCo (Is ko) dk scL scR eok1)
                                                    (EnvCo (Is ko') dk' scL scR eok2)
                                                    (CCoInst dc dk dk')
                                                    wf
                                                    rest
                                                )
pushSlotsOk sig g (SEqR (MkEqn l rt) : slots) c xs (RARep _ : kos) es env1 env2 ps eok1 eok2 dc (WfSlotsEqR _ _ scL scR wf) (SlotsEqR dk rest) =
    case iterSubstTArr @ModeP Zero env1 (TTm (EMatch Unmatchable)) TMultMany l (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany rt (slotsPushTy slots)) of
        Refl -> case iterSubstTArr @ModeP Zero env2 (TTm (EMatch Unmatchable)) TMultMany l (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany rt (slotsPushTy slots)) of
            Refl -> case iterSubstTArr @ModeP Zero env1 (TTm (EMatch Unmatchable)) TMultMany rt (slotsPushTy slots) of
                Refl -> case iterSubstTArr @ModeP Zero env2 (TTm (EMatch Unmatchable)) TMultMany rt (slotsPushTy slots) of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterTy env1 l (envAllCanon sig g ps env1 eok1) scL of
                                Refl -> case substParamsEqIterTy env1 rt (envAllCanon sig g ps env1 eok1) scR of
                                    Refl -> case substParamsEqIterTy env2 l (envAllCanon sig g ps env2 eok2) scL of
                                        Refl -> case substParamsEqIterTy env2 rt (envAllCanon sig g ps env2 eok2) scR of
                                            Refl ->
                                                let cL = CDom OrdinaryFun OrdinaryFun dc
                                                    cR = CDom OrdinaryFun OrdinaryFun (CCod dc)
                                                 in SlotsEqR
                                                        (RCTrans (RCSym (RCSub cL)) (RCTrans dk (RCSub cR)))
                                                        (pushSlotsOk sig g slots (CoCod (CoCod c)) xs kos es env1 env2 ps eok1 eok2 (CCod (CCod dc)) wf rest)
pushSlotsOk sig g (SPrimField _ : slots) c xs kos (_ : es) env1 env2 ps eok1 eok2 dc (WfSlotsPrim wf) (SlotsPrim de rest) =
    SlotsPrim de (pushSlotsOk sig g slots c xs kos es env1 env2 ps eok1 eok2 dc wf rest)
pushSlotsOk sig g (SSizeOrd rel s l rt : slots) c xs (RASizeOrd _ : kos) es env1 env2 ps eok1 eok2 dc (WfSlotsSizeOrd kl kr scL scR wf) (SlotsSizeOrd dev rest) =
    case iterSubstTSizeArr Zero env1 (sizeOrdPred rel s l rt) (slotsPushTy slots) of
        Refl -> case iterSubstTSizeArr Zero env2 (sizeOrdPred rel s l rt) (slotsPushTy slots) of
            Refl -> case iterSubstSizeOrdPred Zero env1 rel s l rt of
                Refl -> case iterSubstSizeOrdPred Zero env2 rel s l rt of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterTy env1 l (envAllCanon sig g ps env1 eok1) scL of
                                Refl -> case substParamsEqIterTy env1 rt (envAllCanon sig g ps env1 eok1) scR of
                                    Refl -> case substParamsEqIterTy env2 l (envAllCanon sig g ps env2 eok2) scL of
                                        Refl -> case substParamsEqIterTy env2 rt (envAllCanon sig g ps env2 eok2) scR of
                                            Refl ->
                                                let kl2 = paramsSizeOrdLeftKind sig g ps env2 l rel s eok2 scL kl
                                                    kr2 = paramsSizeSortKind sig g ps env2 rt s eok2 scR kr
                                                 in case rel of
                                                        SizeLt ->
                                                            let cPred = CSizeArrDom (RCSub dc)
                                                             in SlotsSizeOrd
                                                                    (SO_CastLt dev (CSizeOrdLtL cPred) (CSizeOrdLtR cPred) kl2 kr2)
                                                                    (pushSlotsOk sig g slots (CoSizeArrCod c) xs kos es env1 env2 ps eok1 eok2 (CSizeArrCod dc) wf rest)
                                                        SizeLe ->
                                                            let cPred = CSizeArrDom (RCSub dc)
                                                             in SlotsSizeOrd
                                                                    (SO_CastLe dev (CSizeOrdLeL cPred) (CSizeOrdLeR cPred) kl2 kr2)
                                                                    (pushSlotsOk sig g slots (CoSizeArrCod c) xs kos es env1 env2 ps eok1 eok2 (CSizeArrCod dc) wf rest)
pushSlotsOk sig g (SField mp f : slots) c xs kos (e : es) env1 env2 ps eok1 eok2 dc (WfSlotsField _ _ kf scF wf) (SlotsField de rest) =
    case iterSubstTPi @ModeP Zero env1 Specified mp f (slotsPushTy slots) of
        Refl -> case iterSubstTPi @ModeP Zero env2 Specified mp f (slotsPushTy slots) of
            Refl -> case envLenEq eok1 of
                Refl -> case envLenEq eok2 of
                    Refl -> case substParamsEqIterTy env1 f (envAllCanon sig g ps env1 eok1) scF of
                        Refl -> case substParamsEqIterTy env2 f (envAllCanon sig g ps env2 eok2) scF of
                            Refl ->
                                let fco = CPiDom dc
                                    kf2 = paramsKind sig g ps env2 f eok2 scF kf
                                    de' = TyCast de fco kf2
                                    e' = ECast e (CoPiDom c)
                                    hk1 = reflectKind sig g e de
                                    hk2 = reflectKind sig g e' de'
                                 in case typedCanon sig e de of
                                        Refl ->
                                            SlotsField
                                                de'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoInstR c (CoGRefl (reflect e) (CoPiDom c)))
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy (reflect e) : env1)
                                                    (ArgTy (reflect e') : env2)
                                                    (ERet f : ps)
                                                    (EnvRet (Is e) de scF eok1)
                                                    (EnvRet (Is e') de' scF eok2)
                                                    (CInstR dc (CGRefl hk1 fco hk2) hk1 hk2)
                                                    wf
                                                    rest
                                                )

-- | The representationally pushed arguments of a constructor.
pushSlotsOkR ::
    forall d ks cs.
    foreach (sig :: Sig) (g :: List Entry) (allSlots :: List Slot) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List RArg) (esAll :: List Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (env2 :: List Arg) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (rco :: RCo) (j :: Nat) ->
    SlotsOk sig g allSlots xsAll kosAll esAll (tyArgs (revTys ts)) ->
    RCoHas sig g rco (tConApp d ts) (tConApp d ts2) ->
    tConSpine (tConApp d ts) :~: IsConSpine d ts ->
    tConSpine (tConApp d ts2) :~: IsConSpine d ts2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon allSlots) ->
    sameLenKinds ks ts :~: True ->
    SlotPrefix k allSlots (tyArgs (revTys ts)) xsAll kosAll esAll slots env xs kos es ->
    SlotPrefix
        k
        allSlots
        (tyArgs (revTys ts2))
        (pushXsOrdR (slotOrder allSlots) j rco xsAll Zero xsAll kosAll esAll)
        (pushKosOrdR (slotOrder allSlots) j rco xsAll Zero kosAll esAll kosAll esAll)
        (pushEsOrdR (slotOrder allSlots) j rco xsAll Zero kosAll esAll kosAll esAll)
        slots
        env2
        (pushXsR slots j rco xs k xsAll kosAll esAll)
        (pushKosR slots j rco xsAll k kos es kosAll esAll)
        (pushEsR slots j rco xsAll k kos es kosAll esAll) ->
    EnvOk sig g ps env2 ->
    WfSlots sig ps slots ->
    SlotsOk sig g slots xs kos es env ->
    SlotsOk
        sig
        g
        slots
        (pushXsR slots j rco xs k xsAll kosAll esAll)
        (pushKosR slots j rco xsAll k kos es kosAll esAll)
        (pushEsR slots j rco xsAll k kos es kosAll esAll)
        env2
pushSlotsOkR _ _ _ [] _ _ _ [] [] [] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOkR _ _ _ (SEx (KUnboxed _) : _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (WfSlotsEx wk _ _) _ = case wk of {}
pushSlotsOkR sig g allSlots (SEx KType : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx WfKType sc wf) (SlotsEx kx rest) =
    SlotsEx
        kx
        ( pushSlotsOkR
            sig
            g
            allSlots
            slots
            xsAll
            kosAll
            esAll
            xs
            kos
            es
            (ArgTy x : env)
            (ArgTy x : env2)
            (EType KType : ps)
            k
            ts
            ts2
            rco
            j
            okAll
            drco
            eqSp1
            eqSp2
            ld
            lc
            slK
            (SPExT sp1)
            (SPExT sp2)
            (EnvType kx sc eok2)
            wf
            rest
        )
pushSlotsOkR sig g allSlots (SEx (KTy f) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx wk sc wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAExKHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                wk2 = case paramsIndexKind sig g ps env2 f eok2 (indexTypeScope sc) wk of
                    WfKPrimIndex -> WfKPrimIndex
                    WfKTy ka -> WfKTy (relWkKind g ka)
                kx' = KTm (castIndex wk2 (unreflectTyping g x kx) (relWkCo g cf)) Refl
             in SlotsEx
                    kx'
                    ( pushSlotsOkR
                        sig
                        g
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (ArgTy x : env)
                        (ArgTy (TTm (ECast (unreflect x) (CoFieldR j k xsAll kosAll esAll rco))) : env2)
                        (EType (KTy f) : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (SPExK sp1)
                        (SPExK sp2)
                        (EnvType kx' sc eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig g allSlots (SEx (KFun m k1 k2) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx (WfKFun _ _ _ _) scK wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf =
                    CFieldR
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (spSlotAt sp1 (SAExArrHere HKFun))
                        okAll
                        (spInst sp1 Zero)
                        (spInst sp2 Zero)
                kx' = KCast SHKFun kx (KCAllDom (RCSub cf))
             in SlotsEx
                    kx'
                    ( pushSlotsOkR
                        sig
                        g
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (ArgTy x : env)
                        (ArgTy (TCast x (KCoAllDom (RCoSub (CoFieldR j k xsAll kosAll esAll rco)))) : env2)
                        (EType (KFun m k1 k2) : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (SPExArr HKFun sp1)
                        (SPExArr HKFun sp2)
                        (EnvType kx' scK eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig g allSlots (SEx (KCoFun t1 t2 k0) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEx (WfKCoFun _ _ _ _) scK wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf =
                    CFieldR
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (spSlotAt sp1 (SAExArrHere HKCoFun))
                        okAll
                        (spInst sp1 Zero)
                        (spInst sp2 Zero)
                kx' = KCast SHKCoFun kx (KCAllDom (RCSub cf))
             in SlotsEx
                    kx'
                    ( pushSlotsOkR
                        sig
                        g
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (ArgTy x : env)
                        (ArgTy (TCast x (KCoAllDom (RCoSub (CoFieldR j k xsAll kosAll esAll rco)))) : env2)
                        (EType (KCoFun t1 t2 k0) : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (SPExArr HKCoFun sp1)
                        (SPExArr HKCoFun sp2)
                        (EnvType kx' scK eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig g allSlots (SEq (MkEqn l rt) : slots) xsAll kosAll esAll xs (RANom c : kos) es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEq _ _ scL scR wf) (SlotsEq dk rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAEqL) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAEqR) okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                    c' = CoTrans (CoSym (CoFieldR j k xsAll kosAll esAll rco)) (CoTrans c (CoFieldR j (Succ k) xsAll kosAll esAll rco))
                    dk' = CTrans (CSym cL) (CTrans dk cR)
                 in SlotsEq
                        dk'
                        ( pushSlotsOkR
                            sig
                            g
                            allSlots
                            slots
                            xsAll
                            kosAll
                            esAll
                            xs
                            kos
                            es
                            (ArgCo c : env)
                            (ArgCo c' : env2)
                            (ECoer l rt : ps)
                            (Succ (Succ k))
                            ts
                            ts2
                            rco
                            j
                            okAll
                            drco
                            eqSp1
                            eqSp2
                            ld
                            lc
                            slK
                            (SPEq sp1)
                            (SPEq sp2)
                            (EnvCo (Is c') dk' scL scR eok2)
                            wf
                            rest
                        )
pushSlotsOkR sig g allSlots (SEqR (MkEqn l rt) : slots) xsAll kosAll esAll xs (RARep _ : kos) es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsEqR _ _ _ _ wf) (SlotsEqR dk rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = RCField drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAEqLRep) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = RCField drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAEqRRep) okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                 in SlotsEqR
                        (RCTrans (RCSym cL) (RCTrans dk cR))
                        (pushSlotsOkR sig g allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK (SPEqRep sp1) (SPEqRep sp2) eok2 wf rest)
pushSlotsOkR sig g allSlots (SPrimField _ : slots) xsAll kosAll esAll xs kos (_ : es) env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsPrim wf) (SlotsPrim de rest) =
    SlotsPrim
        de
        (pushSlotsOkR sig g allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK (SPPrim sp1) (SPPrim sp2) eok2 wf rest)
pushSlotsOkR sig g allSlots (SSizeOrd rel s l rt : slots) xsAll kosAll esAll xs (RASizeOrd _ : kos) es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsSizeOrd kl kr scL scR wf) (SlotsSizeOrd dev rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SASizeOrdL) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = CFieldR drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SASizeOrdR) okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                    kl2 = paramsSizeOrdLeftKind sig g ps env2 l rel s eok2 scL kl
                    kr2 = paramsSizeSortKind sig g ps env2 rt s eok2 scR kr
                 in case rel of
                        SizeLt ->
                            SlotsSizeOrd
                                (SO_CastLt dev cL cR kl2 kr2)
                                (pushSlotsOkR sig g allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK (SPSizeOrd sp1) (SPSizeOrd sp2) eok2 wf rest)
                        SizeLe ->
                            SlotsSizeOrd
                                (SO_CastLe dev cL cR kl2 kr2)
                                (pushSlotsOkR sig g allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK (SPSizeOrd sp1) (SPSizeOrd sp2) eok2 wf rest)
pushSlotsOkR sig g allSlots (SField _ f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK sp1 sp2 eok2 (WfSlotsField _ _ kf scF wf) (SlotsField de rest) =
    case plusRZero k of
        Refl ->
            let rf = RCField drco eqSp1 eqSp2 ld lc slK (spSlotAt sp1 SAFieldHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig g ps env2 f eok2 scF kf
                de' = TyCastR de rf kf2
                e' = ECastR e (RCoField j k xsAll kosAll esAll rco)
             in SlotsField
                    de'
                    ( pushSlotsOkR
                        sig
                        g
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (ArgTy (reflect e) : env)
                        (ArgTy (reflect e') : env2)
                        (ERet f : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        (SPField sp1)
                        (SPField sp2)
                        (EnvRet (Is e') de' scF eok2)
                        wf
                        rest
                    )

-- | Every algebraic declaration has parameter kinds equal to @declParams decl@.
algDeclParamsEq :: AlgDecl decl ks cs -> declParams decl :~: ks
algDeclParamsEq AlgInd = Refl
algDeclParamsEq AlgCo = Refl

-- | The parameter kinds of an algebraic declaration, as a retained value.
kindsVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is ks
kindsVal = algKinds

{- | An expression that steps is not a variable, a constructor or a type, so
its type form is 'TTm'.
-}

-- | A constructor that steps in a primitive slot cannot promote all its fields.
fieldNotPromoted ::
    foreach (ord :: List SlotTag) (es :: List Expr) ->
    FieldStep ELit red ord es fs -> allTagTmLen ord es :~: False
fieldNotPromoted [] _ s = case s of {}
fieldNotPromoted (TagTm : ord) es s = case s of
    FieldPastLazy LazyTm q -> case es of _ : rest -> fieldNotPromoted ord rest q
    FieldPastErased t _ -> case t of {}
fieldNotPromoted (TagPrim : _) _ _ = Refl
fieldNotPromoted (TagTy : _) _ _ = Refl
fieldNotPromoted (TagTyK : _) _ _ = Refl
fieldNotPromoted (TagTyArr : _) _ _ = Refl
fieldNotPromoted (TagCo : _) _ _ = Refl

-- | A stepping expression has the embedded term form.
stepReflect :: forall sig g e'. foreach (e :: Expr) -> Step sig g e e' -> reflect e :~: TTm e
stepReflect (EMatch _) st = case st of {}
stepReflect EMultOne st = case st of {}
stepReflect EMultMany st = case st of {}
stepReflect (EMultMul _ _) st = case st of {}
stepReflect ESize0 st = case st of {}
stepReflect (ESizeUp _) st = case st of {}
stepReflect (ESizeMax _ _) st = case st of {}
stepReflect (ESizeFin _) st = case st of {}
stepReflect ESizeInfty st = case st of {}
stepReflect (ELit _) st = case st of {}
stepReflect (EVar _) st = case st of {}
stepReflect (ECon _ _ _ ord xs kos es) (SConField st) = case xs of
    _ : _ -> Refl
    [] -> case kos of
        _ : _ -> Refl
        [] -> case fieldNotPromoted ord es st of Refl -> Refl
stepReflect (EAbsurd _ _) st = absurdNoStep st
stepReflect (ETy _) st = case st of {}
stepReflect (ELam _ _ _ _) _ = Refl
stepReflect (ELamR _ _ _ _ _) _ = Refl
stepReflect (EApp _ _) _ = Refl
stepReflect (ETLam _ _ _) _ = Refl
stepReflect (ETApp _ _) _ = Refl
stepReflect (ECoLam _ _ _) _ = Refl
stepReflect (ECoLamR _ _ _) _ = Refl
stepReflect (ECoApp _ _) _ = Refl
stepReflect (ECoAppR _ _) _ = Refl
stepReflect (ECast _ _) _ = Refl
stepReflect (ECastR _ _) _ = Refl
stepReflect (ESubMult _ _) _ = Refl
stepReflect (EPack _ _ _) _ = Refl
stepReflect (EUnpack _ _ _ _ _) _ = Refl
stepReflect (EPrivateField _ _ _) _ = Refl
stepReflect (EObservedCase _ _ _ _ _) _ = Refl
stepReflect (EObservedField _ _ _) _ = Refl
stepReflect (EUnpackNested _ _ _ _) _ = Refl
stepReflect (EUnpackCase _ _ _ _) _ = Refl
stepReflect (EUnpackPack _ _ _ _ _) _ = Refl
stepReflect (ECaseMatch _ _ _ _) _ = Refl
stepReflect (ESolo _) st = case st of {}
stepReflect (ECaseSolo _ _) _ = Refl
stepReflect (EIntAdd _ _ _) _ = Refl
stepReflect (ECaseLit _ _ _ _ _) _ = Refl
stepReflect (ECase _ _ _ _) _ = Refl
stepReflect (ECaseR _ _ _ _ _ _) _ = Refl
stepReflect (ELet _ _ _ _) _ = Refl
stepReflect (EFix _ _) _ = Refl
stepReflect (ESizeOrdLam _ _) _ = Refl
stepReflect (ESizeSubLam _ _ _) _ = Refl
stepReflect (ESizeOrdApp _ _) _ = Refl
stepReflect (ESizeSubApp _ _) _ = Refl
stepReflect (EDelay _ _ _ _) _ = Refl
stepReflect (EForce _ _ _) _ = Refl
stepReflect (ECoerceSize _ _) _ = Refl

-- | @Plus n m k@: @n + m = k@.
type Plus :: Nat -> Nat -> Nat -> Type
data Plus n m k where
    PlusZ :: Plus Zero m m
    PlusS :: Plus n (Succ m) k -> Plus (Succ n) m k

-- | A successor on the second argument moves to the result.
plusSuccR :: Plus n m k -> Plus n (Succ m) (Succ k)
plusSuccR PlusZ = PlusZ
plusSuccR (PlusS p) = PlusS (plusSuccR p)

-- | Zero is a right unit, for the position of a lookup.
plusZeroR :: Lookup xs n x -> Plus n Zero n
plusZeroR LHere = PlusZ
plusZeroR (LThere l) = PlusS (plusSuccR (plusZeroR l))

-- | The alternative of an ordinary match, with its checked field multiplicities.
type AltHit :: Sig -> List Entry -> Ty -> Expr -> List Ty -> Ty -> List Slot -> Type
data AltHit sig g q alt ts r slots where
    AltHit ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        HasType sig g alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        AltHit sig g q alt ts r slots

-- | The alternative of constructor @i@ of an ordinary match.
altAt ::
    AltsOk sig g q alts cs ts r ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i alt ->
    AltHit sig g q alt ts r slots
altAt ok LHere la = case ok of
    AltsCons sm d _ -> case la of
        LHere -> AltHit sm d
altAt ok (LThere lc) la = case ok of
    AltsCons _ _ ok' -> case la of
        LThere la' -> altAt ok' lc la'

-- | The alternative of a retained match, with the fields and multiplicities of its constructor.
type AltRHit :: Sig -> List Entry -> Ty -> Expr -> List Ty -> Ty -> Nat -> Nat -> Ty -> List Slot -> Type
data AltRHit sig g q alt ts i d j r slots where
    AltRHit ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        HasType sig g alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        AltRHit sig g q alt ts i d j r slots

{- | The alternative at position @n@ of a retained match whose alternatives
start at constructor @j0@: it is the alternative of constructor @n + j0@.
-}
altRAt ::
    AltsROk sig g q alts cs ts i d j0 r ->
    Lookup alts n alt ->
    Lookup cs n (MkCon slots) ->
    Plus n j0 j ->
    AltRHit sig g q alt ts i d j r slots
altRAt ok LHere lc p = case ok of
    AltsRCons fo fm d _ -> case lc of
        LHere -> case p of
            PlusZ -> AltRHit fo fm d
altRAt ok (LThere la) lc p = case ok of
    AltsRCons _ _ _ ok' -> case lc of
        LThere lc' -> case p of
            PlusS p' -> altRAt ok' la lc' p'

-- | 'EAbsurd' does not step. See Note [Omitted alternatives] in "DHCore.Dep.Typing".
absurdNoStep :: Step sig g (EAbsurd r co) e' -> a
absurdNoStep st = case st of {}

-- | A constructor of an algebraic declaration, as a retained value.
conVal :: forall d ks cs j con. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Lookup cs j con -> Is con
conVal sig (LookupAlg ld alg) lc = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs' -> lookupVal cs' lc
        AlgCo -> case decl of
            MkCoDecl _ cs' -> lookupVal cs' lc

-- | The constructors of an algebraic declaration, as a retained value.
consVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is cs
consVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs' -> Is cs'
        AlgCo -> case decl of
            MkCoDecl _ cs' -> Is cs'

-- | Instantiate the pointwise subtyping witness of 'SubDelay' at size @j@ and evidence @ev@.
instSizeSubDelayHas ::
    foreach (sig :: Sig) (g :: List Entry) (s :: SizeSort) (k :: Ty) (f :: Ty) (h :: Ty) (j :: Ty) (ev :: SizeOrdEv) (pw :: SizeSubEv) ->
    HasKind sig g j (KTy TSize) ->
    SizeOrdHas sig g ev (TSizeLt s j k) ->
    SizeSubHas
        sig
        (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KTy TSize) : g)
        pw
        (TApp (shiftTy Zero (shiftTy Zero f)) (TVar (Succ Zero)))
        (TApp (shiftTy Zero (shiftTy Zero h)) (TVar (Succ Zero))) ->
    SizeSubHas sig g (instSizeSubDelay pw j ev) (TApp f j) (TApp h j)
instSizeSubDelayHas sig g s k f h j ev pw kj dev dpw =
    case kindedCanon j kj of
        Refl -> case shiftCohRepl Zero (CoRefl unitBody) (unreflect j) of
            Refl -> case substShiftTy Zero (typeRepl j) k of
                Refl -> case shiftSubstTy Zero Zero LEZero (typeRepl j) (shiftTy Zero f) of
                    Refl -> case substShiftTy Zero (typeRepl j) f of
                        Refl -> case shiftSubstTy Zero Zero LEZero (typeRepl j) (shiftTy Zero h) of
                            Refl -> case substShiftTy Zero (typeRepl j) h of
                                Refl -> case substShiftTy Zero (sizeOrdRepl ev) f of
                                    Refl -> case substShiftTy Zero (sizeOrdRepl ev) h of
                                        Refl -> case substShiftTy Zero (sizeOrdRepl ev) j of
                                            Refl ->
                                                let d1 =
                                                        sizeSubSubst
                                                            sig
                                                            (Succ Zero)
                                                            (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KTy TSize) : g)
                                                            (ESizeOrd (TSizeLt s j k) : g)
                                                            (RANom (shiftCo Zero (CoRefl unitBody)))
                                                            (shiftE Zero (unreflect j))
                                                            pw
                                                            (under @(ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k))) sig Zero g (SZ (Is (EType (KTy TSize))) (HitType (Is j) kj)))
                                                            dpw
                                                 in sizeSubSubst
                                                        sig
                                                        Zero
                                                        (ESizeOrd (TSizeLt s j k) : g)
                                                        g
                                                        (RASizeOrd ev)
                                                        (ETy unitBody)
                                                        (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl j)) pw)
                                                        (SZ (Is (ESizeOrd (TSizeLt s j k))) (HitSizeOrd (Is ev) dev))
                                                        d1

-- | Extract the size and function kind derivations of a 'DelayValue'.
type DelayKinds :: Sig -> List Entry -> SizeSort -> Ty -> Ty -> Type
data DelayKinds sig g s i f where
    DelayKinds :: HasKind sig g i (sizeSortKind s) -> HasKind sig g f (KFun mf (KTy TSize) KType) -> DelayKinds sig g s i f

delayValueKinds ::
    DelayValue sig g v ->
    HasType sig g v (TDelayed s i f) ->
    DelayKinds sig g s i f
delayValueKinds DVDelay (TyDelay ki kf _) = DelayKinds ki kf
delayValueKinds (DVCoerceDelay _) (TyCoerceSize _ (SSubDelay _ kk _ kh _ _)) = DelayKinds kk kh

-- | Preservation (Pico Theorem C.46): a contextual step keeps the type of an expression in every context @g@.
preserveOpen ::
    forall a e'.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    Step sig g e e' ->
    HasType sig g e' a
preserveOpen sig g ws (ECon _ _ _ _ _ _ es) (TyCon ld lc ka ok) (SConField field) = case conVal sig ld lc of
    Is (MkCon slots) -> TyCon ld lc ka (preserveFields sig g ws slots es ok field)
preserveOpen sig g _ (EApp (ELam _ _ a body) e) (TyApp (TyLam _ _ db fr) de) SBeta =
    case freshIndepTy @(termRepl e) @('Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)) fr of
        Refl -> tySubst sig Zero (ETerm a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
preserveOpen _ _ _ (EApp (ELam _ _ _ _) _) (TyAppR df _) SBeta = case df of {}
preserveOpen sig g _ (EApp (ELamR tm vis mp a body) e) (TyAppR (TyLamR _ _ _ db) de) SBetaR =
    case typeOfD sig (ERet a : g) body db of
        Is b -> case retFunView tm vis mp a b of
            KeptRetained -> tySubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ERet a)) (HitRet (Is e) de)) db
preserveOpen sig g _ (EApp (ELamR tm vis mp a body) e) (TyApp (TyLamR _ _ _ db) de) SBetaR =
    case typeOfD sig (ERet a : g) body db of
        Is b -> case retFunView tm vis mp a b of
            RequiredUnused fresh -> case freshIndepTy @(termRepl e) @('Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)) fresh of
                Refl -> tySubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ERet a)) (HitRet (Is e) de)) db
preserveOpen sig g _ (EApp (ECastR (ELam _ _ _ _) rco) e) (TyApp (TyCastR df@(TyLam _ ka _ _) dc kf) de) SPushRApp =
    pushOrdinary sig g rco e OrdinaryFun ka df dc kf de
preserveOpen sig g _ (EApp (ECastR (ELam _ _ _ _) rco) e) (TyAppR (TyCastR df@(TyLam _ ka _ _) dc kf) de) SPushRApp =
    pushRetained sig g rco e OrdinaryFun ka df dc kf de
preserveOpen sig g _ (EApp (ECastR (ELamR tm vis mp a body) rco) e) (TyApp (TyCastR df@(TyLamR _ ka _ db) dc kf) de) SPushRAppR =
    case typeOfD sig (ERet a : g) body db of
        Is b -> pushOrdinary sig g rco e (retFunction tm vis mp a b) ka df dc kf de
preserveOpen sig g _ (EApp (ECastR (ELamR tm vis mp a body) rco) e) (TyAppR (TyCastR df@(TyLamR _ ka _ db) dc kf) de) SPushRAppR =
    case typeOfD sig (ERet a : g) body db of
        Is b -> pushRetained sig g rco e (retFunction tm vis mp a b) ka df dc kf de
preserveOpen sig g _ (EApp (ECastR (ESubMult _ _) rco) e) (TyApp (TyCastR df@(TySubMult _ dsc) dc kf) de) (SPushRAppSM fsm _) = case fsm of
    FSMOne -> case dsc of SMOne _ _ ka _ -> pushOrdinary sig g rco e OrdinaryFun ka df dc kf de
    FSMArr -> case dsc of SMArr _ _ _ ka _ _ _ _ -> pushOrdinary sig g rco e OrdinaryFun ka df dc kf de
    FSMPi -> case dsc of SMPi _ _ _ ka _ _ _ -> pushOrdinary sig g rco e RetainedFun ka df dc kf de
preserveOpen sig g _ (EApp (ECastR (ESubMult _ _) rco) e) (TyAppR (TyCastR df@(TySubMult _ dsc) dc kf) de) (SPushRAppSM fsm _) = case fsm of
    FSMOne -> case dsc of SMOne _ _ ka _ -> pushRetained sig g rco e OrdinaryFun ka df dc kf de
    FSMArr -> case dsc of SMArr _ _ _ ka _ _ _ _ -> pushRetained sig g rco e OrdinaryFun ka df dc kf de
    FSMPi -> case dsc of SMPi _ _ _ ka _ _ _ -> pushRetained sig g rco e RetainedFun ka df dc kf de
preserveOpen sig g _ (EApp (ECastR (ECoerceSize _ (SubFun _ _ _ _ _)) rco) e) (TyApp (TyCastR df@(TyCoerceSize _ (SSubFun _ _ _ ka _ _ _ _)) dc kf) de) (SPushRAppCS _) =
    pushOrdinary sig g rco e OrdinaryFun ka df dc kf de
preserveOpen sig g _ (EApp (ECastR (ECoerceSize _ (SubFun _ _ _ _ _)) rco) e) (TyAppR (TyCastR df@(TyCoerceSize _ (SSubFun _ _ _ ka _ _ _ _)) dc kf) de) (SPushRAppCS _) =
    pushRetained sig g rco e OrdinaryFun ka df dc kf de
preserveOpen _ _ _ (EApp (ECoerceSize _ (SubFun _ _ _ _ _)) _) (TyApp (TyCoerceSize dv (SSubFun _ _ _ _ _ _ d1 d2)) de) (SCoerceSizeAppFun _) =
    TyCoerceSize (TyApp dv (TyCoerceSize de d1)) d2
preserveOpen _ _ _ (EApp (ECoerceSize _ (SubFun _ _ _ _ _)) _) (TyAppR (TyCoerceSize _ dsc) _) (SCoerceSizeAppFun _) = case dsc of {}
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoOne _ _ _ _ _)) _) (TyApp (TySubMult dv (SMOne _ _ _ _)) de) (SSubMultAppOne _) = TyApp dv de
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoOne _ _ _ _ _)) _) (TyAppR (TySubMult _ dsc) _) (SSubMultAppOne _) = case dsc of {}
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoArr _ _ _ _ _)) _) (TyApp (TySubMult dv (SMArr _ _ _ _ _ _ d1 d2)) de) (SSubMultAppArr _) =
    TySubMult (TyApp dv (TySubMult de d1)) d2
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoArr _ _ _ _ _)) _) (TyAppR (TySubMult _ dsc) _) (SSubMultAppArr _) = case dsc of {}
preserveOpen sig g _ (EApp (ESubMult _ (SMCoPi _ _ _ a sc)) e) (TyAppR (TySubMult dv (SMPi _ _ _ _ _ _ dsc)) de) (SSubMultAppPi _) =
    TySubMult (TyAppR dv de) (subMultSubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e sc (SZ (Is (ERet a)) (HitRet (Is e) de)) dsc)
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoPi _ _ _ _ _)) _) (TyApp (TySubMult _ dsc) _) (SSubMultAppPi _) = case dsc of {}
preserveOpen sig g ws (EApp f _) (TyApp df de) (SAppL st) = TyApp (preserveOpen sig g ws f df st) de
preserveOpen sig g ws (EApp f _) (TyAppR df de) (SAppL st) = TyAppR (preserveOpen sig g ws f df st) de
preserveOpen sig g _ (ETApp (ETLam _ k body) t) (TyTApp (TyTLam _ _ db) kt) STBeta =
    tySubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect t) body (SZ (Is (EType k)) (HitType (Is t) kt)) db
preserveOpen sig g _ (ETApp (ESubMult _ (SMCoAll _ _ k sc)) t) (TyTApp (TySubMult dv (SMAll _ _ _ _ dsc)) kt) (SSubMultTApp _) =
    TySubMult (TyTApp dv kt) (subMultSubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect t) sc (SZ (Is (EType k)) (HitType (Is t) kt)) dsc)
preserveOpen sig g _ (ETApp (ECastR (ETLam _ KType _) rco) t) (TyTApp (TyCastR (TyTLam wk kb db) drco (KAll _ _ kb2)) kt) (SPushRTApp drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allBody (Is u2) of
                Is b2 ->
                    TyCastR
                        (TyTApp (TyTLam wk kb db) kt)
                        (RCInst drco kt)
                        (kindSubst sig Zero (EType KType : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType KType)) (HitType (Is t) kt)) kb2)
preserveOpen sig g _ (ETApp (ECastR (ETLam _ (KTy a1) _) rco) t) (TyTApp (TyCastR (TyTLam wk kb db) drco (KAll _ _ kb2)) kt) (SPushRTAppK drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allParts (Is u2) of
                AllParts _ k2 b2 -> case k2 of
                    KTy a2 ->
                        let wkRel = case wk of
                                WfKPrimIndex -> WfKPrimIndex
                                WfKTy ka -> WfKTy (relWkKind g ka)
                            kCast = KTm (castIndex wkRel (unreflectTyping g t kt) (CSym (CKindDom (KCAllDom (relWkRCo g drco))))) Refl
                         in TyCastR
                                (TyTApp (TyTLam wk kb db) kCast)
                                (RCInstK drco kt)
                                (kindSubst sig Zero (EType (KTy a2) : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType (KTy a2))) (HitType (Is t) kt)) kb2)
preserveOpen sig g _ (ETApp (ECastR (ETLam _ _ _) rco) t) (TyTApp (TyCastR (TyTLam wk kb db) drco (KAll _ _ kb2)) kt) (SPushRTAppArr shk drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allParts (Is u2) of
                AllParts _ k2 b2 ->
                    let kCast = KCast (symSameHigherKind shk) kt (KCSym (KCAllDom drco))
                     in TyCastR
                            (TyTApp (TyTLam wk kb db) kCast)
                            (RCInstArr shk drco kt)
                            (kindSubst sig Zero (EType k2 : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType k2)) (HitType (Is t) kt)) kb2)
preserveOpen sig g _ (ETApp (ECastR (ESubMult _ (SMCoAll _ _ KType _)) rco) t) (TyTApp (TyCastR dv@(TySubMult _ (SMAll _ _ _ _ _)) drco (KAll _ _ kb2)) kt) (SPushRTAppSM _ drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allBody (Is u2) of
                Is b2 ->
                    TyCastR
                        (TyTApp dv kt)
                        (RCInst drco kt)
                        (kindSubst sig Zero (EType KType : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType KType)) (HitType (Is t) kt)) kb2)
preserveOpen sig g _ (ETApp (ECastR (ESubMult _ (SMCoAll _ _ (KTy a1) _)) rco) t) (TyTApp (TyCastR dv@(TySubMult _ (SMAll _ wk _ _ _)) drco (KAll _ _ kb2)) kt) (SPushRTAppKSM _ drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allParts (Is u2) of
                AllParts _ k2 b2 -> case k2 of
                    KTy a2 ->
                        let wkRel = case wk of
                                WfKPrimIndex -> WfKPrimIndex
                                WfKTy ka -> WfKTy (relWkKind g ka)
                            kCast = KTm (castIndex wkRel (unreflectTyping g t kt) (CSym (CKindDom (KCAllDom (relWkRCo g drco))))) Refl
                         in TyCastR
                                (TyTApp dv kCast)
                                (RCInstK drco kt)
                                (kindSubst sig Zero (EType (KTy a2) : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType (KTy a2))) (HitType (Is t) kt)) kb2)
preserveOpen sig g _ (ETApp (ECastR (ESubMult _ (SMCoAll _ _ _ _)) rco) t) (TyTApp (TyCastR dv@(TySubMult _ (SMAll _ _ _ _ _)) drco (KAll _ _ kb2)) kt) (SPushRTAppArrSM _ shk drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allParts (Is u2) of
                AllParts _ k2 b2 ->
                    let kCast = KCast (symSameHigherKind shk) kt (KCSym (KCAllDom drco))
                     in TyCastR
                            (TyTApp dv kCast)
                            (RCInstArr shk drco kt)
                            (kindSubst sig Zero (EType k2 : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType k2)) (HitType (Is t) kt)) kb2)
preserveOpen sig g ws (ETApp e _) (TyTApp de kt) (STAppL st) = TyTApp (preserveOpen sig g ws e de st) kt
preserveOpen sig g _ (ECoApp (ECoLam t1 t2 body) co) (TyCoApp (TyCoLam _ _ _ db) dco) SCoBeta =
    tySubst
        sig
        Zero
        (ECoer t1 t2 : g)
        g
        (RANom co)
        (ETy unitBody)
        body
        (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) dco))
        db
preserveOpen sig g _ (ECoAppR (ECoLamR t1 t2 body) co) (TyCoAppR (TyCoLamR _ _ _ db) dco) SCoBetaR =
    tySubst
        sig
        Zero
        (ECoerR t1 t2 : g)
        g
        (RARep co)
        (ETy unitBody)
        body
        (SZ (Is (ECoerR t1 t2)) (HitRep (Is co) dco))
        db
preserveOpen sig g _ (ECoApp (ECastR (ECoLam _ _ _) rco) co) (TyCoApp (TyCastR (TyCoLam k1 k2 kb db) drco (KCoArr _ _ kb2)) dco) SPushRCoApp =
    case rcoEnds sig g rco drco of
        Is2 _ u2 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 ->
                TyCastR
                    (TyCoApp (TyCoLam k1 k2 kb db) (CTrans (CCoArrL drco) (CTrans dco (CSym (CCoArrR drco)))))
                    (RCCoInst drco dco)
                    (kindSubst sig Zero (ECoer v1 v2 : g) g (RANom co) (ETy unitBody) b2 (SZ (Is (ECoer v1 v2)) (HitCoer (Is co) dco)) kb2)
preserveOpen sig g _ (ECoAppR (ECastR (ECoLamR _ _ _) rco) co) (TyCoAppR (TyCastR (TyCoLamR k1 k2 kb db) drco (KCoArrR _ _ kb2)) dco) SPushRCoAppR =
    case rcoEnds sig g rco drco of
        Is2 _ u2 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 ->
                TyCastR
                    (TyCoAppR (TyCoLamR k1 k2 kb db) (RCTrans (RCCoArrLR drco) (RCTrans dco (RCSym (RCCoArrRR drco)))))
                    (RCCoInstR drco dco)
                    (kindSubst sig Zero (ECoerR v1 v2 : g) g (RARep co) (ETy unitBody) b2 (SZ (Is (ECoerR v1 v2)) (HitRep (Is co) dco)) kb2)
preserveOpen sig g ws (ECoApp f _) (TyCoApp df dco) (SCoAppL st) = TyCoApp (preserveOpen sig g ws f df st) dco
preserveOpen sig g ws (ECoAppR f _) (TyCoAppR df dco) (SCoAppLR st) = TyCoAppR (preserveOpen sig g ws f df st) dco
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastMatch = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastMultOne = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastMultMany = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastMultMul = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastSize0 = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastSizeUp = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastSizeMax = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastSizeFin = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastSizeInfty = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) (SCastSubMult _ _) = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastDelay = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) (SCastCoerceSize _ _) = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastLit = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) SCastSolo = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) (SCastLam _) = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) (SCastPack _) = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCastSolo dv dco kf) (SCastCon _ _ _) = TyCastRSolo dv (RCSub dco) kf
preserveOpen _ _ _ (ECast _ _) (TyCast dv dc kt) SCastSolo = TyCastR dv (RCSub dc) kt
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dc) SCastSolo = TyCastRPrim dv (RCSub dc)
preserveOpen sig g ws (ECast e _) (TyCastSolo de dc kf) (SCastCong _ st) = TyCastSolo (preserveOpen sig g ws e de st) dc kf
preserveOpen sig g ws (ECastR e _) (TyCastRSolo de dc kf) (SCastRCong _ st) = TyCastRSolo (preserveOpen sig g ws e de st) dc kf
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCastSolo (TyCast dv dc1 _) dc2 k) SCastTrans = TyCastSolo dv (CTrans dc1 dc2) k
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCastSolo (TyCastPrim dv dc1) dc2 k) SCastTrans = TyCastSolo dv (CTrans dc1 dc2) k
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCast (TyCastSolo dv dc1 _) dc2 k) SCastTrans = TyCast dv (CTrans dc1 dc2) k
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCastPrim (TyCastSolo dv dc1 _) dc2) SCastTrans = TyCastPrim dv (CTrans dc1 dc2)
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCastSolo (TyCastSolo dv dc1 _) dc2 k) SCastTrans = TyCastSolo dv (CTrans dc1 dc2) k
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCastSolo (TyCastR dv dc1 _) dc2 k) SCastNomR = TyCastRSolo dv (RCTrans dc1 (RCSub dc2)) k
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCastSolo (TyCastRPrim dv dc1) dc2 k) SCastNomR = TyCastRSolo dv (RCTrans dc1 (RCSub dc2)) k
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCast (TyCastRSolo dv dc1 _) dc2 k) SCastNomR = TyCastR dv (RCTrans dc1 (RCSub dc2)) k
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCastPrim (TyCastRSolo dv dc1 _) dc2) SCastNomR = TyCastRPrim dv (RCTrans dc1 (RCSub dc2))
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCastSolo (TyCastRSolo dv dc1 _) dc2 k) SCastNomR = TyCastRSolo dv (RCTrans dc1 (RCSub dc2)) k
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastRSolo (TyCast dv dc1 _) dc2 k) SCastRNom = TyCastRSolo dv (RCTrans (RCSub dc1) dc2) k
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastRSolo (TyCastPrim dv dc1) dc2 k) SCastRNom = TyCastRSolo dv (RCTrans (RCSub dc1) dc2) k
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastR (TyCastSolo dv dc1 _) dc2 k) SCastRNom = TyCastR dv (RCTrans (RCSub dc1) dc2) k
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastRPrim (TyCastSolo dv dc1 _) dc2) SCastRNom = TyCastRPrim dv (RCTrans (RCSub dc1) dc2)
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastRSolo (TyCastSolo dv dc1 _) dc2 k) SCastRNom = TyCastRSolo dv (RCTrans (RCSub dc1) dc2) k
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastRSolo (TyCastR dv dc1 _) dc2 k) SCastRTrans = TyCastRSolo dv (RCTrans dc1 dc2) k
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastRSolo (TyCastRPrim dv dc1) dc2 k) SCastRTrans = TyCastRSolo dv (RCTrans dc1 dc2) k
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastR (TyCastRSolo dv dc1 _) dc2 k) SCastRTrans = TyCastR dv (RCTrans dc1 dc2) k
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastRPrim (TyCastRSolo dv dc1 _) dc2) SCastRTrans = TyCastRPrim dv (RCTrans dc1 dc2)
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastRSolo (TyCastRSolo dv dc1 _) dc2 k) SCastRTrans = TyCastRSolo dv (RCTrans dc1 dc2) k
preserveOpen _ _ _ (ECast (ECon _ _ _ _ _ _ _) _) (TyCastSolo (TyCon _ _ _ _) dc _) (SPush _ _ _ stepCo eq) =
    case coUnique dc stepCo of Eq2 _ Refl -> case eq of {}
preserveOpen _ _ _ (ECastR (ECon _ _ _ _ _ _ _) _) (TyCastRSolo (TyCon _ _ _ _) dc _) (SPushRCon _ stepCo eq) =
    case rcoUnique dc stepCo of Eq2 _ Refl -> case eq of {}
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastMatch = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastMultOne = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastMultMany = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastMultMul = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastSize0 = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastSizeUp = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastSizeMax = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastSizeFin = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastSizeInfty = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) (SCastSubMult _ _) = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastDelay = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) (SCastCoerceSize _ _) = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) SCastLit = TyCastR dv (RCSub dco) kt
preserveOpen sig g ws (ECast e _) (TyCastPrim de dco) (SCastCong _ st) = TyCastPrim (preserveOpen sig g ws e de st) dco
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastMatch = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastMultOne = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastMultMany = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastMultMul = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastSize0 = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastSizeUp = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastSizeMax = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastSizeFin = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastSizeInfty = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) (SCastSubMult _ _) = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastDelay = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) (SCastCoerceSize _ _) = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) SCastLit = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) (SCastLam _) = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) (SCastPack _) = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ECast _ _) (TyCastPrim dv dco) (SCastCon _ _ _) = TyCastRPrim dv (RCSub dco)
preserveOpen _ _ _ (ESubMult _ _) (TySubMult de SMRefl) SSubMultRefl = de
preserveOpen _ _ _ (ESubMult _ _) (TySubMult de (SMTrans d1 d2)) SSubMultTrans = TySubMult (TySubMult de d1) d2
preserveOpen sig g ws (ESubMult e _) (TySubMult de dsc) (SSubMultCong _ st) = TySubMult (preserveOpen sig g ws e de st) dsc
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCast (TyCast dv dc1 _) dc2 kt) SCastTrans = TyCast dv (CTrans dc1 dc2) kt
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCast (TyCastPrim dv dc1) dc2 kt) SCastTrans = TyCast dv (CTrans dc1 dc2) kt
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCastPrim (TyCast dv dc1 _) dc2) SCastTrans = TyCastPrim dv (CTrans dc1 dc2)
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCastPrim (TyCastPrim dv dc1) dc2) SCastTrans = TyCastPrim dv (CTrans dc1 dc2)
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCast (TyCastRPrim dv drco) dco kt) SCastNomR = TyCastR dv (RCTrans drco (RCSub dco)) kt
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCastPrim (TyCastR dv drco _) dco) SCastNomR = TyCastRPrim dv (RCTrans drco (RCSub dco))
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCastPrim (TyCastRPrim dv drco) dco) SCastNomR = TyCastRPrim dv (RCTrans drco (RCSub dco))
preserveOpen _ _ _ (ECast (ECon _ _ _ _ _ _ _) _) (TyCastPrim (TyCon _ _ _ _) dco) (SPush _ _ _ dcoStep eq) =
    case coUnique dco dcoStep of
        Eq2 _ Refl -> case eq of {}
preserveOpen sig g ws (ECastR e _) (TyCastRPrim de drco) (SCastRCong _ st) = TyCastRPrim (preserveOpen sig g ws e de st) drco
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastR (TyCast dv dc1 _) dr2 kt) SCastRNom = TyCastR dv (RCTrans (RCSub dc1) dr2) kt
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastR (TyCastPrim dv dc1) dr2 kt) SCastRNom = TyCastR dv (RCTrans (RCSub dc1) dr2) kt
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastRPrim (TyCast dv dc1 _) dr2) SCastRNom = TyCastRPrim dv (RCTrans (RCSub dc1) dr2)
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastRPrim (TyCastPrim dv dc1) dr2) SCastRNom = TyCastRPrim dv (RCTrans (RCSub dc1) dr2)
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastR (TyCastRPrim dv dr1) dr2 kt) SCastRTrans = TyCastR dv (RCTrans dr1 dr2) kt
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastRPrim (TyCastR dv dr1 _) dr2) SCastRTrans = TyCastRPrim dv (RCTrans dr1 dr2)
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastRPrim (TyCastRPrim dv dr1) dr2) SCastRTrans = TyCastRPrim dv (RCTrans dr1 dr2)
preserveOpen _ _ _ (ECastR (ECon _ _ _ _ _ _ _) _) (TyCastRPrim (TyCon _ _ _ _) drco) (SPushRCon _ drcoStep eq) =
    case rcoUnique drco drcoStep of
        Eq2 _ Refl -> case eq of {}
preserveOpen sig g ws (ECast e _) (TyCast de dco kt) (SCastCong _ st) = TyCast (preserveOpen sig g ws e de st) dco kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) (SCastLam _) = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) (SCastPack _) = TyCastR dv (RCSub dco) kt
preserveOpen sig g _ (EUnpack _ schema@(TExists _ k b) p r body) (TyUnpack _ trk ks dp db) (SUnpack _) =
    openVisible sig g k b (THidden p) (EPrivateField schema p p) body r (KHidden trk (relWk g dp)) (TyPrivateField trk ks dp dp StarRefl) db
preserveOpen sig g ws (EPrivateField _ _ cur) (TyPrivateField trk ks dp dq tr) (SSuspendScrut st) =
    TyPrivateField trk ks dp (preserveOpen sig g ws cur dq st) (starTrans tr (starSingle st))
preserveOpen sig g _ (EPrivateField (TExists _ k b) orig _) (TyPrivateField trk (KExists _ kb) dp dq@(TyPack _ kw de) tr) (SSuspendPack _ v) =
    let token = THidden orig
        kr = kindSubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect token) b (SZ (Is (EType k)) (HitType (Is token) (KHidden trk (relWk g dp)))) kb
     in TyCastR de (RCReplay trk (BareWitness v) dp dq kw tr) kr
preserveOpen sig g _ (EPrivateField (TExists _ k b) orig (ECastR (EPack (TExists f k1 b1) w e) gamma)) (TyPrivateField trk target@(KExists _ kb) dp dq@(TyCastR src@TyPack{} dc _) tr) (SSuspendCast _ v tags) =
    let token = THidden orig
        kr = kindSubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect token) b (SZ (Is (EType k)) (HitType (Is token) (KHidden trk (relWk g dp)))) kb
     in case pushedPackageTypingOpen sig g f k1 b1 k b w e gamma v tags src target dc of
            (kw, de) -> TyCastR de (RCReplay trk (CastWitness v tags) dp dq kw tr) kr
preserveOpen sig g ws (EObservedCase _ _ p _ _) (TyObservedCase d ts ks orig dp tr l ka kr da) (SObservedScrut st) =
    TyObservedCase d ts ks orig (preserveOpen sig g ws p dp st) (starTrans tr (starSingle st)) l ka kr da
preserveOpen sig g _ (EObservedCase schema@(TExists _ k _) orig cur@(EPack _ w e) r arms) (TyObservedCase (Is d) (Is ts) _ dorig dp@(TyPack _ kw df) tr l ka kr da) (SObservedPack v) =
    case algKinds sig l of
        Is kinds -> case consVal sig l of
            Is cs -> openObserved sig g k d ts kinds cs w e (EObservedField schema orig cur) r arms kw df (TyObservedField (BareWitness v) dorig dp tr) l ka kr da
preserveOpen sig g _ (EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR (EPack (TExists f k1 b1) w e) gamma) r arms) (TyObservedCase (Is d) (Is ts) target dorig dp@(TyCastR src@TyPack{} dc _) tr l ka kr da) (SObservedCast v tags) =
    case pushedParts f k1 b1 k2 b2 w e gamma of
        Is2 w2 e2 -> case pushedPackageTypingOpen sig g f k1 b1 k2 b2 w e gamma v tags src target dc of
            (kw, df) -> case algKinds sig l of
                Is kinds -> case consVal sig l of
                    Is cs -> openObserved sig g k2 d ts kinds cs w2 e2 (EObservedField schema orig cur) r arms kw df (TyObservedField (CastWitness v tags) dorig dp tr) l ka kr da
preserveOpen sig g ws (EObservedField _ cur _) (TyObservedField obs dq dz tr) (SObservedFieldScrut st) =
    TyObservedField obs (preserveOpen sig g ws cur dq st) dz (remainingTrace st tr obs)
preserveOpen _ _ _ (EObservedField _ _ _) (TyObservedField obs dq _ tr) (SObservedFieldPack v) =
    case observedTerminal tr obs (VPack v) of Refl -> case obs of BareWitness _ -> case dq of TyPack _ _ df -> df
preserveOpen sig g _ (EObservedField (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w e) gamma) _) (TyObservedField obs dq _ tr) (SObservedFieldCast v tags) =
    case observedTerminal tr obs (VCastR (CRVPack v)) of
        Refl -> case obs of
            CastWitness _ _ -> case dq of
                TyCastR src@TyPack{} dc target -> case pushedPackageTypingOpen sig g f k1 b1 k2 b2 w e gamma v tags src target dc of (_, df) -> df
preserveOpen sig g ws (EUnpackNested _ p _ _) (TyUnpackNested d ts ks dp l ka kr da) (SNestedScrut st) = TyUnpackNested d ts ks (preserveOpen sig g ws p dp st) l ka kr da
preserveOpen sig g _ (EUnpackNested (TExists _ k1 (TExists h k2 _)) (EPack _ w e) r arms) (TyUnpackNested (Is d) (Is ts) (KExists _ ki) (TyPack _ kw de) l ka kr da) (SNestedPack _) =
    case algKinds sig l of
        Is kinds -> case consVal sig l of
            Is cs -> openNestedAtWitness sig g k1 h k2 d ts kinds cs w e r arms ki kw de l ka kr da
preserveOpen sig g _ (EUnpackNested (TExists _ k2 inner@(TExists h ki _)) (ECastR (EPack (TExists f k1 b1) w e) co) r arms) (TyUnpackNested (Is d) (Is ts) target@(KExists _ kd) (TyCastR dp@TyPack{} dc _) l ka kr da) (SNestedCast v tags) =
    case pushedParts f k1 b1 k2 inner w e co of
        Is2 w2 e2 -> case pushedPackageTypingOpen sig g f k1 b1 k2 inner w e co v tags dp target dc of
            (kw, de) -> case algKinds sig l of
                Is kinds -> case consVal sig l of
                    Is cs -> openNestedAtWitness sig g k2 h ki d ts kinds cs w2 e2 r arms kd kw de l ka kr da
preserveOpen sig g ws (EUnpackCase _ p _ _) (TyUnpackCase d ts ks dp l ka kr da) (SOpenCaseScrut st) = TyUnpackCase d ts ks (preserveOpen sig g ws p dp st) l ka kr da
preserveOpen sig g _ (EUnpackCase (TExists _ k _) (EPack _ w e) r arms) (TyUnpackCase (Is d) (Is ts) _ (TyPack _ kw de) l ka kr da) (SOpenCasePack _) =
    case algKinds sig l of
        Is kinds -> case consVal sig l of
            Is cs -> openCaseAtWitness sig g k d ts kinds cs w e r arms kw de l ka kr da
preserveOpen sig g _ (EUnpackCase (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) r arms) (TyUnpackCase (Is d) (Is ts) target (TyCastR dp@TyPack{} dc _) l ka kr da) (SOpenCaseCast v tags) =
    case pushedParts f k1 b1 k2 b2 w e co of
        Is2 w2 e2 -> case pushedPackageTypingOpen sig g f k1 b1 k2 b2 w e co v tags dp target dc of
            (kw, de) -> case algKinds sig l of
                Is kinds -> case consVal sig l of
                    Is cs -> openCaseAtWitness sig g k2 d ts kinds cs w2 e2 r arms kw de l ka kr da
preserveOpen sig g _ (EUnpackPack _ (TExists _ k schema) w payload body) (TyUnpackPack _ (Is r) (TyPack _ kw dp) db) SUnpackPack =
    openVisible sig g k schema w payload body r kw dp db
preserveOpen sig g ws (EPack _ _ payload) (TyPack kd kw dp) (SPackCong st) =
    TyPack kd kw (preserveOpen sig g ws payload dp st)
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco kt) (SCastCon _ _ _) = TyCastR dv (RCSub dco) kt
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCast (TyCastR dv drco _) dco kt) SCastNomR =
    TyCastR dv (RCTrans drco (RCSub dco)) kt
preserveOpen sig g ws (ECast (ECon d j ts _ xs kos es) co) (TyCast (TyCon l lc ka1 slotsOk) dco kt) (SPush ldStep lcStep _ dcoStep eq) =
    case lookupAlgUnique l ldStep of
        AlgEq Refl Refl -> case lookupUnique lc lcStep of
            Refl -> case coUnique dco dcoStep of
                Eq2 _ Refl -> case coEnds sig g co dco of
                    Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                        Is2 _ ts2 -> case tConSpineSound u2 eq of
                            Refl -> case splitAppKind (TCon d) ts2 kt of
                                SplitAppKind (KCon l') chain -> case l of
                                    LookupAlg ld alg -> case lookupUnique ld l' of
                                        Refl -> case algDeclParamsEq alg of
                                            Refl -> case kindsVal sig l of
                                                Is ks -> case conVal sig l lc of
                                                    Is con -> case con of
                                                        MkCon slots -> case wfConAt (wfAlgAt ws l) lc of
                                                            WfCon wf ->
                                                                let wfKs = wfKindsAt ws l
                                                                    ka2 = appChainToKArgs (TCon d) ts2 ks [] chain
                                                                    eok1 = kargsToEnvOk [] ks wfKs EnvNil ka1
                                                                    eok2 = kargsToEnvOk [] ks wfKs EnvNil ka2
                                                                    seed = CoRefl (substParams [] (conPushTy ks slots))
                                                                    seedKind = wkBottomKind sig g g [] [] (conPushTy ks slots) EnvNil (conPushTyImage sig [] ks slots wfKs wf) (conPushTyKind sig [] ks slots wfKs wf)
                                                                    c0 = kpushParams ks co seed Zero
                                                                 in case substParamsEqIterTy [] (conPushTy ks slots) Params.ACANil (conPushTyImage sig [] ks slots wfKs wf) of
                                                                        Refl ->
                                                                            let dc0 =
                                                                                    kpushParamsOk
                                                                                        sig
                                                                                        g
                                                                                        []
                                                                                        ks
                                                                                        slots
                                                                                        co
                                                                                        seed
                                                                                        Zero
                                                                                        ts
                                                                                        ts2
                                                                                        []
                                                                                        []
                                                                                        dco
                                                                                        (tConSpineConApp d ts)
                                                                                        (tConSpineConApp d ts2)
                                                                                        (mkSuffixLookup ts)
                                                                                        (mkSuffixLookup ts2)
                                                                                        wfKs
                                                                                        EnvNil
                                                                                        EnvNil
                                                                                        ka1
                                                                                        ka2
                                                                                        (CRefl seedKind)
                                                                             in TyCon
                                                                                    l
                                                                                    lc
                                                                                    ka2
                                                                                    (pushSlotsOk sig g slots c0 xs kos es (tyArgs (revTys ts)) (tyArgs (revTys ts2)) (paramCtx ks) eok1 eok2 dc0 wf slotsOk)
preserveOpen sig g ws (ECastR e _) (TyCastR de drco kt) (SCastRCong _ st) = TyCastR (preserveOpen sig g ws e de st) drco kt
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastR (TyCastR dv dr1 _) dr2 kt) SCastRTrans =
    TyCastR dv (RCTrans dr1 dr2) kt
preserveOpen sig g ws (ECastR (ECon d j ts ord xs kos es) rco) (TyCastR (TyCon l lc ka1 slotsOk) drco kt) (SPushRCon _ drcoStep eq) =
    case rcoUnique drco drcoStep of
        Eq2 _ Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                Is2 _ ts2 -> case tConSpineSound u2 eq of
                    Refl -> case splitAppKind (TCon d) ts2 kt of
                        SplitAppKind (KCon l') chain -> case l of
                            LookupAlg ld alg -> case lookupUnique ld l' of
                                Refl -> case algDeclParamsEq alg of
                                    Refl -> case kindsVal sig l of
                                        Is ks -> case conVal sig l lc of
                                            Is con -> case con of
                                                MkCon slots -> case pushXsOrdRSlotOrder slots j rco xs Zero xs kos es of
                                                    Refl -> case pushKosOrdRSlotOrder slots j rco xs Zero kos es kos es of
                                                        Refl -> case pushEsOrdRSlotOrder slots j rco xs Zero kos es kos es of
                                                            Refl -> case wfConAt (wfAlgAt ws l) lc of
                                                                WfCon wf ->
                                                                    let ka2 = appChainToKArgs (TCon d) ts2 ks [] chain
                                                                     in TyCon
                                                                            l
                                                                            lc
                                                                            ka2
                                                                            ( pushSlotsOkR
                                                                                sig
                                                                                g
                                                                                slots
                                                                                slots
                                                                                xs
                                                                                kos
                                                                                es
                                                                                xs
                                                                                kos
                                                                                es
                                                                                (tyArgs (revTys ts))
                                                                                (tyArgs (revTys ts2))
                                                                                (paramCtx ks)
                                                                                Zero
                                                                                ts
                                                                                ts2
                                                                                rco
                                                                                j
                                                                                slotsOk
                                                                                drco
                                                                                (tConSpineConApp d ts)
                                                                                (tConSpineConApp d ts2)
                                                                                l
                                                                                lc
                                                                                (kargsSameLenKinds ka1)
                                                                                SPZ
                                                                                SPZ
                                                                                (kargsToEnvOk [] ks (wfKindsAt ws l) EnvNil ka2)
                                                                                wf
                                                                                slotsOk
                                                                            )
preserveOpen sig g ws (ECaseMatch e _ _ _) (TyCaseMatch de kr dm du) (SCaseMatchScrut st) = TyCaseMatch (preserveOpen sig g ws e de st) kr dm du
preserveOpen _ _ _ (ECaseMatch _ _ _ _) (TyCaseMatch _ _ dm _) SCaseMatchM = dm
preserveOpen _ _ _ (ECaseMatch _ _ _ _) (TyCaseMatch _ _ _ du) SCaseMatchU = du
preserveOpen _ _ _ (ECaseMatch _ _ _ _) (TyCaseMatch _ _ dm _) SCaseMatchCastM = dm
preserveOpen _ _ _ (ECaseMatch _ _ _ _) (TyCaseMatch _ _ _ du) SCaseMatchCastU = du
preserveOpen sig g ws (ECaseSolo e _) (TyCaseSolo mult de da kr) (SCaseSoloScrut s) =
    TyCaseSolo mult (preserveOpen sig g ws e de s) da kr
preserveOpen _ _ _ (ECaseSolo (ESolo _) _) (TyCaseSolo _ (TySolo _ de) da _) SCaseSolo = TyApp da de
preserveOpen _ _ _ (ECaseSolo (ECastR (ESolo _) _) _) (TyCaseSolo _ (TyCastRSolo (TySolo ka de) dc kb) da _) (SCaseSoloCast endpoint) =
    case rcoUnique dc endpoint of
        Eq2 Refl Refl -> TyApp da (TyCastR de (RCSoloField ka kb dc) kb)
preserveOpen _ _ _ (ECaseSolo (ECastR (ESolo _) _) _) (TyCaseSolo _ (TyCastR _ _ kt) _ _) (SCaseSoloCast _) = case kt of {}
preserveOpen sig g ws (EIntAdd _ a _) (TyIntAdd da db) (SIntAddLeft s) =
    TyIntAdd (preservePrimitive sig g ws a da s) db
preserveOpen sig g ws (EIntAdd _ _ b) (TyIntAdd da db) (SIntAddRight s) =
    TyIntAdd da (preservePrimitive sig g ws b db s)
preserveOpen _ _ _ (EIntAdd _ _ _) TyIntAdd{} SIntAddValues = TyLit
preserveOpen sig g ws (ECaseLit e _ _ _ _) (TyCaseLit de result valid ds df) (SCaseLitScrut st) =
    TyCaseLit (preserveOpen sig g ws e de st) result valid ds df
preserveOpen sig g _ (ECaseLit (ELit l) r keys arms def) (TyCaseLit TyLit _ _ ds df) SLitCase =
    openLiteral sig g l r keys arms def ds df
preserveOpen sig g _ (ECaseLit (ECastR (ELit l) _) r keys arms def) (TyCaseLit (TyCastRPrim TyLit dco) _ _ ds df) (SLitCaseCast dcoStep) =
    case rcoUnique dco dcoStep of
        Eq2 _ Refl -> openLiteral sig g l r keys arms def ds df
preserveOpen _ _ _ (ECaseLit (ECastR (ELit _) _) _ _ _ _) (TyCaseLit (TyCastR _ _ kt) _ _ _ _) (SLitCaseCast _) = case kt of {}
preserveOpen sig g _ (ECase q (ECon d i ts ord xs kos es) r alts) derivation (SCase _ la) =
    observeCase sig g q d i ts ord xs kos es r alts derivation la
preserveOpen sig g ws (ECase _ e _ _) (TyCase kq de l ka kr ok) (SCaseScrut st) =
    TyCase kq (preserveOpen sig g ws e de st) l ka kr ok
preserveOpen sig g _ (ECaseR q i (ECon d j ts ord [] [] es) co r alts) derivation (SCaseR _ la) =
    observeCaseR sig g q i d j ts ord es co r alts derivation la
preserveOpen sig g ws (ECaseR _ _ e _ _ _) (TyCaseR kq de ki dco l ka kr ok) (SCaseRScrut st) =
    case stepReflect e st of
        Refl ->
            let de' = preserveOpen sig g ws e de st
             in TyCaseR kq de' ki (CTrans dco (CStep (relWkStep g st) (relWk g de') (relWk g de))) l ka kr ok
preserveOpen sig g _ (ELet _ a e b) (TyLet _ _ de db fr _) SLet =
    case freshIndepTy @(termRepl e) @('Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)) fr of
        Refl -> tySubst sig Zero (ETerm a : g) g (RANom (CoRefl unitBody)) e b (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
preserveOpen sig g _ (EFix a e) (TyFix ka de) SFix = case substShiftTy Zero (termRepl (EFix a e)) a of
    Refl ->
        tySubst
            sig
            Zero
            (ETerm a : g)
            g
            (RANom (CoRefl unitBody))
            (EFix a e)
            e
            (SZ (Is (ETerm a)) (HitTerm (Is (EFix a e)) (TyFix ka de)))
            de
preserveOpen _ _ _ (EVar _) _ st = case st of {}
preserveOpen _ _ _ EMultOne _ st = case st of {}
preserveOpen _ _ _ EMultMany _ st = case st of {}
preserveOpen _ _ _ (EMultMul _ _) _ st = case st of {}
preserveOpen _ _ _ ESize0 _ st = case st of {}
preserveOpen _ _ _ (ESizeUp _) _ st = case st of {}
preserveOpen _ _ _ (ESizeMax _ _) _ st = case st of {}
preserveOpen _ _ _ (ESizeFin _) _ st = case st of {}
preserveOpen _ _ _ ESizeInfty _ st = case st of {}
preserveOpen _ _ _ (ELam _ _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ELamR _ _ _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ETLam _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ECoLam _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ECoLamR _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ESizeOrdLam _ _) _ st = case st of {}
preserveOpen _ _ _ (ESizeSubLam _ _ _) _ st = case st of {}
preserveOpen _ _ _ (EDelay _ _ _ _) _ st = case st of {}
preserveOpen sig g _ (ESizeOrdApp (ESizeOrdLam p body) ev) (TySizeOrdApp (TySizeOrdLam _ _ (Is r) _ db) dev) SSizeOrdBeta =
    case substShiftTy Zero (sizeOrdRepl ev) r of
        Refl -> tySubst sig Zero (ESizeOrd p : g) g (RASizeOrd ev) (ETy unitBody) body (SZ (Is (ESizeOrd p)) (HitSizeOrd (Is ev) dev)) db
preserveOpen sig g _ (ESizeSubApp (ESizeSubLam a1 b1 body) sc) (TySizeSubApp (TySizeSubLam _ _ (Is r) _ db) dsc) SSizeSubBeta =
    case substShiftTy Zero (sizeSubRepl sc) r of
        Refl -> tySubst sig Zero (ESizeSub a1 b1 : g) g (RASizeSub sc) (ETy unitBody) body (SZ (Is (ESizeSub a1 b1)) (HitSizeSub (Is sc) dsc)) db
preserveOpen sig g ws (ESizeOrdApp f _) (TySizeOrdApp df dev) (SSizeOrdAppL st) =
    TySizeOrdApp (preserveOpen sig g ws f df st) dev
preserveOpen sig g ws (ESizeSubApp f _) (TySizeSubApp df dsc) (SSizeSubAppL st) =
    TySizeSubApp (preserveOpen sig g ws f df st) dsc
preserveOpen sig g _ (ESizeOrdApp (ECastR (ESizeOrdLam (TSizeLt _ _ _) _) _) _) (TySizeOrdApp (TyCastR df@(TySizeOrdLam _ (KSizeLt ki1 kj1) _ _ _) drco (KSizeArr _ kr2)) dev) (SPushRSizeOrdAppLt drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl ->
            TyCastR
                (TySizeOrdApp df (SO_CastLt dev (CSizeOrdLtL (CSym (CSizeArrDom drco))) (CSizeOrdLtR (CSym (CSizeArrDom drco))) ki1 kj1))
                (RCSizeArrCod drco)
                kr2
preserveOpen sig g _ (ESizeOrdApp (ECastR (ESizeOrdLam (TSizeLe _ _ _) _) _) _) (TySizeOrdApp (TyCastR df@(TySizeOrdLam _ (KSizeLe ki1 kj1) _ _ _) drco (KSizeArr _ kr2)) dev) (SPushRSizeOrdAppLe drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl ->
            TyCastR
                (TySizeOrdApp df (SO_CastLe dev (CSizeOrdLeL (CSym (CSizeArrDom drco))) (CSizeOrdLeR (CSym (CSizeArrDom drco))) ki1 kj1))
                (RCSizeArrCod drco)
                kr2
preserveOpen sig g _ (ESizeSubApp (ECastR (ESizeSubLam _ _ _) _) _) (TySizeSubApp (TyCastR df@(TySizeSubLam ka1 kb1 _ _ _) drco (KSizeArr (KSizeSub ka2 _) kr2)) dsc) (SPushRSizeSubApp drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl ->
            TyCastR
                (TySizeSubApp df (SSubCast dsc (CSym (CSizeArrDom drco)) ka2 ka1 kb1))
                (RCSizeArrCod drco)
                kr2
preserveOpen sig g ws (EForce _ _ d0) (TyForce dd kj dev) (SForceCong st) =
    TyForce (preserveOpen sig g ws d0 dd st) kj dev
preserveOpen sig g _ (EForce j _ (EDelay _ i f _)) (TyForce (TyDelay _ _ dbody) kj dev) SForceBeta =
    case kindedCanon j kj of
        Refl -> case substShiftTy Zero (typeRepl j) i of
            Refl -> case substShiftTy Zero (typeRepl j) f of
                Refl -> TySizeOrdApp (TyTApp dbody kj) dev
preserveOpen sig g _ (EForce j ev (ECoerceSize _ (SubDelay s _ k f h _ pw))) (TyForce (TyCoerceSize dv (SSubDelay _ _ _ _ dle dpw)) kj dev) (SForceSubDelay _) =
    TyCoerceSize
        (TyForce dv kj (SO_TransLtLe dev dle))
        (instSizeSubDelayHas sig g s k f h j ev pw kj dev dpw)
preserveOpen sig g _ (EForce _ _ (ECastR _ _)) (TyForce (TyCastR dv drco (KDelayed _ kf2)) kj dev) (SPushRForce dvVal drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case delayValueKinds dvVal dv of
            DelayKinds ki1 kf1 ->
                let kf1j = KApp kf1 kj TRKType
                    kf2j = KApp kf2 kj TRKType
                 in TyCastR
                        (TyForce dv kj (SO_CastLt dev (CRefl kj) (CSym (CDelayedSize drco)) kj ki1))
                        (RCApp (RCSub (CDelayedFn drco)) (CRefl kj) kf1j kf2j)
                        kf2j
preserveOpen _ _ _ (ECoerceSize _ _) (TyCoerceSize de (SSubRefl _)) SCoerceSizeRefl = de
preserveOpen _ _ _ (ECoerceSize _ _) (TyCoerceSize de (SSubTrans d1 d2)) SCoerceSizeTrans =
    TyCoerceSize (TyCoerceSize de d1) d2
preserveOpen _ _ _ (ECoerceSize _ _) (TyCoerceSize de (SSubCast dsc dco ka1 _ kb2)) SCoerceSizeCast =
    TyCast (TyCoerceSize (TyCast de (CSym (CSizeSubL dco)) ka1) dsc) (CSizeSubR dco) kb2
preserveOpen sig g ws (ECoerceSize e0 _) (TyCoerceSize de dsc) (SCoerceSizeCong _ st) =
    TyCoerceSize (preserveOpen sig g ws e0 de st) dsc
preserveOpen _ _ _ (EAbsurd _ _) _ st = absurdNoStep st
preserveOpen _ _ _ (ETy _) d _ = case d of {}

-- | Preservation: a step keeps the type of a closed expression.
preserve ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Step sig [] e e' ->
    HasType sig [] e' a
preserve sig ws = preserveOpen sig [] ws

-- | Replacing a strict primitive field preserves the constructor telescope.
preserveFields ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    FieldStep ELit (PrimFieldReduction sig g) (slotOrder slots) es fs ->
    SlotsOk sig g slots xs kos fs env
preserveFields _ _ _ [] [] SlotsNil st = case st of {}
preserveFields sig g ws (SEx k : slots) es (SlotsEx kx rest) st = case k of
    KType -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTy st))
    KUnboxed _ -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTy st))
    KTy _ -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTyK st))
    KFun _ _ _ -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTyArr st))
    KCoFun _ _ _ -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTyArr st))
preserveFields sig g ws (SEq _ : slots) es (SlotsEq k rest) st = SlotsEq k (preserveFields sig g ws slots es rest (pastErased EraseCo st))
preserveFields sig g ws (SEqR _ : slots) es (SlotsEqR k rest) st = SlotsEqR k (preserveFields sig g ws slots es rest (pastErased EraseCo st))
preserveFields sig g ws (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd dev rest) st = SlotsSizeOrd dev (preserveFields sig g ws slots es rest (pastErased EraseCo st))
preserveFields sig g ws (SField _ _ : slots) (_ : es) (SlotsField d rest) st = case pastLazy LazyTm st of
    LazyTail s -> SlotsField d (preserveFields sig g ws slots es rest s)
preserveFields sig g ws (SPrimField _ : slots) (e : es) (SlotsPrim d rest) st = case st of
    FieldHere (FieldReduces s) -> SlotsPrim (preserveOpen sig g ws e d s) rest
    FieldHere (FieldDropsCast dcStep) -> case e of
        ECastR (ELit _) _ -> case d of
            TyCastRPrim TyLit dc -> case rcoUnique dc dcStep of
                Eq2 _ Refl -> SlotsPrim TyLit rest
            TyCastR _ _ kt -> case kt of {}
    FieldPastPrim s -> SlotsPrim d (preserveFields sig g ws slots es rest s)
    FieldPastLazy l _ -> case l of {}
    FieldPastErased n _ -> case n of {}

-- | A primitive observation preserves its primitive type.
preservePrimitive ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e (TPrim p) ->
    PrimFieldReduction sig g e e' ->
    HasType sig g e' (TPrim p)
preservePrimitive sig g ws e d (FieldReduces s) = preserveOpen sig g ws e d s
preservePrimitive _ _ _ (ECastR (ELit _) _) (TyCastRPrim TyLit dc) (FieldDropsCast s) =
    case rcoUnique dc s of Eq2 _ Refl -> TyLit
preservePrimitive _ _ _ (ECastR (ELit _) _) (TyCastR _ _ kt) (FieldDropsCast _) = case kt of {}

-- | Preservation for the match step of a retained match.
caseRPres ::
    forall g ks cs alt.
    foreach (sig :: Sig) (q :: Ty) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (slots :: List Slot) (es :: List Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    SlotsOk sig g slots [] [] es (tyArgs (revTys ts)) ->
    ord :~: slotOrder slots ->
    CoHas sig g co i (reflect (ECon d j ts ord [] [] es)) ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    AltsROk sig g q alts cs ts i d Zero r ->
    Lookup alts j alt ->
    HasType sig g (ECoApp (applyOrd ord alt [] [] es) co) r
caseRPres sig q i d j ts _ slots es co r alts slotsOk Refl dco _ lc ok la =
    case altRAt ok la lc (plusZeroR la) of
        AltRHit fo fm dalt -> case fieldsOfAllTagTm fo slotsOk of
            Refl -> case lookupVal alts la of
                Is alt -> case fieldsMultsVal slots fo of
                    Is2 mpis fts -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
                        Is pis -> case applyOrdSlotOrder slots alt [] [] es of
                            Refl -> case applySlotsFields slots alt es fo slotsOk of
                                Refl -> case substShiftTy Zero (coerRepl co) r of
                                    Refl ->
                                        TyCoApp
                                            (applyAlt sig q mpis pis fts fo alt (tyArgs (revTys ts)) i d j ts r [] es fm dalt slotsOk)
                                            dco

-- | Select one typed branch or its typed default.
typedBranchAt :: foreach (i :: Maybe Nat) (es :: List Expr) -> LitBranches sig g ks es t -> HasType sig g def t -> HasType sig g (branchAt i es def) t
typedBranchAt Nothing _ _ df = df
typedBranchAt (Just _) [] LBNil df = df
typedBranchAt (Just Zero) (_ : _) (LBCons de _) _ = de
typedBranchAt (Just (Succ i)) (_ : es) (LBCons _ ds) df = typedBranchAt (Just i) es ds df

-- | Substitute the observed literal for the whole-scrutinee binder.
openLiteral :: foreach (sig :: Sig) (g :: List Entry) (l :: PrimLit) (r :: Ty) (ks :: List PrimLit) (es :: List Expr) (def :: Expr) -> LitBranches sig (ETerm (TPrim (litType l)) : g) ks es (shiftTy Zero r) -> HasType sig (ETerm (TPrim (litType l)) : g) def (shiftTy Zero r) -> HasType sig g (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) es def)) r
openLiteral sig g l r ks es def ds df = case substShiftTy Zero (termRepl (ELit l)) r of
    Refl -> tySubst sig Zero (ETerm (TPrim (litType l)) : g) g (RANom (CoRefl unitBody)) (ELit l) (branchAt (findLit l ks) es def) (SZ (Is (ETerm (TPrim (litType l)))) (HitTerm (Is (ELit l)) TyLit)) (typedBranchAt (findLit l ks) es ds df)

-- | Push a function cast through application at a concrete result representation.
pushFunction ::
    foreach (src :: Ty) (rco :: RCo) (e :: Expr) ->
    FunView src tm1 mp a b ->
    FunView dst tm2 mp' a' b' ->
    HasKind sig g a KType ->
    HasType sig g f src ->
    RCoHas sig g rco src dst ->
    HasType sig g e a' ->
    RuntimeType sig g (instTm b' e) ->
    HasType sig g (ECastR (EApp f (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (instTm b' e)
pushFunction src rco e source target ka df dc de result =
    let argument = ECastR e (RCoSym (RCoFunDom rco))
        darg = TyCastR de (RCSym (RCFunDom source target dc)) ka
        applied = applyFunction src argument source df darg
        codomain = RCFunInst source target dc de
     in case result of
            LiftedResult kb -> TyCastR applied codomain kb
            SoloResult kb -> TyCastRSolo applied codomain kb
            PrimitiveResult -> TyCastRPrim applied codomain

-- | An ordinary target's codomain does not depend on the argument.
pushOrdinary ::
    foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) (e :: Expr) ->
    FunView src tm1 mp a b ->
    HasKind sig g a KType ->
    HasType sig g f src ->
    RCoHas sig g rco src (TArr tm2 m mp' a' b') ->
    HasKind sig g (TArr tm2 m mp' a' b') KType ->
    HasType sig g e a' ->
    HasType sig g (ECastR (EApp f (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) b'
pushOrdinary sig g rco e source ka df dc kf de = case rcoEnds sig g rco dc of
    Is2 src (TArr _ _ _ _ b) -> case substShiftTy Zero (termRepl e) b of
        Refl -> case kf of
            KArr _ _ _ kb -> pushFunction src rco e source OrdinaryFun ka df dc de (LiftedResult kb)
            KArrSolo _ _ _ kb -> pushFunction src rco e source OrdinaryFun ka df dc de (SoloResult kb)
            KArrPrim _ _ _ -> pushFunction src rco e source OrdinaryFun ka df dc de PrimitiveResult

-- | A retained target's codomain is instantiated at the actual argument.
pushRetained ::
    foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) (e :: Expr) ->
    FunView src tm1 mp a b ->
    HasKind sig g a KType ->
    HasType sig g f src ->
    RCoHas sig g rco src (TPi tm2 v mp' a' b') ->
    HasKind sig g (TPi tm2 v mp' a' b') KType ->
    HasType sig g e a' ->
    HasType sig g (ECastR (EApp f (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (instTm b' e)
pushRetained sig g rco e source ka df dc (KPi _ _ _ kb) de = case rcoEnds sig g rco dc of
    Is2 src (TPi _ _ _ a b) ->
        let result = kindSubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e b (SZ (Is (ERet a)) (HitRet (Is e) de)) kb
         in pushFunction src rco e source RetainedFun ka df dc de (LiftedResult result)

-- | Type the selected constructor alternative in its original open context.
observeCase ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (r :: Ty) (alts :: List Expr) ->
    HasType sig g (ECase q (ECon d i ts ord xs kos es) r alts) t -> Lookup alts i alt -> HasType sig g (applyOrd ord alt xs kos es) t
observeCase sig g q d i ts ord xs kos es r alts (TyCase _ (TyCon l' lc _ slotsOk) l ka _ ok) la =
    case tConAppInjKArgs d ts l ka Refl of
        ConAppEq -> case lookupAlgUnique l l' of
            AlgEq Refl Refl -> case lookupVal alts la of
                Is alt -> case conVal sig l lc of
                    Is con -> case con of
                        MkCon slots -> case applyOrdSlotOrder slots alt xs kos es of
                            Refl -> case altAt ok lc la of
                                AltHit sm dalt -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
                                    Is pis -> applyGAlt sig g alt slots pis xs kos es (tyArgs (revTys ts)) r dalt slotsOk

-- | Type the selected constructor alternative in its original open context.
observeCaseR ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (es :: List Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    HasType sig g (ECaseR q i (ECon d j ts ord [] [] es) co r alts) t -> Lookup alts j alt -> HasType sig g (ECoApp (applyOrd ord alt [] [] es) co) t
observeCaseR sig _ q i d j ts ord es co r alts (TyCaseR _ (TyCon l' lc _ slotsOk) _ dco l ka _ ok) la =
    case tConAppInjKArgs d ts l ka Refl of
        ConAppEq -> case lookupAlgUnique l l' of
            AlgEq Refl Refl -> case conVal sig l lc of
                Is con -> case con of
                    MkCon slots -> caseRPres sig q i d j ts ord slots es co r alts slotsOk Refl dco l lc ok la
