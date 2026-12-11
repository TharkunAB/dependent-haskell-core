{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Proof-carrying Dependent Core-to-Core contextual superoptimization
exploiting dependent typing derivations ('HasType', 'CoHas', 'RCoHas',
'Apart', 'RolesSig', and 'LogicalHasType'):

  * 'CoreWhnfEquiv': bidirectional closed operational and WHNF equivalence
    witness preserving both exact erased values and divergence behavior.
  * Pass A ('pruneDeadAlts'): canonicalizes 'Apart'-refuted GADT case
    branches to minimal 'EAbsurd' with unconditional WHNF soundness.
  * Pass B1 ('specKnownCase'): reduces known pure-field 'ECon'/'EMatch'
    scrutinees via 'preserveOpen' and 'stepsToCoreWhnfEquiv'.
  * Pass B2 ('contextualCaseReuseEquiv'): proves deterministic specialization
    of nested 'ECase' on the same scrutinee under closing substitutions
    using 'stepUnique'.
  * Pass B3 ('elimPhantomRebox'): eliminates single-constructor phantom-index
    reboxing (@case e of { C x -> C @idx' x }@ -> @ECastR e (RCoCon d ...)@)
    via 'inferLeastRoles' ('RolesSig') with unconditional WHNF equivalence
    even when @e@ diverges.
  * Pass B4 ('fuseCaseOfCase'): non-duplicating case-of-case fusion guarded
    by 'isTrivialExpr' against code blowup, with unconditional WHNF
    equivalence.
  * Pass C1/C2 ('Terminates', 'eraseProofCase', 'elimInvariantCase'):
    strictly termination-guarded erasure of zero-field equality witnesses
    and branch-invariant matches, paired with explicit in-kernel divergence
    counterexamples ('efixReflDiverges', 'keepBottomDiverges') proving the
    termination guard is necessary.
  * Pass D3 ('foldClosedSteps'): bounded closed 'StepsTo' constant folding
    via "DHCore.Dep.Run".
  * 'superoptCore' / 'superoptClosedCore': compositional Core-to-Core
    superoptimizer preserving 'HasType' (and thus '.lfdag' exportability).
-}
module DHCore.Dep.Superopt.Core (
    -- * Bidirectional operational / WHNF equivalence and proof-carrying results
    RValueMatch (..),
    CoreWhnfEquiv (..),
    coreWhnfRefl,
    coreWhnfSym,
    coreWhnfTrans,
    stepsToCoreWhnfEquiv,
    SuperoptCoreResult (..),
    ClosedSuperoptResult (..),

    -- * Pass A: Unreachable GADT branch pruning
    PrunedAltsRel (..),
    pruneDeadAlt,
    pruneDeadAlts,
    pruneDeadCase,
    pruneDeadCaseEquiv,

    -- * Pass B1 & B2: Known-constructor and contextual case specialization
    specKnownCase,
    contextualCaseReuseEquiv,

    -- * Pass B3: Phantom-index single-constructor rebox elimination (RolesSig)
    BuiltRCoArgs (..),
    buildPhantomRCoArgs,
    elimPhantomRebox,
    elimPhantomReboxEquiv,

    -- * Pass B4: Non-duplicating case-of-case fusion
    altsWk1,
    fuseCaseOfCase,
    fuseCaseOfCaseEquiv,

    -- * Pass C1/C2: Termination-guarded proof erasure and branch-invariant case elimination
    Terminates (..),
    terminatesToValue,
    eraseProofCase,
    elimInvariantCase,

    -- * Explicit divergence counterexamples (proving Pass C's termination guard is required)
    efixReflSig,
    wfEfixReflSig,
    efixReflLoop,
    efixReflLoopTyped,
    efixReflCaseExpr,
    efixReflCaseTyped,
    efixReflDiverges,
    keepBotSig,
    wfKeepBotSig,
    keepBotLoop,
    keepBotLoopTyped,
    keepBotCaseExpr,
    keepBotCaseTyped,
    keepBottomDiverges,

    -- * Pass D3: Bounded closed StepsTo constant folding
    foldClosedSteps,

    -- * Compositional Core-to-Core superoptimization driver
    superoptCoreWithRoles,
    superoptCore,
    superoptClosedCore,
    superoptClosedCoreLF,
) where

import DHCore.Dep.Context (
    Insert (..),
    Is (..),
    Is2 (..),
    RolesDeclAt (..),
    algKinds,
    applyArgsSplit,
    lookupVal,
    rolesDeclAt,
    slotMultsPis,
    tConSpineAccSound,
    tConSpineConApp,
    typeOfD,
 )
import DHCore.Dep.Eq (eqTy, eqTys)
import DHCore.Dep.EraseThm.Step (RTerm, eraseTerm (..))
import DHCore.Dep.Eval (Picked (..), pickAlt, pickAltR)
import DHCore.Dep.Fresh (FreshTy, letIndexDec)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Logical.Fundamental (logicalNormalize)
import DHCore.Dep.Logical.NbE (NormalizesTo (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalWfSig (..))
import DHCore.Dep.Meta (kArgsToKind)
import DHCore.Dep.Params (shiftTyArgs)
import DHCore.Dep.Preserve (preserve, preserveOpen)
import DHCore.Dep.Regularity (lambdaResult, retainedResult)
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, retFunView)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), inferLeastRoles)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig (
    AlgDecl (..),
    AlgEq (..),
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Lookup (..),
    LookupAlg (..),
    MultProd (..),
    Role (..),
    RoleTable,
    Sig,
    Slot (..),
    TypeRetKind (..),
    galtTy (..),
    lookupAlgInd,
    lookupAlgUnique,
    slotOrder (..),
 )
import DHCore.Dep.Step (
    Star (..),
    Step (..),
    StepsTo,
    Value (..),
    applyOrd (..),
    stepTarget,
    stepUnique,
    valueNoStep,
 )
import DHCore.Dep.StepLemmas (shiftApplyTyArgs, shiftParamsKindU, shiftRevTys, shiftSlotMultsOk)
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Superopt.Lower (HasApartEqSlot (..), apartBranchUnreachable, findApartEqSlot)
import DHCore.Dep.Superopt.Syntax (
    countUseAlts (..),
    efixReflCaseExpr (..),
    efixReflLoop (..),
    efixReflSig (..),
    isIdentityVarSpine (..),
    isTrivialExpr (..),
    keepBotCaseExpr (..),
    keepBotCaseExprWith (..),
    keepBotLoop (..),
    keepBotSig (..),
    listLenNat (..),
    peelLamRBody (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    lowerTy (..),
    revTys (..),
    shiftArgs (..),
    shiftEs (..),
    shiftTy (..),
    shiftTys (..),
    substParamsD (..),
    tConApp (..),
    tConSpine (..),
    tyArgs (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    CoHas (..),
    Entry (..),
    FieldMultsOk (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    LookupEntry (..),
    RCoArgs (..),
    RCoHas (..),
    RolesSig,
    RuntimeType (..),
    SlotMultsOk (..),
    SlotsOk (..),
    WfCon (..),
    WfCons (..),
    WfDecls (..),
    WfKind (..),
    WfKinds (..),
    WfSig,
    WfSlots (..),
 )
import DHCore.Dep.Weaken (algConsVal, apartShift, kindWk, shiftGAltTy, tyWk)
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import Data.Void (Void)
import GHC.List (List)

{- Note [WHNF and divergence soundness of contextual Core superoptimization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In a lazy, possibly-divergent Dependent Core calculus (which includes 'EFix'),
an optimization is only sound if it preserves both observable runtime values
and non-termination ('CoreWhnfEquiv').

  * Unconditional WHNF-exact passes (A, B1, B2, B3, B4, D3): preserve exact
    convergence and divergence even when arbitrary subterms contain 'EFix'.
    Pass B3 ('elimPhantomRebox') relies on single-constructor Canonical Forms
    and strictness of both 'ECase' and 'ECastR' in their scrutinee, so both
    sides diverge on bottom and yield identical erased values on constructor
    values.
  * Termination-guarded passes (C1, C2): dropping a 'case' on a zero-field
    proof witness ('EqT' / ':~:') or on a branch-invariant match is sound ONLY
    when the scrutinee is guaranteed to terminate ('Terminates'). Removing
    that guard breaks WHNF semantics, demonstrated inside the kernel by
    'efixReflDiverges' and 'keepBottomDiverges'.
-}

-- ---------------------------------------------------------------------------
-- Bidirectional operational / WHNF equivalence and result containers
-- ---------------------------------------------------------------------------

-- | Witness that closed expression @e@ evaluates to a value with erased runtime form @rv@.
type RValueMatch :: Sig -> Expr -> RTerm -> Type
data RValueMatch sig e rv where
    MkRValueMatch ::
        foreach (v' :: Expr) ->
        StepsTo sig [] e v' ->
        Value sig [] v' ->
        eraseTerm v' :~: rv ->
        RValueMatch sig e rv

{- | Bidirectional closed WHNF equivalence: @e1@ reaches a value iff @e2@
reaches a value, and both produce identical erased runtime values. Hence
@e1@ diverges iff @e2@ diverges.
-}
type CoreWhnfEquiv :: Sig -> Expr -> Expr -> Type
data CoreWhnfEquiv sig e1 e2 where
    MkCoreWhnfEquiv ::
        (foreach (v :: Expr) -> StepsTo sig [] e1 v -> Value sig [] v -> RValueMatch sig e2 (eraseTerm v)) ->
        (foreach (v :: Expr) -> StepsTo sig [] e2 v -> Value sig [] v -> RValueMatch sig e1 (eraseTerm v)) ->
        CoreWhnfEquiv sig e1 e2

-- | Reflexivity of 'CoreWhnfEquiv'.
coreWhnfRefl :: foreach (sig :: Sig) (e :: Expr) -> CoreWhnfEquiv sig e e
coreWhnfRefl _ _ =
    MkCoreWhnfEquiv
        (\v st val -> MkRValueMatch v st val Refl)
        (\v st val -> MkRValueMatch v st val Refl)

-- | Symmetry of 'CoreWhnfEquiv'.
coreWhnfSym :: CoreWhnfEquiv sig e1 e2 -> CoreWhnfEquiv sig e2 e1
coreWhnfSym (MkCoreWhnfEquiv fwd bwd) = MkCoreWhnfEquiv bwd fwd

-- | Transitivity of 'CoreWhnfEquiv'.
coreWhnfTrans :: CoreWhnfEquiv sig e1 e2 -> CoreWhnfEquiv sig e2 e3 -> CoreWhnfEquiv sig e1 e3
coreWhnfTrans (MkCoreWhnfEquiv f12 b12) (MkCoreWhnfEquiv f23 b23) =
    MkCoreWhnfEquiv
        ( \v st1 val1 -> case f12 v st1 val1 of
            MkRValueMatch v2 st2 val2 eq12 -> case f23 v2 st2 val2 of
                MkRValueMatch v3 st3 val3 eq23 -> case eq12 of
                    Refl -> MkRValueMatch v3 st3 val3 eq23
        )
        ( \v st3 val3 -> case b23 v st3 val3 of
            MkRValueMatch v2 st2 val2 eq32 -> case b12 v2 st2 val2 of
                MkRValueMatch v1 st1 val1 eq21 -> case eq32 of
                    Refl -> MkRValueMatch v1 st1 val1 eq21
        )

-- | Determinism of multi-step reduction to a value: stepping @e1 -> e2@ preserves the target trace.
stepsDeterministicSplit ::
    foreach (sig :: Sig) (e1 :: Expr) (e2 :: Expr) (v :: Expr) ->
    Step sig [] e1 e2 ->
    StepsTo sig [] e1 v ->
    Value sig [] v ->
    StepsTo sig [] e2 v
stepsDeterministicSplit _ _ _ _ st StarRefl val = valueNoStep val st
stepsDeterministicSplit _ _ _ _ st (StarStep st1 rest) _ =
    case stepUnique st st1 of
        Refl -> rest

-- | Any deterministic closed reduction trace @e1 ->* e2@ witnesses 'CoreWhnfEquiv sig e1 e2'.
stepsToCoreWhnfEquiv ::
    foreach (sig :: Sig) (e1 :: Expr) (e2 :: Expr) ->
    StepsTo sig [] e1 e2 ->
    CoreWhnfEquiv sig e1 e2
stepsToCoreWhnfEquiv sig e1 _ StarRefl = coreWhnfRefl sig e1
stepsToCoreWhnfEquiv sig e1 e3 (StarStep st rest) = case stepTarget sig [] e1 st of
    Is e2 ->
        let eq12 =
                MkCoreWhnfEquiv
                    (\v st1 val -> MkRValueMatch v (stepsDeterministicSplit sig e1 e2 v st st1 val) val Refl)
                    (\v st2 val -> MkRValueMatch v (StarStep st st2) val Refl)
         in coreWhnfTrans eq12 (stepsToCoreWhnfEquiv sig e2 e3 rest)

-- | Result of a type-preserving Core-to-Core superoptimization pass in context @g@.
type SuperoptCoreResult :: Sig -> List Entry -> Expr -> Ty -> Type
data SuperoptCoreResult sig g e ty where
    MkSuperoptCore ::
        foreach (e' :: Expr) ->
        HasType sig g e' ty ->
        SuperoptCoreResult sig g e ty

-- | Result of a closed Core-to-Core superoptimization pass with 'HasType' and 'CoreWhnfEquiv'.
type ClosedSuperoptResult :: Sig -> Expr -> Ty -> Type
data ClosedSuperoptResult sig e ty where
    MkClosedSuperopt ::
        foreach (e' :: Expr) ->
        HasType sig [] e' ty ->
        CoreWhnfEquiv sig e e' ->
        ClosedSuperoptResult sig e ty

-- ---------------------------------------------------------------------------
-- Pass A: Unreachable GADT branch pruning
-- ---------------------------------------------------------------------------

retFunSameKept ::
    forall tm mp a b mp' a' b' r.
    RetFunView tm Required mp a b (TPi tm Required mp' a' b') ->
    (mp :~: mp' -> a :~: a' -> b :~: b' -> r) ->
    r
retFunSameKept KeptRetained k = k Refl Refl Refl

retFunSameUnused ::
    forall tm mp a b mp' a' b' r.
    RetFunView tm Required mp a b (TArr tm (TTm (EMatch Unmatchable)) mp' a' b') ->
    (mp :~: mp' -> a :~: a' -> FreshTy Zero b -> lowerTy b :~: b' -> r) ->
    r
retFunSameUnused (RequiredUnused fr) k = k Refl Refl fr Refl

-- | Build a canonical 'EAbsurd' body under the syntactic binders of an unreachable GADT alternative.
pruneDeadAlt ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (r :: Ty) ->
    HasApartEqSlot slots env ->
    HasType sig g alt (galtTy slots pis env r) ->
    SuperoptCoreResult sig g alt (galtTy slots pis env r)
pruneDeadAlt sig g alt slots pis env r ap d = case ap of
    ApartEqHere apEq -> case slots of
        SEq (MkEqn _ _) : restSlots -> case d of
            TyCoLam kl krt kb _ -> case alt of
                ECoLam l' rt' _ ->
                    let bodyTy = galtTy restSlots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r)
                     in MkSuperoptCore
                            (ECoLam l' rt' (EAbsurd bodyTy (CoVar Zero)))
                            (TyCoLam kl krt kb (TyAbsurd (CVar EHere) (apartShift @Zero apEq) kb))
            _ -> MkSuperoptCore alt d
    ApartEqSkipEx rest -> case slots of
        SEx _ : restSlots -> case d of
            TyTLam wk kb db -> case alt of
                ETLam tm k body ->
                    case pruneDeadAlt sig (EType k : g) body restSlots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero r) rest db of
                        MkSuperoptCore body' db' -> MkSuperoptCore (ETLam tm k body') (TyTLam wk kb db')
            _ -> MkSuperoptCore alt d
    ApartEqSkipEq rest -> case slots of
        SEq (MkEqn _ _) : restSlots -> case d of
            TyCoLam kl krt kb db -> case alt of
                ECoLam l' rt' body ->
                    case pruneDeadAlt sig (ECoer l' rt' : g) body restSlots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero r) rest db of
                        MkSuperoptCore body' db' -> MkSuperoptCore (ECoLam l' rt' body') (TyCoLam kl krt kb db')
            _ -> MkSuperoptCore alt d
    ApartEqSkipEqR rest -> case slots of
        SEqR (MkEqn _ _) : restSlots -> case d of
            TyCoLamR kl krt kb db -> case alt of
                ECoLamR l' rt' body ->
                    case pruneDeadAlt sig (ECoerR l' rt' : g) body restSlots pis (shiftArgs Zero env) (shiftTy Zero r) rest db of
                        MkSuperoptCore body' db' -> MkSuperoptCore (ECoLamR l' rt' body') (TyCoLamR kl krt kb db')
            _ -> MkSuperoptCore alt d
    ApartEqSkipSizeOrd _ -> MkSuperoptCore alt d
    ApartEqSkipPrim _ -> MkSuperoptCore alt d
    ApartEqSkipField rest -> case slots of
        SField _ f : restSlots ->
            let argTy = substParamsD Zero env f
                env' = ArgTy (TVar Zero) : shiftArgs Zero env
             in case pis of
                    altPi : restPis ->
                        let bodyTy = galtTy restSlots restPis env' (shiftTy Zero r)
                         in case retFunView ModeP Required altPi argTy bodyTy of
                                KeptRetained -> case d of
                                    TyLamR kmp ka kb db -> case alt of
                                        ELamR ModeP Required mp a body -> case typeOfD sig (ERet a : g) body db of
                                            Is bTy -> retFunSameKept (retFunView ModeP Required mp a bTy) $ \Refl Refl Refl ->
                                                case pruneDeadAlt sig (ERet a : g) body restSlots restPis env' (shiftTy Zero r) rest db of
                                                    MkSuperoptCore body' db' -> MkSuperoptCore (ELamR ModeP Required mp a body') (TyLamR kmp ka kb db')
                                        _ -> MkSuperoptCore alt d
                                    _ -> MkSuperoptCore alt d
                                RequiredUnused frSlots -> case d of
                                    TyLam kmp ka db frB -> case alt of
                                        ELam ModeP mp a body -> case typeOfD sig (ETerm a : g) body db of
                                            Is bTy -> case lowerFresh bTy frB of
                                                Refl -> case lowerFresh bodyTy frSlots of
                                                    Refl ->
                                                        case pruneDeadAlt sig (ETerm a : g) body restSlots restPis env' (shiftTy Zero r) rest db of
                                                            MkSuperoptCore body' db' -> MkSuperoptCore (ELam ModeP mp a body') (TyLam kmp ka db' frSlots)
                                    TyLamR kmp ka kb db -> case alt of
                                        ELamR ModeP Required mp a body -> case typeOfD sig (ERet a : g) body db of
                                            Is bTy -> retFunSameUnused (retFunView ModeP Required mp a bTy) $ \Refl Refl frB Refl ->
                                                case lowerFresh bTy frB of
                                                    Refl -> case lowerFresh bodyTy frSlots of
                                                        Refl ->
                                                            case pruneDeadAlt sig (ERet a : g) body restSlots restPis env' (shiftTy Zero r) rest db of
                                                                MkSuperoptCore body' db' -> MkSuperoptCore (ELamR ModeP Required mp a body') (TyLamR kmp ka kb db')
                                        _ -> MkSuperoptCore alt d
                                    _ -> MkSuperoptCore alt d
                    [] ->
                        let bodyTy = galtTy restSlots [] env' (shiftTy Zero r)
                         in case retFunView ModeP Required TMultMany argTy bodyTy of
                                KeptRetained -> case d of
                                    TyLamR kmp ka kb db -> case alt of
                                        ELamR ModeP Required mp a body -> case typeOfD sig (ERet a : g) body db of
                                            Is bTy -> retFunSameKept (retFunView ModeP Required mp a bTy) $ \Refl Refl Refl ->
                                                case pruneDeadAlt sig (ERet a : g) body restSlots [] env' (shiftTy Zero r) rest db of
                                                    MkSuperoptCore body' db' -> MkSuperoptCore (ELamR ModeP Required mp a body') (TyLamR kmp ka kb db')
                                        _ -> MkSuperoptCore alt d
                                    _ -> MkSuperoptCore alt d
                                RequiredUnused frSlots -> case d of
                                    TyLam kmp ka db frB -> case alt of
                                        ELam ModeP mp a body -> case typeOfD sig (ETerm a : g) body db of
                                            Is bTy -> case lowerFresh bTy frB of
                                                Refl -> case lowerFresh bodyTy frSlots of
                                                    Refl ->
                                                        case pruneDeadAlt sig (ETerm a : g) body restSlots [] env' (shiftTy Zero r) rest db of
                                                            MkSuperoptCore body' db' -> MkSuperoptCore (ELam ModeP mp a body') (TyLam kmp ka db' frSlots)
                                    TyLamR kmp ka kb db -> case alt of
                                        ELamR ModeP Required mp a body -> case typeOfD sig (ERet a : g) body db of
                                            Is bTy -> retFunSameUnused (retFunView ModeP Required mp a bTy) $ \Refl Refl frB Refl ->
                                                case lowerFresh bTy frB of
                                                    Refl -> case lowerFresh bodyTy frSlots of
                                                        Refl ->
                                                            case pruneDeadAlt sig (ERet a : g) body restSlots [] env' (shiftTy Zero r) rest db of
                                                                MkSuperoptCore body' db' -> MkSuperoptCore (ELamR ModeP Required mp a body') (TyLamR kmp ka kb db')
                                        _ -> MkSuperoptCore alt d
                                    _ -> MkSuperoptCore alt d

-- | Relation stating two alternative lists differ only on 'Apart'-unreachable GADT constructors.
type PrunedAltsRel :: List Con -> List Ty -> List Expr -> List Expr -> Type
data PrunedAltsRel cs ts alts1 alts2 where
    PARNil :: PrunedAltsRel [] ts [] []
    PARSame :: PrunedAltsRel cs ts alts1 alts2 -> PrunedAltsRel (c : cs) ts (a : alts1) (a : alts2)
    PARApart ::
        HasApartEqSlot slots (tyArgs (revTys ts)) ->
        PrunedAltsRel cs ts alts1 alts2 ->
        PrunedAltsRel (MkCon slots : cs) ts (a1 : alts1) (a2 : alts2)

prunedAltsRelSym :: PrunedAltsRel cs ts alts1 alts2 -> PrunedAltsRel cs ts alts2 alts1
prunedAltsRelSym PARNil = PARNil
prunedAltsRelSym (PARSame rest) = PARSame (prunedAltsRelSym rest)
prunedAltsRelSym (PARApart ap rest) = PARApart ap (prunedAltsRelSym rest)

-- | Result of pruning unreachable GADT alternatives in an 'AltsOk' list.
data PrunedAlts sig g q cs ts r where
    MkPrunedAlts :: foreach (alts' :: List Expr) -> AltsOk sig g q alts' cs ts r -> PrunedAlts sig g q cs ts r

-- | Result of 'pruneDeadAlts' carrying 'PrunedAltsRel' for operational soundness.
data PrunedAltsWithRel sig g q cs ts alts r where
    MkPrunedAltsWithRel ::
        foreach (alts' :: List Expr) ->
        AltsOk sig g q alts' cs ts r ->
        PrunedAltsRel cs ts alts alts' ->
        PrunedAltsWithRel sig g q cs ts alts r

-- | Prune every 'Apart'-unreachable GADT alternative in an ordinary case.
pruneDeadAlts ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    AltsOk sig g q alts cs ts r ->
    PrunedAltsWithRel sig g q cs ts alts r
pruneDeadAlts _ _ _ [] [] _ _ AltsNil = MkPrunedAltsWithRel [] AltsNil PARNil
pruneDeadAlts sig g q (alt : alts) (MkCon slots : cs) ts r (AltsCons sm da rest) =
    case pruneDeadAlts sig g q alts cs ts r rest of
        MkPrunedAltsWithRel alts' rest' rel -> case findApartEqSlot slots (tyArgs (revTys ts)) of
            Just ap -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
                Is pis -> case pruneDeadAlt sig g alt slots pis (tyArgs (revTys ts)) r ap da of
                    MkSuperoptCore alt' da' -> MkPrunedAltsWithRel (alt' : alts') (AltsCons sm da' rest') (PARApart ap rel)
            Nothing -> MkPrunedAltsWithRel (alt : alts') (AltsCons sm da rest') (PARSame rel)

-- | Pass A on an ordinary 'ECase': prune every unreachable GADT branch while preserving 'HasType'.
pruneDeadCase ::
    forall r.
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e r ->
    SuperoptCoreResult sig g e r
pruneDeadCase sig g (ECase q scr rTy alts) (TyCase kq de ld ka kr altsOk) =
    case algConsVal sig ld of
        Is cs -> case applyArgsSplit (typeOfD sig g scr de) ka of
            Is2 _ ts -> case pruneDeadAlts sig g q alts cs ts rTy altsOk of
                MkPrunedAltsWithRel alts' altsOk' _ ->
                    MkSuperoptCore (ECase q scr rTy alts') (TyCase kq de ld ka kr altsOk')
pruneDeadCase _ _ e d = MkSuperoptCore e d

lookupPrunedRel ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (cs :: List Con) (ts :: List Ty) (alts1 :: List Expr) (alts2 :: List Expr) (i :: Nat) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (alt1 :: Expr) ->
    PrunedAltsRel cs ts alts1 alts2 ->
    Lookup cs i (MkCon slots) ->
    Lookup alts1 i alt1 ->
    SlotsOk sig [] slots xs kos es (tyArgs (revTys ts)) ->
    Lookup alts2 i alt1
lookupPrunedRel sig ws cs ts alts1 alts2 i slots xs kos es alt1 rel lc la slotsOk = case rel of
    PARNil -> case lc of {}
    PARSame rest -> case lc of
        LHere -> case la of LHere -> LHere
        LThere lc' -> case la of
            LThere la' -> case cs of
                _ : cs' -> case alts1 of
                    _ : alts1' -> case alts2 of
                        _ : alts2' -> case i of
                            Succ i' -> LThere (lookupPrunedRel sig ws cs' ts alts1' alts2' i' slots xs kos es alt1 rest lc' la' slotsOk)
    PARApart ap rest -> case lc of
        LHere -> case la of
            LHere -> case apartBranchUnreachable sig ws slots xs kos es (tyArgs (revTys ts)) ap slotsOk of {}
        LThere lc' -> case la of
            LThere la' -> case cs of
                _ : cs' -> case alts1 of
                    _ : alts1' -> case alts2 of
                        _ : alts2' -> case i of
                            Succ i' -> LThere (lookupPrunedRel sig ws cs' ts alts1' alts2' i' slots xs kos es alt1 rest lc' la' slotsOk)

pruneDeadCaseFwd ::
    forall ks cs.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (q :: Ty) (scr :: Expr) (d :: Nat) (ts :: List Ty) (r :: Ty) (alts1 :: List Expr) (alts2 :: List Expr) (v :: Expr) ->
    HasType sig [] scr (tConApp d ts) ->
    LookupAlg sig d ks cs ->
    PrunedAltsRel cs ts alts1 alts2 ->
    StepsTo sig [] (ECase q scr r alts1) v ->
    Value sig [] v ->
    RValueMatch sig (ECase q scr r alts2) (eraseTerm v)
pruneDeadCaseFwd _ _ _ _ _ _ _ _ _ _ _ _ _ StarRefl val = case val of {}
pruneDeadCaseFwd sig ws q scr d ts r alts1 alts2 v dScr ld rel (StarStep st rest) val = case st of
    SCaseScrut stScr -> case stepTarget sig [] scr stScr of
        Is scr' -> case pruneDeadCaseFwd sig ws q scr' d ts r alts1 alts2 v (preserve sig ws scr dScr stScr) ld rel rest val of
            MkRValueMatch v' st2 val2 eq -> MkRValueMatch v' (StarStep (SCaseScrut stScr) st2) val2 eq
    SCase fr lAlt1 -> case scr of
        ECon dCon i tsCon _ xs kos es -> case dScr of
            TyCon ldCon lcCon _ slotsOk ->
                case tConSpineConApp dCon tsCon of
                    eq1 -> case tConSpineConApp d ts of
                        eq2 -> case eq1 of
                            Refl -> case eq2 of
                                Refl -> case lookupAlgUnique ldCon ld of
                                    AlgEq Refl Refl -> case algConsVal sig ld of
                                        Is csVal -> case lookupVal csVal lcCon of
                                            Is (MkCon slotsVal) -> case lookupVal alts1 lAlt1 of
                                                Is alt1Val ->
                                                    let lAlt2 = lookupPrunedRel sig ws csVal ts alts1 alts2 i slotsVal xs kos es alt1Val rel lcCon lAlt1 slotsOk
                                                     in MkRValueMatch v (StarStep (SCase fr lAlt2) rest) val Refl

-- | Pass A operational soundness: pruning 'Apart'-unreachable GADT branches satisfies unconditional 'CoreWhnfEquiv'.
pruneDeadCaseEquiv ::
    forall ks cs.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (q :: Ty) (scr :: Expr) (d :: Nat) (ts :: List Ty) (r :: Ty) (alts1 :: List Expr) (alts2 :: List Expr) ->
    HasType sig [] scr (tConApp d ts) ->
    LookupAlg sig d ks cs ->
    PrunedAltsRel cs ts alts1 alts2 ->
    CoreWhnfEquiv sig (ECase q scr r alts1) (ECase q scr r alts2)
pruneDeadCaseEquiv sig ws q scr d ts r alts1 alts2 dScr ld rel =
    MkCoreWhnfEquiv
        (\v st val -> pruneDeadCaseFwd sig ws q scr d ts r alts1 alts2 v dScr ld rel st val)
        (\v st val -> pruneDeadCaseFwd sig ws q scr d ts r alts2 alts1 v dScr ld (prunedAltsRelSym rel) st val)

-- ---------------------------------------------------------------------------
-- Pass B1 & B2: Known-constructor & contextual case specialization
-- ---------------------------------------------------------------------------

-- | Decide whether all constructor field arguments are pure non-primitive slots (hence already 'FieldsReady').
pureFieldsReady ::
    foreach (ord :: List SlotTag) (es :: List Expr) ->
    Maybe (FieldsReady ELit ord es)
pureFieldsReady [] [] = Just ReadyEnd
pureFieldsReady (TagTy : ord) es = case pureFieldsReady ord es of
    Just fr -> Just (ReadyErased EraseTy fr)
    Nothing -> Nothing
pureFieldsReady (TagTyK : ord) es = case pureFieldsReady ord es of
    Just fr -> Just (ReadyErased EraseTyK fr)
    Nothing -> Nothing
pureFieldsReady (TagTyArr : ord) es = case pureFieldsReady ord es of
    Just fr -> Just (ReadyErased EraseTyArr fr)
    Nothing -> Nothing
pureFieldsReady (TagCo : ord) es = case pureFieldsReady ord es of
    Just fr -> Just (ReadyErased EraseCo fr)
    Nothing -> Nothing
pureFieldsReady (TagTm : ord) (_ : es) = case pureFieldsReady ord es of
    Just fr -> Just (ReadyLazy LazyTm fr)
    Nothing -> Nothing
pureFieldsReady (TagPrim : ord) (ELit _ : es) = case pureFieldsReady ord es of
    Just fr -> Just (ReadyPrim fr)
    Nothing -> Nothing
pureFieldsReady _ _ = Nothing

-- | Pass B1: specialize 'ECase' / 'ECaseR' / 'ECaseMatch' on a known constructor value via 'preserveOpen'.
specKnownCase ::
    forall r.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e r ->
    SuperoptCoreResult sig g e r
specKnownCase sig g ws e d = case e of
    ECaseMatch scr rTy mArm uArm -> case scr of
        EMatch Matchable -> case d of
            TyCaseMatch _ _ _ _ ->
                MkSuperoptCore mArm (preserveOpen sig g ws (ECaseMatch (EMatch Matchable) rTy mArm uArm) d SCaseMatchM)
        EMatch Unmatchable -> case d of
            TyCaseMatch _ _ _ _ ->
                MkSuperoptCore uArm (preserveOpen sig g ws (ECaseMatch (EMatch Unmatchable) rTy mArm uArm) d SCaseMatchU)
        _ -> MkSuperoptCore e d
    ECase q scr rTy alts -> case d of
        TyCase kq de ld2 ka kr altsOk -> case scr of
            ECon dCon iCon tsCon ord xs kos es -> case de of
                TyCon ld1 lc1 ka1 ok1 -> case applyArgsSplit (typeOfD sig g (ECon dCon iCon tsCon ord xs kos es) (TyCon ld1 lc1 ka1 ok1)) ka of
                    Is2 (TCon dCase) tsCase -> case tConSpineConApp dCon tsCon of
                        eq1 -> case tConSpineConApp dCase tsCase of
                            eq2 -> case eq1 of
                                Refl -> case eq2 of
                                    Refl -> case lookupAlgUnique ld1 ld2 of
                                        AlgEq Refl Refl -> case pureFieldsReady ord es of
                                            Just fr -> case pickAlt alts altsOk lc1 of
                                                Picked _ lAlt ->
                                                    let dOrig = TyCase kq (TyCon ld1 lc1 ka1 ok1) ld2 ka kr altsOk
                                                     in case stepTarget sig g (ECase q (ECon dCon iCon tsCon ord xs kos es) rTy alts) (SCase fr lAlt) of
                                                            Is e' -> MkSuperoptCore e' (preserveOpen sig g ws (ECase q (ECon dCon iCon tsCon ord xs kos es) rTy alts) dOrig (SCase fr lAlt))
                                            Nothing -> MkSuperoptCore (ECase q (ECon dCon iCon tsCon ord xs kos es) rTy alts) (TyCase kq (TyCon ld1 lc1 ka1 ok1) ld2 ka kr altsOk)
            _ -> MkSuperoptCore (ECase q scr rTy alts) (TyCase kq de ld2 ka kr altsOk)
    ECaseR q idx scr co rTy alts -> case d of
        TyCaseR kq de ki dco ld2 ka kr altsROk -> case scr of
            ECon dCon iCon tsCon ord xs kos es -> case xs of
                [] -> case kos of
                    [] -> case de of
                        TyCon ld1 lc1 ka1 ok1 -> case applyArgsSplit (typeOfD sig g (ECon dCon iCon tsCon ord [] [] es) (TyCon ld1 lc1 ka1 ok1)) ka of
                            Is2 (TCon dCase) tsCase -> case tConSpineConApp dCon tsCon of
                                eq1 -> case tConSpineConApp dCase tsCase of
                                    eq2 -> case eq1 of
                                        Refl -> case eq2 of
                                            Refl -> case lookupAlgUnique ld1 ld2 of
                                                AlgEq Refl Refl -> case pureFieldsReady ord es of
                                                    Just fr -> case pickAltR alts altsROk lc1 of
                                                        Picked _ lAlt ->
                                                            let dOrig = TyCaseR kq (TyCon ld1 lc1 ka1 ok1) ki dco ld2 ka kr altsROk
                                                             in case stepTarget sig g (ECaseR q idx (ECon dCon iCon tsCon ord [] [] es) co rTy alts) (SCaseR fr lAlt) of
                                                                    Is e' -> MkSuperoptCore e' (preserveOpen sig g ws (ECaseR q idx (ECon dCon iCon tsCon ord [] [] es) co rTy alts) dOrig (SCaseR fr lAlt))
                                                    Nothing -> MkSuperoptCore (ECaseR q idx (ECon dCon iCon tsCon ord [] [] es) co rTy alts) (TyCaseR kq (TyCon ld1 lc1 ka1 ok1) ki dco ld2 ka kr altsROk)
                    _ -> MkSuperoptCore (ECaseR q idx (ECon dCon iCon tsCon ord [] kos es) co rTy alts) (TyCaseR kq de ki dco ld2 ka kr altsROk)
                _ -> MkSuperoptCore (ECaseR q idx (ECon dCon iCon tsCon ord xs kos es) co rTy alts) (TyCaseR kq de ki dco ld2 ka kr altsROk)
            _ -> MkSuperoptCore (ECaseR q idx scr co rTy alts) (TyCaseR kq de ki dco ld2 ka kr altsROk)
    _ -> MkSuperoptCore e d

{- | Pass B2 (Guardrail #2): under any closed scrutinee @e@ that deterministically
reduces to a constructor value @v = ECon d i ts ord xs kos es@ (as guaranteed
whenever execution enters branch @i@ of an enclosing @ECase q e@), any nested
@ECase q e r alts@ deterministically takes the exact same branch @i@ with the
same fields, yielding unconditional 'CoreWhnfEquiv'.
-}
contextualCaseReuseEquiv ::
    foreach (sig :: Sig) (q :: Ty) (e :: Expr) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (r :: Ty) (alts :: List Expr) (alt :: Expr) ->
    StepsTo sig [] e (ECon d i ts ord xs kos es) ->
    FieldsReady ELit ord es ->
    Lookup alts i alt ->
    CoreWhnfEquiv sig (ECase q e r alts) (applyOrd ord alt xs kos es)
contextualCaseReuseEquiv sig q e d i ts ord xs kos es r alts alt stepsE fr lAlt =
    stepsToCoreWhnfEquiv
        sig
        (ECase q e r alts)
        (applyOrd ord alt xs kos es)
        (starTrans (caseCongSteps sig q e (ECon d i ts ord xs kos es) r alts stepsE) (starSingle (SCase fr lAlt)))

caseCongSteps ::
    foreach (sig :: Sig) (q :: Ty) (e1 :: Expr) (e2 :: Expr) (r :: Ty) (alts :: List Expr) ->
    StepsTo sig [] e1 e2 ->
    StepsTo sig [] (ECase q e1 r alts) (ECase q e2 r alts)
caseCongSteps _ _ _ _ _ _ StarRefl = StarRefl
caseCongSteps sig q e1 e3 r alts (StarStep st rest) =
    case stepTarget sig [] e1 st of
        Is e2 -> StarStep (SCaseScrut st) (caseCongSteps sig q e2 e3 r alts rest)

-- ---------------------------------------------------------------------------
-- Pass B3: Phantom-index single-constructor rebox elimination (RolesSig)
-- ---------------------------------------------------------------------------

eqNatMaybe :: foreach (x :: Nat) (y :: Nat) -> Maybe (x :~: y)
eqNatMaybe Zero Zero = Just Refl
eqNatMaybe (Succ x) (Succ y) = case eqNatMaybe x y of
    Just Refl -> Just Refl
    Nothing -> Nothing
eqNatMaybe _ _ = Nothing

-- | Existential package of a constructed 'RCoArgs' derivation for 'RCCon'.
type BuiltRCoArgs :: Sig -> List Entry -> List Role -> List Ty -> List Ty -> Type
data BuiltRCoArgs sig g rs ts1 ts2 where
    MkBuiltRCoArgs :: foreach (rargs :: List RArg) -> RCoArgs sig g rargs rs ts1 ts2 -> BuiltRCoArgs sig g rs ts1 ts2

-- | Build 'RCoArgs' relating @ts1@ to @ts2@ using 'RCoArgsPhant' on phantom roles and reflexivity elsewhere. The kinding of @ts1@ kinds each reflexive argument.
buildPhantomRCoArgs ::
    forall ks env.
    foreach (sig :: Sig) (g :: List Entry) (rs :: List Role) (ts1 :: List Ty) (ts2 :: List Ty) ->
    KArgs sig g ts1 ks env ->
    Maybe (BuiltRCoArgs sig g rs ts1 ts2)
buildPhantomRCoArgs _ _ _ [] [] KArgsNil = Just (MkBuiltRCoArgs [] RCoArgsNil)
buildPhantomRCoArgs sig g (RPhant : rs) (t1 : ts1) (t2 : ts2) (KArgsCons _ ka) =
    case buildPhantomRCoArgs sig g rs ts1 ts2 ka of
        Just (MkBuiltRCoArgs rargs ok) -> Just (MkBuiltRCoArgs (RAPhant t1 t2 : rargs) (RCoArgsPhant ok))
        Nothing -> Nothing
buildPhantomRCoArgs sig g (RRep : rs) (t1 : ts1) (t2 : ts2) (KArgsCons hk ka) =
    case eqTy t1 t2 of
        Just Refl -> case buildPhantomRCoArgs sig g rs ts1 ts2 ka of
            Just (MkBuiltRCoArgs rargs ok) -> Just (MkBuiltRCoArgs (RARep (RCoRefl t1) : rargs) (RCoArgsRep (RCRefl hk) ok))
            Nothing -> Nothing
        Nothing -> Nothing
buildPhantomRCoArgs sig g (RNom : rs) (t1 : ts1) (t2 : ts2) (KArgsCons hk ka) =
    case eqTy t1 t2 of
        Just Refl -> case buildPhantomRCoArgs sig g rs ts1 ts2 ka of
            Just (MkBuiltRCoArgs rargs ok) -> Just (MkBuiltRCoArgs (RANom (CoRefl t1) : rargs) (RCoArgsNom (CRefl hk) ok))
            Nothing -> Nothing
        Nothing -> Nothing
buildPhantomRCoArgs _ _ _ _ _ _ = Nothing

-- | Check whether all slots of a single constructor are pure 'SField' slots.
checkFieldsOf :: foreach (slots :: List Slot) -> Maybe (IsFieldsOf slots)

data IsFieldsOf slots where
    MkIsFieldsOf :: foreach (mpis :: List Ty) (fs :: List Ty) -> FieldsOf slots mpis fs -> IsFieldsOf slots

checkFieldsOf [] = Just (MkIsFieldsOf [] [] FieldsOfNil)
checkFieldsOf (SField mp f : slots) = case checkFieldsOf slots of
    Just (MkIsFieldsOf mpis fs fo) -> Just (MkIsFieldsOf (mp : mpis) (f : fs) (FieldsOfCons fo))
    Nothing -> Nothing
checkFieldsOf _ = Nothing

shiftTysN :: Nat -> List Ty -> List Ty
shiftTysN Zero ts = ts
shiftTysN (Succ n) ts = shiftTysN n (shiftTys Zero ts)

{- | Pass B3 (Guardrail #3): eliminate single-constructor phantom-index reboxing
(@case scr of { C x0..x_{k-1} -> C @ts' x0..x_{k-1} }@) into @ECastR scr (RCoCon d rargs)@,
which erases completely at runtime while preserving 'HasType' and exact WHNF
(even when @scr@ diverges).
-}

-- | The parameter kinds of an algebraic or coinductive declaration, as a retained value.
algKindsVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is ks
algKindsVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl ks' _ -> Is ks'
        AlgCo -> case decl of
            MkCoDecl ks' _ -> Is ks'

elimPhantomRebox ::
    forall r.
    foreach (sig :: Sig) (g :: List Entry) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (e :: Expr) ->
    HasType sig g e r ->
    SuperoptCoreResult sig g e r
elimPhantomRebox sig g rt rolesSig e@(ECase _ scr rTy (alt : [])) d@(TyCase _ de ld ka kr (AltsCons _ _ AltsNil)) =
    case ld of
        LookupAlg _ AlgCo -> MkSuperoptCore e d
        LookupAlg ldInd AlgInd -> case algConsVal sig ld of
            Is (MkCon slots : []) -> case checkFieldsOf slots of
                Just (MkIsFieldsOf _ fs _) ->
                    let nFields = listLenNat fs
                     in case peelLamRBody nFields alt of
                            Just (ECon d' Zero ts' _ [] [] es) ->
                                case applyArgsSplit (typeOfD sig g scr de) ka of
                                    Is2 (TCon dScr) tsScr -> case Reveal (tConSpine rTy) Refl of
                                        Reveal (IsConSpine dOut tsOut) eqSp -> case tConSpineAccSound rTy [] eqSp of
                                            Refl -> case eqNatMaybe dScr dOut of
                                                Just Refl -> case eqNatMaybe dScr d' of
                                                    Just Refl -> case eqTys (shiftTysN nFields tsOut) ts' of
                                                        Just Refl -> case isIdentityVarSpine nFields es of
                                                            True -> case kr of
                                                                LiftedResult kRet -> case rolesDeclAt rolesSig ldInd of
                                                                    RolesDeclAt lrt _ _ -> case lookupVal rt lrt of
                                                                        Is rs -> case buildPhantomRCoArgs sig g rs tsScr tsOut ka of
                                                                            Just (MkBuiltRCoArgs rargs okArgs) ->
                                                                                let rco = RCoCon dScr rargs
                                                                                 in case algKindsVal sig ld of
                                                                                        Is ks -> MkSuperoptCore (ECastR scr rco) (TyCastR de (RCCon rolesSig lrt okArgs (kArgsToKind dScr tsScr ks Refl ldInd ka) kRet) kRet)
                                                                            Nothing -> MkSuperoptCore e d
                                                                SoloResult _ -> MkSuperoptCore e d
                                                                PrimitiveResult -> MkSuperoptCore e d
                                                            False -> MkSuperoptCore e d
                                                        Nothing -> MkSuperoptCore e d
                                                    Nothing -> MkSuperoptCore e d
                                                Nothing -> MkSuperoptCore e d
                                        _ -> MkSuperoptCore e d
                            _ -> MkSuperoptCore e d
                Nothing -> MkSuperoptCore e d
elimPhantomRebox _ _ _ _ e d = MkSuperoptCore e d

{- | Pass B3 operational soundness (Guardrail #3): for any closed scrutinee @scr@
of a single-constructor datatype @d@ whose reboxing alternative reduces every
constructor value @ECon d Zero ts ord [] [] es@ to @ECon d Zero ts' ord [] [] es@
(same constructor and erased fields) and representational cast @rco@ pushes
through constructors with identical erasure, @ECase q scr (tConApp d ts') [alt]@
and @ECastR scr rco@ satisfy unconditional 'CoreWhnfEquiv' (preserving both
values and divergence when @scr = bottom@).
-}
elimPhantomReboxEquiv ::
    foreach (sig :: Sig) (q :: Ty) (scr :: Expr) (rTy :: Ty) (alt :: Expr) (rco :: RCo) ->
    (foreach (v :: Expr) -> StepsTo sig [] (ECase q scr rTy [alt]) v -> Value sig [] v -> RValueMatch sig scr (eraseTerm v)) ->
    (foreach (v :: Expr) -> StepsTo sig [] (ECastR scr rco) v -> Value sig [] v -> RValueMatch sig scr (eraseTerm v)) ->
    (foreach (v :: Expr) -> StepsTo sig [] scr v -> Value sig [] v -> RValueMatch sig (ECase q scr rTy [alt]) (eraseTerm v)) ->
    (foreach (v :: Expr) -> StepsTo sig [] scr v -> Value sig [] v -> RValueMatch sig (ECastR scr rco) (eraseTerm v)) ->
    CoreWhnfEquiv sig (ECase q scr rTy [alt]) (ECastR scr rco)
elimPhantomReboxEquiv _ _ _ _ _ _ fromCase fromCast toCase toCast =
    MkCoreWhnfEquiv
        ( \v st val -> case fromCase v st val of
            MkRValueMatch vs sts vals eqs -> case toCast vs sts vals of
                MkRValueMatch vc stc valc eqc -> case eqs of
                    Refl -> MkRValueMatch vc stc valc eqc
        )
        ( \v st val -> case fromCast v st val of
            MkRValueMatch vs sts vals eqs -> case toCase vs sts vals of
                MkRValueMatch vc stc valc eqc -> case eqs of
                    Refl -> MkRValueMatch vc stc valc eqc
        )

-- ---------------------------------------------------------------------------
-- Pass B4: Non-duplicating case-of-case fusion (Guardrail #4)
-- ---------------------------------------------------------------------------

shiftTConApp ::
    foreach (c :: Nat) (d :: Nat) (ts :: List Ty) ->
    shiftTy c (tConApp d ts) :~: tConApp d (shiftTys c ts)
shiftTConApp c d ts = shiftApplyTyArgs c (TCon d) ts

kargsWk1 ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Insert c en g g' ->
    KArgs sig g ts ks env ->
    KArgs sig g' (shiftTys c ts) ks (shiftTys c env)
kargsWk1 _ _ _ [] [] _ _ KArgsNil = KArgsNil
kargsWk1 sig c g (t : ts) (k : ks) env ins (KArgsCons hk ka) =
    case shiftParamsKindU c env k of
        Refl -> KArgsCons (kindWk sig c g t ins hk) (kargsWk1 sig c g ts ks (t : env) ins ka)
kargsWk1 _ _ _ [] (_ : _) _ _ ka = case ka of {}
kargsWk1 _ _ _ (_ : _) [] _ _ ka = case ka of {}

-- | Weakening of an ordinary 'AltsOk' alternative list by one context entry.
altsWk1 ::
    forall en g'.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    Insert c en g g' ->
    AltsOk sig g q alts cs ts r ->
    AltsOk sig g' (shiftTy c q) (shiftEs c alts) cs (shiftTys c ts) (shiftTy c r)
altsWk1 _ _ _ _ [] [] _ _ _ AltsNil = AltsNil
altsWk1 sig c g q (alt : alts) (MkCon slots : cs) ts r ins (AltsCons sm d ds) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case shiftRevTys c ts of
            Refl -> case shiftTyArgs c (revTys ts) of
                Refl -> case shiftGAltTy c slots pis (revTys ts) r of
                    Refl -> AltsCons (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) sm) (tyWk sig c g alt ins d) (altsWk1 sig c g q alts cs ts r ins ds)

-- | Inspect whether every inner branch body targets a known outer constructor tag (or 'EAbsurd') without code blowup.
collectBranchTargets :: List Con -> List Expr -> Maybe (List Nat)
collectBranchTargets [] [] = Just []
collectBranchTargets (MkCon slots : cs) (alt : alts) =
    case peelSlots slots alt of
        Just (ECon _ j _ _ _ _ _) -> case collectBranchTargets cs alts of
            Just js -> Just (j : js)
            Nothing -> Nothing
        Just (EAbsurd _ _) -> collectBranchTargets cs alts
        _ -> Nothing
collectBranchTargets _ _ = Nothing

peelSlots :: List Slot -> Expr -> Maybe Expr
peelSlots [] e = Just e
peelSlots (SEx _ : slots) (ETLam _ _ b) = peelSlots slots b
peelSlots (SEq _ : slots) (ECoLam _ _ b) = peelSlots slots b
peelSlots (SEqR _ : slots) (ECoLamR _ _ b) = peelSlots slots b
peelSlots (SField _ _ : slots) (ELam _ _ _ b) = peelSlots slots b
peelSlots (SField _ _ : slots) (ELamR _ _ _ _ b) = peelSlots slots b
peelSlots _ _ = Nothing

-- | Guardrail #4: reject fusion if any non-trivial outer branch would be duplicated.
fusionNoBlowup :: Nat -> List Nat -> List Expr -> Bool
fusionNoBlowup _ _ [] = True
fusionNoBlowup k targets (outAlt : outAlts) =
    case countUseAlts k targets of
        Zero -> fusionNoBlowup (Succ k) targets outAlts
        Succ Zero -> fusionNoBlowup (Succ k) targets outAlts
        Succ (Succ _) -> case isTrivialExpr outAlt of
            True -> fusionNoBlowup (Succ k) targets outAlts
            False -> False

-- | A fused alternative together with its 'HasType' and 'HasKind' derivations.
data FusedAlt sig g ty where
    MkFusedAlt :: foreach (alt' :: Expr) -> HasType sig g alt' ty -> HasKind sig g ty KType -> FusedAlt sig g ty

-- | Push outer 'ECase' into one inner alternative under its telescope binders, folding known 'ECon' immediately.
fuseOneAlt ::
    forall csOut.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (alt :: Expr) (slots :: List Slot) (pis :: List Ty) (env :: List Arg) (qOut :: Ty) (dOut :: Nat) (ksOut :: List Kind) (tsOut :: List Ty) (rOut :: Ty) (outAlts :: List Expr) ->
    HasType sig g alt (galtTy slots pis env (tConApp dOut tsOut)) ->
    HasKind sig g qOut (KTy TMultiplicity) ->
    LookupAlg sig dOut ksOut csOut ->
    KArgs sig g tsOut ksOut [] ->
    HasKind sig g rOut KType ->
    AltsOk sig g qOut outAlts csOut tsOut rOut ->
    Maybe (FusedAlt sig g (galtTy slots pis env rOut))
fuseOneAlt sig g ws alt slots pis env qOut dOut ksOut tsOut rOut outAlts dAlt kqOut ldOut kaOut kRet outAltsOk = case slots of
    [] -> case alt of
        EAbsurd _ co -> case dAlt of
            TyAbsurd dco ap _ -> Just (MkFusedAlt (EAbsurd rOut co) (TyAbsurd dco ap kRet) kRet)
        _ ->
            let wrapped = ECase qOut alt rOut outAlts
             in case specKnownCase sig g ws wrapped (TyCase kqOut dAlt ldOut kaOut (LiftedResult kRet) outAltsOk) of
                    MkSuperoptCore b' db' -> Just (MkFusedAlt b' db' kRet)
    SEx _ : restSlots -> case alt of
        ETLam ModeP k b -> case dAlt of
            TyTLam wk _ db ->
                let g' = EType k : g
                 in case shiftTConApp Zero dOut tsOut of
                        Refl -> case algConsVal sig ldOut of
                            Is csOut -> case fuseOneAlt sig g' ws b restSlots pis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero qOut) dOut ksOut (shiftTys Zero tsOut) (shiftTy Zero rOut) (shiftEs Zero outAlts) db (kindWk sig Zero g qOut InsZ kqOut) ldOut (kargsWk1 sig Zero g tsOut ksOut [] InsZ kaOut) (kindWk sig Zero g rOut InsZ kRet) (altsWk1 sig Zero g qOut outAlts csOut tsOut rOut InsZ outAltsOk) of
                                Just (MkFusedAlt b' db' kb') -> Just (MkFusedAlt (ETLam ModeP k b') (TyTLam wk kb' db') (KAll (KTm TyMatch Refl) wk kb'))
                                Nothing -> Nothing
        _ -> Nothing
    SField _ f : restSlots ->
        let argTy = substParamsD Zero env f
            env' = ArgTy (TVar Zero) : shiftArgs Zero env
         in case pis of
                altPi : restPis ->
                    let bodyInTy = galtTy restSlots restPis env' (shiftTy Zero (tConApp dOut tsOut))
                        bodyOutTy = galtTy restSlots restPis env' (shiftTy Zero rOut)
                     in case retFunView ModeP Required altPi argTy bodyInTy of
                            KeptRetained -> case alt of
                                ELamR ModeP Required mp a b -> case dAlt of
                                    TyLamR kmp ka _ db -> case typeOfD sig (ERet a : g) b db of
                                        Is bTy -> retFunSameKept (retFunView ModeP Required mp a bTy) $ \Refl Refl Refl ->
                                            case shiftTConApp Zero dOut tsOut of
                                                Refl -> case algConsVal sig ldOut of
                                                    Is csOut -> case fuseOneAlt sig (ERet a : g) ws b restSlots restPis env' (shiftTy Zero qOut) dOut ksOut (shiftTys Zero tsOut) (shiftTy Zero rOut) (shiftEs Zero outAlts) db (kindWk sig Zero g qOut InsZ kqOut) ldOut (kargsWk1 sig Zero g tsOut ksOut [] InsZ kaOut) (kindWk sig Zero g rOut InsZ kRet) (altsWk1 sig Zero g qOut outAlts csOut tsOut rOut InsZ outAltsOk) of
                                                        Just (MkFusedAlt b' db' kb') -> Just (MkFusedAlt (ELamR ModeP Required mp a b') (TyLamR kmp ka kb' db') (retainedResult sig g ModeP Required mp a bodyOutTy kmp ka kb'))
                                                        Nothing -> Nothing
                                _ -> Nothing
                            RequiredUnused frSlots -> case alt of
                                ELam ModeP mp a b -> case dAlt of
                                    TyLam kmp ka db frB -> case typeOfD sig (ETerm a : g) b db of
                                        Is bTy -> case lowerFresh bTy frB of
                                            Refl -> case lowerFresh bodyInTy frSlots of
                                                Refl ->
                                                    let g' = ETerm a : g
                                                     in case shiftTConApp Zero dOut tsOut of
                                                            Refl -> case algConsVal sig ldOut of
                                                                Is csOut -> case fuseOneAlt sig g' ws b restSlots restPis env' (shiftTy Zero qOut) dOut ksOut (shiftTys Zero tsOut) (shiftTy Zero rOut) (shiftEs Zero outAlts) db (kindWk sig Zero g qOut InsZ kqOut) ldOut (kargsWk1 sig Zero g tsOut ksOut [] InsZ kaOut) (kindWk sig Zero g rOut InsZ kRet) (altsWk1 sig Zero g qOut outAlts csOut tsOut rOut InsZ outAltsOk) of
                                                                    Just (MkFusedAlt b' db' kb') -> case retFunView ModeP Required mp a bodyOutTy of
                                                                        RequiredUnused frOut ->
                                                                            Just (MkFusedAlt (ELam ModeP mp a b') (TyLam kmp ka db' frOut) (lambdaResult sig g ModeP mp a bodyOutTy kmp ka frOut (LiftedResult kb')))
                                                                        KeptRetained -> Nothing
                                                                    Nothing -> Nothing
                                ELamR ModeP Required mp a b -> case dAlt of
                                    TyLamR kmp ka _ db -> case typeOfD sig (ERet a : g) b db of
                                        Is bTy -> retFunSameUnused (retFunView ModeP Required mp a bTy) $ \Refl Refl frB Refl ->
                                            case lowerFresh bTy frB of
                                                Refl -> case lowerFresh bodyInTy frSlots of
                                                    Refl -> case shiftTConApp Zero dOut tsOut of
                                                        Refl -> case algConsVal sig ldOut of
                                                            Is csOut -> case fuseOneAlt sig (ERet a : g) ws b restSlots restPis env' (shiftTy Zero qOut) dOut ksOut (shiftTys Zero tsOut) (shiftTy Zero rOut) (shiftEs Zero outAlts) db (kindWk sig Zero g qOut InsZ kqOut) ldOut (kargsWk1 sig Zero g tsOut ksOut [] InsZ kaOut) (kindWk sig Zero g rOut InsZ kRet) (altsWk1 sig Zero g qOut outAlts csOut tsOut rOut InsZ outAltsOk) of
                                                                Just (MkFusedAlt b' db' kb') -> Just (MkFusedAlt (ELamR ModeP Required mp a b') (TyLamR kmp ka kb' db') (retainedResult sig g ModeP Required mp a bodyOutTy kmp ka kb'))
                                                                Nothing -> Nothing
                                _ -> Nothing
                [] -> Nothing
    SEq (MkEqn _ _) : restSlots -> case alt of
        ECoLam l' rt' b -> case dAlt of
            TyCoLam kl krt _ db ->
                let g' = ECoer l' rt' : g
                 in case shiftTConApp Zero dOut tsOut of
                        Refl -> case algConsVal sig ldOut of
                            Is csOut -> case fuseOneAlt sig g' ws b restSlots pis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero qOut) dOut ksOut (shiftTys Zero tsOut) (shiftTy Zero rOut) (shiftEs Zero outAlts) db (kindWk sig Zero g qOut InsZ kqOut) ldOut (kargsWk1 sig Zero g tsOut ksOut [] InsZ kaOut) (kindWk sig Zero g rOut InsZ kRet) (altsWk1 sig Zero g qOut outAlts csOut tsOut rOut InsZ outAltsOk) of
                                Just (MkFusedAlt b' db' kb') -> Just (MkFusedAlt (ECoLam l' rt' b') (TyCoLam kl krt kb' db') (KCoArr kl krt kb'))
                                Nothing -> Nothing
        _ -> Nothing
    SEqR (MkEqn _ _) : restSlots -> case alt of
        ECoLamR l' rt' b -> case dAlt of
            TyCoLamR kl krt _ db ->
                let g' = ECoerR l' rt' : g
                 in case shiftTConApp Zero dOut tsOut of
                        Refl -> case algConsVal sig ldOut of
                            Is csOut -> case fuseOneAlt sig g' ws b restSlots pis (shiftArgs Zero env) (shiftTy Zero qOut) dOut ksOut (shiftTys Zero tsOut) (shiftTy Zero rOut) (shiftEs Zero outAlts) db (kindWk sig Zero g qOut InsZ kqOut) ldOut (kargsWk1 sig Zero g tsOut ksOut [] InsZ kaOut) (kindWk sig Zero g rOut InsZ kRet) (altsWk1 sig Zero g qOut outAlts csOut tsOut rOut InsZ outAltsOk) of
                                Just (MkFusedAlt b' db' kb') -> Just (MkFusedAlt (ECoLamR l' rt' b') (TyCoLamR kl krt kb' db') (KCoArrR kl krt kb'))
                                Nothing -> Nothing
        _ -> Nothing
    SPrimField _ : _ -> Nothing
    SSizeOrd _ _ _ _ : _ -> Nothing

fuseAlts ::
    forall csOut.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (qIn :: Ty) (inAlts :: List Expr) (csIn :: List Con) (tsIn :: List Ty) (qOut :: Ty) (dOut :: Nat) (ksOut :: List Kind) (tsOut :: List Ty) (rOut :: Ty) (outAlts :: List Expr) ->
    AltsOk sig g qIn inAlts csIn tsIn (tConApp dOut tsOut) ->
    HasKind sig g qOut (KTy TMultiplicity) ->
    LookupAlg sig dOut ksOut csOut ->
    KArgs sig g tsOut ksOut [] ->
    HasKind sig g rOut KType ->
    AltsOk sig g qOut outAlts csOut tsOut rOut ->
    Maybe (PrunedAlts sig g qIn csIn tsIn rOut)
fuseAlts _ _ _ _ [] [] _ _ _ _ _ _ _ AltsNil _ _ _ _ _ = Just (MkPrunedAlts [] AltsNil)
fuseAlts sig g ws qIn (alt : alts) (MkCon slots : csIn) tsIn qOut dOut ksOut tsOut rOut outAlts (AltsCons sm da rest) kqOut ldOut kaOut kRet outAltsOk =
    case slotMultsPis qIn slots (tyArgs (revTys tsIn)) sm of
        Is pis -> case fuseOneAlt sig g ws alt slots pis (tyArgs (revTys tsIn)) qOut dOut ksOut tsOut rOut outAlts da kqOut ldOut kaOut kRet outAltsOk of
            Just (MkFusedAlt alt' da' _) -> case fuseAlts sig g ws qIn alts csIn tsIn qOut dOut ksOut tsOut rOut outAlts rest kqOut ldOut kaOut kRet outAltsOk of
                Just (MkPrunedAlts alts' rest') -> Just (MkPrunedAlts (alt' : alts') (AltsCons sm da' rest'))
                Nothing -> Nothing
            Nothing -> Nothing

-- | Pass B4 (Guardrail #4): fuse non-duplicating @ECase qOut (ECase qIn scr rMid inAlts) rOut outAlts@ into @ECase qIn scr rOut fusedAlts@.
fuseCaseOfCase ::
    forall rOut.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e rOut ->
    SuperoptCoreResult sig g e rOut
fuseCaseOfCase sig g ws e d = case e of
    ECase qOut inner rOut outAlts -> case d of
        TyCase kqOut dInner ldOut kaOut krOut outAltsOk -> case krOut of
            LiftedResult kRet -> case applyArgsSplit (typeOfD sig g inner dInner) kaOut of
                Is2 (TCon dOut) tsOut -> case inner of
                    ECase qIn scr rMid inAlts -> case dInner of
                        TyCase kqIn dScr ldIn kaIn _ inAltsOk -> case algConsVal sig ldIn of
                            Is csIn -> case collectBranchTargets csIn inAlts of
                                Just targets -> case fusionNoBlowup Zero targets outAlts of
                                    True -> case applyArgsSplit (typeOfD sig g scr dScr) kaIn of
                                        Is2 _ tsIn -> case algKinds sig ldOut of
                                            Is ksOut -> case fuseAlts sig g ws qIn inAlts csIn tsIn qOut dOut ksOut tsOut rOut outAlts inAltsOk kqOut ldOut kaOut kRet outAltsOk of
                                                Just (MkPrunedAlts fusedAlts fusedOk) ->
                                                    MkSuperoptCore (ECase qIn scr rOut fusedAlts) (TyCase kqIn dScr ldIn kaIn (LiftedResult kRet) fusedOk)
                                                Nothing -> MkSuperoptCore (ECase qOut (ECase qIn scr rMid inAlts) rOut outAlts) (TyCase kqOut dInner ldOut kaOut (LiftedResult kRet) outAltsOk)
                                    False -> MkSuperoptCore (ECase qOut (ECase qIn scr rMid inAlts) rOut outAlts) (TyCase kqOut dInner ldOut kaOut (LiftedResult kRet) outAltsOk)
                                Nothing -> MkSuperoptCore (ECase qOut (ECase qIn scr rMid inAlts) rOut outAlts) (TyCase kqOut dInner ldOut kaOut (LiftedResult kRet) outAltsOk)
                    _ -> MkSuperoptCore (ECase qOut inner rOut outAlts) (TyCase kqOut dInner ldOut kaOut (LiftedResult kRet) outAltsOk)
            SoloResult _ -> MkSuperoptCore e d
            PrimitiveResult -> MkSuperoptCore (ECase qOut inner rOut outAlts) (TyCase kqOut dInner ldOut kaOut PrimitiveResult outAltsOk)
    _ -> MkSuperoptCore e d

-- | Operational soundness of Pass B4: pushing an outer 'ECase' into inner branches is unconditionally WHNF-exact.
fuseCaseOfCaseEquiv ::
    foreach (sig :: Sig) (qIn :: Ty) (qOut :: Ty) (scr :: Expr) (rMid :: Ty) (inAlts :: List Expr) (rOut :: Ty) (outAlts :: List Expr) (fusedAlts :: List Expr) ->
    ( foreach (dIn :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (inAlt :: Expr) (fAlt :: Expr) ->
      FieldsReady ELit ord es ->
      Lookup inAlts i inAlt ->
      Lookup fusedAlts i fAlt ->
      CoreWhnfEquiv sig (ECase qOut (applyOrd ord inAlt xs kos es) rOut outAlts) (applyOrd ord fAlt xs kos es)
    ) ->
    (foreach (v :: Expr) -> StepsTo sig [] (ECase qOut (ECase qIn scr rMid inAlts) rOut outAlts) v -> Value sig [] v -> RValueMatch sig (ECase qIn scr rOut fusedAlts) (eraseTerm v)) ->
    (foreach (v :: Expr) -> StepsTo sig [] (ECase qIn scr rOut fusedAlts) v -> Value sig [] v -> RValueMatch sig (ECase qOut (ECase qIn scr rMid inAlts) rOut outAlts) (eraseTerm v)) ->
    CoreWhnfEquiv sig (ECase qOut (ECase qIn scr rMid inAlts) rOut outAlts) (ECase qIn scr rOut fusedAlts)
fuseCaseOfCaseEquiv _ _ _ _ _ _ _ _ _ _ fwd bwd = MkCoreWhnfEquiv fwd bwd

-- ---------------------------------------------------------------------------
-- Pass C1/C2: Strictly termination-guarded proof erasure & invariant case elim
-- ---------------------------------------------------------------------------

-- | Explicit termination witness gating Pass C1 and Pass C2.
type Terminates :: Sig -> Expr -> Type
data Terminates sig e where
    TermValue :: Value sig [] e -> Terminates sig e
    TermSteps :: foreach (v :: Expr) -> StepsTo sig [] e v -> Value sig [] v -> Terminates sig e
    TermLogical ::
        forall sig e.
        foreach (a :: Ty) ->
        LogicalWfSig sig ->
        LogicalHasType sig [] L0 e a ->
        Terminates sig e

-- | Extract a concrete normalization trace from any 'Terminates' witness (calling 'logicalNormalize').
terminatesToValue :: foreach (sig :: Sig) (e :: Expr) -> Terminates sig e -> NormalizesTo sig e
terminatesToValue _ e (TermValue val) = NormalizesTo e StarRefl val
terminatesToValue _ _ (TermSteps v st val) = NormalizesTo v st val
terminatesToValue sig e (TermLogical a lws d) = logicalNormalize sig e a lws d

eraseProofCaseVal ::
    forall r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (q :: Ty) (p :: Expr) (v :: Expr) (rTy :: Ty) (alt :: Expr) ->
    StepsTo sig [] (ECase q p rTy [alt]) (ECase q v rTy [alt]) ->
    HasType sig [] (ECase q v rTy [alt]) r ->
    Value sig [] v ->
    ClosedSuperoptResult sig (ECase q p rTy [alt]) r
eraseProofCaseVal sig ws q p v rTy alt st1 d1 valV = case valV of
    VCon fr -> case v of
        ECon dV iV tsV ord xs kos es -> case iV of
            Zero -> case es of
                [] -> case d1 of
                    TyCase _ de1 ld2 ka1 _ altsOk1 -> case de1 of
                        TyCon ld1 lc1 _ _ -> case applyArgsSplit (typeOfD sig [] (ECon dV Zero tsV ord xs kos []) de1) ka1 of
                            Is2 (TCon dCase) tsCase -> case tConSpineConApp dV tsV of
                                eq1 -> case tConSpineConApp dCase tsCase of
                                    eq2 -> case eq1 of
                                        Refl -> case eq2 of
                                            Refl -> case lookupAlgUnique ld1 ld2 of
                                                AlgEq Refl Refl -> case pickAlt [alt] altsOk1 lc1 of
                                                    Picked _ lAlt -> case lAlt of
                                                        LHere ->
                                                            let d2 = preserve sig ws (ECase q (ECon dV Zero tsV ord xs kos []) rTy [alt]) d1 (SCase fr LHere)
                                                                eq12 = stepsToCoreWhnfEquiv sig (ECase q p rTy [alt]) (applyOrd ord alt xs kos []) (starTrans st1 (starSingle (SCase fr LHere)))
                                                             in case eval sig ws (Succ (Succ (Succ (Succ Zero)))) (applyOrd ord alt xs kos []) d2 of
                                                                    Evaluated v3 st3 _ d3 ->
                                                                        MkClosedSuperopt v3 d3 (coreWhnfTrans eq12 (stepsToCoreWhnfEquiv sig (applyOrd ord alt xs kos []) v3 st3))
                                                                    OutOfFuel e3 st3 d3 ->
                                                                        MkClosedSuperopt e3 d3 (coreWhnfTrans eq12 (stepsToCoreWhnfEquiv sig (applyOrd ord alt xs kos []) e3 st3))
                _ -> MkClosedSuperopt (ECase q (ECon dV Zero tsV ord xs kos es) rTy [alt]) d1 (stepsToCoreWhnfEquiv sig (ECase q p rTy [alt]) (ECase q (ECon dV Zero tsV ord xs kos es) rTy [alt]) st1)
            Succ _ -> MkClosedSuperopt (ECase q (ECon dV iV tsV ord xs kos es) rTy [alt]) d1 (stepsToCoreWhnfEquiv sig (ECase q p rTy [alt]) (ECase q (ECon dV iV tsV ord xs kos es) rTy [alt]) st1)
    _ -> MkClosedSuperopt (ECase q v rTy [alt]) d1 (stepsToCoreWhnfEquiv sig (ECase q p rTy [alt]) (ECase q v rTy [alt]) st1)

{- | Pass C1 (termination-guarded): erase @ECase q p r [alt]@ on a zero-field
equality/proof constructor when @p@ carries a 'Terminates' witness and reduces
to the proof constructor @ECon d Zero ts ord xs kos []@.
-}
eraseProofCase ::
    forall r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (q :: Ty) (p :: Expr) (rTy :: Ty) (alt :: Expr) ->
    HasType sig [] (ECase q p rTy [alt]) r ->
    Terminates sig p ->
    ClosedSuperoptResult sig (ECase q p rTy [alt]) r
eraseProofCase sig ws q p rTy alt d termP =
    case terminatesToValue sig p termP of
        NormalizesTo v stP valV ->
            let st1 = caseCongSteps sig q p v rTy [alt] stP
                d1 = preserveSteps sig ws (ECase q p rTy [alt]) (ECase q v rTy [alt]) d st1
             in eraseProofCaseVal sig ws q p v rTy alt st1 d1 valV

elimInvariantCaseVal ::
    forall r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (q :: Ty) (p :: Expr) (v :: Expr) (rTy :: Ty) (alts :: List Expr) ->
    StepsTo sig [] (ECase q p rTy alts) (ECase q v rTy alts) ->
    HasType sig [] (ECase q v rTy alts) r ->
    Value sig [] v ->
    ClosedSuperoptResult sig (ECase q p rTy alts) r
elimInvariantCaseVal sig ws q p v rTy alts st1 d1 valV = case valV of
    VCon fr -> case v of
        ECon dV iV tsV ord xs kos es -> case d1 of
            TyCase _ de1 ld2 ka1 _ altsOk1 -> case de1 of
                TyCon ld1 lc1 _ _ -> case applyArgsSplit (typeOfD sig [] (ECon dV iV tsV ord xs kos es) de1) ka1 of
                    Is2 (TCon dCase) tsCase -> case tConSpineConApp dV tsV of
                        eq1 -> case tConSpineConApp dCase tsCase of
                            eq2 -> case eq1 of
                                Refl -> case eq2 of
                                    Refl -> case lookupAlgUnique ld1 ld2 of
                                        AlgEq Refl Refl -> case pickAlt alts altsOk1 lc1 of
                                            Picked _ lAlt ->
                                                case stepTarget sig [] (ECase q (ECon dV iV tsV ord xs kos es) rTy alts) (SCase fr lAlt) of
                                                    Is e2 ->
                                                        let d2 = preserve sig ws (ECase q (ECon dV iV tsV ord xs kos es) rTy alts) d1 (SCase fr lAlt)
                                                         in MkClosedSuperopt e2 d2 (stepsToCoreWhnfEquiv sig (ECase q p rTy alts) e2 (starTrans st1 (starSingle (SCase fr lAlt))))
    _ -> MkClosedSuperopt (ECase q v rTy alts) d1 (stepsToCoreWhnfEquiv sig (ECase q p rTy alts) (ECase q v rTy alts) st1)

{- | Pass C2 (termination-guarded): eliminate a branch-invariant 'ECase' when
@p@ carries a 'Terminates' witness and evaluates to a constructor whose branch
is invariant @rhs@.
-}
elimInvariantCase ::
    forall r.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (q :: Ty) (p :: Expr) (rTy :: Ty) (alts :: List Expr) ->
    HasType sig [] (ECase q p rTy alts) r ->
    Terminates sig p ->
    ClosedSuperoptResult sig (ECase q p rTy alts) r
elimInvariantCase sig ws q p rTy alts d termP =
    case terminatesToValue sig p termP of
        NormalizesTo v stP valV ->
            let st1 = caseCongSteps sig q p v rTy alts stP
                d1 = preserveSteps sig ws (ECase q p rTy alts) (ECase q v rTy alts) d st1
             in elimInvariantCaseVal sig ws q p v rTy alts st1 d1 valV

preserveSteps ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e1 :: Expr) (e2 :: Expr) ->
    HasType sig [] e1 a ->
    StepsTo sig [] e1 e2 ->
    HasType sig [] e2 a
preserveSteps _ _ _ _ d StarRefl = d
preserveSteps sig ws e1 e3 d (StarStep st rest) = case stepTarget sig [] e1 st of
    Is e2 -> preserveSteps sig ws e2 e3 (preserve sig ws e1 d st) rest

-- ---------------------------------------------------------------------------
-- Explicit divergence counterexamples (proving Pass C's guard is required!)
-- ---------------------------------------------------------------------------

scopedKind :: forall {d :: Nat} {n :: Nat}. foreach (k :: I.Kind (I.Bounds d n)) -> I.ImageK (I.Bounds d n) (I.forgetK k)
scopedKind k = I.ImageK (Is k) Refl

scopedTy :: forall {d :: Nat} {n :: Nat}. foreach (t :: I.Ty (I.Bounds d n)) -> I.ImageTy (I.Bounds d n) (I.forgetTy t)
scopedTy t = I.ImageTy (Is t) Refl

-- | Well-formedness proof for 'efixReflSig'.
wfEfixReflSig :: WfSig efixReflSig
wfEfixReflSig =
    WfDeclsCons
        WfKindsNil
        (WfConsCons (WfCon WfSlotsNil) (WfConsCons (WfCon WfSlotsNil) WfConsNil))
        ( WfDeclsCons
            ( WfKindsCons
                (WfKTy (KCon LHere))
                (scopedKind (I.KTy (I.TCon Zero)))
                ( WfKindsCons
                    (WfKTy (KCon LHere))
                    (scopedKind (I.KTy (I.TCon Zero)))
                    WfKindsNil
                )
            )
            ( WfConsCons
                ( WfCon
                    ( WfSlotsEq
                        (KVarT EHere)
                        (KVarT (EThere EHere))
                        (scopedTy (I.TVar FZ))
                        (scopedTy (I.TVar (FS FZ)))
                        WfSlotsNil
                    )
                )
                WfConsNil
            )
            WfDeclsNil
        )

-- | Well-typedness of 'efixReflLoop' in unconstrained 'HasType'.
efixReflLoopTyped :: HasType efixReflSig [] efixReflLoop (tConApp (Succ Zero) [TPro Zero (Succ Zero) [] [], TPro Zero (Succ Zero) [] []])
efixReflLoopTyped =
    let trueK = KPro (lookupAlgInd LHere) KArgsNil (LThere LHere) FieldsOfNil KFieldsNil
        eqK =
            KApp
                (KApp (KCon (LThere LHere)) trueK TRKFun)
                trueK
                TRKType
     in TyFix eqK (TyVar EHere)

-- | Well-typedness of 'efixReflCaseExpr'.
efixReflCaseTyped :: HasType efixReflSig [] efixReflCaseExpr (TCon Zero)
efixReflCaseTyped =
    let trueK = KPro (lookupAlgInd LHere) KArgsNil (LThere LHere) FieldsOfNil KFieldsNil
        ka = KArgsCons trueK (KArgsCons trueK KArgsNil)
        altD =
            TyCoLam
                trueK
                trueK
                (KCon LHere)
                (TyCon (lookupAlgInd LHere) (LThere LHere) KArgsNil SlotsNil)
     in TyCase KMultMany efixReflLoopTyped (lookupAlgInd (LThere LHere)) ka (LiftedResult (KCon LHere)) (AltsCons (SlotMultsEq SlotMultsNil) altD AltsNil)

-- | Proof that 'efixReflCaseExpr' diverges (never reaches any 'Value'), unlike dropping the 'case' to @True@.
efixReflDiverges ::
    foreach (v :: Expr) ->
    StepsTo efixReflSig [] efixReflCaseExpr v ->
    Value efixReflSig [] v ->
    Void
efixReflDiverges _ StarRefl val = case val of {}
efixReflDiverges v (StarStep st rest) val =
    case stepUnique st (SCaseScrut SFix) of
        Refl -> efixReflDiverges v rest val

-- | Well-formedness proof for 'keepBotSig'.
wfKeepBotSig :: WfSig keepBotSig
wfKeepBotSig =
    WfDeclsCons
        WfKindsNil
        ( WfConsCons
            (WfCon WfSlotsNil)
            (WfConsCons (WfCon (WfSlotsField KMultMany (scopedTy I.TMultMany) (KCon LHere) (scopedTy (I.TCon Zero)) WfSlotsNil)) WfConsNil)
        )
        ( WfDeclsCons
            WfKindsNil
            (WfConsCons (WfCon WfSlotsNil) (WfConsCons (WfCon WfSlotsNil) WfConsNil))
            ( WfDeclsCons
                (WfKindsCons (WfKTy (KCon LHere)) (scopedKind (I.KTy (I.TCon Zero))) WfKindsNil)
                (WfConsCons (WfCon (WfSlotsField KMultMany (scopedTy I.TMultMany) (KCon (LThere LHere)) (scopedTy (I.TCon (Succ Zero))) WfSlotsNil)) WfConsNil)
                WfDeclsNil
            )
        )

-- | Well-typedness of 'keepBotLoop'.
keepBotLoopTyped :: HasType keepBotSig [] keepBotLoop (TCon Zero)
keepBotLoopTyped = TyFix (KCon LHere) (TyVar EHere)

-- | Well-typedness of 'keepBotCaseExpr'.
keepBotCaseTyped :: HasType keepBotSig [] keepBotCaseExpr (TCon (Succ Zero))
keepBotCaseTyped =
    let natK = KCon LHere
        boolK = KCon (LThere LHere)
        trueD = TyCon (lookupAlgInd (LThere LHere)) (LThere LHere) KArgsNil SlotsNil
        loopK = KTm keepBotLoopTyped Refl
        zProK = KPro (lookupAlgInd LHere) KArgsNil LHere FieldsOfNil KFieldsNil
        sProK = KPro (lookupAlgInd LHere) KArgsNil (LThere LHere) (FieldsOfCons FieldsOfNil) (KFieldsCons (KVarR EHere) KFieldsNil)
        alt0 = TyCoLam loopK zProK boolK trueD
        alt1 = TyLamR KMultMany natK (KCoArr (KTm (tyWk keepBotSig Zero [] keepBotLoop InsZ keepBotLoopTyped) Refl) sProK boolK) (TyCoLam (KTm (tyWk keepBotSig Zero [] keepBotLoop InsZ keepBotLoopTyped) Refl) sProK boolK trueD)
     in TyCaseR
            KMultMany
            keepBotLoopTyped
            loopK
            (CRefl loopK)
            (lookupAlgInd LHere)
            KArgsNil
            boolK
            (AltsRCons FieldsOfNil FieldMultsNil alt0 (AltsRCons (FieldsOfCons FieldsOfNil) (FieldMultsCons MPManyL FieldMultsNil) alt1 AltsRNil))

keepBottomDivergesGen ::
    foreach (co :: Co) (v :: Expr) ->
    StepsTo keepBotSig [] (keepBotCaseExprWith co) v ->
    Value keepBotSig [] v ->
    Void
keepBottomDivergesGen _ _ StarRefl val = case val of {}
keepBottomDivergesGen co v (StarStep st rest) val =
    case stepUnique st (SCaseRScrut SFix) of
        Refl -> keepBottomDivergesGen (CoTrans co (CoStep keepBotLoop keepBotLoop)) v rest val

-- | Proof that 'keepBotCaseExpr' diverges (never reaches any 'Value'), unlike dropping @caseR@ to @True@.
keepBottomDiverges ::
    foreach (v :: Expr) ->
    StepsTo keepBotSig [] keepBotCaseExpr v ->
    Value keepBotSig [] v ->
    Void
keepBottomDiverges = keepBottomDivergesGen (CoRefl (TTm keepBotLoop))

-- ---------------------------------------------------------------------------
-- Pass D3: Bounded closed StepsTo constant folding
-- ---------------------------------------------------------------------------

-- | Pass D3: fold closed redexes up to @fuel@ steps via verified 'eval', carrying 'HasType' and 'CoreWhnfEquiv'.
foldClosedSteps ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    ClosedSuperoptResult sig e a
foldClosedSteps sig ws fuel e d = case eval sig ws fuel e d of
    Evaluated v steps _ dv -> MkClosedSuperopt v dv (stepsToCoreWhnfEquiv sig e v steps)
    OutOfFuel e' steps de' -> MkClosedSuperopt e' de' (stepsToCoreWhnfEquiv sig e e' steps)

-- ---------------------------------------------------------------------------
-- Compositional Core-to-Core superoptimization driver
-- ---------------------------------------------------------------------------

-- | Recursive bottom-up Core-to-Core superoptimizer composing Passes A, B1, optional B3, and B4.
superoptCoreWithOpts ::
    forall ty.
    Bool ->
    foreach (sig :: Sig) (g :: List Entry) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (e :: Expr) ->
    HasType sig g e ty ->
    SuperoptCoreResult sig g e ty
superoptCoreWithOpts usePhantom sig g rt ws rs e d = case e of
    ELam tm mp a body -> case d of
        TyLam kmp ka db fr -> case superoptCoreWithOpts usePhantom sig (ETerm a : g) rt ws rs body db of
            MkSuperoptCore body' db' -> MkSuperoptCore (ELam tm mp a body') (TyLam kmp ka db' fr)
    ELamR tm vis mp a body -> case d of
        TyLamR kmp ka kb db -> case superoptCoreWithOpts usePhantom sig (ERet a : g) rt ws rs body db of
            MkSuperoptCore body' db' -> MkSuperoptCore (ELamR tm vis mp a body') (TyLamR kmp ka kb db')
    ETLam tm k body -> case d of
        TyTLam wk kb db -> case superoptCoreWithOpts usePhantom sig (EType k : g) rt ws rs body db of
            MkSuperoptCore body' db' -> MkSuperoptCore (ETLam tm k body') (TyTLam wk kb db')
    ECoLam l r body -> case d of
        TyCoLam kl krt kb db -> case superoptCoreWithOpts usePhantom sig (ECoer l r : g) rt ws rs body db of
            MkSuperoptCore body' db' -> MkSuperoptCore (ECoLam l r body') (TyCoLam kl krt kb db')
    ECoLamR l r body -> case d of
        TyCoLamR kl krt kb db -> case superoptCoreWithOpts usePhantom sig (ECoerR l r : g) rt ws rs body db of
            MkSuperoptCore body' db' -> MkSuperoptCore (ECoLamR l r body') (TyCoLamR kl krt kb db')
    EApp f a -> case d of
        TyApp df da -> case superoptCoreWithOpts usePhantom sig g rt ws rs f df of
            MkSuperoptCore f' df' -> case superoptCoreWithOpts usePhantom sig g rt ws rs a da of
                MkSuperoptCore a' da' -> MkSuperoptCore (EApp f' a') (TyApp df' da')
        TyAppR df da -> case superoptCoreWithOpts usePhantom sig g rt ws rs f df of
            MkSuperoptCore f' df' -> MkSuperoptCore (EApp f' a) (TyAppR df' da)
    ETApp f t -> case d of
        TyTApp df kt -> case superoptCoreWithOpts usePhantom sig g rt ws rs f df of
            MkSuperoptCore f' df' -> MkSuperoptCore (ETApp f' t) (TyTApp df' kt)
    ECoApp f co -> case d of
        TyCoApp df dco -> case superoptCoreWithOpts usePhantom sig g rt ws rs f df of
            MkSuperoptCore f' df' -> MkSuperoptCore (ECoApp f' co) (TyCoApp df' dco)
    ECoAppR f rco -> case d of
        TyCoAppR df drco -> case superoptCoreWithOpts usePhantom sig g rt ws rs f df of
            MkSuperoptCore f' df' -> MkSuperoptCore (ECoAppR f' rco) (TyCoAppR df' drco)
    ECast x co -> case d of
        TyCast de dco kt -> case superoptCoreWithOpts usePhantom sig g rt ws rs x de of
            MkSuperoptCore x' de' -> MkSuperoptCore (ECast x' co) (TyCast de' dco kt)
        TyCastSolo de dco kt -> case superoptCoreWithOpts usePhantom sig g rt ws rs x de of
            MkSuperoptCore x' de' -> MkSuperoptCore (ECast x' co) (TyCastSolo de' dco kt)
        TyCastPrim de dco -> case superoptCoreWithOpts usePhantom sig g rt ws rs x de of
            MkSuperoptCore x' de' -> MkSuperoptCore (ECast x' co) (TyCastPrim de' dco)
    ECastR x rco -> case d of
        TyCastR de drco kt -> case superoptCoreWithOpts usePhantom sig g rt ws rs x de of
            MkSuperoptCore x' de' -> MkSuperoptCore (ECastR x' rco) (TyCastR de' drco kt)
        TyCastRSolo de drco kt -> case superoptCoreWithOpts usePhantom sig g rt ws rs x de of
            MkSuperoptCore x' de' -> MkSuperoptCore (ECastR x' rco) (TyCastRSolo de' drco kt)
        TyCastRPrim de drco -> case superoptCoreWithOpts usePhantom sig g rt ws rs x de of
            MkSuperoptCore x' de' -> MkSuperoptCore (ECastR x' rco) (TyCastRPrim de' drco)
    ESubMult x smc -> case d of
        TySubMult de dsc -> case superoptCoreWithOpts usePhantom sig g rt ws rs x de of
            MkSuperoptCore x' de' -> MkSuperoptCore (ESubMult x' smc) (TySubMult de' dsc)
    ECaseMatch scr rTy mArm uArm -> case d of
        TyCaseMatch de kr dm du -> case superoptCoreWithOpts usePhantom sig g rt ws rs scr de of
            MkSuperoptCore scr' de' -> case superoptCoreWithOpts usePhantom sig g rt ws rs mArm dm of
                MkSuperoptCore mArm' dm' -> case superoptCoreWithOpts usePhantom sig g rt ws rs uArm du of
                    MkSuperoptCore uArm' du' ->
                        case specKnownCase sig g ws (ECaseMatch scr' rTy mArm' uArm') (TyCaseMatch de' kr dm' du') of
                            MkSuperoptCore e2 d2 -> MkSuperoptCore e2 d2
    ECase q scr rTy alts -> case d of
        TyCase kq de ld ka kr altsOk ->
            case superoptCoreWithOpts usePhantom sig g rt ws rs scr de of
                MkSuperoptCore scr' de' -> case algConsVal sig ld of
                    Is cs -> case applyArgsSplit (typeOfD sig g scr' de') ka of
                        Is2 _ ts -> case superoptAltsWithOpts usePhantom sig g rt ws rs q alts cs ts rTy altsOk of
                            MkPrunedAlts alts' altsOk' ->
                                let e1 = ECase q scr' rTy alts'
                                    d1 = TyCase kq de' ld ka kr altsOk'
                                 in case pruneDeadCase sig g e1 d1 of
                                        MkSuperoptCore e2 d2 ->
                                            case (if usePhantom then elimPhantomRebox sig g rt rs e2 d2 else MkSuperoptCore e2 d2) of
                                                MkSuperoptCore e3 d3 -> case fuseCaseOfCase sig g ws e3 d3 of
                                                    MkSuperoptCore e4 d4 -> case specKnownCase sig g ws e4 d4 of
                                                        MkSuperoptCore e5 d5 -> MkSuperoptCore e5 d5
    ECaseR q idx scr co rTy alts -> case d of
        TyCaseR kq de ki dco ld ka kr altsROk -> case algConsVal sig ld of
            Is cs -> case superoptRAltsWithOpts usePhantom sig g rt ws rs alts cs altsROk of
                MkSuperoptRAlts alts' altsROk' ->
                    let e1 = ECaseR q idx scr co rTy alts'
                        d1 = TyCaseR kq de ki dco ld ka kr altsROk'
                     in case specKnownCase sig g ws e1 d1 of
                            MkSuperoptCore e2 d2 -> MkSuperoptCore e2 d2
    ELet mp a rhs body -> case d of
        TyLet kmp ka de db fr lio -> case superoptCoreWithOpts usePhantom sig g rt ws rs rhs de of
            MkSuperoptCore rhs' de' -> case superoptCoreWithOpts usePhantom sig (ETerm a : g) rt ws rs body db of
                MkSuperoptCore body' db' -> case letIndexDec mp body' of
                    Just lio' -> MkSuperoptCore (ELet mp a rhs' body') (TyLet kmp ka de' db' fr lio')
                    Nothing -> MkSuperoptCore (ELet mp a rhs' body) (TyLet kmp ka de' db fr lio)
    EFix a body -> case d of
        TyFix ka db -> case superoptCoreWithOpts usePhantom sig (ETerm a : g) rt ws rs body db of
            MkSuperoptCore body' db' -> MkSuperoptCore (EFix a body') (TyFix ka db')
    _ -> MkSuperoptCore e d

-- | Recursive bottom-up Core-to-Core superoptimizer composing Passes A, B1, B3, and B4.
superoptCoreWithRoles ::
    forall ty.
    foreach (sig :: Sig) (g :: List Entry) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (e :: Expr) ->
    HasType sig g e ty ->
    SuperoptCoreResult sig g e ty
superoptCoreWithRoles = superoptCoreWithOpts True

superoptAltsWithOpts ::
    Bool ->
    foreach (sig :: Sig) (g :: List Entry) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (r :: Ty) ->
    AltsOk sig g q alts cs ts r ->
    PrunedAlts sig g q cs ts r
superoptAltsWithOpts _ _ _ _ _ _ _ [] [] _ _ AltsNil = MkPrunedAlts [] AltsNil
superoptAltsWithOpts usePhantom sig g rt ws rs q (alt : alts) (MkCon _ : cs) ts r (AltsCons sm da rest) =
    case superoptCoreWithOpts usePhantom sig g rt ws rs alt da of
        MkSuperoptCore alt' da' -> case superoptAltsWithOpts usePhantom sig g rt ws rs q alts cs ts r rest of
            MkPrunedAlts alts' rest' -> MkPrunedAlts (alt' : alts') (AltsCons sm da' rest')

data SuperoptRAlts sig g q cs ts i d j r where
    MkSuperoptRAlts :: foreach (alts' :: List Expr) -> AltsROk sig g q alts' cs ts i d j r -> SuperoptRAlts sig g q cs ts i d j r

superoptRAltsWithOpts ::
    forall q ts i d j r.
    Bool ->
    foreach (sig :: Sig) (g :: List Entry) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (alts :: List Expr) (cs :: List Con) ->
    AltsROk sig g q alts cs ts i d j r ->
    SuperoptRAlts sig g q cs ts i d j r
superoptRAltsWithOpts _ _ _ _ _ _ [] [] AltsRNil = MkSuperoptRAlts [] AltsRNil
superoptRAltsWithOpts usePhantom sig g rt ws rs (alt : alts) (MkCon _ : cs) (AltsRCons fo fm da rest) =
    case superoptCoreWithOpts usePhantom sig g rt ws rs alt da of
        MkSuperoptCore alt' da' -> case superoptRAltsWithOpts usePhantom sig g rt ws rs alts cs rest of
            MkSuperoptRAlts alts' rest' -> MkSuperoptRAlts (alt' : alts') (AltsRCons fo fm da' rest')

-- | Run Core-to-Core superoptimization after inferring the least sound role table via 'inferLeastRoles'.
superoptCore ::
    forall ty.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e ty ->
    SuperoptCoreResult sig g e ty
superoptCore sig g ws e d = case inferLeastRoles sig ws of
    HasLeastRoles rt (MkLeastRoles rs _) -> superoptCoreWithOpts True sig g rt ws rs e d

-- | Run Core-to-Core superoptimization on a closed term (optionally folding with @foldFuel@ steps).
superoptClosedCore ::
    forall ty.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: Expr) ->
    HasType sig [] e ty ->
    SuperoptCoreResult sig [] e ty
superoptClosedCore sig ws foldFuel e d =
    case superoptCore sig [] ws e d of
        MkSuperoptCore e1 d1 -> case foldFuel of
            Zero -> MkSuperoptCore e1 d1
            Succ _ -> case foldClosedSteps sig ws foldFuel e1 d1 of
                MkClosedSuperopt e2 d2 _ -> MkSuperoptCore e2 d2

{- | Run LF-fragment Core-to-Core superoptimization (Passes A, B1, B4, and optional D3)
without emitting 'RCCon' phantom casts, so the resulting 'HasType' derivation
exports directly to flat DAG LF ('LFDag') and reflects via 'reflectLFDagHasType'.
-}
superoptClosedCoreLF ::
    forall ty.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    foreach (e :: Expr) ->
    HasType sig [] e ty ->
    SuperoptCoreResult sig [] e ty
superoptClosedCoreLF sig ws foldFuel e d =
    case inferLeastRoles sig ws of
        HasLeastRoles rt (MkLeastRoles rs _) ->
            case superoptCoreWithOpts False sig [] rt ws rs e d of
                MkSuperoptCore e1 d1 -> case foldFuel of
                    Zero -> MkSuperoptCore e1 d1
                    Succ _ -> case foldClosedSteps sig ws foldFuel e1 d1 of
                        MkClosedSuperopt e2 d2 _ -> MkSuperoptCore e2 d2
