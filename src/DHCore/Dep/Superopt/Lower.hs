{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified proof-carrying BLC lowering and contextual superoptimization
for Dependent Core:

  * Monotonic bit-length lemmas ('chooseSmallerMono', 'applyHoistPlanMono',
    'superoptBLCWithPlanMono') proving superoptimization never increases
    BLC bit length.
  * Generalized arbitrary-scope CSE hoisting ('abstractSubSubst',
    'hoistOneSound', 'applyHoistPlanSound', 'applyHoistPlanPure') verifying
    untrusted 'HoistPlan' trees via 1-step backward 'BetaRoot' reduction.
  * Pass D1 ('stripCaseR'): exact 'BetaStep' joinability for stripping dead
    refinement-coercion binders and trailing 'lId' from retained matches
    ('stripDeadLamAtSubst', 'stripDeadLamAtBetaJoin', 'stripCaseRConJoin').
  * Pass A ('apartBranchUnreachable'): proof via 'absurdClosed' and
    'apartSubst' that no closed well-typed constructor value can satisfy an
    'Apart' GADT equality slot, justifying scoped dead-branch lowering
    ('deadBranchTermPure', 'deadBranchTermScoped').
  * End-to-end Dependent Core -> superoptimized BLC adequacy and prefix
    codec round-trip ('typedStepsToSuperoptBLC', 'superoptBLCWithPlanRoundTrip').
-}
module DHCore.Dep.Superopt.Lower (
    -- * Monotonicity, purity, and scoping lemmas
    leNatBoolSound,
    ltNatBoolSound,
    lePlus,
    chooseSmallerMono,
    isPureLamSound,
    deadBranchTermPure,
    deadBranchTermScoped,

    -- * Generalized CSE hoisting soundness, purity, and monotonicity
    abstractSubPure,
    abstractSubMatchSound,
    abstractSubSubst,
    hoistOnePureSound,
    hoistOneSound,
    hoistOneMono,
    hoistCandidatesPure,
    hoistCandidatesSound,
    hoistCandidatesMono,
    applyHoistPlanPure,
    applyHoistPlanSound,
    applyHoistPlanMono,

    -- * Pass D1: Typed retained-match (ECaseR -> RCase) refinement-coercion stripping
    countFreeLShift,
    countFreeLShiftAt,
    countFreeLSubstAbove,
    substLId,
    stripDeadLamAtPure,
    stripDeadLamAtNoProbe,
    stripDeadLamAtSubst,
    stripDeadLamAtBetaJoin,
    stripCaseRAltsPure,
    stripCaseRAltsNoProbe,
    stripCaseRConJoin,

    -- * Pass A: GADT Apart unreachability and type-directed superLower
    HasApartEqSlot (..),
    findApartEqSlot,
    apartBranchUnreachable,
    LoweredTerm (..),
    superLowerVerified,
    superLower,
    superLowerAlts,
    superLowerRAlts,

    -- * End-to-end superoptimized BLC adequacy, monotonicity, and round-trip
    VerifiedSuperoptBLC (..),
    superoptBLCWithPlanPure,
    superoptBLCWithPlanJoin,
    superoptBLCWithPlanMono,
    superoptBLCWithPlanRoundTrip,
    typedStepsToSuperoptBLC,
    verifySuperoptBLCWithPlan,
) where

import DHCore.Arith (
    LE (..),
    LTNat,
    Tri (..),
    leSuccR,
    leTrans,
    shiftVarGe,
    shiftVarLt,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
    tri,
 )
import DHCore.Dep.Check (apartDec)
import DHCore.Dep.Comb.BLC (
    NoProbeLam (..),
    NoProbeLams (..),
    PureLam (..),
    betaStepsApp,
    betaStepsAppL,
    betaStepsLam,
    blcOptJoin,
    blcRoundTrip,
    elimYLamPure,
    eqLTermSound,
    hoistDupPure,
    hoistDupSound,
    joinSymBeta,
    joinTransBeta,
    optLamIterPure,
    optLamIterSound,
    pureLamToNoProbe,
    rtermToLamNoProbe,
    typedStepsToBLC,
 )
import DHCore.Dep.Comb.BLCSyntax (
    blcBitLen (..),
    boolToNat (..),
    countFreeL (..),
    decodeBLC (..),
    elimYLam (..),
    encodeBLC (..),
    eqLTerm (..),
    hoistDup (..),
    optLamIter (..),
 )
import DHCore.Dep.Comb.Iota (BetaStep (..), BetaStepsTo, betaConfluentR)
import DHCore.Dep.Comb.Lambda (
    LTerm (..),
    appList (..),
    conCount (..),
    lId (..),
    lookupTailL (..),
    lowerArgs (..),
    psubstL (..),
    psubstLList (..),
    revAccL (..),
    revL (..),
    rtermToLam (..),
    scottCon (..),
    shiftL (..),
    shiftLN (..),
    shiftLNList (..),
    subNat (..),
    substL (..),
    wrapLams (..),
 )
import DHCore.Dep.Comb.Scott (
    PureRTerm,
    psubstLAppList,
    psubstLCons,
    psubstLNil,
    psubstLShift0,
    psubstLShiftLN,
    substSubstL,
 )
import DHCore.Dep.Complete (absurdClosed)
import DHCore.Dep.Context (Is (..), Is2 (..), applyArgsSplit, typeOfD)
import DHCore.Dep.EraseThm.CallByNeed (plusSuccR, plusZeroR)
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Hilbert.Syntax (andBool (..))
import DHCore.Dep.Meta (kindedCanon, typedCanon)
import DHCore.Dep.Params (shiftSubstArgs, substParamsDUTy, substShiftArgs)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), FieldsOf (..), Lookup (..), Sig, Slot (..), slotOrder (..))
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.StepLemmas (shiftCohEvidence, shiftReflect, shiftUnreflect)
import DHCore.Dep.Subst (apartSubst)
import DHCore.Dep.Superopt.Syntax (
    HoistPlan (..),
    abstractSub (..),
    abstractSubMatch (..),
    applyHoistPlan (..),
    chooseSmaller (..),
    chooseSmallerIf (..),
    combineStrip (..),
    deadBranchTerm (..),
    hoistCandidates (..),
    hoistOne (..),
    hoistOnePure (..),
    isPureLam (..),
    leNatBool (..),
    listLenNat (..),
    ltNatBool (..),
    stripCaseRAlts (..),
    stripDeadLamAt (..),
    stripDeadLamAtWrap (..),
    stripDeadLamAtZero (..),
    superoptBLCWithPlan (..),
    varsBelowL (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    Repl (..),
    SlotTag (..),
    Ty (..),
    argRepl (..),
    cohEvidence (..),
    reflect (..),
    revTys (..),
    shiftArgs (..),
    shiftE (..),
    shiftRArg (..),
    shiftRepl (..),
    shiftReplN (..),
    substArgs (..),
    substParamsD (..),
    substTy (..),
    tConApp (..),
    tyArgs (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Apart (..),
    CoHas,
    Entry (..),
    HasKind,
    HasType (..),
    SlotsOk (..),
    WfSig,
 )
import DHCore.Dep.Weaken (algConsVal)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.List.Thinning.Dependent (Len (..))
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- ---------------------------------------------------------------------------
-- Local arithmetic and boolean helpers
-- ---------------------------------------------------------------------------

eqNatTrue :: foreach (x :: Nat) (y :: Nat) -> eqNat x y :~: True -> x :~: y
eqNatTrue Zero Zero _ = Refl
eqNatTrue (Succ x) (Succ y) eq = case eqNatTrue x y eq of Refl -> Refl
eqNatTrue Zero (Succ _) eq = case eq of {}
eqNatTrue (Succ _) Zero eq = case eq of {}

eqNatNeq :: foreach (x :: Nat) (y :: Nat) -> LE (Succ x) y -> eqNat x y :~: False
eqNatNeq Zero (Succ _) _ = Refl
eqNatNeq (Succ x) (Succ y) (LESucc le) = eqNatNeq x y le
eqNatNeq Zero Zero le = case le of {}
eqNatNeq (Succ _) Zero le = case le of {}

eqNatNeqGt :: foreach (x :: Nat) (y :: Nat) -> LE (Succ y) x -> eqNat x y :~: False
eqNatNeqGt (Succ _) Zero _ = Refl
eqNatNeqGt (Succ x) (Succ y) (LESucc le) = eqNatNeqGt x y le
eqNatNeqGt Zero Zero le = case le of {}
eqNatNeqGt Zero (Succ _) le = case le of {}

andBoolLeft :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> a :~: True
andBoolLeft True _ _ = Refl
andBoolLeft False _ eq = case eq of {}

andBoolRight :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> b :~: True
andBoolRight True True _ = Refl
andBoolRight True False eq = case eq of {}
andBoolRight False _ eq = case eq of {}

plusZeroL :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: Zero -> m :~: Zero
plusZeroL Zero _ _ = Refl
plusZeroL (Succ _) _ eq = case eq of {}

plusZeroRInv :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: Zero -> n :~: Zero
plusZeroRInv Zero _ eq = eq
plusZeroRInv (Succ _) _ eq = case eq of {}

boolToNatZero :: foreach (b :: Bool) -> boolToNat b :~: Zero -> b :~: False
boolToNatZero False _ = Refl
boolToNatZero True eq = case eq of {}

-- ---------------------------------------------------------------------------
-- Part 1: Monotonicity, purity, and scoping lemmas
-- ---------------------------------------------------------------------------

-- | Soundness of 'leNatBool'.
leNatBoolSound :: foreach (m :: Nat) (n :: Nat) -> leNatBool m n :~: True -> LE m n
leNatBoolSound Zero _ _ = LEZero
leNatBoolSound (Succ _) Zero eq = case eq of {}
leNatBoolSound (Succ m) (Succ n) eq = LESucc (leNatBoolSound m n eq)

-- | Soundness of 'ltNatBool'.
ltNatBoolSound :: foreach (m :: Nat) (n :: Nat) -> ltNatBool m n :~: True -> LE (Succ m) n
ltNatBoolSound m n eq = leNatBoolSound (Succ m) n eq

-- | Monotonicity of 'plus' with respect to 'LE'.
lePlus :: foreach (m1 :: Nat) (n1 :: Nat) (m2 :: Nat) (n2 :: Nat) -> LE m1 n1 -> LE m2 n2 -> LE (plus m1 m2) (plus n1 n2)
lePlus Zero Zero _ _ LEZero le2 = le2
lePlus Zero (Succ n1) m2 n2 LEZero le2 = leSuccR (lePlus Zero n1 m2 n2 LEZero le2)
lePlus (Succ m1) (Succ n1) m2 n2 (LESucc le1) le2 = LESucc (lePlus m1 n1 m2 n2 le1 le2)

-- | 'chooseSmaller' never increases 'blcBitLen'.
chooseSmallerMono :: foreach (base :: LTerm) (cand :: LTerm) -> LE (blcBitLen (chooseSmaller base cand)) (blcBitLen base)
chooseSmallerMono base cand = case Reveal (ltNatBool (blcBitLen cand) (blcBitLen base)) Refl of
    Reveal True eq -> case eq of
        Refl -> leTrans (leSuccR (leRefl (blcBitLen cand))) (ltNatBoolSound (blcBitLen cand) (blcBitLen base) eq)
    Reveal False eq -> case eq of
        Refl -> leRefl (blcBitLen base)

-- | Soundness of 'isPureLam'.
isPureLamSound :: foreach (t :: LTerm) -> isPureLam t :~: True -> PureLam t
isPureLamSound (LVar _) _ = PLVar
isPureLamSound (LLam b) eq = PLLam (isPureLamSound b eq)
isPureLamSound (LApp f a) eq =
    PLApp
        (isPureLamSound f (andBoolLeft (isPureLam f) (isPureLam a) eq))
        (isPureLamSound a (andBoolRight (isPureLam f) (isPureLam a) eq))
isPureLamSound LY eq = case eq of {}
isPureLamSound (LProbe _) eq = case eq of {}

-- | 'deadBranchTerm' is always a pure lambda term at every binder depth.
deadBranchTermPure :: foreach (d :: Nat) -> PureLam (deadBranchTerm d)
deadBranchTermPure Zero = PLLam PLVar
deadBranchTermPure (Succ _) = PLVar

-- | 'deadBranchTerm' is always strictly well-scoped at binder depth @d@.
deadBranchTermScoped :: foreach (d :: Nat) -> varsBelowL d (deadBranchTerm d) :~: True
deadBranchTermScoped Zero = Refl
deadBranchTermScoped (Succ _) = Refl

-- ---------------------------------------------------------------------------
-- Part 2: Generalized CSE hoisting soundness, purity, and monotonicity
-- ---------------------------------------------------------------------------

-- | 'abstractSubMatch' preserves 'PureLam'.
abstractSubMatchPure ::
    foreach (d :: Nat) (sub :: LTerm) (t :: LTerm) (eq :: Bool) ->
    PureLam t ->
    PureLam (abstractSubMatch d sub t eq)
abstractSubMatchPure _ _ _ True _ = PLVar
abstractSubMatchPure _ _ (LVar _) False PLVar = PLVar
abstractSubMatchPure d sub (LLam b) False (PLLam pb) = PLLam (abstractSubPure (Succ d) sub b pb)
abstractSubMatchPure d sub (LApp f a) False (PLApp pf pa) =
    PLApp (abstractSubPure d sub f pf) (abstractSubPure d sub a pa)
abstractSubMatchPure _ _ LY False p = case p of {}
abstractSubMatchPure _ _ (LProbe _) False p = case p of {}

-- | 'abstractSub' preserves 'PureLam'.
abstractSubPure :: foreach (d :: Nat) (sub :: LTerm) (t :: LTerm) -> PureLam t -> PureLam (abstractSub d sub t)
abstractSubPure d sub t pt = abstractSubMatchPure d sub t (eqLTerm t (shiftLN d sub)) pt

-- | Substituting @shiftLN d sub@ back into @abstractSubMatch d sub t eq@ recovers @t@ exactly.
abstractSubMatchSound ::
    foreach (d :: Nat) (sub :: LTerm) (t :: LTerm) (eq :: Bool) ->
    eqLTerm t (shiftLN d sub) :~: eq ->
    substL d (shiftLN d sub) (abstractSubMatch d sub t eq) :~: t
abstractSubMatchSound d sub t True eqPf = case eqLTermSound t (shiftLN d sub) eqPf of
    Refl -> case thickEq d of
        Refl -> Refl
abstractSubMatchSound d _ (LVar x) False _ = case thickShiftVar d x of
    Refl -> Refl
abstractSubMatchSound d sub (LLam b) False _ =
    case abstractSubSubst (Succ d) sub b of
        Refl -> Refl
abstractSubMatchSound d sub (LApp f a) False _ =
    case abstractSubSubst d sub f of
        Refl -> case abstractSubSubst d sub a of
            Refl -> Refl
abstractSubMatchSound _ _ LY False _ = Refl
abstractSubMatchSound _ _ (LProbe _) False _ = Refl

{- | Unconditional inversion law for generalized CSE abstraction:
@substL d (shiftLN d sub) (abstractSub d sub t) == t@ for all @d@, @sub@, @t@.
-}
abstractSubSubst ::
    foreach (d :: Nat) (sub :: LTerm) (t :: LTerm) ->
    substL d (shiftLN d sub) (abstractSub d sub t) :~: t
abstractSubSubst d sub t = abstractSubMatchSound d sub t (eqLTerm t (shiftLN d sub)) Refl

-- | 'hoistOnePure' preserves 'PureLam'.
hoistOnePureHelper ::
    foreach (sub :: LTerm) (body :: LTerm) (ok :: Bool) ->
    isPureLam sub :~: ok ->
    PureLam body ->
    PureLam (hoistOnePure sub body ok)
hoistOnePureHelper _ _ False _ pb = pb
hoistOnePureHelper sub body True eq pb =
    let cand = LApp (LLam (abstractSub Zero sub body)) sub
     in case Reveal (ltNatBool (blcBitLen cand) (blcBitLen body)) Refl of
            Reveal True eqLt -> case eqLt of
                Refl -> PLApp (PLLam (abstractSubPure Zero sub body pb)) (isPureLamSound sub eq)
            Reveal False eqLt -> case eqLt of
                Refl -> pb

-- | 'hoistOne' preserves 'PureLam' unconditionally (even for arbitrary untrusted @sub@).
hoistOnePureSound :: foreach (sub :: LTerm) (body :: LTerm) -> PureLam body -> PureLam (hoistOne sub body)
hoistOnePureSound sub body pb = hoistOnePureHelper sub body (isPureLam sub) Refl pb

-- | Soundness of 'hoistOnePure': the hoisted term beta-reduces back to @body@ in at most 1 step.
hoistOnePureBeta ::
    foreach (sub :: LTerm) (body :: LTerm) (ok :: Bool) ->
    BetaStepsTo (hoistOnePure sub body ok) body
hoistOnePureBeta _ _ False = StarRefl
hoistOnePureBeta sub body True =
    let cand = LApp (LLam (abstractSub Zero sub body)) sub
     in case Reveal (ltNatBool (blcBitLen cand) (blcBitLen body)) Refl of
            Reveal True eqLt -> case eqLt of
                Refl -> case abstractSubSubst Zero sub body of
                    Refl -> starSingle BetaRoot
            Reveal False eqLt -> case eqLt of
                Refl -> StarRefl

-- | Soundness of 'hoistOne': @hoistOne sub body ->*_β body@.
hoistOneSound :: foreach (sub :: LTerm) (body :: LTerm) -> BetaStepsTo (hoistOne sub body) body
hoistOneSound sub body = hoistOnePureBeta sub body (isPureLam sub)

-- | Monotonicity of 'hoistOnePure'.
hoistOnePureMono ::
    foreach (sub :: LTerm) (body :: LTerm) (ok :: Bool) ->
    LE (blcBitLen (hoistOnePure sub body ok)) (blcBitLen body)
hoistOnePureMono _ body False = leRefl (blcBitLen body)
hoistOnePureMono sub body True = chooseSmallerMono body (LApp (LLam (abstractSub Zero sub body)) sub)

-- | Monotonicity of 'hoistOne': @blcBitLen (hoistOne sub body) <= blcBitLen body@.
hoistOneMono :: foreach (sub :: LTerm) (body :: LTerm) -> LE (blcBitLen (hoistOne sub body)) (blcBitLen body)
hoistOneMono sub body = hoistOnePureMono sub body (isPureLam sub)

-- | 'hoistCandidates' preserves 'PureLam'.
hoistCandidatesPure :: foreach (cs :: List LTerm) (body :: LTerm) -> PureLam body -> PureLam (hoistCandidates cs body)
hoistCandidatesPure [] _ pb = pb
hoistCandidatesPure (c : cs) body pb = hoistCandidatesPure cs (hoistOne c body) (hoistOnePureSound c body pb)

-- | Soundness of 'hoistCandidates': @hoistCandidates cs body ->*_β body@.
hoistCandidatesSound :: foreach (cs :: List LTerm) (body :: LTerm) -> BetaStepsTo (hoistCandidates cs body) body
hoistCandidatesSound [] _ = StarRefl
hoistCandidatesSound (c : cs) body = starTrans (hoistCandidatesSound cs (hoistOne c body)) (hoistOneSound c body)

-- | Monotonicity of 'hoistCandidates'.
hoistCandidatesMono ::
    foreach (cs :: List LTerm) (body :: LTerm) ->
    LE (blcBitLen (hoistCandidates cs body)) (blcBitLen body)
hoistCandidatesMono [] body = leRefl (blcBitLen body)
hoistCandidatesMono (c : cs) body =
    leTrans (hoistCandidatesMono cs (hoistOne c body)) (hoistOneMono c body)

-- | 'applyHoistPlan' preserves 'PureLam' unconditionally for any untrusted 'HoistPlan'.
applyHoistPlanPure :: foreach (plan :: HoistPlan) (t :: LTerm) -> PureLam t -> PureLam (applyHoistPlan plan t)
applyHoistPlanPure (HPHere cs) t pt = hoistCandidatesPure cs t pt
applyHoistPlanPure (HPLam cs p) (LLam b) (PLLam pb) =
    hoistCandidatesPure cs (LLam (applyHoistPlan p b)) (PLLam (applyHoistPlanPure p b pb))
applyHoistPlanPure (HPLam cs _) (LVar x) PLVar = hoistCandidatesPure cs (LVar x) PLVar
applyHoistPlanPure (HPLam cs _) (LApp f a) (PLApp pf pa) = hoistCandidatesPure cs (LApp f a) (PLApp pf pa)
applyHoistPlanPure (HPLam _ _) LY pt = case pt of {}
applyHoistPlanPure (HPLam _ _) (LProbe _) pt = case pt of {}
applyHoistPlanPure (HPApp cs pf pa) (LApp f a) (PLApp qf qa) =
    hoistCandidatesPure
        cs
        (LApp (applyHoistPlan pf f) (applyHoistPlan pa a))
        (PLApp (applyHoistPlanPure pf f qf) (applyHoistPlanPure pa a qa))
applyHoistPlanPure (HPApp cs _ _) (LVar x) PLVar = hoistCandidatesPure cs (LVar x) PLVar
applyHoistPlanPure (HPApp cs _ _) (LLam b) (PLLam pb) = hoistCandidatesPure cs (LLam b) (PLLam pb)
applyHoistPlanPure (HPApp _ _ _) LY pt = case pt of {}
applyHoistPlanPure (HPApp _ _ _) (LProbe _) pt = case pt of {}

-- | Soundness of 'applyHoistPlan': @applyHoistPlan plan t ->*_β t@ for any untrusted 'HoistPlan'.
applyHoistPlanSound :: foreach (plan :: HoistPlan) (t :: LTerm) -> BetaStepsTo (applyHoistPlan plan t) t
applyHoistPlanSound (HPHere cs) t = hoistCandidatesSound cs t
applyHoistPlanSound (HPLam cs p) (LLam b) =
    starTrans
        (hoistCandidatesSound cs (LLam (applyHoistPlan p b)))
        (betaStepsLam (applyHoistPlanSound p b))
applyHoistPlanSound (HPLam cs _) (LVar x) = hoistCandidatesSound cs (LVar x)
applyHoistPlanSound (HPLam cs _) (LApp f a) = hoistCandidatesSound cs (LApp f a)
applyHoistPlanSound (HPLam cs _) LY = hoistCandidatesSound cs LY
applyHoistPlanSound (HPLam cs _) (LProbe k) = hoistCandidatesSound cs (LProbe k)
applyHoistPlanSound (HPApp cs pf pa) (LApp f a) =
    starTrans
        (hoistCandidatesSound cs (LApp (applyHoistPlan pf f) (applyHoistPlan pa a)))
        (betaStepsApp (applyHoistPlanSound pf f) (applyHoistPlanSound pa a))
applyHoistPlanSound (HPApp cs _ _) (LVar x) = hoistCandidatesSound cs (LVar x)
applyHoistPlanSound (HPApp cs _ _) (LLam b) = hoistCandidatesSound cs (LLam b)
applyHoistPlanSound (HPApp cs _ _) LY = hoistCandidatesSound cs LY
applyHoistPlanSound (HPApp cs _ _) (LProbe k) = hoistCandidatesSound cs (LProbe k)

-- | Monotonicity of 'applyHoistPlan': @blcBitLen (applyHoistPlan plan t) <= blcBitLen t@.
applyHoistPlanMono ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    LE (blcBitLen (applyHoistPlan plan t)) (blcBitLen t)
applyHoistPlanMono (HPHere cs) t = hoistCandidatesMono cs t
applyHoistPlanMono (HPLam cs p) (LLam b) =
    leTrans
        (hoistCandidatesMono cs (LLam (applyHoistPlan p b)))
        (LESucc (LESucc (applyHoistPlanMono p b)))
applyHoistPlanMono (HPLam cs _) (LVar x) = hoistCandidatesMono cs (LVar x)
applyHoistPlanMono (HPLam cs _) (LApp f a) = hoistCandidatesMono cs (LApp f a)
applyHoistPlanMono (HPLam cs _) LY = hoistCandidatesMono cs LY
applyHoistPlanMono (HPLam cs _) (LProbe k) = hoistCandidatesMono cs (LProbe k)
applyHoistPlanMono (HPApp cs pf pa) (LApp f a) =
    leTrans
        (hoistCandidatesMono cs (LApp (applyHoistPlan pf f) (applyHoistPlan pa a)))
        (LESucc (LESucc (lePlus (blcBitLen (applyHoistPlan pf f)) (blcBitLen f) (blcBitLen (applyHoistPlan pa a)) (blcBitLen a) (applyHoistPlanMono pf f) (applyHoistPlanMono pa a))))
applyHoistPlanMono (HPApp cs _ _) (LVar x) = hoistCandidatesMono cs (LVar x)
applyHoistPlanMono (HPApp cs _ _) (LLam b) = hoistCandidatesMono cs (LLam b)
applyHoistPlanMono (HPApp cs _ _) LY = hoistCandidatesMono cs LY
applyHoistPlanMono (HPApp cs _ _) (LProbe k) = hoistCandidatesMono cs (LProbe k)

-- ---------------------------------------------------------------------------
-- Part 3: Pass D1 — Typed ECaseR -> RCase refinement-coercion stripping
-- ---------------------------------------------------------------------------

-- | Shifting at cutoff @c@ leaves zero occurrences of variable @c@.
countFreeLShift :: foreach (c :: Nat) (t :: LTerm) -> countFreeL c (shiftL c t) :~: Zero
countFreeLShift c (LVar x) = case tri x c of
    TriLt lt -> case shiftVarLt c x lt of
        Refl -> case eqNatNeqGt c x lt of
            Refl -> Refl
    TriEq Refl -> case shiftVarGe c c (leRefl c) of
        Refl -> case eqNatNeq c (Succ c) (leRefl (Succ c)) of
            Refl -> Refl
    TriGt y Refl le1 -> case shiftVarGe c (Succ y) (leSuccR le1) of
        Refl -> case eqNatNeq c (Succ (Succ y)) (leSuccR (LESucc le1)) of
            Refl -> Refl
countFreeLShift c (LLam b) = countFreeLShift (Succ c) b
countFreeLShift c (LApp f a) = case countFreeLShift c f of
    Refl -> case countFreeLShift c a of
        Refl -> Refl
countFreeLShift _ LY = Refl
countFreeLShift _ (LProbe _) = Refl

-- | Shifting at cutoff @k <= c@ shifts the free-occurrence counter from @c@ to @Succ c@.
countFreeLShiftAt ::
    foreach (k :: Nat) (c :: Nat) ->
    LE k c ->
    foreach (t :: LTerm) ->
    countFreeL (Succ c) (shiftL k t) :~: countFreeL c t
countFreeLShiftAt k c le (LVar x) = case tri x k of
    TriLt lt -> case shiftVarLt k x lt of
        Refl -> case eqNatNeqGt (Succ c) x (leSuccR (leTrans lt le)) of
            Refl -> case eqNatNeqGt c x (leTrans lt le) of
                Refl -> Refl
    TriEq Refl -> case shiftVarGe k k (leRefl k) of
        Refl -> Refl
    TriGt y Refl le1 -> case shiftVarGe k (Succ y) (leSuccR le1) of
        Refl -> Refl
countFreeLShiftAt k c le (LLam b) = countFreeLShiftAt (Succ k) (Succ c) (LESucc le) b
countFreeLShiftAt k c le (LApp f a) = case countFreeLShiftAt k c le f of
    Refl -> case countFreeLShiftAt k c le a of
        Refl -> Refl
countFreeLShiftAt _ _ _ LY = Refl
countFreeLShiftAt _ _ _ (LProbe _) = Refl

-- | Substituting above @c@ with a term free of @c@ preserves @countFreeL c == Zero@.
countFreeLSubstAbove ::
    foreach (c :: Nat) (k :: Nat) (s :: LTerm) (b :: LTerm) ->
    LE c k ->
    countFreeL c s :~: Zero ->
    countFreeL c b :~: Zero ->
    countFreeL c (substL (Succ k) s b) :~: Zero
countFreeLSubstAbove c k s (LVar x) le cs cb = case tri x (Succ k) of
    TriLt lt -> case thickLt (Succ k) x lt of
        Refl -> cb
    TriEq Refl -> case thickEq (Succ k) of
        Refl -> cs
    TriGt y Refl le1 -> case thickGt (Succ k) y le1 of
        Refl -> case eqNatNeq c y (leTrans (LESucc le) le1) of
            Refl -> Refl
countFreeLSubstAbove c k s (LLam b) le cs cb =
    countFreeLSubstAbove
        (Succ c)
        (Succ k)
        (shiftL Zero s)
        b
        (LESucc le)
        (case countFreeLShiftAt Zero c LEZero s of Refl -> cs)
        cb
countFreeLSubstAbove c k s (LApp f a) le cs cb =
    case countFreeLSubstAbove c k s f le cs (plusZeroL (countFreeL c f) (countFreeL c a) cb) of
        Refl -> case countFreeLSubstAbove c k s a le cs (plusZeroRInv (countFreeL c f) (countFreeL c a) cb) of
            Refl -> Refl
countFreeLSubstAbove _ _ _ LY _ _ _ = Refl
countFreeLSubstAbove _ _ _ (LProbe _) _ _ _ = Refl

-- | 'lId' is closed and invariant under substitution.
substLId :: foreach (k :: Nat) (s :: LTerm) -> substL k s lId :~: lId
substLId _ _ = Refl

-- | 'stripDeadLamAt' preserves 'PureLam'.
stripDeadLamAtPure ::
    foreach (n :: Nat) (alt :: LTerm) (alt' :: LTerm) ->
    PureLam alt ->
    stripDeadLamAt n alt :~: Just alt' ->
    PureLam alt'
stripDeadLamAtPure Zero (LLam b) alt' (PLLam pb) eq = case Reveal (eqNat (countFreeL Zero b) Zero) Refl of
    Reveal True eqC -> case eqC of
        Refl -> case eq of
            Refl -> pureLamSubstL Zero lId b (PLLam PLVar) pb
    Reveal False eqC -> case eqC of
        Refl -> case eq of {}
stripDeadLamAtPure Zero (LVar _) _ _ eq = case eq of {}
stripDeadLamAtPure Zero (LApp _ _) _ _ eq = case eq of {}
stripDeadLamAtPure Zero LY _ _ eq = case eq of {}
stripDeadLamAtPure Zero (LProbe _) _ _ eq = case eq of {}
stripDeadLamAtPure (Succ n) (LLam b) alt' (PLLam pb) eq = case Reveal (stripDeadLamAt n b) Refl of
    Reveal (Just b') eqB -> case eqB of
        Refl -> case eq of
            Refl -> PLLam (stripDeadLamAtPure n b b' pb eqB)
    Reveal Nothing eqB -> case eqB of
        Refl -> case eq of {}
stripDeadLamAtPure (Succ _) (LVar _) _ _ eq = case eq of {}
stripDeadLamAtPure (Succ _) (LApp _ _) _ _ eq = case eq of {}
stripDeadLamAtPure (Succ _) LY _ _ eq = case eq of {}
stripDeadLamAtPure (Succ _) (LProbe _) _ _ eq = case eq of {}

pureLamShiftL :: foreach (c :: Nat) (t :: LTerm) -> PureLam t -> PureLam (shiftL c t)
pureLamShiftL _ (LVar _) PLVar = PLVar
pureLamShiftL c (LLam b) (PLLam pb) = PLLam (pureLamShiftL (Succ c) b pb)
pureLamShiftL c (LApp f a) (PLApp pf pa) = PLApp (pureLamShiftL c f pf) (pureLamShiftL c a pa)
pureLamShiftL _ LY p = case p of {}
pureLamShiftL _ (LProbe _) p = case p of {}

pureLamSubstL :: foreach (c :: Nat) (s :: LTerm) (t :: LTerm) -> PureLam s -> PureLam t -> PureLam (substL c s t)
pureLamSubstL c s (LVar x) ps PLVar = case thick c x of
    Nothing -> ps
    Just _ -> PLVar
pureLamSubstL c s (LLam b) ps (PLLam pb) = PLLam (pureLamSubstL (Succ c) (shiftL Zero s) b (pureLamShiftL Zero s ps) pb)
pureLamSubstL c s (LApp f a) ps (PLApp pf pa) = PLApp (pureLamSubstL c s f ps pf) (pureLamSubstL c s a ps pa)
pureLamSubstL _ _ LY _ p = case p of {}
pureLamSubstL _ _ (LProbe _) _ p = case p of {}

noProbeShiftL :: foreach (c :: Nat) (t :: LTerm) -> NoProbeLam t -> NoProbeLam (shiftL c t)
noProbeShiftL _ (LVar _) NPLVar = NPLVar
noProbeShiftL c (LLam b) (NPLLam pb) = NPLLam (noProbeShiftL (Succ c) b pb)
noProbeShiftL c (LApp f a) (NPLApp pf pa) = NPLApp (noProbeShiftL c f pf) (noProbeShiftL c a pa)
noProbeShiftL _ LY NPLY = NPLY
noProbeShiftL _ (LProbe _) p = case p of {}

noProbeSubstL :: foreach (c :: Nat) (s :: LTerm) (t :: LTerm) -> NoProbeLam s -> NoProbeLam t -> NoProbeLam (substL c s t)
noProbeSubstL c s (LVar x) ps NPLVar = case thick c x of
    Nothing -> ps
    Just _ -> NPLVar
noProbeSubstL c s (LLam b) ps (NPLLam pb) = NPLLam (noProbeSubstL (Succ c) (shiftL Zero s) b (noProbeShiftL Zero s ps) pb)
noProbeSubstL c s (LApp f a) ps (NPLApp pf pa) = NPLApp (noProbeSubstL c s f ps pf) (noProbeSubstL c s a ps pa)
noProbeSubstL _ _ LY _ NPLY = NPLY
noProbeSubstL _ _ (LProbe _) _ p = case p of {}

-- | 'stripDeadLamAt' preserves 'NoProbeLam'.
stripDeadLamAtNoProbe ::
    foreach (n :: Nat) (alt :: LTerm) (alt' :: LTerm) ->
    NoProbeLam alt ->
    stripDeadLamAt n alt :~: Just alt' ->
    NoProbeLam alt'
stripDeadLamAtNoProbe Zero (LLam b) alt' (NPLLam pb) eq = case Reveal (eqNat (countFreeL Zero b) Zero) Refl of
    Reveal True eqC -> case eqC of
        Refl -> case eq of
            Refl -> noProbeSubstL Zero lId b (NPLLam NPLVar) pb
    Reveal False eqC -> case eqC of
        Refl -> case eq of {}
stripDeadLamAtNoProbe Zero (LVar _) _ _ eq = case eq of {}
stripDeadLamAtNoProbe Zero (LApp _ _) _ _ eq = case eq of {}
stripDeadLamAtNoProbe Zero LY _ _ eq = case eq of {}
stripDeadLamAtNoProbe Zero (LProbe _) _ _ eq = case eq of {}
stripDeadLamAtNoProbe (Succ n) (LLam b) alt' (NPLLam pb) eq = case Reveal (stripDeadLamAt n b) Refl of
    Reveal (Just b') eqB -> case eqB of
        Refl -> case eq of
            Refl -> NPLLam (stripDeadLamAtNoProbe n b b' pb eqB)
    Reveal Nothing eqB -> case eqB of
        Refl -> case eq of {}
stripDeadLamAtNoProbe (Succ _) (LVar _) _ _ eq = case eq of {}
stripDeadLamAtNoProbe (Succ _) (LApp _ _) _ _ eq = case eq of {}
stripDeadLamAtNoProbe (Succ _) LY _ _ eq = case eq of {}
stripDeadLamAtNoProbe (Succ _) (LProbe _) _ _ eq = case eq of {}

-- | 'stripDeadLamAt' commutes with substitution at any outer binder @k@.
stripDeadLamAtSubst ::
    foreach (n :: Nat) (k :: Nat) (s :: LTerm) (alt :: LTerm) (alt' :: LTerm) ->
    stripDeadLamAt n alt :~: Just alt' ->
    stripDeadLamAt n (substL k s alt) :~: Just (substL k s alt')
stripDeadLamAtSubst Zero k s (LLam b) alt' eq = case Reveal (eqNat (countFreeL Zero b) Zero) Refl of
    Reveal True eqC -> case eqC of
        Refl -> case eq of
            Refl ->
                let cz = eqNatTrue (countFreeL Zero b) Zero eqC
                    cz' = countFreeLSubstAbove Zero k (shiftL Zero s) b LEZero (countFreeLShift Zero s) cz
                 in case cz' of
                        Refl -> case substSubstL Zero k LEZero s lId b of
                            Refl -> case substLId k s of
                                Refl -> Refl
    Reveal False eqC -> case eqC of
        Refl -> case eq of {}
stripDeadLamAtSubst Zero _ _ (LVar _) _ eq = case eq of {}
stripDeadLamAtSubst Zero _ _ (LApp _ _) _ eq = case eq of {}
stripDeadLamAtSubst Zero _ _ LY _ eq = case eq of {}
stripDeadLamAtSubst Zero _ _ (LProbe _) _ eq = case eq of {}
stripDeadLamAtSubst (Succ n) k s (LLam b) alt' eq = case Reveal (stripDeadLamAt n b) Refl of
    Reveal (Just b') eqB -> case eqB of
        Refl -> case eq of
            Refl -> case stripDeadLamAtSubst n (Succ k) (shiftL Zero s) b b' eqB of
                Refl -> Refl
    Reveal Nothing eqB -> case eqB of
        Refl -> case eq of {}
stripDeadLamAtSubst (Succ _) _ _ (LVar _) _ eq = case eq of {}
stripDeadLamAtSubst (Succ _) _ _ (LApp _ _) _ eq = case eq of {}
stripDeadLamAtSubst (Succ _) _ _ LY _ eq = case eq of {}
stripDeadLamAtSubst (Succ _) _ _ (LProbe _) _ eq = case eq of {}

betaStepsAppList :: foreach (t1 :: LTerm) (t2 :: LTerm) (args :: List LTerm) -> BetaStepsTo t1 t2 -> BetaStepsTo (appList t1 args) (appList t2 args)
betaStepsAppList _ _ [] st = st
betaStepsAppList t1 t2 (a : as) st = betaStepsAppList (LApp t1 a) (LApp t2 a) as (betaStepsAppL st)

{- | Exact operational joinability of Pass D1 ('stripDeadLamAt'):
applying a stripped retained-match alternative to its field arguments @args@
is beta-joinable with applying the unstripped alternative to @args@ and @lId@.
-}
stripDeadLamAtBetaJoin ::
    foreach (args :: List LTerm) (alt :: LTerm) (alt' :: LTerm) ->
    stripDeadLamAt (listLenNat args) alt :~: Just alt' ->
    Join BetaStep (LApp (appList alt args) lId) (appList alt' args)
stripDeadLamAtBetaJoin [] (LLam b) alt' eq = case Reveal (eqNat (countFreeL Zero b) Zero) Refl of
    Reveal True eqC -> case eqC of
        Refl -> case eq of
            Refl -> MkJoin (starSingle BetaRoot) StarRefl
    Reveal False eqC -> case eqC of
        Refl -> case eq of {}
stripDeadLamAtBetaJoin [] (LVar _) _ eq = case eq of {}
stripDeadLamAtBetaJoin [] (LApp _ _) _ eq = case eq of {}
stripDeadLamAtBetaJoin [] LY _ eq = case eq of {}
stripDeadLamAtBetaJoin [] (LProbe _) _ eq = case eq of {}
stripDeadLamAtBetaJoin (a : as) (LLam b) alt' eq = case Reveal (stripDeadLamAt (listLenNat as) b) Refl of
    Reveal (Just b') eqB -> case eqB of
        Refl -> case eq of
            Refl ->
                let stL = betaStepsAppL (betaStepsAppList (LApp (LLam b) a) (substL Zero a b) as (starSingle BetaRoot))
                    stR = betaStepsAppList (LApp (LLam b') a) (substL Zero a b') as (starSingle BetaRoot)
                 in case stripDeadLamAtBetaJoin as (substL Zero a b) (substL Zero a b') (stripDeadLamAtSubst (listLenNat as) Zero a b b' eqB) of
                        MkJoin jL jR -> MkJoin (starTrans stL jL) (starTrans stR jR)
    Reveal Nothing eqB -> case eqB of
        Refl -> case eq of {}
stripDeadLamAtBetaJoin (_ : _) (LVar _) _ eq = case eq of {}
stripDeadLamAtBetaJoin (_ : _) (LApp _ _) _ eq = case eq of {}
stripDeadLamAtBetaJoin (_ : _) LY _ eq = case eq of {}
stripDeadLamAtBetaJoin (_ : _) (LProbe _) _ eq = case eq of {}

-- | Pointwise 'PureLam' preservation for 'stripCaseRAlts'.
stripCaseRAltsPure ::
    foreach (ars :: List Nat) (alts :: List LTerm) (alts' :: List LTerm) ->
    stripCaseRAlts ars alts :~: Just alts' ->
    (foreach (i :: Nat) (a :: LTerm) -> Lookup alts i a -> PureLam a) ->
    foreach (j :: Nat) (a' :: LTerm) ->
    Lookup alts' j a' ->
    PureLam a'
stripCaseRAltsPure [] [] alts' eq _ _ _ l = case eq of
    Refl -> case l of {}
stripCaseRAltsPure (ar : ars) (alt : alts) alts' eq allP j a' l = case Reveal (stripDeadLamAt ar alt) Refl of
    Reveal Nothing eqH -> case eqH of
        Refl -> case eq of {}
    Reveal (Just alt') eqH -> case eqH of
        Refl -> case Reveal (stripCaseRAlts ars alts) Refl of
            Reveal Nothing eqT -> case eqT of
                Refl -> case eq of {}
            Reveal (Just rest') eqT -> case eqT of
                Refl -> case eq of
                    Refl -> case l of
                        LHere -> stripDeadLamAtPure ar alt alt' (allP Zero alt LHere) eqH
                        LThere l' -> case j of
                            Succ j' -> stripCaseRAltsPure ars alts rest' eqT (\k x lx -> allP (Succ k) x (LThere lx)) j' a' l'
stripCaseRAltsPure [] (_ : _) _ eq _ _ _ _ = case eq of {}
stripCaseRAltsPure (_ : _) [] _ eq _ _ _ _ = case eq of {}

-- | Pointwise 'NoProbeLam' preservation for 'stripCaseRAlts'.
stripCaseRAltsNoProbe ::
    foreach (ars :: List Nat) (alts :: List LTerm) (alts' :: List LTerm) ->
    stripCaseRAlts ars alts :~: Just alts' ->
    (foreach (i :: Nat) (a :: LTerm) -> Lookup alts i a -> NoProbeLam a) ->
    foreach (j :: Nat) (a' :: LTerm) ->
    Lookup alts' j a' ->
    NoProbeLam a'
stripCaseRAltsNoProbe [] [] alts' eq _ _ _ l = case eq of
    Refl -> case l of {}
stripCaseRAltsNoProbe (ar : ars) (alt : alts) alts' eq allP j a' l = case Reveal (stripDeadLamAt ar alt) Refl of
    Reveal Nothing eqH -> case eqH of
        Refl -> case eq of {}
    Reveal (Just alt') eqH -> case eqH of
        Refl -> case Reveal (stripCaseRAlts ars alts) Refl of
            Reveal Nothing eqT -> case eqT of
                Refl -> case eq of {}
            Reveal (Just rest') eqT -> case eqT of
                Refl -> case eq of
                    Refl -> case l of
                        LHere -> stripDeadLamAtNoProbe ar alt alt' (allP Zero alt LHere) eqH
                        LThere l' -> case j of
                            Succ j' -> stripCaseRAltsNoProbe ars alts rest' eqT (\k x lx -> allP (Succ k) x (LThere lx)) j' a' l'
stripCaseRAltsNoProbe [] (_ : _) _ eq _ _ _ _ = case eq of {}
stripCaseRAltsNoProbe (_ : _) [] _ eq _ _ _ _ = case eq of {}

-- | Applying @n@ nested lambdas to @n@ arguments performs parallel substitution in @n@ beta steps.
substLWrapLams ::
    foreach (n :: Nat) (c :: Nat) (s :: LTerm) (body :: LTerm) ->
    substL c s (wrapLams n body) :~: wrapLams n (substL (plus n c) (shiftLN n s) body)
substLWrapLams Zero _ _ _ = Refl
substLWrapLams (Succ n) c s body =
    case substLWrapLams n (Succ c) (shiftL Zero s) body of
        Refl -> case plusSuccR n c of
            Refl -> case shiftLNShiftLZero n s of
                Refl -> Refl

shiftLNShiftLZero :: foreach (n :: Nat) (s :: LTerm) -> shiftLN n (shiftL Zero s) :~: shiftLN (Succ n) s
shiftLNShiftLZero Zero _ = Refl
shiftLNShiftLZero (Succ n) s = case shiftLNShiftLZero n s of Refl -> Refl

appWrapLamsGenBeta ::
    foreach (n :: Nat) (es :: List LTerm) (body :: LTerm) (as :: List LTerm) ->
    Len as n ->
    BetaStepsTo
        (appList (wrapLams n (psubstL n es body)) as)
        (psubstL Zero (revAccL as es) body)
appWrapLamsGenBeta Zero _ _ [] LenNil = StarRefl
appWrapLamsGenBeta (Succ n) es body (a : as) (LenCons len) =
    case substLWrapLams n Zero a (psubstL (Succ n) es body) of
        Refl -> case plusZeroR n of
            Refl -> case psubstLCons n a es body of
                Refl ->
                    starTrans
                        (betaStepsAppList (LApp (LLam (wrapLams n (psubstL (Succ n) es body))) a) (substL Zero a (wrapLams n (psubstL (Succ n) es body))) as (starSingle BetaRoot))
                        (appWrapLamsGenBeta n (a : es) body as len)

appWrapLamsBeta ::
    foreach (n :: Nat) (body :: LTerm) (as :: List LTerm) ->
    Len as n ->
    BetaStepsTo (appList (wrapLams n body) as) (psubstL Zero (revL as) body)
appWrapLamsBeta n body as len = case psubstLNil n body of
    Refl -> appWrapLamsGenBeta n [] body as len

lookupToTailBeta :: foreach (xs :: List LTerm) (j :: Nat) (x :: LTerm) -> Lookup xs j x -> lookupTailL Zero xs j :~: x
lookupToTailBeta (_ : _) Zero _ LHere = Refl
lookupToTailBeta (_ : xs) (Succ j) x (LThere hit) = lookupToTailBeta xs j x hit

lookupTailRevAccBeta ::
    foreach (xs :: List LTerm) (acc :: List LTerm) (m :: Nat) (j :: Nat) (x :: LTerm) ->
    Len xs m ->
    Lookup acc j x ->
    lookupTailL Zero (revAccL xs acc) (plus m j) :~: x
lookupTailRevAccBeta [] acc Zero j x LenNil hit = lookupToTailBeta acc j x hit
lookupTailRevAccBeta (y : xs) acc (Succ m) j x (LenCons len) hit =
    case plusSuccR m j of
        Refl -> lookupTailRevAccBeta xs (y : acc) m (Succ j) x len (LThere hit)

lookupRevAccLBeta ::
    foreach (as :: List LTerm) (acc :: List LTerm) (n' :: Nat) (i :: Nat) (a :: LTerm) ->
    Len as (Succ n') ->
    Lookup as i a ->
    lookupTailL Zero (revAccL as acc) (subNat n' i) :~: a
lookupRevAccLBeta (a : xs) acc n' Zero _ (LenCons len) LHere =
    case plusZeroR n' of
        Refl -> lookupTailRevAccBeta xs (a : acc) n' Zero a len LHere
lookupRevAccLBeta (_ : xs) _ Zero (Succ _) _ (LenCons len) (LThere hit) = case len of
    LenNil -> case hit of {}
lookupRevAccLBeta (x : xs) acc (Succ n'') (Succ i) a (LenCons len) (LThere hit) =
    lookupRevAccLBeta xs (x : acc) n'' i a len hit

revAccLenBeta ::
    foreach (xs :: List LTerm) (acc :: List LTerm) (m :: Nat) (k :: Nat) ->
    Len xs m ->
    Len acc k ->
    Len (revAccL xs acc) (plus m k)
revAccLenBeta [] _ Zero _ LenNil lAcc = lAcc
revAccLenBeta (x : xs) acc (Succ m) k (LenCons lXs) lAcc =
    case plusSuccR m k of
        Refl -> revAccLenBeta xs (x : acc) m (Succ k) lXs (LenCons lAcc)

revLenBeta :: foreach (xs :: List LTerm) (m :: Nat) -> Len xs m -> Len (revL xs) m
revLenBeta xs m lenXs = case plusZeroR m of
    Refl -> revAccLenBeta xs [] m Zero lenXs LenNil

psubstLShiftLNListBeta ::
    foreach (es :: List LTerm) (m :: Nat) (args :: List LTerm) ->
    Len es m ->
    psubstLList Zero es (shiftLNList m args) :~: args
psubstLShiftLNListBeta _ _ [] _ = Refl
psubstLShiftLNListBeta es m (a : as) lenEs = case psubstLShiftLN es m a lenEs of
    Refl -> case psubstLShiftLNListBeta es m as lenEs of
        Refl -> Refl

scottCaseBeta ::
    foreach (n' :: Nat) (j :: Nat) (args :: List LTerm) (alts :: List LTerm) (alt :: LTerm) ->
    Len alts (Succ n') ->
    Lookup alts j alt ->
    BetaStepsTo (appList (scottCon (Succ n') j args) alts) (appList alt args)
scottCaseBeta n' j args alts alt len hit =
    case appWrapLamsBeta (Succ n') (appList (LVar (subNat n' j)) (shiftLNList (Succ n') args)) alts len of
        steps -> case psubstLAppList Zero (revL alts) (LVar (subNat n' j)) (shiftLNList (Succ n') args) of
            Refl -> case lookupRevAccLBeta alts [] n' j alt len hit of
                Refl -> case psubstLShiftLNListBeta (revL alts) (Succ n') args (revLenBeta alts (Succ n') len) of
                    Refl -> steps

lookupStripCaseR ::
    foreach (ars :: List Nat) (alts :: List LTerm) (alts' :: List LTerm) (j :: Nat) (ar :: Nat) (alt :: LTerm) (alt' :: LTerm) ->
    stripCaseRAlts ars alts :~: Just alts' ->
    Lookup ars j ar ->
    Lookup alts j alt ->
    Lookup alts' j alt' ->
    stripDeadLamAt ar alt :~: Just alt'
lookupStripCaseR (ar : ars) (alt : alts) alts' Zero _ _ _ eq LHere LHere l' =
    case Reveal (stripDeadLamAt ar alt) Refl of
        Reveal Nothing eqH -> case eqH of Refl -> case eq of {}
        Reveal (Just h') eqH -> case eqH of
            Refl -> case Reveal (stripCaseRAlts ars alts) Refl of
                Reveal Nothing eqT -> case eqT of Refl -> case eq of {}
                Reveal (Just rest') eqT -> case eqT of
                    Refl -> case eq of
                        Refl -> case l' of
                            LHere -> eqH
lookupStripCaseR (ar : ars) (alt : alts) alts' (Succ j) arJ altJ altJ' eq (LThere lAr) (LThere lAlt) l' =
    case Reveal (stripDeadLamAt ar alt) Refl of
        Reveal Nothing eqH -> case eqH of Refl -> case eq of {}
        Reveal (Just h') eqH -> case eqH of
            Refl -> case Reveal (stripCaseRAlts ars alts) Refl of
                Reveal Nothing eqT -> case eqT of Refl -> case eq of {}
                Reveal (Just rest') eqT -> case eqT of
                    Refl -> case eq of
                        Refl -> case l' of
                            LThere lAlt' -> lookupStripCaseR ars alts rest' j arJ altJ altJ' eqT lAr lAlt lAlt'
lookupStripCaseR [] _ _ _ _ _ _ _ lAr _ _ = case lAr of {}
lookupStripCaseR (_ : _) [] _ _ _ _ _ _ _ lAlt _ = case lAlt of {}

-- | On any Scott constructor value of tag @j@, stripped @RCase@ joins unstripped @RCaseR@ to the exact same term.
stripCaseRConJoin ::
    foreach (n' :: Nat) (j :: Nat) (args :: List LTerm) (ars :: List Nat) (alts :: List LTerm) (alts' :: List LTerm) (alt :: LTerm) (alt' :: LTerm) ->
    Len alts (Succ n') ->
    Len alts' (Succ n') ->
    Lookup ars j (listLenNat args) ->
    Lookup alts j alt ->
    Lookup alts' j alt' ->
    stripCaseRAlts ars alts :~: Just alts' ->
    Join BetaStep (LApp (appList (scottCon (Succ n') j args) alts) lId) (appList (scottCon (Succ n') j args) alts')
stripCaseRConJoin n' j args ars alts alts' alt alt' len1 len2 lAr lAlt lAlt' eqStrip =
    let stL = betaStepsAppL (scottCaseBeta n' j args alts alt len1 lAlt)
        stR = scottCaseBeta n' j args alts' alt' len2 lAlt'
        eqD = lookupStripCaseR ars alts alts' j (listLenNat args) alt alt' eqStrip lAr lAlt lAlt'
     in case stripDeadLamAtBetaJoin args alt alt' eqD of
            MkJoin jL jR -> MkJoin (starTrans stL jL) (starTrans stR jR)

-- ---------------------------------------------------------------------------
-- Part 4: Pass A — GADT Apart unreachability & type-directed superLower
-- ---------------------------------------------------------------------------

-- | Witness that a constructor telescope contains an 'SEq' slot whose endpoints are 'Apart' under @env@.
type HasApartEqSlot :: List Slot -> List Arg -> Type
data HasApartEqSlot slots env where
    ApartEqHere ::
        Apart (substParamsD Zero env l) (substParamsD Zero env rt) ->
        HasApartEqSlot (SEq (MkEqn l rt) : slots) env
    ApartEqSkipEx ::
        HasApartEqSlot slots (ArgTy (TVar Zero) : shiftArgs Zero env) ->
        HasApartEqSlot (SEx k : slots) env
    ApartEqSkipEq ::
        HasApartEqSlot slots (ArgCo (CoVar Zero) : shiftArgs Zero env) ->
        HasApartEqSlot (SEq eqn : slots) env
    ApartEqSkipEqR ::
        HasApartEqSlot slots (shiftArgs Zero env) ->
        HasApartEqSlot (SEqR eqn : slots) env
    ApartEqSkipSizeOrd ::
        HasApartEqSlot slots (shiftArgs Zero env) ->
        HasApartEqSlot (SSizeOrd rel s l rt : slots) env
    ApartEqSkipPrim ::
        HasApartEqSlot slots env ->
        HasApartEqSlot (SPrimField p : slots) env
    ApartEqSkipField ::
        HasApartEqSlot slots (ArgTy (TVar Zero) : shiftArgs Zero env) ->
        HasApartEqSlot (SField mp f : slots) env

-- | Decide whether any 'SEq' slot in @slots@ is provably 'Apart' under parameter environment @env@.
findApartEqSlot :: foreach (slots :: List Slot) (env :: List Arg) -> Maybe (HasApartEqSlot slots env)
findApartEqSlot [] _ = Nothing
findApartEqSlot (SEq (MkEqn l rt) : slots) env = case apartDec (substParamsD Zero env l) (substParamsD Zero env rt) of
    Just ap -> Just (ApartEqHere ap)
    Nothing -> case findApartEqSlot slots (ArgCo (CoVar Zero) : shiftArgs Zero env) of
        Just rest -> Just (ApartEqSkipEq rest)
        Nothing -> Nothing
findApartEqSlot (SEx _ : slots) env = case findApartEqSlot slots (ArgTy (TVar Zero) : shiftArgs Zero env) of
    Just rest -> Just (ApartEqSkipEx rest)
    Nothing -> Nothing
findApartEqSlot (SEqR _ : slots) env = case findApartEqSlot slots (shiftArgs Zero env) of
    Just rest -> Just (ApartEqSkipEqR rest)
    Nothing -> Nothing
findApartEqSlot (SSizeOrd _ _ _ _ : slots) env = case findApartEqSlot slots (shiftArgs Zero env) of
    Just rest -> Just (ApartEqSkipSizeOrd rest)
    Nothing -> Nothing
findApartEqSlot (SPrimField _ : slots) env = case findApartEqSlot slots env of
    Just rest -> Just (ApartEqSkipPrim rest)
    Nothing -> Nothing
findApartEqSlot (SField _ _ : slots) env = case findApartEqSlot slots (ArgTy (TVar Zero) : shiftArgs Zero env) of
    Just rest -> Just (ApartEqSkipField rest)
    Nothing -> Nothing

shiftUnreflectReflect ::
    foreach (c :: Nat) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    unreflect (reflect (shiftE c e0)) :~: shiftE c e0
shiftUnreflectReflect c e0 ur =
    case shiftReflect c e0 of
        Refl -> case shiftUnreflect c (reflect e0) of
            Refl -> case ur of
                Refl -> Refl

-- | Push a coherent replacement through a 'HasApartEqSlot' witness using 'apartSubst' and 'substParamsDUTy'.
apartSlotSubstCoherent ::
    foreach (slots :: List Slot) (env :: List Arg) (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    HasApartEqSlot slots env ->
    HasApartEqSlot slots (substArgs c (cohEvidence k0 e0) env)
apartSlotSubstCoherent (SEq (MkEqn l rt) : _) env c k0 e0 ur (ApartEqHere ap) =
    case substParamsDUTy Zero c k0 e0 ur env l of
        Refl -> case substParamsDUTy Zero c k0 e0 ur env rt of
            Refl -> ApartEqHere (apartSubst @c @(cohEvidence k0 e0) ap)
apartSlotSubstCoherent (SEx _ : slots) env c k0 e0 ur (ApartEqSkipEx rest) =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> ApartEqSkipEx (apartSlotSubstCoherent slots (ArgTy (TVar Zero) : shiftArgs Zero env) (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUnreflectReflect Zero e0 ur) rest)
apartSlotSubstCoherent (SEq _ : slots) env c k0 e0 ur (ApartEqSkipEq rest) =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> ApartEqSkipEq (apartSlotSubstCoherent slots (ArgCo (CoVar Zero) : shiftArgs Zero env) (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUnreflectReflect Zero e0 ur) rest)
apartSlotSubstCoherent (SEqR _ : slots) env c k0 e0 ur (ApartEqSkipEqR rest) =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> ApartEqSkipEqR (apartSlotSubstCoherent slots (shiftArgs Zero env) (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUnreflectReflect Zero e0 ur) rest)
apartSlotSubstCoherent (SSizeOrd _ _ _ _ : slots) env c k0 e0 ur (ApartEqSkipSizeOrd rest) =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> ApartEqSkipSizeOrd (apartSlotSubstCoherent slots (shiftArgs Zero env) (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUnreflectReflect Zero e0 ur) rest)
apartSlotSubstCoherent (SPrimField _ : slots) env c k0 e0 ur (ApartEqSkipPrim rest) =
    ApartEqSkipPrim (apartSlotSubstCoherent slots env c k0 e0 ur rest)
apartSlotSubstCoherent (SField _ _ : slots) env c k0 e0 ur (ApartEqSkipField rest) =
    case shiftCohEvidence Zero k0 e0 of
        Refl -> case shiftSubstArgs Zero c LEZero (cohEvidence k0 e0) env of
            Refl -> ApartEqSkipField (apartSlotSubstCoherent slots (ArgTy (TVar Zero) : shiftArgs Zero env) (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUnreflectReflect Zero e0 ur) rest)

{- | Unreachability of an 'Apart'-refuted GADT constructor branch:
no closed 'SlotsOk' constructor argument pack can satisfy an 'SEq' slot
whose endpoints are 'Apart' under @env@. Proved via 'apartSubst',
'substParamsDUTy', and 'absurdClosed'.
-}
apartBranchUnreachable ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    HasApartEqSlot slots env ->
    SlotsOk sig [] slots xs kos es env ->
    Void
apartBranchUnreachable sig ws (SEq _ : _) _ (RANom ko : _) _ _ (ApartEqHere ap) (SlotsEq dco _) =
    absurdClosed sig ws ko dco ap
apartBranchUnreachable sig ws (SEx _ : slots) (x : xs) kos es env (ApartEqSkipEx rest) (SlotsEx kx ok) =
    case kindedCanon x kx of
        eqX ->
            let ur = case eqX of Refl -> Refl
                sub = apartSlotSubstCoherent slots (ArgTy (TVar Zero) : shiftArgs Zero env) Zero (RANom (CoRefl x)) (unreflect x) ur rest
             in case eqX of
                    Refl -> case substShiftArgs Zero (cohEvidence (RANom (CoRefl x)) (unreflect x)) env of
                        Refl -> apartBranchUnreachable sig ws slots xs kos es (ArgTy x : env) sub ok
apartBranchUnreachable sig ws (SEq _ : slots) xs (RANom ko : kos) es env (ApartEqSkipEq rest) (SlotsEq _ ok) =
    let sub = apartSlotSubstCoherent slots (ArgCo (CoVar Zero) : shiftArgs Zero env) Zero (RANom ko) (EMatch Matchable) Refl rest
     in case substShiftArgs Zero (cohEvidence (RANom ko) (EMatch Matchable)) env of
            Refl -> apartBranchUnreachable sig ws slots xs kos es (ArgCo ko : env) sub ok
apartBranchUnreachable sig ws (SEqR _ : slots) xs (RARep _ : kos) es env (ApartEqSkipEqR rest) (SlotsEqR _ ok) =
    let sub = apartSlotSubstCoherent slots (shiftArgs Zero env) Zero (RANom (CoRefl (TCon Zero))) (EMatch Matchable) Refl rest
     in case substShiftArgs Zero (cohEvidence (RANom (CoRefl (TCon Zero))) (EMatch Matchable)) env of
            Refl -> apartBranchUnreachable sig ws slots xs kos es env sub ok
apartBranchUnreachable sig ws (SSizeOrd _ _ _ _ : slots) xs (RASizeOrd _ : kos) es env (ApartEqSkipSizeOrd rest) (SlotsSizeOrd _ ok) =
    let sub = apartSlotSubstCoherent slots (shiftArgs Zero env) Zero (RANom (CoRefl (TCon Zero))) (EMatch Matchable) Refl rest
     in case substShiftArgs Zero (cohEvidence (RANom (CoRefl (TCon Zero))) (EMatch Matchable)) env of
            Refl -> apartBranchUnreachable sig ws slots xs kos es env sub ok
apartBranchUnreachable sig ws (SPrimField _ : slots) xs kos (_ : es) env (ApartEqSkipPrim rest) (SlotsPrim _ ok) =
    apartBranchUnreachable sig ws slots xs kos es env rest ok
apartBranchUnreachable sig ws (SField _ _ : slots) xs kos (e : es) env (ApartEqSkipField rest) (SlotsField de ok) =
    let ur = typedCanon sig e de
        sub = apartSlotSubstCoherent slots (ArgTy (TVar Zero) : shiftArgs Zero env) Zero (RANom (CoRefl (reflect e))) e ur rest
     in case substShiftArgs Zero (cohEvidence (RANom (CoRefl (reflect e))) e) env of
            Refl -> apartBranchUnreachable sig ws slots xs kos es (ArgTy (reflect e) : env) sub ok

-- | A lowered 'LTerm' bundled with its probe-free invariant 'NoProbeLam'.
data LoweredTerm where
    MkLoweredTerm :: Is (t :: LTerm) -> NoProbeLam t -> LoweredTerm

-- | A lowered list of 'LTerm's bundled with elementwise 'NoProbeLams'.
data LoweredTerms where
    MkLoweredTerms :: Is (ts :: List LTerm) -> NoProbeLams ts -> LoweredTerms

-- | Lowered retained-match alternatives with constructor arities and 'NoProbeLams'.
data LoweredRAlts where
    MkLoweredRAlts :: List Nat -> Is (ts :: List LTerm) -> NoProbeLams ts -> LoweredRAlts

noProbeShiftLocal :: foreach (c :: Nat) (t :: LTerm) -> NoProbeLam t -> NoProbeLam (shiftL c t)
noProbeShiftLocal _ (LVar _) NPLVar = NPLVar
noProbeShiftLocal c (LLam b) (NPLLam nb) = NPLLam (noProbeShiftLocal (Succ c) b nb)
noProbeShiftLocal c (LApp f a) (NPLApp nf na) = NPLApp (noProbeShiftLocal c f nf) (noProbeShiftLocal c a na)
noProbeShiftLocal _ LY NPLY = NPLY

noProbeShiftNLocal :: foreach (n :: Nat) (t :: LTerm) -> NoProbeLam t -> NoProbeLam (shiftLN n t)
noProbeShiftNLocal Zero _ nt = nt
noProbeShiftNLocal (Succ n) t nt = noProbeShiftLocal Zero (shiftLN n t) (noProbeShiftNLocal n t nt)

noProbeShiftNListLocal :: foreach (n :: Nat) (ts :: List LTerm) -> NoProbeLams ts -> NoProbeLams (shiftLNList n ts)
noProbeShiftNListLocal _ [] NPLNil = NPLNil
noProbeShiftNListLocal n (t : ts) (NPLCons nt nts) = NPLCons (noProbeShiftNLocal n t nt) (noProbeShiftNListLocal n ts nts)

noProbeWrapLamsLocal :: foreach (n :: Nat) -> NoProbeLam b -> NoProbeLam (wrapLams n b)
noProbeWrapLamsLocal Zero nb = nb
noProbeWrapLamsLocal (Succ n) nb = NPLLam (noProbeWrapLamsLocal n nb)

noProbeAppListLocal :: foreach (f :: LTerm) (as :: List LTerm) -> NoProbeLam f -> NoProbeLams as -> NoProbeLam (appList f as)
noProbeAppListLocal _ [] nf NPLNil = nf
noProbeAppListLocal f (a : as) nf (NPLCons na nas) = noProbeAppListLocal (LApp f a) as (NPLApp nf na) nas

lookupNoProbeLams :: foreach (ts :: List LTerm) (i :: Nat) (t :: LTerm) -> NoProbeLams ts -> Lookup ts i t -> NoProbeLam t
lookupNoProbeLams [] _ _ NPLNil l = case l of {}
lookupNoProbeLams (_ : _) Zero _ (NPLCons nt _) LHere = nt
lookupNoProbeLams (_ : ts) (Succ i) t (NPLCons _ nts) (LThere l) = lookupNoProbeLams ts i t nts l

noProbeLamsFromLookup ::
    foreach (ts :: List LTerm) ->
    (foreach (i :: Nat) (t :: LTerm) -> Lookup ts i t -> NoProbeLam t) ->
    NoProbeLams ts
noProbeLamsFromLookup [] _ = NPLNil
noProbeLamsFromLookup (t : ts) f = NPLCons (f Zero t LHere) (noProbeLamsFromLookup ts (\i x l -> f (Succ i) x (LThere l)))

noProbeScottConLocal :: foreach (n :: Nat) (i :: Nat) (args :: List LTerm) -> NoProbeLams args -> NoProbeLam (scottCon n i args)
noProbeScottConLocal Zero _ _ _ = NPLLam NPLVar
noProbeScottConLocal (Succ n') i args nargs =
    noProbeWrapLamsLocal
        (Succ n')
        (noProbeAppListLocal (LVar (subNat n' i)) (shiftLNList (Succ n') args) NPLVar (noProbeShiftNListLocal (Succ n') args nargs))

noProbeId :: NoProbeLam lId
noProbeId = NPLLam NPLVar

noProbeDeadBranch :: foreach (depth :: Nat) -> NoProbeLam (deadBranchTerm depth)
noProbeDeadBranch depth = pureLamToNoProbe (deadBranchTermPure depth)

-- | Type-directed superoptimizing lowering producing an 'LTerm' together with its 'NoProbeLam' invariant.
superLowerVerified ::
    forall ty.
    foreach (sig :: Sig) (g :: List Entry) (depth :: Nat) (e :: Expr) ->
    HasType sig g e ty ->
    LoweredTerm
superLowerVerified sig g depth e d = case e of
    ELam _ _ a b -> case d of
        TyLam _ _ db _ -> case superLowerVerified sig (ETerm a : g) (Succ depth) b db of
            MkLoweredTerm (Is bL) nb -> MkLoweredTerm (Is (LLam bL)) (NPLLam nb)
    ELamR _ _ _ a b -> case d of
        TyLamR _ _ _ db -> case superLowerVerified sig (ERet a : g) (Succ depth) b db of
            MkLoweredTerm (Is bL) nb -> MkLoweredTerm (Is (LLam bL)) (NPLLam nb)
    EApp f a -> case d of
        TyApp df da -> case superLowerVerified sig g depth f df of
            MkLoweredTerm (Is fL) nf -> case superLowerVerified sig g depth a da of
                MkLoweredTerm (Is aL) na -> MkLoweredTerm (Is (LApp fL aL)) (NPLApp nf na)
        TyAppR df da -> case superLowerVerified sig g depth f df of
            MkLoweredTerm (Is fL) nf -> case superLowerVerified sig g depth a da of
                MkLoweredTerm (Is aL) na -> MkLoweredTerm (Is (LApp fL aL)) (NPLApp nf na)
    ETLam _ k b -> case d of
        TyTLam _ _ db -> case superLowerVerified sig (EType k : g) (Succ depth) b db of
            MkLoweredTerm (Is bL) nb -> MkLoweredTerm (Is (LLam bL)) (NPLLam nb)
    ETApp f _ -> case d of
        TyTApp df _ -> case superLowerVerified sig g depth f df of
            MkLoweredTerm (Is fL) nf -> MkLoweredTerm (Is (LApp fL lId)) (NPLApp nf noProbeId)
    ECoLam t1 t2 b -> case d of
        TyCoLam _ _ _ db -> case superLowerVerified sig (ECoer t1 t2 : g) (Succ depth) b db of
            MkLoweredTerm (Is bL) nb -> MkLoweredTerm (Is (LLam bL)) (NPLLam nb)
    ECoLamR t1 t2 b -> case d of
        TyCoLamR _ _ _ db -> case superLowerVerified sig (ECoerR t1 t2 : g) (Succ depth) b db of
            MkLoweredTerm (Is bL) nb -> MkLoweredTerm (Is (LLam bL)) (NPLLam nb)
    ECoApp f _ -> case d of
        TyCoApp df _ -> case superLowerVerified sig g depth f df of
            MkLoweredTerm (Is fL) nf -> MkLoweredTerm (Is (LApp fL lId)) (NPLApp nf noProbeId)
    ECoAppR f _ -> case d of
        TyCoAppR df _ -> case superLowerVerified sig g depth f df of
            MkLoweredTerm (Is fL) nf -> MkLoweredTerm (Is (LApp fL lId)) (NPLApp nf noProbeId)
    ECast x _ -> case d of
        TyCast de _ _ -> superLowerVerified sig g depth x de
        TyCastPrim de _ -> superLowerVerified sig g depth x de
    ECastR x _ -> case d of
        TyCastR de _ _ -> superLowerVerified sig g depth x de
        TyCastRPrim de _ -> superLowerVerified sig g depth x de
    ESubMult x _ -> case d of
        TySubMult de _ -> superLowerVerified sig g depth x de
    EPack _ _ x -> case d of
        TyPack _ _ de -> superLowerVerified sig g depth x de
    ECon dCon iCon _ _ _ _ es -> case d of
        TyCon _ _ _ slotsOk -> case superLowerSlots sig g depth es slotsOk of
            MkLoweredTerms (Is argsL) nArgs ->
                MkLoweredTerm
                    (Is (scottCon (conCount sig (Succ dCon)) iCon argsL))
                    (noProbeScottConLocal (conCount sig (Succ dCon)) iCon argsL nArgs)
    ECaseMatch scr _ mArm uArm -> case d of
        TyCaseMatch de _ dm du -> case superLowerVerified sig g depth scr de of
            MkLoweredTerm (Is scrL) nScr -> case superLowerVerified sig g depth mArm dm of
                MkLoweredTerm (Is mL) nM -> case superLowerVerified sig g depth uArm du of
                    MkLoweredTerm (Is uL) nU ->
                        MkLoweredTerm (Is (LApp (LApp scrL mL) uL)) (NPLApp (NPLApp nScr nM) nU)
    ECase _ scr _ as -> case d of
        TyCase _ de ld ka _ alts -> case superLowerVerified sig g depth scr de of
            MkLoweredTerm (Is scrL) nScr -> case algConsVal sig ld of
                Is cs -> case applyArgsSplit (typeOfD sig g scr de) ka of
                    Is2 _ ts -> case superLowerAltsVerified sig g depth as cs ts alts of
                        MkLoweredTerms (Is asL) nAs ->
                            MkLoweredTerm (Is (appList scrL asL)) (noProbeAppListLocal scrL asL nScr nAs)
    ECaseR _ _ scr _ _ as -> case d of
        TyCaseR _ de _ _ ld _ _ altsR -> case superLowerVerified sig g depth scr de of
            MkLoweredTerm (Is scrL) nScr -> case algConsVal sig ld of
                Is cs -> case superLowerRAltsVerified sig g depth as cs altsR of
                    MkLoweredRAlts ars (Is asL) nAs -> case Reveal (stripCaseRAlts ars asL) Refl of
                        Reveal (Just stripped) eqStrip ->
                            MkLoweredTerm
                                (Is (appList scrL stripped))
                                ( noProbeAppListLocal
                                    scrL
                                    stripped
                                    nScr
                                    ( noProbeLamsFromLookup
                                        stripped
                                        (stripCaseRAltsNoProbe ars asL stripped eqStrip (\i a l -> lookupNoProbeLams asL i a nAs l))
                                    )
                                )
                        Reveal Nothing _ ->
                            MkLoweredTerm
                                (Is (LApp (appList scrL asL) lId))
                                (NPLApp (noProbeAppListLocal scrL asL nScr nAs) noProbeId)
    ELet _ a rhs body -> case d of
        TyLet _ _ de db _ _ -> case superLowerVerified sig g depth rhs de of
            MkLoweredTerm (Is rhsL) nRhs -> case superLowerVerified sig (ETerm a : g) (Succ depth) body db of
                MkLoweredTerm (Is bodyL) nBody ->
                    MkLoweredTerm (Is (LApp (LLam bodyL) rhsL)) (NPLApp (NPLLam nBody) nRhs)
    EFix a body -> case d of
        TyFix _ db -> case superLowerVerified sig (ETerm a : g) (Succ depth) body db of
            MkLoweredTerm (Is bodyL) nBody ->
                MkLoweredTerm (Is (LApp LY (LLam bodyL))) (NPLApp NPLY (NPLLam nBody))
    EAbsurd _ _ -> MkLoweredTerm (Is (deadBranchTerm depth)) (noProbeDeadBranch depth)
    _ -> MkLoweredTerm (Is (rtermToLam sig (eraseTerm e))) (rtermToLamNoProbe sig (eraseTerm e))

superLowerSlots ::
    forall slots xs kos env.
    foreach (sig :: Sig) (g :: List Entry) (depth :: Nat) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    LoweredTerms
superLowerSlots _ _ _ [] SlotsNil = MkLoweredTerms (Is []) NPLNil
superLowerSlots sig g depth es (SlotsEx _ rest) = case superLowerSlots sig g depth es rest of
    MkLoweredTerms (Is rs) nrs -> MkLoweredTerms (Is (lId : rs)) (NPLCons noProbeId nrs)
superLowerSlots sig g depth es (SlotsEq _ rest) = case superLowerSlots sig g depth es rest of
    MkLoweredTerms (Is rs) nrs -> MkLoweredTerms (Is (lId : rs)) (NPLCons noProbeId nrs)
superLowerSlots sig g depth es (SlotsEqR _ rest) = case superLowerSlots sig g depth es rest of
    MkLoweredTerms (Is rs) nrs -> MkLoweredTerms (Is (lId : rs)) (NPLCons noProbeId nrs)
superLowerSlots sig g depth es (SlotsSizeOrd _ rest) = case superLowerSlots sig g depth es rest of
    MkLoweredTerms (Is rs) nrs -> MkLoweredTerms (Is (lId : rs)) (NPLCons noProbeId nrs)
superLowerSlots sig g depth (e : es) (SlotsPrim de rest) = case superLowerVerified sig g depth e de of
    MkLoweredTerm (Is eL) ne -> case superLowerSlots sig g depth es rest of
        MkLoweredTerms (Is rs) nrs ->
            MkLoweredTerms (Is (LLam (shiftL Zero eL) : rs)) (NPLCons (NPLLam (noProbeShiftLocal Zero eL ne)) nrs)
superLowerSlots sig g depth (e : es) (SlotsField de rest) = case superLowerVerified sig g depth e de of
    MkLoweredTerm (Is eL) ne -> case superLowerSlots sig g depth es rest of
        MkLoweredTerms (Is rs) nrs -> MkLoweredTerms (Is (eL : rs)) (NPLCons ne nrs)

superLowerAltsVerified ::
    forall q r.
    foreach (sig :: Sig) (g :: List Entry) (depth :: Nat) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) ->
    AltsOk sig g q alts cs ts r ->
    LoweredTerms
superLowerAltsVerified _ _ _ [] [] _ AltsNil = MkLoweredTerms (Is []) NPLNil
superLowerAltsVerified sig g depth (alt : alts) (MkCon slots : cs) ts (AltsCons _ da rest) =
    case superLowerAltsVerified sig g depth alts cs ts rest of
        MkLoweredTerms (Is asL) nAs -> case findApartEqSlot slots (tyArgs (revTys ts)) of
            Just _ -> MkLoweredTerms (Is (deadBranchTerm depth : asL)) (NPLCons (noProbeDeadBranch depth) nAs)
            Nothing -> case superLowerVerified sig g depth alt da of
                MkLoweredTerm (Is aL) nA -> MkLoweredTerms (Is (aL : asL)) (NPLCons nA nAs)

superLowerRAltsVerified ::
    forall q ts i d j r.
    foreach (sig :: Sig) (g :: List Entry) (depth :: Nat) (alts :: List Expr) (cs :: List Con) ->
    AltsROk sig g q alts cs ts i d j r ->
    LoweredRAlts
superLowerRAltsVerified _ _ _ [] [] AltsRNil = MkLoweredRAlts [] (Is []) NPLNil
superLowerRAltsVerified sig g depth (alt : alts) (MkCon _ : cs) (AltsRCons fo _ da rest) =
    case superLowerRAltsVerified sig g depth alts cs rest of
        MkLoweredRAlts ars (Is asL) nAs -> case superLowerVerified sig g depth alt da of
            MkLoweredTerm (Is aL) nA -> MkLoweredRAlts (fieldsOfLen fo : ars) (Is (aL : asL)) (NPLCons nA nAs)

-- | Type-directed superoptimizing lowering from a 'HasType' derivation directly to 'LTerm'.
superLower ::
    forall ty.
    foreach (sig :: Sig) (g :: List Entry) (depth :: Nat) (e :: Expr) ->
    HasType sig g e ty ->
    LTerm
superLower sig g depth e d = case superLowerVerified sig g depth e d of
    MkLoweredTerm (Is t) _ -> t

-- | Lower ordinary case alternatives, collapsing 'Apart'-unreachable GADT branches to 'deadBranchTerm depth'.
superLowerAlts ::
    forall q r.
    foreach (sig :: Sig) (g :: List Entry) (depth :: Nat) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) ->
    AltsOk sig g q alts cs ts r ->
    List LTerm
superLowerAlts sig g depth alts cs ts altsOk = case superLowerAltsVerified sig g depth alts cs ts altsOk of
    MkLoweredTerms (Is tsL) _ -> tsL

-- | Lower retained-match alternatives and collect each constructor's field arity for Pass D1.
superLowerRAlts ::
    forall q ts i d j r.
    foreach (sig :: Sig) (g :: List Entry) (depth :: Nat) (alts :: List Expr) (cs :: List Con) ->
    AltsROk sig g q alts cs ts i d j r ->
    Tuple2 (List Nat) (List LTerm)
superLowerRAlts sig g depth alts cs altsR = case superLowerRAltsVerified sig g depth alts cs altsR of
    MkLoweredRAlts ars (Is asL) _ -> (ars, asL)

fieldsOfLen :: FieldsOf slots mpis fs -> Nat
fieldsOfLen FieldsOfNil = Zero
fieldsOfLen (FieldsOfCons rest) = Succ (fieldsOfLen rest)

-- ---------------------------------------------------------------------------
-- Part 5: End-to-end superoptimized BLC adequacy, monotonicity, and round-trip
-- ---------------------------------------------------------------------------

-- | 'superoptBLCWithPlan' always produces a 'PureLam' term from any probe-free 'LTerm'.
superoptBLCWithPlanPure ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    NoProbeLam t ->
    PureLam (superoptBLCWithPlan plan t)
superoptBLCWithPlanPure plan t nt =
    let mid = optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam t)
        base = hoistDup mid
        pBase = hoistDupPure mid (optLamIterPure (Succ (Succ (Succ (Succ Zero)))) (elimYLam t) (elimYLamPure nt))
        hoisted = hoistDup (applyHoistPlan plan base)
        pHoisted = hoistDupPure (applyHoistPlan plan base) (applyHoistPlanPure plan base pBase)
     in case Reveal (ltNatBool (blcBitLen hoisted) (blcBitLen base)) Refl of
            Reveal True eqLt -> case eqLt of Refl -> pHoisted
            Reveal False eqLt -> case eqLt of Refl -> pBase

-- | 'superoptBLCWithPlan' is beta-joinable with @elimYLam t@ for any untrusted 'HoistPlan'.
superoptBLCWithPlanJoin ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    Join BetaStep (elimYLam t) (superoptBLCWithPlan plan t)
superoptBLCWithPlanJoin plan t =
    let e0 = elimYLam t
        mid = optLamIter (Succ (Succ (Succ (Succ Zero)))) e0
        base = hoistDup mid
        hoisted = hoistDup (applyHoistPlan plan base)
        jBase = blcOptJoin (Succ (Succ (Succ (Succ Zero)))) e0
     in case Reveal (ltNatBool (blcBitLen hoisted) (blcBitLen base)) Refl of
            Reveal True eqLt -> case eqLt of
                Refl ->
                    let backToBase = starTrans (hoistDupSound (applyHoistPlan plan base)) (applyHoistPlanSound plan base)
                        backToMid = starTrans backToBase (hoistDupSound mid)
                     in MkJoin (optLamIterSound (Succ (Succ (Succ (Succ Zero)))) e0) backToMid
            Reveal False eqLt -> case eqLt of
                Refl -> jBase

-- | 'superoptBLCWithPlan' never increases BLC bit length relative to standard 'BLC-opt'.
superoptBLCWithPlanMono ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    LE
        (blcBitLen (superoptBLCWithPlan plan t))
        (blcBitLen (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam t))))
superoptBLCWithPlanMono plan t =
    let base = hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam t))
        hoisted = hoistDup (applyHoistPlan plan base)
     in chooseSmallerMono base hoisted

-- | Every superoptimized BLC term round-trips losslessly through 'encodeBLC' / 'decodeBLC'.
superoptBLCWithPlanRoundTrip ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    NoProbeLam t ->
    decodeBLC (encodeBLC (superoptBLCWithPlan plan t)) :~: Just (superoptBLCWithPlan plan t)
superoptBLCWithPlanRoundTrip plan t nt =
    blcRoundTrip (superoptBLCWithPlan plan t) (superoptBLCWithPlanPure plan t nt)

{- | End-to-end Dependent Core -> superoptimized BLC operational adequacy for
any untrusted 'HoistPlan'.
-}
typedStepsToSuperoptBLC ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (plan :: HoistPlan) (e :: Expr) (e' :: Expr) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig [] e e' ->
    Join BetaStep (superoptBLCWithPlan plan (rtermToLam sig (eraseTerm e))) (elimYLam (rtermToLam sig (eraseTerm e')))
typedStepsToSuperoptBLC sig ws plan e e' d pe steps =
    let base = elimYLam (rtermToLam sig (eraseTerm e))
     in joinTransBeta
            base
            (joinSymBeta (superoptBLCWithPlanJoin plan (rtermToLam sig (eraseTerm e))))
            (typedStepsToBLC sig ws e e' d pe steps)

-- | Self-contained proof-carrying BLC superoptimization certificate.
type VerifiedSuperoptBLC :: LTerm -> Type
data VerifiedSuperoptBLC base where
    MkVerifiedSuperoptBLC ::
        Is (opt :: LTerm) ->
        PureLam opt ->
        Join BetaStep (elimYLam base) opt ->
        LE (blcBitLen opt) (blcBitLen (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam base)))) ->
        decodeBLC (encodeBLC opt) :~: Just opt ->
        VerifiedSuperoptBLC base

-- | Run 'superoptBLCWithPlan' and package all four machine-checked proofs.
verifySuperoptBLCWithPlan ::
    foreach (plan :: HoistPlan) (t :: LTerm) ->
    NoProbeLam t ->
    VerifiedSuperoptBLC t
verifySuperoptBLCWithPlan plan t nt =
    MkVerifiedSuperoptBLC
        (Is (superoptBLCWithPlan plan t))
        (superoptBLCWithPlanPure plan t nt)
        (superoptBLCWithPlanJoin plan t)
        (superoptBLCWithPlanMono plan t)
        (superoptBLCWithPlanRoundTrip plan t nt)
