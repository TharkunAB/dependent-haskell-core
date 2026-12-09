{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Reducibility of a closed fixed point of recursor shape over a Peano
datatype (PLAN.md, Slice 15, D1, step 1a).

See Note [Recursor-shaped fixed points over Peano data].
-}
module DHCore.Dep.Logical.FixNat (
    -- * Syntax
    NatDecl,
    NatCodes,
    natStepBody (..),
    natCase (..),
    natLam (..),
    natFix (..),
    LamB (..),
    lamsE (..),
    shiftLamBs (..),
    lamsLen (..),
    skArrs (..),
    appSL (..),
    natCaseN (..),
    natFixN (..),
    substLamBs (..),
    telLift (..),
    arrsTy (..),
    telCtx (..),
    shiftCbs (..),
    substCbs (..),
    telK (..),
    telE (..),
    telH (..),

    -- * Hypotheses
    NatZeroHyp,
    NatSuccHyp,
    TelLeaf (..),
    TelRed (..),
    NatZeroHypN,
    NatSuccHypN,

    -- * Lemmas
    natCodes (..),
    natStepEq (..),
    NatForced (..),
    forceNat (..),
    wrapCV (..),
    natInd (..),
    fixNatRed (..),
    lamsRed (..),
    closeEAtInstTmE (..),
    atPosW (..),
    atPosF (..),
    fxDropE (..),
    fxDropT (..),
    closeNatCaseN (..),
    natStepEqN (..),
    transTel (..),
    fixNatRedN (..),

    -- * Syntax operations on recursor-shaped fixed points
    lamsLenSucc (..),
    lamsLenPlus (..),
    lamsLenMono (..),
    lamsLenShift (..),
    lamsLenSubst (..),
    lamsLenClose (..),
    lamsLenTelLift (..),
    lamsLenShiftCbs (..),
    lamsLenSubstCbs (..),
    telCoh (..),
    shiftReplNSucc (..),
    shiftReplLow (..),
    shiftCohN (..),
    closeLamBs (..),
    shiftLamsE (..),
    substLamsE (..),
    shiftShiftLamBs (..),
    shiftSubstLamBs (..),
    shiftNatCaseN (..),
    substNatCaseN (..),
    shiftNatFixN (..),
    substNatFixN (..),
    insTerm (..),
    telIns (..),
    shiftTyNComm (..),
    telLiftShift (..),
    arrsTyShift (..),
    substTyNComm (..),
    telLiftSubst (..),
    arrsTySubst (..),
    closeCbs (..),
    closeTAtUnmatchable (..),
    closeTyNComm (..),
    telLiftClose (..),
    arrsTyClose (..),

    -- * Closing, skeletons and kinds for the closed fundamental theorem
    closeTAtAppendShift (..),
    closeTAtShiftNCancel (..),
    closeEAtAppend (..),
    closeTAtTCon (..),
    skel0Arr (..),
    skels (..),
    skelArrsTy (..),
    arrDomKind (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Insert (..), Is (..))
import DHCore.Dep.Ends (conPushTy (..))
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Lemmas (shiftInstE, shiftShiftE, shiftShiftRepl, shiftShiftTy, shiftSubstE, shiftSubstTy, substShiftE, substShiftTy, substSubstE)
import DHCore.Dep.Logical.FixNatSyntax (
    LamB (..),
    NatDecl,
    arrsTy (..),
    lamsE (..),
    lamsLen (..),
    natCase (..),
    natCaseN (..),
    natFix (..),
    natFixN (..),
    natLam (..),
    natStepBody (..),
    shiftCbs (..),
    shiftLamBs (..),
    substCbs (..),
    substLamBs (..),
    telCtx (..),
    telE (..),
    telH (..),
    telK (..),
    telLift (..),
 )
import DHCore.Dep.Logical.NbE (
    ArrVal (..),
    CastStack (..),
    ClosedSteps,
    ConVal (..),
    DummyK,
    InterpFields (..),
    InterpPos (..),
    MuData (..),
    Red0,
    RedArr (..),
    SubList (..),
    closeEAt (..),
    closeEAtApp (..),
    closeEAtCase (..),
    closeEAtLam (..),
    closeEAtShift (..),
    closeEAtVarZero (..),
    closeEsAtCons (..),
    closeEsAtNil (..),
    closeTAt (..),
    closeTAtArr (..),
    closeTAtShift (..),
    liftCastNonCast (..),
    liftCastRNonCast (..),
    ncsToSteps (..),
    ncsTrans (..),
    preserveSteps (..),
    red0Expand (..),
    shiftEN (..),
    shiftRArgN (..),
    stepsCaseScrut (..),
    stepsSingle (..),
    stepsTrans (..),
    tConAppAbsurd (..),
    wrapCS (..),
 )
import DHCore.Dep.Logical.Skeleton (
    PosCode (..),
    SkelTy (..),
    declCodes (..),
    lenSig (..),
    lookupDeclAtSound (..),
    skel0 (..),
    skelUWithDropShift,
 )
import DHCore.Dep.Logical.SubAction (lenSL (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalKind (..), LogicalRuntimeType (..))
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Reflect (shiftCohEvidence, shiftReflect)
import DHCore.Dep.Sig (
    AlgEq (..),
    Lookup (..),
    RoleTable,
    Sig,
    Slot (..),
    lookupAlgInd,
    lookupAlgUnique,
 )
import DHCore.Dep.Step (
    CastRValue (..),
    Eq2 (..),
    Star (..),
    Step (..),
    Value (..),
    rcoUnique,
    valueNoStep,
 )
import DHCore.Dep.StepLemmas (substReflect)
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    Repl,
    SlotTag (..),
    TermMode (..),
    Ty (..),
    cohEvidence (..),
    shiftE (..),
    shiftRArg (..),
    shiftRepl (..),
    shiftReplN (..),
    shiftTy (..),
    shiftTyN (..),
    substE (..),
    substParams (..),
    substRepl (..),
    substTy (..),
    termRepl (..),
 )
import DHCore.Dep.Typing (
    Entry (..),
    HasType (..),
    NonCastSteps (..),
    RCoHas (..),
    SlotsOk (..),
    WfSig,
 )
import Data.Kind (Type)
import Data.List.Thinning.Dependent (shiftVarLtE, thickLtE)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (eqNatRefl, leRefl, leSuccR, plusSucc, plusZero)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Recursor-shaped fixed points over Peano data]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
PLAN.md, Slice 15, D1, admits a fixed point of recursor shape into the
logical fragment. This module proves its semantic part for one leading
lambda ('natFix'):

    EFix a (ELam tm mp (TCon d) (ECase q (EVar 0) r [shiftE 1 z, ELam tm2 mp2 a2 t]))

The datatype @d@ is a Peano datatype ('NatDecl'): it has no parameters, a
nullary constructor, and a constructor with one field of type @TCon d@.

  * The zero branch @z@ has only the scrutinee @x@ free. The recursive binder
    @rec@ does not occur in it.
  * The step branch @t@ is 'natStepBody' @s@: the step body @s@ with the
    recursive call @rec pred@ for the hypothesis @ih@. In @s@, @ih@ is
    variable 0, @pred@ is variable 1 and @x@ is variable 2. The recursive
    binder does not occur in @s@.

Thus each recursive call is on the predecessor, and the fixed point is a
primitive recursor (System T). The binder modes and the codomain are free.

'fixNatRed' proves that the fixed point is reducible at the function type
when the branches are reducible. The hypotheses 'NatZeroHyp' and 'NatSuccHyp'
take arbitrary closed related values, as the fundamental theorem supplies
them for a closing substitution: the scrutinee @u@ for the zero branch, and
@u@, the predecessor @p@ and the hypothesis @i@ for the step branch.

The proof is an induction on the semantic numeral ('MuData'), not on syntax.
'natInd' recurses on the 'MuData' of the predecessor field. This witness is a
subterm of the clause-head pattern, so the size-change check of the compiler
accepts the recursion. A cast push does not give that subterm: it wraps the
field in a cast. 'forceMuData' in "DHCore.Dep.Logical.NbE" rebuilds the
witness of the pushed field, so 'natInd' cannot recurse on its result.
'forceNat' returns the pushed field as a cast stack over the original field
instead, and 'wrapCV' adds the same cast to the original witness.

'natStepEq' is the substitution identity of one unfolding. The fixed point
@f@ steps to its lambda, the lambda takes @u@, the case selects the step
branch, and the branch takes @p@. The result is @s@ under the closing
substitution @[EApp f p, p, u]@. The identity holds for open @f@, @u@ and @p@.

The logical typing rule is 'LTyFixNat' (step 3). It types 'natFixN' with the
binder types @cbs@ of the leading lambdas and the result type @rB@ in the
context of the fixed point. Its premises are a 'HasType' derivation of the
whole term, the 'LogicalKind' of its type, and logical derivations of @z@ and
@s@ in their contexts. "DHCore.Dep.Logical.FixNatFund" proves its case of
the closed fundamental theorem.

'recognizeLogicalBinding' in "DHCore.Dep.Hilbert.SystemTCompile" gives
'LTyFixNat' for a fixed point at the head of a binding (step 4a). Coverage
gap: the first layer of the System T compiler in that module stays free of
'EFix' and fails closed on such a term. Its second layer covers the same
recursion with 'STF_PrimRecNat'.
'SFix' unfolds without a condition, so a term with this fixed point has no
full normal form: the step branch has @fix pred@ under the binder of the
alternative. No part of the closed kernel normalizes under a binder. 'Step'
has no rule under a binder, and 'logicalNormalize', 'reifyClosed' and the
canonical forms in "DHCore.Dep.Logical.Fundamental" give the weak-head
form of a closed term. The open model ("DHCore.Dep.Logical.Open.FixNatN")
also stops at weak-head forms. On a neutral numeral, the fixed point steps
once to its case, and the case on the neutral is neutral ('NeCase'). It
does not unfold the recursive call under the binder of the alternative.
-}

{- Note [Recursor-shaped fixed points with more lambdas]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
PLAN.md, Slice 15, D1, step 1b: a telescope @bs@ of more lambdas can come
between the scrutinee binder @x@ and the case ('natFixN'). For example:

    plus = \x m -> case x of { Z -> m; S n -> S (plus n m) }

The annotations of @bs@ do not mention @rec@; 'natFixN' shifts them. Under
the @n@ binders of @bs@, @x@ is variable @n@ ('natCaseN'). The recursive
call @rec pred@ is a function of the later arguments, so the step body can
change them (an accumulator).

'fixNatRedN' proves reducibility at the curried type, @SKArr (SKCon d [])
(skArrs sks skB)@. The hypotheses use 'TelRed': for related arguments of
each binder, the branch is reducible under the closing list that the
arguments extend. The list holds the arguments and @u@, as the fundamental
theorem supplies them for the context of the branch. For the step body, the
leaf also takes the predecessor @p@ and the hypothesis @i@, and @i@ is
related at the whole curried type.

'natInd' gives the induction. At each scrutinee, the fixed point unfolds to
the lambda, which takes @u@. The rest of the term is the telescope under
the closing list @[u, f]@. 'transTel' carries the 'TelRed' of a branch to a
'TelRed' of this term: 'fxDropT' removes @f@ from the closing list of each
annotation. At the leaf, the case selects a branch. 'fxDropE' and
'natStepEqN' remove @f@ from the closing list of the branch. 'lamsRed' gives
reducibility of the telescope from the 'TelRed'. 'lamsRed' and 'transTel'
recurse on the binder list, not on the 'TelRed' that a function field
returns.
-}

--------------------------------------------------------------------------------
-- Syntax
--------------------------------------------------------------------------------

-- | The positivity codes of a Peano declaration.
type NatCodes = [[], [PCSelf]]

--------------------------------------------------------------------------------
-- Hypotheses
--------------------------------------------------------------------------------

-- | The zero branch @z@ is reducible under each related closed numeral @u@.
type NatZeroHyp :: Sig -> RoleTable -> Nat -> SkelTy -> Expr -> Type
type NatZeroHyp sig rt d skB z =
    forall (u :: Expr).
    Is u ->
    HasType sig [] u (TCon d) ->
    Red0 sig rt (SKCon d []) u ->
    Red0 sig rt skB (closeEAt Zero (SLCons DummyK u SLNil) z)

-- | The step body @s@ is reducible under each related closed numeral @u@, predecessor @p@ and hypothesis @i@.
type NatSuccHyp :: Sig -> RoleTable -> Nat -> SkelTy -> Ty -> Expr -> Type
type NatSuccHyp sig rt d skB bty s =
    forall (u :: Expr) (p :: Expr) (i :: Expr).
    Is u ->
    Is p ->
    Is i ->
    HasType sig [] u (TCon d) ->
    HasType sig [] p (TCon d) ->
    HasType sig [] i bty ->
    Red0 sig rt (SKCon d []) u ->
    Red0 sig rt (SKCon d []) p ->
    Red0 sig rt skB i ->
    Red0 sig rt skB (closeEAt Zero (SLCons DummyK i (SLCons DummyK p (SLCons DummyK u SLNil))) s)

--------------------------------------------------------------------------------
-- Lemmas
--------------------------------------------------------------------------------

-- | A Peano declaration compiles to the codes 'NatCodes'.
natCodes ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    declCodes sig rt d :~: NatCodes
natCodes sig _ d l = case lookupDeclAtSound sig l of
    Refl -> case eqNatRefl d of
        Refl -> Refl

{- | One unfolding of the step branch gives the step body under the closing
substitution @[EApp f p, p, w]@. See Note [Recursor-shaped fixed points over
Peano data].
-}
natStepEq ::
    foreach (f :: Expr) (w :: Expr) (p :: Expr) (s :: Expr) ->
    substE
        Zero
        (termRepl p)
        ( substE
            (Succ Zero)
            (shiftRepl Zero (termRepl w))
            ( substE
                (Succ (Succ Zero))
                (shiftRepl Zero (shiftRepl Zero (termRepl f)))
                (substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s))
            )
        )
        :~: closeEAt Zero (SLCons DummyK (EApp f p) (SLCons DummyK p (SLCons DummyK w SLNil))) s
natStepEq f w p s =
    case substSubstE
        Zero
        (Succ (Succ Zero))
        LEZero
        (shiftRepl Zero (shiftRepl Zero (termRepl f)))
        (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero)))
        (shiftE (Succ (Succ (Succ Zero))) s) of
        Refl -> case substShiftE (Succ (Succ (Succ Zero))) (shiftRepl Zero (shiftRepl Zero (shiftRepl Zero (termRepl f)))) s of
            Refl -> case substSubstE
                Zero
                (Succ Zero)
                LEZero
                (shiftRepl Zero (termRepl w))
                (substRepl (Succ (Succ Zero)) (shiftRepl Zero (shiftRepl Zero (termRepl f))) (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))))
                s of
                Refl -> case shiftShiftE @Zero @Zero LEZero f of
                    Refl -> case substShiftE (Succ Zero) (shiftRepl Zero (termRepl w)) (shiftE Zero f) of
                        Refl -> case substSubstE
                            Zero
                            Zero
                            LEZero
                            (termRepl p)
                            ( substRepl
                                (Succ Zero)
                                (shiftRepl Zero (termRepl w))
                                (substRepl (Succ (Succ Zero)) (shiftRepl Zero (shiftRepl Zero (termRepl f))) (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))))
                            )
                            (substE (Succ (Succ Zero)) (shiftRepl Zero (shiftRepl Zero (termRepl w))) s) of
                            Refl -> case substShiftE Zero (termRepl p) f of
                                Refl -> case shiftReflect Zero p of
                                    Refl -> case shiftReflect Zero w of
                                        Refl -> case shiftReflect Zero (shiftE Zero w) of
                                            Refl -> Refl

-- | A forced Peano value: the bare constructor that a typed 'ConVal' reaches, with the predecessor field as a cast stack over the original field.
type NatForced :: Sig -> Nat -> Expr -> Nat -> List Expr -> Type
data NatForced sig d e j es where
    NFZero ::
        ClosedSteps sig e (ECon d Zero ts [] xs kos []) ->
        NatForced sig d e Zero []
    NFSucc ::
        Is cs2 ->
        ClosedSteps sig e (ECon d (Succ Zero) ts [TagTm] xs kos [wrapCS cs2 p0]) ->
        HasType sig [] (wrapCS cs2 p0) (TCon d) ->
        NatForced sig d e (Succ Zero) [p0]

-- | Prepend closed reduction steps to a 'NatForced'.
prependNatForced :: ClosedSteps sig e1 e2 -> NatForced sig d e2 j es -> NatForced sig d e1 j es
prependNatForced s (NFZero st) = NFZero (stepsTrans s st)
prependNatForced s (NFSucc ics st dp) = NFSucc ics (stepsTrans s st) dp

{- | Force a typed Peano 'ConVal' under a pending 'CastStack' (structural on
'ConVal'). A copy of 'forceMuDataCV' in "DHCore.Dep.Logical.NbE" for Peano
data that keeps the original predecessor field. See Note [Recursor-shaped
fixed points over Peano data].
-}
forceNat ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (cs :: CastStack) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    HasType sig [] (wrapCS cs e) (TCon d) ->
    ConVal sig d e j ts ord xs kos es ->
    NatForced sig d (wrapCS cs e) j es
forceNat sig ws d m lNat cs e j ts ord xs kos es de (CVBare ncs ready) = case cs of
    CSNone ->
        let st = ncsToSteps ncs
         in case preserveSteps sig ws e (ECon d j ts ord xs kos es) de st of
                TyCon ld lcon _ ok -> case lookupAlgUnique (lookupAlgInd lNat) ld of
                    AlgEq Refl Refl -> case lcon of
                        LHere -> case ok of
                            SlotsNil -> NFZero st
                        LThere LHere -> case ok of
                            SlotsField dp SlotsNil -> NFSucc (Is CSNone) st dp
                        LThere (LThere l) -> case l of {}
    CSNom co ->
        let stepsToCast = liftCastNonCast co ncs
            dcast = preserveSteps sig ws (ECast e co) (ECast (ECon d j ts ord xs kos es) co) de stepsToCast
         in case dcast of
                TyCast (TyCon ld0 lcon0 _ ok0) hco _ -> case lookupAlgUnique (lookupAlgInd lNat) ld0 of
                    AlgEq Refl Refl -> case progress sig ws (ECast (ECon d j ts ord xs kos es) co) dcast of
                        Done v -> case v of {}
                        Next _ stPush -> case stPush of
                            SCastCong _ stBad -> valueNoStep (VCon ready) stBad
                            SCastLam lv -> case lv of {}
                            SCastCon _ hco' eqSp -> case rcoUnique (RCSub hco) (RCSub hco') of
                                Eq2 Refl Refl -> case eqSp of {}
                            SPush ld lcon _ _ _ -> case lookupAlgUnique (lookupAlgInd lNat) ld of
                                AlgEq Refl Refl ->
                                    let st = stepsTrans stepsToCast (stepsSingle stPush)
                                     in case lcon0 of
                                            LHere -> case ok0 of
                                                SlotsNil -> case lcon of
                                                    LHere -> NFZero st
                                            LThere LHere -> case ok0 of
                                                SlotsField _ SlotsNil -> case lcon of
                                                    LThere LHere -> case preserve sig ws (ECast (ECon d j ts ord xs kos es) co) dcast stPush of
                                                        TyCon ld2 lcon2 _ okNext -> case lookupAlgUnique (lookupAlgInd lNat) ld2 of
                                                            AlgEq Refl Refl -> case lcon2 of
                                                                LThere LHere -> case okNext of
                                                                    SlotsField dp SlotsNil ->
                                                                        NFSucc (Is (CSNom (CoPiDom (CoRefl (substParams [] (conPushTy [] [SField m (TCon d)])))))) st dp
                                            LThere (LThere l) -> case l of {}
    CSRep rco ->
        let stepsToCast = liftCastRNonCast rco ncs
            dcast = preserveSteps sig ws (ECastR e rco) (ECastR (ECon d j ts ord xs kos es) rco) de stepsToCast
         in case dcast of
                TyCastR (TyCon ld0 lcon0 _ ok0) hrco _ -> case lookupAlgUnique (lookupAlgInd lNat) ld0 of
                    AlgEq Refl Refl -> case progress sig ws (ECastR (ECon d j ts ord xs kos es) rco) dcast of
                        Done (VCastR crv) -> case crv of
                            CRVLam lv -> case lv of {}
                            CRVNew _ neq hrco' eqSp -> case rcoUnique hrco hrco' of
                                Eq2 Refl Refl -> case eqSp of
                                    Refl -> neqIrrefl neq
                            CRVCast _ hrco' eqSp -> case rcoUnique hrco hrco' of
                                Eq2 Refl Refl -> case eqSp of {}
                        Next _ stPush -> case stPush of
                            SCastRCong _ stBad -> valueNoStep (VCon ready) stBad
                            SPushRCon _ _ _ ->
                                let st = stepsTrans stepsToCast (stepsSingle stPush)
                                 in case lcon0 of
                                        LHere -> case ok0 of
                                            SlotsNil -> NFZero st
                                        LThere LHere -> case ok0 of
                                            SlotsField _ SlotsNil -> case preserve sig ws (ECastR (ECon d j ts ord xs kos es) rco) dcast stPush of
                                                TyCon ld2 lcon2 _ okNext -> case lookupAlgUnique (lookupAlgInd lNat) ld2 of
                                                    AlgEq Refl Refl -> case lcon2 of
                                                        LThere LHere -> case okNext of
                                                            SlotsField dp SlotsNil ->
                                                                NFSucc (Is (CSRep (RCoField j Zero xs kos es rco))) st dp
                                        LThere (LThere l) -> case l of {}
forceNat sig ws d m lNat cs e j ts ord xs kos es de (CVNom e0 c0 cv0 ncs) = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig ws e (ECast e0 c0) de steps0
         in prependNatForced steps0 (forceNat sig ws d m lNat (CSNom c0) e0 j ts ord xs kos es de0 cv0)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastTrans)
            de0 = preserveSteps sig ws (ECast e c1) (ECast e0 (CoTrans c0 c1)) de steps0
         in prependNatForced steps0 (forceNat sig ws d m lNat (CSNom (CoTrans c0 c1)) e0 j ts ord xs kos es de0 cv0)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRNom)
            de0 = preserveSteps sig ws (ECastR e r1) (ECastR e0 (RCoTrans (RCoSub c0) r1)) de steps0
         in prependNatForced steps0 (forceNat sig ws d m lNat (CSRep (RCoTrans (RCoSub c0) r1)) e0 j ts ord xs kos es de0 cv0)
forceNat sig ws d m lNat cs e j ts ord xs kos es de (CVRep e0 r0 cv0 ncs) = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig ws e (ECastR e0 r0) de steps0
         in prependNatForced steps0 (forceNat sig ws d m lNat (CSRep r0) e0 j ts ord xs kos es de0 cv0)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastNomR)
            de0 = preserveSteps sig ws (ECast e c1) (ECastR e0 (RCoTrans r0 (RCoSub c1))) de steps0
         in prependNatForced steps0 (forceNat sig ws d m lNat (CSRep (RCoTrans r0 (RCoSub c1))) e0 j ts ord xs kos es de0 cv0)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRTrans)
            de0 = preserveSteps sig ws (ECastR e r1) (ECastR e0 (RCoTrans r0 r1)) de steps0
         in prependNatForced steps0 (forceNat sig ws d m lNat (CSRep (RCoTrans r0 r1)) e0 j ts ord xs kos es de0 cv0)

-- | Add a pending 'CastStack' to a 'ConVal' as one fused cast layer.
wrapCV ::
    foreach (cs :: CastStack) (e :: Expr) ->
    ConVal sig d e j ts ord xs kos es ->
    ConVal sig d (wrapCS cs e) j ts ord xs kos es
wrapCV CSNone _ cv = cv
wrapCV (CSNom c) e cv = CVNom e c cv NCSRefl
wrapCV (CSRep r) e cv = CVRep e r cv NCSRefl

{- | Induction on the semantic numeral (structural on 'MuData'). The zero
case and the step case give the result at a forced zero and at a forced
successor; the step case takes the result at the predecessor. See Note
[Recursor-shaped fixed points over Peano data].
-}
natInd ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    declCodes sig rt d :~: NatCodes ->
    foreach (skR :: SkelTy) (f :: Expr) ->
    ( forall (w :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
      Is w ->
      ClosedSteps sig w (ECon d Zero ts [] xs kos []) ->
      HasType sig [] w (TCon d) ->
      Red0 sig rt (SKCon d []) w ->
      Red0 sig rt skR (EApp f w)
    ) ->
    ( forall (w :: Expr) (p :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
      Is w ->
      Is p ->
      ClosedSteps sig w (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
      HasType sig [] w (TCon d) ->
      HasType sig [] p (TCon d) ->
      Red0 sig rt (SKCon d []) w ->
      Red0 sig rt (SKCon d []) p ->
      Red0 sig rt skR (EApp f p) ->
      Red0 sig rt skR (EApp f w)
    ) ->
    foreach (cs :: CastStack) (e :: Expr) ->
    HasType sig [] (wrapCS cs e) (TCon d) ->
    Red0 sig rt (SKCon d []) e ->
    Red0 sig rt skR (EApp f (wrapCS cs e))
natInd sig rt ws d m lNat Refl _ _ cZ _ cs e de (MkMuData j ts ord xs kos es conCodes LHere cv IFNil) =
    case forceNat sig ws d m lNat cs e j ts ord xs kos es de cv of
        NFZero tr -> cZ (Is (wrapCS cs e)) tr de (MkMuData j ts ord xs kos es conCodes LHere (wrapCV cs e cv) IFNil)
natInd sig rt ws d m lNat Refl skR f cZ cS cs e de (MkMuData j ts ord xs kos es conCodes (LThere LHere) cv (IFCons (IPSelf md2) IFNil)) =
    case es of
        p0 : _ -> case forceNat sig ws d m lNat cs e j ts ord xs kos es de cv of
            NFSucc (Is cs2) tr dp ->
                cS
                    (Is (wrapCS cs e))
                    (Is (wrapCS cs2 p0))
                    tr
                    de
                    dp
                    (MkMuData j ts ord xs kos es conCodes (LThere LHere) (wrapCV cs e cv) (IFCons (IPSelf md2) IFNil))
                    (wrapMu cs2 p0 md2)
                    (natInd sig rt ws d m lNat Refl skR f cZ cS cs2 p0 dp md2)
natInd _ _ _ _ _ _ Refl _ _ _ _ _ _ _ (MkMuData _ _ _ _ _ _ _ (LThere (LThere l)) _ _) = case l of {}

-- | Add a pending 'CastStack' to a 'MuData' witness.
wrapMu ::
    foreach (cs :: CastStack) (e :: Expr) ->
    MuData sig rt d env codes e ->
    MuData sig rt d env codes (wrapCS cs e)
wrapMu cs e (MkMuData j ts ord xs kos es conCodes lcode cv ifields) =
    MkMuData j ts ord xs kos es conCodes lcode (wrapCV cs e cv) ifields

{- | A closed fixed point of recursor shape over a Peano datatype is reducible
at the function type when its branches are reducible. See Note
[Recursor-shaped fixed points over Peano data].
-}
fixNatRed ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (a :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (skB :: SkelTy) ->
    HasType sig [] (natFix d a tm mp q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) bty) ->
    NatZeroHyp sig rt d skB z ->
    NatSuccHyp sig rt d skB bty s ->
    Red0 sig rt (SKArr (SKCon d []) skB) (natFix d a tm mp q r z tm2 mp2 a2 s)
fixNatRed sig rt ws d m lNat a tm mp q r z tm2 mp2 a2 s skB dF hZ hS =
    case substShiftE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) z of
        Refl ->
            RedArr
                ( Is
                    ( ELam
                        tm
                        (substTy Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) mp)
                        (TCon d)
                        (substE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) (natCase q r z tm2 mp2 a2 s))
                    )
                )
                ( AVBareLam
                    (Is tm)
                    (Is (substTy Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) mp))
                    (Is (TCon d))
                    (Is (substE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) (natCase q r z tm2 mp2 a2 s)))
                    (StarStep SFix StarRefl)
                )
                ( \(Is u) dApp md -> case dApp of
                    TyApp dLam du -> case dLam of
                        TyLam _ _ _ _ ->
                            natInd
                                sig
                                rt
                                ws
                                d
                                m
                                lNat
                                (natCodes sig rt d lNat)
                                skB
                                ( ELam
                                    tm
                                    (substTy Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) mp)
                                    (TCon d)
                                    (substE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) (natCase q r z tm2 mp2 a2 s))
                                )
                                ( \(Is w) tr dw rw ->
                                    red0Expand
                                        sig
                                        rt
                                        skB
                                        (NCSStep Refl SBeta (ncsTrans (stepsCaseScrut tr) (NCSStep Refl (SCase ReadyEnd LHere) NCSRefl)))
                                        (hZ (Is w) dw rw)
                                )
                                ( \(Is w) (Is p) tr dw dp rw rp ih -> case natStepEq (natFix d a tm mp q r z tm2 mp2 a2 s) w p s of
                                    Refl ->
                                        red0Expand
                                            sig
                                            rt
                                            skB
                                            ( NCSStep
                                                Refl
                                                SBeta
                                                ( ncsTrans
                                                    (stepsCaseScrut tr)
                                                    (NCSStep Refl (SCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) (NCSStep Refl SBeta NCSRefl))
                                                )
                                            )
                                            ( hS
                                                (Is w)
                                                (Is p)
                                                (Is (EApp (natFix d a tm mp q r z tm2 mp2 a2 s) p))
                                                dw
                                                dp
                                                (TyApp dF dp)
                                                rw
                                                rp
                                                (red0Expand sig rt skB (NCSStep Refl (SAppL SFix) NCSRefl) ih)
                                            )
                                )
                                CSNone
                                u
                                du
                                md
                    TyAppR dLam _ -> case dLam of {}
                )

--------------------------------------------------------------------------------
-- More leading lambdas (step 1b)
--------------------------------------------------------------------------------

-- | The skeleton of a curried function with the argument skeletons @sks@.
skArrs :: List SkelTy -> SkelTy -> SkelTy
skArrs [] skB = skB
skArrs (sk : sks) skB = SKArr sk (skArrs sks skB)

-- | Append two closing lists.
appSL :: SubList -> SubList -> SubList
appSL SLNil sl2 = sl2
appSL (SLCons k e sl1) sl2 = SLCons k e (appSL sl1 sl2)

-- | The end of a telescope: a body, or the step body with its predecessor and hypothesis.
data TelLeaf = LeafE Expr | LeafStep Nat Ty SkelTy Expr

{- | Reducibility through a telescope: for related arguments of each binder,
the leaf is reducible under the extended closing list @sl@. See Note
[Recursor-shaped fixed points with more lambdas].
-}
type TelRed :: Sig -> RoleTable -> List LamB -> List SkelTy -> SkelTy -> SubList -> TelLeaf -> Type
data TelRed sig rt bs sks skB sl leaf where
    TRLeaf ::
        Red0 sig rt skB (closeEAt Zero sl b) ->
        TelRed sig rt [] [] skB sl (LeafE b)
    TRStep ::
        ( forall (p :: Expr) (i :: Expr).
          Is p ->
          Is i ->
          HasType sig [] p (TCon d) ->
          HasType sig [] i bty ->
          Red0 sig rt (SKCon d []) p ->
          Red0 sig rt skR i ->
          Red0 sig rt skB (closeEAt Zero (SLCons DummyK i (SLCons DummyK p sl)) s)
        ) ->
        TelRed sig rt [] [] skB sl (LeafStep d bty skR s)
    TRCons ::
        ( forall (u :: Expr).
          Is u ->
          HasType sig [] u (closeTAt Zero sl a) ->
          Red0 sig rt sk u ->
          TelRed sig rt bs sks skB (SLCons DummyK u sl) leaf
        ) ->
        TelRed sig rt (MkLamB tm mp a : bs) (sk : sks) skB sl leaf

-- | The zero branch @z@ is reducible through the telescope for each related scrutinee @u@.
type NatZeroHypN :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> Expr -> Type
type NatZeroHypN sig rt d bs sks skB z =
    forall (u :: Expr).
    Is u ->
    HasType sig [] u (TCon d) ->
    Red0 sig rt (SKCon d []) u ->
    TelRed sig rt bs sks skB (SLCons DummyK u SLNil) (LeafE z)

-- | The step body @s@ is reducible through the telescope for each related scrutinee @u@.
type NatSuccHypN :: Sig -> RoleTable -> Nat -> List LamB -> List SkelTy -> SkelTy -> Ty -> Expr -> Type
type NatSuccHypN sig rt d bs sks skB bty s =
    forall (u :: Expr).
    Is u ->
    HasType sig [] u (TCon d) ->
    Red0 sig rt (SKCon d []) u ->
    TelRed sig rt bs sks skB (SLCons DummyK u SLNil) (LeafStep d bty (skArrs sks skB) s)

-- | A telescope of lambdas is reducible when its 'TelRed' holds (structural on the telescope).
lamsRed ::
    foreach (sig :: Sig) (rt :: RoleTable) (bs :: List LamB) (sks :: List SkelTy) (skB :: SkelTy) (sl :: SubList) (b :: Expr) ->
    TelRed sig rt bs sks skB sl (LeafE b) ->
    Red0 sig rt (skArrs sks skB) (closeEAt Zero sl (lamsE bs b))
lamsRed _ _ [] _ _ _ _ (TRLeaf r0) = r0
lamsRed sig rt (MkLamB tm mp a : bs) (_ : sks) skB sl b (TRCons h) =
    case closeEAtLam Zero sl tm mp a (lamsE bs b) of
        Refl ->
            RedArr
                (Is (ELam tm (closeTAt Zero sl mp) (closeTAt Zero sl a) (closeEAt (Succ Zero) sl (lamsE bs b))))
                (AVBareLam (Is tm) (Is (closeTAt Zero sl mp)) (Is (closeTAt Zero sl a)) (Is (closeEAt (Succ Zero) sl (lamsE bs b))) StarRefl)
                ( \(Is u) dApp ru -> case dApp of
                    TyAppR dLam _ -> case dLam of {}
                    TyApp dLam du -> case dLam of
                        TyLam _ _ _ _ ->
                            red0Expand
                                sig
                                rt
                                (skArrs sks skB)
                                (NCSStep Refl SBeta NCSRefl)
                                (lamsRed sig rt bs sks skB (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl) b (h (Is u) du ru))
                )

-- | @closeEAt@ commutes with the instantiation of index 0 by a term.
closeEAtInstTmE :: foreach (c :: Nat) (sl :: SubList) (b :: Expr) (e :: Expr) -> closeEAt c sl (substE Zero (termRepl e) b) :~: substE Zero (termRepl (closeEAt c sl e)) (closeEAt (Succ c) sl b)
closeEAtInstTmE _ SLNil _ _ = Refl
closeEAtInstTmE c (SLCons k0 e0 rest) b e =
    case closeEAtInstTmE (Succ c) rest b e of
        Refl ->
            case substSubstE Zero c LEZero (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (termRepl (closeEAt (Succ c) rest e)) (closeEAt (Succ (Succ c)) rest b) of
                Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of
                    Refl -> case substReflect c (shiftRArgN c k0) (shiftEN c e0) (closeEAt (Succ c) rest e) of
                        Refl -> Refl

-- | The scrutinee @w@ is the entry after the arguments @ys@.
atPosW :: foreach (ys :: SubList) (w :: Expr) (f :: Expr) -> closeEAt Zero (appSL ys (SLCons DummyK w (SLCons DummyK f SLNil))) (EVar (lenSL ys)) :~: w
atPosW SLNil _ _ = Refl
atPosW (SLCons k u ys) w f =
    case closeEAtShift Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f SLNil))) (EVar (lenSL ys)) of
        Refl -> case atPosW ys w f of
            Refl -> substShiftE Zero (cohEvidence k u) w

-- | The fixed point @f@ is the last entry.
atPosF :: foreach (ys :: SubList) (w :: Expr) (f :: Expr) -> closeEAt Zero (appSL ys (SLCons DummyK w (SLCons DummyK f SLNil))) (EVar (Succ (lenSL ys))) :~: f
atPosF SLNil w f = substShiftE Zero (cohEvidence (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w) f
atPosF (SLCons k u ys) w f =
    case closeEAtShift Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f SLNil))) (EVar (Succ (lenSL ys))) of
        Refl -> case atPosF ys w f of
            Refl -> substShiftE Zero (cohEvidence k u) f

-- | The last entry @f@ drops out of the closing list for a term shifted at its index.
fxDropE :: foreach (c :: Nat) (ys :: SubList) (w :: Expr) (f :: Expr) (e :: Expr) -> closeEAt c (appSL ys (SLCons DummyK w (SLCons DummyK f SLNil))) (shiftE (plus c (Succ (lenSL ys))) e) :~: closeEAt c (appSL ys (SLCons DummyK w SLNil)) e
fxDropE c SLNil _ f e = case plusSucc c Zero of
    Refl -> case plusZero c of
        Refl -> case substShiftE (Succ c) (cohEvidence (shiftRArgN (Succ c) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))) (shiftEN (Succ c) f)) e of
            Refl -> Refl
fxDropE c (SLCons _ _ ys) w f e = case plusSucc c (Succ (lenSL ys)) of
    Refl -> case fxDropE (Succ c) ys w f e of
        Refl -> Refl

-- | 'fxDropE' for types.
fxDropT :: foreach (c :: Nat) (ys :: SubList) (w :: Expr) (f :: Expr) (t :: Ty) -> closeTAt c (appSL ys (SLCons DummyK w (SLCons DummyK f SLNil))) (shiftTy (plus c (Succ (lenSL ys))) t) :~: closeTAt c (appSL ys (SLCons DummyK w SLNil)) t
fxDropT c SLNil _ f t = case plusSucc c Zero of
    Refl -> case plusZero c of
        Refl -> case substShiftTy (Succ c) (cohEvidence (shiftRArgN (Succ c) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))) (shiftEN (Succ c) f)) t of
            Refl -> Refl
fxDropT c (SLCons _ _ ys) w f t = case plusSucc c (Succ (lenSL ys)) of
    Refl -> case fxDropT (Succ c) ys w f t of
        Refl -> Refl

-- | 'natCaseN' under a closing list.
closeNatCaseN ::
    foreach (sl :: SubList) (n :: Nat) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    closeEAt Zero sl (natCaseN n q r z tm2 mp2 a2 s)
        :~: ECase
                (closeTAt Zero sl q)
                (closeEAt Zero sl (EVar n))
                (closeTAt Zero sl r)
                [ closeEAt Zero sl (shiftE (Succ n) z)
                , ELam
                    tm2
                    (closeTAt Zero sl mp2)
                    (closeTAt Zero sl a2)
                    (closeEAt (Succ Zero) sl (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s)))
                ]
closeNatCaseN sl n q r z tm2 mp2 a2 s =
    case closeEAtCase
        Zero
        sl
        q
        (EVar n)
        r
        [shiftE (Succ n) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s))] of
        Refl -> case closeEsAtCons Zero sl (shiftE (Succ n) z) [ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s))] of
            Refl -> case closeEsAtCons Zero sl (ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s))) [] of
                Refl -> case closeEsAtNil Zero sl of
                    Refl -> case closeEAtLam Zero sl tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s)) of
                        Refl -> Refl

{- | One unfolding of the step branch under the arguments @ys@ gives the step
body under @[EApp f p, p] ++ ys ++ [w]@. See Note [Recursor-shaped fixed
points with more lambdas].
-}
natStepEqN ::
    foreach (ys :: SubList) (w :: Expr) (f :: Expr) (p :: Expr) (s :: Expr) ->
    closeEAt
        Zero
        (SLCons DummyK p (appSL ys (SLCons DummyK w (SLCons DummyK f SLNil))))
        (substE Zero (termRepl (EApp (EVar (Succ (Succ (lenSL ys)))) (EVar Zero))) (shiftE (Succ (Succ (Succ (lenSL ys)))) s))
        :~: closeEAt Zero (SLCons DummyK (EApp f p) (SLCons DummyK p (appSL ys (SLCons DummyK w SLNil)))) s
natStepEqN ys w f p s =
    case closeEAtInstTmE
        (Succ Zero)
        (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f SLNil)))
        (shiftE (Succ (Succ (Succ (lenSL ys)))) s)
        (EApp (EVar (Succ (Succ (lenSL ys)))) (EVar Zero)) of
        Refl -> case closeEAtApp (Succ Zero) (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f SLNil))) (EVar (Succ (Succ (lenSL ys)))) (EVar Zero) of
            Refl -> case closeEAtVarZero Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f SLNil))) of
                Refl -> case closeEAtShift Zero (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) f SLNil))) (EVar (Succ (lenSL ys))) of
                    Refl -> case atPosF ys w f of
                        Refl -> case fxDropE (Succ (Succ Zero)) ys w f s of
                            Refl -> case substSubstE Zero Zero LEZero (termRepl p) (termRepl (EApp (shiftE Zero f) (EVar Zero))) (closeEAt (Succ (Succ Zero)) (appSL ys (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w SLNil)) s) of
                                Refl -> case substShiftE Zero (termRepl p) f of
                                    Refl -> case shiftReflect Zero p of
                                        Refl -> Refl

{- | Carry a 'TelRed' of the branches (without @f@) to a 'TelRed' of the term
(with @f@ as the last entry). The binder list decreases.
-}
transTel ::
    foreach (f :: Expr) (w :: Expr) (bs :: List LamB) (ys :: SubList) ->
    ( forall (ys0 :: SubList).
      Is ys0 ->
      lenSL ys0 :~: nTot ->
      TelRed sig rt [] [] skB (appSL ys0 (SLCons DummyK w SLNil)) leaf ->
      Red0 sig rt skB (closeEAt Zero (appSL ys0 (SLCons DummyK w (SLCons DummyK f SLNil))) cas)
    ) ->
    lamsLen (lenSL ys) bs :~: nTot ->
    TelRed sig rt bs sks skB (appSL ys (SLCons DummyK w SLNil)) leaf ->
    TelRed sig rt (shiftLamBs (Succ (lenSL ys)) bs) sks skB (appSL ys (SLCons DummyK w (SLCons DummyK f SLNil))) (LeafE cas)
transTel _ _ [] ys lf eqN tr@(TRLeaf _) = TRLeaf (lf (Is ys) eqN tr)
transTel _ _ [] ys lf eqN tr@(TRStep _) = TRLeaf (lf (Is ys) eqN tr)
transTel f w (MkLamB _ _ a : bs) ys lf eqN (TRCons h) =
    TRCons
        ( \(Is u) du ru -> case fxDropT Zero ys w f a of
            Refl -> transTel f w bs (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u ys) lf eqN (h (Is u) du ru)
        )

{- | A closed fixed point of recursor shape with more leading lambdas is
reducible at the curried function type when its branches are reducible
through the telescope. See Note [Recursor-shaped fixed points with more
lambdas].
-}
fixNatRedN ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (a :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (sks :: List SkelTy) (skB :: SkelTy) ->
    HasType sig [] (natFixN d a tm mp bs q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) bty) ->
    NatZeroHypN sig rt d bs sks skB z ->
    NatSuccHypN sig rt d bs sks skB bty s ->
    Red0 sig rt (SKArr (SKCon d []) (skArrs sks skB)) (natFixN d a tm mp bs q r z tm2 mp2 a2 s)
fixNatRedN sig rt ws d m lNat a tm mp bs q r z tm2 mp2 a2 s sks skB dF hZ hS =
    case shiftReflect Zero (natFixN d a tm mp bs q r z tm2 mp2 a2 s) of
        Refl ->
            RedArr
                (Is (ELam tm (substTy Zero (termRepl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) mp) (TCon d) (substE (Succ Zero) (shiftRepl Zero (termRepl (natFixN d a tm mp bs q r z tm2 mp2 a2 s))) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)))))
                ( AVBareLam
                    (Is tm)
                    (Is (substTy Zero (termRepl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) mp))
                    (Is (TCon d))
                    (Is (substE (Succ Zero) (shiftRepl Zero (termRepl (natFixN d a tm mp bs q r z tm2 mp2 a2 s))) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s))))
                    (StarStep SFix StarRefl)
                )
                ( \(Is u) dApp md -> case dApp of
                    TyApp dLam du -> case dLam of
                        TyLam _ _ _ _ ->
                            natInd
                                sig
                                rt
                                ws
                                d
                                m
                                lNat
                                (natCodes sig rt d lNat)
                                (skArrs sks skB)
                                (ELam tm (substTy Zero (termRepl (natFixN d a tm mp bs q r z tm2 mp2 a2 s)) mp) (TCon d) (substE (Succ Zero) (shiftRepl Zero (termRepl (natFixN d a tm mp bs q r z tm2 mp2 a2 s))) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s))))
                                ( \(Is w) tr dw rw ->
                                    red0Expand
                                        sig
                                        rt
                                        (skArrs sks skB)
                                        (NCSStep Refl SBeta NCSRefl)
                                        ( lamsRed
                                            sig
                                            rt
                                            (shiftLamBs (Succ Zero) bs)
                                            sks
                                            skB
                                            (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (natFixN d a tm mp bs q r z tm2 mp2 a2 s) SLNil))
                                            (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)
                                            ( transTel
                                                (natFixN d a tm mp bs q r z tm2 mp2 a2 s)
                                                w
                                                bs
                                                SLNil
                                                ( \(Is ys0) eqN tr0 -> case tr0 of
                                                    TRLeaf r0 -> case eqN of
                                                        Refl -> case closeNatCaseN (appSL ys0 (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (natFixN d a tm mp bs q r z tm2 mp2 a2 s) SLNil))) (lenSL ys0) q r z tm2 mp2 a2 s of
                                                            Refl -> case atPosW ys0 w (natFixN d a tm mp bs q r z tm2 mp2 a2 s) of
                                                                Refl -> case fxDropE Zero ys0 w (natFixN d a tm mp bs q r z tm2 mp2 a2 s) z of
                                                                    Refl ->
                                                                        red0Expand
                                                                            sig
                                                                            rt
                                                                            skB
                                                                            (ncsTrans (stepsCaseScrut tr) (NCSStep Refl (SCase ReadyEnd LHere) NCSRefl))
                                                                            r0
                                                )
                                                Refl
                                                (hZ (Is w) dw rw)
                                            )
                                        )
                                )
                                ( \(Is w) (Is p) tr dw dp rw rp ih ->
                                    red0Expand
                                        sig
                                        rt
                                        (skArrs sks skB)
                                        (NCSStep Refl SBeta NCSRefl)
                                        ( lamsRed
                                            sig
                                            rt
                                            (shiftLamBs (Succ Zero) bs)
                                            sks
                                            skB
                                            (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (natFixN d a tm mp bs q r z tm2 mp2 a2 s) SLNil))
                                            (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)
                                            ( transTel
                                                (natFixN d a tm mp bs q r z tm2 mp2 a2 s)
                                                w
                                                bs
                                                SLNil
                                                ( \(Is ys0) eqN tr0 -> case tr0 of
                                                    TRStep h -> case eqN of
                                                        Refl -> case closeNatCaseN (appSL ys0 (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) w (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (natFixN d a tm mp bs q r z tm2 mp2 a2 s) SLNil))) (lenSL ys0) q r z tm2 mp2 a2 s of
                                                            Refl -> case atPosW ys0 w (natFixN d a tm mp bs q r z tm2 mp2 a2 s) of
                                                                Refl -> case natStepEqN ys0 w (natFixN d a tm mp bs q r z tm2 mp2 a2 s) p s of
                                                                    Refl ->
                                                                        red0Expand
                                                                            sig
                                                                            rt
                                                                            skB
                                                                            ( ncsTrans
                                                                                (stepsCaseScrut tr)
                                                                                (NCSStep Refl (SCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) (NCSStep Refl SBeta NCSRefl))
                                                                            )
                                                                            ( h
                                                                                (Is p)
                                                                                (Is (EApp (natFixN d a tm mp bs q r z tm2 mp2 a2 s) p))
                                                                                dp
                                                                                (TyApp dF dp)
                                                                                rp
                                                                                (red0Expand sig rt (skArrs sks skB) (NCSStep Refl (SAppL SFix) NCSRefl) ih)
                                                                            )
                                                )
                                                Refl
                                                (hS (Is w) dw rw)
                                            )
                                        )
                                )
                                CSNone
                                u
                                du
                                md
                    TyAppR dLam _ -> case dLam of {}
                )

{- Note [Syntax operations on recursor-shaped fixed points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Weakening, substitution and closing act on a fixed point of recursor shape
part by part (PLAN.md, Slice 15, D1, step 3). With @k@ extra lambdas and the
cutoff @c@ at the fixed point, the parts are under these binders:

  * the annotation @a@: none, so cutoff @c@;
  * the multiplicity @mp@ of @x@: @rec@, so cutoff @c+1@;
  * binder @j@ of the telescope @bs@: @rec@, @x@ and @j@ earlier binders,
    but @natFixN@ inserts @rec@ itself ('shiftLamBs'), so cutoff @c+1+j@;
  * the case parts @q@, @r@, @mp2@ and @a2@: @rec@, @x@ and @bs@, so
    cutoff @c+k+2@;
  * the zero branch @z@: @x@ and @bs@, so cutoff @c+k+1@;
  * the step body @s@: @x@, @bs@, @pred@ and @ih@, so cutoff @c+k+3@.

'lamsLen' counts from an accumulator, so the lemmas write these cutoffs as
@lamsLen (c+1) bs@, @lamsLen (c+2) bs@ and @lamsLen (c+3) bs@. The lift of
a context insertion through a telescope ('telIns') gives the same form.

Substitution shifts the replacement once under each binder
('shiftReplN'). The list action of "DHCore.Dep.Logical.FixNatAct" gives
closing ('closeNatFixN' there). 'telK', 'telE' and 'telH' give the
replacement under the binders of a telescope, and 'telCoh' relates them to
'shiftReplN'.

The logical typing rule of step 3 types the extra lambdas with binder types
@cbs@ of the outer scope. 'telLift' lifts them under @x@ and the earlier
binders, 'arrsTy' makes the curried type, and 'telCtx' pushes the binders
onto the context. 'shiftCbs' shifts each type of @cbs@ at one cutoff;
'telLiftShift' and 'arrsTyShift' relate it to 'shiftLamBs' and to the
curried type. 'substCbs' and 'closeCbs' are the same for substitution and
closing, with the lemmas 'telLiftSubst', 'arrsTySubst', 'telLiftClose' and
'arrsTyClose'.
-}

-- | 'lamsLen' counts from its accumulator.
lamsLenSucc :: foreach (n :: Nat) (bs :: List LamB) -> lamsLen (Succ n) bs :~: Succ (lamsLen n bs)
lamsLenSucc _ [] = Refl
lamsLenSucc n (_ : bs) = lamsLenSucc (Succ n) bs

-- | 'lamsLen' adds its accumulator.
lamsLenPlus :: foreach (m :: Nat) (c :: Nat) (bs :: List LamB) -> lamsLen (plus m c) bs :~: plus (lamsLen m bs) c
lamsLenPlus _ _ [] = Refl
lamsLenPlus m c (_ : bs) = lamsLenPlus (Succ m) c bs

-- | 'lamsLen' is monotone in its accumulator.
lamsLenMono :: foreach (m :: Nat) (p :: Nat) (bs :: List LamB) -> LE m p -> LE (lamsLen m bs) (lamsLen p bs)
lamsLenMono _ _ [] le = le
lamsLenMono m p (_ : bs) le = lamsLenMono (Succ m) (Succ p) bs (LESucc le)

-- | 'shiftLamBs' keeps the number of binders.
lamsLenShift :: foreach (n :: Nat) (c :: Nat) (bs :: List LamB) -> lamsLen n (shiftLamBs c bs) :~: lamsLen n bs
lamsLenShift _ _ [] = Refl
lamsLenShift n c (MkLamB _ _ _ : bs) = lamsLenShift (Succ n) (Succ c) bs

-- | 'substLamBs' keeps the number of binders.
lamsLenSubst :: foreach (n :: Nat) (c :: Nat) (s :: Repl) (bs :: List LamB) -> lamsLen n (substLamBs c s bs) :~: lamsLen n bs
lamsLenSubst _ _ _ [] = Refl
lamsLenSubst n c s (MkLamB _ _ _ : bs) = lamsLenSubst (Succ n) (Succ c) (shiftRepl Zero s) bs

-- | 'closeLamBs' keeps the number of binders.
lamsLenClose :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (bs :: List LamB) -> lamsLen n (closeLamBs c sl bs) :~: lamsLen n bs
lamsLenClose _ _ _ [] = Refl
lamsLenClose n c sl (MkLamB _ _ _ : bs) = lamsLenClose (Succ n) (Succ c) sl bs

-- | 'telLift' keeps the number of binders.
lamsLenTelLift :: foreach (m :: Nat) (k :: Nat) (cbs :: List LamB) -> lamsLen m (telLift k cbs) :~: lamsLen m cbs
lamsLenTelLift _ _ [] = Refl
lamsLenTelLift m k (MkLamB _ _ _ : cbs) = lamsLenTelLift (Succ m) (Succ k) cbs

-- | 'shiftCbs' keeps the number of binders.
lamsLenShiftCbs :: foreach (m :: Nat) (c :: Nat) (cbs :: List LamB) -> lamsLen m (shiftCbs c cbs) :~: lamsLen m cbs
lamsLenShiftCbs _ _ [] = Refl
lamsLenShiftCbs m c (MkLamB _ _ _ : cbs) = lamsLenShiftCbs (Succ m) c cbs

-- | 'substCbs' keeps the number of binders.
lamsLenSubstCbs :: foreach (m :: Nat) (c :: Nat) (s :: Repl) (cbs :: List LamB) -> lamsLen m (substCbs c s cbs) :~: lamsLen m cbs
lamsLenSubstCbs _ _ _ [] = Refl
lamsLenSubstCbs m c s (MkLamB _ _ _ : cbs) = lamsLenSubstCbs (Succ m) c s cbs

-- | One more shift of a replacement under @n@ shifts.
shiftReplNSucc :: foreach (n :: Nat) (s :: Repl) -> shiftReplN n (shiftRepl Zero s) :~: shiftReplN (Succ n) s
shiftReplNSucc Zero _ = Refl
shiftReplNSucc (Succ n) s = case shiftReplNSucc n s of Refl -> Refl

-- | A shift at cutoff @i <= m@ of a replacement shifted @m@ times is a shift at zero.
shiftReplLow :: foreach (i :: Nat) (m :: Nat) -> LE i m -> foreach (s :: Repl) -> shiftRepl i (shiftReplN m s) :~: shiftRepl Zero (shiftReplN m s)
shiftReplLow Zero _ _ _ = Refl
shiftReplLow (Succ _) Zero le _ = case le of {}
shiftReplLow (Succ i) (Succ m) (LESucc le) s =
    case shiftShiftRepl @Zero @i LEZero (shiftReplN m s) of
        Refl -> case shiftReplLow i m le s of
            Refl -> Refl

-- | The closing evidence, shifted @m@ more times, is the closing evidence at cutoff @m + c@.
shiftCohN :: foreach (m :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> shiftReplN m (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) :~: cohEvidence (shiftRArgN (plus m c) k0) (shiftEN (plus m c) e0)
shiftCohN Zero _ _ _ = Refl
shiftCohN (Succ m) c k0 e0 =
    case shiftCohN m c k0 e0 of
        Refl -> case shiftCohEvidence Zero (shiftRArgN (plus m c) k0) (shiftEN (plus m c) e0) of
            Refl -> Refl

-- | Close each binder type of a telescope: binder @j@ at cutoff @c + j@.
closeLamBs :: Nat -> SubList -> List LamB -> List LamB
closeLamBs _ _ [] = []
closeLamBs c sl (MkLamB tm mp a : bs) = MkLamB tm (closeTAt c sl mp) (closeTAt c sl a) : closeLamBs (Succ c) sl bs

-- | Shifting commutes with the lambdas of a telescope.
shiftLamsE :: foreach (c :: Nat) (bs :: List LamB) (b :: Expr) -> shiftE c (lamsE bs b) :~: lamsE (shiftLamBs c bs) (shiftE (lamsLen c bs) b)
shiftLamsE _ [] _ = Refl
shiftLamsE c (MkLamB _ _ _ : bs) b = case shiftLamsE (Succ c) bs b of Refl -> Refl

-- | Substitution commutes with the lambdas of a telescope.
substLamsE ::
    foreach (c :: Nat) (s :: Repl) (bs :: List LamB) (b :: Expr) ->
    substE c s (lamsE bs b) :~: lamsE (substLamBs c s bs) (substE (lamsLen c bs) (shiftReplN (lamsLen Zero bs) s) b)
substLamsE _ _ [] _ = Refl
substLamsE c s (MkLamB _ _ _ : bs) b =
    case substLamsE (Succ c) (shiftRepl Zero s) bs b of
        Refl -> case shiftReplNSucc (lamsLen Zero bs) s of
            Refl -> case lamsLenSucc Zero bs of
                Refl -> Refl

-- | Two shifts of a telescope commute.
shiftShiftLamBs :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (bs :: List LamB) -> shiftLamBs (Succ c) (shiftLamBs i bs) :~: shiftLamBs i (shiftLamBs c bs)
shiftShiftLamBs _ [] = Refl
shiftShiftLamBs le (MkLamB _ mp a : bs) =
    case shiftShiftTy le mp of
        Refl -> case shiftShiftTy le a of
            Refl -> case shiftShiftLamBs (LESucc le) bs of
                Refl -> Refl

-- | A shift and a substitution of a telescope commute.
shiftSubstLamBs ::
    foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (bs :: List LamB) -> substLamBs (Succ c) (shiftRepl i s) (shiftLamBs i bs) :~: shiftLamBs i (substLamBs c s bs)
shiftSubstLamBs _ _ _ _ [] = Refl
shiftSubstLamBs i c le s (MkLamB _ mp a : bs) =
    case shiftSubstTy i c le s mp of
        Refl -> case shiftSubstTy i c le s a of
            Refl -> case shiftShiftRepl @Zero @i LEZero s of
                Refl -> case shiftSubstLamBs (Succ i) (Succ c) (LESucc le) (shiftRepl Zero s) bs of
                    Refl -> Refl

{- | Shifting at the cutoff of the case parts commutes with 'natCaseN'. The
cutoff is @c + 2@ with @n <= c@.
-}
shiftNatCaseN ::
    foreach (n :: Nat) (c :: Nat) ->
    LE n c ->
    foreach (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    shiftE (Succ (Succ c)) (natCaseN n q r z tm2 mp2 a2 s)
        :~: natCaseN
                n
                (shiftTy (Succ (Succ c)) q)
                (shiftTy (Succ (Succ c)) r)
                (shiftE (Succ c) z)
                tm2
                (shiftTy (Succ (Succ c)) mp2)
                (shiftTy (Succ (Succ c)) a2)
                (shiftE (Succ (Succ (Succ c))) s)
shiftNatCaseN n c le _ _ z _ _ _ s =
    case shiftVarLtE (LESucc (leSuccR le)) of
        Refl -> case shiftVarLtE (LESucc le) of
            Refl -> case shiftShiftE @(Succ n) @(Succ c) (LESucc le) z of
                Refl -> case shiftInstE Zero (Succ (Succ (Succ c))) LEZero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s) of
                    Refl -> case shiftShiftE @(Succ (Succ (Succ n))) @(Succ (Succ (Succ c))) (LESucc (LESucc (LESucc le))) s of
                        Refl -> Refl

{- | Substitution at the cutoff of the case parts commutes with 'natCaseN'.
The cutoff is @c + 2@ with @n <= c@; the replacement is shifted @n + 2@
times.
-}
substNatCaseN ::
    foreach (n :: Nat) (c :: Nat) ->
    LE n c ->
    foreach (rp :: Repl) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) (natCaseN n q r z tm2 mp2 a2 s)
        :~: natCaseN
                n
                (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) q)
                (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) r)
                (substE (Succ c) (shiftReplN (Succ n) rp) z)
                tm2
                (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) mp2)
                (substTy (Succ (Succ c)) (shiftReplN (Succ (Succ n)) rp) a2)
                (substE (Succ (Succ (Succ c))) (shiftReplN (Succ (Succ (Succ n))) rp) s)
substNatCaseN n c le rp _ _ z _ _ _ s =
    case thickLtE (LESucc (leSuccR le)) of
        Refl -> case thickLtE (LESucc le) of
            Refl -> case shiftReplLow (Succ n) (Succ n) (leRefl (Succ n)) rp of
                Refl -> case shiftSubstE (Succ n) (Succ c) (LESucc le) (shiftReplN (Succ n) rp) z of
                    Refl -> case substSubstE Zero (Succ (Succ (Succ c))) LEZero (shiftReplN (Succ (Succ (Succ n))) rp) (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s) of
                        Refl -> case shiftReplLow (Succ (Succ (Succ n))) (Succ (Succ (Succ n))) (leRefl (Succ (Succ (Succ n)))) rp of
                            Refl -> case shiftSubstE (Succ (Succ (Succ n))) (Succ (Succ (Succ c))) (LESucc (LESucc (LESucc le))) (shiftReplN (Succ (Succ (Succ n))) rp) s of
                                Refl -> Refl

-- | Shifting commutes with 'natFixN'. See Note [Syntax operations on recursor-shaped fixed points].
shiftNatFixN ::
    foreach (c :: Nat) (d :: Nat) (a :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    shiftE c (natFixN d a tm mp bs q r z tm2 mp2 a2 s)
        :~: natFixN
                d
                (shiftTy c a)
                tm
                (shiftTy (Succ c) mp)
                (shiftLamBs (Succ c) bs)
                (shiftTy (lamsLen (Succ (Succ c)) bs) q)
                (shiftTy (lamsLen (Succ (Succ c)) bs) r)
                (shiftE (lamsLen (Succ c) bs) z)
                tm2
                (shiftTy (lamsLen (Succ (Succ c)) bs) mp2)
                (shiftTy (lamsLen (Succ (Succ c)) bs) a2)
                (shiftE (lamsLen (Succ (Succ (Succ c))) bs) s)
shiftNatFixN c _ _ _ _ bs q r z tm2 mp2 a2 s =
    case shiftLamsE (Succ (Succ c)) (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s) of
        Refl -> case shiftShiftLamBs @(Succ Zero) @(Succ c) (LESucc LEZero) bs of
            Refl -> case lamsLenShift (Succ (Succ c)) (Succ Zero) bs of
                Refl -> case lamsLenShift Zero (Succ c) bs of
                    Refl -> case lamsLenSucc c bs of
                        Refl -> case lamsLenSucc (Succ c) bs of
                            Refl -> case lamsLenSucc (Succ (Succ c)) bs of
                                Refl -> case shiftNatCaseN (lamsLen Zero bs) (lamsLen c bs) (lamsLenMono Zero c bs LEZero) q r z tm2 mp2 a2 s of
                                    Refl -> Refl

-- | Substitution commutes with 'natFixN'. See Note [Syntax operations on recursor-shaped fixed points].
substNatFixN ::
    foreach (c :: Nat) (rp :: Repl) (d :: Nat) (a :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    substE c rp (natFixN d a tm mp bs q r z tm2 mp2 a2 s)
        :~: natFixN
                d
                (substTy c rp a)
                tm
                (substTy (Succ c) (shiftReplN (Succ Zero) rp) mp)
                (substLamBs (Succ c) (shiftReplN (Succ Zero) rp) bs)
                (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) q)
                (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) r)
                (substE (lamsLen (Succ c) bs) (shiftReplN (lamsLen (Succ Zero) bs) rp) z)
                tm2
                (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) mp2)
                (substTy (lamsLen (Succ (Succ c)) bs) (shiftReplN (lamsLen (Succ (Succ Zero)) bs) rp) a2)
                (substE (lamsLen (Succ (Succ (Succ c))) bs) (shiftReplN (lamsLen (Succ (Succ (Succ Zero))) bs) rp) s)
substNatFixN c rp _ _ _ _ bs q r z tm2 mp2 a2 s =
    case substLamsE (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero rp)) (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s) of
        Refl -> case shiftShiftRepl @Zero @Zero LEZero rp of
            Refl -> case shiftSubstLamBs (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero rp) bs of
                Refl -> case lamsLenShift (Succ (Succ c)) (Succ Zero) bs of
                    Refl -> case lamsLenShift Zero (Succ Zero) bs of
                        Refl -> case lamsLenSubst Zero (Succ c) (shiftRepl Zero rp) bs of
                            Refl -> case shiftReplNSucc (lamsLen Zero bs) (shiftRepl Zero rp) of
                                Refl -> case shiftReplNSucc (lamsLen Zero bs) rp of
                                    Refl -> case lamsLenSucc Zero bs of
                                        Refl -> case lamsLenSucc (Succ Zero) bs of
                                            Refl -> case lamsLenSucc (Succ (Succ Zero)) bs of
                                                Refl -> case lamsLenSucc c bs of
                                                    Refl -> case lamsLenSucc (Succ c) bs of
                                                        Refl -> case lamsLenSucc (Succ (Succ c)) bs of
                                                            Refl -> case substNatCaseN (lamsLen Zero bs) (lamsLen c bs) (lamsLenMono Zero c bs LEZero) rp q r z tm2 mp2 a2 s of
                                                                Refl -> Refl

-- | Lift a context insertion over one term binder of type @a@.
insTerm :: foreach (a :: Ty) -> Insert c en g g' -> Insert (Succ c) en (ETerm a : g) (ETerm (shiftTy c a) : g')
insTerm _ ins = InsS ins

-- | Lift a context insertion through the binders of a telescope.
telIns :: foreach (bs :: List LamB) -> Insert c en g g' -> Insert (lamsLen c bs) en (telCtx bs g) (telCtx (shiftLamBs c bs) g')
telIns [] ins = ins
telIns (MkLamB _ _ a : bs) ins = telIns bs (insTerm a ins)

-- | @k@ shifts at zero, then a shift at @k + c@, are a shift at @c@, then @k@ shifts at zero.
shiftTyNComm :: foreach (k :: Nat) (c :: Nat) (t :: Ty) -> shiftTy (plus k c) (shiftTyN k t) :~: shiftTyN k (shiftTy c t)
shiftTyNComm Zero _ _ = Refl
shiftTyNComm (Succ k) c t =
    case shiftShiftTy @Zero @(plus k c) LEZero (shiftTyN k t) of
        Refl -> case shiftTyNComm k c t of
            Refl -> Refl

-- | Shifting a lifted list of binder types is lifting the shifted list.
telLiftShift :: foreach (k :: Nat) (c :: Nat) (cbs :: List LamB) -> shiftLamBs (plus k c) (telLift k cbs) :~: telLift k (shiftCbs c cbs)
telLiftShift _ _ [] = Refl
telLiftShift k c (MkLamB _ mp a : cbs) =
    case shiftTyNComm k c mp of
        Refl -> case shiftTyNComm k c a of
            Refl -> case telLiftShift (Succ k) c cbs of
                Refl -> Refl

-- | Shifting the arrows over a list of binder types.
arrsTyShift :: foreach (c :: Nat) (cbs :: List LamB) (r :: Ty) -> shiftTy c (arrsTy cbs r) :~: arrsTy (shiftCbs c cbs) (shiftTy c r)
arrsTyShift _ [] _ = Refl
arrsTyShift c (MkLamB _ _ _ : cbs) r = case arrsTyShift c cbs r of Refl -> Refl

-- | @k@ shifts at zero, then a substitution at @k + c@, are a substitution at @c@, then @k@ shifts at zero.
substTyNComm :: foreach (k :: Nat) (c :: Nat) (s :: Repl) (t :: Ty) -> substTy (plus k c) (shiftReplN k s) (shiftTyN k t) :~: shiftTyN k (substTy c s t)
substTyNComm Zero _ _ _ = Refl
substTyNComm (Succ k) c s t =
    case shiftSubstTy Zero (plus k c) LEZero (shiftReplN k s) (shiftTyN k t) of
        Refl -> case substTyNComm k c s t of
            Refl -> Refl

-- | Substitution in a lifted list of binder types is lifting the substituted list.
telLiftSubst :: foreach (k :: Nat) (c :: Nat) (s :: Repl) (cbs :: List LamB) -> substLamBs (plus k c) (shiftReplN k s) (telLift k cbs) :~: telLift k (substCbs c s cbs)
telLiftSubst _ _ _ [] = Refl
telLiftSubst k c s (MkLamB _ mp a : cbs) =
    case substTyNComm k c s mp of
        Refl -> case substTyNComm k c s a of
            Refl -> case telLiftSubst (Succ k) c s cbs of
                Refl -> Refl

-- | Substitution in the arrows over a list of binder types.
arrsTySubst :: foreach (c :: Nat) (s :: Repl) (cbs :: List LamB) (r :: Ty) -> substTy c s (arrsTy cbs r) :~: arrsTy (substCbs c s cbs) (substTy c s r)
arrsTySubst _ _ [] _ = Refl
arrsTySubst c s (MkLamB _ _ _ : cbs) r = case arrsTySubst c s cbs r of Refl -> Refl

-- | Close each binder type of a list of outer-scope binder types at the same cutoff @c@.
closeCbs :: Nat -> SubList -> List LamB -> List LamB
closeCbs _ _ [] = []
closeCbs c sl (MkLamB tm mp a : bs) = MkLamB tm (closeTAt c sl mp) (closeTAt c sl a) : closeCbs c sl bs

-- | Closing keeps the matchability of a non-dependent arrow.
closeTAtUnmatchable :: foreach (c :: Nat) (sl :: SubList) -> closeTAt c sl (TTm (EMatch Unmatchable)) :~: TTm (EMatch Unmatchable)
closeTAtUnmatchable _ SLNil = Refl
closeTAtUnmatchable c (SLCons _ _ rest) = case closeTAtUnmatchable (Succ c) rest of Refl -> Refl

-- | @k@ shifts at zero, then closing at @k + c@, are closing at @c@, then @k@ shifts at zero.
closeTyNComm :: foreach (k :: Nat) (c :: Nat) (sl :: SubList) (t :: Ty) -> closeTAt (plus k c) sl (shiftTyN k t) :~: shiftTyN k (closeTAt c sl t)
closeTyNComm _ _ SLNil _ = Refl
closeTyNComm k c (SLCons k0 e0 rest) t =
    case closeTyNComm k (Succ c) rest t of
        Refl -> case plusSucc k c of
            Refl -> case shiftCohN k c k0 e0 of
                Refl -> case substTyNComm k c (cohEvidence (shiftRArgN c k0) (shiftEN c e0)) (closeTAt (Succ c) rest t) of
                    Refl -> Refl

-- | Closing a lifted list of binder types is lifting the closed list.
telLiftClose :: foreach (k :: Nat) (c :: Nat) (sl :: SubList) (cbs :: List LamB) -> closeLamBs (plus k c) sl (telLift k cbs) :~: telLift k (closeCbs c sl cbs)
telLiftClose _ _ _ [] = Refl
telLiftClose k c sl (MkLamB _ mp a : cbs) =
    case closeTyNComm k c sl mp of
        Refl -> case closeTyNComm k c sl a of
            Refl -> case telLiftClose (Succ k) c sl cbs of
                Refl -> Refl

-- | Closing the arrows over a list of binder types.
arrsTyClose :: foreach (c :: Nat) (sl :: SubList) (cbs :: List LamB) (r :: Ty) -> closeTAt c sl (arrsTy cbs r) :~: arrsTy (closeCbs c sl cbs) (closeTAt c sl r)
arrsTyClose _ _ [] _ = Refl
arrsTyClose c sl (MkLamB tm mp a : cbs) r =
    case closeTAtArr c sl tm (TTm (EMatch Unmatchable)) mp a (arrsTy cbs r) of
        Refl -> case closeTAtUnmatchable c sl of
            Refl -> case arrsTyClose c sl cbs r of
                Refl -> Refl

-- | The replacement of a substitution under the binders of a telescope.
telCoh :: foreach (bs :: List LamB) (k0 :: RArg) (e0 :: Expr) -> cohEvidence (telK bs k0) (telE bs e0) :~: shiftReplN (lamsLen Zero bs) (cohEvidence k0 e0)
telCoh [] _ _ = Refl
telCoh (MkLamB _ _ _ : bs) k0 e0 =
    case telCoh bs (shiftRArg Zero k0) (shiftE Zero e0) of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case shiftReplNSucc (lamsLen Zero bs) (cohEvidence k0 e0) of
                Refl -> case lamsLenSucc Zero bs of
                    Refl -> Refl

-- | Closing with an appended list: the second list acts at the depth of the first.
closeTAtAppend :: foreach (c :: Nat) (sl1 :: SubList) (sl2 :: SubList) (t :: Ty) -> closeTAt c (appSL sl1 sl2) t :~: closeTAt c sl1 (closeTAt (plus c (lenSL sl1)) sl2 t)
closeTAtAppend c SLNil _ _ = case plusZero c of Refl -> Refl
closeTAtAppend c (SLCons _ _ rest) sl2 t =
    case closeTAtAppend (Succ c) rest sl2 t of
        Refl -> case plusSucc c (lenSL rest) of
            Refl -> Refl

-- | Closing an expression with an appended list: the second list acts at the depth of the first.
closeEAtAppend :: foreach (c :: Nat) (sl1 :: SubList) (sl2 :: SubList) (e :: Expr) -> closeEAt c (appSL sl1 sl2) e :~: closeEAt c sl1 (closeEAt (plus c (lenSL sl1)) sl2 e)
closeEAtAppend c SLNil _ _ = case plusZero c of Refl -> Refl
closeEAtAppend c (SLCons _ _ rest) sl2 e =
    case closeEAtAppend (Succ c) rest sl2 e of
        Refl -> case plusSucc c (lenSL rest) of
            Refl -> Refl

-- | Closing a type that is shifted past the whole closing list gives the type back.
closeTAtShiftNCancel :: foreach (sl :: SubList) (t :: Ty) -> closeTAt Zero sl (shiftTyN (lenSL sl) t) :~: t
closeTAtShiftNCancel SLNil _ = Refl
closeTAtShiftNCancel (SLCons k0 e0 rest) t =
    case closeTAtShift Zero rest (shiftTyN (lenSL rest) t) of
        Refl -> case substShiftTy Zero (cohEvidence (shiftRArgN Zero k0) (shiftEN Zero e0)) (closeTAt Zero rest (shiftTyN (lenSL rest) t)) of
            Refl -> case closeTAtShiftNCancel rest t of
                Refl -> Refl

{- | Closing with an appended list a type that is shifted past the first
list: the first list cancels the shift.
-}
closeTAtAppendShift :: foreach (acc :: SubList) (sl :: SubList) (t :: Ty) -> closeTAt Zero (appSL acc sl) (shiftTyN (lenSL acc) t) :~: closeTAt Zero sl t
closeTAtAppendShift acc sl t =
    case closeTAtAppend Zero acc sl (shiftTyN (lenSL acc) t) of
        Refl -> case closeTyNComm (lenSL acc) Zero sl t of
            Refl -> case plusZero (lenSL acc) of
                Refl -> closeTAtShiftNCancel acc (closeTAt Zero sl t)

-- | Closing keeps a datatype without arguments.
closeTAtTCon :: foreach (c :: Nat) (sl :: SubList) (d :: Nat) -> closeTAt c sl (TCon d) :~: TCon d
closeTAtTCon _ SLNil _ = Refl
closeTAtTCon c (SLCons _ _ rest) d = case closeTAtTCon (Succ c) rest d of Refl -> Refl

-- | The skeleton of an arrow type.
skel0Arr :: foreach (sig :: Sig) (rt :: RoleTable) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) -> skel0 sig rt (TArr tm mf mp a b) :~: SKArr (skel0 sig rt a) (skel0 sig rt b)
skel0Arr sig rt _ _ _ _ b = case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy b) of
    Refl -> Refl

-- | The skeletons of the binder types of a telescope.
skels :: Sig -> RoleTable -> List LamB -> List SkelTy
skels _ _ [] = []
skels sig rt (MkLamB _ _ a : bs) = skel0 sig rt a : skels sig rt bs

-- | The skeleton of the arrows over a list of binder types.
skelArrsTy :: foreach (sig :: Sig) (rt :: RoleTable) (cbs :: List LamB) (r :: Ty) -> skel0 sig rt (arrsTy cbs r) :~: skArrs (skels sig rt cbs) (skel0 sig rt r)
skelArrsTy _ _ [] _ = Refl
skelArrsTy sig rt (MkLamB tm mp a : cbs) r =
    case skel0Arr sig rt tm (TTm (EMatch Unmatchable)) mp a (arrsTy cbs r) of
        Refl -> case skelArrsTy sig rt cbs r of
            Refl -> Refl

-- | The domain of a logical arrow type has kind 'KType'.
arrDomKind :: LogicalRuntimeType sig g L0 (TArr tm mf mp a b) -> LogicalKind sig g L0 a KType
arrDomKind (LLiftedResult k) = case k of
    LKArr _ _ ka _ -> ka
    LKArrPrim _ _ ka -> ka
    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
