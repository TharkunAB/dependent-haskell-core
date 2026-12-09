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
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Ends (conPushTy (..))
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Lemmas (shiftShiftE, substShiftE, substShiftTy, substSubstE)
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
    wrapCS (..),
 )
import DHCore.Dep.Logical.Skeleton (
    PosCode (..),
    SkelTy (..),
    declCodes (..),
    lookupDeclAtSound (..),
 )
import DHCore.Dep.Logical.SubAction (lenSL (..))
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Reflect (shiftCohEvidence, shiftReflect)
import DHCore.Dep.Sig (
    AlgEq (..),
    Con (..),
    Decl (..),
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
    LamValue (..),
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
    SlotTag (..),
    TermMode (..),
    Ty (..),
    cohEvidence (..),
    shiftE (..),
    shiftRepl (..),
    shiftTy (..),
    substE (..),
    substParams (..),
    substRepl (..),
    substTy (..),
    termRepl (..),
 )
import DHCore.Dep.Typing (
    HasType (..),
    NonCastSteps (..),
    RCoHas (..),
    SlotsOk (..),
    WfSig,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (eqNatRefl, plusSucc, plusZero)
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

-- | A Peano declaration: no parameters, a nullary constructor, and a constructor with one field of type @TCon d@.
type NatDecl m d = MkDecl [] [MkCon [], MkCon [SField m (TCon d)]]

-- | The positivity codes of a Peano declaration.
type NatCodes = [[], [PCSelf]]

{- | The step branch body: the step body @s@ with the recursive call @rec pred@
for the hypothesis @ih@. See Note [Recursor-shaped fixed points over Peano data].

In this module, a call of 'natStepBody' on an open @s@ does not reduce in
types: the result of the call is a stuck call, not a constructor. Thus
'natCase' and 'natStepEq' write the body out.
-}
natStepBody :: Expr -> Expr
natStepBody s = substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s)

-- | The case on the scrutinee @x@, in the scope of @x@ and @rec@.
natCase :: Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natCase q r z tm2 mp2 a2 s = ECase q (EVar Zero) r [shiftE (Succ Zero) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s))]

-- | The lambda under the fixed point, in the scope of @rec@.
natLam :: Nat -> TermMode -> Ty -> Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natLam d tm mp q r z tm2 mp2 a2 s = ELam tm mp (TCon d) (natCase q r z tm2 mp2 a2 s)

-- | The fixed point of recursor shape. See Note [Recursor-shaped fixed points over Peano data].
natFix :: Nat -> Ty -> TermMode -> Ty -> Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natFix d a tm mp q r z tm2 mp2 a2 s = EFix a (natLam d tm mp q r z tm2 mp2 a2 s)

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

-- | A lambda binder of a telescope: the mode, the multiplicity and the annotation.
data LamB = MkLamB TermMode Ty Ty

-- | The lambdas of a telescope around a body.
lamsE :: List LamB -> Expr -> Expr
lamsE [] b = b
lamsE (MkLamB tm mp a : bs) b = ELam tm mp a (lamsE bs b)

-- | Shift the annotations of a telescope at cutoff @c@ for the first binder, and one more for each later binder.
shiftLamBs :: Nat -> List LamB -> List LamB
shiftLamBs _ [] = []
shiftLamBs c (MkLamB tm mp a : bs) = MkLamB tm (shiftTy c mp) (shiftTy c a) : shiftLamBs (Succ c) bs

-- | @n@ plus the length of a telescope.
lamsLen :: Nat -> List LamB -> Nat
lamsLen n [] = n
lamsLen n (_ : bs) = lamsLen (Succ n) bs

-- | The skeleton of a curried function with the argument skeletons @sks@.
skArrs :: List SkelTy -> SkelTy -> SkelTy
skArrs [] skB = skB
skArrs (sk : sks) skB = SKArr sk (skArrs sks skB)

-- | Append two closing lists.
appSL :: SubList -> SubList -> SubList
appSL SLNil sl2 = sl2
appSL (SLCons k e sl1) sl2 = SLCons k e (appSL sl1 sl2)

{- | The case on the scrutinee @x@ under @n@ more binders: 'natCase' with
@x@ at index @n@ and @rec@ at index @n + 1@.
-}
natCaseN :: Nat -> Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natCaseN n q r z tm2 mp2 a2 s =
    ECase q (EVar n) r [shiftE (Succ n) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ n))) (EVar Zero))) (shiftE (Succ (Succ (Succ n))) s))]

{- | A fixed point of recursor shape with the telescope @bs@ between the
scrutinee binder and the case. The annotations of @bs@ do not mention
@rec@. See Note [Recursor-shaped fixed points with more lambdas].
-}
natFixN :: Nat -> Ty -> TermMode -> Ty -> List LamB -> Ty -> Ty -> Expr -> TermMode -> Ty -> Ty -> Expr -> Expr
natFixN d a tm mp bs q r z tm2 mp2 a2 s =
    EFix a (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bs) (natCaseN (lamsLen Zero bs) q r z tm2 mp2 a2 s)))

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
