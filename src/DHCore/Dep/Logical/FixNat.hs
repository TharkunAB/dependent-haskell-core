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

    -- * Hypotheses
    NatZeroHyp,
    NatSuccHyp,

    -- * Lemmas
    natCodes (..),
    natStepEq (..),
    NatForced (..),
    forceNat (..),
    wrapCV (..),
    natInd (..),
    fixNatRed (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Ends (conPushTy (..))
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Lemmas (shiftShiftE, substShiftE, substSubstE)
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
    liftCastNonCast (..),
    liftCastRNonCast (..),
    ncsToSteps (..),
    ncsTrans (..),
    preserveSteps (..),
    red0Expand (..),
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
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Reflect (shiftReflect)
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
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    RArg (..),
    RCo (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    shiftE (..),
    shiftRepl (..),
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
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (eqNatRefl)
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

{- | Induction on the semantic numeral (structural on 'MuData'). The fixed point
@f@ steps to @lam@. The two unfolding traces give the zero branch and the step
body under their closing substitutions. See Note [Recursor-shaped fixed
points over Peano data].
-}
natInd ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    declCodes sig rt d :~: NatCodes ->
    foreach (skB :: SkelTy) (f :: Expr) (z :: Expr) (s :: Expr) ->
    HasType sig [] f (TArr tmA mfA mpA (TCon d) bty) ->
    Step sig [] f lam ->
    ( forall (w :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
      ClosedSteps sig w (ECon d Zero ts [] xs kos []) ->
      NonCastSteps sig [] (EApp lam w) (closeEAt Zero (SLCons DummyK w SLNil) z)
    ) ->
    ( forall (w :: Expr) (p :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
      Is w ->
      Is p ->
      ClosedSteps sig w (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
      NonCastSteps sig [] (EApp lam w) (closeEAt Zero (SLCons DummyK (EApp f p) (SLCons DummyK p (SLCons DummyK w SLNil))) s)
    ) ->
    NatZeroHyp sig rt d skB z ->
    NatSuccHyp sig rt d skB bty s ->
    foreach (cs :: CastStack) (e :: Expr) ->
    HasType sig [] (wrapCS cs e) (TCon d) ->
    Red0 sig rt (SKCon d []) e ->
    Red0 sig rt skB (EApp lam (wrapCS cs e))
natInd sig rt ws d m lNat Refl skB _ _ _ _ _ uZ _ hZ _ cs e de (MkMuData j ts ord xs kos es conCodes LHere cv IFNil) =
    case forceNat sig ws d m lNat cs e j ts ord xs kos es de cv of
        NFZero tr ->
            red0Expand
                sig
                rt
                skB
                (uZ tr)
                (hZ (Is (wrapCS cs e)) de (MkMuData j ts ord xs kos es conCodes LHere (wrapCV cs e cv) IFNil))
natInd sig rt ws d m lNat Refl skB f z s dF stF uZ uS hZ hS cs e de (MkMuData j ts ord xs kos es conCodes (LThere LHere) cv (IFCons (IPSelf md2) IFNil)) =
    case es of
        p0 : _ -> case forceNat sig ws d m lNat cs e j ts ord xs kos es de cv of
            NFSucc (Is cs2) tr dp ->
                red0Expand
                    sig
                    rt
                    skB
                    (uS (Is (wrapCS cs e)) (Is (wrapCS cs2 p0)) tr)
                    ( hS
                        (Is (wrapCS cs e))
                        (Is (wrapCS cs2 p0))
                        (Is (EApp f (wrapCS cs2 p0)))
                        de
                        dp
                        (TyApp dF dp)
                        (MkMuData j ts ord xs kos es conCodes (LThere LHere) (wrapCV cs e cv) (IFCons (IPSelf md2) IFNil))
                        (wrapMu cs2 p0 md2)
                        ( red0Expand
                            sig
                            rt
                            skB
                            (NCSStep Refl (SAppL stF) NCSRefl)
                            (natInd sig rt ws d m lNat Refl skB f z s dF stF uZ uS hZ hS cs2 p0 dp md2)
                        )
                    )
natInd _ _ _ _ _ _ Refl _ _ _ _ _ _ _ _ _ _ _ _ _ (MkMuData _ _ _ _ _ _ _ (LThere (LThere l)) _ _) = case l of {}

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
                                (natFix d a tm mp q r z tm2 mp2 a2 s)
                                z
                                s
                                dF
                                SFix
                                (\tr -> NCSStep Refl SBeta (ncsTrans (stepsCaseScrut tr) (NCSStep Refl (SCase ReadyEnd LHere) NCSRefl)))
                                ( \(Is w) (Is p) tr -> case natStepEq (natFix d a tm mp q r z tm2 mp2 a2 s) w p s of
                                    Refl ->
                                        NCSStep
                                            Refl
                                            SBeta
                                            ( ncsTrans
                                                (stepsCaseScrut tr)
                                                (NCSStep Refl (SCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) (NCSStep Refl SBeta NCSRefl))
                                            )
                                )
                                hZ
                                hS
                                CSNone
                                u
                                du
                                md
                    TyAppR dLam _ -> case dLam of {}
                )
