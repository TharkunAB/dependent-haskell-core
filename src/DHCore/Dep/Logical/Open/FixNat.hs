{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The open reducibility of a fixed point of recursor shape over a Peano
datatype (PLAN.md, Slice 15, D1, step 1c).

See Note [Open recursor-shaped fixed points].
-}
module DHCore.Dep.Logical.Open.FixNat (
    -- * Action lemmas
    actEAtFix,
    actTyAtTCon,
    wkTyAtTCon,
    actEAtVarTwo,
    actReplAtTerm,
    actTyAtConsShift,
    actNatLam,
    actNatFix,
    actNatUnfold,

    -- * Induction on the open semantic numeral
    NatForcedO (..),
    forceNatO,
    wrapCVO,
    wrapMuO,
    natIndO,
    natNeApp,
    natArrO,
    natRedAt,

    -- * The case of the fundamental theorem
    fixNatRedO,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.Context (Is (..), NoCoer)
import DHCore.Dep.Ends (conPushTy (..))
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Lemmas (substShiftE (..), substShiftTy (..))
import DHCore.Dep.Logical.FixNat (NatCodes, NatDecl, natCase (..), natCodes (..), natFix (..), natLam (..), natStepEq (..))
import DHCore.Dep.Logical.NbE (DummyK, LogicalTypeHit (..), SubList (..), closeEAt (..), lenEntries (..), shiftEN (..), shiftRArgN (..), skel0ConAppEq (..))
import DHCore.Dep.Logical.Neutral (Ne (..), NeReach (..), NeVal (..), forceNeVal (..))
import DHCore.Dep.Logical.Open.Elim (castConNoActive, castRConNoActive, reflect0)
import DHCore.Dep.Logical.Open.FundBase (FundIH, FundRes, semSubExt, worldHere)
import DHCore.Dep.Logical.Open.Mono (skelWkRuntime)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk, wkActE, wkActTy, wkSL (..), wkSLId)
import DHCore.Dep.Logical.Open.Steps (CastStack (..), liftCastNonCast, liftCastRNonCast, ncsToSteps, ncsTrans, preserveSteps, stepsCaseScrut, stepsSingle, stepsTrans, wrapCS (..))
import DHCore.Dep.Logical.Skeleton (SkelTy (..), declCodes (..), lenSig (..), skel0 (..), skelUWithDropShift)
import DHCore.Dep.Logical.SubAction (actEAt (..), actEShift, actReplAt (..), actReplAtCoh, actTyAt (..))
import DHCore.Dep.Logical.SubActionCompE (actESubst)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtCase, actEAtLam, actEAtVarZero, actEsAtCons, actEsAtNil, actTyAtArr, actTyAtShift)
import DHCore.Dep.Logical.SubstCompose (actCoRefl, actKindType, actRArgNom, actTyUnit, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalKArgs (..), LogicalKind (..), LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (Wk (..), wkEAt (..), wkTyAt (..))
import DHCore.Dep.Logical.WkCommute (wkEntryAtTerm, wkKindAtType)
import DHCore.Dep.Logical.WkTyping (hasTypeWkOk, logicalKindWkOk)
import DHCore.Dep.Preserve (preserveOpen)
import DHCore.Dep.Reflect (shiftCohEvidence (..))
import DHCore.Dep.ScopedSelector.OpenReflect (OpenProgress (..), progressOpen)
import DHCore.Dep.Sig
import DHCore.Dep.Step (CastRValue (..), Eq2 (..), LamValue (..), Star (..), Step (..), StepsTo, Value (..), rcoUnique, valueNoStep)
import DHCore.Dep.StrictFields (FieldsReady (..), LazySlot (..))
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Open recursor-shaped fixed points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module is the open form of Note [Recursor-shaped fixed points over
Peano data] in "DHCore.Dep.Logical.FixNat" (PLAN.md, Slice 15, D1, step
1c). 'fixNatRedO' is the case of the open fundamental theorem for the
fixed point

    natFix d a tm mp q r z tm2 mp2 a2 s

at the type @TArr tmA mfA mpA (TCon d) b@ and at Level 0. Its conclusion
is 'FundRes'. Its premises are these:

  * @LogicalKind sig g L0 b KType@: the kind of the codomain. The kind
    of the domain @TCon d@ comes from the lookup ('LKConApp').
  * The zero branch @z@ in the context @ETerm (TCon d) : g@ (the scrutinee
    @x@), at the type @b@ shifted once.
  * The step body @s@ in the context @[ih, pred, x] ++ g@, at the type @b@
    shifted three times. The hypothesis @ih@ has the type @b@ shifted
    twice: it is the type of @rec pred@.
  * The typing of the fixed point under the substitution.

The contexts of @z@ and @s@ do not contain @rec@. A rule of the logical
fragment for the fixed point (D1 step 3) gives its premises in this form.

Two details of the statement differ from the first plan. First, @tmA@,
@mfA@, @mpA@ and @b@ are 'foreach' arguments, because 'actTyAtArr' takes
them as values. Second, the statement has no premise for the kind of the
domain @TCon d@: 'LKConApp' builds @LogicalKind sig g' L0 (TCon d) KType@
from the lookup at each context @g'@, because 'logicalDecl' is 'True' for
each 'MkDecl'.

The proof has three parts.

  * The list action commutes with 'natFix' ('actNatFix'): the acted fixed
    point is again a 'natFix' with acted components. 'actNatUnfold' is the
    same fact for the reduct of 'SFix'. Thus at each context the proof is
    the closed proof of "DHCore.Dep.Logical.FixNat" with open components
    ('natRedAt'), and 'natStepEq' applies with an open fixed point.
  * The Kripke field of the arrow moves the weakening into the action
    ('wkActE', then 'actNatUnfold' at both ends). The branch hypotheses
    take the semantic substitution extended by the scrutinee, and for the
    step body also by the predecessor and by @rec pred@ ('semSubExt' with
    'worldHere').
  * 'natIndO' is the induction principle on the open semantic numeral
    ('MuDataO'). It is structural: the recursion is on the field of
    'IPSelf' in the clause head. 'forceNatO' keeps the original
    predecessor field under a cast stack, as 'forceNat' does. A neutral
    numeral ('MuNe') needs no hypothesis. The application unfolds the fixed
    point once ('SFix' and 'SBeta'), and the case on the neutral argument
    is neutral ('NeCase'). Thus the fixed point does not unfold again on a
    neutral argument. The neutral case also gets the typing and the
    relation of the numeral: "DHCore.Dep.Logical.Open.FixNatN" uses them
    to go through the telescope before the case.
-}

--------------------------------------------------------------------------------
-- Action lemmas
--------------------------------------------------------------------------------

-- | The list action on 'EFix'.
actEAtFix :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (a :: Ty) (e :: Expr) -> actEAt n c sl (EFix a e) :~: EFix (actTyAt n c sl a) (actEAt n (Succ c) sl e)
actEAtFix Zero _ SLNil _ _ = Refl
actEAtFix (Succ n) c SLNil a e = case actEAtFix n c SLNil a e of Refl -> Refl
actEAtFix n c (SLCons k0 e0 rest) a e =
    case actEAtFix n (Succ c) rest a e of
        Refl -> case shiftCohEvidence Zero (shiftRArgN c k0) (shiftEN c e0) of Refl -> Refl

-- | The list action fixes a datatype without arguments.
actTyAtTCon :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (d :: Nat) -> actTyAt n c sl (TCon d) :~: TCon d
actTyAtTCon Zero _ SLNil _ = Refl
actTyAtTCon (Succ n) c SLNil d = case actTyAtTCon n c SLNil d of Refl -> Refl
actTyAtTCon n c (SLCons _ _ rest) d = case actTyAtTCon n (Succ c) rest d of Refl -> Refl

-- | A weakening fixes a datatype without arguments.
wkTyAtTCon :: foreach (w :: Wk) (c :: Nat) (d :: Nat) -> wkTyAt w c (TCon d) :~: TCon d
wkTyAtTCon WkId _ _ = Refl
wkTyAtTCon (WkStep w) c d = case wkTyAtTCon w c d of Refl -> Refl
wkTyAtTCon (WkLift w) c d = wkTyAtTCon w (Succ c) d

-- | The list action fixes the variable 2 below the cutoff.
actEAtVarTwo :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actEAt n (Succ (Succ (Succ c))) sl (EVar (Succ (Succ Zero))) :~: EVar (Succ (Succ Zero))
actEAtVarTwo Zero _ SLNil = Refl
actEAtVarTwo (Succ n) c SLNil = case actEAtVarTwo n c SLNil of Refl -> Refl
actEAtVarTwo n c (SLCons _ _ rest) = case actEAtVarTwo n (Succ c) rest of Refl -> Refl

-- | The list action on the replacement of a term.
actReplAtTerm :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) (x :: Expr) -> actReplAt n c sl (termRepl x) :~: termRepl (actEAt n c sl x)
actReplAtTerm n c sl x =
    case actReplAtCoh n c sl (RANom (CoRefl unitBody)) x of
        Refl -> case actRArgNom n c sl (CoRefl unitBody) of
            Refl -> case actCoRefl n c sl unitBody of
                Refl -> case actTyUnit n c sl of
                    Refl -> Refl

-- | The head of the list replaces a variable that a shifted type does not contain.
actTyAtConsShift :: foreach (n :: Nat) (k0 :: RArg) (e0 :: Expr) (rest :: SubList) (t :: Ty) -> actTyAt n Zero (SLCons k0 e0 rest) (shiftTy Zero t) :~: actTyAt n Zero rest t
actTyAtConsShift n k0 e0 rest t =
    case actTyAtShift n Zero rest t of
        Refl -> case substShiftTy Zero (cohEvidence k0 e0) (actTyAt n Zero rest t) of
            Refl -> Refl

-- | The list action on 'natLam', under the fixed-point binder. See Note [Open recursor-shaped fixed points].
actNatLam ::
    foreach (n :: Nat) (sl :: SubList) (d :: Nat) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    actEAt n (Succ Zero) sl (natLam d tm mp q r z tm2 mp2 a2 s)
        :~: natLam
                d
                tm
                (actTyAt n (Succ Zero) sl mp)
                (actTyAt n (Succ (Succ Zero)) sl q)
                (actTyAt n (Succ (Succ Zero)) sl r)
                (actEAt n (Succ Zero) sl z)
                tm2
                (actTyAt n (Succ (Succ Zero)) sl mp2)
                (actTyAt n (Succ (Succ Zero)) sl a2)
                (actEAt n (Succ (Succ (Succ Zero))) sl s)
actNatLam n sl d tm mp q r z tm2 mp2 a2 s =
    case actEAtLam n (Succ Zero) sl tm mp (TCon d) (natCase q r z tm2 mp2 a2 s) of
        Refl -> case actTyAtTCon n (Succ Zero) sl d of
            Refl -> case actEAtCase n (Succ (Succ Zero)) sl q (EVar Zero) r [shiftE (Succ Zero) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s))] of
                Refl -> case actEAtVarZero n (Succ Zero) sl of
                    Refl -> case actEsAtCons n (Succ (Succ Zero)) sl (shiftE (Succ Zero) z) [ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s))] of
                        Refl -> case actEsAtCons n (Succ (Succ Zero)) sl (ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s))) [] of
                            Refl -> case actEsAtNil n (Succ (Succ Zero)) sl of
                                Refl -> case actEShift (Succ Zero) (Succ Zero) n (LESucc LEZero) sl z of
                                    Refl -> case actEAtLam n (Succ (Succ Zero)) sl tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s)) of
                                        Refl -> case actESubst Zero (Succ (Succ (Succ Zero))) n LEZero sl (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s) of
                                            Refl -> case actReplAtTerm n (Succ (Succ (Succ Zero))) sl (EApp (EVar (Succ (Succ Zero))) (EVar Zero)) of
                                                Refl -> case actEAtApp n (Succ (Succ (Succ Zero))) sl (EVar (Succ (Succ Zero))) (EVar Zero) of
                                                    Refl -> case actEAtVarTwo n Zero sl of
                                                        Refl -> case actEAtVarZero n (Succ (Succ Zero)) sl of
                                                            Refl -> case actEShift (Succ (Succ (Succ Zero))) (Succ (Succ (Succ Zero))) n (LESucc (LESucc (LESucc LEZero))) sl s of
                                                                Refl -> Refl

-- | The list action on 'natFix'. See Note [Open recursor-shaped fixed points].
actNatFix ::
    foreach (n :: Nat) (sl :: SubList) (d :: Nat) (a :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    actEAt n Zero sl (natFix d a tm mp q r z tm2 mp2 a2 s)
        :~: natFix
                d
                (actTyAt n Zero sl a)
                tm
                (actTyAt n (Succ Zero) sl mp)
                (actTyAt n (Succ (Succ Zero)) sl q)
                (actTyAt n (Succ (Succ Zero)) sl r)
                (actEAt n (Succ Zero) sl z)
                tm2
                (actTyAt n (Succ (Succ Zero)) sl mp2)
                (actTyAt n (Succ (Succ Zero)) sl a2)
                (actEAt n (Succ (Succ (Succ Zero))) sl s)
actNatFix n sl d a tm mp q r z tm2 mp2 a2 s =
    case actEAtFix n Zero sl a (natLam d tm mp q r z tm2 mp2 a2 s) of
        Refl -> case actNatLam n sl d tm mp q r z tm2 mp2 a2 s of
            Refl -> Refl

-- | The list action on the reduct of 'SFix' at 'natFix'. See Note [Open recursor-shaped fixed points].
actNatUnfold ::
    foreach (n :: Nat) (sl :: SubList) (d :: Nat) (a :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    actEAt n Zero sl (substE Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) (natLam d tm mp q r z tm2 mp2 a2 s))
        :~: substE
                Zero
                ( termRepl
                    ( natFix
                        d
                        (actTyAt n Zero sl a)
                        tm
                        (actTyAt n (Succ Zero) sl mp)
                        (actTyAt n (Succ (Succ Zero)) sl q)
                        (actTyAt n (Succ (Succ Zero)) sl r)
                        (actEAt n (Succ Zero) sl z)
                        tm2
                        (actTyAt n (Succ (Succ Zero)) sl mp2)
                        (actTyAt n (Succ (Succ Zero)) sl a2)
                        (actEAt n (Succ (Succ (Succ Zero))) sl s)
                    )
                )
                ( natLam
                    d
                    tm
                    (actTyAt n (Succ Zero) sl mp)
                    (actTyAt n (Succ (Succ Zero)) sl q)
                    (actTyAt n (Succ (Succ Zero)) sl r)
                    (actEAt n (Succ Zero) sl z)
                    tm2
                    (actTyAt n (Succ (Succ Zero)) sl mp2)
                    (actTyAt n (Succ (Succ Zero)) sl a2)
                    (actEAt n (Succ (Succ (Succ Zero))) sl s)
                )
actNatUnfold n sl d a tm mp q r z tm2 mp2 a2 s =
    case actESubst Zero Zero n LEZero sl (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) (natLam d tm mp q r z tm2 mp2 a2 s) of
        Refl -> case actReplAtTerm n Zero sl (natFix d a tm mp q r z tm2 mp2 a2 s) of
            Refl -> case actNatFix n sl d a tm mp q r z tm2 mp2 a2 s of
                Refl -> case actNatLam n sl d tm mp q r z tm2 mp2 a2 s of
                    Refl -> Refl

--------------------------------------------------------------------------------
-- Induction on the open semantic numeral
--------------------------------------------------------------------------------

-- | A forced Peano value at an open context, as 'DHCore.Dep.Logical.FixNat.NatForced'.
type NatForcedO :: Sig -> Nat -> List Entry -> Expr -> Nat -> List Expr -> Type
data NatForcedO sig d g e j es where
    NFZeroO ::
        StepsTo sig g e (ECon d Zero ts [] xs kos []) ->
        NatForcedO sig d g e Zero []
    NFSuccO ::
        Is cs2 ->
        StepsTo sig g e (ECon d (Succ Zero) ts [TagTm] xs kos [wrapCS cs2 p0]) ->
        HasType sig g (wrapCS cs2 p0) (TCon d) ->
        NatForcedO sig d g e (Succ Zero) [p0]

-- | Prepend reduction steps to a 'NatForcedO'.
prependNatForcedO :: StepsTo sig g e1 e2 -> NatForcedO sig d g e2 j es -> NatForcedO sig d g e1 j es
prependNatForcedO s (NFZeroO st) = NFZeroO (stepsTrans s st)
prependNatForcedO s (NFSuccO ics st dp) = NFSuccO ics (stepsTrans s st) dp

{- | Force a typed Peano 'ConValO' under a pending 'CastStack' (structural on
'ConValO'). The open copy of 'DHCore.Dep.Logical.FixNat.forceNat': it keeps
the original predecessor field. See Note [Open recursor-shaped fixed points].
-}
forceNatO ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (cs :: CastStack) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    HasType sig g (wrapCS cs e) (TCon d) ->
    ConValO sig d g e j ts ord xs kos es ->
    NatForcedO sig d g (wrapCS cs e) j es
forceNatO sig g ws nc d m lNat cs e j ts ord xs kos es de (CVBare ncs ready) = case cs of
    CSNone ->
        let st = ncsToSteps ncs
         in case preserveSteps sig g ws e (ECon d j ts ord xs kos es) de st of
                TyCon ld lcon _ ok -> case lookupAlgUnique (lookupAlgInd lNat) ld of
                    AlgEq Refl Refl -> case lcon of
                        LHere -> case ok of
                            SlotsNil -> NFZeroO st
                        LThere LHere -> case ok of
                            SlotsField dp SlotsNil -> NFSuccO (Is CSNone) st dp
                        LThere (LThere l) -> case l of {}
    CSNom co ->
        let stepsToCast = liftCastNonCast co ncs
            dcast = preserveSteps sig g ws (ECast e co) (ECast (ECon d j ts ord xs kos es) co) de stepsToCast
         in case dcast of
                TyCast (TyCon ld0 lcon0 _ ok0) hco _ -> case lookupAlgUnique (lookupAlgInd lNat) ld0 of
                    AlgEq Refl Refl -> case progressOpen sig g ws nc (ECast (ECon d j ts ord xs kos es) co) dcast of
                        OpenDone v -> case v of {}
                        OpenBlocked _ act -> castConNoActive ready act
                        OpenNext _ stPush -> case stPush of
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
                                                    LHere -> NFZeroO st
                                            LThere LHere -> case ok0 of
                                                SlotsField _ SlotsNil -> case lcon of
                                                    LThere LHere -> case preserveOpen sig g ws (ECast (ECon d j ts ord xs kos es) co) dcast stPush of
                                                        TyCon ld2 lcon2 _ okNext -> case lookupAlgUnique (lookupAlgInd lNat) ld2 of
                                                            AlgEq Refl Refl -> case lcon2 of
                                                                LThere LHere -> case okNext of
                                                                    SlotsField dp SlotsNil ->
                                                                        NFSuccO (Is (CSNom (CoPiDom (CoRefl (substParams [] (conPushTy [] [SField m (TCon d)])))))) st dp
                                            LThere (LThere l) -> case l of {}
    CSRep rco ->
        let stepsToCast = liftCastRNonCast rco ncs
            dcast = preserveSteps sig g ws (ECastR e rco) (ECastR (ECon d j ts ord xs kos es) rco) de stepsToCast
         in case dcast of
                TyCastR (TyCon ld0 lcon0 _ ok0) hrco _ -> case lookupAlgUnique (lookupAlgInd lNat) ld0 of
                    AlgEq Refl Refl -> case progressOpen sig g ws nc (ECastR (ECon d j ts ord xs kos es) rco) dcast of
                        OpenDone (VCastR crv) -> case crv of
                            CRVLam lv -> case lv of {}
                            CRVNew _ neq hrco' eqSp -> case rcoUnique hrco hrco' of
                                Eq2 Refl Refl -> case eqSp of
                                    Refl -> neqIrrefl neq
                            CRVCast _ hrco' eqSp -> case rcoUnique hrco hrco' of
                                Eq2 Refl Refl -> case eqSp of {}
                        OpenBlocked _ act -> castRConNoActive ready act
                        OpenNext _ stPush -> case stPush of
                            SCastRCong _ stBad -> valueNoStep (VCon ready) stBad
                            SPushRCon _ _ _ ->
                                let st = stepsTrans stepsToCast (stepsSingle stPush)
                                 in case lcon0 of
                                        LHere -> case ok0 of
                                            SlotsNil -> NFZeroO st
                                        LThere LHere -> case ok0 of
                                            SlotsField _ SlotsNil -> case preserveOpen sig g ws (ECastR (ECon d j ts ord xs kos es) rco) dcast stPush of
                                                TyCon ld2 lcon2 _ okNext -> case lookupAlgUnique (lookupAlgInd lNat) ld2 of
                                                    AlgEq Refl Refl -> case lcon2 of
                                                        LThere LHere -> case okNext of
                                                            SlotsField dp SlotsNil ->
                                                                NFSuccO (Is (CSRep (RCoField j Zero xs kos es rco))) st dp
                                        LThere (LThere l) -> case l of {}
forceNatO sig g ws nc d m lNat cs e j ts ord xs kos es de (CVNom e0 c0 cv0 ncs) = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig g ws e (ECast e0 c0) de steps0
         in prependNatForcedO steps0 (forceNatO sig g ws nc d m lNat (CSNom c0) e0 j ts ord xs kos es de0 cv0)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastTrans)
            de0 = preserveSteps sig g ws (ECast e c1) (ECast e0 (CoTrans c0 c1)) de steps0
         in prependNatForcedO steps0 (forceNatO sig g ws nc d m lNat (CSNom (CoTrans c0 c1)) e0 j ts ord xs kos es de0 cv0)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRNom)
            de0 = preserveSteps sig g ws (ECastR e r1) (ECastR e0 (RCoTrans (RCoSub c0) r1)) de steps0
         in prependNatForcedO steps0 (forceNatO sig g ws nc d m lNat (CSRep (RCoTrans (RCoSub c0) r1)) e0 j ts ord xs kos es de0 cv0)
forceNatO sig g ws nc d m lNat cs e j ts ord xs kos es de (CVRep e0 r0 cv0 ncs) = case cs of
    CSNone ->
        let steps0 = ncsToSteps ncs
            de0 = preserveSteps sig g ws e (ECastR e0 r0) de steps0
         in prependNatForcedO steps0 (forceNatO sig g ws nc d m lNat (CSRep r0) e0 j ts ord xs kos es de0 cv0)
    CSNom c1 ->
        let steps0 = stepsTrans (liftCastNonCast c1 ncs) (stepsSingle SCastNomR)
            de0 = preserveSteps sig g ws (ECast e c1) (ECastR e0 (RCoTrans r0 (RCoSub c1))) de steps0
         in prependNatForcedO steps0 (forceNatO sig g ws nc d m lNat (CSRep (RCoTrans r0 (RCoSub c1))) e0 j ts ord xs kos es de0 cv0)
    CSRep r1 ->
        let steps0 = stepsTrans (liftCastRNonCast r1 ncs) (stepsSingle SCastRTrans)
            de0 = preserveSteps sig g ws (ECastR e r1) (ECastR e0 (RCoTrans r0 r1)) de steps0
         in prependNatForcedO steps0 (forceNatO sig g ws nc d m lNat (CSRep (RCoTrans r0 r1)) e0 j ts ord xs kos es de0 cv0)

-- | Add a pending 'CastStack' to a 'ConValO' as one fused cast layer.
wrapCVO ::
    foreach (cs :: CastStack) (e :: Expr) ->
    ConValO sig d g e j ts ord xs kos es ->
    ConValO sig d g (wrapCS cs e) j ts ord xs kos es
wrapCVO CSNone _ cv = cv
wrapCVO (CSNom c) e cv = CVNom e c cv NCSRefl
wrapCVO (CSRep r) e cv = CVRep e r cv NCSRefl

-- | Add a pending 'CastStack' to a 'MuDataO' witness.
wrapMuO ::
    foreach (cs :: CastStack) (e :: Expr) ->
    MuDataO sig rt d env codes g e ->
    MuDataO sig rt d env codes g (wrapCS cs e)
wrapMuO cs e (MkMuData j ts ord xs kos es conCodes lcode cv ifields) =
    MkMuData j ts ord xs kos es conCodes lcode (wrapCVO cs e cv) ifields
wrapMuO CSNone _ (MuNe nv) = MuNe nv
wrapMuO (CSNom c) e (MuNe nv) = MuNe (NVNom e c nv NCSRefl)
wrapMuO (CSRep r) e (MuNe nv) = MuNe (NVRep e r nv NCSRefl)

{- | Induction on the open semantic numeral (structural on 'MuDataO'). The
zero case and the step case give the result at a forced zero and at a
forced successor; the step case takes the result at the predecessor. The
neutral case gives the result at a neutral reduct. See Note [Open
recursor-shaped fixed points].
-}
natIndO ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    declCodes sig rt d :~: NatCodes ->
    foreach (skR :: SkelTy) (f :: Expr) ->
    ( forall (w :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
      Is w ->
      StepsTo sig g w (ECon d Zero ts [] xs kos []) ->
      HasType sig g w (TCon d) ->
      Red0O sig rt (SKCon d []) g w ->
      Red0O sig rt skR g (EApp f w)
    ) ->
    ( forall (w :: Expr) (p :: Expr) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg).
      Is w ->
      Is p ->
      StepsTo sig g w (ECon d (Succ Zero) ts [TagTm] xs kos [p]) ->
      HasType sig g w (TCon d) ->
      HasType sig g p (TCon d) ->
      Red0O sig rt (SKCon d []) g w ->
      Red0O sig rt (SKCon d []) g p ->
      Red0O sig rt skR g (EApp f p) ->
      Red0O sig rt skR g (EApp f w)
    ) ->
    ( forall (w :: Expr).
      Is w ->
      HasType sig g w (TCon d) ->
      Red0O sig rt (SKCon d []) g w ->
      NeReach sig g w ->
      Red0O sig rt skR g (EApp f w)
    ) ->
    foreach (cs :: CastStack) (e :: Expr) ->
    HasType sig g (wrapCS cs e) (TCon d) ->
    Red0O sig rt (SKCon d []) g e ->
    Red0O sig rt skR g (EApp f (wrapCS cs e))
natIndO sig _ g ws nc d m lNat Refl _ _ cZ _ _ cs e de (MkMuData j ts ord xs kos es conCodes LHere cv IFNil) =
    case forceNatO sig g ws nc d m lNat cs e j ts ord xs kos es de cv of
        NFZeroO tr -> cZ (Is (wrapCS cs e)) tr de (MkMuData j ts ord xs kos es conCodes LHere (wrapCVO cs e cv) IFNil)
natIndO sig rt g ws nc d m lNat Refl skR f cZ cS cN cs e de (MkMuData j ts ord xs kos es conCodes (LThere LHere) cv (IFCons (IPSelf md2) IFNil)) =
    case es of
        p0 : _ -> case forceNatO sig g ws nc d m lNat cs e j ts ord xs kos es de cv of
            NFSuccO (Is cs2) tr dp ->
                cS
                    (Is (wrapCS cs e))
                    (Is (wrapCS cs2 p0))
                    tr
                    de
                    dp
                    (MkMuData j ts ord xs kos es conCodes (LThere LHere) (wrapCVO cs e cv) (IFCons (IPSelf md2) IFNil))
                    (wrapMuO cs2 p0 md2)
                    (natIndO sig rt g ws nc d m lNat Refl skR f cZ cS cN cs2 p0 dp md2)
natIndO _ _ _ _ _ _ _ _ Refl _ _ _ _ _ _ _ _ (MkMuData _ _ _ _ _ _ _ (LThere (LThere l)) _ _) = case l of {}
natIndO _ _ _ _ _ _ _ _ Refl _ _ _ _ cN cs e de (MuNe nv) = cN (Is (wrapCS cs e)) de (wrapMuO cs e (MuNe nv)) (forceNeVal cs nv)

{- | A neutral argument: the application unfolds the fixed point and stops
at the case on the argument. See Note [Open recursor-shaped fixed points].
-}
natNeApp ::
    foreach (sig :: Sig) (rt :: RoleTable) (skR :: SkelTy) (d :: Nat) (a :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (w :: Expr) ->
    NeReach sig g w ->
    Red0O
        sig
        rt
        skR
        g
        ( EApp
            ( ELam
                tm
                (substTy Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) mp)
                (TCon d)
                (substE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) (natCase q r z tm2 mp2 a2 s))
            )
            w
        )
natNeApp sig rt skR d a tm mp q r z tm2 mp2 a2 s w (NeReach n st ne) =
    reflect0
        sig
        rt
        skR
        ( NVBase
            ( ECase
                (substTy Zero (termRepl w) (substTy (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) q))
                n
                (substTy Zero (termRepl w) (substTy (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) r))
                ( substEs
                    Zero
                    (termRepl w)
                    ( substEs
                        (Succ Zero)
                        (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)))
                        [shiftE (Succ Zero) z, ELam tm2 mp2 a2 (substE Zero (termRepl (EApp (EVar (Succ (Succ Zero))) (EVar Zero))) (shiftE (Succ (Succ (Succ Zero))) s))]
                    )
                )
            )
            (NeCase ne)
            (NCSStep Refl SBeta (stepsCaseScrut st))
        )

-- | The value part of the arrow at 'natFix': one 'SFix' step to its lambda.
natArrO ::
    foreach (d :: Nat) (a :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    ( forall (w :: Wk) (g' :: List Entry) (u :: Expr) (res :: Ty).
      World sig w g' g ->
      Is u ->
      HasType
        sig
        g'
        ( EApp
            ( wkEAt
                w
                Zero
                ( ELam
                    tm
                    (substTy Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) mp)
                    (TCon d)
                    (substE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) (natCase q r z tm2 mp2 a2 s))
                )
            )
            u
        )
        res ->
      pa g' u ->
      pb
        g'
        ( EApp
            ( wkEAt
                w
                Zero
                ( ELam
                    tm
                    (substTy Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) mp)
                    (TCon d)
                    (substE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) (natCase q r z tm2 mp2 a2 s))
                )
            )
            u
        )
    ) ->
    RedArrO sig pa pb g (natFix d a tm mp q r z tm2 mp2 a2 s)
natArrO d a tm mp q r z tm2 mp2 a2 s k =
    RedArrO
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
        k

{- | The application of the lambda of 'natFix' at one context, by
'natIndO'. This is the closed proof of "DHCore.Dep.Logical.FixNat" with
open components. See Note [Open recursor-shaped fixed points].
-}
natRedAt ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) ->
    WfSig sig ->
    NoCoer g ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (a :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (skB :: SkelTy) ->
    HasType sig g (natFix d a tm mp q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) bty) ->
    ( forall (v :: Expr).
      Is v ->
      HasType sig g v (TCon d) ->
      Red0O sig rt (SKCon d []) g v ->
      Red0O sig rt skB g (substE Zero (termRepl v) z)
    ) ->
    ( forall (v :: Expr) (p :: Expr).
      Is v ->
      Is p ->
      HasType sig g v (TCon d) ->
      HasType sig g p (TCon d) ->
      HasType sig g (EApp (natFix d a tm mp q r z tm2 mp2 a2 s) p) bty ->
      Red0O sig rt (SKCon d []) g v ->
      Red0O sig rt (SKCon d []) g p ->
      Red0O sig rt skB g (EApp (natFix d a tm mp q r z tm2 mp2 a2 s) p) ->
      Red0O sig rt skB g (closeEAt Zero (SLCons DummyK (EApp (natFix d a tm mp q r z tm2 mp2 a2 s) p) (SLCons DummyK p (SLCons DummyK v SLNil))) s)
    ) ->
    foreach (u :: Expr) ->
    HasType sig g u (TCon d) ->
    Red0O sig rt (SKCon d []) g u ->
    Red0O
        sig
        rt
        skB
        g
        ( EApp
            ( ELam
                tm
                (substTy Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) mp)
                (TCon d)
                (substE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) (natCase q r z tm2 mp2 a2 s))
            )
            u
        )
natRedAt sig rt g ws nc d m lNat a tm mp q r z tm2 mp2 a2 s skB dF hZ hS u du mu =
    case substShiftE (Succ Zero) (shiftRepl Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s))) z of
        Refl ->
            natIndO
                sig
                rt
                g
                ws
                nc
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
                ( \(Is v) tr dv rv ->
                    red0Expand
                        sig
                        rt
                        skB
                        (NCSStep Refl SBeta (ncsTrans (stepsCaseScrut tr) (NCSStep Refl (SCase ReadyEnd LHere) NCSRefl)))
                        (hZ (Is v) dv rv)
                )
                ( \(Is v) (Is p) tr dv dp rv rp ih -> case natStepEq (natFix d a tm mp q r z tm2 mp2 a2 s) v p s of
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
                            (hS (Is v) (Is p) dv dp (TyApp dF dp) rv rp (red0Expand sig rt skB (NCSStep Refl (SAppL SFix) NCSRefl) ih))
                )
                (\(Is v) _ _ nr -> natNeApp sig rt skB d a tm mp q r z tm2 mp2 a2 s v nr)
                CSNone
                u
                du
                mu

--------------------------------------------------------------------------------
-- The case of the fundamental theorem
--------------------------------------------------------------------------------

{- | The open fundamental theorem at a fixed point of recursor shape over a
Peano datatype, at Level 0. See Note [Open recursor-shaped fixed points].
-}
fixNatRedO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) ->
    foreach (a :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    foreach (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) (b :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    HasType sig gt (actEAt (lenEntries gt) Zero sl (natFix d a tm mp q r z tm2 mp2 a2 s)) (actTyAt (lenEntries gt) Zero sl (TArr tmA mfA mpA (TCon d) b)) ->
    LogicalKind sig g L0 b KType ->
    FundIH sig rt (ETerm (TCon d) : g) L0 z (shiftTy Zero b) ->
    FundIH sig rt (ETerm (shiftTy Zero (shiftTy Zero b)) : ETerm (TCon d) : ETerm (TCon d) : g) L0 s (shiftTy Zero (shiftTy Zero (shiftTy Zero b))) ->
    FundRes sig rt gt sl L0 (natFix d a tm mp q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) b)
fixNatRedO sig rt ws rsig d m lNat gt g sl a tm mp q r z tm2 mp2 a2 s tmA mfA mpA b _ ss dF kb ihZ ihS =
    case actNatFix (lenEntries gt) sl d a tm mp q r z tm2 mp2 a2 s of
        Refl -> case actTyAtArr (lenEntries gt) Zero sl tmA mfA mpA (TCon d) b of
            Refl -> case actTyAtTCon (lenEntries gt) Zero sl d of
                Refl -> case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (actTyAt (lenEntries gt) Zero sl b)) of
                    Refl -> case skel0ConAppEq sig rt d [] lNat of
                        Refl -> case actKindType (lenEntries gt) Zero sl of
                            Refl ->
                                natArrO
                                    d
                                    (actTyAt (lenEntries gt) Zero sl a)
                                    tm
                                    (actTyAt (lenEntries gt) (Succ Zero) sl mp)
                                    (actTyAt (lenEntries gt) (Succ (Succ Zero)) sl q)
                                    (actTyAt (lenEntries gt) (Succ (Succ Zero)) sl r)
                                    (actEAt (lenEntries gt) (Succ Zero) sl z)
                                    tm2
                                    (actTyAt (lenEntries gt) (Succ (Succ Zero)) sl mp2)
                                    (actTyAt (lenEntries gt) (Succ (Succ Zero)) sl a2)
                                    (actEAt (lenEntries gt) (Succ (Succ (Succ Zero))) sl s)
                                    ( \wd (Is u) dApp ru -> case wd of
                                        World we _ _ _ -> case worldWk wd of
                                            Is wv -> case worldTarget gt wd of
                                                Is g1 -> case actNatUnfold (lenEntries gt) sl d a tm mp q r z tm2 mp2 a2 s of
                                                    Refl -> case wkActE gt Zero sl (substE Zero (termRepl (natFix d a tm mp q r z tm2 mp2 a2 s)) (natLam d tm mp q r z tm2 mp2 a2 s)) we of
                                                        Refl -> case actNatUnfold (lenEntries g1) (wkSL wv sl) d a tm mp q r z tm2 mp2 a2 s of
                                                            Refl -> case actNatFix (lenEntries g1) (wkSL wv sl) d a tm mp q r z tm2 mp2 a2 s of
                                                                Refl -> case wkActE gt Zero sl (natFix d a tm mp q r z tm2 mp2 a2 s) we of
                                                                    Refl -> case wkActTy gt Zero sl b we of
                                                                        Refl -> case wkActTy gt Zero sl (TArr tmA mfA mpA (TCon d) b) we of
                                                                            Refl -> case actTyAtArr (lenEntries g1) Zero (wkSL wv sl) tmA mfA mpA (TCon d) b of
                                                                                Refl -> case actTyAtTCon (lenEntries g1) Zero (wkSL wv sl) d of
                                                                                    Refl -> case wkTyAtTCon wv Zero d of
                                                                                        Refl -> case wkKindAtType @Zero wv of
                                                                                            Refl -> case wkEntryAtTerm @Zero @(TCon d) wv of
                                                                                                Refl -> case wkSLId (wkSL wv sl) of
                                                                                                    Refl -> case skelWkRuntime sig rt rsig wv gt (actTyAt (lenEntries gt) Zero sl b) wd (LLiftedResult (logicalKindSubstList sig gt g sl [] b (semSubToSubOk ss) kb)) of
                                                                                                        Refl -> case dApp of
                                                                                                            TyAppR dLam _ -> case dLam of {}
                                                                                                            TyApp dLam du -> case dLam of
                                                                                                                TyLam _ _ _ _ ->
                                                                                                                    natRedAt
                                                                                                                        sig
                                                                                                                        rt
                                                                                                                        g1
                                                                                                                        ws
                                                                                                                        (worldNoCoer wd)
                                                                                                                        d
                                                                                                                        m
                                                                                                                        lNat
                                                                                                                        (actTyAt (lenEntries g1) Zero (wkSL wv sl) a)
                                                                                                                        tm
                                                                                                                        (actTyAt (lenEntries g1) (Succ Zero) (wkSL wv sl) mp)
                                                                                                                        (actTyAt (lenEntries g1) (Succ (Succ Zero)) (wkSL wv sl) q)
                                                                                                                        (actTyAt (lenEntries g1) (Succ (Succ Zero)) (wkSL wv sl) r)
                                                                                                                        (actEAt (lenEntries g1) (Succ Zero) (wkSL wv sl) z)
                                                                                                                        tm2
                                                                                                                        (actTyAt (lenEntries g1) (Succ (Succ Zero)) (wkSL wv sl) mp2)
                                                                                                                        (actTyAt (lenEntries g1) (Succ (Succ Zero)) (wkSL wv sl) a2)
                                                                                                                        (actEAt (lenEntries g1) (Succ (Succ (Succ Zero))) (wkSL wv sl) s)
                                                                                                                        (skel0 sig rt (actTyAt (lenEntries gt) Zero sl b))
                                                                                                                        (hasTypeWkOk sig wv gt (actEAt (lenEntries gt) Zero sl (natFix d a tm mp q r z tm2 mp2 a2 s)) (worldOk wd) dF)
                                                                                                                        ( \(Is v) dv rv -> case actTyAtConsShift (lenEntries g1) (RANom (CoRefl unitBody)) v (wkSL wv sl) b of
                                                                                                                            Refl -> ihZ g1 (SLCons (RANom (CoRefl unitBody)) v (wkSL wv sl)) (worldHere wd) (semSubExt sig rt rsig gt g sl (ETerm (TCon d)) wd ss (SemHitO (HitTerm (Is v) dv) LTHTerm (SPTerm (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) rv))))
                                                                                                                        )
                                                                                                                        ( \(Is v) (Is p) dv dp di rv rp ri -> case actTyAtConsShift (lenEntries g1) (RANom (CoRefl unitBody)) v (wkSL wv sl) b of
                                                                                                                            Refl -> case actTyAtConsShift (lenEntries g1) (RANom (CoRefl unitBody)) p (SLCons (RANom (CoRefl unitBody)) v (wkSL wv sl)) (shiftTy Zero b) of
                                                                                                                                Refl -> case actTyAtConsShift (lenEntries g1) (RANom (CoRefl unitBody)) (EApp (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFix d a tm mp q r z tm2 mp2 a2 s)) p) (SLCons (RANom (CoRefl unitBody)) p (SLCons (RANom (CoRefl unitBody)) v (wkSL wv sl))) (shiftTy Zero (shiftTy Zero b)) of
                                                                                                                                    Refl -> case actTyAtTCon (lenEntries g1) Zero (SLCons (RANom (CoRefl unitBody)) v (wkSL wv sl)) d of
                                                                                                                                        Refl -> ihS g1 (SLCons (RANom (CoRefl unitBody)) (EApp (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFix d a tm mp q r z tm2 mp2 a2 s)) p) (SLCons (RANom (CoRefl unitBody)) p (SLCons (RANom (CoRefl unitBody)) v (wkSL wv sl)))) (worldHere wd) (semSubExt sig rt rsig g1 (ETerm (TCon d) : ETerm (TCon d) : g) (SLCons (RANom (CoRefl unitBody)) p (SLCons (RANom (CoRefl unitBody)) v (wkSL wv sl))) (ETerm (shiftTy Zero (shiftTy Zero b))) (worldHere wd) (semSubExt sig rt rsig g1 (ETerm (TCon d) : g) (SLCons (RANom (CoRefl unitBody)) v (wkSL wv sl)) (ETerm (TCon d)) (worldHere wd) (semSubExt sig rt rsig gt g sl (ETerm (TCon d)) wd ss (SemHitO (HitTerm (Is v) dv) LTHTerm (SPTerm (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) rv)))) (SemHitO (HitTerm (Is p) dp) LTHTerm (SPTerm (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) rp)))) (SemHitO (HitTerm (Is (EApp (actEAt (lenEntries g1) Zero (wkSL wv sl) (natFix d a tm mp q r z tm2 mp2 a2 s)) p)) di) LTHTerm (SPTerm (R1Base (LLiftedResult (logicalKindWkOk sig wv gt (actTyAt (lenEntries gt) Zero sl b) (worldOk wd) (logicalKindSubstList sig gt g sl [] b (semSubToSubOk ss) kb))) ri))))
                                                                                                                        )
                                                                                                                        u
                                                                                                                        du
                                                                                                                        ru
                                    )
