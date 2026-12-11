{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The open fundamental theorem at a recursor-shaped fixed point with
leading lambdas (PLAN.md, Slice 15, D1, step 3).

See Note [The open fundamental theorem at recursor-shaped fixed points].
-}
module DHCore.Dep.Logical.Open.FixNatFund (
    -- * Skeletons
    skelsAct (..),
    skelArrs,
    arrsRuntimeCod,

    -- * The telescope
    InvRes (..),
    TelInv,
    TelInvAt,
    invBase,
    invStep,
    invStepAt,
    LeafFn,
    telO,

    -- * The case of the fundamental theorem
    natZeroO,
    natSuccO,
    fixNatFundO,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (LamB (..), NatDecl, TelLeaf (..), arrDomKind, arrsTy (..), lamsLen (..), lamsLenSucc, lamsLenTelLift, natFixN (..), skArrs (..), skel0Arr, telCtx (..), telLift (..))
import DHCore.Dep.Logical.FixNatAct (actTyAtTCon)
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..), skel0ConAppEq (..))
import DHCore.Dep.Logical.Open.FixNat (actTyAtConsShift, wkTyAtTCon)
import DHCore.Dep.Logical.Open.FixNatN (NatSuccHypNO, NatZeroHypNO, TelRedO (..), fixNatRedNO)
import DHCore.Dep.Logical.Open.FundBase (FundIH, FundRes, logicalRuntimeSubstList, semSubExt, worldHere)
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime)
import DHCore.Dep.Logical.Open.Mono (skelWkRuntime)
import DHCore.Dep.Logical.Open.Relation
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk, wkActTy, wkSL (..), wkSLId)
import DHCore.Dep.Logical.Skeleton (SkelTy (..), skel0 (..))
import DHCore.Dep.Logical.SubAction (actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actTyAtArr)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalKArgs (..), LogicalKind (..), LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.Logical.WkCommute (wkEntryAtTerm)
import DHCore.Dep.Logical.WkTyping (logicalRuntimeWkOk)
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [The open fundamental theorem at recursor-shaped fixed points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'fixNatFundO' is the case of 'fundamentalO' at 'LTyFixNat'. The term is

    natFixN d a tm mp (telLift 1 cbs) q r z tm2 mp2 a2 s

at the type @TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)@. The binder types
@cbs@ and the result @rB@ are in the context @g@ of the fixed point.
'fixNatRedNO' in "DHCore.Dep.Logical.Open.FixNatN" proves the result from
the hypotheses 'NatZeroHypNO' and 'NatSuccHypNO'. This module derives the
hypotheses from the 'FundIH' premises of @z@ and @s@. This is the
conversion that Note [Open recursor-shaped fixed points with more lambdas]
leaves to step 3.

The skeletons do not depend on the world. Binder @j@ has the skeleton of
@cbs_j@ under @sl@ at @gt@ ('skelsAct'), and the leaf has the skeleton of
@rB@ under @sl@ at @gt@. 'skelArrs' shows that the skeleton of the type of
the fixed point is @SKArr (SKCon d []) (skArrs sks skB)@.

'telO' goes through the telescope by induction on @cbs@. At each binder,
'TROCons' gives a world and an argument @u@, and 'semSubExt' extends the
semantic substitution with @u@. The 'SPTerm' part of the new entry needs
the runtime type of the binder type under the leaf list and the equality
of its skeleton with the skeleton in @sks@. 'TelInv' carries both facts
for each type of @g@: under the leaf list, a type of @g@ that is shifted
past the @k@ new entries is a weakening of the type under @sl@
('actTyAtConsShift' and 'wkActTy'). A weakening keeps the runtime type
('logicalRuntimeWkOk') and the skeleton ('skelWkRuntime'). The invariant
uses 'LogicalRuntimeType', not 'LogicalKind', so that a primitive result
type is also covered.

At the leaf, 'natZeroO' applies the induction hypothesis of @z@, and
'natSuccO' extends the substitution with the predecessor @p@ and the
hypothesis @i@ and applies the induction hypothesis of @s@.
-}

--------------------------------------------------------------------------------
-- Skeletons
--------------------------------------------------------------------------------

-- | The skeletons of the binder types of a telescope under the list action.
skelsAct :: Sig -> RoleTable -> Nat -> SubList -> List LamB -> List SkelTy
skelsAct _ _ _ _ [] = []
skelsAct sig rt n sl (MkLamB _ _ a : bs) = skel0 sig rt (actTyAt n Zero sl a) : skelsAct sig rt n sl bs

-- | The skeleton of 'arrsTy' under the list action.
skelArrs ::
    foreach (sig :: Sig) (rt :: RoleTable) (n :: Nat) (sl :: SubList) (cbs :: List LamB) (rB :: Ty) ->
    skel0 sig rt (actTyAt n Zero sl (arrsTy cbs rB)) :~: skArrs (skelsAct sig rt n sl cbs) (skel0 sig rt (actTyAt n Zero sl rB))
skelArrs _ _ _ _ [] _ = Refl
skelArrs sig rt n sl (MkLamB tm mp a : cbs) rB =
    case actTyAtArr n Zero sl tm (TTm (EMatch Unmatchable)) mp a (arrsTy cbs rB) of
        Refl -> case skel0Arr sig rt tm (actTyAt n Zero sl (TTm (EMatch Unmatchable))) (actTyAt n Zero sl mp) (actTyAt n Zero sl a) (actTyAt n Zero sl (arrsTy cbs rB)) of
            Refl -> case skelArrs sig rt n sl cbs rB of
                Refl -> Refl

-- | The codomain of 'arrsTy' is a runtime type.
arrsRuntimeCod :: foreach (cbs :: List LamB) -> LogicalRuntimeType sig g L0 (arrsTy cbs rB) -> LogicalRuntimeType sig g L0 rB
arrsRuntimeCod [] lrt = lrt
arrsRuntimeCod (MkLamB _ _ _ : cbs) lrt = arrsRuntimeCod cbs (arrCodRuntime lrt)

--------------------------------------------------------------------------------
-- The invariant of the telescope
--------------------------------------------------------------------------------

-- | The kind and the skeleton of a type under the leaf list.
type InvRes :: Sig -> RoleTable -> List Entry -> Ty -> Ty -> Type
data InvRes sig rt g1 x y where
    InvRes :: LogicalRuntimeType sig g1 L0 x -> skel0 sig rt x :~: skel0 sig rt y -> InvRes sig rt g1 x y

{- | A type of @g@, shifted past the @k@ entries above @g@ and acted on by
@sl1@ at @g1@, has kind 'KType' and the skeleton of the type under @sl@ at
@gt@.
-}
type TelInv :: Sig -> RoleTable -> List Entry -> List Entry -> SubList -> List Entry -> SubList -> Nat -> Type
type TelInv sig rt g gt sl g1 sl1 k = TelInvAt sig rt g gt Zero sl g1 sl1 k

-- | The telescope invariant with a protected source binder at the root.
type TelInvAt :: Sig -> RoleTable -> List Entry -> List Entry -> Nat -> SubList -> List Entry -> SubList -> Nat -> Type
type TelInvAt sig rt g gt c sl g1 sl1 k =
    forall (t :: Ty).
    Is t ->
    LogicalRuntimeType sig g L0 t ->
    InvRes sig rt g1 (actTyAt (lenEntries g1) Zero sl1 (shiftTyN k t)) (actTyAt (lenEntries gt) c sl t)

-- | The invariant at the start: no entries above @g@.
invBase :: foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (sl :: SubList) -> SemSub sig rt gt sl g -> TelInv sig rt g gt sl gt sl Zero
invBase sig _ gt g sl ss (Is t) lrt = InvRes (logicalRuntimeSubstList sig gt g sl [] t (semSubToSubOk ss) lrt) Refl

-- | The invariant after one more entry @u@ at a world from @g1@.
invStep ::
    forall w g' g.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (sl :: SubList) (g1 :: List Entry) (sl1 :: SubList) (k :: Nat) (k0 :: RArg) (u :: Expr) ->
    World sig w g' g1 ->
    TelInv sig rt g gt sl g1 sl1 k ->
    TelInv sig rt g gt sl g' (SLCons k0 u (wkSL w sl1)) (Succ k)
invStep sig rt rsig gt sl = invStepAt sig rt rsig gt Zero sl

-- | Extend the telescope with an argument while keeping the root cutoff.
invStepAt ::
    forall w g' g.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (c :: Nat) (sl :: SubList) (g1 :: List Entry) (sl1 :: SubList) (k :: Nat) (k0 :: RArg) (u :: Expr) ->
    World sig w g' g1 ->
    TelInvAt sig rt g gt c sl g1 sl1 k ->
    TelInvAt sig rt g gt c sl g' (SLCons k0 u (wkSL w sl1)) (Succ k)
invStepAt sig rt rsig _ _ _ g1 sl1 k k0 u wd inv (Is t) kt = case wd of
    World we _ _ _ -> case worldWk wd of
        Is wv -> case worldTarget g1 wd of
            Is g' -> case inv (Is t) kt of
                InvRes kx eq -> case actTyAtConsShift (lenEntries g') k0 u (wkSL wv sl1) (shiftTyN k t) of
                    Refl -> case wkActTy g1 Zero sl1 (shiftTyN k t) we of
                        Refl -> case skelWkRuntime sig rt rsig wv g1 (actTyAt (lenEntries g1) Zero sl1 (shiftTyN k t)) wd kx of
                            Refl -> case eq of
                                Refl -> InvRes (logicalRuntimeWkOk sig wv g1 (actTyAt (lenEntries g1) Zero sl1 (shiftTyN k t)) (worldOk wd) kx) Refl

--------------------------------------------------------------------------------
-- The telescope
--------------------------------------------------------------------------------

-- | The leaf of the conversion: the relation at the leaf from the invariant and the semantic substitution of the full context.
type LeafFn :: Sig -> RoleTable -> List Entry -> List Entry -> SubList -> List Entry -> Nat -> SkelTy -> TelLeaf -> Type
type LeafFn sig rt g gt sl gfull m skB leaf =
    foreach (g1 :: List Entry) (sl1 :: SubList) ->
    World sig WkId g1 g1 ->
    TelInv sig rt g gt sl g1 sl1 m ->
    SemSub sig rt g1 sl1 gfull ->
    TelRedO sig rt [] [] skB g1 sl1 leaf

-- | From the semantic substitution of the context of the leaf to 'TelRedO', by induction on the telescope.
telO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (gt :: List Entry) (sl :: SubList) (skB :: SkelTy) (leaf :: TelLeaf) ->
    foreach (k :: Nat) (cbs :: List LamB) (rB :: Ty) (gp :: List Entry) (g1 :: List Entry) (sl1 :: SubList) ->
    LogicalRuntimeType sig g L0 (arrsTy cbs rB) ->
    World sig WkId g1 g1 ->
    TelInv sig rt g gt sl g1 sl1 k ->
    SemSub sig rt g1 sl1 gp ->
    LeafFn sig rt g gt sl (telCtx (telLift k cbs) gp) (lamsLen k cbs) skB leaf ->
    TelRedO sig rt (telLift k cbs) (skelsAct sig rt (lenEntries gt) sl cbs) skB g1 sl1 leaf
telO _ _ _ _ _ _ _ _ _ [] _ _ g1 sl1 _ wd inv ss lf = lf g1 sl1 wd inv ss
telO sig rt rsig g gt sl skB leaf k (MkLamB tm mp a : cbs) rB gp g1 sl1 karr _ inv ss lf =
    TROCons
        ( \wd' iu@(Is u) du ru -> case wd' of
            World we _ _ _ -> case worldWk wd' of
                Is wv -> case worldTarget g1 wd' of
                    Is g' -> case inv (Is a) (LLiftedResult (arrDomKind karr)) of
                        InvRes kx eq -> case wkActTy g1 Zero sl1 (shiftTyN k a) we of
                            Refl -> case wkEntryAtTerm @Zero @(actTyAt (lenEntries g1) Zero sl1 (shiftTyN k a)) wv of
                                Refl -> case skelWkRuntime sig rt rsig wv g1 (actTyAt (lenEntries g1) Zero sl1 (shiftTyN k a)) wd' kx of
                                    Refl -> case eq of
                                        Refl ->
                                            telO
                                                sig
                                                rt
                                                rsig
                                                g
                                                gt
                                                sl
                                                skB
                                                leaf
                                                (Succ k)
                                                cbs
                                                rB
                                                (ETerm (shiftTyN k a) : gp)
                                                g'
                                                (SLCons (RANom (CoRefl unitBody)) u (wkSL wv sl1))
                                                (arrCodRuntime karr)
                                                (worldHere wd')
                                                (invStep sig rt rsig gt sl g1 sl1 k (RANom (CoRefl unitBody)) u wd' inv)
                                                ( semSubExt
                                                    sig
                                                    rt
                                                    rsig
                                                    g1
                                                    gp
                                                    sl1
                                                    (ETerm (shiftTyN k a))
                                                    wd'
                                                    ss
                                                    (SemHitO (HitTerm iu du) LTHTerm (SPTerm (R1Base (logicalRuntimeWkOk sig wv g1 (actTyAt (lenEntries g1) Zero sl1 (shiftTyN k a)) (worldOk wd') kx) ru)))
                                                )
                                                lf
        )

--------------------------------------------------------------------------------
-- The branch hypotheses
--------------------------------------------------------------------------------

-- | The zero hypothesis of 'fixNatRedNO' from the induction hypothesis of the zero branch.
natZeroO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (cbs :: List LamB) (rB :: Ty) (z :: Expr) ->
    SemSub sig rt gt sl g ->
    LogicalRuntimeType sig g L0 (arrsTy cbs rB) ->
    FundIH sig rt (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
    NatZeroHypNO sig rt d (telLift (Succ Zero) cbs) (skelsAct sig rt (lenEntries gt) sl cbs) (skel0 sig rt (actTyAt (lenEntries gt) Zero sl rB)) gt sl z
natZeroO sig rt rsig d _ lNat gt g sl cbs rB z ss karr ihZ wd iu@(Is u) du ru = case wd of
    World _ _ _ _ -> case worldWk wd of
        Is wv -> case worldTarget gt wd of
            Is g' -> case actTyAtTCon (lenEntries gt) Zero sl d of
                Refl -> case wkTyAtTCon wv Zero d of
                    Refl -> case wkEntryAtTerm @Zero @(TCon d) wv of
                        Refl -> case skel0ConAppEq sig rt d [] lNat of
                            Refl ->
                                telO
                                    sig
                                    rt
                                    rsig
                                    g
                                    gt
                                    sl
                                    (skel0 sig rt (actTyAt (lenEntries gt) Zero sl rB))
                                    (LeafE z)
                                    (Succ Zero)
                                    cbs
                                    rB
                                    (ETerm (TCon d) : g)
                                    g'
                                    (SLCons (RANom (CoRefl unitBody)) u (wkSL wv sl))
                                    karr
                                    (worldHere wd)
                                    (invStep sig rt rsig gt sl gt sl Zero (RANom (CoRefl unitBody)) u wd (invBase sig rt gt g sl ss))
                                    (semSubExt sig rt rsig gt g sl (ETerm (TCon d)) wd ss (SemHitO (HitTerm iu du) LTHTerm (SPTerm (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) ru))))
                                    ( \g1 sl1 wd1 inv1 ss1 -> case lamsLenSucc Zero cbs of
                                        Refl -> case inv1 (Is rB) (arrsRuntimeCod cbs karr) of
                                            InvRes _ eq -> case eq of
                                                Refl -> TROLeaf (ihZ g1 sl1 wd1 ss1)
                                    )

-- | The successor hypothesis of 'fixNatRedNO' from the induction hypothesis of the step body.
natSuccO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (cbs :: List LamB) (rB :: Ty) (s :: Expr) ->
    SemSub sig rt gt sl g ->
    LogicalRuntimeType sig g L0 (arrsTy cbs rB) ->
    FundIH sig rt (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
    NatSuccHypNO sig rt d (telLift (Succ Zero) cbs) (skelsAct sig rt (lenEntries gt) sl cbs) (skel0 sig rt (actTyAt (lenEntries gt) Zero sl rB)) (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) gt sl s
natSuccO sig rt rsig d _ lNat gt g sl cbs rB s ss karr ihS wd iu@(Is u) du ru = case wd of
    World _ _ _ _ -> case worldWk wd of
        Is wv -> case worldTarget gt wd of
            Is g' -> case actTyAtTCon (lenEntries gt) Zero sl d of
                Refl -> case wkTyAtTCon wv Zero d of
                    Refl -> case wkEntryAtTerm @Zero @(TCon d) wv of
                        Refl -> case skel0ConAppEq sig rt d [] lNat of
                            Refl ->
                                telO
                                    sig
                                    rt
                                    rsig
                                    g
                                    gt
                                    sl
                                    (skel0 sig rt (actTyAt (lenEntries gt) Zero sl rB))
                                    (LeafStep d (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) (skArrs (skelsAct sig rt (lenEntries gt) sl cbs) (skel0 sig rt (actTyAt (lenEntries gt) Zero sl rB))) s)
                                    (Succ Zero)
                                    cbs
                                    rB
                                    (ETerm (TCon d) : g)
                                    g'
                                    (SLCons (RANom (CoRefl unitBody)) u (wkSL wv sl))
                                    karr
                                    (worldHere wd)
                                    (invStep sig rt rsig gt sl gt sl Zero (RANom (CoRefl unitBody)) u wd (invBase sig rt gt g sl ss))
                                    (semSubExt sig rt rsig gt g sl (ETerm (TCon d)) wd ss (SemHitO (HitTerm iu du) LTHTerm (SPTerm (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) ru))))
                                    ( \g1 sl1 wd1 inv1 ss1 ->
                                        TROStep
                                            ( \ip@(Is p) ii@(Is i) dp di rp ri -> case lamsLenSucc Zero cbs of
                                                Refl -> case actTyAtTCon (lenEntries g1) Zero sl1 d of
                                                    Refl -> case wkSLId sl1 of
                                                        Refl -> case actTyAtConsShift (lenEntries g1) (RANom (CoRefl unitBody)) p sl1 (shiftTyN (Succ (lamsLen Zero cbs)) (arrsTy cbs rB)) of
                                                            Refl -> case inv1 (Is (arrsTy cbs rB)) karr of
                                                                InvRes lT eqT -> case skelArrs sig rt (lenEntries gt) sl cbs rB of
                                                                    Refl -> case eqT of
                                                                        Refl -> case actTyAtConsShift (lenEntries g1) (RANom (CoRefl unitBody)) i (SLCons (RANom (CoRefl unitBody)) p sl1) (shiftTyN (Succ (Succ (lamsLen Zero cbs))) rB) of
                                                                            Refl -> case actTyAtConsShift (lenEntries g1) (RANom (CoRefl unitBody)) p sl1 (shiftTyN (Succ (lamsLen Zero cbs)) rB) of
                                                                                Refl -> case inv1 (Is rB) (arrsRuntimeCod cbs karr) of
                                                                                    InvRes _ eqB -> case eqB of
                                                                                        Refl ->
                                                                                            ihS
                                                                                                g1
                                                                                                (SLCons (RANom (CoRefl unitBody)) i (SLCons (RANom (CoRefl unitBody)) p sl1))
                                                                                                wd1
                                                                                                ( semSubExt
                                                                                                    sig
                                                                                                    rt
                                                                                                    rsig
                                                                                                    g1
                                                                                                    (ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
                                                                                                    (SLCons (RANom (CoRefl unitBody)) p sl1)
                                                                                                    (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)))
                                                                                                    wd1
                                                                                                    (semSubExt sig rt rsig g1 (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) sl1 (ETerm (TCon d)) wd1 ss1 (SemHitO (HitTerm ip dp) LTHTerm (SPTerm (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) rp))))
                                                                                                    (SemHitO (HitTerm ii di) LTHTerm (SPTerm (R1Base lT ri)))
                                                                                                )
                                            )
                                    )

--------------------------------------------------------------------------------
-- The case of the fundamental theorem
--------------------------------------------------------------------------------

-- | The open fundamental theorem at 'LTyFixNat'.
fixNatFundO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    RolesSig sig rt ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) ->
    foreach (a :: Ty) (tm :: TermMode) (mp :: Ty) (cbs :: List LamB) (rB :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) ->
    foreach (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) ->
    SemSub sig rt gt sl g ->
    HasType sig g (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) ->
    LogicalKind sig g L0 (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) KType ->
    FundIH sig rt (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
    FundIH sig rt (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
    FundRes sig rt gt sl L0 (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB))
fixNatFundO sig rt ws rsig d m lNat gt g sl a tm mp cbs rB q r z tm2 mp2 a2 s tmA mfA mpA ss dF kF ihZ ihS =
    case actTyAtArr (lenEntries gt) Zero sl tmA mfA mpA (TCon d) (arrsTy cbs rB) of
        Refl -> case actTyAtTCon (lenEntries gt) Zero sl d of
            Refl -> case skel0Arr sig rt tmA (actTyAt (lenEntries gt) Zero sl mfA) (actTyAt (lenEntries gt) Zero sl mpA) (TCon d) (actTyAt (lenEntries gt) Zero sl (arrsTy cbs rB)) of
                Refl -> case skel0ConAppEq sig rt d [] lNat of
                    Refl -> case skelArrs sig rt (lenEntries gt) sl cbs rB of
                        Refl -> case lamsLenTelLift Zero (Succ Zero) cbs of
                            Refl ->
                                fixNatRedNO
                                    sig
                                    rt
                                    ws
                                    d
                                    m
                                    lNat
                                    gt
                                    sl
                                    a
                                    tm
                                    mp
                                    (telLift (Succ Zero) cbs)
                                    q
                                    r
                                    z
                                    tm2
                                    mp2
                                    a2
                                    s
                                    tmA
                                    mfA
                                    mpA
                                    (arrsTy cbs rB)
                                    (skelsAct sig rt (lenEntries gt) sl cbs)
                                    (skel0 sig rt (actTyAt (lenEntries gt) Zero sl rB))
                                    (hasTypeSubstList sig gt g sl [] (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (semSubToSubOk ss) dF)
                                    (natZeroO sig rt rsig d m lNat gt g sl cbs rB z ss (arrCodRuntime (LLiftedResult kF)) ihZ)
                                    (natSuccO sig rt rsig d m lNat gt g sl cbs rB s ss (arrCodRuntime (LLiftedResult kF)) ihS)
