{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The case of the closed fundamental theorem at a recursor-shaped fixed
point (PLAN.md, Slice 15, D1, step 3).

See Note [The closed fundamental theorem at recursor-shaped fixed points].
-}
module DHCore.Dep.Logical.FixNatFund (
    ClosedIH,
    fixNatFund,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Logical.FixNat (
    LamB (..),
    NatDecl,
    NatSuccHypN,
    NatZeroHypN,
    TelLeaf (..),
    TelRed (..),
    appSL (..),
    arrDomKind,
    arrsTy (..),
    arrsTyClose,
    closeCbs (..),
    closeEAtAppend,
    closeTAtAppendShift,
    closeTAtShiftNCancel,
    closeTAtTCon,
    fixNatRedN,
    lamsLen (..),
    lamsLenSucc,
    lamsLenTelLift,
    natFixN (..),
    skArrs (..),
    skel0Arr,
    skelArrsTy,
    skels (..),
    telCtx (..),
    telLift (..),
    telLiftClose,
 )
import DHCore.Dep.Logical.FixNatAct (closeNatFixN)
import DHCore.Dep.Logical.NbE (
    CloseSub (..),
    Red0,
    Red1 (..),
    SemHit (..),
    SubList (..),
    closeE (..),
    closeEAt (..),
    closeEntryAtTerm,
    closeHasType,
    closeKAtType,
    closeLogicalKind,
    closeT (..),
    closeTAt (..),
    closeTAtArr,
    skel0ConAppEq,
 )
import DHCore.Dep.Logical.Open.FundTerm (arrCodRuntime)
import DHCore.Dep.Logical.Skeleton (SkelTy (..), skel0 (..))
import DHCore.Dep.Logical.SubAction (lenSL (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalKArgs (..), LogicalKind (..), LogicalRuntimeType (..))
import DHCore.Dep.Sig (Lookup, RoleTable, Sig)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), TermMode (..), Ty (..), shiftTyN (..))
import DHCore.Dep.Typing (Entry (..), HasType, WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [The closed fundamental theorem at recursor-shaped fixed points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'fixNatFund' is the case of the closed fundamental theorem at the logical
typing rule of recursor-shaped fixed points (PLAN.md, Slice 15, D1,
step 3). The term is

    natFixN d a tm mp (telLift 1 cbs) q r z tm2 mp2 a2 s

at the type @TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)@. The binder types
@cbs@ and the result type @rB@ are in the context @g@ of the fixed point.
Let @n@ be the number of binders.

'closeNatFixN' closes the term part by part, and 'telLiftClose' and
'arrsTyClose' close the telescope and the type. 'fixNatRedN' then gives
the result from the hypotheses 'NatZeroHypN' and 'NatSuccHypN'. This
module derives the hypotheses from the induction hypotheses of @z@ and @s@
('ClosedIH').

'telC' goes through the telescope by induction on @cbs@. It keeps the
closing list @acc@ of the arguments so far (the scrutinee is the last
entry) and a 'CloseSub' of the context up to the current binder at the
list @appSL acc sl@. In the context, binder @j@ has the type
@shiftTyN k cb@, where @cb@ is its type in @g@ and @k = lenSL acc@.
'closeTAtAppendShift' closes this type to @cb@ closed by @sl@. The
skeletons of the binders are 'skels' of the closed binder types, and
'skelArrsTy' relates them to the skeleton of the type of the fixed point.
The 'LogicalKind' premise of the type of the fixed point gives the kind of
each binder type ('arrDomKind', 'arrCodRuntime').

At the leaf, @lenSL acc = n + 1@. 'closeEAtAppend' splits the closing list
of the context of @z@ into @sl@ at the depth @n + 1@, which closes the
part of the term, and @acc@. The step leaf adds the predecessor @p@ and
the hypothesis @i@ of type @arrsTy cbs rB@, lifted past @n + 2@ entries.

A term-level closing list writes the dummy evidence 'DummyK' out in full,
because a nullary function such as 'unitBody' does not reduce in types.
-}

-- | The closed induction hypothesis of a premise: reducibility under each closing list of its context.
type ClosedIH :: Sig -> RoleTable -> List Entry -> Expr -> Ty -> Type
type ClosedIH sig rt g e t =
    forall (sl :: SubList).
    Is sl ->
    CloseSub sig rt g sl ->
    Red0 sig rt (skel0 sig rt (closeT sl t)) (closeE sl e)

-- | The leaf of 'telC': the relation at the leaf from the closing list of the full context.
type LeafC :: Sig -> RoleTable -> List Entry -> SubList -> Nat -> SkelTy -> TelLeaf -> Type
type LeafC sig rt gfull sl n skB leaf =
    forall (acc :: SubList).
    Is acc ->
    lenSL acc :~: n ->
    CloseSub sig rt gfull (appSL acc sl) ->
    TelRed sig rt [] [] skB acc leaf

{- | From the closing list of the context of the leaf to 'TelRed', by
induction on the telescope. See Note [The closed fundamental theorem at
recursor-shaped fixed points].
-}
telC ::
    foreach (sig :: Sig) (rt :: RoleTable) (sl :: SubList) (skB :: SkelTy) (leaf :: TelLeaf) ->
    foreach (k :: Nat) (cbs :: List LamB) (rB :: Ty) (g1 :: List Entry) (acc :: SubList) ->
    lenSL acc :~: k ->
    LogicalRuntimeType sig [] L0 (arrsTy (closeCbs Zero sl cbs) (closeTAt Zero sl rB)) ->
    CloseSub sig rt g1 (appSL acc sl) ->
    LeafC sig rt (telCtx (telLift k cbs) g1) sl (lamsLen k cbs) skB leaf ->
    TelRed sig rt (telLift k (closeCbs Zero sl cbs)) (skels sig rt (closeCbs Zero sl cbs)) skB acc leaf
telC _ _ _ _ _ _ [] _ _ acc len _ cs lf = lf (Is acc) len cs
telC sig rt sl skB leaf k (MkLamB _ _ a : cbs) rB g1 acc len karr cs lf =
    TRCons
        ( \(Is u) du ru -> case len of
            Refl -> case closeTAtShiftNCancel acc (closeTAt Zero sl a) of
                Refl -> case closeEntryAtTerm Zero (appSL acc sl) (shiftTyN k a) of
                    Refl -> case closeTAtAppendShift acc sl a of
                        Refl ->
                            telC
                                sig
                                rt
                                sl
                                skB
                                leaf
                                (Succ k)
                                cbs
                                rB
                                (ETerm (shiftTyN k a) : g1)
                                (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u acc)
                                Refl
                                (arrCodRuntime karr)
                                (CSCons cs (SHTerm (Is u) du (R1Base (LLiftedResult (arrDomKind karr)) ru)))
                                lf
        )

-- | The zero hypothesis of 'fixNatRedN' from the induction hypothesis of the zero branch.
natZeroC ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (g :: List Entry) (sl :: SubList) (cbs :: List LamB) (rB :: Ty) (z :: Expr) ->
    CloseSub sig rt g sl ->
    LogicalRuntimeType sig [] L0 (arrsTy (closeCbs Zero sl cbs) (closeTAt Zero sl rB)) ->
    ClosedIH sig rt (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
    NatZeroHypN sig rt d (telLift (Succ Zero) (closeCbs Zero sl cbs)) (skels sig rt (closeCbs Zero sl cbs)) (skel0 sig rt (closeTAt Zero sl rB)) (closeEAt (lamsLen (Succ Zero) cbs) sl z)
natZeroC sig rt d _ lNat g sl cbs rB z cs karr ihZ (Is u) du ru =
    case closeEntryAtTerm Zero sl (TCon d) of
        Refl -> case closeTAtTCon Zero sl d of
            Refl -> case skel0ConAppEq sig rt d [] lNat of
                Refl ->
                    telC
                        sig
                        rt
                        sl
                        (skel0 sig rt (closeTAt Zero sl rB))
                        (LeafE (closeEAt (lamsLen (Succ Zero) cbs) sl z))
                        (Succ Zero)
                        cbs
                        rB
                        (ETerm (TCon d) : g)
                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u SLNil)
                        Refl
                        karr
                        (CSCons cs (SHTerm (Is u) du (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) ru)))
                        ( \(Is acc) len csf -> case len of
                            Refl -> case lamsLenSucc Zero cbs of
                                Refl -> case closeEAtAppend Zero acc sl z of
                                    Refl -> case closeTAtAppendShift acc sl rB of
                                        Refl -> TRLeaf (ihZ (Is (appSL acc sl)) csf)
                        )

-- | The successor hypothesis of 'fixNatRedN' from the induction hypothesis of the step body.
natSuccC ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (g :: List Entry) (sl :: SubList) (cbs :: List LamB) (rB :: Ty) (s :: Expr) ->
    CloseSub sig rt g sl ->
    LogicalRuntimeType sig [] L0 (arrsTy (closeCbs Zero sl cbs) (closeTAt Zero sl rB)) ->
    ClosedIH sig rt (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
    NatSuccHypN sig rt d (telLift (Succ Zero) (closeCbs Zero sl cbs)) (skels sig rt (closeCbs Zero sl cbs)) (skel0 sig rt (closeTAt Zero sl rB)) (arrsTy (closeCbs Zero sl cbs) (closeTAt Zero sl rB)) (closeEAt (lamsLen (Succ (Succ (Succ Zero))) cbs) sl s)
natSuccC sig rt d _ lNat g sl cbs rB s cs karr ihS (Is u) du ru =
    case closeEntryAtTerm Zero sl (TCon d) of
        Refl -> case closeTAtTCon Zero sl d of
            Refl -> case skel0ConAppEq sig rt d [] lNat of
                Refl ->
                    telC
                        sig
                        rt
                        sl
                        (skel0 sig rt (closeTAt Zero sl rB))
                        (LeafStep d (arrsTy (closeCbs Zero sl cbs) (closeTAt Zero sl rB)) (skArrs (skels sig rt (closeCbs Zero sl cbs)) (skel0 sig rt (closeTAt Zero sl rB))) (closeEAt (lamsLen (Succ (Succ (Succ Zero))) cbs) sl s))
                        (Succ Zero)
                        cbs
                        rB
                        (ETerm (TCon d) : g)
                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u SLNil)
                        Refl
                        karr
                        (CSCons cs (SHTerm (Is u) du (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) ru)))
                        ( \(Is acc) len csf ->
                            TRStep
                                ( \(Is p) (Is i) dp di rp ri -> case len of
                                    Refl -> case lamsLenSucc Zero cbs of
                                        Refl -> case lamsLenSucc (Succ Zero) cbs of
                                            Refl -> case lamsLenSucc (Succ (Succ Zero)) cbs of
                                                Refl -> case closeEntryAtTerm Zero (appSL acc sl) (TCon d) of
                                                    Refl -> case closeTAtTCon Zero (appSL acc sl) d of
                                                        Refl -> case closeEntryAtTerm Zero (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p (appSL acc sl)) (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) of
                                                            Refl -> case closeTAtAppendShift (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p acc) sl (arrsTy cbs rB) of
                                                                Refl -> case arrsTyClose Zero sl cbs rB of
                                                                    Refl -> case skelArrsTy sig rt (closeCbs Zero sl cbs) (closeTAt Zero sl rB) of
                                                                        Refl -> case closeEAtAppend Zero (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) i (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p acc)) sl s of
                                                                            Refl -> case closeTAtAppendShift (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) i (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p acc)) sl rB of
                                                                                Refl ->
                                                                                    ihS
                                                                                        (Is (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) i (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) p (appSL acc sl))))
                                                                                        ( CSCons
                                                                                            (CSCons csf (SHTerm (Is p) dp (R1Base (LLiftedResult (LKConApp (Is d) (Is []) lNat LKArgsNil)) rp)))
                                                                                            (SHTerm (Is i) di (R1Base karr ri))
                                                                                        )
                                )
                        )

{- | The closed fundamental theorem at the logical typing rule of
recursor-shaped fixed points. See Note [The closed fundamental theorem at
recursor-shaped fixed points].
-}
fixNatFund ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (m :: Ty) ->
    Lookup sig d (NatDecl m d) ->
    foreach (g :: List Entry) (sl :: SubList) ->
    foreach (a :: Ty) (tm :: TermMode) (mp :: Ty) (cbs :: List LamB) (rB :: Ty) (q :: Ty) (r :: Ty) (z :: Expr) (tm2 :: TermMode) (mp2 :: Ty) (a2 :: Ty) (s :: Expr) (tmA :: TermMode) (mfA :: Ty) (mpA :: Ty) ->
    CloseSub sig rt g sl ->
    HasType sig g (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) ->
    LogicalKind sig g L0 (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) KType ->
    ClosedIH sig rt (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
    ClosedIH sig rt (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
    Red0 sig rt (skel0 sig rt (closeT sl (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)))) (closeE sl (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s))
fixNatFund sig rt ws d m lNat g sl a tm mp cbs rB q r z tm2 mp2 a2 s tmA mfA mpA cs dF kF ihZ ihS =
    case closeNatFixN Zero sl d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s of
        Refl -> case telLiftClose (Succ Zero) Zero sl cbs of
            Refl -> case lamsLenTelLift (Succ Zero) (Succ Zero) cbs of
                Refl -> case lamsLenTelLift (Succ (Succ (Succ Zero))) (Succ Zero) cbs of
                    Refl -> case closeTAtArr Zero sl tmA mfA mpA (TCon d) (arrsTy cbs rB) of
                        Refl -> case closeTAtTCon Zero sl d of
                            Refl -> case arrsTyClose Zero sl cbs rB of
                                Refl -> case skel0Arr sig rt tmA (closeTAt Zero sl mfA) (closeTAt Zero sl mpA) (TCon d) (arrsTy (closeCbs Zero sl cbs) (closeTAt Zero sl rB)) of
                                    Refl -> case skel0ConAppEq sig rt d [] lNat of
                                        Refl -> case skelArrsTy sig rt (closeCbs Zero sl cbs) (closeTAt Zero sl rB) of
                                            Refl -> case closeKAtType Zero sl of
                                                Refl ->
                                                    fixNatRedN
                                                        sig
                                                        rt
                                                        ws
                                                        d
                                                        m
                                                        lNat
                                                        (closeTAt Zero sl a)
                                                        tm
                                                        (closeTAt (Succ Zero) sl mp)
                                                        (telLift (Succ Zero) (closeCbs Zero sl cbs))
                                                        (closeTAt (lamsLen (Succ (Succ Zero)) (telLift (Succ Zero) cbs)) sl q)
                                                        (closeTAt (lamsLen (Succ (Succ Zero)) (telLift (Succ Zero) cbs)) sl r)
                                                        (closeEAt (lamsLen (Succ Zero) cbs) sl z)
                                                        tm2
                                                        (closeTAt (lamsLen (Succ (Succ Zero)) (telLift (Succ Zero) cbs)) sl mp2)
                                                        (closeTAt (lamsLen (Succ (Succ Zero)) (telLift (Succ Zero) cbs)) sl a2)
                                                        (closeEAt (lamsLen (Succ (Succ (Succ Zero))) cbs) sl s)
                                                        (skels sig rt (closeCbs Zero sl cbs))
                                                        (skel0 sig rt (closeTAt Zero sl rB))
                                                        (closeHasType sig rt g sl (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) cs dF)
                                                        (natZeroC sig rt d m lNat g sl cbs rB z cs (arrCodRuntime (LLiftedResult (closeLogicalKind sig rt g sl (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) KType cs kF))) ihZ)
                                                        (natSuccC sig rt d m lNat g sl cbs rB s cs (arrCodRuntime (LLiftedResult (closeLogicalKind sig rt g sl (TArr tmA mfA mpA (TCon d) (arrsTy cbs rB)) KType cs kF))) ihS)
