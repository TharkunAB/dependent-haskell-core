{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Logical consistency of the standalone Slice 10a-1 logical fragment and
counterexamples showing why 'EFix'-freedom, acyclic newtypes, and strict
positivity are all necessary.

See Note [Slice 10a-1 vs 10a-2 vs 10b boundary].
-}
module DHCore.Dep.Logical.Consistency (
    -- * Logical consistency theorems
    logicalConsistent (..),
    logicalConsistentApp (..),

    -- * Necessity counterexamples in unconstrained 'HasType'
    VoidSig,
    voidSig (..),
    wfVoidSig (..),
    EFixVoidExpr,
    efixVoidExpr (..),
    efixInhabitsVoid (..),
    NegNewtypeSig,
    negNewtypeSig (..),
    wfNegNewtypeSig (..),
    NegNewtypeOmega,
    NegNewtypeVoidExpr,
    negNewtypeOmega (..),
    negNewtypeVoidExpr (..),
    negNewtypeInhabitsVoid (..),
    NegDataSig,
    negDataSig (..),
    wfNegDataSig (..),
    NegDataOmega,
    NegDataVoidExpr,
    negDataOmega (..),
    negDataVoidExpr (..),
    negDataInhabitsVoid (..),
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Fresh (fEEMatch, fTyTArr, fTyTCon, fTyTMultMany, fTyTTm)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Logical.Fundamental (logicalCanonicalData (..))
import DHCore.Dep.Logical.NbE (CanonicalData (..))
import DHCore.Dep.Logical.Typing (
    LogicalHasType (..),
    LogicalWfSig (..),
 )
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Lookup (..),
    MultProd (..),
    Sig,
    Slot (..),
    lookupAlgInd,
 )
import DHCore.Dep.Syntax (
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RCo (..),
    SlotTag (..),
    TermMode (..),
    Ty (..),
    tConApp (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    LookupEntry (..),
    RCoHas (..),
    RuntimeType (..),
    SlotMultsOk (..),
    SlotsOk (..),
    WfCon (..),
    WfCons (..),
    WfDecls (..),
    WfKinds (..),
    WfNew (..),
    WfSig,
    WfSlots (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Slice 10a-1 vs 10a-2 vs 10b boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Slice 10 is split into three explicit stages so readers can distinguish what
is proved today from what waits on future compiler features:

  * Slice 10a-1 (this module and its siblings under "DHCore.Dep.Logical"):
    standalone strict positivity and acyclic-newtype checking ('LogicalSig'),
    the stratified logical judgment ('LogicalHasType', with 'EFix' only in
    the recursor shape of 'LTyFixNat'), AVW17-style
    normalization ('logicalNormalize', 'logicalNormalizeRuntime',
    'logicalNormalizeNeed'), and logical consistency ('logicalConsistent',
    'logicalConsistentApp'). It requires no compiler changes and no @%L@/@%P@
    Core syntax.
  * Slice 10a-2 (planned under "DHCore.Dep.Sized"): standalone AVW17
    sized types (@Size@, @Size0@, @SizeUp@, @SizeMax@, @<#@, @<=#@, @ExtSize@,
    @Infty@) and sized normalization with guarded recursion and corecursion.
  * Slice 10b (separate branch once @system-de@ and @sized-types@ land in
    GHC): wiring GHC's @%L@/@%P@ Core modality, @GHC.Size@, and importer
    checks into "DHCore.Dep.Syntax" and "DHCore.Dep.Typing".

The three counterexamples below ('efixInhabitsVoid', 'negNewtypeInhabitsVoid',
'negDataInhabitsVoid') show that unconstrained 'HasType' inhabits an empty
datatype whenever any one of the three Slice 10a-1 guards is removed.
-}

--------------------------------------------------------------------------------
-- Logical consistency theorems
--------------------------------------------------------------------------------

-- | No closed logical term inhabits a nullary empty datatype @MkDecl [] []@.
logicalConsistent ::
    forall lvl a.
    foreach (sig :: Sig) (d :: Nat) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl [] []) ->
    LogicalHasType sig [] lvl e (TCon d) ->
    a
logicalConsistent sig d e lws ld de =
    logicalConsistentApp sig d [] [] e lws ld de

-- | No closed logical term inhabits any empty datatype @MkDecl ks []@ applied to @ts@.
logicalConsistentApp ::
    forall lvl a.
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl ks []) ->
    LogicalHasType sig [] lvl e (tConApp d ts) ->
    a
logicalConsistentApp sig d ks ts e lws ld de =
    case logicalCanonicalData sig d ks [] ts e lws ld de of
        CanonicalData _ _ _ _ lcon _ _ -> case lcon of {}

--------------------------------------------------------------------------------
-- Necessity counterexample 1: EFix inhabits Void
--------------------------------------------------------------------------------

-- | Signature containing only @data Void@ at declaration 0.
type VoidSig = [MkDecl [] []]

-- | Value-level copy of 'VoidSig'.
voidSig :: Sig
voidSig = [MkDecl [] []]

-- | 'VoidSig' is well formed in the kernel.
wfVoidSig :: WfSig VoidSig
wfVoidSig = WfDeclsCons WfKindsNil WfConsNil WfDeclsNil

-- | Non-terminating closed term @fix (x :: Void). x@ (type-level alias).
type EFixVoidExpr = EFix (TCon Zero) (EVar Zero)

-- | Non-terminating closed term @fix (x :: Void). x@.
efixVoidExpr :: Expr
efixVoidExpr = EFix (TCon Zero) (EVar Zero)

-- | Unconstrained 'HasType' inhabits @Void@ via 'EFix' even in a strictly positive signature.
efixInhabitsVoid :: HasType VoidSig [] EFixVoidExpr (TCon Zero)
efixInhabitsVoid = TyFix (KCon LHere) (TyVar EHere)

--------------------------------------------------------------------------------
-- Necessity counterexample 2: negative recursive newtype inhabits Void (no EFix)
--------------------------------------------------------------------------------

-- | Signature with @0 = data Void@ and @1 = newtype Bad = MkBad (Bad -> Void)@.
type NegNewtypeSig =
    [ MkDecl [] []
    , MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))
    ]

-- | Value-level copy of 'NegNewtypeSig'.
negNewtypeSig :: Sig
negNewtypeSig =
    [ MkDecl [] []
    , MkNewDecl [] (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))
    ]

-- | Scope witness helper for closed indexed field and representation types.
scopedClosedTy :: foreach (tree :: I.Ty (I.Bounds Zero Zero)) -> I.ImageTy (I.Bounds Zero Zero) (I.forgetTy tree)
scopedClosedTy tree = I.ImageTy (Is tree) Refl

-- | 'NegNewtypeSig' is well formed in the full kernel (though rejected by 'checkLogicalSig').
wfNegNewtypeSig :: WfSig NegNewtypeSig
wfNegNewtypeSig =
    WfDeclsCons
        WfKindsNil
        WfConsNil
        ( WfDeclsNew
            ( WfNew
                WfKindsNil
                (KArr (KTm TyMatch Refl) KMultMany (KCon (LThere LHere)) (KCon LHere))
                (scopedClosedTy (I.TArr ModeP (I.TTm (I.EMatch Unmatchable)) I.TMultMany (I.TCon (Succ Zero)) (I.TCon Zero) :: I.Ty (I.Bounds Zero Zero)))
            )
            WfDeclsNil
        )

-- | Self-application @\(x :: Bad). (x |> RCoNew Bad) x :: Bad -> Void@ (type-level alias).
type NegNewtypeOmega =
    ELam
        ModeP
        TMultMany
        (TCon (Succ Zero))
        (EApp (ECastR (EVar Zero) (RCoNew (Succ Zero) [])) (EVar Zero))

-- | Value-level copy of 'NegNewtypeOmega'.
negNewtypeOmega :: Expr
negNewtypeOmega =
    ELam
        ModeP
        TMultMany
        (TCon (Succ Zero))
        (EApp (ECastR (EVar Zero) (RCoNew (Succ Zero) [])) (EVar Zero))

-- | Curry's paradox @omega (omega |> sym (RCoNew Bad)) :: Void@ (type-level alias).
type NegNewtypeVoidExpr =
    EApp
        NegNewtypeOmega
        (ECastR NegNewtypeOmega (RCoSym (RCoNew (Succ Zero) [])))

-- | Value-level copy of 'NegNewtypeVoidExpr'.
negNewtypeVoidExpr :: Expr
negNewtypeVoidExpr =
    EApp
        negNewtypeOmega
        (ECastR negNewtypeOmega (RCoSym (RCoNew (Succ Zero) [])))

-- | Unconstrained 'HasType' inhabits @Void@ with a negative newtype and zero 'EFix'.
negNewtypeInhabitsVoid :: HasType NegNewtypeSig [] NegNewtypeVoidExpr (TCon Zero)
negNewtypeInhabitsVoid =
    let kBadToVoid :: HasKind NegNewtypeSig g (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero)) KType
        kBadToVoid = KArr (KTm TyMatch Refl) KMultMany (KCon (LThere LHere)) (KCon LHere)
        dOmega :: HasType NegNewtypeSig [] NegNewtypeOmega (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))
        dOmega =
            TyLam
                KMultMany
                (KCon (LThere LHere))
                ( TyApp
                    (TyCastR (TyVar EHere) (RCNew (LThere LHere) KArgsNil) kBadToVoid)
                    (TyVar EHere)
                )
                (fTyTCon Zero)
     in TyApp
            dOmega
            (TyCastR dOmega (RCSym (RCNew (LThere LHere) KArgsNil)) (KCon (LThere LHere)))

--------------------------------------------------------------------------------
-- Necessity counterexample 3: negative datatype inhabits Void (no EFix, no newtype)
--------------------------------------------------------------------------------

-- | Signature with @0 = data Void@ and @1 = data Bad = MkBad (Bad -> Void)@.
type NegDataSig =
    [ MkDecl [] []
    , MkDecl [] [MkCon [SField TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))]]
    ]

-- | Value-level copy of 'NegDataSig'.
negDataSig :: Sig
negDataSig =
    [ MkDecl [] []
    , MkDecl [] [MkCon [SField TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))]]
    ]

-- | 'NegDataSig' is well formed in the full kernel (though rejected by 'checkLogicalSig').
wfNegDataSig :: WfSig NegDataSig
wfNegDataSig =
    WfDeclsCons
        WfKindsNil
        WfConsNil
        ( WfDeclsCons
            WfKindsNil
            ( WfConsCons
                ( WfCon
                    ( WfSlotsField
                        KMultMany
                        (scopedClosedTy (I.TMultMany :: I.Ty (I.Bounds Zero Zero)))
                        (KArr (KTm TyMatch Refl) KMultMany (KCon (LThere LHere)) (KCon LHere))
                        (scopedClosedTy (I.TArr ModeP (I.TTm (I.EMatch Unmatchable)) I.TMultMany (I.TCon (Succ Zero)) (I.TCon Zero) :: I.Ty (I.Bounds Zero Zero)))
                        WfSlotsNil
                    )
                )
                WfConsNil
            )
            WfDeclsNil
        )

-- | Self-application @\(x :: Bad). (case x of MkBad f -> f) x :: Bad -> Void@ (type-level alias).
type NegDataOmega =
    ELam
        ModeP
        TMultMany
        (TCon (Succ Zero))
        ( EApp
            ( ECase
                TMultMany
                (EVar Zero)
                (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))
                [ELam ModeP TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero)) (EVar Zero)]
            )
            (EVar Zero)
        )

-- | Value-level copy of 'NegDataOmega'.
negDataOmega :: Expr
negDataOmega =
    ELam
        ModeP
        TMultMany
        (TCon (Succ Zero))
        ( EApp
            ( ECase
                TMultMany
                (EVar Zero)
                (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))
                [ELam ModeP TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero)) (EVar Zero)]
            )
            (EVar Zero)
        )

-- | Curry's paradox @omega (MkBad omega) :: Void@ (type-level alias).
type NegDataVoidExpr =
    EApp
        NegDataOmega
        (ECon (Succ Zero) Zero [] [TagTm] [] [] [NegDataOmega])

-- | Value-level copy of 'NegDataVoidExpr'.
negDataVoidExpr :: Expr
negDataVoidExpr =
    EApp
        negDataOmega
        (ECon (Succ Zero) Zero [] [TagTm] [] [] [negDataOmega])

-- | Unconstrained 'HasType' inhabits @Void@ with a negative datatype, zero 'EFix', and zero newtypes.
negDataInhabitsVoid :: HasType NegDataSig [] NegDataVoidExpr (TCon Zero)
negDataInhabitsVoid =
    let kBadToVoid :: HasKind NegDataSig g (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero)) KType
        kBadToVoid = KArr (KTm TyMatch Refl) KMultMany (KCon (LThere LHere)) (KCon LHere)
        dIdBadToVoid ::
            HasType
                NegDataSig
                [ETerm (TCon (Succ Zero))]
                (ELam ModeP TMultMany (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero)) (EVar Zero))
                ( TArr
                    ModeP
                    (TTm (EMatch Unmatchable))
                    TMultMany
                    (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))
                    (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))
                )
        dIdBadToVoid =
            TyLam
                KMultMany
                kBadToVoid
                (TyVar EHere)
                (fTyTArr ModeP (fTyTTm (fEEMatch Unmatchable)) fTyTMultMany (fTyTCon (Succ Zero)) (fTyTCon Zero))
        dOmega :: HasType NegDataSig [] NegDataOmega (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon (Succ Zero)) (TCon Zero))
        dOmega =
            TyLam
                KMultMany
                (KCon (LThere LHere))
                ( TyApp
                    ( TyCase
                        KMultMany
                        (TyVar EHere)
                        (lookupAlgInd (LThere LHere))
                        KArgsNil
                        (LiftedResult kBadToVoid)
                        (AltsCons (SlotMultsField MPManyL SlotMultsNil) dIdBadToVoid AltsNil)
                    )
                    (TyVar EHere)
                )
                (fTyTCon Zero)
     in TyApp
            dOmega
            (TyCon (lookupAlgInd (LThere LHere)) LHere KArgsNil (SlotsField dOmega SlotsNil))
