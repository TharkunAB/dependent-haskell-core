{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and proof-forcing tests for Merge #25: elevated @-XLogicalTypes@
(@TermMode@ @ModeL@/@ModeP@, "DHCore.Dep.Logical.ModeCheck", System T SN
bridge) and elevated @-XSizedTypes@ (@TSize@/@TExtSize@, @MkCoDecl@,
@SizeOrdEv@, @SizeSubEv@, @TDelayed@/@EDelay@/@EForce@/@ECoerceSize@, and
"DHCore.Dep.Sized.CoreBridge").
-}
module DepElevated (
    elevatedTests,
    noModeEqArr,
    noModeEqAll,
    noModeEqPi,
    noFixInLogicalMode,
    noCoDeclInLogicalMode,
    size0NotLtSize0,
    inftyNotLeFin,
) where

import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Complete (absurdClosed)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Fresh (FreshTy (..), Neq (..), fTyTCon)
import DHCore.Dep.Hilbert.SystemTCompile (CompiledSN (..))
import DHCore.Dep.Logical (checkLogicalSig, mkLogicalWfSig)
import DHCore.Dep.Logical.ModeCheck (
    LookupMode (..),
    ModeOk (..),
    logicalModeToSystemTSN,
    noCoDeclInLogicalMode,
    noFixInLogicalMode,
 )
import DHCore.Dep.Sig (Con (..), Decl (..), Lookup (..), Sig, Slot (..))
import DHCore.Dep.Sized.CoreBridge (
    CastFreeSizeOrd (..),
    SizeOrdHolds (..),
    declSizeVariances,
    evalCoreExtSize,
    evalCoreSize,
    inftyNotLeFin,
    size0NotLtSize0,
    sizeOrdSound,
 )
import DHCore.Dep.Sized.Variance (Polarity (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RetVis (..),
    SizeOrdEv (..),
    SizeOrdRel (..),
    SizeSort (..),
    SizeSubEv (..),
    TermMode (..),
    Ty (..),
 )
import DHCore.Dep.Typing (Apart (..), CoHas, HasKind (..), LookupEntry (..), SizeOrdHas (..), WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (NatInf (..), ltZeroSucc)
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

n0, n1, n2, n3 :: Nat
n0 = Zero
n1 = Succ Zero
n2 = Succ n1
n3 = Succ n2

uFlag :: Ty
uFlag = TTm (EMatch Unmatchable)

-- | Minimal signature with Peano Nat (index 0).
natSig :: Sig
natSig =
    MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]] : []

-- | Minimal signature with inductive SNat (index 0) and coinductive CoBox (index 1).
sizedCoreSig :: Sig
sizedCoreSig =
    MkDecl
        [KTy TSize]
        [ MkCon []
        , MkCon [SEx (KTy TSize), SSizeOrd SizeLt SortSize (TVar n0) (TVar n1), SField TMultMany (TApp (TCon n0) (TVar n1))]
        ]
        : MkCoDecl [KTy TSize, KType] [MkCon [SField TMultMany (TVar n0)]]
        : []

-- | Type-level proof: closed nominal coercion cannot equate %L and %P arrows.
noModeEqArr ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TArr ModeL uFlag TMultMany TMatchability TMatchability) (TArr ModeP uFlag TMultMany TMatchability TMatchability) ->
    Void
noModeEqArr sig ws co dco = absurdClosed sig ws co dco (ApartArrMode (NeqGt ltZeroSucc))

-- | Type-level proof: closed nominal coercion cannot equate %L and %P foralls.
noModeEqAll ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TAll ModeL uFlag KType (TVar n0)) (TAll ModeP uFlag KType (TVar n0)) ->
    Void
noModeEqAll sig ws co dco = absurdClosed sig ws co dco (ApartAllMode (NeqGt ltZeroSucc))

-- | Type-level proof: closed nominal coercion cannot equate %L and %P Pi types.
noModeEqPi ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (co :: Co) ->
    CoHas sig [] co (TPi ModeL Required TMultMany TMatchability TMatchability) (TPi ModeP Required TMultMany TMatchability TMatchability) ->
    Void
noModeEqPi sig ws co dco = absurdClosed sig ws co dco (ApartPiMode (NeqGt ltZeroSucc))

-- | Check a closed expression with 'checkClosed' and force its derivation size.
accepts :: Sig -> Expr -> Bool
accepts sig e = case checkClosed sig e of
    Just (Checked _ _ d) -> derivSize d > 0
    Nothing -> False

-- | Reject an ill-typed closed expression with 'checkClosed' (assuming 'wfSig').
rejects :: Sig -> Expr -> Bool
rejects sig e = case wfSig sig of
    Nothing -> False
    Just _ -> case checkClosed sig e of
        Nothing -> True
        Just _ -> False

elevatedTests :: List (Tuple2 String Bool)
elevatedTests =
    [
        ( "elevated ModeOk -> logicalModeToSystemTSN bridges %L Nat identity to SNT"
        , case (wfSig natSig, checkLogicalSig natSig) of
            (Just ws, Just lsig) ->
                let lws = mkLogicalWfSig natSig ws lsig
                    dm :: ModeOk natSig [] [] ModeL (ELam ModeL TMultMany (TCon n0) (EVar n0)) (TArr ModeL uFlag TMultMany (TCon n0) (TCon n0))
                    dm = MO_Lam KMultMany (KCon LHere) (MO_VarL EHere LMHere) (fTyTCon n0)
                 in case logicalModeToSystemTSN natSig (ELam ModeL TMultMany (TCon n0) (EVar n0)) (TArr ModeL uFlag TMultMany (TCon n0) (TCon n0)) lws dm of
                        Just (MkCompiledSN _ _ tt _ hSys _ sn) -> hSys `seq` sn `seq` (tt == tt)
                        Nothing -> False
            _ -> False
        )
    ,
        ( "elevated SizeOrdHas soundness into U7 NatInf (Size0 <= SizeUp Size0 and Fin Size0 < Infty)"
        , let dLe :: SizeOrdHas [] [] (SOrdZeroLe (TSizeUp TSize0)) (TSizeLe SortSize TSize0 (TSizeUp TSize0))
              dLe = SO_ZeroLe (KSizeUp KSize0)
              dLt :: SizeOrdHas [] [] (SOrdFinInf TSize0) (TSizeLt SortExtSize TSize0 TSizeInfty)
              dLt = SO_FinInf KSize0
              okLe = case sizeOrdSound (SOrdZeroLe (TSizeUp TSize0)) dLe CF_ZeroLe of
                HoldsSizeLe h -> h `seq` True
              okLt = case sizeOrdSound (SOrdFinInf TSize0) dLt CF_FinInf of
                HoldsExtLt h -> h `seq` True
           in okLe
                && okLt
                && evalCoreSize (TSizeUp TSize0) == Succ Zero
                && evalCoreExtSize TSizeInfty == Infty
                && evalCoreExtSize (TSizeFin (TSizeUp TSize0)) == FinNat (Succ Zero)
        )
    ,
        ( "elevated TSizeMax non-injectivity: distinct arguments evaluate to equal ordinals"
        , evalCoreSize (TSizeMax TSize0 (TSizeUp TSize0)) == evalCoreSize (TSizeMax (TSizeUp TSize0) TSize0)
            && TSize0 /= TSizeUp TSize0
        )
    ,
        ( "elevated in-kernel declSizeVariances infers covariant SNat, contravariant Stream, and irrelevant CoBox"
        , let streamDecl = MkCoDecl [KTy TSize] [MkCon [SField TMultMany (TDelayed SortSize (TVar n0) (TCon n0))]]
           in case sizedCoreSig of
                (snatDecl : coboxDecl : []) ->
                    declSizeVariances snatDecl == [Pos]
                        && declSizeVariances streamDecl == [Neg]
                        && declSizeVariances coboxDecl == [Irr, Irr]
                _ -> False
        )
    ,
        ( "elevated kernel accepts %L lambda, EDelay, EForce, and ECoerceSize SubDelay"
        , let lamL = ELam ModeL TMultMany TMatchability (EVar n0)
              mkDelay =
                ETLam
                    ModeP
                    (KTy TSize)
                    ( EDelay
                        SortSize
                        (TVar n0)
                        (TCon n0)
                        (ETLam ModeP (KTy TSize) (ESizeOrdLam (TSizeLt SortSize (TVar n0) (TVar n1)) (ECon n0 n0 [TVar n1] [] [] [] [])))
                    )
              subDelay =
                ETLam
                    ModeP
                    (KTy TSize)
                    ( ETLam
                        ModeP
                        (KTy TSize)
                        ( ESizeOrdLam
                            (TSizeLe SortSize (TVar n0) (TVar n1))
                            ( ELam
                                ModeP
                                TMultMany
                                (TDelayed SortSize (TVar n2) (TCon n0))
                                ( ECoerceSize
                                    (EVar n0)
                                    ( SubDelay
                                        SortSize
                                        (TVar n3)
                                        (TVar n2)
                                        (TCon n0)
                                        (TCon n0)
                                        (SOrdVar n1)
                                        (SubRefl (TApp (TCon n0) (TVar n1)))
                                    )
                                )
                            )
                        )
                    )
           in accepts [] lamL && accepts sizedCoreSig mkDelay && accepts sizedCoreSig subDelay
        )
    ,
        ( "negative control: kernel rejects %L -> %P coercion cast"
        , rejects
            []
            ( ELam
                ModeP
                TMultMany
                (TArr ModeL uFlag TMultMany TMatchability TMatchability)
                (ECast (EVar n0) (CoArr ModeP uFlag (CoRefl TMultMany) (CoRefl TMatchability) (CoRefl TMatchability)))
            )
        )
    ,
        ( "negative control: kernel rejects ill-kinded Infty <# Infty (bounded Size LHS)"
        , rejects
            []
            (ESizeOrdLam (TSizeLt SortExtSize TSizeInfty TSizeInfty) (EMatch Matchable))
        )
    ,
        ( "negative control: kernel rejects SizeUp Infty (SizeUp requires Size, not ExtSize)"
        , rejects
            []
            (ELam ModeP TMultMany (TSizeLe SortSize (TSizeUp TSizeInfty) TSize0) (EMatch Matchable))
        )
    ,
        ( "negative control: kernel rejects non-injective TSizeMax decomposition via CoDom"
        , rejects
            []
            ( ECoLam
                (TSizeMax TSize0 (TSizeUp TSize0))
                (TSizeMax (TSizeUp TSize0) TSize0)
                (ECast (EMatch Matchable) (CoDom (CoVar n0)))
            )
        )
    ]
