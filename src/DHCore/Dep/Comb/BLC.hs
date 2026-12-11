{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The Dependent Core part of the BLC backend: the probe-freeness of
'rtermToLam', the pure compile functions, the round-trip theorems, and the
adequacy theorems 'typedStepsToBLC' and 'typedStepsToBLCOpt'. It
re-exports "Data.Lambda.Binary.Properties.Dependent", which holds the rest.

See Note [Verified BLC compilation, 25-bit Y_Tromp, and optimization] in
"Data.Lambda.Binary.Properties.Dependent".
-}
module DHCore.Dep.Comb.BLC (
    -- * Pure and probe-free lambda invariants
    PureLam (..),
    NoProbeLam (..),
    NoProbeLams (..),
    pureLamToNoProbe,
    yTrompPure,
    elimYLamPure,
    pureLamShift,
    pureLamSubst,
    optAppPure,
    optLamAppPure,
    optLamPure,
    optLamIterPure,
    hoistDupPure,
    rtermToLamNoProbe,
    compileBLCTermPure,
    compileBLCOptTermPure,

    -- * Exact BLC bit-length and prefix codec round-trip (Tromp 2006/2008)
    yTrompBitLen,
    lenEncodeVarAcc,
    lenEncodeBLCAcc,
    blcBitLenExact,
    decodeBLCVarRest,
    decodeBLCAtFuel,
    blcRoundTrip,
    compileBLCRoundTrip,
    compileBLCOptRoundTrip,

    -- * 25-bit Y_Tromp joinability and LamStep -> BetaStep simulation
    betaStepsLam,
    betaStepsAppL,
    betaStepsAppR,
    betaStepsApp,
    joinSymBeta,
    joinTransBeta,
    lamStepTarget,
    elimYLamShift,
    elimYLamSubst,
    yTrompJoin,
    elimYLamStepJoin,
    elimYLamStepsJoin,

    -- * Soundness of dead/linear beta-contraction and duplicate hoisting
    eqLTermSound,
    optAppSound,
    optLamAppSound,
    optLamSound,
    optLamIterSound,
    hoistDupAppSound,
    hoistDupCheckSound,
    hoistDupApp1Sound,
    hoistDupSound,
    blcOptJoin,

    -- * End-to-end Dependent Core -> BLC adequacy
    typedStepsToBLC,
    typedStepsToBLCOpt,
) where

import DHCore.Dep.Comb.BLCSyntax (compileBLC (..), compileBLCOpt (..), decodeBLC (..), elimYLam (..), hoistDup (..), optLamIter (..))
import DHCore.Dep.Comb.Iota (BetaStep (..))
import DHCore.Dep.Comb.Lambda (conCount (..), lowerArgs (..), rtermToLam (..), rtermsToLam (..))
import DHCore.Dep.Comb.Scott (PureRTerm, typedStepsToLam)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.Syntax (Expr, SlotTag (..))
import DHCore.Dep.Typing (HasType, WfSig)
import Data.Codec.PrefixBit.Dependent (Bit (..))
import Data.Lambda.Binary.Properties.Dependent
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

noProbeLowerArgs :: foreach (sig :: Sig) (ord :: List SlotTag) (es :: List RTerm) -> NoProbeLams (lowerArgs sig ord es)
noProbeLowerArgs _ [] _ = NPLNil
noProbeLowerArgs sig (TagTy : ord) es = NPLCons (NPLLam NPLVar) (noProbeLowerArgs sig ord es)
noProbeLowerArgs sig (TagTyK : ord) es = NPLCons (NPLLam NPLVar) (noProbeLowerArgs sig ord es)
noProbeLowerArgs sig (TagTyArr : ord) es = NPLCons (NPLLam NPLVar) (noProbeLowerArgs sig ord es)
noProbeLowerArgs sig (TagCo : ord) es = NPLCons (NPLLam NPLVar) (noProbeLowerArgs sig ord es)
noProbeLowerArgs _ (TagPrim : _) [] = NPLNil
noProbeLowerArgs sig (TagPrim : ord) (e : es) =
    NPLCons (NPLLam (noProbeShift Zero (rtermToLam sig e) (rtermToLamNoProbe sig e))) (noProbeLowerArgs sig ord es)
noProbeLowerArgs _ (TagTm : _) [] = NPLNil
noProbeLowerArgs sig (TagTm : ord) (e : es) = NPLCons (rtermToLamNoProbe sig e) (noProbeLowerArgs sig ord es)

rtermsToLamNoProbe :: foreach (sig :: Sig) (es :: List RTerm) -> NoProbeLams (rtermsToLam sig es)
rtermsToLamNoProbe _ [] = NPLNil
rtermsToLamNoProbe sig (e : es) = NPLCons (rtermToLamNoProbe sig e) (rtermsToLamNoProbe sig es)

-- | Every erased runtime term lowers via 'rtermToLam' to a probe-free lambda term.
rtermToLamNoProbe :: foreach (sig :: Sig) (r :: RTerm) -> NoProbeLam (rtermToLam sig r)
rtermToLamNoProbe _ (RVar _) = NPLVar
rtermToLamNoProbe sig (RLam b) = NPLLam (rtermToLamNoProbe sig b)
rtermToLamNoProbe sig (RApp f a) = NPLApp (rtermToLamNoProbe sig f) (rtermToLamNoProbe sig a)
rtermToLamNoProbe sig (RBox b) = NPLLam (rtermToLamNoProbe sig b)
rtermToLamNoProbe sig (RUnbox e) = NPLApp (rtermToLamNoProbe sig e) (NPLLam NPLVar)
rtermToLamNoProbe sig (RCoLam b) = NPLLam (rtermToLamNoProbe sig b)
rtermToLamNoProbe sig (RCoApp e) = NPLApp (rtermToLamNoProbe sig e) (NPLLam NPLVar)
rtermToLamNoProbe sig (RCon d i ord es) =
    noProbeScottCon (conCount sig d) i (lowerArgs sig ord es) (noProbeLowerArgs sig ord es)
rtermToLamNoProbe sig (RCase e alts) =
    noProbeAppList (rtermToLam sig e) (rtermsToLam sig alts) (rtermToLamNoProbe sig e) (rtermsToLamNoProbe sig alts)
rtermToLamNoProbe sig (RCaseR e alts) =
    NPLApp (noProbeAppList (rtermToLam sig e) (rtermsToLam sig alts) (rtermToLamNoProbe sig e) (rtermsToLamNoProbe sig alts)) (NPLLam NPLVar)
rtermToLamNoProbe sig (RLet e b) = NPLApp (NPLLam (rtermToLamNoProbe sig b)) (rtermToLamNoProbe sig e)
rtermToLamNoProbe sig (RFix b) = NPLApp NPLY (NPLLam (rtermToLamNoProbe sig b))
rtermToLamNoProbe _ (RIntAdd _ _ _) = NPLLam NPLVar
rtermToLamNoProbe _ (RCaseLit _ _ _ _) = NPLLam NPLVar
rtermToLamNoProbe _ (RLit _) = NPLLam NPLVar
rtermToLamNoProbe _ RAbsurd = NPLLam NPLVar

-- | Every compiled unoptimized BLC lambda term is pure (zero 'LY', zero 'LProbe').
compileBLCTermPure :: foreach (sig :: Sig) (e :: Expr) -> PureLam (elimYLam (rtermToLam sig (eraseTerm e)))
compileBLCTermPure sig e = elimYLamPure (rtermToLamNoProbe sig (eraseTerm e))

-- | Every compiled optimized BLC lambda term is pure.
compileBLCOptTermPure ::
    foreach (sig :: Sig) (e :: Expr) ->
    PureLam (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam (rtermToLam sig (eraseTerm e)))))
compileBLCOptTermPure sig e =
    hoistDupPure
        (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam (rtermToLam sig (eraseTerm e))))
        (optLamIterPure (Succ (Succ (Succ (Succ Zero)))) (elimYLam (rtermToLam sig (eraseTerm e))) (compileBLCTermPure sig e))

-- | Every unoptimized BLC compilation round-trips losslessly through 'decodeBLC'.
compileBLCRoundTrip ::
    foreach (sig :: Sig) (e :: Expr) ->
    decodeBLC (compileBLC sig e) :~: Just (elimYLam (rtermToLam sig (eraseTerm e)))
compileBLCRoundTrip sig e =
    blcRoundTrip (elimYLam (rtermToLam sig (eraseTerm e))) (compileBLCTermPure sig e)

-- | Every optimized BLC compilation round-trips losslessly through 'decodeBLC'.
compileBLCOptRoundTrip ::
    foreach (sig :: Sig) (e :: Expr) ->
    decodeBLC (compileBLCOpt sig e)
        :~: Just (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam (rtermToLam sig (eraseTerm e)))))
compileBLCOptRoundTrip sig e =
    blcRoundTrip
        (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam (rtermToLam sig (eraseTerm e)))))
        (compileBLCOptTermPure sig e)

-- | End-to-end unoptimized BLC simulation: typed 'StepsTo' simulates into full-beta joinability.
typedStepsToBLC ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (e' :: Expr) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig [] e e' ->
    Join BetaStep (elimYLam (rtermToLam sig (eraseTerm e))) (elimYLam (rtermToLam sig (eraseTerm e')))
typedStepsToBLC sig ws e e' d pe steps =
    elimYLamStepsJoin (rtermToLam sig (eraseTerm e)) (typedStepsToLam sig ws e e' d pe steps)

-- | End-to-end optimized BLC simulation: the optimized BLC term is beta-joinable with the compiled result.
typedStepsToBLCOpt ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (e' :: Expr) ->
    HasType sig [] e a ->
    PureRTerm (eraseTerm e) ->
    StepsTo sig [] e e' ->
    Join
        BetaStep
        (hoistDup (optLamIter (Succ (Succ (Succ (Succ Zero)))) (elimYLam (rtermToLam sig (eraseTerm e)))))
        (elimYLam (rtermToLam sig (eraseTerm e')))
typedStepsToBLCOpt sig ws e e' d pe steps =
    let base = elimYLam (rtermToLam sig (eraseTerm e))
     in joinTransBeta
            base
            (joinSymBeta (blcOptJoin (Succ (Succ (Succ (Succ Zero)))) base))
            (typedStepsToBLC sig ws e e' d pe steps)
