{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified John Tromp Binary Lambda Calculus (BLC) backend:

  * Pure lambda invariant ('PureLam', 'NoProbeLam') and closure under
    'rtermToLam', 'elimYLam', 'optLam', 'optLamIter', and 'hoistDup'.
  * Exact BLC bit-length ('blcBitLenExact'), Tromp's 25-bit fixed-point
    combinator ('yTrompBitLen'), and prefix-free codec round-trip
    ('blcRoundTrip', 'compileBLCRoundTrip', 'compileBLCOptRoundTrip').
  * 25-bit 'yTromp' fixed-point joinability ('yTrompJoin') and full
    weak call-by-name simulation into confluent full beta reduction
    ('elimYLamStepJoin', 'elimYLamStepsJoin').
  * Semantics-preserving dead/linear beta-contraction ('optLamSound',
    'optLamIterSound') and duplicate compound-argument hoisting
    ('hoistDupSound', 'blcOptJoin').
  * End-to-end Dependent Core adequacy theorems ('typedStepsToBLC',
    'typedStepsToBLCOpt').

See Note [Verified BLC compilation, 25-bit Y_Tromp, and optimization].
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

import DHCore.Arith (LE (..), leSuccR, leTrans)
import DHCore.Dep.Comb.BLCSyntax (
    blcBitLen (..),
    compileBLC (..),
    compileBLCOpt (..),
    countFreeL (..),
    decodeBLC (..),
    decodeBLCApp (..),
    decodeBLCApp2 (..),
    decodeBLCAt (..),
    decodeBLCFinish (..),
    decodeBLCLam (..),
    decodeBLCVar (..),
    elimYLam (..),
    encodeBLC (..),
    encodeBLCAcc (..),
    encodeVarAcc (..),
    eqLTerm (..),
    hoistDup (..),
    hoistDupApp (..),
    hoistDupApp1 (..),
    hoistDupCheck (..),
    optApp (..),
    optLam (..),
    optLamApp (..),
    optLamIter (..),
    yTromp (..),
 )
import DHCore.Dep.Comb.Iota (BetaStep (..), BetaStepsTo, betaConfluentR)
import DHCore.Dep.Comb.Lambda (
    LTerm (..),
    appList (..),
    conCount (..),
    lowerArgs (..),
    rtermToLam (..),
    rtermsToLam (..),
    scottCon (..),
    shiftL (..),
    shiftLN (..),
    shiftLNList (..),
    subNat (..),
    substL (..),
    wrapLams (..),
 )
import DHCore.Dep.Comb.Scott (LamStep (..), LamStepsTo, PureRTerm, substShiftL, typedStepsToLam)
import DHCore.Dep.EraseThm.CallByNeed (plusAssoc, plusSuccR, plusZeroR)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Hilbert.BetaSyntax (Bit (..), lenBits (..))
import DHCore.Dep.Hilbert.Syntax (andBool (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Step (StepsTo)
import DHCore.Dep.Syntax (Expr, SlotTag (..))
import DHCore.Dep.Typing (HasType, WfSig)
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), StepTarget, starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Verified BLC compilation, 25-bit Y_Tromp, and optimization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
John Tromp ("Binary Lambda Calculus and Combinatory Logic", 2006; extended
2008, DOI: 10.1142/9789812770837_0014) encodes closed de Bruijn lambda terms
prefix-freely into bit strings with two-bit constructors (@00@ for lambda,
@01@ for application) and unary de Bruijn indices (@1^(n+1) 0@).

Because 'rtermToLam' targets de Bruijn 'LTerm' extended only with the fixpoint
constant 'LY' (and never emits 'LProbe', proved by 'rtermToLamNoProbe'),
BLC bypasses the combinator-elimination blowup completely:

  1. 'elimYLam' replaces every 'LY' with Tromp's 25-bit fixed-point combinator
     @Y_Tromp = \f. (\x. x x) (\x. f (x x))@ ('yTrompBitLen').
     Unlike Curry's 30-bit @Y = \f. (\x. f (x x)) (\x. f (x x))@, @Y_Tromp@
     saves 5 bits per fixpoint while retaining exact full-beta joinability:
     @Y_Tromp f ->^3 f (w w) <-^2 f (Y_Tromp f)@ ('yTrompJoin').
  2. Combining 'yTrompJoin' with Takahashi confluence of full beta reduction
     ('betaConfluentR' in "DHCore.Dep.Comb.Iota") lifts every multi-step
     weak call-by-name trace ('LamStepsTo') into full beta joinability
     ('elimYLamStepsJoin').
  3. 'optLam' contracts every dead (@0@ uses) and linear (@1@ use) redex
     bottom-up without ever duplicating work ('optLamSound', forward beta
     steps). 'hoistDup' hoists identical compound adjacent arguments
     @(e x) x@ into @(\h. (shift 0 e) h h) x@, shrinking repeated subterms
     in BLC bit-length while preserving exact backward beta reduction
     ('hoistDupSound', proved via 'eqLTermSound' and 'substShiftL').
  4. 'blcRoundTrip' proves exact prefix-free invertibility of 'encodeBLC' and
     'decodeBLC' for every 'PureLam' term using 'blcBitLenExact' as the fuel
     bound.
-}

--------------------------------------------------------------------------------
-- Part 1: Pure and probe-free lambda invariants
--------------------------------------------------------------------------------

-- | Pure de Bruijn lambda terms (no 'LY' constant and no 'LProbe' marker).
type PureLam :: LTerm -> Type
data PureLam t where
    PLVar :: PureLam (LVar x)
    PLLam :: PureLam b -> PureLam (LLam b)
    PLApp :: PureLam f -> PureLam a -> PureLam (LApp f a)

-- | Probe-free lambda terms (pure lambda terms plus the fixpoint constant 'LY').
type NoProbeLam :: LTerm -> Type
data NoProbeLam t where
    NPLVar :: NoProbeLam (LVar x)
    NPLLam :: NoProbeLam b -> NoProbeLam (LLam b)
    NPLApp :: NoProbeLam f -> NoProbeLam a -> NoProbeLam (LApp f a)
    NPLY :: NoProbeLam LY

-- | Elementwise 'NoProbeLam' witness over a list of lambda terms.
type NoProbeLams :: List LTerm -> Type
data NoProbeLams ts where
    NPLNil :: NoProbeLams []
    NPLCons :: NoProbeLam t -> NoProbeLams ts -> NoProbeLams (t : ts)

-- | Every 'PureLam' term is also 'NoProbeLam'.
pureLamToNoProbe :: PureLam t -> NoProbeLam t
pureLamToNoProbe PLVar = NPLVar
pureLamToNoProbe (PLLam b) = NPLLam (pureLamToNoProbe b)
pureLamToNoProbe (PLApp f a) = NPLApp (pureLamToNoProbe f) (pureLamToNoProbe a)

-- | Tromp's 25-bit fixed-point combinator is a pure lambda term.
yTrompPure :: PureLam (elimYLam LY)
yTrompPure =
    PLLam
        ( PLApp
            (PLLam (PLApp PLVar PLVar))
            (PLLam (PLApp PLVar (PLApp PLVar PLVar)))
        )

-- | 'elimYLam' maps every probe-free term into a pure lambda term.
elimYLamPure :: NoProbeLam t -> PureLam (elimYLam t)
elimYLamPure NPLVar = PLVar
elimYLamPure (NPLLam b) = PLLam (elimYLamPure b)
elimYLamPure (NPLApp f a) = PLApp (elimYLamPure f) (elimYLamPure a)
elimYLamPure NPLY = yTrompPure

-- | Shifting preserves 'PureLam'.
pureLamShift :: foreach (c :: Nat) (t :: LTerm) -> PureLam t -> PureLam (shiftL c t)
pureLamShift _ (LVar _) PLVar = PLVar
pureLamShift c (LLam b) (PLLam pb) = PLLam (pureLamShift (Succ c) b pb)
pureLamShift c (LApp f a) (PLApp pf pa) = PLApp (pureLamShift c f pf) (pureLamShift c a pa)

-- | Substitution preserves 'PureLam'.
pureLamSubst ::
    foreach (c :: Nat) (s :: LTerm) (t :: LTerm) ->
    PureLam s ->
    PureLam t ->
    PureLam (substL c s t)
pureLamSubst c _ (LVar x) ps PLVar = case thick c x of
    Nothing -> ps
    Just _ -> PLVar
pureLamSubst c s (LLam b) ps (PLLam pb) = PLLam (pureLamSubst (Succ c) (shiftL Zero s) b (pureLamShift Zero s ps) pb)
pureLamSubst c s (LApp f a) ps (PLApp pf pa) = PLApp (pureLamSubst c s f ps pf) (pureLamSubst c s a ps pa)

-- | 'optApp' preserves 'PureLam'.
optAppPure ::
    foreach (b :: LTerm) (a :: LTerm) (k :: Nat) ->
    PureLam b ->
    PureLam a ->
    PureLam (optApp b a k)
optAppPure b a Zero pb pa = pureLamSubst Zero a b pa pb
optAppPure b a (Succ Zero) pb pa = pureLamSubst Zero a b pa pb
optAppPure _ _ (Succ (Succ _)) pb pa = PLApp (PLLam pb) pa

-- | 'optLamApp' preserves 'PureLam'.
optLamAppPure :: foreach (f :: LTerm) (a :: LTerm) -> PureLam f -> PureLam a -> PureLam (optLamApp f a)
optLamAppPure (LLam b) a (PLLam pb) pa = optAppPure b a (countFreeL Zero b) pb pa
optLamAppPure (LVar _) _ PLVar pa = PLApp PLVar pa
optLamAppPure (LApp _ _) _ (PLApp pf1 pf2) pa = PLApp (PLApp pf1 pf2) pa

-- | 'optLam' preserves 'PureLam'.
optLamPure :: foreach (t :: LTerm) -> PureLam t -> PureLam (optLam t)
optLamPure (LVar _) PLVar = PLVar
optLamPure (LLam b) (PLLam pb) = PLLam (optLamPure b pb)
optLamPure (LApp f a) (PLApp pf pa) = optLamAppPure (optLam f) (optLam a) (optLamPure f pf) (optLamPure a pa)

-- | Iterated 'optLamIter' preserves 'PureLam'.
optLamIterPure :: foreach (k :: Nat) (t :: LTerm) -> PureLam t -> PureLam (optLamIter k t)
optLamIterPure Zero _ pt = pt
optLamIterPure (Succ k) t pt = optLamIterPure k (optLam t) (optLamPure t pt)

-- | 'hoistDupApp' preserves 'PureLam'.
hoistDupAppPure ::
    foreach (e :: LTerm) (x :: LTerm) (y :: LTerm) (eq :: Bool) ->
    PureLam e ->
    PureLam x ->
    PureLam y ->
    PureLam (hoistDupApp e x y eq)
hoistDupAppPure e _ _ True pe px _ = PLApp (PLLam (PLApp (PLApp (pureLamShift Zero e pe) PLVar) PLVar)) px
hoistDupAppPure _ _ _ False pe px py = PLApp (PLApp pe px) py

-- | 'hoistDupCheck' preserves 'PureLam'.
hoistDupCheckPure ::
    foreach (e :: LTerm) (x :: LTerm) (y :: LTerm) ->
    PureLam e ->
    PureLam x ->
    PureLam y ->
    PureLam (hoistDupCheck e x y)
hoistDupCheckPure _ (LVar _) _ pe PLVar py = PLApp (PLApp pe PLVar) py
hoistDupCheckPure e (LLam b) y pe (PLLam pb) py = hoistDupAppPure e (LLam b) y (eqLTerm (LLam b) y) pe (PLLam pb) py
hoistDupCheckPure e (LApp f a) y pe (PLApp pf pa) py = hoistDupAppPure e (LApp f a) y (eqLTerm (LApp f a) y) pe (PLApp pf pa) py

-- | 'hoistDupApp1' preserves 'PureLam'.
hoistDupApp1Pure :: foreach (f :: LTerm) (a :: LTerm) -> PureLam f -> PureLam a -> PureLam (hoistDupApp1 f a)
hoistDupApp1Pure (LApp e x) y (PLApp pe px) py = hoistDupCheckPure e x y pe px py
hoistDupApp1Pure (LVar _) _ PLVar py = PLApp PLVar py
hoistDupApp1Pure (LLam _) _ (PLLam pb) py = PLApp (PLLam pb) py

-- | 'hoistDup' preserves 'PureLam'.
hoistDupPure :: foreach (t :: LTerm) -> PureLam t -> PureLam (hoistDup t)
hoistDupPure (LVar _) PLVar = PLVar
hoistDupPure (LLam b) (PLLam pb) = PLLam (hoistDupPure b pb)
hoistDupPure (LApp f a) (PLApp pf pa) = hoistDupApp1Pure (hoistDup f) (hoistDup a) (hoistDupPure f pf) (hoistDupPure a pa)

noProbeShift :: foreach (c :: Nat) (t :: LTerm) -> NoProbeLam t -> NoProbeLam (shiftL c t)
noProbeShift _ (LVar _) NPLVar = NPLVar
noProbeShift c (LLam b) (NPLLam pb) = NPLLam (noProbeShift (Succ c) b pb)
noProbeShift c (LApp f a) (NPLApp pf pa) = NPLApp (noProbeShift c f pf) (noProbeShift c a pa)
noProbeShift _ LY NPLY = NPLY

noProbeShiftN :: foreach (n :: Nat) (t :: LTerm) -> NoProbeLam t -> NoProbeLam (shiftLN n t)
noProbeShiftN Zero _ pt = pt
noProbeShiftN (Succ n) t pt = noProbeShift Zero (shiftLN n t) (noProbeShiftN n t pt)

noProbeShiftNList :: foreach (n :: Nat) (ts :: List LTerm) -> NoProbeLams ts -> NoProbeLams (shiftLNList n ts)
noProbeShiftNList _ [] NPLNil = NPLNil
noProbeShiftNList n (t : ts) (NPLCons pt pts) = NPLCons (noProbeShiftN n t pt) (noProbeShiftNList n ts pts)

noProbeWrapLams :: foreach (n :: Nat) -> NoProbeLam b -> NoProbeLam (wrapLams n b)
noProbeWrapLams Zero pb = pb
noProbeWrapLams (Succ n) pb = NPLLam (noProbeWrapLams n pb)

noProbeAppList :: foreach (f :: LTerm) (as :: List LTerm) -> NoProbeLam f -> NoProbeLams as -> NoProbeLam (appList f as)
noProbeAppList _ [] pf NPLNil = pf
noProbeAppList f (a : as) pf (NPLCons pa pas) = noProbeAppList (LApp f a) as (NPLApp pf pa) pas

noProbeScottCon :: foreach (n :: Nat) (i :: Nat) (args :: List LTerm) -> NoProbeLams args -> NoProbeLam (scottCon n i args)
noProbeScottCon Zero _ _ _ = NPLLam NPLVar
noProbeScottCon (Succ n') i args pargs =
    noProbeWrapLams (Succ n') (noProbeAppList (LVar (subNat n' i)) (shiftLNList (Succ n') args) NPLVar (noProbeShiftNList (Succ n') args pargs))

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

--------------------------------------------------------------------------------
-- Part 2: Exact BLC bit-length and prefix codec round-trip (Tromp 2006/2008)
--------------------------------------------------------------------------------

-- | Tromp's fixed-point combinator @Y_Tromp = \f. (\x. x x) (\x. f (x x))@ is exactly 25 bits.
yTrompBitLen ::
    blcBitLen (elimYLam LY)
        :~: Succ
                ( Succ
                    ( Succ
                        ( Succ
                            ( Succ
                                ( Succ
                                    ( Succ
                                        ( Succ
                                            ( Succ
                                                ( Succ
                                                    ( Succ
                                                        ( Succ
                                                            ( Succ
                                                                ( Succ
                                                                    ( Succ
                                                                        ( Succ
                                                                            ( Succ
                                                                                ( Succ
                                                                                    ( Succ
                                                                                        ( Succ
                                                                                            ( Succ
                                                                                                ( Succ
                                                                                                    ( Succ
                                                                                                        ( Succ
                                                                                                            (Succ Zero)
                                                                                                        )
                                                                                                    )
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
yTrompBitLen = Refl

-- | Exact bit length of 'encodeVarAcc'.
lenEncodeVarAcc ::
    foreach (n :: Nat) (acc :: List Bit) ->
    lenBits (encodeVarAcc n acc) :~: plus (Succ (Succ n)) (lenBits acc)
lenEncodeVarAcc Zero _ = Refl
lenEncodeVarAcc (Succ n) acc = case lenEncodeVarAcc n acc of Refl -> Refl

-- | Exact bit length of 'encodeBLCAcc' for any pure lambda term.
lenEncodeBLCAcc ::
    foreach (t :: LTerm) (acc :: List Bit) ->
    PureLam t ->
    lenBits (encodeBLCAcc t acc) :~: plus (blcBitLen t) (lenBits acc)
lenEncodeBLCAcc (LVar n) acc PLVar = lenEncodeVarAcc n acc
lenEncodeBLCAcc (LLam b) acc (PLLam pb) = case lenEncodeBLCAcc b acc pb of Refl -> Refl
lenEncodeBLCAcc (LApp f a) acc (PLApp pf pa) =
    case lenEncodeBLCAcc f (encodeBLCAcc a acc) pf of
        Refl -> case lenEncodeBLCAcc a acc pa of
            Refl -> case plusAssoc (blcBitLen f) (blcBitLen a) (lenBits acc) of
                Refl -> Refl

-- | Exact bit length of 'encodeBLC' equals 'blcBitLen'.
blcBitLenExact :: foreach (t :: LTerm) -> PureLam t -> lenBits (encodeBLC t) :~: blcBitLen t
blcBitLenExact t pt = case lenEncodeBLCAcc t [] pt of
    Refl -> plusZeroR (blcBitLen t)

leAddL :: foreach (a :: Nat) (b :: Nat) -> LE b (plus a b)
leAddL Zero b = leRefl b
leAddL (Succ a) b = leSuccR (leAddL a b)

leAddRF :: foreach (a :: Nat) (b :: Nat) -> LE a (plus a b)
leAddRF Zero _ = LEZero
leAddRF (Succ a) b = LESucc (leAddRF a b)

-- | Variable-tail decoder inverts 'encodeVarAcc' cleanly.
decodeBLCVarRest ::
    foreach (k :: Nat) (n :: Nat) (rest :: List Bit) ->
    decodeBLCVar k (encodeVarAcc n rest) :~: Just (LVar (plus k (Succ n)), rest)
decodeBLCVarRest k Zero _ = case plusSuccR k Zero of
    Refl -> case plusZeroR k of Refl -> Refl
decodeBLCVarRest k (Succ n) rest = case decodeBLCVarRest (Succ k) n rest of
    Refl -> case plusSuccR k (Succ n) of Refl -> Refl

-- | Prefix-free decoding with fuel @>= blcBitLen t@ recovers @(t, rest)@ exactly.
decodeBLCAtFuel ::
    foreach (t :: LTerm) (fuel :: Nat) (rest :: List Bit) ->
    PureLam t ->
    LE (blcBitLen t) fuel ->
    decodeBLCAt fuel (encodeBLCAcc t rest) :~: Just (t, rest)
decodeBLCAtFuel (LVar Zero) Zero _ PLVar le = case le of {}
decodeBLCAtFuel (LVar Zero) (Succ _) _ PLVar _ = Refl
decodeBLCAtFuel (LVar (Succ _)) Zero _ PLVar le = case le of {}
decodeBLCAtFuel (LVar (Succ n)) (Succ _) rest PLVar _ = decodeBLCVarRest Zero n rest
decodeBLCAtFuel (LLam _) Zero _ (PLLam _) le = case le of {}
decodeBLCAtFuel (LLam b) (Succ k) rest (PLLam pb) (LESucc le1) =
    let leB = leTrans (leSuccR (leRefl (blcBitLen b))) le1
     in case decodeBLCAtFuel b k rest pb leB of
            Refl -> Refl
decodeBLCAtFuel (LApp _ _) Zero _ (PLApp _ _) le = case le of {}
decodeBLCAtFuel (LApp f a) (Succ k) rest (PLApp pf pa) (LESucc le1) =
    let leSum = leTrans (leSuccR (leRefl (plus (blcBitLen f) (blcBitLen a)))) le1
        leF = leTrans (leAddRF (blcBitLen f) (blcBitLen a)) leSum
        leA = leTrans (leAddL (blcBitLen f) (blcBitLen a)) leSum
     in case decodeBLCAtFuel f k (encodeBLCAcc a rest) pf leF of
            Refl -> case decodeBLCAtFuel a k rest pa leA of
                Refl -> Refl

-- | Exact BLC round-trip theorem: @decodeBLC (encodeBLC t) == Just t@ for every pure lambda term.
blcRoundTrip :: foreach (t :: LTerm) -> PureLam t -> decodeBLC (encodeBLC t) :~: Just t
blcRoundTrip t pt = case blcBitLenExact t pt of
    Refl -> case decodeBLCAtFuel t (blcBitLen t) [] pt (leRefl (blcBitLen t)) of
        Refl -> Refl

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

--------------------------------------------------------------------------------
-- Part 3: 25-bit Y_Tromp joinability and LamStep -> BetaStep simulation
--------------------------------------------------------------------------------

-- | Congruence of 'BetaStepsTo' under lambda abstraction.
betaStepsLam :: BetaStepsTo b b' -> BetaStepsTo (LLam b) (LLam b')
betaStepsLam StarRefl = StarRefl
betaStepsLam (StarStep st rest) = StarStep (BetaLam st) (betaStepsLam rest)

-- | Congruence of 'BetaStepsTo' in function position.
betaStepsAppL :: BetaStepsTo f f' -> BetaStepsTo (LApp f a) (LApp f' a)
betaStepsAppL StarRefl = StarRefl
betaStepsAppL (StarStep st rest) = StarStep (BetaAppL st) (betaStepsAppL rest)

-- | Congruence of 'BetaStepsTo' in argument position.
betaStepsAppR :: BetaStepsTo a a' -> BetaStepsTo (LApp f a) (LApp f a')
betaStepsAppR StarRefl = StarRefl
betaStepsAppR (StarStep st rest) = StarStep (BetaAppR st) (betaStepsAppR rest)

-- | Congruence of 'BetaStepsTo' in both application subterms.
betaStepsApp :: BetaStepsTo f f' -> BetaStepsTo a a' -> BetaStepsTo (LApp f a) (LApp f' a')
betaStepsApp sf sa = starTrans (betaStepsAppL sf) (betaStepsAppR sa)

-- | Symmetry of full-beta joinability.
joinSymBeta :: Join BetaStep a b -> Join BetaStep b a
joinSymBeta (MkJoin s1 s2) = MkJoin s2 s1

-- | Transitivity of full-beta joinability via Takahashi confluence ('betaConfluentR').
joinTransBeta ::
    forall {a} {c}.
    foreach (b :: LTerm) ->
    Join BetaStep a b ->
    Join BetaStep b c ->
    Join BetaStep a c
joinTransBeta b (MkJoin aToM1 bToM1) (MkJoin bToM2 cToM2) =
    case betaConfluentR b bToM1 bToM2 of
        MkJoin m1ToM3 m2ToM3 -> MkJoin (starTrans aToM1 m1ToM3) (starTrans cToM2 m2ToM3)

-- | Recover the retained target term of a weak call-by-name 'LamStep'.
lamStepTarget :: StepTarget LamStep
lamStepTarget a st = case st of
    LBeta -> case a of
        LApp lf arg -> case lf of
            LLam body -> Reveal (substL Zero arg body) Refl
    LAppL stF -> case a of
        LApp f arg -> case lamStepTarget f stF of
            Reveal f' Refl -> Reveal (LApp f' arg) Refl
    LFix -> case a of
        LApp _ f -> Reveal (LApp f (LApp LY f)) Refl

-- | 'elimYLam' commutes with de Bruijn shifting because 'yTromp' is closed.
elimYLamShift :: foreach (c :: Nat) (t :: LTerm) -> elimYLam (shiftL c t) :~: shiftL c (elimYLam t)
elimYLamShift _ (LVar _) = Refl
elimYLamShift c (LLam b) = case elimYLamShift (Succ c) b of Refl -> Refl
elimYLamShift c (LApp f a) = case elimYLamShift c f of
    Refl -> case elimYLamShift c a of Refl -> Refl
elimYLamShift _ LY = Refl
elimYLamShift _ (LProbe _) = Refl

-- | 'elimYLam' commutes with de Bruijn substitution because 'yTromp' is closed.
elimYLamSubst ::
    foreach (c :: Nat) (s :: LTerm) (t :: LTerm) ->
    elimYLam (substL c s t) :~: substL c (elimYLam s) (elimYLam t)
elimYLamSubst c _ (LVar x) = case thick c x of
    Nothing -> Refl
    Just _ -> Refl
elimYLamSubst c s (LLam b) = case elimYLamShift Zero s of
    Refl -> case elimYLamSubst (Succ c) (shiftL Zero s) b of Refl -> Refl
elimYLamSubst c s (LApp f a) = case elimYLamSubst c s f of
    Refl -> case elimYLamSubst c s a of Refl -> Refl
elimYLamSubst _ _ LY = Refl
elimYLamSubst _ _ (LProbe _) = Refl

-- | Tromp's 25-bit @Y_Tromp@ satisfies @Y_Tromp f ->^3 f (w w) <-^2 f (Y_Tromp f)@ in full beta reduction.
yTrompJoin :: foreach (f :: LTerm) -> Join BetaStep (LApp (elimYLam LY) f) (LApp f (LApp (elimYLam LY) f))
yTrompJoin f =
    let w = LLam (LApp (shiftL Zero f) (LApp (LVar Zero) (LVar Zero)))
     in case substShiftL Zero w f of
            Refl ->
                MkJoin
                    (StarStep BetaRoot (StarStep BetaRoot (starSingle BetaRoot)))
                    (StarStep (BetaAppR BetaRoot) (starSingle (BetaAppR BetaRoot)))

-- | Single-step 'LamStep' translates into full-beta joinability after 'elimYLam'.
elimYLamStepJoin :: foreach (a :: LTerm) -> LamStep a b -> Join BetaStep (elimYLam a) (elimYLam b)
elimYLamStepJoin a st = case st of
    LBeta -> case a of
        LApp lf arg -> case lf of
            LLam body -> case elimYLamSubst Zero arg body of
                Refl -> MkJoin (starSingle BetaRoot) StarRefl
    LAppL stF -> case a of
        LApp f _ -> case elimYLamStepJoin f stF of
            MkJoin s1 s2 -> MkJoin (betaStepsAppL s1) (betaStepsAppL s2)
    LFix -> case a of
        LApp _ f -> yTrompJoin (elimYLam f)

-- | Multi-step 'LamStepsTo' translates into full-beta joinability after 'elimYLam'.
elimYLamStepsJoin :: foreach (a :: LTerm) -> LamStepsTo a b -> Join BetaStep (elimYLam a) (elimYLam b)
elimYLamStepsJoin _ StarRefl = MkJoin StarRefl StarRefl
elimYLamStepsJoin a (StarStep st rest) = case lamStepTarget a st of
    Reveal mid Refl ->
        joinTransBeta
            (elimYLam mid)
            (elimYLamStepJoin a st)
            (elimYLamStepsJoin mid rest)

--------------------------------------------------------------------------------
-- Part 4: Soundness of dead/linear beta-contraction and duplicate hoisting
--------------------------------------------------------------------------------

eqNatSound :: foreach (x :: Nat) (y :: Nat) -> eqNat x y :~: True -> x :~: y
eqNatSound Zero Zero _ = Refl
eqNatSound (Succ x) (Succ y) eq = case eqNatSound x y eq of Refl -> Refl
eqNatSound Zero (Succ _) eq = case eq of {}
eqNatSound (Succ _) Zero eq = case eq of {}

andBoolSound :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> Tuple2 (a :~: True) (b :~: True)
andBoolSound True True _ = (Refl, Refl)
andBoolSound True False eq = case eq of {}
andBoolSound False _ eq = case eq of {}

-- | Structural equality 'eqLTerm' is sound for propositional equality on 'LTerm'.
eqLTermSound :: foreach (a :: LTerm) (b :: LTerm) -> eqLTerm a b :~: True -> a :~: b
eqLTermSound (LVar x) (LVar y) eq = case eqNatSound x y eq of Refl -> Refl
eqLTermSound (LLam b1) (LLam b2) eq = case eqLTermSound b1 b2 eq of Refl -> Refl
eqLTermSound (LApp f1 a1) (LApp f2 a2) eq =
    case andBoolSound (eqLTerm f1 f2) (eqLTerm a1 a2) eq of
        (eqF, eqA) -> case eqLTermSound f1 f2 eqF of
            Refl -> case eqLTermSound a1 a2 eqA of Refl -> Refl
eqLTermSound LY LY _ = Refl
eqLTermSound (LProbe k1) (LProbe k2) eq = case eqNatSound k1 k2 eq of Refl -> Refl
eqLTermSound (LVar _) (LLam _) eq = case eq of {}
eqLTermSound (LVar _) (LApp _ _) eq = case eq of {}
eqLTermSound (LVar _) LY eq = case eq of {}
eqLTermSound (LVar _) (LProbe _) eq = case eq of {}
eqLTermSound (LLam _) (LVar _) eq = case eq of {}
eqLTermSound (LLam _) (LApp _ _) eq = case eq of {}
eqLTermSound (LLam _) LY eq = case eq of {}
eqLTermSound (LLam _) (LProbe _) eq = case eq of {}
eqLTermSound (LApp _ _) (LVar _) eq = case eq of {}
eqLTermSound (LApp _ _) (LLam _) eq = case eq of {}
eqLTermSound (LApp _ _) LY eq = case eq of {}
eqLTermSound (LApp _ _) (LProbe _) eq = case eq of {}
eqLTermSound LY (LVar _) eq = case eq of {}
eqLTermSound LY (LLam _) eq = case eq of {}
eqLTermSound LY (LApp _ _) eq = case eq of {}
eqLTermSound LY (LProbe _) eq = case eq of {}
eqLTermSound (LProbe _) (LVar _) eq = case eq of {}
eqLTermSound (LProbe _) (LLam _) eq = case eq of {}
eqLTermSound (LProbe _) (LApp _ _) eq = case eq of {}
eqLTermSound (LProbe _) LY eq = case eq of {}

-- | Soundness of 'optApp': contracts zero or one beta-redex.
optAppSound :: foreach (b :: LTerm) (a :: LTerm) (k :: Nat) -> BetaStepsTo (LApp (LLam b) a) (optApp b a k)
optAppSound _ _ Zero = starSingle BetaRoot
optAppSound _ _ (Succ Zero) = starSingle BetaRoot
optAppSound _ _ (Succ (Succ _)) = StarRefl

-- | Soundness of 'optLamApp'.
optLamAppSound :: foreach (f :: LTerm) (a :: LTerm) -> BetaStepsTo (LApp f a) (optLamApp f a)
optLamAppSound (LLam b) a = optAppSound b a (countFreeL Zero b)
optLamAppSound (LVar _) _ = StarRefl
optLamAppSound (LApp _ _) _ = StarRefl
optLamAppSound LY _ = StarRefl
optLamAppSound (LProbe _) _ = StarRefl

-- | Soundness of one bottom-up dead/linear contraction pass ('optLam').
optLamSound :: foreach (t :: LTerm) -> BetaStepsTo t (optLam t)
optLamSound (LVar _) = StarRefl
optLamSound (LLam b) = betaStepsLam (optLamSound b)
optLamSound (LApp f a) =
    starTrans
        (betaStepsApp (optLamSound f) (optLamSound a))
        (optLamAppSound (optLam f) (optLam a))
optLamSound LY = StarRefl
optLamSound (LProbe _) = StarRefl

-- | Soundness of iterated dead/linear contraction ('optLamIter').
optLamIterSound :: foreach (k :: Nat) (t :: LTerm) -> BetaStepsTo t (optLamIter k t)
optLamIterSound Zero _ = StarRefl
optLamIterSound (Succ k) t = starTrans (optLamSound t) (optLamIterSound k (optLam t))

-- | Soundness of hoisting identical adjacent arguments: the hoisted term beta-reduces back in 1 step.
hoistDupAppSound ::
    foreach (e :: LTerm) (x :: LTerm) (y :: LTerm) (eq :: Bool) ->
    eqLTerm x y :~: eq ->
    BetaStepsTo (hoistDupApp e x y eq) (LApp (LApp e x) y)
hoistDupAppSound _ _ _ False _ = StarRefl
hoistDupAppSound e x y True eqPf = case eqLTermSound x y eqPf of
    Refl -> case substShiftL Zero x e of
        Refl -> starSingle BetaRoot

-- | Soundness of 'hoistDupCheck'.
hoistDupCheckSound ::
    foreach (e :: LTerm) (x :: LTerm) (y :: LTerm) ->
    BetaStepsTo (hoistDupCheck e x y) (LApp (LApp e x) y)
hoistDupCheckSound _ (LVar _) _ = StarRefl
hoistDupCheckSound e (LLam b) y = hoistDupAppSound e (LLam b) y (eqLTerm (LLam b) y) Refl
hoistDupCheckSound e (LApp f a) y = hoistDupAppSound e (LApp f a) y (eqLTerm (LApp f a) y) Refl
hoistDupCheckSound e LY y = hoistDupAppSound e LY y (eqLTerm LY y) Refl
hoistDupCheckSound e (LProbe k) y = hoistDupAppSound e (LProbe k) y (eqLTerm (LProbe k) y) Refl

-- | Soundness of 'hoistDupApp1'.
hoistDupApp1Sound :: foreach (f :: LTerm) (a :: LTerm) -> BetaStepsTo (hoistDupApp1 f a) (LApp f a)
hoistDupApp1Sound (LApp e x) y = hoistDupCheckSound e x y
hoistDupApp1Sound (LVar _) _ = StarRefl
hoistDupApp1Sound (LLam _) _ = StarRefl
hoistDupApp1Sound LY _ = StarRefl
hoistDupApp1Sound (LProbe _) _ = StarRefl

-- | Soundness of bottom-up duplicate argument hoisting ('hoistDup').
hoistDupSound :: foreach (t :: LTerm) -> BetaStepsTo (hoistDup t) t
hoistDupSound (LVar _) = StarRefl
hoistDupSound (LLam b) = betaStepsLam (hoistDupSound b)
hoistDupSound (LApp f a) =
    starTrans
        (hoistDupApp1Sound (hoistDup f) (hoistDup a))
        (betaStepsApp (hoistDupSound f) (hoistDupSound a))
hoistDupSound LY = StarRefl
hoistDupSound (LProbe _) = StarRefl

-- | Combined BLC optimization ('optLamIter' followed by 'hoistDup') is beta-joinable with the original term.
blcOptJoin :: foreach (k :: Nat) (t :: LTerm) -> Join BetaStep t (hoistDup (optLamIter k t))
blcOptJoin k t = MkJoin (optLamIterSound k t) (hoistDupSound (optLamIter k t))

--------------------------------------------------------------------------------
-- Part 5: End-to-end Dependent Core -> BLC adequacy
--------------------------------------------------------------------------------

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
