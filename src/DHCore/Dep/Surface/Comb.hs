{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | End-to-end verified compilation from raw Surface Dependent Haskell (@.dhs@)
bytes and direct named operational semantics ("DHCore.Dep.Surface.Semantics")
down to 20-combinator MicroHs ("DHCore.Dep.Comb") and single-combinator Barker
Iota ("DHCore.Dep.Comb.Iota").

Composes:
  1. In-kernel 100%-total LL(1) byte parsing ("DHCore.Dep.Surface.Parse"),
  2. Sound-by-construction surface elaboration ("DHCore.Dep.Surface.Elaborate",
     "DHCore.Dep.Surface.Semantics"),
  3. Direct named 'SurfaceStep' simulation into erased 'RStepsTo' and typed
     Dependent Core 'StepsTo' ("DHCore.Dep.Surface.Semantics",
     "DHCore.Dep.EraseThm"),
  4. Verified Scott encoding, MicroHs combinator compilation, 18-pass
     elimination, and single-@ι@ Barker Iota lowering ("DHCore.Dep.Comb").

See Note [End-to-end raw-byte Surface to MicroHs and Barker Iota theorem].
-}
module DHCore.Dep.Surface.Comb (
    -- * Verified Surface-to-Combinator / Iota compilation outputs
    SurfaceCombError (..),
    SurfaceCombResult (..),
    VerifiedSurfaceMhs (..),
    VerifiedSurfaceIota (..),
    VerifiedSurfaceIotaHalt (..),
    VerifiedSurfaceIotaTotal (..),

    -- * Verified compilation from raw .dhs bytes
    compileSurfaceBytesMhs,
    compileSurfaceBytesIota,
    compileSurfaceBytesIotaHalt,
    compileSurfaceBytesIotaTotal,

    -- * Direct compilation from ElaboratedOpenProgram via CheckedDefs
    VerifiedMhsBox (..),
    VerifiedIotaBox (..),
    VerifiedIotaHaltBox (..),
    VerifiedIotaTotalBox (..),
    compileSurfaceOpenMhs,
    compileSurfaceOpenIota,
    compileSurfaceOpenIotaHalt,
    compileSurfaceOpenIotaTotal,

    -- * Headline end-to-end theorems (raw .dhs bytes + SurfaceStepsTo -> MicroHs / Iota)
    verifiedSurfaceConMhsIff,
    verifiedSurfaceConIotaIff,
    verifiedSurfaceMhsIff,
    verifiedSurfaceIotaHaltIff,
    verifiedSurfaceIotaHaltFalseDiverges,
    verifiedSurfaceIotaTotalIff,

    -- * End-to-end theorems over closed Core traces
    verifiedSurfaceClosedMhsIff,
    verifiedSurfaceClosedIotaHaltIff,
    verifiedSurfaceClosedIotaTotalIff,
) where

import DHCore.Arith (LTNat)
import DHCore.Dep.Comb (
    VerifiedIota,
    VerifiedIotaHalt,
    VerifiedIotaTotal,
    VerifiedMhs,
    compileCheckedIota,
    compileCheckedIotaHalt,
    compileCheckedIotaTotal,
    compileCheckedMhs,
    compileIota (..),
    compileIotaClosedPure,
    compileIotaHalt (..),
    compileIotaHaltClosedPure,
    compileIotaTotal (..),
    compileIotaTotalClosedPure,
    compileMhs (..),
    compileMhsBasis,
    decidePureRTerm,
    iotaConIff,
    mhsConIff,
    typedToIotaHaltFalseDiverges,
    typedToIotaHaltIff,
    typedToIotaTotalIff,
    verifiedIotaHaltIff,
    verifiedIotaTotalIff,
    verifiedMhsBoolIff,
 )
import DHCore.Dep.Comb.Confluence (CombHeadStepsTo)
import DHCore.Dep.Comb.Elim (BasisMhs, InBasis)
import DHCore.Dep.Comb.Iota (ClosedPureIota, IotaNF, IotaStepsTo)
import DHCore.Dep.Comb.IotaSyntax (IotaTerm (..), appProbesI (..))
import DHCore.Dep.Comb.Lambda (conCount (..))
import DHCore.Dep.Comb.Scott (PureRTerm)
import DHCore.Dep.Comb.Syntax (CombTerm (CProbe), appProbesC (..))
import DHCore.Dep.EraseThm (RStepsTo, RTerm (..), RValue (..), ReflectSteps (..), eraseTerm (..))
import DHCore.Dep.Prim (Binary)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Surface.AST (Name, SExpr (..), SProgram)
import DHCore.Dep.Surface.Bridge (ClosedSteps)
import DHCore.Dep.Surface.Elaborate (BytesError, BytesResult (..), ElaboratedOpenProgram (..))
import DHCore.Dep.Surface.Resolve (ConMeta (..), SigEnv (..), lookupConMeta (..))
import DHCore.Dep.Surface.Semantics (
    SurfaceStepsTo,
    VerifiedBytesElab (..),
    VerifiedSurfaceElab (..),
    elaborateVerifiedBytes,
    rawCons (..),
    runtimeConArgs (..),
    runtimeResolve (..),
    sigEnvRaw (..),
    sigEnvSig (..),
    verifiedSurfaceToCoreSteps,
    wrapSurfaceProgram (..),
 )
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.Dep.Typing (HasType, WfSig)
import Data.Decision (Iff, Void)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [End-to-end raw-byte Surface to MicroHs and Barker Iota theorem]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each @compileSurfaceBytes*@ entry point runs the 100%-total in-kernel LL(1)
parser ("DHCore.Dep.Surface.Parse") on raw @.dhs@ bytes @List Binary@ and
elaborates the resulting 'SProgram' via 'elaborateVerifiedSurface':

  1. 'VerifiedSurfaceElab prog' carries 'WfSig sig', closed
     'HasType sig [] closedE closedA', and the proved 'RStepsTo' link from
     'wrapSurfaceProgram prog' to @eraseTerm closedE@.
  2. Any direct named 'SurfaceStepsTo' trace reducing 'wrapSurfaceProgram prog'
     to a nullary surface constructor @SECon cname [] []@ (tag @j@ of datatype
     @d@) is transferred via 'verifiedSurfaceToCoreSteps' into closed Core
     'StepsTo' reaching a value erasing to @RCon (Succ d) j [] []@.
  3. "DHCore.Dep.Comb" lifts that closed Core trace to exact two-way adequacy
     at the 20-combinator MicroHs layer ('verifiedSurfaceMhsIff') and at the
     single-combinator Barker Iota layer ('verifiedSurfaceIotaHaltIff',
     'verifiedSurfaceIotaTotalIff').
-}

-- | Diagnostic produced when raw-byte surface compilation fails or leaves the pure fragment.
data SurfaceCombError
    = SurfaceCombBytesErr BytesError
    | SurfaceCombNotPure
    deriving (Eq, Show)

-- | Pure algebraic outcome of verified raw-byte surface compilation.
data SurfaceCombResult a
    = SurfaceCombErr SurfaceCombError
    | SurfaceCombOk a

-- | Verified compilation from raw @.dhs@ bytes to the 20-combinator MicroHs basis.
data VerifiedSurfaceMhs where
    MkVerifiedSurfaceMhs ::
        foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) ->
        sigEnvSig sigEnv :~: sig ->
        WfSig sig ->
        HasType sig [] closedE closedA ->
        runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
        RStepsTo r0 (eraseTerm closedE) ->
        PureRTerm (eraseTerm closedE) ->
        InBasis BasisMhs (compileMhs sig closedE) ->
        VerifiedSurfaceMhs

-- | Verified compilation from raw @.dhs@ bytes to a closed pure Barker Iota tree.
data VerifiedSurfaceIota where
    MkVerifiedSurfaceIota ::
        foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) ->
        sigEnvSig sigEnv :~: sig ->
        WfSig sig ->
        HasType sig [] closedE closedA ->
        runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
        RStepsTo r0 (eraseTerm closedE) ->
        PureRTerm (eraseTerm closedE) ->
        ClosedPureIota (compileIota sig closedE) ->
        VerifiedSurfaceIota

-- | Verified compilation from raw @.dhs@ bytes to a single-@ι@ halt-wrapped Barker Iota tree.
data VerifiedSurfaceIotaHalt where
    MkVerifiedSurfaceIotaHalt ::
        foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) ->
        sigEnvSig sigEnv :~: sig ->
        WfSig sig ->
        HasType sig [] closedE closedA ->
        runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
        RStepsTo r0 (eraseTerm closedE) ->
        PureRTerm (eraseTerm closedE) ->
        ClosedPureIota (compileIotaHalt sig closedE) ->
        VerifiedSurfaceIotaHalt

-- | Verified compilation from raw @.dhs@ bytes to a total two-normal-form Barker Iota tree.
data VerifiedSurfaceIotaTotal where
    MkVerifiedSurfaceIotaTotal ::
        foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) ->
        sigEnvSig sigEnv :~: sig ->
        WfSig sig ->
        HasType sig [] closedE closedA ->
        runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
        RStepsTo r0 (eraseTerm closedE) ->
        PureRTerm (eraseTerm closedE) ->
        ClosedPureIota (compileIotaTotal sig closedE) ->
        VerifiedSurfaceIotaTotal

-- | Parse, elaborate, verify purity, and compile raw @.dhs@ bytes to MicroHs combinators.
compileSurfaceBytesMhs :: List Binary -> SurfaceCombResult VerifiedSurfaceMhs
compileSurfaceBytesMhs bs = case elaborateVerifiedBytes bs of
    BytesErr err -> SurfaceCombErr (SurfaceCombBytesErr err)
    BytesOk (MkVerifiedBytesElab prog (MkVerifiedSurfaceElab sig closedE closedA sigEnv r0 eqSig ws closedD eqR0 toClosed)) ->
        case decidePureRTerm (eraseTerm closedE) of
            Nothing -> SurfaceCombErr SurfaceCombNotPure
            Just pe ->
                SurfaceCombOk
                    (MkVerifiedSurfaceMhs prog sig closedE closedA sigEnv r0 eqSig ws closedD eqR0 toClosed pe (compileMhsBasis sig closedE))

-- | Parse, elaborate, verify purity, and compile raw @.dhs@ bytes to a closed pure Barker Iota tree.
compileSurfaceBytesIota :: List Binary -> SurfaceCombResult VerifiedSurfaceIota
compileSurfaceBytesIota bs = case elaborateVerifiedBytes bs of
    BytesErr err -> SurfaceCombErr (SurfaceCombBytesErr err)
    BytesOk (MkVerifiedBytesElab prog (MkVerifiedSurfaceElab sig closedE closedA sigEnv r0 eqSig ws closedD eqR0 toClosed)) ->
        case decidePureRTerm (eraseTerm closedE) of
            Nothing -> SurfaceCombErr SurfaceCombNotPure
            Just pe ->
                SurfaceCombOk
                    (MkVerifiedSurfaceIota prog sig closedE closedA sigEnv r0 eqSig ws closedD eqR0 toClosed pe (compileIotaClosedPure sig closedE))

-- | Parse, elaborate, verify purity, and compile raw @.dhs@ bytes to a single-@ι@ halt Barker Iota tree.
compileSurfaceBytesIotaHalt :: List Binary -> SurfaceCombResult VerifiedSurfaceIotaHalt
compileSurfaceBytesIotaHalt bs = case elaborateVerifiedBytes bs of
    BytesErr err -> SurfaceCombErr (SurfaceCombBytesErr err)
    BytesOk (MkVerifiedBytesElab prog (MkVerifiedSurfaceElab sig closedE closedA sigEnv r0 eqSig ws closedD eqR0 toClosed)) ->
        case decidePureRTerm (eraseTerm closedE) of
            Nothing -> SurfaceCombErr SurfaceCombNotPure
            Just pe ->
                SurfaceCombOk
                    (MkVerifiedSurfaceIotaHalt prog sig closedE closedA sigEnv r0 eqSig ws closedD eqR0 toClosed pe (compileIotaHaltClosedPure sig closedE))

-- | Parse, elaborate, verify purity, and compile raw @.dhs@ bytes to a total two-normal-form Barker Iota tree.
compileSurfaceBytesIotaTotal :: List Binary -> SurfaceCombResult VerifiedSurfaceIotaTotal
compileSurfaceBytesIotaTotal bs = case elaborateVerifiedBytes bs of
    BytesErr err -> SurfaceCombErr (SurfaceCombBytesErr err)
    BytesOk (MkVerifiedBytesElab prog (MkVerifiedSurfaceElab sig closedE closedA sigEnv r0 eqSig ws closedD eqR0 toClosed)) ->
        case decidePureRTerm (eraseTerm closedE) of
            Nothing -> SurfaceCombErr SurfaceCombNotPure
            Just pe ->
                SurfaceCombOk
                    (MkVerifiedSurfaceIotaTotal prog sig closedE closedA sigEnv r0 eqSig ws closedD eqR0 toClosed pe (compileIotaTotalClosedPure sig closedE))

-- | Compile an 'ElaboratedOpenProgram' through 'compileCheckedMhs'.
compileSurfaceOpenMhs :: ElaboratedOpenProgram -> VerifiedMhsBox

data VerifiedMhsBox where
    MkVerifiedMhsBox :: foreach (sig :: Sig) -> VerifiedMhs sig -> VerifiedMhsBox
compileSurfaceOpenMhs (ElaboratedOpenProgram sig g openE openA _ _ _ _ _ defs openD _) =
    MkVerifiedMhsBox sig (compileCheckedMhs sig g defs openE openA openD)

-- | Compile an 'ElaboratedOpenProgram' through 'compileCheckedIota'.
compileSurfaceOpenIota :: ElaboratedOpenProgram -> VerifiedIotaBox

data VerifiedIotaBox where
    MkVerifiedIotaBox :: foreach (sig :: Sig) -> VerifiedIota sig -> VerifiedIotaBox
compileSurfaceOpenIota (ElaboratedOpenProgram sig g openE openA _ _ _ _ _ defs openD _) =
    MkVerifiedIotaBox sig (compileCheckedIota sig g defs openE openA openD)

-- | Compile an 'ElaboratedOpenProgram' through 'compileCheckedIotaHalt'.
compileSurfaceOpenIotaHalt :: ElaboratedOpenProgram -> VerifiedIotaHaltBox

data VerifiedIotaHaltBox where
    MkVerifiedIotaHaltBox :: foreach (sig :: Sig) -> VerifiedIotaHalt sig -> VerifiedIotaHaltBox
compileSurfaceOpenIotaHalt (ElaboratedOpenProgram sig g openE openA _ _ _ _ _ defs openD _) =
    MkVerifiedIotaHaltBox sig (compileCheckedIotaHalt sig g defs openE openA openD)

-- | Compile an 'ElaboratedOpenProgram' through 'compileCheckedIotaTotal'.
compileSurfaceOpenIotaTotal :: ElaboratedOpenProgram -> VerifiedIotaTotalBox

data VerifiedIotaTotalBox where
    MkVerifiedIotaTotalBox :: foreach (sig :: Sig) -> VerifiedIotaTotal sig -> VerifiedIotaTotalBox
compileSurfaceOpenIotaTotal (ElaboratedOpenProgram sig g openE openA _ _ _ _ _ defs openD _) =
    MkVerifiedIotaTotalBox sig (compileCheckedIotaTotal sig g defs openE openA openD)

--------------------------------------------------------------------------------
-- Headline end-to-end theorems (raw .dhs bytes + SurfaceStepsTo -> MicroHs / Iota)
--------------------------------------------------------------------------------

nullaryConRuntime ::
    foreach (sigEnv :: SigEnv) (cname :: Name) (d :: Nat) (j :: Nat) ->
    lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d j False []) ->
    runtimeResolve sigEnv [] (SECon cname [] []) :~: Just (RCon (Succ d) j [] [])
nullaryConRuntime _ _ _ _ eqCon = case eqCon of Refl -> Refl

{- | End-to-end two-way MicroHs combinator adequacy for any nullary constructor
reached by direct named surface evaluation of a verified surface program.
-}
verifiedSurfaceConMhsIff ::
    forall i.
    foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) (cname :: Name) (d :: Nat) (j :: Nat) (n' :: Nat) ->
    WfSig sig ->
    HasType sig [] closedE closedA ->
    runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
    RStepsTo r0 (eraseTerm closedE) ->
    PureRTerm (eraseTerm closedE) ->
    SurfaceStepsTo sigEnv (wrapSurfaceProgram prog) (SECon cname [] []) ->
    lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d j False []) ->
    conCount sig (Succ d) :~: Succ n' ->
    LTNat j (Succ n') ->
    Iff (i :~: j) (CombHeadStepsTo (appProbesC (compileMhs sig closedE) (Succ n')) (CProbe i))
verifiedSurfaceConMhsIff prog sig closedE closedA sigEnv r0 cname d j n' ws closedD eqR0 toClosed pe ssteps eqCon eqCnt lt =
    case verifiedSurfaceToCoreSteps
        prog
        sig
        closedE
        closedA
        sigEnv
        r0
        (SECon cname [] [])
        (RCon (Succ d) j [] [])
        ws
        closedD
        eqR0
        toClosed
        ssteps
        (nullaryConRuntime sigEnv cname d j eqCon)
        (RVCon ReadyEnd) of
        ReflectSteps v coreSteps eqV ->
            mhsConIff sig ws closedE v (Succ d) j n' closedD pe coreSteps eqV eqCnt lt

{- | End-to-end two-way Barker Iota adequacy for any nullary constructor
reached by direct named surface evaluation of a verified surface program.
-}
verifiedSurfaceConIotaIff ::
    forall i.
    foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) (cname :: Name) (d :: Nat) (j :: Nat) (n' :: Nat) ->
    WfSig sig ->
    HasType sig [] closedE closedA ->
    runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
    RStepsTo r0 (eraseTerm closedE) ->
    PureRTerm (eraseTerm closedE) ->
    SurfaceStepsTo sigEnv (wrapSurfaceProgram prog) (SECon cname [] []) ->
    lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d j False []) ->
    conCount sig (Succ d) :~: Succ n' ->
    LTNat j (Succ n') ->
    Iff (i :~: j) (IotaStepsTo (appProbesI (compileIota sig closedE) (Succ n')) (IProbe i))
verifiedSurfaceConIotaIff prog sig closedE closedA sigEnv r0 cname d j n' ws closedD eqR0 toClosed pe ssteps eqCon eqCnt lt =
    case verifiedSurfaceToCoreSteps
        prog
        sig
        closedE
        closedA
        sigEnv
        r0
        (SECon cname [] [])
        (RCon (Succ d) j [] [])
        ws
        closedD
        eqR0
        toClosed
        ssteps
        (nullaryConRuntime sigEnv cname d j eqCon)
        (RVCon ReadyEnd) of
        ReflectSteps v coreSteps eqV ->
            iotaConIff sig ws closedE v (Succ d) j n' closedD pe coreSteps eqV eqCnt lt

{- | Headline end-to-end MicroHs Boolean readback directly from verified surface
programs and direct named 'SurfaceStepsTo' semantics.
-}
verifiedSurfaceMhsIff ::
    forall i.
    foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) (cname :: Name) (d :: Nat) (j :: Nat) ->
    WfSig sig ->
    HasType sig [] closedE closedA ->
    runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
    RStepsTo r0 (eraseTerm closedE) ->
    PureRTerm (eraseTerm closedE) ->
    SurfaceStepsTo sigEnv (wrapSurfaceProgram prog) (SECon cname [] []) ->
    lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d j False []) ->
    conCount sig (Succ d) :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (i :~: j) (CombHeadStepsTo (appProbesC (compileMhs sig closedE) (Succ (Succ Zero))) (CProbe i))
verifiedSurfaceMhsIff prog sig closedE closedA sigEnv r0 cname d j ws closedD eqR0 toClosed pe ssteps eqCon eqCnt lt =
    verifiedSurfaceConMhsIff prog sig closedE closedA sigEnv r0 cname d j (Succ Zero) ws closedD eqR0 toClosed pe ssteps eqCon eqCnt lt

{- | Headline end-to-end single-@ι@ halt adequacy directly from verified surface
programs and direct named 'SurfaceStepsTo' semantics: @compileIotaHalt sig closedE ->* ι@
if and only if the surface program evaluates to Scott @True@ (@j = 1@).
-}
verifiedSurfaceIotaHaltIff ::
    foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) (cname :: Name) (d :: Nat) (j :: Nat) ->
    WfSig sig ->
    HasType sig [] closedE closedA ->
    runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
    RStepsTo r0 (eraseTerm closedE) ->
    PureRTerm (eraseTerm closedE) ->
    SurfaceStepsTo sigEnv (wrapSurfaceProgram prog) (SECon cname [] []) ->
    lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d j False []) ->
    conCount sig (Succ d) :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (j :~: Succ Zero) (IotaStepsTo (compileIotaHalt sig closedE) IIota)
verifiedSurfaceIotaHaltIff prog sig closedE closedA sigEnv r0 cname d j ws closedD eqR0 toClosed pe ssteps eqCon eqCnt lt =
    case verifiedSurfaceToCoreSteps
        prog
        sig
        closedE
        closedA
        sigEnv
        r0
        (SECon cname [] [])
        (RCon (Succ d) j [] [])
        ws
        closedD
        eqR0
        toClosed
        ssteps
        (nullaryConRuntime sigEnv cname d j eqCon)
        (RVCon ReadyEnd) of
        ReflectSteps v coreSteps eqV ->
            typedToIotaHaltIff sig ws closedE v (Succ d) j closedD pe coreSteps eqV eqCnt lt

{- | Headline divergence of 'compileIotaHalt' when a verified surface program evaluates
in direct named surface semantics to Scott @False@ (@j = 0@).
-}
verifiedSurfaceIotaHaltFalseDiverges ::
    foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) (cname :: Name) (d :: Nat) (nf :: IotaTerm) ->
    WfSig sig ->
    HasType sig [] closedE closedA ->
    runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
    RStepsTo r0 (eraseTerm closedE) ->
    PureRTerm (eraseTerm closedE) ->
    SurfaceStepsTo sigEnv (wrapSurfaceProgram prog) (SECon cname [] []) ->
    lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d Zero False []) ->
    conCount sig (Succ d) :~: Succ (Succ Zero) ->
    IotaStepsTo (compileIotaHalt sig closedE) nf ->
    IotaNF nf ->
    Void
verifiedSurfaceIotaHaltFalseDiverges prog sig closedE closedA sigEnv r0 cname d nf ws closedD eqR0 toClosed pe ssteps eqCon eqCnt toNF nfProof =
    case verifiedSurfaceToCoreSteps
        prog
        sig
        closedE
        closedA
        sigEnv
        r0
        (SECon cname [] [])
        (RCon (Succ d) Zero [] [])
        ws
        closedD
        eqR0
        toClosed
        ssteps
        (nullaryConRuntime sigEnv cname d Zero eqCon)
        (RVCon ReadyEnd) of
        ReflectSteps v coreSteps eqV ->
            typedToIotaHaltFalseDiverges sig ws closedE v (Succ d) nf closedD pe coreSteps eqV eqCnt toNF nfProof

{- | Headline end-to-end total two-normal-form Barker Iota adequacy directly from
verified surface programs and direct named 'SurfaceStepsTo' semantics:
@compileIotaTotal sig closedE ->* ι@ iff @True@ and @->* K@ iff @False@.
-}
verifiedSurfaceIotaTotalIff ::
    foreach (prog :: SProgram) (sig :: Sig) (closedE :: Expr) (closedA :: Ty) (sigEnv :: SigEnv) (r0 :: RTerm) (cname :: Name) (d :: Nat) (j :: Nat) ->
    WfSig sig ->
    HasType sig [] closedE closedA ->
    runtimeResolve sigEnv [] (wrapSurfaceProgram prog) :~: Just r0 ->
    RStepsTo r0 (eraseTerm closedE) ->
    PureRTerm (eraseTerm closedE) ->
    SurfaceStepsTo sigEnv (wrapSurfaceProgram prog) (SECon cname [] []) ->
    lookupConMeta cname (rawCons (sigEnvRaw sigEnv)) :~: Just (MkConMeta cname d j False []) ->
    conCount sig (Succ d) :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Tuple2
        (Iff (j :~: Succ Zero) (IotaStepsTo (compileIotaTotal sig closedE) IIota))
        (Iff (j :~: Zero) (IotaStepsTo (compileIotaTotal sig closedE) IK))
verifiedSurfaceIotaTotalIff prog sig closedE closedA sigEnv r0 cname d j ws closedD eqR0 toClosed pe ssteps eqCon eqCnt lt =
    case verifiedSurfaceToCoreSteps
        prog
        sig
        closedE
        closedA
        sigEnv
        r0
        (SECon cname [] [])
        (RCon (Succ d) j [] [])
        ws
        closedD
        eqR0
        toClosed
        ssteps
        (nullaryConRuntime sigEnv cname d j eqCon)
        (RVCon ReadyEnd) of
        ReflectSteps v coreSteps eqV ->
            typedToIotaTotalIff sig ws closedE v (Succ d) j closedD pe coreSteps eqV eqCnt lt

--------------------------------------------------------------------------------
-- Convenience wrappers directly over ClosedSteps (matching DHCore.Dep.Surface.Bridge)
--------------------------------------------------------------------------------

-- | Two-way MicroHs Boolean adequacy on an elaborated surface program with a closed Core trace.
verifiedSurfaceClosedMhsIff ::
    forall a i.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    ClosedSteps sig closedE v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (i :~: j) (CombHeadStepsTo (appProbesC (compileMhs sig closedE) (Succ (Succ Zero))) (CProbe i))
verifiedSurfaceClosedMhsIff = verifiedMhsBoolIff

-- | Single-@ι@ halt adequacy on an elaborated surface program with a closed Core trace.
verifiedSurfaceClosedIotaHaltIff ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    ClosedSteps sig closedE v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Iff (j :~: Succ Zero) (IotaStepsTo (compileIotaHalt sig closedE) IIota)
verifiedSurfaceClosedIotaHaltIff = verifiedIotaHaltIff

-- | Total two-normal-form Barker Iota adequacy on an elaborated surface program with a closed Core trace.
verifiedSurfaceClosedIotaTotalIff ::
    forall a.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (closedE :: Expr) (v :: Expr) (d :: Nat) (j :: Nat) ->
    HasType sig [] closedE a ->
    PureRTerm (eraseTerm closedE) ->
    ClosedSteps sig closedE v ->
    eraseTerm v :~: RCon d j [] [] ->
    conCount sig d :~: Succ (Succ Zero) ->
    LTNat j (Succ (Succ Zero)) ->
    Tuple2
        (Iff (j :~: Succ Zero) (IotaStepsTo (compileIotaTotal sig closedE) IIota))
        (Iff (j :~: Zero) (IotaStepsTo (compileIotaTotal sig closedE) IK))
verifiedSurfaceClosedIotaTotalIff = verifiedIotaTotalIff
