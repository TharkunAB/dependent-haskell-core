{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Host runtime, call-by-need evaluator, prefix bit codec, and stratified
certificate dispatcher for John Tromp's Binary Lambda Calculus (BLC), the
4-corner substructural one-point bases (@zeta@ = @BCI@, @kappa@ = @BCK@,
Rosser @rho@ = @BCIW@ / @{I, J}@, and default Barker @iota@ = @BCIWK@ /
@{S, K}@), Gödel System T, flat-step Hilbert/MM0 proof certificates, and
compact Edinburgh LF / lambda-Pi-modulo certificates.

This module has zero dependency on @-package ghc@.

See Note [Call-by-need Krivine graph reduction for BLC] and
Note [Stratified mix-and-match certificate lowering].
-}
module DHCoreHost.BLC (
    -- * BLC terms, statistics, and kernel bridge
    BLCTerm (..),
    BLCStats (..),
    BLCEvalResult (..),
    bitsToString,
    stringToBits,
    fromKernelLTerm,
    toKernelLTerm,
    yTrompBLC,
    rtermToBLC,
    rtermToBLCOpt,
    optBLCTerm,
    encodeBLCString,
    parseBLCString,
    blcStats,

    -- * Fast call-by-need BLC evaluator and Scott readout
    evalBLC,
    readBLCBool,
    readBLCNat,
    readBLCCon,
    matchBLCRTerm,

    -- * Selectable certificate backends and stratified mix-and-match lowering
    CertMode (..),
    parseCertMode,
    certModeName,
    blcToPTerm,
    classifyBLCTier,
    tierToCertTier,
    abstractToHTerm,
    checkClosedBLC,
    lowerToOnePointBits,
    lowerAutoBLCBits,
    SystemTReport (..),
    compileAndVerifyChecked,
    compileAndVerifyClosedSystemT,
    compileAndVerifySystemTEntry,
    formatSystemTReport,
    formatHilbertCertReport,
    formatLFCertReport,
    formatAutoCertReport,
    formatAutoModeReport,

    -- * Identity-framed self-evaluating binary bitstreams (.iota, .rho, .kappa, .zeta, .blc)
    certModeIdentityPrefix,
    packBitstream,
    unpackBitstream,

    -- * Proof-carrying contextual superoptimization bridge (DHCore.Dep.Superopt)
    mineHoistPlan,
    hoistPlanCount,
    superoptHostRTerm,
    SuperoptEntryResult (..),
    superoptCheckedEntry,
) where

import Control.Monad.ST (ST, runST)
import DHCore.Dep.Check (CheckRoles, Checked (..), checkedRolesOf, wfSig)
import qualified DHCore.Dep.Comb.BLC as KBLCProof
import qualified DHCore.Dep.Comb.BLCSyntax as KBLC
import qualified DHCore.Dep.Comb.IotaSyntax as KIota
import qualified DHCore.Dep.Comb.Lambda as KLam
import qualified DHCore.Dep.Comb.Syntax as KComb
import DHCore.Dep.Env (
    CheckedDefs (..),
    CheckedExt (..),
    ClosedTerm (..),
    EnvMode (Complete),
    TransparentExt (..),
    closeCheckedDefs,
    extendCheckedIn,
    extendTransparentIn,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Force (derivSize, runtimeTypeSize, wfSigSize)
import DHCore.Dep.Hilbert.BetaSyntax (
    BasisComb (..),
    Bit (..),
    CertTier (..),
    TTerm (..),
    TTy (..),
    basisCombTree,
    eraseTTermToLam,
    natToScottBoolLam,
 )
import DHCore.Dep.Hilbert.Cert (certComposeBB_BCI, certIdentityBCI, certIdentitySK)
import DHCore.Dep.Hilbert.CertSyntax (checkHilbertCert, encodeCertBits)
import DHCore.Dep.Hilbert.LF (lfBetaCastObj, lfBetaCastTy, lfProofIdObj, lfProofIdTy, sigHilbertLF)
import DHCore.Dep.Hilbert.LFSyntax (checkLFObj)
import qualified DHCore.Dep.Hilbert.SubstructuralSyntax as KSub
import DHCore.Dep.Hilbert.Syntax (HTerm (..), PTerm (..), Tier (..))
import DHCore.Dep.Hilbert.SystemT (
    HaltsNat (..),
    IsNumeral (..),
    TWhnfStepsTo (..),
    evalSysT,
 )
import DHCore.Dep.Hilbert.SystemTCompile (
    CompiledNatResult (..),
    CompiledSysT (..),
    RecognizedLogicalSysT (..),
    compileSystemT,
    compileSystemTExt,
    compiledHaltsNat,
    descToTTy,
    recognizeClosedSystemT,
    recognizeClosedSystemTExt,
 )
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LocalContext (WfCtx (..))
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Sig (Decl (..), Is (..), Sig)
import qualified DHCore.Dep.Superopt as KSup
import DHCore.Dep.Syntax (Expr, SlotTag (..), Ty)
import DHCore.Dep.Typing (HasType, WfSig)
import DHCoreHost.CheckedEnv (CheckedEntry (..), CheckedEnv, checkedEnvEntries, checkedEnvSig)
import DHCoreHost.OHS (OhsStatus (..))
import DHCoreHost.Traverse (declRefs, remapDecl, remapExpr, remapTy, toNat)
import Data.Bits (setBit, shiftR, testBit, (.&.))
import qualified Data.ByteString as BS
import Data.Char (isSpace)
import Data.Graph (flattenSCC, stronglyConnComp)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.Kind (Type)
import Data.List (minimumBy, sortBy, stripPrefix)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Ord (Down (..), comparing)
import Data.STRef (STRef, newSTRef, readSTRef, writeSTRef)
import Data.Type.Equality ((:~:) (Refl))
import Data.Word (Word8)

{- Note [Call-by-need Krivine graph reduction for BLC]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Evaluating Scott-encoded de Bruijn lambda terms (including Tromp's 25-bit
fixed-point combinator @Y_Tromp = \f. (\x. x x) (\x. f (x x))@) via naive
syntactic substitution can duplicate redexes exponentially.

'evalBLC' implements a call-by-need environment-closure machine inside 'ST':

  * Every deferred argument is allocated once as a mutable 'STRef' thunk
    holding @Thunk env term@.
  * A de Bruijn index @BLVar n@ resolves directly to the @n@-th thunk cell
    in the current environment list.
  * Forcing a thunk evaluates it to WHNF (@VClos env body@ or @VProbe k args@)
    and overwrites the 'STRef' in place with @BlackHole@ -> @Done val@ so
    repeated occurrences share one reduction.
  * Probing Scott constructors supplies fresh @VProbe 0 .. VProbe (n-1)@
    arguments, matching "DHCoreHost.Iota" and "DHCore.Dep.Comb.Scott".
-}

{- Note [Stratified mix-and-match certificate lowering]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Because the substructural calculi form an exact inclusion lattice
(@BCI ↪ BCK ↪ BCIWK@, @BCI ↪ BCIW ↪ BCIWK@, @BCK ↪ SystemT ↪ SK / BLC / ι@),
@--cert=auto@ inspects each closed binding's de Bruijn variable usage
('classifyBLCTier') and selects the strongest sound certificate tier:

  * Linear (@= 1@ use per binder, zero fixpoints)   -> @zeta@ (@λf. f C B I@)
  * Affine (@<= 1@ use per binder, zero fixpoints)  -> @kappa@ (@λf. f K* B C@)
  * Relevant (@>= 1@ use per binder, no @K@)        -> Rosser @rho@ (@λf. f J I I@, includes @Y_Tromp@!)
  * Unrestricted (@>= 0@ uses, @BCIWK@ / @{S, K}@)  -> @BLC-opt@ (25-bit @Y_Tromp@) / default Barker @ι@

Explicit @--cert=iota@ remains the default target everywhere.
-}

-- | Pure closed de Bruijn lambda term for John Tromp's Binary Lambda Calculus.
data BLCTerm
    = BLVar !Int
    | BLLam !BLCTerm
    | BLApp !BLCTerm !BLCTerm
    deriving (Eq, Ord, Show)

-- | Structural and bit-length statistics of a 'BLCTerm'.
data BLCStats = BLCStats
    { bsBits :: !Int
    , bsLambdas :: !Int
    , bsApps :: !Int
    , bsVars :: !Int
    , bsDepth :: !Int
    }
    deriving (Eq, Show)

-- | Result of evaluating a 'BLCTerm' to weak head normal form.
data BLCEvalResult = BLCEvalResult
    { berSteps :: !Int
    , berHead :: !String
    }
    deriving (Eq, Show)

-- | Selectable certificate backend modes for @dhcore-comb --cert=...@.
data CertMode
    = CertIota
    | CertBLC
    | CertBLCOpt
    | CertZeta
    | CertKappa
    | CertRho
    | CertSystemT
    | CertHilbert
    | CertLF
    | CertAuto
    | CertAutoTier
    | CertAutoSize
    deriving (Eq, Ord, Show)

-- | Parse a @--cert@ flag value or substructural synonym (default is 'CertIota').
parseCertMode :: String -> Either String CertMode
parseCertMode = \case
    "iota" -> Right CertIota
    "bciwk" -> Right CertIota
    "sk" -> Right CertIota
    "blc" -> Right CertBLC
    "blc-opt" -> Right CertBLCOpt
    "zeta" -> Right CertZeta
    "bci" -> Right CertZeta
    "kappa" -> Right CertKappa
    "bck" -> Right CertKappa
    "rho" -> Right CertRho
    "rosser" -> Right CertRho
    "bciw" -> Right CertRho
    "ij" -> Right CertRho
    "system-t" -> Right CertSystemT
    "hilbert" -> Right CertHilbert
    "lf" -> Right CertLF
    "auto" -> Right CertAuto
    "auto-tier" -> Right CertAutoTier
    "resource" -> Right CertAutoTier
    "auto-size" -> Right CertAutoSize
    "smallest" -> Right CertAutoSize
    other ->
        Left
            ( "unsupported --cert: "
                ++ other
                ++ " (expected iota|blc|blc-opt|zeta|kappa|rho|system-t|hilbert|lf|auto|auto-tier|auto-size; synonyms: bci, bck, rosser, bciw, ij, bciwk, sk, resource, smallest)"
            )

-- | Canonical CLI name of a 'CertMode'.
certModeName :: CertMode -> String
certModeName = \case
    CertIota -> "iota"
    CertBLC -> "blc"
    CertBLCOpt -> "blc-opt"
    CertZeta -> "zeta"
    CertKappa -> "kappa"
    CertRho -> "rho"
    CertSystemT -> "system-t"
    CertHilbert -> "hilbert"
    CertLF -> "lf"
    CertAuto -> "auto"
    CertAutoTier -> "auto-tier"
    CertAutoSize -> "auto-size"

-- | Convert a kernel bit list ('Bit') to an ASCII @0@/@1@ string.
bitsToString :: [Bit] -> String
bitsToString = map (\case B0 -> '0'; B1 -> '1')

-- | Parse an ASCII @0@/@1@ bit string (ignoring whitespace) into kernel 'Bit's.
stringToBits :: String -> Either String [Bit]
stringToBits = go []
  where
    go acc [] = Right (reverse acc)
    go acc (c : cs)
        | isSpace c = go acc cs
        | c == '0' = go (B0 : acc) cs
        | c == '1' = go (B1 : acc) cs
        | otherwise = Left ("invalid bit character: " ++ show c)

intToNat :: Int -> Nat
intToNat = toNat

-- | Tromp's 25-bit fixed-point combinator @\f. (\x. x x) (\x. f (x x))@.
yTrompBLC :: BLCTerm
yTrompBLC =
    BLLam
        ( BLApp
            (BLLam (BLApp (BLVar 0) (BLVar 0)))
            (BLLam (BLApp (BLVar 1) (BLApp (BLVar 0) (BLVar 0))))
        )

-- | Convert a kernel pure 'KLam.LTerm' (after 'KBLC.elimYLam') to a host 'BLCTerm'.
fromKernelLTerm :: KLam.LTerm -> Either String BLCTerm
fromKernelLTerm = \case
    KLam.LVar n -> Right (BLVar (natToInt n))
    KLam.LLam b -> BLLam <$> fromKernelLTerm b
    KLam.LApp f a -> BLApp <$> fromKernelLTerm f <*> fromKernelLTerm a
    KLam.LY -> Right yTrompBLC
    KLam.LProbe k -> Left ("cannot convert probe LProbe " ++ show (natToInt k) ++ " to pure BLC")

-- | Convert a host 'BLCTerm' back to a kernel pure 'KLam.LTerm'.
toKernelLTerm :: BLCTerm -> KLam.LTerm
toKernelLTerm = \case
    BLVar n -> KLam.LVar (intToNat n)
    BLLam b -> KLam.LLam (toKernelLTerm b)
    BLApp f a -> KLam.LApp (toKernelLTerm f) (toKernelLTerm a)

-- | Check whether an 'RTerm' stays in the literal-free fragment supported by kernel BLC.
hasUnsupportedLit :: RTerm -> Bool
hasUnsupportedLit = \case
    RVar _ -> False
    RLam b -> hasUnsupportedLit b
    RApp f a -> hasUnsupportedLit f || hasUnsupportedLit a
    RBox b -> hasUnsupportedLit b
    RUnbox e -> hasUnsupportedLit e
    RCoLam b -> hasUnsupportedLit b
    RCoApp e -> hasUnsupportedLit e
    RCon _ _ ord es -> (TagPrim `elem` ord) || any hasUnsupportedLit es
    RCase e alts -> hasUnsupportedLit e || any hasUnsupportedLit alts
    RCaseR e alts -> hasUnsupportedLit e || any hasUnsupportedLit alts
    RLet e b -> hasUnsupportedLit e || hasUnsupportedLit b
    RFix b -> hasUnsupportedLit b
    RCaseLit{} -> True
    RLit{} -> True
    RIntAdd{} -> True
    RAbsurd -> False

-- | Lower a literal-free 'RTerm' to unoptimized Tromp BLC via the verified kernel pipeline.
rtermToBLC :: Sig -> RTerm -> Either String BLCTerm
rtermToBLC sig rt
    | hasUnsupportedLit rt = Left "BLC requires the literal-free pure RTerm fragment (found RLit/RCaseLit/RIntAdd/TagPrim)"
    | otherwise = fromKernelLTerm (KBLC.elimYLam (KLam.rtermToLam sig rt))

-- | Lower a literal-free 'RTerm' to optimized Tromp BLC (verified 'optLamIter' + 'hoistDup').
rtermToBLCOpt :: Sig -> RTerm -> Either String BLCTerm
rtermToBLCOpt sig rt
    | hasUnsupportedLit rt = Left "BLC-opt requires the literal-free pure RTerm fragment (found RLit/RCaseLit/RIntAdd/TagPrim)"
    | otherwise =
        let base = KBLC.elimYLam (KLam.rtermToLam sig rt)
            n4 = Succ (Succ (Succ (Succ Zero)))
         in fromKernelLTerm (KBLC.hoistDup (KBLC.optLamIter n4 base))

-- | Run the verified dead/linear contraction + duplicate hoisting optimizer on a 'BLCTerm'.
optBLCTerm :: BLCTerm -> BLCTerm
optBLCTerm t =
    let n4 = Succ (Succ (Succ (Succ Zero)))
     in case fromKernelLTerm (KBLC.hoistDup (KBLC.optLamIter n4 (toKernelLTerm t))) of
            Right t' -> t'
            Left _ -> t

-- | Encode a 'BLCTerm' into its Tromp prefix-free @0@/@1@ bit string.
encodeBLCString :: BLCTerm -> String
encodeBLCString t = go t ""
  where
    go (BLVar n) rest = replicate (n + 1) '1' ++ ('0' : rest)
    go (BLLam b) rest = '0' : '0' : go b rest
    go (BLApp f a) rest = '0' : '1' : go f (go a rest)

-- | Parse a complete Tromp BLC prefix bit string (ignoring whitespace).
parseBLCString :: String -> Either String BLCTerm
parseBLCString raw = do
    let bits = filter (not . isSpace) raw
    (t, rest) <- parseOne bits
    if null rest
        then Right t
        else Left ("trailing BLC bits after complete term: " ++ take 16 rest)
  where
    parseOne [] = Left "unexpected end of BLC bit stream"
    parseOne ('0' : '0' : bs) = do
        (b, rest) <- parseOne bs
        Right (BLLam b, rest)
    parseOne ('0' : '1' : bs) = do
        (f, r1) <- parseOne bs
        (a, r2) <- parseOne r1
        Right (BLApp f a, r2)
    parseOne ('0' : []) = Left "truncated BLC constructor tag"
    parseOne ('1' : bs) = parseVar 0 bs
    parseOne (c : _) = Left ("invalid character in BLC bit stream: " ++ show c)

    parseVar !n ('1' : bs) = parseVar (n + 1) bs
    parseVar !n ('0' : bs) = Right (BLVar n, bs)
    parseVar _ [] = Left "unterminated unary de Bruijn index in BLC bit stream"
    parseVar _ (c : _) = Left ("invalid character in BLC de Bruijn index: " ++ show c)

-- | Compute exact bit-length and structural statistics of a 'BLCTerm'.
blcStats :: BLCTerm -> BLCStats
blcStats = \case
    BLVar n -> BLCStats (n + 2) 0 0 1 1
    BLLam b ->
        let s = blcStats b
         in BLCStats (2 + bsBits s) (1 + bsLambdas s) (bsApps s) (bsVars s) (1 + bsDepth s)
    BLApp f a ->
        let sf = blcStats f
            sa = blcStats a
         in BLCStats
                (2 + bsBits sf + bsBits sa)
                (bsLambdas sf + bsLambdas sa)
                (1 + bsApps sf + bsApps sa)
                (bsVars sf + bsVars sa)
                (1 + max (bsDepth sf) (bsDepth sa))

-- ---------------------------------------------------------------------------
-- Fast call-by-need Krivine graph evaluator for BLC
-- ---------------------------------------------------------------------------

data BVal s
    = VClos ![Thunk s] !BLCTerm
    | VProbe !Int ![Thunk s]

data ThunkState s
    = TSDelayed ![Thunk s] !BLCTerm
    | TSBlackHole
    | TSDone !(BVal s)

type Thunk s = STRef s (ThunkState s)

evalToWhnf :: forall s. Int -> STRef s Int -> [Thunk s] -> BLCTerm -> ST s (Either String (BVal s))
evalToWhnf fuel stepsRef env0 term0 = go env0 term0 []
  where
    tick :: ST s Bool
    tick = do
        s <- readSTRef stepsRef
        if s >= fuel
            then pure False
            else do
                writeSTRef stepsRef (s + 1)
                pure True

    go :: [Thunk s] -> BLCTerm -> [Thunk s] -> ST s (Either String (BVal s))
    go env (BLApp f a) stack = do
        argThunk <- newSTRef (TSDelayed env a)
        go env f (argThunk : stack)
    go env (BLLam body) [] = pure (Right (VClos env body))
    go env (BLLam body) (arg : stack) = do
        ok <- tick
        if not ok
            then pure (Left ("BLC evaluator out of fuel (" ++ show fuel ++ " steps)"))
            else go (arg : env) body stack
    go env (BLVar idx) stack = case drop idx env of
        [] -> pure (Left ("unbound BLC de Bruijn variable " ++ show idx))
        (th : _) ->
            forceThunk th >>= \case
                Left err -> pure (Left err)
                Right val -> applyVal val stack

    forceThunk :: Thunk s -> ST s (Either String (BVal s))
    forceThunk th =
        readSTRef th >>= \case
            TSDone v -> pure (Right v)
            TSBlackHole -> pure (Left "BLC evaluator hit blackhole (non-terminating self-cycle)")
            TSDelayed env t -> do
                writeSTRef th TSBlackHole
                res <- go env t []
                case res of
                    Left err -> pure (Left err)
                    Right val -> do
                        writeSTRef th (TSDone val)
                        pure (Right val)

    applyVal :: BVal s -> [Thunk s] -> ST s (Either String (BVal s))
    applyVal val [] = pure (Right val)
    applyVal (VClos env body) (arg : stack) = do
        ok <- tick
        if not ok
            then pure (Left ("BLC evaluator out of fuel (" ++ show fuel ++ " steps)"))
            else go (arg : env) body stack
    applyVal (VProbe k args) stack = pure (Right (VProbe k (args ++ stack)))

-- | Evaluate a closed 'BLCTerm' to weak head normal form under call-by-need reduction.
evalBLC :: Int -> BLCTerm -> Either String BLCEvalResult
evalBLC fuel term = runST $ do
    stepsRef <- newSTRef 0
    res <- evalToWhnf fuel stepsRef [] term
    steps <- readSTRef stepsRef
    pure $ case res of
        Left err -> Left err
        Right (VClos _ _) -> Right (BLCEvalResult steps "λ")
        Right (VProbe k args) -> Right (BLCEvalResult steps ("P" ++ show k ++ "/" ++ show (length args)))

-- | Probe a closed 'BLCTerm' expecting a Scott-encoded @n@-constructor value.
probeBLC :: Int -> Int -> BLCTerm -> ST s (Either String (Maybe (Int, [Thunk s]), Int))
probeBLC fuel nCons term = do
    stepsRef <- newSTRef 0
    probes <- mapM (\i -> newSTRef (TSDone (VProbe i []))) [0 .. nCons - 1]
    res <-
        evalToWhnf fuel stepsRef [] term >>= \case
            Left err -> pure (Left err)
            Right val -> applyProbes fuel stepsRef val probes
    steps <- readSTRef stepsRef
    pure $ case res of
        Left err -> Left err
        Right (VProbe tag fields) -> Right (Just (tag, fields), steps)
        Right (VClos _ _) -> Right (Nothing, steps)

applyProbes :: Int -> STRef s Int -> BVal s -> [Thunk s] -> ST s (Either String (BVal s))
applyProbes _ _ val [] = pure (Right val)
applyProbes fuel stepsRef (VClos env body) (p : ps) = do
    s <- readSTRef stepsRef
    if s >= fuel
        then pure (Left ("BLC probe out of fuel (" ++ show fuel ++ " steps)"))
        else do
            writeSTRef stepsRef (s + 1)
            evalToWhnf fuel stepsRef (p : env) body >>= \case
                Left err -> pure (Left err)
                Right val' -> applyProbes fuel stepsRef val' ps
applyProbes _ _ (VProbe k args) ps = pure (Right (VProbe k (args ++ ps)))

-- | Read back a 2-constructor Scott boolean (@0 = False@, @1 = True@).
readBLCBool :: Int -> BLCTerm -> Either String (Maybe Bool, Int)
readBLCBool fuel term = runST $ do
    probeBLC fuel 2 term >>= \case
        Left err -> pure (Left err)
        Right (Just (0, []), steps) -> pure (Right (Just False, steps))
        Right (Just (1, []), steps) -> pure (Right (Just True, steps))
        Right (_, steps) -> pure (Right (Nothing, steps))

-- | Read back a 2-constructor Scott Peano natural (@0 = Z@, @1 = S n@).
readBLCNat :: Int -> BLCTerm -> Either String (Maybe Int, Int)
readBLCNat fuel term = runST $ do
    stepsRef <- newSTRef 0
    th0 <- newSTRef (TSDelayed [] term)
    res <- goNat fuel stepsRef 0 th0
    steps <- readSTRef stepsRef
    pure $ case res of
        Left err -> Left err
        Right m -> Right (m, steps)
  where
    goNat :: Int -> STRef s Int -> Int -> Thunk s -> ST s (Either String (Maybe Int))
    goNat maxFuel stepsRef !acc th = do
        p0 <- newSTRef (TSDone (VProbe 0 []))
        p1 <- newSTRef (TSDone (VProbe 1 []))
        forceVal maxFuel stepsRef th >>= \case
            Left err -> pure (Left err)
            Right val ->
                applyProbes maxFuel stepsRef val [p0, p1] >>= \case
                    Left err -> pure (Left err)
                    Right (VProbe 0 []) -> pure (Right (Just acc))
                    Right (VProbe 1 [nextTh]) -> goNat maxFuel stepsRef (acc + 1) nextTh
                    Right _ -> pure (Right Nothing)

forceVal :: Int -> STRef s Int -> Thunk s -> ST s (Either String (BVal s))
forceVal fuel stepsRef th =
    readSTRef th >>= \case
        TSDone v -> pure (Right v)
        TSBlackHole -> pure (Left "BLC evaluator hit blackhole")
        TSDelayed env t -> do
            writeSTRef th TSBlackHole
            evalToWhnf fuel stepsRef env t >>= \case
                Left err -> pure (Left err)
                Right v -> do
                    writeSTRef th (TSDone v)
                    pure (Right v)

-- | Read back the top-level constructor tag of an @n@-constructor Scott value.
readBLCCon :: Int -> Int -> BLCTerm -> Either String (Maybe (Int, Int), Int)
readBLCCon fuel nCons term = runST $ do
    probeBLC fuel nCons term >>= \case
        Left err -> pure (Left err)
        Right (Just (tag, fields), steps) -> pure (Right (Just (tag, length fields), steps))
        Right (Nothing, steps) -> pure (Right (Nothing, steps))

conCountSig :: Sig -> Nat -> Int
conCountSig _ Zero = 2
conCountSig [] (Succ _) = 0
conCountSig (MkDecl _ cs : _) (Succ Zero) = length cs
conCountSig (MkCoDecl _ cs : _) (Succ Zero) = length cs
conCountSig (_ : _) (Succ Zero) = 0
conCountSig (_ : ds) (Succ (Succ d)) = conCountSig ds (Succ d)

-- | Differential agreement between a 'BLCTerm' and an evaluated kernel 'RTerm' value.
matchBLCRTerm :: Int -> Sig -> BLCTerm -> RTerm -> Either String (Bool, Int)
matchBLCRTerm fuel sig term expected = runST (runMatch fuel sig term expected)

runMatch :: forall s. Int -> Sig -> BLCTerm -> RTerm -> ST s (Either String (Bool, Int))
runMatch fuel sig term expected = do
    stepsRef <- newSTRef 0
    th0 <- newSTRef (TSDelayed [] term)
    res <- matchThunk stepsRef th0 expected
    steps <- readSTRef stepsRef
    pure $ case res of
        Left err -> Left err
        Right ok -> Right (ok, steps)
  where
    matchThunk :: STRef s Int -> Thunk s -> RTerm -> ST s (Either String Bool)
    matchThunk stepsRef th (RCon d tag ord fields) = do
        let nCons = conCountSig sig d
        if nCons <= 0
            then pure (Right False)
            else do
                probes <- mapM (\i -> newSTRef (TSDone (VProbe i []))) [0 .. nCons - 1]
                forceVal fuel stepsRef th >>= \case
                    Left err -> pure (Left err)
                    Right val ->
                        applyProbes fuel stepsRef val probes >>= \case
                            Left err -> pure (Left err)
                            Right (VProbe gotTag gotFields)
                                | gotTag == natToInt tag ->
                                    matchOrderedFields stepsRef ord gotFields fields
                            Right _ -> pure (Right False)
    matchThunk stepsRef th _ =
        forceVal fuel stepsRef th >>= \case
            Left err -> pure (Left err)
            Right (VClos _ _) -> pure (Right True)
            Right (VProbe _ _) -> pure (Right False)

    matchOrderedFields :: STRef s Int -> [SlotTag] -> [Thunk s] -> [RTerm] -> ST s (Either String Bool)
    matchOrderedFields _ [] [] [] = pure (Right True)
    matchOrderedFields stepsRef (TagTm : ord) (g : gs) (f : fs) =
        matchThunk stepsRef g f >>= \case
            Left err -> pure (Left err)
            Right False -> pure (Right False)
            Right True -> matchOrderedFields stepsRef ord gs fs
    matchOrderedFields stepsRef (TagTy : ord) (_ : gs) fs = matchOrderedFields stepsRef ord gs fs
    matchOrderedFields stepsRef (TagTyK : ord) (_ : gs) fs = matchOrderedFields stepsRef ord gs fs
    matchOrderedFields stepsRef (TagTyArr : ord) (_ : gs) fs = matchOrderedFields stepsRef ord gs fs
    matchOrderedFields stepsRef (TagCo : ord) (_ : gs) fs = matchOrderedFields stepsRef ord gs fs
    matchOrderedFields _ _ _ _ = pure (Right False)

-- ---------------------------------------------------------------------------
-- Substructural tier classifier and selectable certificate emitters
-- ---------------------------------------------------------------------------

-- | Convert a host 'BLCTerm' into the kernel pure lambda term 'PTerm'.
blcToPTerm :: BLCTerm -> PTerm
blcToPTerm = \case
    BLVar x -> PVar (intToNat x)
    BLLam b -> PLam (blcToPTerm b)
    BLApp f a -> PApp (blcToPTerm f) (blcToPTerm a)

tierToCertTier :: Tier -> CertTier
tierToCertTier = \case
    TierBCI -> CTierBCI
    TierBCK -> CTierBCK
    TierBCIW -> CTierBCIW
    TierSK -> CTierSK

{- | Classify a closed 'BLCTerm' into the strongest substructural certificate tier it inhabits
via the verified total kernel classifier 'KSub.classifyPTier'.
Note that Tromp's @Y_Tromp = \f. (\x. x x) (\x. f (x x))@ uses @f@ once and each @x@ twice
(zero @K@ weakening), so it naturally classifies as relevant 'CTierBCIW' (Rosser @rho@).
-}
classifyBLCTier :: BLCTerm -> CertTier
classifyBLCTier = tierToCertTier . KSub.classifyPTier . blcToPTerm

{- Note [Eta contraction and observable WHNF]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Eta contraction (@\x. f x -> f@) is unsound under lazy evaluation with
observable weak head normal forms. For example, @\x. Omega x@ is already a
WHNF value, while @Omega@ diverges without reaching WHNF.

'abstractToHTerm' and 'lowerToOnePointBits' delegate directly to the verified
total kernel definitions 'KSub.abstractPTerm' and 'KSub.lowerPTermToOnePointBits'
in "DHCore.Dep.Hilbert.SubstructuralSyntax". That kernel module omits eta
contraction, emits @B f' I@ for the right-only case, and carries a machine-checked
WHNF-preserving operational simulation proof in "DHCore.Dep.Hilbert.Substructural".

See Note [WHNF-preserving substructural bracket abstraction] in
"DHCore.Dep.Hilbert.SubstructuralSyntax".
-}

explainSubstructuralReject :: Tier -> Tier -> String
explainSubstructuralReject want got = case (want, got) of
    (TierBCI, TierBCK) ->
        "term weakens an unused binder; outside linear BCI / zeta (use --cert=kappa or --cert=iota)"
    (TierBCI, TierBCIW) ->
        "term duplicates a binder; outside linear BCI / zeta (use --cert=rho or --cert=iota)"
    (TierBCI, TierSK) ->
        "term weakens and duplicates binders; outside linear BCI / zeta (use --cert=iota)"
    (TierBCK, TierBCIW) ->
        "term duplicates a binder; outside affine BCK / kappa (use --cert=rho or --cert=iota)"
    (TierBCK, TierSK) ->
        "term duplicates a binder; outside affine BCK / kappa (use --cert=rho or --cert=iota)"
    (TierBCIW, TierBCK) ->
        "term weakens an unused binder; outside relevant BCIW / Rosser rho (use --cert=kappa or --cert=iota)"
    (TierBCIW, TierSK) ->
        "term weakens an unused binder; outside relevant BCIW / Rosser rho (use --cert=kappa or --cert=iota)"
    _ -> "term is outside requested substructural tier " ++ show want

-- | Bracket-abstract a 'BLCTerm' into an 'HTerm', preserving free variables.
abstractToHTerm :: CertTier -> BLCTerm -> Either String HTerm
abstractToHTerm ctier term =
    let pt = blcToPTerm term
        tier = KSub.certToTier ctier
     in case KSub.abstractPTerm tier pt of
            Just ht -> Right ht
            Nothing -> Left (explainSubstructuralReject tier (KSub.classifyPTier pt))

-- | Check de Bruijn indices before converting a closed term to a basis tree.
checkClosedBLC :: BLCTerm -> Either String ()
checkClosedBLC = checkAt 0
  where
    checkAt depth (BLVar x)
        | 0 <= x && x < depth = Right ()
        | otherwise = Left ("one-point encoding requires a closed BLC term: index " ++ show x ++ " at depth " ++ show depth)
    checkAt depth (BLLam b) = checkAt (depth + 1) b
    checkAt depth (BLApp f a) = checkAt depth f >> checkAt depth a

{- | Compile a closed 'BLCTerm' into one-point prefix bit-code for @zeta@ (@BCI@),
@kappa@ (@BCK@), or Rosser @rho@ (@BCIW@ / @{I, J}@) via verified
'KSub.lowerPTermToOnePointBits'.

Duplicating terms (including @Omega@ and @Y_Tromp@) fail closed in @zeta@ and
@kappa@ because the verified kernel rejects contraction in 'TierBCI' and
'TierBCK'. Rosser @rho@ ('TierBCIW') accepts @Y_Tromp@ whenever there is no
@K@ weakening.
-}
lowerToOnePointBits :: CertMode -> BLCTerm -> Either String (String, Int)
lowerToOnePointBits mode term = case mode of
    CertZeta -> lowerForTier TierBCI
    CertKappa -> lowerForTier TierBCK
    CertRho -> lowerForTier TierBCIW
    _ -> Left ("lowerToOnePointBits called with non-one-point mode: " ++ certModeName mode)
  where
    lowerForTier tier = do
        checkClosedBLC term
        lowerBLCAtTier tier (blcToPTerm term)

lowerBLCAtTier :: Tier -> PTerm -> Either String (String, Int)
lowerBLCAtTier tier pt = case KSub.lowerPTermToOnePointBits tier pt of
    Just bs ->
        let s = bitsToString bs
         in Right (s, length s)
    Nothing -> Left (explainSubstructuralReject tier (KSub.classifyPTier pt))

-- | Check and lower a closed 'BLCTerm' to its strongest one-point basis.
lowerAutoBLCBits :: BLCTerm -> Either String (CertTier, String, Int)
lowerAutoBLCBits term = do
    checkClosedBLC term
    let pt = blcToPTerm term
        tier = KSub.classifyPTier pt
    (bits, size) <- lowerBLCAtTier tier pt
    Right (tierToCertTier tier, bits, size)

-- ---------------------------------------------------------------------------
-- Verified Gödel System T fragment compiler (DHCore.Dep.Hilbert.SystemTCompile)
-- ---------------------------------------------------------------------------

-- | Verified Gödel System T recognition and compilation report for a closed entry.
data SystemTReport = SystemTReport
    { strEntry :: !String
    , strMode :: !String
    , strTTy :: !TTy
    , strTTerm :: !TTerm
    , strTTermNodes :: !Int
    , strEvalNat :: !(Maybe Int)
    , strHaltsWitnessSteps :: !(Maybe Int)
    , strIotaBits :: !Int
    , strIotaLeaves :: !Int
    }
    deriving (Eq, Show)

data SysTReplayScope (sig :: Sig) where
    SysTReplayScope ::
        forall (sig :: Sig) (n :: Nat).
        Is n ->
        foreach (g :: IC.Context n) ->
        WfCtx sig (IC.forgetContext g) ->
        CheckedDefs Complete sig (IC.forgetContext g) ->
        SysTReplayScope sig

tTermSize :: TTerm -> Int
tTermSize = \case
    TS -> 1
    TK -> 1
    TZ -> 1
    TSucc -> 1
    TRec -> 1
    TApp f a -> 1 + tTermSize f + tTermSize a

tWhnfStepsLen :: TWhnfStepsTo a b -> Int
tWhnfStepsLen TWStepsRefl = 0
tWhnfStepsLen (TWStepsCons _ rest) = 1 + tWhnfStepsLen rest

numeralStepsLen :: IsNumeral e n -> Int
numeralStepsLen (NumZero st) = tWhnfStepsLen st
numeralStepsLen (NumSucc st rest) = 1 + tWhnfStepsLen st + numeralStepsLen rest

iotaTermLeaves :: KIota.IotaTerm -> Int
iotaTermLeaves = \case
    KIota.IApp f a -> iotaTermLeaves f + iotaTermLeaves a
    _ -> 1

buildSystemTReport ::
    String ->
    String ->
    CompiledSysT sig e ty ->
    Either String SystemTReport
buildSystemTReport entryName modeTag cs@(MkCompiledSysT _ desc tt _ hSys _) =
    let tty = descToTTy desc
        nodes = tTermSize tt
        (mEval, mSteps, iotaTree) = case compiledHaltsNat cs of
            Just (MkCompiledNatResult _ _ Refl hNat (MkHaltsNat (Is nHalt) numHalt) _) ->
                let semVal = natToInt (evalSysT hNat)
                    haltVal = natToInt nHalt
                    steps = numeralStepsLen numHalt
                    tree = KIota.skToIota (KComb.lowerToSK (KComb.compileOpt (natToScottBoolLam tt)))
                 in if semVal == haltVal && steps >= 0
                        then (Just semVal, Just steps, tree)
                        else (Nothing, Nothing, tree)
            Nothing ->
                let tree = KIota.skToIota (KComb.lowerToSK (KComb.compileOpt (eraseTTermToLam tt)))
                 in (Nothing, Nothing, tree)
        leaves = iotaTermLeaves iotaTree
        bits = 2 * leaves - 1
     in case (tty, mEval) of
            (TNat, Nothing) ->
                Left ("internal invariant error: evalSysT disagreed with compiledHaltsNat for " ++ entryName)
            _ ->
                hSys `seq`
                    Right
                        SystemTReport
                            { strEntry = entryName
                            , strMode = modeTag
                            , strTTy = tty
                            , strTTerm = tt
                            , strTTermNodes = nodes
                            , strEvalNat = mEval
                            , strHaltsWitnessSteps = mSteps
                            , strIotaBits = bits
                            , strIotaLeaves = leaves
                            }

{- | Recognize and compile a closed, kernel-checked Dependent Core expression into
Gödel System T via "DHCore.Dep.Hilbert.SystemTCompile".

Tries Layer 1 ('recognizeClosedSystemT' -> @logical (EFix-free)@) first, then
Layer 2 ('recognizeClosedSystemTExt' -> @primrec (Nat TRec)@). Fails closed
outside the verified fragment.
-}
compileAndVerifyClosedSystemT ::
    String ->
    foreach (sig :: Sig) ->
    WfSig sig ->
    ClosedTerm sig ->
    Either String SystemTReport
compileAndVerifyClosedSystemT entryName sig ws (ClosedTerm (Is e) (Is ty) dh) =
    case recognizeClosedSystemT sig e ty ws dh of
        Just (MkRecognizedLogicalSysT dl frag) ->
            buildSystemTReport entryName "logical (EFix-free)" (compileSystemT sig e ty dl frag)
        Nothing -> case recognizeClosedSystemTExt sig e ty ws dh of
            Just extFrag ->
                buildSystemTReport entryName "primrec (Nat TRec)" (compileSystemTExt sig e ty dh extFrag)
            Nothing -> case checkLogicalSig sig of
                Nothing ->
                    Left
                        ( "signature failed strict positivity / LogicalWfSig check; outside Gödel System T: "
                            ++ entryName
                        )
                Just _ ->
                    Left
                        ( "entry is outside the verified Gödel System T fragment (neither Layer 1 logical EFix-free nor Layer 2 primrec Nat TRec): "
                            ++ entryName
                        )

-- | Convenience wrapper running 'compileAndVerifyClosedSystemT' on a 'Checked' result from 'checkClosed'.
compileAndVerifyChecked ::
    String ->
    foreach (sig :: Sig) (e :: Expr) ->
    Checked sig e ->
    Either String SystemTReport
compileAndVerifyChecked entryName sig e (Checked ws ty dh) =
    compileAndVerifyClosedSystemT entryName sig ws (ClosedTerm (Is e) (Is ty) dh)

{- Note [Topological signature canonicalization for System T]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"DHCoreHost.OHS" places module-local datatype declarations before imported
external declarations (for example, @DepTag.Tag@ at index 1 references
@GHC.Internal.Types.Bool@ at index 2). "DHCore.Dep.Logical.Positivity"
requires telescopic declaration order: every non-self reference from
declaration @d@ must point to an earlier declaration @d' < d@.

'topoSortSigAndEntries' computes a dependency-first permutation via
'stronglyConnComp' and remaps every declaration, type, and expression through
"DHCoreHost.Traverse". 'compileAndVerifySystemTEntry' then replays the entire
remapped signature and entry list from scratch through the verified kernel
('wfSig', 'extendCheckedIn', 'extendTransparentIn', 'closeCheckedDefs',
'recognizeClosedSystemT', 'recognizeClosedSystemTExt'). The permutation is
therefore untrusted: mutual cycles still contain a forward reference and fail
closed inside 'checkLogicalSig'.
-}

topoSortSigAndEntries :: Sig -> [CheckedEntry] -> Either String (Sig, [CheckedEntry])
topoSortSigAndEntries sig entries = do
    let indexed = zip [0 :: Int ..] sig
        nodes =
            [ (oldIdx, oldIdx, IntSet.toList (IntSet.delete oldIdx (declRefs d)))
            | (oldIdx, d) <- indexed
            ]
        orderedOld = concatMap flattenSCC (stronglyConnComp nodes)
        oldToNew = IntMap.fromList (zip orderedOld [0 :: Int ..])
        declMap = IntMap.fromList indexed
    sig' <- mapM (\oldIdx -> remapDecl oldToNew (declMap IntMap.! oldIdx)) orderedOld
    entries' <- mapM (remapEntry oldToNew) entries
    Right (sig', entries')
  where
    remapEntry dm ce = do
        ty' <- remapTy dm (ceType ce)
        body' <- traverse (remapExpr dm) (ceBody ce)
        Right ce{ceType = ty', ceBody = body'}

{- | Replay an assumption-free 'CheckedEnv' up to @targetName@, close its typing
derivation into @HasType sig [] closedE closedTy@, and compile it through the
verified Gödel System T compiler ('compileAndVerifyClosedSystemT').
See Note [Topological signature canonicalization for System T].
-}
compileAndVerifySystemTEntry :: CheckedEnv -> String -> Either String SystemTReport
compileAndVerifySystemTEntry env targetName = do
    (sig', entries') <- topoSortSigAndEntries (checkedEnvSig env) (checkedEnvEntries env)
    replaySystemTSig entries' targetName sig'

replaySystemTSig ::
    [CheckedEntry] ->
    String ->
    foreach (sig :: Sig) ->
    Either String SystemTReport
replaySystemTSig entries targetName sig = case wfSig sig of
    Just ws
        | wfSigSize ws > 0 ->
            let cr = checkedRolesOf sig ws
                initScope = SysTReplayScope (Is Zero) IC.Empty EmptyCtx DefsEmpty
             in walkSystemTReplay targetName sig ws cr initScope entries
    _ -> Left "kernel rejected signature during --cert=system-t replay"

walkSystemTReplay ::
    String ->
    foreach (sig :: Sig) ->
    WfSig sig ->
    CheckRoles sig ->
    SysTReplayScope sig ->
    [CheckedEntry] ->
    Either String SystemTReport
walkSystemTReplay targetName _ _ _ _ [] =
    Left ("entry not found in verified bindings: " ++ targetName)
walkSystemTReplay targetName sig ws cr scope (ce : rest) = case ceStatus ce of
    OhsSkipped -> walkSystemTReplay targetName sig ws cr scope rest
    OhsAssumed ->
        Left ("--cert=system-t requires an assumption-free .ohs environment, but entry is assumed: " ++ ceName ce)
    OhsVerified -> case ceBody ce of
        Nothing -> Left ("verified binding missing body: " ++ ceName ce)
        Just body -> case scope of
            SysTReplayScope (Is n) g wg defs -> case (I.elaborateTy n n (ceType ce), I.elaborateE n n body) of
                (Just (I.ImageTy (Is t) Refl), Just (I.ImageE (Is term) Refl)) ->
                    case extendCheckedIn sig cr g wg t term of
                        Just (CheckedExt wg' rt de)
                            | runtimeTypeSize rt > 0 && derivSize de > 0 ->
                                if ceName ce == targetName
                                    then finishSystemTReplay targetName sig ws g defs (I.forgetE term) (I.forgetTy t) de
                                    else
                                        let defs' = DefChecked (Is (I.forgetTy t)) (Is (I.forgetE term)) rt de defs
                                            scope' = SysTReplayScope (Is (Succ n)) (IC.Extend (IC.TermVar t) g) wg' defs'
                                         in walkSystemTReplay targetName sig ws cr scope' rest
                        _ -> Left ("--cert=system-t kernel check failed on binding: " ++ ceName ce)
                _ -> Left ("--cert=system-t scope check failed on binding: " ++ ceName ce)
    OhsTransparent -> case ceBody ce of
        Nothing -> Left ("transparent binding missing body: " ++ ceName ce)
        Just body -> case scope of
            SysTReplayScope (Is n) g wg defs -> case (I.elaborateTy n n (ceType ce), I.elaborateE n n body) of
                (Just (I.ImageTy (Is t) Refl), Just (I.ImageE (Is term) Refl)) ->
                    case extendTransparentIn sig cr g wg t term of
                        Just (TransparentExt (Is g2) eqCtx wg2 rt de) ->
                            if runtimeTypeSize rt > 0 && derivSize de > 0
                                then
                                    if ceName ce == targetName
                                        then finishSystemTReplay targetName sig ws g defs (I.forgetE term) (I.forgetTy t) de
                                        else case eqCtx of
                                            Refl ->
                                                let defs' = DefTransparent (Is (I.forgetTy t)) (Is (I.forgetE term)) rt de defs
                                                    scope' = SysTReplayScope (Is (Succ (Succ n))) g2 wg2 defs'
                                                 in walkSystemTReplay targetName sig ws cr scope' rest
                                else Left ("--cert=system-t kernel check failed on transparent binding: " ++ ceName ce)
                        Nothing -> Left ("--cert=system-t kernel check failed on transparent binding: " ++ ceName ce)
                _ -> Left ("--cert=system-t scope check failed on transparent binding: " ++ ceName ce)

finishSystemTReplay ::
    forall (n :: Nat).
    String ->
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (g :: IC.Context n) ->
    CheckedDefs Complete sig (IC.forgetContext g) ->
    foreach (body :: Expr) (ty :: Ty) ->
    HasType sig (IC.forgetContext g) body ty ->
    Either String SystemTReport
finishSystemTReplay targetName sig ws g defs body ty de =
    compileAndVerifyClosedSystemT targetName sig ws (closeCheckedDefs sig (IC.forgetContext g) defs body ty de)

-- | Format a verified 'SystemTReport' for @dhcore-comb --cert=system-t@.
formatSystemTReport :: SystemTReport -> String
formatSystemTReport rep =
    let (evalLine, iotaTag) = case (strEvalNat rep, strHaltsWitnessSteps rep) of
            (Just v, Just st) ->
                ( show v ++ " (evalSysT == sysTNormalizes HaltsNat in " ++ show st ++ " TWhnf steps)"
                , "embedSystemTtoIota"
                )
            _ ->
                ( "function (typed SN via HasSysT)"
                , "eraseTTermToLam -> skToIota"
                )
     in unlines
            [ "cert-mode: system-t (Gödel System T: S, K, Z, Succ, Rec; no Y; verified by DHCore.Dep.Hilbert.SystemTCompile)"
            , "entry:     " ++ strEntry rep
            , "mode:      " ++ strMode rep
            , "tty:       " ++ show (strTTy rep)
            , "tterm:     " ++ show (strTTermNodes rep) ++ " nodes"
            , "evalSysT:  " ++ evalLine
            , "iota:      " ++ show (strIotaBits rep) ++ " bits (" ++ show (strIotaLeaves rep) ++ " leaves, " ++ iotaTag ++ ")"
            ]

-- | Format and kernel-verify propositional Hilbert / Condensed Detachment certificates alongside .ohs tier classification.
formatHilbertCertReport :: String -> BLCTerm -> String
formatHilbertCertReport entryName term =
    let tier = classifyBLCTier term
        bciOk = checkHilbertCert TierBCI certIdentityBCI
        skOk = checkHilbertCert TierSK certIdentitySK
        bbOk = checkHilbertCert TierBCI certComposeBB_BCI
        idBits = bitsToString (encodeCertBits certIdentityBCI)
        skBits = bitsToString (encodeCertBits certIdentitySK)
        bbBits = bitsToString (encodeCertBits certComposeBB_BCI)
     in unlines
            [ "cert-mode: hilbert (propositional Hilbert / Condensed Detachment certificate, verified by DHCore.Dep.Hilbert.Cert)"
            , "scope:     propositional Hilbert/CD certificates only; Dependent Core proof certificates use --cert=lf (flat DAG LF)"
            , "entry:     " ++ entryName ++ " (classified tier: " ++ show tier ++ ")"
            , "cert-id-BCI:  " ++ show bciOk ++ " (" ++ show (length idBits) ++ " bits: " ++ idBits ++ ")"
            , "cert-id-SK:   " ++ show skOk ++ " (" ++ show (length skBits) ++ " bits: " ++ skBits ++ ")"
            , "cert-BB-BCI:  " ++ show bbOk ++ " (" ++ show (length bbBits) ++ " bits: " ++ bbBits ++ ")"
            ]

-- | Format and kernel-verify compact Edinburgh LF / lambda-Pi-modulo certificates alongside .ohs BLC witness.
formatLFCertReport :: String -> BLCTerm -> String
formatLFCertReport entryName term =
    let idOk = checkLFObj sigHilbertLF [] lfProofIdObj lfProofIdTy
        betaOk = checkLFObj sigHilbertLF [] lfBetaCastObj lfBetaCastTy
        st = blcStats (optBLCTerm term)
     in unlines
            [ "cert-mode: lf (compact λΠ-modulo certificate, verified by DHCore.Dep.Hilbert.LF)"
            , "scope:     verifies propositional LF examples alongside .ohs BLC-opt size (for full Core DAG certificates use DHCoreHost.LFDagExport)"
            , "entry:     " ++ entryName ++ " (BLC-opt witness: " ++ show (bsBits st) ++ " bits)"
            , "lf-id:     checkLFObj sigHilbertLF [] lfProofIdObj lfProofIdTy = " ++ show idOk
            , "lf-beta:   checkLFObj sigHilbertLF [] lfBetaCastObj lfBetaCastTy = " ++ show betaOk
            ]

-- | Stratified mix-and-match per-binding certificate report (@--cert=auto@).
formatAutoCertReport :: CheckedEnv -> String -> BLCTerm -> String
formatAutoCertReport env entryName = formatAutoModeReport CertAuto env entryName Nothing

{- | Stratified certificate report supporting orthogonal @--cert=auto-tier@
(strongest substructural resource discipline), @--cert=auto-size@ (smallest
encoded bitstream), and @--cert=auto@ (both axes).
-}
formatAutoModeReport :: CertMode -> CheckedEnv -> String -> Maybe Int -> BLCTerm -> String
formatAutoModeReport mode env entryName mIotaBits entryTerm =
    let sig = checkedEnvSig env
        optEntry = optBLCTerm entryTerm
        entryTier = classifyBLCTier optEntry
        rawBits = bsBits (blcStats entryTerm)
        optBits = bsBits (blcStats optEntry)
        tryTierLabel m label = case lowerToOnePointBits m optEntry of
            Right (bits, n) -> Just (label, n, bits)
            Left _ -> Nothing
        zetaRes = tryTierLabel CertZeta "zeta / BCI"
        kappaRes = tryTierLabel CertKappa "kappa / BCK"
        rhoRes = tryTierLabel CertRho "rho / Rosser BCIW"
        preview bits n = take 48 bits ++ (if n > 48 then "..." else "")
        selectedTier = case entryTier of
            CTierBCI -> case zetaRes of
                Just (lbl, n, bits) -> lbl ++ " (" ++ show n ++ " bits, linear = 1: " ++ preview bits n ++ ")"
                Nothing -> "blc-opt (" ++ show optBits ++ " bits)"
            CTierBCK -> case kappaRes of
                Just (lbl, n, bits) -> lbl ++ " (" ++ show n ++ " bits, affine <= 1: " ++ preview bits n ++ ")"
                Nothing -> "blc-opt (" ++ show optBits ++ " bits)"
            CTierBCIW -> case rhoRes of
                Just (lbl, n, bits) -> lbl ++ " (" ++ show n ++ " bits, relevant >= 1: " ++ preview bits n ++ ")"
                Nothing -> "blc-opt (" ++ show optBits ++ " bits)"
            CTierSystemT -> "system-t / blc-opt (" ++ show optBits ++ " bits)"
            CTierSK -> "blc-opt (" ++ show optBits ++ " bits; default fallback: iota / BCIWK)"
        sizeCandidates :: [(String, Int)]
        sizeCandidates =
            [ ("blc-opt", optBits)
            , ("blc-raw", rawBits)
            ]
                ++ maybe [] (\n -> [("iota", n)]) mIotaBits
                ++ maybe [] (\(_, n, _) -> [("zeta", n)]) zetaRes
                ++ maybe [] (\(_, n, _) -> [("kappa", n)]) kappaRes
                ++ maybe [] (\(_, n, _) -> [("rho", n)]) rhoRes
        (bestName, bestBits) = minimumBy (comparing snd) sizeCandidates
        selectedSize = bestName ++ " (" ++ show bestBits ++ " bits)"
        sizeTableLine (lbl, n) = "  " ++ lbl ++ ": " ++ show n ++ " bits (" ++ show ((n + 7) `div` 8) ++ " bytes)"
        bindingLine ce = case (ceStatus ce, ceBody ce) of
            (st, Just body)
                | st == OhsVerified || st == OhsTransparent ->
                    let rt = eraseTerm body
                     in case rtermToBLCOpt sig rt of
                            Right bt ->
                                let tr = classifyBLCTier bt
                                    bLen = bsBits (blcStats bt)
                                 in "  " ++ ceName ce ++ ": tier=" ++ show tr ++ ", blc-opt=" ++ show bLen ++ "b"
                            Left _ ->
                                "  " ++ ceName ce ++ ": tier=HostOnly (primitives/literals)"
            _ -> "  " ++ ceName ce ++ ": skipped (" ++ show (ceStatus ce) ++ ")"
        _ = basisCombTree BC_Zeta_B
        headerLines = case mode of
            CertAutoTier ->
                [ "cert-mode: auto-tier (strongest substructural resource discipline; default target remains iota)"
                , "entry:     " ++ entryName
                , "tier:      " ++ show entryTier
                , "selected:  " ++ selectedTier
                ]
            CertAutoSize ->
                [ "cert-mode: auto-size (smallest encoded bitstream; default target remains iota)"
                , "entry:     " ++ entryName
                , "tier:      " ++ show entryTier
                , "selected:  " ++ selectedSize
                ]
            _ ->
                [ "cert-mode: auto (stratified mix-and-match lowering; default target remains iota)"
                , "entry:     " ++ entryName
                , "tier:      " ++ show entryTier
                , "selected-tier: " ++ selectedTier
                , "selected-size: " ++ selectedSize
                ]
     in unlines
            ( headerLines
                ++ [ "blc-raw:   " ++ show rawBits ++ " bits"
                   , "blc-opt:   " ++ show optBits ++ " bits"
                   , "sizes:"
                   ]
                ++ map sizeTableLine sizeCandidates
                ++ ["bindings:"]
                ++ map bindingLine (checkedEnvEntries env)
            )

-- ---------------------------------------------------------------------------
-- Identity-framed self-evaluating binary bitstreams (.iota, .rho, .kappa, .zeta, .blc)
-- ---------------------------------------------------------------------------

{- Note [Identity-framed self-evaluating binary format]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each packed binary bitstream (@--format bin@) stores the MSB-first packed bits
of @I_basis payload@, with no ASCII magic header and no explicit length field
(zero-padded to the next byte boundary):

  * @.iota@  ('CertIota'):           @0@ + @011@             = @"0011"@           (4 bits, @(ι ι) payload@)
  * @.kappa@ ('CertKappa'):          @0@ + @0010111@         = @"00010111"@       (8 bits, @((κ (κ κ)) κ) payload@)
  * @.rho@   ('CertRho'):            @0@ + @01010011011@     = @"001010011011"@   (12 bits, @(ρ (ρ ((ρ ρ) (ρ ρ)))) payload@)
  * @.zeta@  ('CertZeta'):           @0@ + @0100100110111@   = @"00100100110111"@ (14 bits, @(ζ ((ζ ((ζ ζ) (ζ ζ))) ζ)) payload@)
  * @.blc@   ('CertBLC'/'CertBLCOpt'): @01@ + @0010@         = @"010010"@         (6 bits, @(λx. x) payload@)

All five prefixes are pairwise prefix-free, self-delimiting (every valid
combinator tree or BLC term terminates at an exact bit boundary), and valid
executable terms in their own calculus (@I_basis e ->* e@, preserving WHNF).
-}

idPrefixIota, idPrefixKappa, idPrefixRho, idPrefixZeta, idPrefixBLC :: String
idPrefixIota = "0011"
idPrefixKappa = "00010111"
idPrefixRho = "001010011011"
idPrefixZeta = "00100100110111"
idPrefixBLC = "010010"

-- | Return the self-evaluating identity-application prefix bits for a bitstream 'CertMode'.
certModeIdentityPrefix :: CertMode -> Maybe String
certModeIdentityPrefix = \case
    CertIota -> Just idPrefixIota
    CertKappa -> Just idPrefixKappa
    CertRho -> Just idPrefixRho
    CertZeta -> Just idPrefixZeta
    CertBLC -> Just idPrefixBLC
    CertBLCOpt -> Just idPrefixBLC
    CertSystemT -> Nothing
    CertHilbert -> Nothing
    CertLF -> Nothing
    CertAuto -> Nothing
    CertAutoTier -> Nothing
    CertAutoSize -> Nothing

-- | Scan one complete prefix binary combinator tree (@0@ = app, @1@ = leaf).
scanPrefixTreeBits :: String -> Either String (String, String)
scanPrefixTreeBits = go (1 :: Int) []
  where
    go 0 acc rest = Right (reverse acc, rest)
    go _ _ [] = Left "truncated binary combinator tree"
    go !need acc ('0' : rest) = go (need + 1) ('0' : acc) rest
    go !need acc ('1' : rest) = go (need - 1) ('1' : acc) rest
    go _ _ (c : _) = Left ("invalid bit character in combinator tree: " ++ show c)

-- | Scan one complete Tromp BLC term (@00@ = lam, @01@ = app, @1+0@ = var).
scanBLCBits :: String -> Either String (String, String)
scanBLCBits = go (1 :: Int) []
  where
    go 0 acc rest = Right (reverse acc, rest)
    go _ _ [] = Left "truncated BLC bit stream"
    go !need acc ('0' : '0' : rest) = go need ('0' : '0' : acc) rest
    go !need acc ('0' : '1' : rest) = go (need + 1) ('1' : '0' : acc) rest
    go _ _ ('0' : []) = Left "truncated BLC constructor tag"
    go !need acc ('1' : rest) = scanVar (need - 1) ('1' : acc) rest
    go _ _ (c : _) = Left ("invalid bit character in BLC bit stream: " ++ show c)

    scanVar !need acc ('1' : rest) = scanVar need ('1' : acc) rest
    scanVar !need acc ('0' : rest) = go need ('0' : acc) rest
    scanVar _ _ [] = Left "unterminated unary de Bruijn index in BLC bit stream"
    scanVar _ _ (c : _) = Left ("invalid bit character in BLC de Bruijn index: " ++ show c)

-- | Pack a complete ASCII @'0'@/@'1'@ bitstream as an identity-framed MSB-first binary file.
packBitstream :: CertMode -> String -> Either String BS.ByteString
packBitstream mode bits = do
    prefix <- case certModeIdentityPrefix mode of
        Just p -> Right p
        Nothing -> Left ("--format bin is not supported for --cert=" ++ certModeName mode)
    (parsed, trailing) <- case mode of
        CertBLC -> scanBLCBits bits
        CertBLCOpt -> scanBLCBits bits
        _ -> scanPrefixTreeBits bits
    if not (null trailing)
        then Left ("trailing bits after complete term: " ++ take 16 trailing)
        else Right (BS.pack (packMSB (prefix ++ parsed)))
  where
    packMSB :: String -> [Word8]
    packMSB = go 7 0 []
      where
        go !pos !acc accBytes [] =
            reverse (if pos == 7 then accBytes else acc : accBytes)
        go !pos !acc accBytes (c : rest) =
            let acc' = if c == '1' then setBit acc pos else acc
             in if pos == 0
                    then go 7 0 (acc' : accBytes) rest
                    else go (pos - 1) acc' accBytes rest

-- | Unpack an identity-framed MSB-first binary bitstream, validating prefix, complete term, and zero padding.
unpackBitstream :: BS.ByteString -> Either String (CertMode, String)
unpackBitstream bs
    | BS.null bs = Left "empty packed bitstream"
    | otherwise = do
        let allBits = unpackAllBits bs
        (mode, afterPrefix) <- matchPrefix allBits
        (payload, pad) <- case mode of
            CertBLC -> scanBLCBits afterPrefix
            _ -> scanPrefixTreeBits afterPrefix
        if length pad >= 8
            then Left "packed bitstream has unexpected trailing bytes"
            else
                if any (/= '0') pad
                    then Left "packed bitstream has non-zero trailing padding bits"
                    else Right (mode, payload)
  where
    matchPrefix bits
        | Just rest <- stripPrefix idPrefixIota bits = Right (CertIota, rest)
        | Just rest <- stripPrefix idPrefixKappa bits = Right (CertKappa, rest)
        | Just rest <- stripPrefix idPrefixRho bits = Right (CertRho, rest)
        | Just rest <- stripPrefix idPrefixZeta bits = Right (CertZeta, rest)
        | Just rest <- stripPrefix idPrefixBLC bits = Right (CertBLC, rest)
        | otherwise = Left ("unrecognized identity-framed bitstream prefix: " ++ take 16 bits)

    unpackAllBits :: BS.ByteString -> String
    unpackAllBits payload = go 0
      where
        total = BS.length payload * 8
        go !i
            | i >= total = []
            | otherwise =
                let byte = BS.index payload (i `shiftR` 3)
                    ch = if testBit byte (7 - (i .&. 7)) then '1' else '0'
                 in ch : go (i + 1)

-- ---------------------------------------------------------------------------
-- Proof-carrying contextual superoptimization bridge (DHCore.Dep.Superopt)
-- ---------------------------------------------------------------------------

-- | Exact Tromp BLC bit length of a host 'BLCTerm'.
blcSizeBits :: BLCTerm -> Int
blcSizeBits (BLVar n) = n + 2
blcSizeBits (BLLam b) = 2 + blcSizeBits b
blcSizeBits (BLApp f a) = 2 + blcSizeBits f + blcSizeBits a

shiftHostVar :: Int -> Int -> Int
shiftHostVar c v = if v >= c then v + 1 else v

shiftHost :: Int -> BLCTerm -> BLCTerm
shiftHost c (BLVar v) = BLVar (shiftHostVar c v)
shiftHost c (BLLam b) = BLLam (shiftHost (c + 1) b)
shiftHost c (BLApp f a) = BLApp (shiftHost c f) (shiftHost c a)

shiftHostN :: Int -> BLCTerm -> BLCTerm
shiftHostN !n t
    | n <= 0 = t
    | otherwise = shiftHostN (n - 1) (shiftHost 0 t)

-- | Unshift a subterm found at relative depth @d@ back to depth @0@, if no variable in @[0..d-1]@ is free.
unshiftHost :: Int -> BLCTerm -> Maybe BLCTerm
unshiftHost 0 t = Just t
unshiftHost d t = go 0 t
  where
    go !bound (BLVar v)
        | v < bound = Just (BLVar v)
        | v >= bound + d = Just (BLVar (v - d))
        | otherwise = Nothing
    go !bound (BLLam b) = BLLam <$> go (bound + 1) b
    go !bound (BLApp f a) = BLApp <$> go bound f <*> go bound a

-- | Host mirror of kernel 'KSup.abstractSub' (untrusted, used solely to simulate candidate hoists).
abstractHost :: Int -> BLCTerm -> BLCTerm -> BLCTerm
abstractHost !d sub t
    | t == shiftHostN d sub = BLVar d
    | otherwise = case t of
        BLVar v -> BLVar (shiftHostVar d v)
        BLLam b -> BLLam (abstractHost (d + 1) sub b)
        BLApp f a -> BLApp (abstractHost d sub f) (abstractHost d sub a)

-- | Host mirror of kernel 'KSup.hoistOne' (untrusted simulation).
hoistOneHost :: BLCTerm -> BLCTerm -> BLCTerm
hoistOneHost sub t =
    let cand = BLApp (BLLam (abstractHost 0 sub t)) sub
     in if blcSizeBits cand < blcSizeBits t then cand else t

-- | Count total hoisted subterms in a 'KSup.HoistPlan'.
hoistPlanCount :: KSup.HoistPlan -> Int
hoistPlanCount = \case
    KSup.HPHere cs -> length cs
    KSup.HPLam cs p -> length cs + hoistPlanCount p
    KSup.HPApp cs pf pa -> length cs + hoistPlanCount pf + hoistPlanCount pa

{- | Fast untrusted bottom-up @O(N log N)@ CSE miner that searches both
closed and locally-scoped repeated subterms and emits a 'KSup.HoistPlan'.

The returned plan is completely untrusted: the kernel verifies every hoist
via 'KSup.verifySuperoptBLCWithPlan' ('BetaStepsTo', 'PureLam',
'LE blcBitLen', and 'blcRoundTrip').
-}
mineHoistPlan :: BLCTerm -> KSup.HoistPlan
mineHoistPlan = snd . mineAt 0
  where
    mineAt :: Int -> BLCTerm -> (BLCTerm, KSup.HoistPlan)
    mineAt !recDepth t
        | recDepth >= 8 || blcSizeBits t < 80 =
            let (t', cs) = mineLocal (if recDepth == 0 then 48 else 8) t
             in (t', KSup.HPHere (map toKernelLTerm cs))
        | otherwise = case t of
            BLVar _ -> (t, KSup.HPHere [])
            BLLam b ->
                let (b', pb) = mineAt (recDepth + 1) b
                    t1 = BLLam b'
                    (t2, cs) = mineLocal (if recDepth == 0 then 48 else 10) t1
                 in (t2, KSup.HPLam (map toKernelLTerm cs) pb)
            BLApp f a ->
                let (f', pf) = mineAt (recDepth + 1) f
                    (a', pa) = mineAt (recDepth + 1) a
                    t1 = BLApp f' a'
                    (t2, cs) = mineLocal (if recDepth == 0 then 48 else 10) t1
                 in (t2, KSup.HPApp (map toKernelLTerm cs) pf pa)

    mineLocal :: Int -> BLCTerm -> (BLCTerm, [BLCTerm])
    mineLocal maxRounds start = go maxRounds start []
      where
        go !remRounds cur acc
            | remRounds <= 0 = (cur, reverse acc)
            | otherwise = case pickBestCandidate cur of
                Nothing -> (cur, reverse acc)
                Just (bestSub, cur') -> go (remRounds - 1) cur' (bestSub : acc)

    pickBestCandidate :: BLCTerm -> Maybe (BLCTerm, BLCTerm)
    pickBestCandidate cur =
        let curBits = blcSizeBits cur
            counts = collectSubs cur
            scored =
                [ (estGain, sub)
                | (sub, (cnt, bits, sumD)) <- Map.toList counts
                , cnt >= 2
                , let estGain = (cnt - 1) * bits - (4 + sumD + 2 * cnt)
                , estGain > 0
                ]
            topCands = map snd (take 10 (sortBy (comparing (Down . fst)) scored))
            evaluated =
                [ (curBits - blcSizeBits hoisted, sub, hoisted)
                | sub <- topCands
                , let hoisted = hoistOneHost sub cur
                , blcSizeBits hoisted < curBits
                ]
         in case evaluated of
                [] -> Nothing
                xs ->
                    let (_, bestSub, bestTerm) = minimumBy (comparing (\(gain, _, _) -> Down gain)) xs
                     in Just (bestSub, bestTerm)

    -- Single bottom-up pass collecting unshiftable subterms of >= 8 bits.
    collectSubs :: BLCTerm -> Map.Map BLCTerm (Int, Int, Int)
    collectSubs root = snd (walk 0 root Map.empty)
      where
        walk :: Int -> BLCTerm -> Map.Map BLCTerm (Int, Int, Int) -> (Int, Map.Map BLCTerm (Int, Int, Int))
        walk !d node !acc =
            let (bits, acc1) = case node of
                    BLVar v -> (v + 2, acc)
                    BLLam b ->
                        let (bb, a1) = walk (d + 1) b acc
                         in (2 + bb, a1)
                    BLApp f a ->
                        let (bf, a1) = walk d f acc
                            (ba, a2) = walk d a a1
                         in (2 + bf + ba, a2)
                acc2 =
                    if bits >= 8 && d >= 0 && node /= root
                        then case unshiftHost d node of
                            Nothing -> acc1
                            Just sub0 ->
                                Map.insertWith
                                    (\(c1, b1, sd1) (c2, _, sd2) -> (c1 + c2, b1, sd1 + sd2))
                                    sub0
                                    (1, bits, d)
                                    acc1
                        else acc1
             in (bits, acc2)

-- | Run kernel-verified BLC superoptimization ('KSup.verifySuperoptBLCWithPlan') on a host 'RTerm' via 'mineHoistPlan'.
superoptHostRTerm :: Sig -> RTerm -> Either String (BLCTerm, Int)
superoptHostRTerm sig rt
    | hasUnsupportedLit rt = Left "BLC superopt requires the literal-free pure RTerm fragment (found RLit/RCaseLit/RIntAdd/TagPrim)"
    | otherwise =
        let lowered = KLam.rtermToLam sig rt
            np = KBLCProof.rtermToLamNoProbe sig rt
            n4 = Succ (Succ (Succ (Succ Zero)))
            baseK = KBLC.hoistDup (KBLC.optLamIter n4 (KBLC.elimYLam lowered))
         in case fromKernelLTerm baseK of
                Left err -> Left err
                Right baseHost ->
                    let plan = mineHoistPlan baseHost
                     in case KSup.verifySuperoptBLCWithPlan plan lowered np of
                            KSup.MkVerifiedSuperoptBLC (Is optK) _ _ _ Refl -> do
                                optHost <- fromKernelLTerm optK
                                pure (optHost, hoistPlanCount plan)

-- | End-to-end result of kernel-verified contextual superoptimization on a 'CheckedEnv' entry.
data SuperoptEntryResult = SuperoptEntryResult
    { serOptExpr :: !Expr
    , serOptDerivSize :: !Int
    , serLoweredLam :: !KLam.LTerm
    , serBaseBLCBits :: !Int
    , serCoreLowerBLCBits :: !Int
    , serSuperoptLam :: !KLam.LTerm
    , serSuperoptBLC :: !BLCTerm
    , serSuperoptBLCBits :: !Int
    , serHoistCount :: !Int
    }

type SuperoptScope :: Sig -> Type
data SuperoptScope sig where
    SuperoptScope ::
        forall (sig :: Sig) (n :: Nat).
        Is n ->
        foreach (g :: IC.Context n) ->
        WfCtx sig (IC.forgetContext g) ->
        CheckedDefs Complete sig (IC.forgetContext g) ->
        SuperoptScope sig

{- | Replay an assumption-free 'CheckedEnv' up to @targetName@, run kernel
Core-to-Core superoptimization ('KSup.superoptClosedCore'), type-directed
lowering ('KSup.superLowerVerified'), untrusted CSE mining ('mineHoistPlan'),
and kernel verification ('KSup.verifySuperoptBLCWithPlan').
-}
superoptCheckedEntry :: CheckedEnv -> String -> Either String SuperoptEntryResult
superoptCheckedEntry env targetName =
    superoptCheckedSig (checkedEnvEntries env) targetName (checkedEnvSig env)

superoptCheckedSig ::
    [CheckedEntry] ->
    String ->
    foreach (sig :: Sig) ->
    Either String SuperoptEntryResult
superoptCheckedSig entries targetName sig = case wfSig sig of
    Just ws
        | wfSigSize ws > 0 ->
            let cr = checkedRolesOf sig ws
                initScope = SuperoptScope (Is Zero) IC.Empty EmptyCtx DefsEmpty
             in walkSuperopt targetName sig ws cr initScope entries
    _ -> Left "kernel rejected signature during --superopt replay"

walkSuperopt ::
    String ->
    foreach (sig :: Sig) ->
    WfSig sig ->
    CheckRoles sig ->
    SuperoptScope sig ->
    [CheckedEntry] ->
    Either String SuperoptEntryResult
walkSuperopt targetName _ _ _ _ [] = Left ("entry not found in verified bindings: " ++ targetName)
walkSuperopt targetName sig ws cr scope (ce : rest) = case ceStatus ce of
    OhsSkipped -> walkSuperopt targetName sig ws cr scope rest
    OhsAssumed ->
        Left ("--superopt requires an assumption-free .ohs environment, but entry is assumed: " ++ ceName ce)
    OhsVerified -> case ceBody ce of
        Nothing -> Left ("verified binding missing body: " ++ ceName ce)
        Just body -> case scope of
            SuperoptScope (Is n) g wg defs -> case (I.elaborateTy n n (ceType ce), I.elaborateE n n body) of
                (Just (I.ImageTy (Is t) Refl), Just (I.ImageE (Is term) Refl)) ->
                    case extendCheckedIn sig cr g wg t term of
                        Just (CheckedExt wg' rt de)
                            | runtimeTypeSize rt > 0 && derivSize de > 0 ->
                                if ceName ce == targetName
                                    then finishSuperopt sig ws g defs (I.forgetE term) (I.forgetTy t) de
                                    else
                                        let defs' = DefChecked (Is (I.forgetTy t)) (Is (I.forgetE term)) rt de defs
                                            scope' = SuperoptScope (Is (Succ n)) (IC.Extend (IC.TermVar t) g) wg' defs'
                                         in walkSuperopt targetName sig ws cr scope' rest
                        _ -> Left ("--superopt kernel check failed on binding: " ++ ceName ce)
                _ -> Left ("--superopt scope check failed on binding: " ++ ceName ce)
    OhsTransparent -> case ceBody ce of
        Nothing -> Left ("transparent binding missing body: " ++ ceName ce)
        Just body -> case scope of
            SuperoptScope (Is n) g wg defs -> case (I.elaborateTy n n (ceType ce), I.elaborateE n n body) of
                (Just (I.ImageTy (Is t) Refl), Just (I.ImageE (Is term) Refl)) ->
                    case extendTransparentIn sig cr g wg t term of
                        Just (TransparentExt (Is g2) eqCtx wg2 rt de) ->
                            if runtimeTypeSize rt > 0 && derivSize de > 0
                                then
                                    if ceName ce == targetName
                                        then finishSuperopt sig ws g defs (I.forgetE term) (I.forgetTy t) de
                                        else case eqCtx of
                                            Refl ->
                                                let defs' = DefTransparent (Is (I.forgetTy t)) (Is (I.forgetE term)) rt de defs
                                                    scope' = SuperoptScope (Is (Succ (Succ n))) g2 wg2 defs'
                                                 in walkSuperopt targetName sig ws cr scope' rest
                                else Left ("--superopt kernel check failed on transparent binding: " ++ ceName ce)
                        Nothing -> Left ("--superopt kernel check failed on transparent binding: " ++ ceName ce)
                _ -> Left ("--superopt scope check failed on transparent binding: " ++ ceName ce)

finishSuperopt ::
    forall (n :: Nat).
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (g :: IC.Context n) ->
    CheckedDefs Complete sig (IC.forgetContext g) ->
    foreach (body :: Expr) (ty :: Ty) ->
    HasType sig (IC.forgetContext g) body ty ->
    Either String SuperoptEntryResult
finishSuperopt sig ws g defs body ty de =
    case closeCheckedDefs sig (IC.forgetContext g) defs body ty de of
        ClosedTerm (Is closedE) _ closedDe ->
            let n4 = Succ (Succ (Succ (Succ Zero)))
                origBaseK = KBLC.hoistDup (KBLC.optLamIter n4 (KBLC.elimYLam (KLam.rtermToLam sig (eraseTerm closedE))))
                origBaseBits = natToInt (KBLC.blcBitLen origBaseK)
             in case KSup.superoptClosedCore sig ws Zero closedE closedDe of
                    KSup.MkSuperoptCore optE optDe ->
                        let !optSz = derivSize optDe
                         in case KSup.superLowerVerified sig [] Zero optE optDe of
                                KSup.MkLoweredTerm (Is lowered) np ->
                                    let midBaseK = KBLC.hoistDup (KBLC.optLamIter n4 (KBLC.elimYLam lowered))
                                        midBaseBits = natToInt (KBLC.blcBitLen midBaseK)
                                     in case fromKernelLTerm midBaseK of
                                            Left err -> Left err
                                            Right midHost ->
                                                let plan = mineHoistPlan midHost
                                                 in case KSup.verifySuperoptBLCWithPlan plan lowered np of
                                                        KSup.MkVerifiedSuperoptBLC (Is optLam) _ _ _ Refl -> do
                                                            optBLC <- fromKernelLTerm optLam
                                                            let optBits = natToInt (KBLC.blcBitLen optLam)
                                                            pure
                                                                SuperoptEntryResult
                                                                    { serOptExpr = optE
                                                                    , serOptDerivSize = optSz
                                                                    , serLoweredLam = lowered
                                                                    , serBaseBLCBits = origBaseBits
                                                                    , serCoreLowerBLCBits = midBaseBits
                                                                    , serSuperoptLam = optLam
                                                                    , serSuperoptBLC = optBLC
                                                                    , serSuperoptBLCBits = optBits
                                                                    , serHoistCount = hoistPlanCount plan
                                                                    }
