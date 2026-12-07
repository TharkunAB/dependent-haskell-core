{-# LANGUAGE BangPatterns #-}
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
    classifyBLCTier,
    lowerToOnePointBits,
    formatSystemTCert,
    formatHilbertCertReport,
    formatLFCertReport,
    formatAutoCertReport,

    -- * Packed binary bitstreams (.iota, .rho, .kappa, .zeta, .blc)
    certModeMagic,
    packBitstream,
    unpackBitstream,
) where

import Control.Monad.ST (ST, runST)
import qualified DHCore.Dep.Comb.BLCSyntax as KBLC
import qualified DHCore.Dep.Comb.Lambda as KLam
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm)
import DHCore.Dep.Hilbert.BetaSyntax (
    BasisComb (..),
    Bit (..),
    CertTier (..),
    basisCombTree,
    compileBCIToZeta,
    compileBCIWToRho,
    compileBCKToKappa,
    encodeBetaBits,
 )
import DHCore.Dep.Hilbert.Cert (certComposeBB_BCI, certIdentityBCI, certIdentitySK)
import DHCore.Dep.Hilbert.CertSyntax (checkHilbertCert, encodeCertBits)
import DHCore.Dep.Hilbert.LF (lfBetaCastObj, lfBetaCastTy, lfProofIdObj, lfProofIdTy, sigHilbertLF)
import DHCore.Dep.Hilbert.LFSyntax (checkLFObj)
import DHCore.Dep.Hilbert.Syntax (HTerm (..), Tier (..))
import DHCore.Dep.Hilbert.SystemT (evalSysTAdd, evalSysTMul)
import DHCore.Dep.Sig (Decl (..), Sig)
import DHCore.Dep.Syntax (SlotTag (..))
import DHCoreHost.CheckedEnv (CheckedEntry (..), CheckedEnv, checkedEnvEntries, checkedEnvSig)
import DHCoreHost.OHS (OhsStatus (..))
import Data.Bits (setBit, shiftL, shiftR, testBit, (.&.), (.|.))
import qualified Data.ByteString as BS
import Data.Char (isSpace)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.STRef (STRef, newSTRef, readSTRef, writeSTRef)
import Data.Word (Word32, Word8)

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
    other ->
        Left
            ( "unsupported --cert: "
                ++ other
                ++ " (expected iota|blc|blc-opt|zeta|kappa|rho|system-t|hilbert|lf|auto; synonyms: bci, bck, rosser, bciw, ij, bciwk, sk)"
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
intToNat = go Zero
  where
    go acc n
        | n <= 0 = acc
        | otherwise = go (Succ acc) (n - 1)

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
    RAbsurd -> False

-- | Lower a literal-free 'RTerm' to unoptimized Tromp BLC via the verified kernel pipeline.
rtermToBLC :: Sig -> RTerm -> Either String BLCTerm
rtermToBLC sig rt
    | hasUnsupportedLit rt = Left "BLC requires the literal-free pure RTerm fragment (found RLit/RCaseLit/TagPrim)"
    | otherwise = fromKernelLTerm (KBLC.elimYLam (KLam.rtermToLam sig rt))

-- | Lower a literal-free 'RTerm' to optimized Tromp BLC (verified 'optLamIter' + 'hoistDup').
rtermToBLCOpt :: Sig -> RTerm -> Either String BLCTerm
rtermToBLCOpt sig rt
    | hasUnsupportedLit rt = Left "BLC-opt requires the literal-free pure RTerm fragment (found RLit/RCaseLit/TagPrim)"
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

-- | Count occurrences of free de Bruijn variable @c@ in a 'BLCTerm'.
countFreeBLC :: Int -> BLCTerm -> Int
countFreeBLC c = \case
    BLVar x -> if x == c then 1 else 0
    BLLam b -> countFreeBLC (c + 1) b
    BLApp f a -> countFreeBLC c f + countFreeBLC c a

-- | Detect whether a 'BLCTerm' contains Tromp's 25-bit 'yTrompBLC' fixpoint.
containsYTromp :: BLCTerm -> Bool
containsYTromp t
    | t == yTrompBLC = True
    | otherwise = case t of
        BLVar _ -> False
        BLLam b -> containsYTromp b
        BLApp f a -> containsYTromp f || containsYTromp a

{- | Classify a closed 'BLCTerm' into the strongest substructural certificate tier it inhabits.
Note that Tromp's @Y_Tromp = \f. (\x. x x) (\x. f (x x))@ uses @f@ once and each @x@ twice
(zero @K@ weakening), so it naturally classifies as relevant 'CTierBCIW' (Rosser @rho@).
-}
classifyBLCTier :: BLCTerm -> CertTier
classifyBLCTier = go
  where
    joinTier CTierBCI t = t
    joinTier t CTierBCI = t
    joinTier CTierBCK CTierBCK = CTierBCK
    joinTier CTierBCIW CTierBCIW = CTierBCIW
    joinTier _ _ = CTierSK

    go (BLVar _) = CTierBCI
    go (BLApp f a) = joinTier (go f) (go a)
    go (BLLam b) =
        let uses = countFreeBLC 0 b
            binderTier
                | uses == 1 = CTierBCI
                | uses == 0 = CTierBCK
                | otherwise = CTierBCIW
         in joinTier binderTier (go b)

-- | Bracket-abstract a closed 'BLCTerm' into an 'HTerm' in the requested substructural tier.
abstractToHTerm :: CertTier -> BLCTerm -> Either String HTerm
abstractToHTerm tier = go 0
  where
    go :: Int -> BLCTerm -> Either String HTerm
    go _ (BLVar x) = Right (HVar (intToNat x))
    go d (BLApp f a) = HApp <$> go d f <*> go d a
    go d (BLLam b) = do
        hb <- go (d + 1) b
        elimVar tier 0 hb

    freeIn :: Int -> HTerm -> Bool
    freeIn c = \case
        HVar x -> natToInt x == c
        HApp f a -> freeIn c f || freeIn c a
        _ -> False

    unshiftH :: Int -> HTerm -> HTerm
    unshiftH c = \case
        HVar x ->
            let xi = natToInt x
             in HVar (intToNat (if xi > c then xi - 1 else xi))
        HApp f a -> HApp (unshiftH c f) (unshiftH c a)
        comb -> comb

    elimVar :: CertTier -> Int -> HTerm -> Either String HTerm
    elimVar t c e
        | not (freeIn c e) = case t of
            CTierBCI -> Left "term weakens an unused binder; outside linear BCI / zeta (use --cert=kappa or --cert=iota)"
            CTierBCIW -> Left "term weakens an unused binder; outside relevant BCIW / Rosser rho (use --cert=kappa or --cert=iota)"
            _ -> Right (HApp HK (unshiftH c e))
        | otherwise = case e of
            HVar x | natToInt x == c -> Right HI
            HApp f a -> case (freeIn c f, freeIn c a) of
                (False, True) -> case a of
                    HVar x | natToInt x == c -> Right (unshiftH c f)
                    _ -> do
                        a' <- elimVar t c a
                        Right (HApp (HApp HB (unshiftH c f)) a')
                (True, False) -> do
                    f' <- elimVar t c f
                    Right (HApp (HApp HC f') (unshiftH c a))
                (True, True) -> case t of
                    CTierBCI -> Left "term duplicates a binder; outside linear BCI / zeta (use --cert=rho or --cert=iota)"
                    CTierBCK -> Left "term duplicates a binder; outside affine BCK / kappa (use --cert=rho or --cert=iota)"
                    CTierBCIW -> do
                        f' <- elimVar t c f
                        a' <- elimVar t c a
                        -- Exact relevant identity: (B (C B a') f') x y = (f' x) (a' y),
                        -- so W (B (C B a') f') x = (f' x) (a' x) with zero K weakening.
                        Right (HApp HW (HApp (HApp HB (HApp (HApp HC HB) a')) f'))
                    _ -> do
                        f' <- elimVar t c f
                        a' <- elimVar t c a
                        Right (HApp (HApp HS f') a')
                (False, False) -> Left "internal invariant error in elimVar"
            _ -> Left "internal invariant error in elimVar"

{- | Compile a closed 'BLCTerm' into one-point prefix bit-code for @zeta@ (@BCI@),
@kappa@ (@BCK@), or Rosser @rho@ (@BCIW@ / @{I, J}@).
Rejects 'yTrompBLC' only in strongly-normalizing @zeta@ and @kappa@; Rosser @rho@
is a full lambda-I basis and accepts @Y_Tromp@ directly whenever there is no @K@ weakening.
-}
lowerToOnePointBits :: CertMode -> BLCTerm -> Either String (String, Int)
lowerToOnePointBits mode term = case mode of
    CertZeta
        | containsYTromp term ->
            Left "term contains fixpoint Y_Tromp; outside strongly-normalizing zeta / BCI (use --cert=rho, --cert=blc-opt, or --cert=iota)"
        | otherwise -> do
            ht <- abstractToHTerm CTierBCI term
            let bt = compileBCIToZeta ht
                bits = bitsToString (encodeBetaBits bt)
            Right (bits, length bits)
    CertKappa
        | containsYTromp term ->
            Left "term contains fixpoint Y_Tromp; outside strongly-normalizing kappa / BCK (use --cert=rho, --cert=blc-opt, or --cert=iota)"
        | otherwise -> do
            ht <- abstractToHTerm CTierBCK term
            let bt = compileBCKToKappa ht
                bits = bitsToString (encodeBetaBits bt)
            Right (bits, length bits)
    CertRho -> do
        ht <- abstractToHTerm CTierBCIW term
        let bt = compileBCIWToRho ht
            bits = bitsToString (encodeBetaBits bt)
        Right (bits, length bits)
    _ -> Left ("lowerToOnePointBits called with non-one-point mode: " ++ certModeName mode)

-- | Format a strongly-normalizing Gödel System T classification and kernel-SN report for a closed 'BLCTerm'.
formatSystemTCert :: String -> BLCTerm -> String
formatSystemTCert entryName term =
    let tier = classifyBLCTier term
        st = blcStats term
        opt = optBLCTerm term
        stOpt = blcStats opt
        add23 = natToInt (evalSysTAdd (Succ (Succ Zero)) (Succ (Succ (Succ Zero))))
        mul34 = natToInt (evalSysTMul (Succ (Succ (Succ Zero))) (Succ (Succ (Succ (Succ Zero)))))
        snStatus =
            if containsYTromp term
                then "contains general recursion Y_Tromp (falls back to Rosser ρ / BLC-opt / default Barker ι)"
                else "fixpoint-free (classified in " ++ show tier ++ "; full LogicalHasType -> SystemT compiler planned)"
     in unlines
            [ "cert-mode: system-t (Gödel System T: S, K, Z, Succ, Rec; no Y)"
            , "scope:     classifies .ohs entry and runs verified kernel System T evaluator (full LogicalHasType -> SystemT lowering planned)"
            , "entry:     " ++ entryName
            , "tier:      " ++ show tier
            , "status:    " ++ snStatus
            , "kernel-SN: evalSysTAdd 2 3 = " ++ show add23 ++ ", evalSysTMul 3 4 = " ++ show mul34
            , "blc-bits:  " ++ show (bsBits st) ++ "b (opt: " ++ show (bsBits stOpt) ++ "b)"
            ]

-- | Format and kernel-verify flat-step Hilbert / MM0 proof certificates alongside .ohs tier classification.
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
            [ "cert-mode: hilbert (flat-step MM0-style DAG certificate, verified by DHCore.Dep.Hilbert.Cert)"
            , "scope:     classifies .ohs entry and verifies kernel Hilbert/CD format certificates (full HasType -> Hilbert export planned)"
            , "entry:     " ++ entryName ++ " (classified tier: " ++ show tier ++ ")"
            , "cert-id-BCI:  " ++ show bciOk ++ " (" ++ show (length idBits) ++ " bits: " ++ idBits ++ ")"
            , "cert-id-SK:   " ++ show skOk ++ " (" ++ show (length skBits) ++ " bits: " ++ skBits ++ ")"
            , "cert-BB-BCI:  " ++ show bbOk ++ " (" ++ show (length bbBits) ++ " bits: " ++ bbBits ++ ")"
            ]

-- | Format and kernel-verify compact Edinburgh LF / lambda-Pi-modulo proof certificates alongside .ohs BLC witness.
formatLFCertReport :: String -> BLCTerm -> String
formatLFCertReport entryName term =
    let idOk = checkLFObj sigHilbertLF [] lfProofIdObj lfProofIdTy
        betaOk = checkLFObj sigHilbertLF [] lfBetaCastObj lfBetaCastTy
        st = blcStats (optBLCTerm term)
     in unlines
            [ "cert-mode: lf (compact λΠ-modulo certificate, verified by DHCore.Dep.Hilbert.LF)"
            , "scope:     reports .ohs BLC-opt size and verifies kernel LF format certificates (full .ohs HasType -> LF export planned)"
            , "entry:     " ++ entryName ++ " (BLC-opt witness: " ++ show (bsBits st) ++ " bits)"
            , "lf-id:     checkLFObj sigHilbertLF [] lfProofIdObj lfProofIdTy = " ++ show idOk
            , "lf-beta:   checkLFObj sigHilbertLF [] lfBetaCastObj lfBetaCastTy = " ++ show betaOk
            ]

-- | Stratified mix-and-match per-binding certificate report (@--cert=auto@).
formatAutoCertReport :: CheckedEnv -> String -> BLCTerm -> String
formatAutoCertReport env entryName entryTerm =
    let sig = checkedEnvSig env
        optEntry = optBLCTerm entryTerm
        entryTier = classifyBLCTier optEntry
        recommended = case entryTier of
            CTierBCI ->
                case lowerToOnePointBits CertZeta optEntry of
                    Right (bits, n) -> "zeta / BCI (" ++ show n ++ " bits, linear = 1: " ++ take 48 bits ++ (if n > 48 then "..." else "") ++ ")"
                    Left _ -> "blc-opt (" ++ show (bsBits (blcStats optEntry)) ++ " bits)"
            CTierBCK ->
                case lowerToOnePointBits CertKappa optEntry of
                    Right (bits, n) -> "kappa / BCK (" ++ show n ++ " bits, affine <= 1: " ++ take 48 bits ++ (if n > 48 then "..." else "") ++ ")"
                    Left _ -> "blc-opt (" ++ show (bsBits (blcStats optEntry)) ++ " bits)"
            CTierBCIW ->
                case lowerToOnePointBits CertRho optEntry of
                    Right (bits, n) -> "rho / Rosser BCIW (" ++ show n ++ " bits, relevant >= 1: " ++ take 48 bits ++ (if n > 48 then "..." else "") ++ ")"
                    Left _ -> "blc-opt (" ++ show (bsBits (blcStats optEntry)) ++ " bits)"
            CTierSystemT -> "system-t / blc-opt (" ++ show (bsBits (blcStats optEntry)) ++ " bits)"
            CTierSK -> "blc-opt (" ++ show (bsBits (blcStats optEntry)) ++ " bits; default fallback: iota / BCIWK)"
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
     in unlines
            ( [ "cert-mode: auto (stratified mix-and-match lowering; default target remains iota)"
              , "entry:     " ++ entryName
              , "selected:  " ++ recommended
              , "blc-raw:   " ++ show (bsBits (blcStats entryTerm)) ++ " bits"
              , "blc-opt:   " ++ show (bsBits (blcStats optEntry)) ++ " bits"
              , "bindings:"
              ]
                ++ map bindingLine (checkedEnvEntries env)
            )

-- ---------------------------------------------------------------------------
-- Packed binary bitstreams (.iota, .rho, .kappa, .zeta, .blc)
-- ---------------------------------------------------------------------------

{- Note [Packed binary bitstream format]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A packed binary bitstream stores 1 bit per prefix-tree node (8x smaller than
ASCII @'0'@/@'1'@ text):

  * Bytes 0..3: 4-byte ASCII magic identifying the calculus:
      @"IOTA"@ (Barker @ι@), @"RHO\0"@ (Rosser @ρ@), @"KAPA"@ (affine @κ@),
      @"ZETA"@ (linear @ζ@), or @"BLC\0"@ (Tromp Binary Lambda Calculus).
  * Bytes 4..7: 4-byte big-endian 'Word32' exact bit count @N > 0@.
  * Bytes 8..:  @ceil(N / 8)@ MSB-first packed payload bytes; unused trailing
                low bits in the final byte must be zero.
-}

magicIota, magicRho, magicKappa, magicZeta, magicBLC :: BS.ByteString
magicIota = BS.pack [73, 79, 84, 65] -- "IOTA"
magicRho = BS.pack [82, 72, 79, 0] -- "RHO\0"
magicKappa = BS.pack [75, 65, 80, 65] -- "KAPA"
magicZeta = BS.pack [90, 69, 84, 65] -- "ZETA"
magicBLC = BS.pack [66, 76, 67, 0] -- "BLC\0"

-- | Return the 4-byte binary file magic for a bitstream-producing 'CertMode'.
certModeMagic :: CertMode -> Maybe BS.ByteString
certModeMagic = \case
    CertIota -> Just magicIota
    CertRho -> Just magicRho
    CertKappa -> Just magicKappa
    CertZeta -> Just magicZeta
    CertBLC -> Just magicBLC
    CertBLCOpt -> Just magicBLC
    CertSystemT -> Nothing
    CertHilbert -> Nothing
    CertLF -> Nothing
    CertAuto -> Nothing

-- | Pack an ASCII @'0'@/@'1'@ bitstream into the 8-byte header + MSB-first binary format.
packBitstream :: CertMode -> String -> Either String BS.ByteString
packBitstream mode bits = do
    magic <- case certModeMagic mode of
        Just m -> Right m
        Nothing -> Left ("--format bin is not supported for --cert=" ++ certModeName mode)
    (bitCount, payload) <- packBits bits
    if bitCount <= 0 || toInteger bitCount > toInteger (maxBound :: Word32)
        then Left ("bitstream length out of Word32 range: " ++ show bitCount)
        else
            let w :: Word32
                w = fromIntegral bitCount
                lenBytes =
                    BS.pack
                        [ fromIntegral (w `shiftR` 24)
                        , fromIntegral (w `shiftR` 16)
                        , fromIntegral (w `shiftR` 8)
                        , fromIntegral w
                        ]
             in Right (BS.concat [magic, lenBytes, BS.pack payload])
  where
    packBits :: String -> Either String (Int, [Word8])
    packBits [] = Left "cannot pack empty bitstream"
    packBits cs = go 0 7 0 [] cs

    go :: Int -> Int -> Word8 -> [Word8] -> String -> Either String (Int, [Word8])
    go !n !pos !acc accBytes [] =
        let finalBytes = if pos == 7 then accBytes else acc : accBytes
         in Right (n, reverse finalBytes)
    go !n !pos !acc accBytes (c : rest) = do
        acc' <- case c of
            '0' -> Right acc
            '1' -> Right (setBit acc pos)
            _ -> Left ("invalid bit character in packed bitstream: " ++ show c)
        if pos == 0
            then go (n + 1) 7 0 (acc' : accBytes) rest
            else go (n + 1) (pos - 1) acc' accBytes rest

-- | Unpack a binary bitstream, validating magic, length, and zero trailing padding bits.
unpackBitstream :: BS.ByteString -> Either String (CertMode, String)
unpackBitstream bs
    | BS.length bs < 8 = Left "packed bitstream is shorter than 8-byte header"
    | otherwise = do
        let magic = BS.take 4 bs
        mode <-
            if magic == magicIota
                then Right CertIota
                else
                    if magic == magicRho
                        then Right CertRho
                        else
                            if magic == magicKappa
                                then Right CertKappa
                                else
                                    if magic == magicZeta
                                        then Right CertZeta
                                        else
                                            if magic == magicBLC
                                                then Right CertBLC
                                                else Left ("unrecognized bitstream magic: " ++ show magic)
        let w :: Word32
            w =
                (fromIntegral (BS.index bs 4) `shiftL` 24)
                    .|. (fromIntegral (BS.index bs 5) `shiftL` 16)
                    .|. (fromIntegral (BS.index bs 6) `shiftL` 8)
                    .|. fromIntegral (BS.index bs 7)
            bitCount = fromIntegral w :: Int
            expectedBytes = (bitCount + 7) `div` 8
            payload = BS.drop 8 bs
        if bitCount <= 0
            then Left "packed bitstream declares zero bit length"
            else
                if BS.length payload /= expectedBytes
                    then
                        Left
                            ( "packed bitstream payload size mismatch: expected "
                                ++ show expectedBytes
                                ++ " bytes for "
                                ++ show bitCount
                                ++ " bits, got "
                                ++ show (BS.length payload)
                            )
                    else do
                        let remBits = bitCount `mod` 8
                        if remBits /= 0
                            then
                                let lastByte = BS.index payload (expectedBytes - 1)
                                    padMask :: Word8
                                    padMask = (1 `shiftL` (8 - remBits)) - 1
                                 in if (lastByte .&. padMask) /= 0
                                        then Left "packed bitstream has non-zero trailing padding bits"
                                        else Right (mode, unpackBits bitCount payload)
                            else Right (mode, unpackBits bitCount payload)
  where
    unpackBits :: Int -> BS.ByteString -> String
    unpackBits total payload = go 0
      where
        go !i
            | i >= total = []
            | otherwise =
                let byte = BS.index payload (i `shiftR` 3)
                    bitPos = 7 - (i .&. 7)
                    ch = if testBit byte bitPos then '1' else '0'
                 in ch : go (i + 1)
