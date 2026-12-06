{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Lower MicroHs combinators to Chris Barker's Iota calculus and evaluate
Iota trees with the minimal one-rule evaluator.

Every MicroHs basis combinator expands through the canonical @S@/@K@/@I@
algebra table to pure @S@/@K@/@I@ terms, and then to binary trees over the
single combinator @ι = λf. f S K@:

  * @I = ι ι@ (@011@)
  * @K = ι (ι (ι ι))@ (@0101011@)
  * @S = ι (ι (ι (ι ι)))@ (@010101011@)

Evaluation uses normal-order call-by-need graph reduction over @ι x -> x S K@
with transient @S@, @K@, and @I@ rules only.

This module has zero dependency on @-package ghc@.

See Note [Canonical SKI expansion and Barker Iota encoding] and
Note [One-rule call-by-need Iota graph reduction].
-}
module DHCoreHost.Iota (
    SkiExpr (..),
    Iota (..),
    IotaStats (..),
    IotaEvalResult (..),
    maxIotaNat,
    expandCombOp,
    combToSki,
    combModuleToSki,
    iotaI,
    iotaK,
    iotaS,
    iotaOmega,
    wrapIotaHalt,
    wrapIotaTotal,
    fromKernelIotaTerm,
    skiToIota,
    combToIota,
    combModuleToIota,
    encodeIotaBits,
    parseIotaBits,
    encodeIotaSexp,
    parseIotaSexp,
    iotaStats,
    evalIota,
    readIotaBool,
    readIotaNat,
    readIotaCon,
    matchIotaRTerm,
) where

import Control.Monad (foldM)
import Control.Monad.ST (ST, runST)
import qualified DHCore.Dep.Comb.IotaSyntax as KIota
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (evalRTerm)
import qualified DHCore.Dep.Prim as Prim
import DHCore.Dep.Sig (Decl (..), Sig)
import DHCore.Dep.Syntax (SlotTag (..))
import DHCoreHost.Combinators (
    CombExpr (..),
    CombModule (..),
    CombOp (..),
    LamExpr (..),
    compileOpt,
    flattenCombModule,
 )
import DHCoreHost.Prim (litInteger)
import Data.Char (isSpace, ord)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.STRef (STRef, newSTRef, readSTRef, writeSTRef)

{- Note [Canonical SKI expansion and Barker Iota encoding]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Classical combinatory logic (Schönfinkel 1924, Math. Ann. 92:305-316,
DOI: 10.1007/BF01448013; Curry & Feys 1958) shows that @S@ and @K@ form a
complete basis, and one-combinator bases (Smullyan 1985; Fokker 1992,
FAC 4(6):776-780, DOI: 10.1007/BF03180572; Chris Barker, "Iota and Jot", 2001)
collapse @S@/@K@/@I@ to a single universal combinator @ι = λf. f S K@. Prefix
binary tree serialization (@1@ = @ι@, @0 L R@ = application) follows Barker
(2001) and binary combinatory logic (Tromp 2008,
DOI: 10.1142/9789812770837_0014).

The expansion table in 'expandCombOp' matches the standard MicroHs / Combinate
algebra definitions:

  B   = S (K S) K
  C   = S (B B S) (K K)
  A   = K I
  U   = C I
  Z   = B K
  P   = B C (C I)
  R   = C C
  O   = B (B K) (B C (C I))
  J   = B K (C I)
  S'  = B (B S) B
  B'  = B B
  C'  = B (B C) B
  C'B = C' B
  K2  = B K K
  K3  = B K K2
  K4  = B K K3
  Y   = B (S I I) (C B (S I I))

Each atomic combinator lowers to Barker's prefix binary tree (@1@ = @ι@,
@0 L R@ = application):

  I = ι ι                  ("011")
  K = ι (ι (ι ι))          ("0101011")
  S = ι (ι (ι (ι ι)))      ("010101011")

Non-negative 'Int', 'Word', and 'Char' literals encode as unary Scott numerals
@Z = K@ and @S n = J n@ up to 'maxIotaNat'. 'Float', 'Double', 'BigNat', and
negative integers return an explicit 'Left' error.
-}

{- Note [One-rule call-by-need Iota graph reduction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An input 'Iota' tree contains only 'INIota' leaves and 'INApp' internal nodes.
No @S@, @K@, or @I@ leaf appears in the input. During reduction, unfolding
@ι x -> x S K@ produces transient @S@ and @K@ nodes, which fire by:

  ι x     -> x S K
  S x y z -> x z (y z)
  K x y   -> x
  I x     -> x

Each contracted redex overwrites its root application cell in place inside
'ST'. Duplicated @z@ arguments in @S@ share one 'STRef', so reducing @z@ once
updates every shared occurrence.
-}

-- | Pure @S@/@K@/@I@ combinator expression.
data SkiExpr
    = SS
    | SK
    | SI
    | SApp !SkiExpr !SkiExpr
    deriving (Eq, Ord, Show)

-- | Chris Barker's Iota binary tree: @Iota@ is the single leaf @ι@.
data Iota
    = Iota
    | IApp !Iota !Iota
    deriving (Eq, Ord, Show)

-- | Structural metrics of an 'Iota' binary tree.
data IotaStats = IotaStats
    { isIotaLeaves :: !Integer
    , isAppNodes :: !Integer
    , isDepth :: !Int
    }
    deriving (Eq, Show)

-- | Result of evaluating an 'Iota' tree to weak head normal form.
data IotaEvalResult = IotaEvalResult
    { ierSteps :: !Int
    , ierHead :: !String
    }
    deriving (Eq, Show)

-- | Maximum integer literal expanded to a unary Scott numeral in pure Iota.
maxIotaNat :: Integer
maxIotaNat = 100000

-- ---------------------------------------------------------------------------
-- MicroHs combinators -> pure S/K/I
-- ---------------------------------------------------------------------------

sB, sC, sA, sU, sZ, sP, sR, sO, sJ, sS', sB', sC', sC'B, sK2, sK3, sK4, sY :: SkiExpr
sB = SApp (SApp SS (SApp SK SS)) SK
sC = SApp (SApp SS (SApp (SApp sB sB) SS)) (SApp SK SK)
sA = SApp SK SI
sU = SApp sC SI
sZ = SApp sB SK
sP = SApp (SApp sB sC) (SApp sC SI)
sR = SApp sC sC
sO = SApp (SApp sB (SApp sB SK)) (SApp (SApp sB sC) (SApp sC SI))
sJ = SApp (SApp sB SK) (SApp sC SI)
sS' = SApp (SApp sB (SApp sB SS)) sB
sB' = SApp sB sB
sC' = SApp (SApp sB (SApp sB sC)) sB
sC'B = SApp sC' sB
sK2 = SApp (SApp sB SK) SK
sK3 = SApp (SApp sB SK) sK2
sK4 = SApp (SApp sB SK) sK3
sY =
    let sII = SApp (SApp SS SI) SI
     in SApp (SApp sB sII) (SApp (SApp sC sB) sII)

-- | Expand one MicroHs basis combinator to pure @S@/@K@/@I@.
expandCombOp :: CombOp -> SkiExpr
expandCombOp = \case
    CS -> SS
    CK -> SK
    CI -> SI
    CB -> sB
    CC -> sC
    CA -> sA
    CU -> sU
    CZ -> sZ
    CP -> sP
    CR -> sR
    CO -> sO
    CJ -> sJ
    CS' -> sS'
    CB' -> sB'
    CC' -> sC'
    CC'B -> sC'B
    CK2 -> sK2
    CK3 -> sK3
    CK4 -> sK4
    CY -> sY

-- | Encode a non-negative integer as a unary Scott numeral in @S@/@K@/@I@.
scottNatSki :: Int -> SkiExpr
scottNatSki = go SK
  where
    go !acc 0 = acc
    go !acc !k = go (SApp sJ acc) (k - 1)

-- | Pure Scott-numeral forcing: @seq x y = x y (K y) = C S K x y@.
scottSeqSki :: SkiExpr
scottSeqSki = SApp (SApp sC SS) SK

-- | Pure Scott-numeral equality returning Scott 'Bool' (@False = K@, @True = A@).
scottEqSki :: SkiExpr
scottEqSki =
    let lam =
            LApp (LComb CY)
                $ LLam 0
                $ LLam 1
                $ LLam 2
                $ LApp
                    (LApp (LVar 1) (LApp (LApp (LVar 2) (LComb CA)) (LApp (LComb CK) (LComb CK))))
                    (LLam 3 (LApp (LApp (LVar 2) (LComb CK)) (LLam 4 (LApp (LApp (LVar 0) (LVar 3)) (LVar 4)))))
     in case compileOpt lam >>= combToSki of
            Right ski -> ski
            Left err -> error ("scottEqSki: internal error: " ++ err)

-- | Expand a closed 'CombExpr' to pure @S@/@K@/@I@.
combToSki :: CombExpr -> Either String SkiExpr
combToSki = \case
    CComb op -> Right (expandCombOp op)
    CVar s -> Left ("unresolved combinator variable in pure SKI: " ++ s)
    CApp f a -> SApp <$> combToSki f <*> combToSki a
    CInt n
        | n < 0 -> Left ("unencodable negative integer literal in pure Iota: " ++ show n)
        | n > maxIotaNat -> Left ("integer literal exceeds pure Iota bound (" ++ show maxIotaNat ++ "): " ++ show n)
        | otherwise -> Right (scottNatSki (fromInteger n))
    CChar c ->
        let cp = ord c
         in if toInteger cp > maxIotaNat
                then Left ("character code point exceeds pure Iota bound: " ++ show cp)
                else Right (scottNatSki cp)
    CPrim "==" -> Right scottEqSki
    CPrim "seq" -> Right scottSeqSki
    CPrim p -> Left ("unsupported primitive in pure Iota: " ++ p)
    CFloat _ -> Left "unencodable Float literal in pure Iota"
    CDouble _ -> Left "unencodable Double literal in pure Iota"
    CBigNat _ -> Left "unencodable BigNat literal in pure Iota"

-- | Flatten and expand a 'CombModule' to pure @S@/@K@/@I@.
combModuleToSki :: CombModule -> Either String SkiExpr
combModuleToSki cm = flattenCombModule cm >>= combToSki

-- ---------------------------------------------------------------------------
-- Pure S/K/I -> Chris Barker's Iota binary trees
-- ---------------------------------------------------------------------------

-- | Canonical Barker Iota encoding of @I = ι ι@ (@011@).
iotaI :: Iota
iotaI = IApp Iota Iota

-- | Canonical Barker Iota encoding of @K = ι (ι (ι ι))@ (@0101011@).
iotaK :: Iota
iotaK = IApp Iota (IApp Iota (IApp Iota Iota))

-- | Canonical Barker Iota encoding of @S = ι (ι (ι (ι ι)))@ (@010101011@).
iotaS :: Iota
iotaS = IApp Iota (IApp Iota (IApp Iota (IApp Iota Iota)))

-- | Canonical diverging Barker Iota term @Ω = (S I I)(S I I)@ (18 @ι@ leaves), matching 'KIota.iotaOmega'.
iotaOmega :: Iota
iotaOmega =
    let sii = IApp (IApp iotaS iotaI) iotaI
     in IApp sii sii

-- | Single-@ι@ halt wrapper @(b Ω) ι@: reduces to @ι@ for Scott @True@ and diverges for Scott @False@.
wrapIotaHalt :: Iota -> Iota
wrapIotaHalt b = IApp (IApp b iotaOmega) Iota

-- | Total two-normal-form wrapper @(b K) ι@: reduces to @ι@ for Scott @True@ and to @K@ for Scott @False@.
wrapIotaTotal :: Iota -> Iota
wrapIotaTotal b = IApp (IApp b iotaK) Iota

{- | Convert a closed pure kernel 'KIota.IotaTerm' (from 'DHCore.Dep.Comb.compileIota'
or its wrappers) 1-to-1 into a host 'Iota' tree, rejecting transient @S@/@K@/@I@ or probes.
-}
fromKernelIotaTerm :: KIota.IotaTerm -> Either String Iota
fromKernelIotaTerm = \case
    KIota.IIota -> Right Iota
    KIota.IApp l r -> IApp <$> fromKernelIotaTerm l <*> fromKernelIotaTerm r
    KIota.IS -> Left "unexpected transient S leaf in verified IotaTerm"
    KIota.IK -> Left "unexpected transient K leaf in verified IotaTerm"
    KIota.II -> Left "unexpected transient I leaf in verified IotaTerm"
    KIota.IProbe k -> Left ("unexpected probe #" ++ show (natToInt k) ++ " in verified IotaTerm")

-- | Lower pure @S@/@K@/@I@ to a Barker 'Iota' tree.
skiToIota :: SkiExpr -> Iota
skiToIota = \case
    SI -> iotaI
    SK -> iotaK
    SS -> iotaS
    SApp f a -> IApp (skiToIota f) (skiToIota a)

-- | Compile a closed 'CombExpr' directly to a Barker 'Iota' tree.
combToIota :: CombExpr -> Either String Iota
combToIota expr = skiToIota <$> combToSki expr

-- | Compile a 'CombModule' directly to a Barker 'Iota' tree.
combModuleToIota :: CombModule -> Either String Iota
combModuleToIota cm = skiToIota <$> combModuleToSki cm

-- ---------------------------------------------------------------------------
-- Bit-code and s-expression serialization and parsing
-- ---------------------------------------------------------------------------

-- | Encode an 'Iota' tree in Barker's prefix bit-code (@1@ = @ι@, @0 L R@ = app).
encodeIotaBits :: Iota -> String
encodeIotaBits t = go t ""
  where
    go Iota rest = '1' : rest
    go (IApp l r) rest = '0' : go l (go r rest)

-- | Parse Barker's prefix bit-code into an 'Iota' tree.
parseIotaBits :: String -> Either String Iota
parseIotaBits input = do
    (tree, rest) <- parseOne (dropWhile isSpace input)
    case dropWhile isSpace rest of
        "" -> Right tree
        extra -> Left ("trailing characters in Iota bit-code: " ++ take 16 extra)
  where
    parseOne [] = Left "unexpected end of Iota bit-code"
    parseOne ('1' : cs) = Right (Iota, cs)
    parseOne ('0' : cs) = do
        (l, cs1) <- parseOne cs
        (r, cs2) <- parseOne cs1
        Right (IApp l r, cs2)
    parseOne (c : _) = Left ("unexpected character in Iota bit-code: " ++ show c)

-- | Encode an 'Iota' tree as an s-expression (@1@ or @(L R)@).
encodeIotaSexp :: Iota -> String
encodeIotaSexp t = go t ""
  where
    go Iota rest = '1' : rest
    go (IApp l r) rest = '(' : go l (' ' : go r (')' : rest))

-- | Parse an s-expression (@1@ or @(L R)@) into an 'Iota' tree.
parseIotaSexp :: String -> Either String Iota
parseIotaSexp input = do
    (tree, rest) <- parseOne (dropWhile isSpace input)
    case dropWhile isSpace rest of
        "" -> Right tree
        extra -> Left ("trailing characters in Iota s-expression: " ++ take 16 extra)
  where
    parseOne s = case dropWhile isSpace s of
        [] -> Left "unexpected end of Iota s-expression"
        ('1' : cs) -> Right (Iota, cs)
        ('(' : cs) -> do
            (l, cs1) <- parseOne cs
            (r, cs2) <- parseOne cs1
            case dropWhile isSpace cs2 of
                (')' : cs3) -> Right (IApp l r, cs3)
                _ -> Left "expected ')' in Iota s-expression"
        (c : _) -> Left ("unexpected character in Iota s-expression: " ++ show c)

-- | Compute the leaf count, internal application node count, and maximum depth.
iotaStats :: Iota -> IotaStats
iotaStats Iota = IotaStats 1 0 0
iotaStats (IApp l r) =
    let sl = iotaStats l
        sr = iotaStats r
        !leaves = isIotaLeaves sl + isIotaLeaves sr
        !apps = 1 + isAppNodes sl + isAppNodes sr
        !depth = 1 + max (isDepth sl) (isDepth sr)
     in IotaStats leaves apps depth

-- ---------------------------------------------------------------------------
-- Minimal 1-rule Iota graph-reduction evaluator (ST)
-- ---------------------------------------------------------------------------

data INode s
    = INIota
    | INS
    | INK
    | INI
    | INProbe !Int
    | INApp !(STRef s (INode s)) !(STRef s (INode s))
    | INInd !(STRef s (INode s))

type IRef s = STRef s (INode s)

data IotaConsts s = IotaConsts
    { icIota :: !(IRef s)
    , icS :: !(IRef s)
    , icK :: !(IRef s)
    }

newIotaConsts :: ST s (IotaConsts s)
newIotaConsts = IotaConsts <$> newSTRef INIota <*> newSTRef INS <*> newSTRef INK

allocIota :: IotaConsts s -> Iota -> ST s (IRef s)
allocIota consts = go
  where
    go Iota = pure (icIota consts)
    go (IApp l r) = do
        rl <- go l
        rr <- go r
        newSTRef (INApp rl rr)

chaseI :: IRef s -> ST s (IRef s)
chaseI r =
    readSTRef r >>= \case
        INInd next -> do
            target <- chaseI next
            writeSTRef r (INInd target)
            pure target
        _ -> pure r

mkIApp :: IRef s -> IRef s -> ST s (IRef s)
mkIApp f a = newSTRef (INApp f a)

-- | Reduce an Iota graph node to WHNF using the 1-rule evaluator (@ι x -> x S K@).
whnfIota :: forall s. IotaConsts s -> Int -> IRef s -> ST s (Either String (IRef s, Int))
whnfIota consts maxFuel startRef = go 0 startRef []
  where
    spineRoot :: IRef s -> [(IRef s, IRef s)] -> IRef s
    spineRoot cur [] = cur
    spineRoot _ [(r, _)] = r
    spineRoot cur (_ : xs) = spineRoot cur xs

    go :: Int -> IRef s -> [(IRef s, IRef s)] -> ST s (Either String (IRef s, Int))
    go !steps ref spine
        | steps >= maxFuel = pure (Left ("Iota evaluator ran out of fuel (" ++ show maxFuel ++ " steps)"))
        | otherwise = do
            cur <- chaseI ref
            node <- readSTRef cur
            case node of
                INApp f a -> go steps f ((cur, a) : spine)
                INIota -> case spine of
                    (r0, x) : rest -> do
                        xs <- mkIApp x (icS consts)
                        writeSTRef r0 (INApp xs (icK consts))
                        go (steps + 1) r0 rest
                    [] -> pure (Right (cur, steps))
                INI -> case spine of
                    (r0, x) : rest -> do
                        writeSTRef r0 (INInd x)
                        go (steps + 1) x rest
                    [] -> pure (Right (cur, steps))
                INK -> case spine of
                    (_, x) : (r1, _) : rest -> do
                        writeSTRef r1 (INInd x)
                        go (steps + 1) x rest
                    _ -> pure (Right (spineRoot cur spine, steps))
                INS -> case spine of
                    (_, x) : (_, y) : (r2, z) : rest -> do
                        xz <- mkIApp x z
                        yz <- mkIApp y z
                        writeSTRef r2 (INApp xz yz)
                        go (steps + 1) r2 rest
                    _ -> pure (Right (spineRoot cur spine, steps))
                INProbe _ -> pure (Right (spineRoot cur spine, steps))
                INInd _ -> pure (Right (spineRoot cur spine, steps))

unwindI :: IRef s -> ST s (INode s, [IRef s])
unwindI ref = go ref []
  where
    go r acc = do
        c <- chaseI r
        readSTRef c >>= \case
            INApp f a -> go f (a : acc)
            n -> pure (n, acc)

-- | Evaluate an 'Iota' tree to weak head normal form under the 1-rule evaluator.
evalIota :: Int -> Iota -> Either String IotaEvalResult
evalIota fuel tree = runST $ do
    consts <- newIotaConsts
    root <- allocIota consts tree
    whnfIota consts fuel root >>= \case
        Left err -> pure (Left err)
        Right (v, steps) -> do
            (hd, args) <- unwindI v
            let label = case (hd, args) of
                    (INIota, []) -> "ι"
                    (INS, []) -> "S"
                    (INK, []) -> "K"
                    (INI, []) -> "I"
                    (INProbe k, []) -> "$" ++ show k
                    (INS, _) -> "S{" ++ show (length args) ++ "}"
                    (INK, _) -> "K{" ++ show (length args) ++ "}"
                    _ -> "<whnf>"
            pure (Right (IotaEvalResult steps label))

-- | Decode an 'Iota' tree as a Scott 'Bool' (@False = K@, @True = K I@).
readIotaBool :: Int -> Iota -> Either String (Maybe Bool, Int)
readIotaBool fuel tree = runST $ do
    consts <- newIotaConsts
    root <- allocIota consts tree
    probeIotaBool consts fuel root

probeIotaBool :: IotaConsts s -> Int -> IRef s -> ST s (Either String (Maybe Bool, Int))
probeIotaBool consts fuel root = do
    p0 <- newSTRef (INProbe 0)
    p1 <- newSTRef (INProbe 1)
    e1 <- mkIApp root p0
    e2 <- mkIApp e1 p1
    whnfIota consts fuel e2 >>= \case
        Left err -> pure (Left err)
        Right (v, steps) -> do
            (hd, args) <- unwindI v
            case (hd, args) of
                (INProbe 0, []) -> pure (Right (Just False, steps))
                (INProbe 1, []) -> pure (Right (Just True, steps))
                _ -> pure (Right (Nothing, steps))

-- | Decode an 'Iota' tree as a Scott Peano 'Nat' (@Z = K@, @S n = J n@).
readIotaNat :: Int -> Iota -> Either String (Maybe Int, Int)
readIotaNat fuel tree = runST $ do
    consts <- newIotaConsts
    root <- allocIota consts tree
    probeIotaNat consts fuel root

probeIotaNat :: IotaConsts s -> Int -> IRef s -> ST s (Either String (Maybe Int, Int))
probeIotaNat consts totalFuel = go 0 0
  where
    go !k !steps cur
        | steps >= totalFuel = pure (Left "Iota Scott Nat readout ran out of fuel")
        | otherwise = do
            p0 <- newSTRef (INProbe 0)
            p1 <- newSTRef (INProbe 1)
            e1 <- mkIApp cur p0
            e2 <- mkIApp e1 p1
            whnfIota consts (totalFuel - steps) e2 >>= \case
                Left err -> pure (Left err)
                Right (v, used) -> do
                    let steps' = steps + used
                    (hd, args) <- unwindI v
                    case (hd, args) of
                        (INProbe 0, []) -> pure (Right (Just k, steps'))
                        (INProbe 1, [predRef]) -> go (k + 1) steps' predRef
                        _ -> pure (Right (Nothing, steps'))

-- | Probe an 'Iota' tree as an @n@-constructor Scott value, returning tag and arity.
readIotaCon :: Int -> Int -> Iota -> Either String (Maybe (Int, Int), Int)
readIotaCon fuel nCons tree = runST $ do
    consts <- newIotaConsts
    root <- allocIota consts tree
    probeIotaCon consts fuel nCons root >>= \case
        Left err -> pure (Left err)
        Right (Nothing, steps) -> pure (Right (Nothing, steps))
        Right (Just (tag, args), steps) -> pure (Right (Just (tag, length args), steps))

probeIotaCon :: IotaConsts s -> Int -> Int -> IRef s -> ST s (Either String (Maybe (Int, [IRef s]), Int))
probeIotaCon consts fuel nCons root
    | nCons <= 0 = pure (Right (Nothing, 0))
    | otherwise = do
        probes <- mapM (newSTRef . INProbe) [0 .. nCons - 1]
        applied <- foldM mkIApp root probes
        whnfIota consts fuel applied >>= \case
            Left err -> pure (Left err)
            Right (v, steps) -> do
                (hd, args) <- unwindI v
                case hd of
                    INProbe tag | tag >= 0 && tag < nCons -> pure (Right (Just (tag, args), steps))
                    _ -> pure (Right (Nothing, steps))

{- | Check whether an 'Iota' tree reduces under the 1-rule evaluator to the
same observable Scott constructor or literal value as a reference 'RTerm'.
-}
matchIotaRTerm :: Int -> Sig -> Iota -> RTerm -> Either String (Bool, Int)
matchIotaRTerm fuel sig tree expected = runST $ do
    consts <- newIotaConsts
    root <- allocIota consts tree
    matchNode consts fuel 0 root expected
  where
    rtermFuel :: Nat
    rtermFuel = goNat 10000 Zero
      where
        goNat :: Int -> Nat -> Nat
        goNat 0 acc = acc
        goNat !k acc = goNat (k - 1) (Succ acc)

    matchNode :: IotaConsts s -> Int -> Int -> IRef s -> RTerm -> ST s (Either String (Bool, Int))
    matchNode consts remFuel !steps node target = case evalRTerm rtermFuel target of
        Nothing -> pure (Left "reference evalRTerm ran out of fuel on constructor field")
        Just targetWhnf -> case targetWhnf of
            RLit lit -> matchLitNode consts remFuel steps node lit
            RCon d i slotOrd es -> case conCountOf sig d of
                Left err -> pure (Left err)
                Right nCons ->
                    probeIotaCon consts remFuel nCons node >>= \case
                        Left err -> pure (Left err)
                        Right (Nothing, used) -> pure (Right (False, steps + used))
                        Right (Just (tag, args), used)
                            | tag /= natToInt i -> pure (Right (False, steps + used))
                            | otherwise -> matchSlots consts (remFuel - used) (steps + used) slotOrd es args
            _ ->
                whnfIota consts remFuel node >>= \case
                    Left err -> pure (Left err)
                    Right (_, used) -> pure (Right (True, steps + used))

    matchSlots :: IotaConsts s -> Int -> Int -> [SlotTag] -> [RTerm] -> [IRef s] -> ST s (Either String (Bool, Int))
    matchSlots _ _ !steps [] _ [] = pure (Right (True, steps))
    matchSlots consts remFuel !steps (tag : ord') es args = case (tag, es, args) of
        (TagTy, _, _ : args') -> matchSlots consts remFuel steps ord' es args'
        (TagTyK, _, _ : args') -> matchSlots consts remFuel steps ord' es args'
        (TagTyArr, _, _ : args') -> matchSlots consts remFuel steps ord' es args'
        (TagCo, _, _ : args') -> matchSlots consts remFuel steps ord' es args'
        (TagTm, e : es', a : args') ->
            matchNode consts remFuel steps a e >>= \case
                Left err -> pure (Left err)
                Right (False, steps') -> pure (Right (False, steps'))
                Right (True, steps') -> matchSlots consts (remFuel - (steps' - steps)) steps' ord' es' args'
        (TagRet, e : es', a : args') ->
            matchNode consts remFuel steps a e >>= \case
                Left err -> pure (Left err)
                Right (False, steps') -> pure (Right (False, steps'))
                Right (True, steps') -> matchSlots consts (remFuel - (steps' - steps)) steps' ord' es' args'
        (TagPrim, e : es', a : args') -> do
            dummy <- allocIota consts iotaI
            unwrapped <- mkIApp a dummy
            matchNode consts remFuel steps unwrapped e >>= \case
                Left err -> pure (Left err)
                Right (False, steps') -> pure (Right (False, steps'))
                Right (True, steps') -> matchSlots consts (remFuel - (steps' - steps)) steps' ord' es' args'
        _ -> pure (Right (False, steps))
    matchSlots _ _ !steps _ _ _ = pure (Right (False, steps))

    matchLitNode :: IotaConsts s -> Int -> Int -> IRef s -> Prim.PrimLit -> ST s (Either String (Bool, Int))
    matchLitNode consts remFuel !steps node lit = case lit of
        Prim.LFloat _ -> pure (Left "cannot match Float literal in pure Iota")
        Prim.LDouble _ -> pure (Left "cannot match Double literal in pure Iota")
        Prim.LBigNat _ -> pure (Left "cannot match BigNat literal in pure Iota")
        _ ->
            let expectedVal = litInteger lit
             in if expectedVal < 0
                    then pure (Left ("cannot match negative integer literal in pure Iota: " ++ show expectedVal))
                    else
                        probeIotaNat consts remFuel node >>= \case
                            Left err -> pure (Left err)
                            Right (Just k, used) -> pure (Right (toInteger k == expectedVal, steps + used))
                            Right (Nothing, used) -> pure (Right (False, steps + used))

conCountOf :: Sig -> Nat -> Either String Int
conCountOf _ Zero = Right 2
conCountOf sig (Succ d) = case drop (natToInt d) sig of
    (MkDecl _ cs : _) -> Right (length cs)
    _ -> Left ("missing algebraic datatype declaration #" ++ show (natToInt d))
