{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Compile erased runtime terms ('RTerm') to standard MicroHs combinators.

This module translates closed or module-scoped 'RTerm' values into pure lambda
expressions with Scott-encoded datatypes, runs Turner and MicroHs bracket
abstraction ('compileOpt'), emits MicroHs @.comb@ (@v8.4@) and structured
JSON closures, and provides a call-by-need graph-reduction evaluator
('evalComb').

It depends only on kernel syntax, erasure, and boot libraries. It never links
@-package ghc@.

See Note [Scott constructor encoding for RTerm] and Note [MicroHs .comb v8.4 wire format].
-}
module DHCoreHost.Combinators (
    CombOp (..),
    combOpName,
    combOpArity,
    LamExpr (..),
    CombExpr (..),
    CombModule (..),
    CombValue (..),
    CombEvalResult (..),
    rtermToLambda,
    rtermToLambdaWithEnv,
    compileOpt,
    compileRTerm,
    fromKernelCombOp,
    fromKernelCombTerm,
    compileCheckedEntry,
    reachableCombDefs,
    flattenCombModule,
    emitCombV84,
    emitCombV84Print,
    emitCombV84Expr,
    emitCombV84PrintExpr,
    emitCombinateJson,
    evalComb,
    evalCombExpr,
    readCombBool,
    readCombNat,
    readCombCon,
    matchCombRTerm,
) where

import Control.Monad (foldM)
import Control.Monad.ST (ST, runST)
import qualified DHCore.Dep.Comb.Syntax as KComb
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (eraseTerm, evalRTerm)
import qualified DHCore.Dep.Prim as Prim
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import DHCore.Dep.Sig (Decl (..), Sig)
import DHCore.Dep.Syntax (SlotTag (..))
import DHCoreHost.CheckedEnv (CheckedEntry (..), CheckedEnv, checkedEnvEntries, checkedEnvSig)
import DHCoreHost.OHS (OhsStatus (..))
import DHCoreHost.Prim (litInteger)
import Data.Char (ord)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.STRef (STRef, newSTRef, readSTRef, writeSTRef)
import qualified Data.Set as Set
import Data.Word (Word32, Word64)
import GHC.Float (castWord32ToFloat, castWord64ToDouble)

{- Note [Scott constructor encoding for RTerm]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every algebraic constructor @RCon d i ord es@ encodes as a Scott eliminator
selector in declaration order (Scott 1962; Mogensen 1992, JFP 2(3):345-364,
DOI: 10.1017/S0956796800000423), matching Lennart Augustsson's MicroHs
(@MicroHs.EncodeData@, https://github.com/augustss/MicroHs) and Turner-style
bracket abstraction (Turner 1979, SPE 9(1):31-49, DOI: 10.1002/spe.4380090105;
Peyton Jones 1987, Ch. 16; Kiselyov 2018, FLOPS,
DOI: 10.1007/978-3-319-90686-7_3):

  * @RCon Zero i [] []@ encodes 'MatchFlag' with @n = 2@ constructors
    (@0 = Matchable = K@, @1 = Unmatchable = A@).
  * @RCon (Succ d) i ord es@ looks up declaration @d@ in the validated 'Sig'.
    Only algebraic 'MkDecl' declarations carry runtime constructors; @n@ is
    the number of constructors in @MkDecl@.
  * The slot tag list @ord@ mirrors 'DHCore.Dep.EraseThm.Step.rApplyOrd':
      - 'TagTy', 'TagTyK', 'TagTyArr', and 'TagCo' pass the dummy combinator
        @I@ (matching 'RUnbox' and 'RCoApp').
      - 'TagTm' and 'TagRet' pass the translated field lazily.
      - 'TagPrim' evaluates the field strictly from left to right via @seq@
        before constructing the Scott selector, and passes @\_. p@ to the
        alternative (matching Note [Strict primitive constructor fields]).
  * Standard low-arity constructors emit the exact MicroHs basis combinators:
    @(0,1,0) -> I@, @(0,1,1) -> U@, @(0,1,2) -> P@, @(0,2,0) -> K@,
    @(1,2,0) -> A@, @(1,2,1) -> J@, @(1,2,2) -> O@, @(0,3,0) -> K2@,
    @(0,4,0) -> K3@, @(0,5,0) -> K4@.
  * 'RCase e alts' applies the scrutinee to all alternatives in order.
    'RCaseR e alts' additionally applies @I@ to discharge the refinement
    coercion abstraction ('RSCaseR').
-}

{- Note [MicroHs .comb v8.4 wire format]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
MicroHs @eval.c@ reads a combinator file with header @"v8.4\n<N>\n"@ where
@<N>@ is the number of shared labels. Each top-level definition emits

  A <post-order body> :<label> @\n

where @<label>@ is a non-negative integer, followed by the root expression,
one trailing @@@ per definition, and @" }"@. The runtime evaluates
@A <def> <rest> -> <rest>@ while recording each @:<label>@ in its shared label
table for @_label@ references.

All identifiers in @.comb@ output are therefore renumbered to sequential
integer labels @0 .. N-1@ (referenced as @_0 .. _(N-1)@), matching
@MicroHs.ExpPrint.renumberCMdl@. Structured JSON output keeps the original
symbolic definition names.
-}

-- | The 20 standard MicroHs basis combinators.
data CombOp
    = CS
    | CK
    | CI
    | CB
    | CC
    | CS'
    | CB'
    | CC'
    | CC'B
    | CA
    | CU
    | CZ
    | CP
    | CR
    | CO
    | CK2
    | CK3
    | CK4
    | CJ
    | CY
    deriving (Eq, Ord, Show, Enum, Bounded)

-- | Wire name of a MicroHs basis combinator.
combOpName :: CombOp -> String
combOpName = \case
    CS -> "S"
    CK -> "K"
    CI -> "I"
    CB -> "B"
    CC -> "C"
    CS' -> "S'"
    CB' -> "B'"
    CC' -> "C'"
    CC'B -> "C'B"
    CA -> "A"
    CU -> "U"
    CZ -> "Z"
    CP -> "P"
    CR -> "R"
    CO -> "O"
    CK2 -> "K2"
    CK3 -> "K3"
    CK4 -> "K4"
    CJ -> "J"
    CY -> "Y"

-- | Saturated reduction arity of each basis combinator.
combOpArity :: CombOp -> Int
combOpArity = \case
    CI -> 1
    CY -> 1
    CK -> 2
    CA -> 2
    CU -> 2
    CS -> 3
    CB -> 3
    CC -> 3
    CZ -> 3
    CP -> 3
    CR -> 3
    CJ -> 3
    CK2 -> 3
    CS' -> 4
    CB' -> 4
    CC' -> 4
    CC'B -> 4
    CO -> 4
    CK3 -> 4
    CK4 -> 5

-- | Named pure lambda expression with MicroHs combinator and literal leaves.
data LamExpr
    = LVar !Int
    | LGlobal !String
    | LLam !Int !LamExpr
    | LApp !LamExpr !LamExpr
    | LComb !CombOp
    | LInt !Integer
    | LChar !Char
    | LPrim !String
    | LFloat !Word32
    | LDouble !Word64
    | LBigNat !Integer
    deriving (Eq, Show)

-- | Bracket-abstracted MicroHs combinator expression.
data CombExpr
    = CComb !CombOp
    | CVar !String
    | CApp !CombExpr !CombExpr
    | CInt !Integer
    | CChar !Char
    | CPrim !String
    | CFloat !Word32
    | CDouble !Word64
    | CBigNat !Integer
    deriving (Eq, Ord, Show)

-- | A rooted collection of named combinator definitions.
data CombModule = CombModule
    { cmRoot :: !String
    , cmDefs :: ![(String, CombExpr)]
    }
    deriving (Eq, Show)

-- | Decoded runtime value returned by 'evalComb'.
data CombValue
    = CVInt !Integer
    | CVChar !Char
    | CVFloat !Word32
    | CVDouble !Word64
    | CVBigNat !Integer
    | CVWhnf !String
    deriving (Eq, Show)

-- | Result of call-by-need combinator evaluation.
data CombEvalResult = CombEvalResult
    { cerSteps :: !Int
    , cerValue :: !CombValue
    }
    deriving (Eq, Show)

-- ---------------------------------------------------------------------------
-- RTerm -> LamExpr translation (Scott encoding)
-- ---------------------------------------------------------------------------

newtype Gen a = Gen {runGen :: Int -> Either String (a, Int)}

instance Functor Gen where
    fmap f (Gen g) = Gen $ \s -> case g s of
        Left err -> Left err
        Right (a, s') -> Right (f a, s')

instance Applicative Gen where
    pure a = Gen $ \s -> Right (a, s)
    Gen gf <*> Gen ga = Gen $ \s -> case gf s of
        Left err -> Left err
        Right (f, s1) -> case ga s1 of
            Left err -> Left err
            Right (a, s2) -> Right (f a, s2)

instance Monad Gen where
    Gen ga >>= k = Gen $ \s -> case ga s of
        Left err -> Left err
        Right (a, s1) -> runGen (k a) s1

freshVar :: Gen Int
freshVar = Gen $ \s -> Right (s, s + 1)

failGen :: String -> Gen a
failGen msg = Gen $ \_ -> Left msg

-- | Translate a closed 'RTerm' to a pure lambda expression with Scott data.
rtermToLambda :: Sig -> RTerm -> Either String LamExpr
rtermToLambda sig rt = rtermToLambdaWithEnv sig [] rt

-- | Translate an 'RTerm' in an explicit de Bruijn outer environment (index 0 at head).
rtermToLambdaWithEnv :: Sig -> [LamExpr] -> RTerm -> Either String LamExpr
rtermToLambdaWithEnv sig env0 rt = fst <$> runGen (go env0 rt) 0
  where
    go :: [LamExpr] -> RTerm -> Gen LamExpr
    go env = \case
        RVar k -> lookupEnv (natToInt k) env
        RLam body -> do
            x <- freshVar
            LLam x <$> go (LVar x : env) body
        RApp f a -> LApp <$> go env f <*> go env a
        RBox body -> do
            x <- freshVar
            LLam x <$> go (LVar x : env) body
        RUnbox e -> do
            e' <- go env e
            pure (LApp e' (LComb CI))
        RCoLam body -> do
            x <- freshVar
            LLam x <$> go (LVar x : env) body
        RCoApp e -> do
            e' <- go env e
            pure (LApp e' (LComb CI))
        RLet rhs body -> do
            rhs' <- go env rhs
            x <- freshVar
            body' <- go (LVar x : env) body
            pure (LApp (LLam x body') rhs')
        RFix body -> do
            x <- freshVar
            body' <- go (LVar x : env) body
            pure (LApp (LComb CY) (LLam x body'))
        RCon d i slotOrd es -> do
            n <- lookupConCount sig d
            let tag = natToInt i
            if tag < 0 || tag >= n
                then failGen ("constructor tag " ++ show tag ++ " out of range for datatype with " ++ show n ++ " constructors")
                else do
                    (primBinds, appliedArgs) <- lowerSlots env slotOrd es
                    conBody <- buildScottCon tag n appliedArgs
                    pure (foldr wrapPrim conBody primBinds)
        RCase scrut alts -> do
            scrut' <- go env scrut
            alts' <- mapM (go env) alts
            pure (foldl' LApp scrut' alts')
        RCaseR scrut alts -> do
            scrut' <- go env scrut
            alts' <- mapM (go env) alts
            pure (LApp (foldl' LApp scrut' alts') (LComb CI))
        RLit l -> pure (lowerPrimLit l)
        RCaseLit scrut keys arms def -> do
            scrut' <- go env scrut
            x <- freshVar
            let env' = LVar x : env
            arms' <- mapM (go env') arms
            def' <- go env' def
            let body =
                    if null keys
                        then LApp (LApp (LPrim "seq") (LVar x)) def'
                        else buildLitChain (LVar x) keys arms' def'
            pure (LApp (LLam x body) scrut')
        RAbsurd -> pure (LComb CI)

    lookupEnv :: Int -> [LamExpr] -> Gen LamExpr
    lookupEnv idx xs = case drop idx xs of
        (v : _) -> pure v
        [] -> failGen ("unbound de Bruijn variable #" ++ show idx)

    lowerSlots :: [LamExpr] -> [SlotTag] -> [RTerm] -> Gen ([(Int, LamExpr)], [LamExpr])
    lowerSlots _ [] _ = pure ([], [])
    lowerSlots env (tag : rest) es = case tag of
        TagTy -> addArg (LComb CI) <$> lowerSlots env rest es
        TagTyK -> addArg (LComb CI) <$> lowerSlots env rest es
        TagTyArr -> addArg (LComb CI) <$> lowerSlots env rest es
        TagCo -> addArg (LComb CI) <$> lowerSlots env rest es
        TagPrim -> case es of
            [] -> pure ([], [])
            (e : es') -> do
                e' <- go env e
                p <- freshVar
                u <- freshVar
                (ps, args) <- lowerSlots env rest es'
                pure ((p, e') : ps, LLam u (LVar p) : args)
        TagTm -> case es of
            [] -> pure ([], [])
            (e : es') -> do
                e' <- go env e
                addArg e' <$> lowerSlots env rest es'
        TagRet -> case es of
            [] -> pure ([], [])
            (e : es') -> do
                e' <- go env e
                addArg e' <$> lowerSlots env rest es'

    addArg :: LamExpr -> (a, [LamExpr]) -> (a, [LamExpr])
    addArg a (ps, args) = (ps, a : args)

    wrapPrim :: (Int, LamExpr) -> LamExpr -> LamExpr
    wrapPrim (p, e') body =
        LApp (LLam p (LApp (LApp (LPrim "seq") (LVar p)) body)) e'

    buildLitChain :: LamExpr -> [Prim.PrimLit] -> [LamExpr] -> LamExpr -> LamExpr
    buildLitChain _ [] _ def' = def'
    buildLitChain _ _ [] def' = def'
    buildLitChain x (k : ks) (a : as) def' =
        let cond = LApp (LApp (LPrim "==") (lowerPrimLit k)) x
            rest = buildLitChain x ks as def'
         in LApp (LApp cond rest) a

-- | Look up the constructor count for an 'RCon' datatype index.
lookupConCount :: Sig -> Nat -> Gen Int
lookupConCount _ Zero = pure 2
lookupConCount sig (Succ d) =
    let idx = natToInt d
     in case drop idx sig of
            (MkDecl _ cs : _) -> pure (length cs)
            (MkNewDecl _ _ : _) -> failGen ("runtime constructor on newtype declaration #" ++ show idx)
            (MkFamilyDecl _ _ _ : _) -> failGen ("runtime constructor on family declaration #" ++ show idx)
            [] -> failGen ("datatype declaration #" ++ show idx ++ " out of range")

-- | Lower a 'Prim.PrimLit' into a 'LamExpr' leaf.
lowerPrimLit :: Prim.PrimLit -> LamExpr
lowerPrimLit lit = case lit of
    Prim.LInt _ -> LInt (litInteger lit)
    Prim.LWord _ -> LInt (litInteger lit)
    Prim.LChar (CodePoint _) ->
        let cp = litInteger lit
         in if cp >= 0 && cp <= 0x10ffff
                then LChar (toEnum (fromInteger cp))
                else LInt cp
    Prim.LFloat (Bits32 _) -> LFloat (fromInteger (litInteger lit))
    Prim.LDouble (Bits64 _) -> LDouble (fromInteger (litInteger lit))
    Prim.LBigNat _ -> LBigNat (litInteger lit)

-- | Build a Scott constructor application matching MicroHs constructor combinators.
buildScottCon :: Int -> Int -> [LamExpr] -> Gen LamExpr
buildScottCon tag n args = case (tag, n, args) of
    (0, 1, []) -> pure (LComb CI)
    (0, 1, [a0]) -> pure (LApp (LComb CU) a0)
    (0, 1, [a0, a1]) -> pure (LApp (LApp (LComb CP) a0) a1)
    (0, 2, []) -> pure (LComb CK)
    (1, 2, []) -> pure (LComb CA)
    (1, 2, [a0]) -> pure (LApp (LComb CJ) a0)
    (1, 2, [a0, a1]) -> pure (LApp (LApp (LComb CO) a0) a1)
    (0, 3, []) -> pure (LComb CK2)
    (0, 4, []) -> pure (LComb CK3)
    (0, 5, []) -> pure (LComb CK4)
    _ -> do
        fs <- mapM (const freshVar) [0 .. n - 1]
        case drop tag fs of
            (chosen : _) ->
                let body = foldl' LApp (LVar chosen) args
                 in pure (foldr LLam body fs)
            [] -> failGen ("constructor tag " ++ show tag ++ " out of range for arity " ++ show n)

-- ---------------------------------------------------------------------------
-- Turner / MicroHs bracket abstraction (matching MicroHs.Abstract)
-- ---------------------------------------------------------------------------

-- | Compile a closed 'LamExpr' to a MicroHs 'CombExpr' via optimized bracket abstraction.
compileOpt :: LamExpr -> Either String CombExpr
compileOpt = lamToComb . improveT . compileExp

compileExp :: LamExpr -> LamExpr
compileExp = \case
    LApp f a -> LApp (compileExp f) (compileExp a)
    LLam x a -> abstract x a
    e -> e

abstract :: Int -> LamExpr -> LamExpr
abstract x = \case
    LVar y -> if x == y then LComb CI else aK (LVar y)
    LApp f a -> aS (abstract x f) (abstract x a)
    LLam y e -> abstract x (abstract y e)
    leaf -> aK leaf

aK :: LamExpr -> LamExpr
aK = LApp (LComb CK)

aS :: LamExpr -> LamExpr -> LamExpr
aS (LComb CK) _ = LComb CI
aS (LApp (LComb CK) e1) (LApp (LComb CK) e2) = aK (LApp e1 e2)
aS (LApp (LComb CK) e1) (LComb CI) = e1
aS (LApp (LComb CK) e1) a2 = aB e1 a2
aS a1 (LApp (LComb CK) e2) = aC a1 e2
aS (LApp (LApp (LComb CB) e1) e2) a2 = aS' e1 e2 a2
aS a1 a2 = LApp (LApp (LComb CS) a1) a2

aC :: LamExpr -> LamExpr -> LamExpr
aC (LApp (LApp (LComb CB) e1) e2) e3 = aC' e1 e2 e3
aC (LApp (LApp (LComb CC) (LComb CI)) e2) e3 = LApp (LApp (LComb CP) e2) e3
aC a1 a2 = LApp (LApp (LComb CC) a1) a2

aB :: LamExpr -> LamExpr -> LamExpr
aB (LApp (LComb CB) (LComb CK)) (LComb CP) = LComb CO
aB (LComb CY) (LApp (LApp (LComb CB) (LComb CK)) e) = e
aB (LComb CC) (LApp (LComb CC) (LComb CI)) = LComb CP
aB (LComb CI) a2 = a2
aB a1 a2 = LApp (LApp (LComb CB) a1) a2

aS' :: LamExpr -> LamExpr -> LamExpr -> LamExpr
aS' e1 e2 e3 = LApp (LApp (LApp (LComb CS') e1) e2) e3

aC' :: LamExpr -> LamExpr -> LamExpr -> LamExpr
aC' e1 e2 e3 = LApp (LApp (LApp (LComb CC') e1) e2) e3

improveT :: LamExpr -> LamExpr
improveT (LApp f a) =
    case (improveT f, improveT a) of
        (LComb CK, LComb CI) -> LComb CA
        (LComb CB, LComb CK) -> LComb CZ
        (LComb CC, LComb CI) -> LComb CU
        (LComb CB, LComb CB) -> LComb CB'
        (LComb CC, LComb CC) -> LComb CR
        (LComb CC', LComb CB) -> LComb CC'B
        (LComb CZ, LComb CK) -> LComb CK2
        (LComb CZ, LComb CU) -> LComb CJ
        (LComb CZ, LComb CK2) -> LComb CK3
        (LComb CZ, LComb CK3) -> LComb CK4
        (LComb CY, LApp (LComb CK) e) -> e
        (LComb CK, LApp (LComb CK) x) -> LApp (LComb CK2) x
        (LComb CK, LApp (LComb CK2) x) -> LApp (LComb CK3) x
        (LComb CK, LApp (LComb CK3) x) -> LApp (LComb CK4) x
        (ff, aa) -> LApp ff aa
improveT e = e

lamToComb :: LamExpr -> Either String CombExpr
lamToComb = \case
    LVar x -> Left ("residual local variable v" ++ show x ++ " after bracket abstraction")
    LLam x _ -> Left ("residual lambda v" ++ show x ++ " after bracket abstraction")
    LGlobal s -> Right (CVar s)
    LApp f a -> CApp <$> lamToComb f <*> lamToComb a
    LComb op -> Right (CComb op)
    LInt n -> Right (CInt n)
    LChar c -> Right (CChar c)
    LPrim s -> Right (CPrim s)
    LFloat w -> Right (CFloat w)
    LDouble w -> Right (CDouble w)
    LBigNat n -> Right (CBigNat n)

-- | Compile a closed 'RTerm' directly to a MicroHs 'CombExpr'.
compileRTerm :: Sig -> RTerm -> Either String CombExpr
compileRTerm sig rt = rtermToLambda sig rt >>= compileOpt

-- | Convert a kernel 'KComb.CombOp' to the host 'CombOp' without recompilation.
fromKernelCombOp :: KComb.CombOp -> CombOp
fromKernelCombOp = \case
    KComb.CS -> CS
    KComb.CK -> CK
    KComb.CI -> CI
    KComb.CB -> CB
    KComb.CC -> CC
    KComb.CS' -> CS'
    KComb.CB' -> CB'
    KComb.CC' -> CC'
    KComb.CC'B -> CC'B
    KComb.CA -> CA
    KComb.CU -> CU
    KComb.CZ -> CZ
    KComb.CP -> CP
    KComb.CR -> CR
    KComb.CO -> CO
    KComb.CK2 -> CK2
    KComb.CK3 -> CK3
    KComb.CK4 -> CK4
    KComb.CJ -> CJ
    KComb.CY -> CY

{- | Convert a closed kernel 'KComb.CombTerm' (from 'DHCore.Dep.Comb.compileMhs')
1-to-1 into a host 'CombExpr', rejecting residual free variables or test probes.
-}
fromKernelCombTerm :: KComb.CombTerm -> Either String CombExpr
fromKernelCombTerm = \case
    KComb.CComb op -> Right (CComb (fromKernelCombOp op))
    KComb.CApp f a -> CApp <$> fromKernelCombTerm f <*> fromKernelCombTerm a
    KComb.CVar k -> Left ("residual free de Bruijn variable #" ++ show (natToInt k) ++ " in verified CombTerm")
    KComb.CProbe k -> Left ("unexpected probe #" ++ show (natToInt k) ++ " in verified CombTerm")

-- ---------------------------------------------------------------------------
-- Compiling a verified entry from CheckedEnv
-- ---------------------------------------------------------------------------

{- | Compile a named verified entry from a validated 'CheckedEnv'.

Returns both the pruned named 'CombModule' (preserving sharing across top-level
verified bindings) and the closed 'RTerm' (matching 'evalInCheckedEnv' for
differential cross-checking against 'DHCore.Dep.EraseThm.Step.evalRTerm').
-}
compileCheckedEntry :: CheckedEnv -> String -> Either String (CombModule, RTerm)
compileCheckedEntry env targetName = do
    let sig = checkedEnvSig env
        entries = checkedEnvEntries env
    (defsRev, assumedNames, _finalEnv, _prefixRev, mFound) <-
        foldM (stepEntry sig) ([], Set.empty, [], [], Nothing) entries
    (rootDefName, prefixEntries, targetEntry) <- case mFound of
        Nothing -> Left ("entry not found in verified bindings: " ++ targetName)
        Just res -> Right res
    let allDefs = reverse defsRev
        rawMod = CombModule rootDefName allDefs
    prunedDefs <- reachableCombDefsWithAssumed assumedNames rawMod
    closedRTerm <- closeEntryRTerm prefixEntries targetEntry
    pure (CombModule rootDefName prunedDefs, closedRTerm)
  where
    stepEntry sig (defsRev, assumed, lamEnv, prefixRev, found) ce = do
        let name = ceName ce
            defName = uniqueName name (map fst defsRev)
            nextFound target =
                if name == targetName
                    then Just (defName, reverse prefixRev, target)
                    else found
        case ceStatus ce of
            OhsSkipped -> Right (defsRev, assumed, lamEnv, prefixRev, found)
            OhsAssumed ->
                let env' = LGlobal defName : lamEnv
                 in Right (defsRev, Set.insert defName assumed, env', ce : prefixRev, found)
            OhsVerified -> case ceBody ce of
                Nothing -> Left ("verified binding missing body: " ++ name)
                Just body -> do
                    comb <- rtermToLambdaWithEnv sig lamEnv (eraseTerm body) >>= compileOpt
                    let defsRev' = (defName, comb) : defsRev
                        env' = LGlobal defName : lamEnv
                    Right (defsRev', assumed, env', ce : prefixRev, nextFound ce)
            OhsTransparent -> case ceBody ce of
                Nothing -> Left ("transparent binding missing body: " ++ name)
                Just body -> do
                    comb <- rtermToLambdaWithEnv sig lamEnv (eraseTerm body) >>= compileOpt
                    let defsRev' = (defName, comb) : defsRev
                        env' = LComb CI : LGlobal defName : lamEnv
                    Right (defsRev', assumed, env', ce : prefixRev, nextFound ce)

    uniqueName base used
        | base `notElem` used = base
        | otherwise = pick 1
      where
        pick :: Int -> String
        pick !k =
            let cand = base ++ "$" ++ show k
             in if cand `elem` used then pick (k + 1) else cand

    closeEntryRTerm :: [CheckedEntry] -> CheckedEntry -> Either String RTerm
    closeEntryRTerm prefix target = case ceBody target of
        Nothing -> Left ("entry missing body: " ++ ceName target)
        Just body -> Right (foldl' wrapStep (eraseTerm body) (reverse prefix))
      where
        wrapStep acc ce = case ceStatus ce of
            OhsSkipped -> acc
            OhsAssumed -> RLet RAbsurd acc
            OhsVerified -> case ceBody ce of
                Nothing -> RLet RAbsurd acc
                Just ex -> RLet (eraseTerm ex) acc
            OhsTransparent -> case ceBody ce of
                Nothing -> RCoApp (RApp (RLam (RCoLam acc)) RAbsurd)
                Just ex -> RCoApp (RApp (RLam (RCoLam acc)) (eraseTerm ex))

-- ---------------------------------------------------------------------------
-- Reachability, pruning, and DAG flattening
-- ---------------------------------------------------------------------------

-- | Collect free definition references in left-to-right order.
combFreeVars :: CombExpr -> [String]
combFreeVars = go []
  where
    go acc (CVar s) = s : acc
    go acc (CApp f a) = go (go acc a) f
    go acc _ = acc

-- | Prune a 'CombModule' to definitions reachable from 'cmRoot' in dependency order.
reachableCombDefs :: CombModule -> Either String [(String, CombExpr)]
reachableCombDefs = reachableCombDefsWithAssumed Set.empty

reachableCombDefsWithAssumed :: Set.Set String -> CombModule -> Either String [(String, CombExpr)]
reachableCombDefsWithAssumed assumed (CombModule root defs) = do
    let defMap = Map.fromList defs
    (_, revOrder) <- dfs defMap Set.empty [] root
    pure (reverse revOrder)
  where
    dfs defMap visited acc name
        | Set.member name visited = Right (visited, acc)
        | Set.member name assumed = Left ("entry depends on assumed binding: " ++ name)
        | otherwise = case Map.lookup name defMap of
            Nothing -> Left ("undefined combinator definition: " ++ name)
            Just body -> do
                let visited1 = Set.insert name visited
                (visited2, acc1) <- foldM (\(v, a) dep -> dfs defMap v a dep) (visited1, acc) (combFreeVars body)
                Right (visited2, (name, body) : acc1)

{- | Flatten a 'CombModule' into one closed 'CombExpr'.

Definitions used once inline directly. Definitions used two or more times bind
once via @(\d. rest) def@ so repeated references share structure instead of
duplicating subtrees exponentially.
-}
flattenCombModule :: CombModule -> Either String CombExpr
flattenCombModule cm = do
    ordered <- reachableCombDefs cm
    let defMap = Map.fromList ordered
        counts = countUses ordered
    go counts defMap [] ordered
  where
    countUses :: [(String, CombExpr)] -> Map.Map String Int
    countUses =
        foldl'
            (\m (_, body) -> foldl' (\acc v -> Map.insertWith (+) v 1 acc) m (combFreeVars body))
            (Map.singleton (cmRoot cm) 1)

    go :: Map.Map String Int -> Map.Map String CombExpr -> [(String, CombExpr)] -> [(String, CombExpr)] -> Either String CombExpr
    go _ _ _ [] = Left ("empty combinator module for root " ++ cmRoot cm)
    go counts defMap inlined [(name, body)]
        | name == cmRoot cm = closeSelfRec name (substInlined (Map.fromList inlined) body)
        | otherwise = go counts defMap inlined []
    go counts defMap inlined ((name, body) : rest) = do
        body' <- closeSelfRec name (substInlined (Map.fromList inlined) body)
        let uses = Map.findWithDefault 0 name counts
        if uses <= 1
            then go counts defMap ((name, body') : inlined) rest
            else do
                restComb <- go counts defMap inlined rest
                let restLam = combToLamWithBound name 0 restComb
                    wrapped = LApp (LLam 0 restLam) (combToLamNoBound body')
                compileOpt wrapped

    closeSelfRec :: String -> CombExpr -> Either String CombExpr
    closeSelfRec name expr
        | name `elem` combFreeVars expr =
            compileOpt (LApp (LComb CY) (LLam 0 (combToLamWithBound name 0 expr)))
        | otherwise = Right expr

    substInlined :: Map.Map String CombExpr -> CombExpr -> CombExpr
    substInlined m = \case
        CVar s -> Map.findWithDefault (CVar s) s m
        CApp f a -> CApp (substInlined m f) (substInlined m a)
        e -> e

    combToLamWithBound :: String -> Int -> CombExpr -> LamExpr
    combToLamWithBound target vid = \case
        CVar s
            | s == target -> LVar vid
            | otherwise -> LGlobal s
        CApp f a -> LApp (combToLamWithBound target vid f) (combToLamWithBound target vid a)
        CComb op -> LComb op
        CInt n -> LInt n
        CChar c -> LChar c
        CPrim s -> LPrim s
        CFloat w -> LFloat w
        CDouble w -> LDouble w
        CBigNat n -> LBigNat n

    combToLamNoBound :: CombExpr -> LamExpr
    combToLamNoBound = \case
        CVar s -> LGlobal s
        CApp f a -> LApp (combToLamNoBound f) (combToLamNoBound a)
        CComb op -> LComb op
        CInt n -> LInt n
        CChar c -> LChar c
        CPrim s -> LPrim s
        CFloat w -> LFloat w
        CDouble w -> LDouble w
        CBigNat n -> LBigNat n

-- ---------------------------------------------------------------------------
-- MicroHs .comb (v8.4) emission
-- ---------------------------------------------------------------------------

-- | Emit a 'CombModule' in MicroHs @.comb@ (@v8.4@) format.
emitCombV84 :: CombModule -> Either String String
emitCombV84 cm = emitCombV84WithWrapper id cm

-- | Emit a 'CombModule' wrapped in @IO.print (fp2p IO.stdout) <root>@ for @mhseval@.
emitCombV84Print :: CombModule -> Either String String
emitCombV84Print =
    emitCombV84WithWrapper
        (\rootRef -> CApp (CApp (CPrim "IO.print") (CApp (CPrim "fp2p") (CPrim "IO.stdout"))) rootRef)

-- | Emit a single closed 'CombExpr' in MicroHs @.comb@ (@v8.4@) format.
emitCombV84Expr :: String -> CombExpr -> Either String String
emitCombV84Expr name expr = emitCombV84 (CombModule name [(name, expr)])

-- | Emit a single closed 'CombExpr' wrapped in @IO.print (fp2p IO.stdout) <root>@ for @mhseval@.
emitCombV84PrintExpr :: String -> CombExpr -> Either String String
emitCombV84PrintExpr name expr = emitCombV84Print (CombModule name [(name, expr)])

emitCombV84WithWrapper :: (CombExpr -> CombExpr) -> CombModule -> Either String String
emitCombV84WithWrapper wrapRoot cm = do
    ordered <- reachableCombDefs cm
    let numbered = zip [0 :: Int ..] ordered
        labelMap = Map.fromList [(name, idx) | (idx, (name, _)) <- numbered]
        renameExpr = \case
            CVar s -> case Map.lookup s labelMap of
                Just idx -> CVar ("_" ++ show idx)
                Nothing -> CVar s
            CApp f a -> CApp (renameExpr f) (renameExpr a)
            e -> e
        renamedDefs = [(idx, renameExpr body) | (idx, (_, body)) <- numbered]
        rootIdx = Map.findWithDefault 0 (cmRoot cm) labelMap
        rootExpr = wrapRoot (CVar ("_" ++ show rootIdx))
        defShow (idx, expr) rest =
            ("A " ++) . showCombP expr . ((":" ++ show idx ++ " @\n") ++) . rest . ("@" ++)
        bodyShow = foldr defShow (showCombP rootExpr) renamedDefs
    pure ("v8.4\n" ++ show (length renamedDefs) ++ "\n" ++ bodyShow " }")

showCombP :: CombExpr -> ShowS
showCombP = \case
    CComb op -> (combOpName op ++) . (' ' :)
    CVar s -> (s ++) . (' ' :)
    CApp f a -> showCombP f . showCombP a . ('@' :)
    CInt n -> ('#' :) . shows n . (' ' :)
    CChar c -> ('#' :) . shows (ord c) . (' ' :)
    CPrim s -> (s ++) . (' ' :)
    CFloat w -> ("&&" ++) . shows (castWord32ToFloat w) . (' ' :)
    CDouble w -> ('&' :) . shows (castWord64ToDouble w) . (' ' :)
    CBigNat n -> ('%' :) . shows n . ("\" " ++)

-- ---------------------------------------------------------------------------
-- Combinate JSON closure emission (matching MicroHs.ExpPrint.entryJSON)
-- ---------------------------------------------------------------------------

-- | Emit a pruned 'CombModule' as a Combinate-compatible JSON closure.
emitCombinateJson :: CombModule -> Either String String
emitCombinateJson cm = do
    ordered <- reachableCombDefs cm
    let bodyShow =
            ("{\"status\":\"ok\",\"root\":" ++)
                . jsonString (cmRoot cm)
                . (",\"defs\":[" ++)
                . jsonList (map defJson ordered)
                . ("]}" ++)
    pure (bodyShow "")
  where
    defJson (name, expr) =
        ("{\"name\":" ++)
            . jsonString name
            . (",\"body\":" ++)
            . combJson expr
            . ('}' :)

combJson :: CombExpr -> ShowS
combJson = \case
    CVar s -> ("{\"var\":" ++) . jsonString s . ('}' :)
    CApp f a -> ("{\"app\":[" ++) . combJson f . (',' :) . combJson a . ("]}" ++)
    CComb op -> ("{\"prim\":" ++) . jsonString (combOpName op) . ('}' :)
    CPrim s -> ("{\"prim\":" ++) . jsonString s . ('}' :)
    CInt n
        | n >= -9007199254740991 && n <= 9007199254740991 ->
            ("{\"int\":" ++) . shows n . ('}' :)
        | otherwise ->
            ("{\"integer\":" ++) . jsonString (show n) . ('}' :)
    CChar c -> ("{\"char\":" ++) . jsonString [c] . ('}' :)
    CFloat w ->
        let f = castWord32ToFloat w
         in if isNaN f || isInfinite f
                then ("{\"prim\":" ++) . jsonString ("float:" ++ show w) . ('}' :)
                else ("{\"float\":" ++) . shows f . ('}' :)
    CDouble w ->
        let d = castWord64ToDouble w
         in if isNaN d || isInfinite d
                then ("{\"prim\":" ++) . jsonString ("double:" ++ show w) . ('}' :)
                else ("{\"double\":" ++) . shows d . ('}' :)
    CBigNat n -> ("{\"integer\":" ++) . jsonString (show n) . ('}' :)

jsonList :: [ShowS] -> ShowS
jsonList [] = id
jsonList [x] = x
jsonList (x : xs) = x . (',' :) . jsonList xs

jsonString :: String -> ShowS
jsonString s rest = '"' : foldr jsonChar ('"' : rest) s
  where
    jsonChar c r = case c of
        '"' -> '\\' : '"' : r
        '\\' -> '\\' : '\\' : r
        '\n' -> '\\' : 'n' : r
        '\r' -> '\\' : 'r' : r
        '\t' -> '\\' : 't' : r
        '\b' -> '\\' : 'b' : r
        '\f' -> '\\' : 'f' : r
        _
            | c >= '\x20' && c <= '\x7e' -> c : r
            | ord c <= 0xffff -> uEsc (ord c) r
            | otherwise ->
                let n = ord c - 0x10000
                 in uEsc (0xd800 + n `div` 0x400) (uEsc (0xdc00 + n `rem` 0x400) r)
    uEsc n r = '\\' : 'u' : hex4 n r
    hex4 n r = hd 4096 : hd 256 : hd 16 : hd 1 : r
      where
        hd d = "0123456789abcdef" !! ((n `div` d) `rem` 16)

-- ---------------------------------------------------------------------------
-- Call-by-need combinator graph evaluator (ST)
-- ---------------------------------------------------------------------------

data CNode s
    = CNComb !CombOp
    | CNPrim !String
    | CNInt !Integer
    | CNChar !Char
    | CNFloat !Word32
    | CNDouble !Word64
    | CNBigNat !Integer
    | CNProbe !Int
    | CNApp !(STRef s (CNode s)) !(STRef s (CNode s))
    | CNInd !(STRef s (CNode s))

type CRef s = STRef s (CNode s)

buildCombGraph :: CombModule -> ST s (Either String (CRef s))
buildCombGraph cm = case reachableCombDefs cm of
    Left err -> pure (Left err)
    Right ordered -> do
        placeholders <- mapM (\(name, _) -> do r <- newSTRef (CNPrim ("uninit:" ++ name)); pure (name, r)) ordered
        let refMap = Map.fromList placeholders
        mapM_
            ( \(name, body) -> do
                nodeRef <- allocExpr refMap body
                case Map.lookup name refMap of
                    Just cell -> writeSTRef cell (CNInd nodeRef)
                    Nothing -> pure ()
            )
            ordered
        case Map.lookup (cmRoot cm) refMap of
            Nothing -> pure (Left ("missing root definition: " ++ cmRoot cm))
            Just rootRef -> pure (Right rootRef)

allocExpr :: Map.Map String (CRef s) -> CombExpr -> ST s (CRef s)
allocExpr refMap = go
  where
    go = \case
        CComb op -> newSTRef (CNComb op)
        CVar s -> case Map.lookup s refMap of
            Just r -> pure r
            Nothing -> newSTRef (CNPrim ("unbound:" ++ s))
        CApp f a -> do
            rf <- go f
            ra <- go a
            newSTRef (CNApp rf ra)
        CInt n -> newSTRef (CNInt n)
        CChar c -> newSTRef (CNChar c)
        CPrim s -> newSTRef (CNPrim s)
        CFloat w -> newSTRef (CNFloat w)
        CDouble w -> newSTRef (CNDouble w)
        CBigNat n -> newSTRef (CNBigNat n)

chaseC :: CRef s -> ST s (CRef s)
chaseC r =
    readSTRef r >>= \case
        CNInd next -> do
            target <- chaseC next
            writeSTRef r (CNInd target)
            pure target
        _ -> pure r

mkCApp :: CRef s -> CRef s -> ST s (CRef s)
mkCApp f a = newSTRef (CNApp f a)

-- | Reduce a combinator graph node to WHNF using call-by-need in-place updates.
whnfComb :: Int -> CRef s -> ST s (Either String (CRef s, Int))
whnfComb maxFuel startRef = go 0 startRef []
  where
    spineRoot :: CRef s -> [(CRef s, CRef s)] -> CRef s
    spineRoot cur [] = cur
    spineRoot _ [(r, _)] = r
    spineRoot cur (_ : xs) = spineRoot cur xs

    go :: Int -> CRef s -> [(CRef s, CRef s)] -> ST s (Either String (CRef s, Int))
    go !steps ref spine
        | steps >= maxFuel = pure (Left ("combinator evaluator ran out of fuel (" ++ show maxFuel ++ " steps)"))
        | otherwise = do
            cur <- chaseC ref
            node <- readSTRef cur
            case node of
                CNApp f a -> go steps f ((cur, a) : spine)
                CNComb op -> reduceComb steps cur op spine
                CNPrim p -> reducePrim steps cur p spine
                _ -> pure (Right (spineRoot cur spine, steps))

    reduceComb :: Int -> CRef s -> CombOp -> [(CRef s, CRef s)] -> ST s (Either String (CRef s, Int))
    reduceComb !steps cur op spine = case (op, spine) of
        (CI, (r0, x) : rest) -> do
            writeSTRef r0 (CNInd x)
            go (steps + 1) x rest
        (CY, (r0, x) : rest) -> do
            writeSTRef r0 (CNApp x r0)
            go (steps + 1) r0 rest
        (CK, (_, x) : (r1, _) : rest) -> do
            writeSTRef r1 (CNInd x)
            go (steps + 1) x rest
        (CA, _ : (r1, y) : rest) -> do
            writeSTRef r1 (CNInd y)
            go (steps + 1) y rest
        (CU, (_, x) : (r1, y) : rest) -> do
            writeSTRef r1 (CNApp y x)
            go (steps + 1) r1 rest
        (CS, (_, x) : (_, y) : (r2, z) : rest) -> do
            xz <- mkCApp x z
            yz <- mkCApp y z
            writeSTRef r2 (CNApp xz yz)
            go (steps + 1) r2 rest
        (CB, (_, x) : (_, y) : (r2, z) : rest) -> do
            yz <- mkCApp y z
            writeSTRef r2 (CNApp x yz)
            go (steps + 1) r2 rest
        (CC, (_, x) : (_, y) : (r2, z) : rest) -> do
            xz <- mkCApp x z
            writeSTRef r2 (CNApp xz y)
            go (steps + 1) r2 rest
        (CZ, (_, x) : (_, y) : (r2, _) : rest) -> do
            writeSTRef r2 (CNApp x y)
            go (steps + 1) r2 rest
        (CP, (_, x) : (_, y) : (r2, z) : rest) -> do
            zx <- mkCApp z x
            writeSTRef r2 (CNApp zx y)
            go (steps + 1) r2 rest
        (CR, (_, x) : (_, y) : (r2, z) : rest) -> do
            yz <- mkCApp y z
            writeSTRef r2 (CNApp yz x)
            go (steps + 1) r2 rest
        (CJ, (_, x) : (_, _) : (r2, z) : rest) -> do
            writeSTRef r2 (CNApp z x)
            go (steps + 1) r2 rest
        (CK2, (_, x) : (_, _) : (r2, _) : rest) -> do
            writeSTRef r2 (CNInd x)
            go (steps + 1) x rest
        (CS', (_, x) : (_, y) : (_, z) : (r3, w) : rest) -> do
            yw <- mkCApp y w
            zw <- mkCApp z w
            xyw <- mkCApp x yw
            writeSTRef r3 (CNApp xyw zw)
            go (steps + 1) r3 rest
        (CB', (_, x) : (_, y) : (_, z) : (r3, w) : rest) -> do
            xy <- mkCApp x y
            zw <- mkCApp z w
            writeSTRef r3 (CNApp xy zw)
            go (steps + 1) r3 rest
        (CC', (_, x) : (_, y) : (_, z) : (r3, w) : rest) -> do
            yw <- mkCApp y w
            xyw <- mkCApp x yw
            writeSTRef r3 (CNApp xyw z)
            go (steps + 1) r3 rest
        (CC'B, (_, x) : (_, y) : (_, z) : (r3, w) : rest) -> do
            xz <- mkCApp x z
            yw <- mkCApp y w
            writeSTRef r3 (CNApp xz yw)
            go (steps + 1) r3 rest
        (CO, (_, x) : (_, y) : (_, _) : (r3, w) : rest) -> do
            wx <- mkCApp w x
            writeSTRef r3 (CNApp wx y)
            go (steps + 1) r3 rest
        (CK3, (_, x) : (_, _) : (_, _) : (r3, _) : rest) -> do
            writeSTRef r3 (CNInd x)
            go (steps + 1) x rest
        (CK4, (_, x) : (_, _) : (_, _) : (_, _) : (r4, _) : rest) -> do
            writeSTRef r4 (CNInd x)
            go (steps + 1) x rest
        _ -> pure (Right (spineRoot cur spine, steps))

    reducePrim :: Int -> CRef s -> String -> [(CRef s, CRef s)] -> ST s (Either String (CRef s, Int))
    reducePrim !steps cur p spine = case (p, spine) of
        ("seq", (_, x) : (r1, y) : rest) -> do
            res <- whnfComb (maxFuel - steps) x
            case res of
                Left err -> pure (Left err)
                Right (_, used) -> do
                    writeSTRef r1 (CNInd y)
                    go (steps + used + 1) y rest
        ("==", (_, x) : (r1, y) : rest) -> do
            rx <- whnfComb (maxFuel - steps) x
            case rx of
                Left err -> pure (Left err)
                Right (vx, sx) -> do
                    ry <- whnfComb (maxFuel - steps - sx) y
                    case ry of
                        Left err -> pure (Left err)
                        Right (vy, sy) -> do
                            nx <- readSTRef =<< chaseC vx
                            ny <- readSTRef =<< chaseC vy
                            case eqPrimNode nx ny of
                                Nothing -> pure (Left "primitive (==) applied to non-comparable values")
                                Just eq -> do
                                    writeSTRef r1 (CNComb (if eq then CA else CK))
                                    go (steps + sx + sy + 1) r1 rest
        _ -> pure (Right (spineRoot cur spine, steps))

eqPrimNode :: CNode s -> CNode s -> Maybe Bool
eqPrimNode (CNInt a) (CNInt b) = Just (a == b)
eqPrimNode (CNChar a) (CNChar b) = Just (a == b)
eqPrimNode (CNInt a) (CNChar b) = Just (a == toInteger (ord b))
eqPrimNode (CNChar a) (CNInt b) = Just (toInteger (ord a) == b)
eqPrimNode _ _ = Nothing

unwindC :: CRef s -> ST s (CNode s, [CRef s])
unwindC ref = go ref []
  where
    go r acc = do
        c <- chaseC r
        readSTRef c >>= \case
            CNApp f a -> go f (a : acc)
            n -> pure (n, acc)

-- | Evaluate a 'CombModule' to WHNF and summarize its head value.
evalComb :: Int -> CombModule -> Either String CombEvalResult
evalComb fuel cm = runST $ do
    built <- buildCombGraph cm
    case built of
        Left err -> pure (Left err)
        Right root -> do
            res <- whnfComb fuel root
            case res of
                Left err -> pure (Left err)
                Right (whnfRef, steps) -> do
                    node <- readSTRef =<< chaseC whnfRef
                    let val = case node of
                            CNInt n -> CVInt n
                            CNChar c -> CVChar c
                            CNFloat w -> CVFloat w
                            CNDouble w -> CVDouble w
                            CNBigNat n -> CVBigNat n
                            CNComb op -> CVWhnf (combOpName op)
                            CNPrim s -> CVWhnf s
                            CNProbe k -> CVWhnf ("$" ++ show k)
                            CNApp{} -> CVWhnf "<closure>"
                            CNInd{} -> CVWhnf "<ind>"
                    pure (Right (CombEvalResult steps val))

-- | Evaluate a single closed 'CombExpr'.
evalCombExpr :: Int -> CombExpr -> Either String CombEvalResult
evalCombExpr fuel expr = evalComb fuel (CombModule "main" [("main", expr)])

-- | Probe a 'CombModule' as a Scott-encoded 'Bool' (@False = K@, @True = A@).
readCombBool :: Int -> CombModule -> Either String (Maybe Bool, Int)
readCombBool fuel cm = runST $ do
    built <- buildCombGraph cm
    case built of
        Left err -> pure (Left err)
        Right root -> probeCombBool fuel root

probeCombBool :: Int -> CRef s -> ST s (Either String (Maybe Bool, Int))
probeCombBool fuel root = do
    p0 <- newSTRef (CNProbe 0)
    p1 <- newSTRef (CNProbe 1)
    e1 <- mkCApp root p0
    e2 <- mkCApp e1 p1
    whnfComb fuel e2 >>= \case
        Left err -> pure (Left err)
        Right (v, steps) -> do
            (hd, args) <- unwindC v
            case (hd, args) of
                (CNProbe 0, []) -> pure (Right (Just False, steps))
                (CNProbe 1, []) -> pure (Right (Just True, steps))
                _ -> pure (Right (Nothing, steps))

-- | Probe a 'CombModule' as a Scott-encoded Peano 'Nat' (@Z = K@, @S n = J n@).
readCombNat :: Int -> CombModule -> Either String (Maybe Int, Int)
readCombNat fuel cm = runST $ do
    built <- buildCombGraph cm
    case built of
        Left err -> pure (Left err)
        Right root -> probeCombNat fuel root

probeCombNat :: Int -> CRef s -> ST s (Either String (Maybe Int, Int))
probeCombNat totalFuel = go 0 0
  where
    go !k !steps cur
        | steps >= totalFuel = pure (Left "Scott Nat readout ran out of fuel")
        | otherwise = do
            p0 <- newSTRef (CNProbe 0)
            p1 <- newSTRef (CNProbe 1)
            e1 <- mkCApp cur p0
            e2 <- mkCApp e1 p1
            whnfComb (totalFuel - steps) e2 >>= \case
                Left err -> pure (Left err)
                Right (v, used) -> do
                    let steps' = steps + used
                    (hd, args) <- unwindC v
                    case (hd, args) of
                        (CNProbe 0, []) -> pure (Right (Just k, steps'))
                        (CNProbe 1, [predRef]) -> go (k + 1) steps' predRef
                        _ -> pure (Right (Nothing, steps'))

-- | Probe a 'CombModule' as an @n@-constructor Scott datatype, returning tag and arity.
readCombCon :: Int -> Int -> CombModule -> Either String (Maybe (Int, Int), Int)
readCombCon fuel nCons cm = runST $ do
    built <- buildCombGraph cm
    case built of
        Left err -> pure (Left err)
        Right root ->
            probeCombCon fuel nCons root >>= \case
                Left err -> pure (Left err)
                Right (Nothing, steps) -> pure (Right (Nothing, steps))
                Right (Just (tag, args), steps) -> pure (Right (Just (tag, length args), steps))

probeCombCon :: Int -> Int -> CRef s -> ST s (Either String (Maybe (Int, [CRef s]), Int))
probeCombCon fuel nCons root
    | nCons <= 0 = pure (Right (Nothing, 0))
    | otherwise = do
        probes <- mapM (newSTRef . CNProbe) [0 .. nCons - 1]
        applied <- foldM mkCApp root probes
        whnfComb fuel applied >>= \case
            Left err -> pure (Left err)
            Right (v, steps) -> do
                (hd, args) <- unwindC v
                case hd of
                    CNProbe tag | tag >= 0 && tag < nCons -> pure (Right (Just (tag, args), steps))
                    _ -> pure (Right (Nothing, steps))

{- | Check whether a 'CombModule' reduces to the same observable constructor or
literal value as a reference 'RTerm' value produced by 'evalRTerm'.
-}
matchCombRTerm :: Int -> Sig -> CombModule -> RTerm -> Either String (Bool, Int)
matchCombRTerm fuel sig cm expected = runST $ do
    built <- buildCombGraph cm
    case built of
        Left err -> pure (Left err)
        Right root -> matchNode fuel 0 root expected
  where
    rtermFuel :: Nat
    rtermFuel = goNat 10000 Zero
      where
        goNat :: Int -> Nat -> Nat
        goNat 0 acc = acc
        goNat !k acc = goNat (k - 1) (Succ acc)

    matchNode :: Int -> Int -> CRef s -> RTerm -> ST s (Either String (Bool, Int))
    matchNode remFuel !steps node target = case evalRTerm rtermFuel target of
        Nothing -> pure (Left "reference evalRTerm ran out of fuel on constructor field")
        Just targetWhnf -> case targetWhnf of
            RLit lit ->
                whnfComb remFuel node >>= \case
                    Left err -> pure (Left err)
                    Right (v, used) -> do
                        n <- readSTRef =<< chaseC v
                        pure (Right (matchLitNode n lit, steps + used))
            RCon d i slotOrd es -> case conCountOf sig d of
                Left err -> pure (Left err)
                Right nCons ->
                    probeCombCon remFuel nCons node >>= \case
                        Left err -> pure (Left err)
                        Right (Nothing, used) -> pure (Right (False, steps + used))
                        Right (Just (tag, args), used)
                            | tag /= natToInt i -> pure (Right (False, steps + used))
                            | otherwise -> matchSlots (remFuel - used) (steps + used) slotOrd es args
            _ ->
                whnfComb remFuel node >>= \case
                    Left err -> pure (Left err)
                    Right (_, used) -> pure (Right (True, steps + used))

    matchSlots :: Int -> Int -> [SlotTag] -> [RTerm] -> [CRef s] -> ST s (Either String (Bool, Int))
    matchSlots _ !steps [] _ [] = pure (Right (True, steps))
    matchSlots remFuel !steps (tag : ord') es args = case (tag, es, args) of
        (TagTy, _, _ : args') -> matchSlots remFuel steps ord' es args'
        (TagTyK, _, _ : args') -> matchSlots remFuel steps ord' es args'
        (TagTyArr, _, _ : args') -> matchSlots remFuel steps ord' es args'
        (TagCo, _, _ : args') -> matchSlots remFuel steps ord' es args'
        (TagTm, e : es', a : args') -> do
            matchNode remFuel steps a e >>= \case
                Left err -> pure (Left err)
                Right (False, steps') -> pure (Right (False, steps'))
                Right (True, steps') -> matchSlots (remFuel - (steps' - steps)) steps' ord' es' args'
        (TagRet, e : es', a : args') -> do
            matchNode remFuel steps a e >>= \case
                Left err -> pure (Left err)
                Right (False, steps') -> pure (Right (False, steps'))
                Right (True, steps') -> matchSlots (remFuel - (steps' - steps)) steps' ord' es' args'
        (TagPrim, e : es', a : args') -> do
            dummy <- newSTRef (CNComb CI)
            unwrapped <- mkCApp a dummy
            matchNode remFuel steps unwrapped e >>= \case
                Left err -> pure (Left err)
                Right (False, steps') -> pure (Right (False, steps'))
                Right (True, steps') -> matchSlots (remFuel - (steps' - steps)) steps' ord' es' args'
        _ -> pure (Right (False, steps))
    matchSlots _ !steps _ _ _ = pure (Right (False, steps))

    matchLitNode :: CNode s -> Prim.PrimLit -> Bool
    matchLitNode (CNInt n) lit@(Prim.LInt _) = n == litInteger lit
    matchLitNode (CNInt n) lit@(Prim.LWord _) = n == litInteger lit
    matchLitNode (CNChar c) lit@(Prim.LChar _) = toInteger (ord c) == litInteger lit
    matchLitNode (CNInt n) lit@(Prim.LChar _) = n == litInteger lit
    matchLitNode (CNFloat w) lit@(Prim.LFloat _) = toInteger w == litInteger lit
    matchLitNode (CNDouble w) lit@(Prim.LDouble _) = toInteger w == litInteger lit
    matchLitNode (CNBigNat n) lit@(Prim.LBigNat _) = n == litInteger lit
    matchLitNode _ _ = False

conCountOf :: Sig -> Nat -> Either String Int
conCountOf _ Zero = Right 2
conCountOf sig (Succ d) = case drop (natToInt d) sig of
    (MkDecl _ cs : _) -> Right (length cs)
    _ -> Left ("missing algebraic datatype declaration #" ++ show (natToInt d))
