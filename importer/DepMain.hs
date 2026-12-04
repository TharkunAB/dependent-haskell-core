{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}

{- | Check the Core of a @-XDependentTypes@ module with the second kernel.

Usage: dhcore-import-dep [--no-eval] [--show-assumptions] [-I DIR ...] LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]

The program compiles FILE to Core with the GHC API (with Core Lint, and with
build products in OUTDIR), translates each top-level binding with
"DHCore.DepImport", checks it with the second kernel in the context of the
earlier bindings, and compares the kernel type with the GHC type of the
binder. It then evaluates each closed binding of a datatype
type with the kernel evaluator unless @--no-eval@ is set. It exits with a failure when the kernel
rejects a translated binding or gives it another type.

With @mutate@, the program changes each binding before the check
('mutate'), and exits with a failure when the kernel accepts a changed
binding with the GHC type. This mode tests that the kernel finds errors in
real dependent Core.

With @omit@, the program drops failing (@patError@) alternatives before
translation to exercise omitted-alternative checking.
-}
module Main (main) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, unless, when)
import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (InferredIn (..), checkedRolesOf, synthIn, wfSig)
import DHCore.Dep.Force (derivSize, wfSigSize)
import DHCore.Dep.Fresh (freshFlagE, freshFlagTy)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as I
import DHCore.Dep.Prim (PrimTy (..), UnliftedRep (..), litType)
import DHCore.Dep.Run (FiniteResult (..), evalFinite)
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax (Co (..), ConSpine (..), ExistsFlag (..), Expr (..), Kind (..), MatchFlag (..), RArg (..), RCo (..), RetVis (..), Ty (..), tConSpine, unmatchableTy)
import DHCore.DepImport
import DHCore.DepImport.Family (getFamilyEnv)
import qualified DHCoreHost.BindingScope as Scope
import DHCoreHost.Prim (charLit, intLit)
import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import Data.Nat.Dependent (Nat (..), natToInt)
import qualified Data.Set as Set
import Data.Type.Equality ((:~:) (Refl))
import GHC (CoreModule (..), compileToCoreSimplified, getSession, getSessionDynFlags, runGhc, setSessionDynFlags)
import qualified GHC.Core as Core
import GHC.Core.TyCon (tyConName)
import GHC.Driver.DynFlags (DynFlags (..), GeneralFlag (..), GhcLink (..), ModRenaming (..), PackageArg (..), PackageFlag (..), gopt_set, gopt_unset)
import GHC.Driver.Env (hscEPS, hsc_HPT)
import GHC.Driver.Session (updOptLevel)
import GHC.Types.Id (idName, sourceTableId_maybe)
import GHC.Types.Name (getOccString)
import GHC.Types.TypeEnv (typeEnvIds)
import GHC.Types.Var (Var)
import GHC.Unit.External (eps_PTE)
import GHC.Unit.Home.ModInfo (hm_details)
import GHC.Unit.Home.PackageTable (concatHpt)
import GHC.Unit.Module.ModDetails (md_types)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.FilePath (takeDirectory)

-- | The outcome of one binding.
data Outcome = Passed | Failed | Skipped
    deriving (Eq)

{- | Check the bindings as they are, check changed bindings, run both passes on
one compilation, or check the bindings with the failing alternatives dropped
('omitFailing').
-}
data Mode = Plain | Mutate | Both | Omit
    deriving (Eq)

-- | Read importer options before the positional arguments.
parseFlags :: [String] -> ([FilePath], Bool, Bool, [String])
parseFlags = go [] True False
  where
    go dirs evaluate explain ("-I" : dir : rest) = go (dir : dirs) evaluate explain rest
    go dirs _ explain ("--no-eval" : rest) = go dirs False explain rest
    go dirs evaluate _ ("--show-assumptions" : rest) = go dirs evaluate True rest
    go dirs evaluate explain pos = (reverse dirs, evaluate, explain, pos)

main :: IO ()
main = do
    (incDirs, evaluateValues, explain, posArgs) <- parseFlags <$> getArgs
    (libdir, out, opt, file, mode) <- case posArgs of
        [l, d, o, f] -> pure (l, d, read o, f, Plain)
        [l, d, o, f, "mutate"] -> pure (l, d, read o, f, Mutate)
        [l, d, o, f, "both"] -> pure (l, d, read o, f, Both)
        [l, d, o, f, "omit"] -> pure (l, d, read o, f, Omit)
        _ -> putStrLn "usage: dhcore-import-dep [--no-eval] [--show-assumptions] [-I DIR ...] LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]" >> exitFailure
    let exposePkg p = ExposePackage ("-package " ++ p) (PackageArg p) (ModRenaming True [])
        extraPkgs = map exposePkg ["base", "ghc-experimental", "ghc-internal"]
    -- See "Main" of the first importer for the backend settings.
    (cm, ext, families, target) <- runGhc (Just libdir) $ do
        dflags <- getSessionDynFlags
        let opt0Extra = [Opt_ExposeAllUnfoldings | opt == 0]
            dflags' =
                foldl
                    gopt_unset
                    ( foldl
                        gopt_set
                        ( updOptLevel
                            opt
                            dflags
                                { packageEnv = Just "-"
                                , packageFlags = extraPkgs ++ packageFlags dflags
                                , ghcLink = NoLink
                                , objectDir = Just out
                                , hiDir = Just out
                                , importPaths = incDirs ++ [takeDirectory file]
                                }
                        )
                        ([Opt_NoTypeableBinds, Opt_DoCoreLinting] ++ opt0Extra)
                    )
                    [Opt_ZapCoercions, Opt_IgnoreInterfacePragmas, Opt_OmitInterfacePragmas]
        _ <- setSessionDynFlags dflags'
        cm <- compileToCoreSimplified file
        hscEnv <- getSession
        hptIds <- liftIO (concatHpt (typeEnvIds . md_types . hm_details) (hsc_HPT hscEnv))
        eps <- liftIO (hscEPS hscEnv)
        let allIds = hptIds ++ typeEnvIds (eps_PTE eps)
            idMap = Map.fromList [(idName v, v) | v <- allIds]
            srcMap = Map.fromList [(tyConName tc, v) | v <- allIds, Just tc <- [sourceTableId_maybe v]]
        families <- liftIO (getFamilyEnv hscEnv (cm_types cm))
        pure (cm, ExtEnv idMap srcMap, families, targetPlatform dflags')
    when explain $ putStrLn ("GHC Safe Haskell mode: " ++ show (cm_safe cm))
    let binds = if mode == Omit then map (omitBind []) (cm_binds cm) else cm_binds cm
    let imported
            | evaluateValues = (\imp -> (importedSig imp, map Right (importedBindings imp))) <$> importBindsForFamilies target families ext binds
            | otherwise = importBindsForCheck target families ext binds
    (sig, rows) <- case imported of
        Left err -> putStrLn ("importer failed: " ++ err) >> exitFailure
        Right result -> pure result
    ws <- case wfSig sig of
        Just ws | wfSigSize ws > 0 -> putStrLn ("signature: " ++ show (length sig) ++ " datatypes, well formed") >> pure ws
        _ -> putStrLn "importer bug: the kernel rejects the signature" >> exitFailure
    let cr = checkedRolesOf sig ws
    let synthTy :: BindingContext -> Expr -> Maybe Ty
        synthTy (BindingContext (Is n) ctx _) e = case I.elaborateE n n e of
            Just (I.ImageE (Is term) Refl) -> Scope.infer ctx term
            Nothing -> Nothing
    let fuel = iterate Succ Zero !! 10000
        evalClosed e = case I.elaborateE Zero Zero e of
            Just (I.ImageE (Is term) Refl) -> case synthIn sig cr I.Empty term of
                Just (InferredIn (Is a) d) ->
                    derivSize d `seq` case evalFinite sig ws fuel term a d of
                        FiniteLimit _ _ _ -> "out of fuel"
                        FiniteValue (Is v) _ _ dv -> derivSize dv `seq` show (I.forgetE v)
                Nothing -> "not evaluated: the kernel rejects the closed expression"
            Nothing -> "not evaluated: the kernel rejects the closed expression"
        evaluator = if evaluateValues then Just evalClosed else Nothing
    let provenance = if explain && mode /= Mutate then Just [] else Nothing
        start = (BindingContext (Is Zero) (Scope.empty sig cr) provenance, [], [], [])
    let checkRow _ (Left err) = putStrLn ("importer failed during replay: " ++ err) >> exitFailure
        checkRow st (Right row) = checkBinding mode evaluator synthTy st row
    (_, _, plain, mutations) <- foldM checkRow start rows
    when (mode /= Mutate) (report mode plain)
    when (mode == Both || mode == Mutate) $ do
        let results = reverse mutations
        mapM_ (maybe (pure ()) putStrLn . snd) results
        report Mutate (map fst results)

-- | Inferred and assumed bindings extend the same finite telescope.
data BindingContext where
    BindingContext :: Is (n :: Nat) -> Scope.Scope n -> Maybe [Set.Set Assumption] -> BindingContext

{- Note [Local assumption reports]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A translated binder type enters the telescope even if the body is skipped.
Store its name and position as an assumption. For a checked binding, use
freshness under binders to find references in its type and body. Union the
assumptions of those references. An empty set describes local dependencies
in the projected kernel syntax. External contracts and the translation
from GHC Core have their own proof obligations.
-}

-- | The position distinguishes separate Core bindings with the same occurrence name.
type Assumption = (String, Int)

-- | Find previously assumed local bindings mentioned in the translated type or body.
localAssumptions :: Ty -> Maybe Expr -> [Set.Set Assumption] -> Set.Set Assumption
localAssumptions ty body = walk Zero
  where
    walk _ [] = Set.empty
    walk index (roots : rest)
        | Set.null roots || (freshFlagTy index ty && maybe True (freshFlagE index) body) = later
        | otherwise = Set.union roots later
      where
        later = walk (Succ index) rest

-- | Show the transitive local assumptions of one successfully checked binding.
reportAssumptions :: String -> Set.Set Assumption -> IO ()
reportAssumptions name roots = putStrLn ("LOCAL ASSUMPTIONS " ++ name ++ ": " ++ listed)
  where
    listed
        | Set.null roots = "none"
        | otherwise = intercalate ", " [n ++ "@" ++ show ix | (n, ix) <- Set.toAscList roots]

-- | Print the binding or mutation totals in the normal output format.
report :: Mode -> [Outcome] -> IO ()
report mode outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn $ case mode of
        Mutate -> show (count Passed) ++ " changed bindings rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed"
        _ -> show (count Passed) ++ " checked, " ++ show (count Failed) ++ " failed, " ++ show (count Skipped) ++ " outside the subset"
    unless (count Failed == 0) exitFailure

{- Note [Check each binding in its original scope]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Check the original and its mutation before extending the telescope.
The mutation report keeps only a verdict and a message. The evaluator
also needs the earlier expressions to close a binding. When evaluation
is disabled, the importer can release each expression after checking it.
-}

-- | Check a binding and any requested mutation in one traversal of the input.
checkBinding ::
    Mode ->
    Maybe (Expr -> String) ->
    (BindingContext -> Expr -> Maybe Ty) ->
    (BindingContext, [Maybe (Ty, Expr)], [Outcome], [(Outcome, Maybe String)]) ->
    Binding ->
    IO (BindingContext, [Maybe (Ty, Expr)], [Outcome], [(Outcome, Maybe String)])
checkBinding mode evaluator synthTy (g@(BindingContext (Is n) ctx provenance), prev, outs, mutations) (Binding name tyRes exprRes) =
    case tyRes of
        Left err -> do
            when (mode /= Mutate) (putStrLn ("SKIP " ++ name ++ ": " ++ err))
            pure (g, prev, Skipped : outs, skippedMutation)
        Right ty -> case I.elaborateTy n n ty of
            Nothing -> putStrLn ("FAIL " ++ name ++ ": declaration refers outside its Core context") >> exitFailure
            Just (I.ImageTy (Is t) Refl) -> do
                outcome <- if mode == Mutate then pure Skipped else checkOriginal ty
                let extend past = roots : past
                      where
                        roots = case (outcome, exprRes) of
                            (Passed, Right e) -> localAssumptions ty (Just e) past
                            _ -> Set.insert (name, 1 + natToInt n) (localAssumptions ty Nothing past)
                    reports = extend <$> provenance
                    next = BindingContext (Is (Succ n)) (Scope.extend ctx t) reports
                case reports of
                    Just (roots : _) -> roots `seq` when (outcome == Passed) (reportAssumptions name roots)
                    _ -> pure ()
                let previous = case (evaluator, outcome, exprRes) of
                        (Nothing, _, _) -> []
                        (Just _, Passed, Right e) -> Just (ty, e) : prev
                        _ -> Nothing : prev
                if mode == Both || mode == Mutate
                    then case checkMutation ty of
                        result@(verdict, _) -> verdict `seq` pure (next, previous, outcome : outs, result : mutations)
                    else pure (next, previous, outcome : outs, mutations)
  where
    skippedMutation = if mode == Both || mode == Mutate then (Skipped, Nothing) : mutations else mutations
    checkMutation ty = case exprRes of
        Right original | Just changed <- mutate original -> case synthTy g changed of
            Just a | a == ty -> (Failed, Just ("MISS " ++ name ++ ": the kernel accepts the changed binding"))
            _ -> (Passed, Just ("OK   " ++ name ++ ": the kernel rejects the changed binding"))
        _ -> (Skipped, Nothing)
    checkOriginal ty = case exprRes of
        Left err -> putStrLn ("SKIP " ++ name ++ " (assumed :: " ++ prettyTy ty ++ "): " ++ err) >> pure Skipped
        Right e -> case synthTy g e of
            Nothing -> putStrLn ("FAIL " ++ name ++ ": the kernel rejects the translation") >> pure Failed
            Just a
                | a == ty -> do
                    putStrLn ("OK   " ++ name ++ " :: " ++ prettyTy a)
                    evalBinding evaluator name a e prev
                    pure Passed
                | otherwise -> putStrLn ("FAIL " ++ name ++ ": kernel type " ++ prettyTy a ++ ", GHC type " ++ prettyTy ty) >> pure Failed

{- | Whether a nominal coercion is structurally reflexive in the given set of
reflexive coercion variable indices (so flipping it with 'CoSym' preserves
its type).
-}
isReflKernelCo :: [Nat] -> Co -> Bool
isReflKernelCo rvs co = case co of
    CoRefl _ -> True
    CoVar x -> x `elem` rvs
    CoSym c -> isReflKernelCo rvs c
    CoTrans c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoFamily _ _ _ _ -> False
    CoFamilyCong _ cs -> all (isReflKernelCo rvs) cs
    CoCon _ cs -> all (isReflKernelCo rvs) cs
    CoApp c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoAppL c -> isReflKernelCo rvs c
    CoAppR c -> isReflKernelCo rvs c
    CoPro _ _ _ cs -> all (isReflKernelCo rvs) cs
    CoCase r s cs -> all (isReflKernelCo rvs) (r : s : cs)
    CoCaseR i k1 k2 r s cs -> k1 == k2 && all (isReflKernelCo rvs) (i : r : s : cs)
    CoCall _ cs -> all (isReflKernelCo rvs) cs
    CoArr _ c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoAll _ _ c -> isReflKernelCo (map Succ rvs) c
    CoAllFunBody{} -> False
    CoAllIndexDom _ _ dc _ -> isReflKernelCo rvs dc
    CoAllFunFlag _ fc _ _ _ -> isReflKernelCo rvs fc
    CoExists _ c -> isReflKernelCo rvs c
    CoPi vl vr _ c -> vl == vr && isReflKernelCo (map Succ rvs) c
    CoPiD vl vr c1 c2 -> vl == vr && isReflKernelCo rvs c1 && isReflKernelCo (map Succ rvs) c2
    CoPiDom c -> isReflKernelCo rvs c
    CoNth _ c -> isReflKernelCo rvs c
    CoDom c -> isReflKernelCo rvs c
    CoCod c -> isReflKernelCo rvs c
    CoInst c _ -> isReflKernelCo rvs c
    CoGRefl _ _ -> False
    CoGReflFun _ _ -> False
    CoAllDom c -> isReflKernelRCo rvs c
    _ -> False

{- | Whether a representational coercion is structurally reflexive (so flipping
it with 'RCoSym' preserves its type).
-}
isReflKernelRCo :: [Nat] -> RCo -> Bool
isReflKernelRCo rvs rco = case rco of
    RCoVar x -> x `elem` rvs
    RCoRefl _ -> True
    RCoSub c -> isReflKernelCo rvs c
    RCoSym c -> isReflKernelRCo rvs c
    RCoTrans c1 c2 -> isReflKernelRCo rvs c1 && isReflKernelRCo rvs c2
    RCoArr _ c1 c2 -> isReflKernelRCo rvs c1 && isReflKernelRCo rvs c2
    RCoAll _ _ c -> isReflKernelRCo (map Succ rvs) c
    RCoExists _ c -> isReflKernelRCo rvs c
    RCoPi vl vr _ c -> vl == vr && isReflKernelRCo (map Succ rvs) c
    RCoPiD vl vr c r -> vl == vr && isReflKernelCo rvs c && isReflKernelRCo (map Succ rvs) r
    RCoCon _ rargs -> all isReflRArg rargs
    RCoApp r c -> isReflKernelRCo rvs r && isReflKernelCo rvs c
    RCoDom c -> isReflKernelRCo rvs c
    RCoCod c -> isReflKernelRCo rvs c
    RCoInst c _ -> isReflKernelRCo rvs c
    RCoInstK c _ -> isReflKernelRCo rvs c
    RCoInstArr c _ -> isReflKernelRCo rvs c
    RCoInstR c _ -> isReflKernelRCo rvs c
    RCoFunDom c -> isReflKernelRCo rvs c
    RCoFunInst c _ -> isReflKernelRCo rvs c
    RCoPiDom c -> isReflKernelRCo rvs c
    RCoRCoArrL c -> isReflKernelRCo rvs c
    RCoRCoArrR c -> isReflKernelRCo rvs c
    RCoRCoInst c _ -> isReflKernelRCo rvs c
    RCoCoInst c _ -> isReflKernelRCo rvs c
    _ -> False
  where
    isReflRArg (RANom c) = isReflKernelCo rvs c
    isReflRArg (RARep c) = isReflKernelRCo rvs c
    isReflRArg (RAPhant t1 t2) = t1 == t2

{- | Change the first non-reflexive cast, coercion application or lambda, in
pre-order: a coercion becomes its symmetric coercion, and a lambda binder
type becomes @forall a. a@. Structurally reflexive coercions (including
coercion variables whose endpoints are equal) are passed over (their
symmetric coercions stay well typed). Any other cast in real Core is not
reflexive, so the change gives a type error.
-}
mutate :: Expr -> Maybe Expr
mutate = go []
  where
    go rvs expr = case expr of
        ECast e co
            | isReflKernelCo rvs co -> (\e' -> ECast e' co) <$> go rvs e
            | otherwise -> Just (ECast e (CoSym co))
        ECastR e rco
            | isReflKernelRCo rvs rco -> (\e' -> ECastR e' rco) <$> go rvs e
            | otherwise -> Just (ECastR e (RCoSym rco))
        ECoApp f co
            | isReflKernelCo rvs co -> (\f' -> ECoApp f' co) <$> go rvs f
            | otherwise -> Just (ECoApp f (CoSym co))
        ECoAppR f co
            | isReflKernelRCo rvs co -> (\f' -> ECoAppR f' co) <$> go rvs f
            | otherwise -> Just (ECoAppR f (RCoSym co))
        ELam _ b -> Just (ELam (TAll unmatchableTy KType (TVar Zero)) b)
        EMatch _ -> Nothing
        EVar _ -> Nothing
        ELamR Specified a (ECoLam (TVar Zero) rhs body) ->
            ((\body' -> ELamR Specified a (ECoLam (TVar Zero) rhs body')) <$> go (map (Succ . Succ) rvs) body)
                <|> Just (ELamR Specified (TAll unmatchableTy KType (TVar Zero)) (ECoLam (TVar Zero) rhs body))
        ELamR vis _ b -> Just (ELamR vis (TAll unmatchableTy KType (TVar Zero)) b)
        EApp f e -> (\f' -> EApp f' e) <$> go rvs f <|> EApp f <$> go rvs e
        ETLam k b -> ETLam k <$> go (map Succ rvs) b
        ETApp e t -> (\e' -> ETApp e' t) <$> go rvs e
        ECoLam t1 t2 b ->
            let rvs' = if t1 == t2 then Zero : map Succ rvs else map Succ rvs
             in ECoLam t1 t2 <$> go rvs' b
        ECoLamR t1 t2 b ->
            let rvs' = if t1 == t2 then Zero : map Succ rvs else map Succ rvs
             in ECoLamR t1 t2 <$> go rvs' b
        ECon d i ts ord xs kos es -> ECon d i ts ord xs kos <$> mutateList rvs es
        ECaseMatch e r m u ->
            (\e' -> ECaseMatch e' r m u) <$> go rvs e
                <|> (\m' -> ECaseMatch e r m' u) <$> go rvs m
                <|> ECaseMatch e r m <$> go rvs u
        ECaseLit e r keys arms def ->
            (\e' -> ECaseLit e' r keys arms def) <$> go rvs e
                <|> (\arms' -> ECaseLit e r keys arms' def) <$> mutateList (map Succ rvs) arms
                <|> ECaseLit e r keys arms <$> go (map Succ rvs) def
        ECase e r alts -> (\e' -> ECase e' r alts) <$> go rvs e <|> ECase e r <$> mutateList rvs alts
        ECaseR i e co r alts -> (\e' -> ECaseR i e' co r alts) <$> go rvs e <|> ECaseR i e co r <$> mutateList rvs alts
        EPack declared w e -> EPack declared w <$> go rvs e
        EUnpackCase schema p r arms ->
            (\p' -> EUnpackCase schema p' r arms) <$> go rvs p
                <|> EUnpackCase schema p r <$> mutateList (map Succ rvs) arms
        EUnpackNested schema p r arms ->
            (\p' -> EUnpackNested schema p' r arms) <$> go rvs p
                <|> EUnpackNested schema p r <$> mutateList (map (Succ . Succ) rvs) arms
        EUnpack schema p r body ->
            (\p' -> EUnpack schema p' r body) <$> go rvs p
                <|> EUnpack schema p r <$> go (map (Succ . Succ) rvs) body
        EPrivateField{} -> Nothing
        EObservedCase schema orig cur r arms ->
            (EObservedCase schema orig cur r <$> mutateList (map (Succ . Succ) rvs) arms)
                <|> ((\q -> EObservedCase schema q q r arms) <$> go rvs orig)
        EObservedField{} -> Nothing
        EUnpackPack declared w e body ->
            (\e' -> EUnpackPack declared w e' body) <$> go rvs e
                <|> EUnpackPack declared w e <$> go (map (Succ . Succ) rvs) body
        ELit l -> Just (ELit (case litType l of PInt -> charLit 'a'; _ -> intLit 0))
        ETy _ -> Nothing
        EAbsurd r _ -> Just (EAbsurd r (CoRefl (TCon Zero)))
        ELet a e b -> (\e' -> ELet a e' b) <$> go rvs e <|> ELet a e <$> go (map Succ rvs) b
        EFix a e -> EFix a <$> go (map Succ rvs) e
    mutateList _ [] = Nothing
    mutateList rvs (x : xs) = (: xs) <$> go rvs x <|> (x :) <$> mutateList rvs xs

{- | Evaluate a binding of a datatype type, when all earlier bindings are in
the subset. The earlier bindings become an outer chain of 'ELet'.
-}
evalBinding :: Maybe (Expr -> String) -> String -> Ty -> Expr -> [Maybe (Ty, Expr)] -> IO ()
evalBinding (Just evalClosed) name ty e prev
    | isDataResult ty
    , Just earlier <- sequence prev = do
        let closed = foldl (\body (t, ex) -> ELet t ex body) e earlier
        putStrLn ("     " ++ name ++ " = " ++ evalClosed closed)
  where
    isDataResult TMatchability = True
    isDataResult t = case tConSpine t of
        IsConSpine _ _ -> True
        _ -> False
evalBinding _ _ _ _ _ = pure ()

-- | Print a type with de Bruijn indices.
prettyTy :: Ty -> String
prettyTy t = case t of
    TMatchability -> "Matchability"
    TTm (EMatch Matchable) -> "M"
    TTm (EMatch Unmatchable) -> "U"
    TVar x -> "#" ++ show (natToInt x)
    TPrim PInt -> "Int#"
    TPrim PChar -> "Char#"
    TPrim PWord -> "Word#"
    TPrim PFloat -> "Float#"
    TPrim PDouble -> "Double#"
    TPrim PByteArray -> "ByteArray#"
    TArr m a b -> "(" ++ prettyTy a ++ flag m ++ prettyTy b ++ ")"
    TAll m k b -> "(forall " ++ prettyKind k ++ forallFlag m ++ prettyTy b ++ ")"
    TExists f k b -> "(exists " ++ prettyKind k ++ separator f ++ prettyTy b ++ ")"
    TPi vis a b -> "(foreach " ++ binder vis (prettyTy a) ++ prettyTy b ++ ")"
    TCoArr t1 t2 b -> "(" ++ prettyTy t1 ++ " ~ " ++ prettyTy t2 ++ " => " ++ prettyTy b ++ ")"
    TCoArrR t1 t2 b -> "(" ++ prettyTy t1 ++ " ~R " ++ prettyTy t2 ++ " => " ++ prettyTy b ++ ")"
    TCon d -> "(T" ++ show (natToInt d) ++ ")"
    TFam f args -> "(F" ++ show (natToInt f) ++ concatMap ((' ' :) . prettyTy) args ++ ")"
    TApp f a -> case tConSpine t of
        IsConSpine d ts -> "(T" ++ show (natToInt d) ++ concatMap ((' ' :) . prettyTy) ts ++ ")"
        _ -> "(" ++ prettyTy f ++ " " ++ prettyTy a ++ ")"
    TCast u _ -> "(cast " ++ prettyTy u ++ ")"
    TPro d i ts fs -> "('C" ++ show (natToInt d) ++ "_" ++ show (natToInt i) ++ concatMap ((" @" ++) . prettyTy) ts ++ concatMap ((' ' :) . prettyTy) fs ++ ")"
    TTm _ -> "{expression}"
  where
    binder Required a = a ++ " -> "
    binder Dictionary a = "(" ++ a ++ ") => "
    binder Specified a = a ++ ". "
    binder Inferred a = "{" ++ a ++ "}. "
    separator ExplicitExists = " | "
    separator ImplicitExists = ". "
    prettyKind (KUnboxed IntRep) = "TYPE IntRep"
    prettyKind (KUnboxed WordRep) = "TYPE WordRep"
    prettyKind (KUnboxed FloatRep) = "TYPE FloatRep"
    prettyKind (KUnboxed DoubleRep) = "TYPE DoubleRep"
    prettyKind (KUnboxed BoxedUnliftedRep) = "TYPE UnliftedRep"
    prettyKind KType = "Type"
    prettyKind (KTy a) = prettyTy a
    prettyKind (KFun m k1 k2) = "(" ++ prettyKind k1 ++ flag m ++ prettyKind k2 ++ ")"
    forallFlag (TTm (EMatch Unmatchable)) = ". "
    forallFlag m = " %" ++ prettyTy m ++ ". "
    flag m = " %" ++ prettyTy m ++ " -> "

{- | Drop the alternatives whose right-hand side is a pattern-match failure
(@patError@ or a join point wrapping @patError@), as GHC drops the
alternatives that it proves impossible.
-}
omitBind :: [Var] -> Core.CoreBind -> Core.CoreBind
omitBind fvs (Core.NonRec b e) = Core.NonRec b (omitFailing fvs e)
omitBind fvs (Core.Rec prs) = Core.Rec [(b, omitFailing fvs e) | (b, e) <- prs]

-- | See 'omitBind'.
omitFailing :: [Var] -> Core.CoreExpr -> Core.CoreExpr
omitFailing fvs expr = case expr of
    Core.App f a -> Core.App (omitFailing fvs f) (omitFailing fvs a)
    Core.Lam b e -> Core.Lam b (omitFailing fvs e)
    Core.Let (Core.NonRec b rhs) e
        | isPatErrorJoin rhs -> omitFailing (b : fvs) e
    Core.Let bind e -> Core.Let (omitBind fvs bind) (omitFailing fvs e)
    Core.Case s b t alts ->
        Core.Case (omitFailing fvs s) b t [Core.Alt c bs (omitFailing fvs rhs) | Core.Alt c bs rhs <- alts, not (failing rhs)]
    Core.Cast e co -> Core.Cast (omitFailing fvs e) co
    Core.Tick t e -> Core.Tick t (omitFailing fvs e)
    _ -> expr
  where
    isPatError (Core.Case s _ _ []) = case Core.collectArgs s of
        (Core.Var v, _) -> getOccString v == "patError"
        _ -> False
    isPatError _ = False
    isPatErrorJoin (Core.Lam _ rhs) = isPatErrorJoin rhs
    isPatErrorJoin e = isPatError e
    failing rhs
        | isPatError rhs = True
        | (Core.Var v, _) <- Core.collectArgs rhs = v `elem` fvs
        | otherwise = False
