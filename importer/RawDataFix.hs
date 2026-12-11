{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check the first-order structural view of fixed points from real Core.
module RawDataFix (run) where

import Control.Monad (unless)
import DHCore.Dep.Check (Synth (..), checkedRolesOf, synth, wfSig)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..))
import DHCore.Dep.Logical.FixShape (DataFixParts (..), dataFixParts)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), Kind (..), MatchFlag (..), RCo (..), TermMode (..), Ty (..))
import DHCoreHost.CheckedEnv (CheckedEnv, checkLogicalInCheckedEnv, inferInCheckedEnv, initCheckedEnv)
import DHCoreHost.OHS (OhsBinding (..), OhsDeclEntry (..), OhsModule (..), readOhsFile)
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))

-- | Check unary and curried structural bindings and their direct mutations.
run :: FilePath -> IO ()
run artifact = do
    ohs <- readOhsFile artifact >>= either fail pure
    sig <- traverse declaration (ohsDecls ohs)
    len <- lookupBody "listLength" ohs
    append <- lookupBody "listAppend" ohs
    rebuild <- lookupBody "listRebuild" ohs
    mirror <- lookupBody "treeMirror" ohs
    checkFields sig "listLength" [Zero] len
    checkRejected sig "listRebuild" rebuild
    (scrutinee, payload, castTail) <- either fail pure (listMutations len)
    checkRejected sig "call on payload" payload
    env <- either fail pure (initCheckedEnv False False False sig)
    expected <- maybe (fail "ill-typed list fixed point") pure (inferInCheckedEnv env len)
    unless (checkLogicalInCheckedEnv env len == Just "fix") (fail "expected a logical list fixed point")
    mapM_
        ( \(label, expr) -> do
            checkRejected sig label expr
            unless (inferInCheckedEnv env expr == Just expected) (fail ("ill-typed structural mutation: " ++ label))
            unless (isNothing (checkLogicalInCheckedEnv env expr)) (fail ("accepted logical mutation: " ++ label))
        )
        [("call on original scrutinee", scrutinee), ("call on cast tail", castTail)]
    checkFields sig "treeMirror" [Succ (Succ Zero), Zero] mirror
    checkAppend sig env append
    checkOpenParameter
  where
    declaration (DeclDef _ d _) = pure d
    declaration DeclImport{} = fail "expected an independent structural-recursion fixture"

-- | The recursive field keeps an outer type parameter under the case.
checkOpenParameter :: IO ()
checkOpenParameter =
    let self i = TApp (TCon Zero) (TVar i)
        decl = MkDecl [KType] [MkCon [], MkCon [SField TMultMany (self Zero)]]
        a = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (self Zero) TMatchability
        base = EMatch Matchable
        step = ELam ModeP TMultMany (self (Succ (Succ Zero))) (EApp (EVar (Succ (Succ Zero))) (EVar Zero))
        match = ECase TMultMany (EVar Zero) TMatchability [base, step]
        body = EFix a (ELam ModeP TMultMany (self (Succ Zero)) match)
     in checkFields [decl] "open type parameter" [Zero] body

-- | Find one checked binding by name.
lookupBody :: String -> OhsModule -> IO Expr
lookupBody name ohs = case [body | b <- ohsBindings ohs, ohbName b == name, Just body <- [ohbBody b]] of
    [body] -> pure body
    _ -> fail ("expected one structural-recursion body: " ++ name)

-- | Check the selected field indices in declaration order.
checkFields :: Sig -> String -> [Nat] -> Expr -> IO ()
checkFields sig name fields e = case dataFixParts sig e of
    Just (MkDataFixParts _ _ _ _ _ _ _ [MkDataFixAlt [] [] _, MkDataFixAlt _ ps _]) ->
        unless (ps == fields) (fail ("incorrect recursive fields in " ++ name))
    _ -> fail ("expected structural-recursion shape: " ++ name)

-- | A failed search must produce no reconstruction.
checkRejected :: Sig -> String -> Expr -> IO ()
checkRejected sig label e =
    unless (isNothing (dataFixParts sig e)) (fail ("accepted nonstructural recursion: " ++ label))

-- | Change only the argument of the recursive call under the list fields.
listMutations :: Expr -> Either String (Expr, Expr, Expr)
listMutations (EFix a (ELam tm mp d (ECase q x r [nil, ELam tm1 mp1 d1 (ELam tm2 mp2 d2 body)]))) =
    case body of
        ECon dn k ts ord xts cos [EApp f p] ->
            let change arg =
                    EFix a (ELam tm mp d (ECase q x r [nil, ELam tm1 mp1 d1 (ELam tm2 mp2 d2 (ECon dn k ts ord xts cos [EApp f arg]))]))
             in Right (change (EVar (Succ (Succ Zero))), change (EVar (Succ Zero)), change (ECastR p (RCoRefl d2)))
        _ -> Left ("expected list recursive call in the constructor: " ++ show body)
listMutations e = Left ("expected the list case and both field binders: " ++ show e)

-- | Check the actual trailing lambda and reject ill-founded recursive calls.
checkAppend :: Sig -> CheckedEnv -> Expr -> IO ()
checkAppend sig env append = do
    checkFields sig "listAppend" [Zero] append
    unless (checkLogicalInCheckedEnv env append == Just "fix") (fail "expected a logical curried list fixed point")
    expected <- maybe (fail "ill-typed list append") pure (inferInCheckedEnv env append)
    (domain, nil, changed) <- either fail pure (appendMutations append)
    mapM_
        ( \(label, expr) -> do
            checkRejected sig label expr
            unless (inferInCheckedEnv env expr == Just expected) (fail ("ill-typed append mutation: " ++ label))
            unless (isNothing (checkLogicalInCheckedEnv env expr)) (fail ("accepted append mutation: " ++ label))
        )
        changed
    checkAppendDemand sig domain nil append

-- | Replace the recursive input while preserving the original trailing lambda.
appendMutations :: Expr -> Either String (Ty, Expr, [(String, Expr)])
appendMutations (EFix ty@(TArr _ _ _ a _) (ELam tm mp d (ELam tmY mpY tyY (ECase q x r [nil, ELam tm1 mp1 d1 (ELam tm2 mp2 d2 body)])))) =
    case body of
        ECon dn k ts ord xts cos [payload, EApp (EApp f p) ys] ->
            let change arg param =
                    EFix ty (ELam tm mp d (ELam tmY mpY tyY (ECase q x r [nil, ELam tm1 mp1 d1 (ELam tm2 mp2 d2 (ECon dn k ts ord xts cos [payload, EApp (EApp f arg) param]))])))
             in Right
                    ( a
                    , ECon dn Zero ts [] [] [] []
                    ,
                        [ ("append on the original scrutinee", change (EVar (Succ (Succ (Succ Zero)))) ys)
                        , ("append with reversed recursive arguments", change ys p)
                        ]
                    )
        _ -> Left ("expected a saturated append call in the constructor: " ++ show body)
appendMutations e = Left ("expected two append lambdas before the case: " ++ show e)

-- | The kernel reaches the trailing lambda before the first list is demanded.
checkAppendDemand :: Sig -> Ty -> Expr -> Expr -> IO ()
checkAppendDemand sig domain nil append = case wfSig sig of
    Nothing -> fail "the kernel rejects the append signature"
    Just ws -> do
        let cr = checkedRolesOf sig ws
            fuel = iterate Succ Zero !! 12
            bottom = EFix domain (EVar Zero)
            partial = EApp append bottom
            saturated = EApp partial nil
            empty = EApp (EApp append nil) nil
        case (synth sig cr [] partial, synth sig cr [] saturated, synth sig cr [] empty) of
            (Just (Synth _ dp), Just (Synth _ ds), Just (Synth _ de)) ->
                case (eval sig ws fuel partial dp, eval sig ws fuel saturated ds, eval sig ws fuel empty de) of
                    (Evaluated (ELam _ _ _ _) _ _ _, OutOfFuel _ _ _, Evaluated n _ _ _)
                        | n == nil -> pure ()
                    _ -> fail "expected append to demand the first list only after both arguments"
            _ -> fail "the kernel rejects an append demand control"
