{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check the first-order structural view of fixed points from real Core.
module RawDataFix (run) where

import Control.Monad (unless)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..))
import DHCore.Dep.Logical.FixShape (DataFixParts (..), dataFixParts)
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), Kind (..), MatchFlag (..), RCo (..), TermMode (..), Ty (..))
import DHCoreHost.CheckedEnv (checkLogicalInCheckedEnv, inferInCheckedEnv, initCheckedEnv)
import DHCoreHost.OHS (OhsBinding (..), OhsDeclEntry (..), OhsModule (..), readOhsFile)
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))

-- | Check both structural bindings and reject direct mutations of the list.
run :: FilePath -> IO ()
run artifact = do
    ohs <- readOhsFile artifact >>= either fail pure
    sig <- traverse declaration (ohsDecls ohs)
    len <- lookupBody "listLength" ohs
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
