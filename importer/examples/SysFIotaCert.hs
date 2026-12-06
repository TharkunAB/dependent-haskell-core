{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure zero-assumption certificates calling the first kernel's
'DHCore.Check.accepts'.

Exporting this module through @dhcore-export@ and bundling with
@dhcore-check --bundle --entry NAME@ produces a closed @.ohs@ witness with
zero assumed bindings that compiles to Barker Iota.
-}
module SysFIotaCert (
    certSelfApp (..),
    certNotTrue (..),
    certBadApp (..),
) where

import DHCore.Check (accepts (..))
import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..))
import DHCore.Typing (Decl (..))
import Data.Nat.Dependent (Nat (..))

-- | System F impredicative self-application: @id \@(forall a. a -> a) id@.
certSelfApp :: Bool
certSelfApp =
    accepts
        []
        ( EApp
            (ETApp (ETLam (ELam (TVar Zero) (EVar Zero))) (TAll (TArr (TVar Zero) (TVar Zero))))
            (ETLam (ELam (TVar Zero) (EVar Zero)))
        )

-- | System F with an algebraic datatype: @not True@.
certNotTrue :: Bool
certNotTrue =
    accepts
        [MkDecl Zero [[], []]]
        ( EApp
            (ELam (TCon Zero []) (ECase (EVar Zero) (TCon Zero []) [ECon Zero (Succ Zero) [] [], ECon Zero Zero [] []]))
            (ECon Zero (Succ Zero) [] [])
        )

-- | Negative control: @/\\a. \\(x :: a). x x@ (ill-typed).
certBadApp :: Bool
certBadApp =
    accepts [] (ETLam (ELam (TVar Zero) (EApp (EVar Zero) (EVar Zero))))
