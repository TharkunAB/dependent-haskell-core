{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The step of the second kernel as a plain function, for the importer.
The importer is not trusted: the kernel checks each step that it gives.
-}
module DHCore.DepStep (stepExpr) where

import DHCore.Dep.Check (Stepped (..), stepPure)
import DHCore.Dep.Syntax (Expr)
import DHCore.Dep.Typing (Sig)

-- | The reduct of an expression, if it takes a premise-free step.
stepExpr :: Sig -> Expr -> Maybe Expr
stepExpr sig e = case stepPure sig e of
    Just (Stepped e' _) -> Just e'
    Nothing -> Nothing
