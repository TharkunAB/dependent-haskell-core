{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Compile-time kernel checks. Each signature calls 'accepts' in a type, and
GHC runs the kernel in its type checker (the closed evaluator) while it
compiles this module. Compile with @-dynamic-too@: the evaluator loads the
dynamic objects of the kernel.

The examples use Peano numeral literals for constructor tags and variable indices.
-}
module CompileTime (
    notTrueAccepted (..),
    badConRejected (..),
    selfAppAccepted (..),
    badAppRejected (..),
    depNewtypeAccepted (..),
    depCaseNewtypeRejected (..),
) where

import DHCore.Check (accepts (..))
import qualified DHCore.Dep.Force as Dep
import qualified DHCore.Dep.Syntax as D
import qualified DHCore.Dep.Typing as DT
import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..))
import DHCore.Typing (Decl (..))
import DepCallByNeed ()
import DepIOTrace ()
import DepLexicalFocus ()
import DepLexicalNesting ()
import DepLexicalNominal ()
import DepLexicalObservation ()

-- The closed evaluator needs the Nat constructors in scope to decode numerals.
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | @not True@ with @data Bool = False | True@.
notTrueAccepted ::
    accepts
        [MkDecl 0 [[], []]]
        ( EApp
            (ELam (TCon 0 []) (ECase (EVar 0) (TCon 0 []) [ECon 0 1 [] [], ECon 0 0 [] []]))
            (ECon 0 1 [] [])
        )
        :~: True
notTrueAccepted = Refl

-- | A constructor that the datatype does not have.
badConRejected :: accepts [MkDecl 0 [[], []]] (ECon 0 2 [] []) :~: False
badConRejected = Refl

-- | @id \@(forall a. a -> a) id@.
selfAppAccepted ::
    accepts
        []
        ( EApp
            (ETApp (ETLam (ELam (TVar 0) (EVar 0))) (TAll (TArr (TVar 0) (TVar 0))))
            (ETLam (ELam (TVar 0) (EVar 0)))
        )
        :~: True
selfAppAccepted = Refl

-- | @/\\a. \\(x :: a). x x@.
badAppRejected :: accepts [] (ETLam (ELam (TVar 0) (EApp (EVar 0) (EVar 0)))) :~: False
badAppRejected = Refl

-- | Second kernel at compile time: @unAge (MkAge Z)@ with @data Nat = Z | S Nat; newtype Age = MkAge Nat@.
depNewtypeAccepted ::
    Dep.accepts
        [ DT.MkDecl [] [DT.MkCon [], DT.MkCon [DT.SField (D.TCon 0)]]
        , DT.MkNewDecl [] (D.TCon 0)
        ]
        ( D.ECastR
            (D.ECastR (D.ECon 0 0 [] [] [] [] []) (D.RCoSym (D.RCoNew 1 [])))
            (D.RCoNew 1 [])
        )
        :~: True
depNewtypeAccepted = Refl

-- | Second kernel at compile time: reject @case (MkAge Z) of ...@ on a newtype.
depCaseNewtypeRejected ::
    Dep.accepts
        [ DT.MkDecl [] [DT.MkCon [], DT.MkCon [DT.SField (D.TCon 0)]]
        , DT.MkNewDecl [] (D.TCon 0)
        ]
        ( D.ECase
            (D.ECastR (D.ECon 0 0 [] [] [] [] []) (D.RCoSym (D.RCoNew 1 [])))
            (D.TCon 0)
            [D.ELam (D.TCon 0) (D.EVar 0)]
        )
        :~: False
depCaseNewtypeRejected = Refl
