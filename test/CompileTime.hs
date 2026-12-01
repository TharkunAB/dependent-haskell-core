{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Compile-time kernel checks. Each signature calls 'accepts' in a type, and
GHC runs the kernel in its type checker (the closed evaluator) while it
compiles this module. Compile with @-dynamic-too@: the evaluator loads the
dynamic objects of the kernel.

The arguments use explicit 'Zero' and 'Succ': the closed evaluator does not
accept numerals at kind 'Nat' (repros/ClosedEvalNumeral).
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
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | @not True@ with @data Bool = False | True@.
notTrueAccepted ::
    accepts
        [MkDecl Zero [[], []]]
        ( EApp
            (ELam (TCon Zero []) (ECase (EVar Zero) (TCon Zero []) [ECon Zero (Succ Zero) [] [], ECon Zero Zero [] []]))
            (ECon Zero (Succ Zero) [] [])
        )
        :~: True
notTrueAccepted = Refl

-- | A constructor that the datatype does not have.
badConRejected :: accepts [MkDecl Zero [[], []]] (ECon Zero (Succ (Succ Zero)) [] []) :~: False
badConRejected = Refl

-- | @id \@(forall a. a -> a) id@.
selfAppAccepted ::
    accepts
        []
        ( EApp
            (ETApp (ETLam (ELam (TVar Zero) (EVar Zero))) (TAll (TArr (TVar Zero) (TVar Zero))))
            (ETLam (ELam (TVar Zero) (EVar Zero)))
        )
        :~: True
selfAppAccepted = Refl

-- | @/\\a. \\(x :: a). x x@.
badAppRejected :: accepts [] (ETLam (ELam (TVar Zero) (EApp (EVar Zero) (EVar Zero)))) :~: False
badAppRejected = Refl

-- | Second kernel at compile time: @unAge (MkAge Z)@ with @data Nat = Z | S Nat; newtype Age = MkAge Nat@.
depNewtypeAccepted ::
    Dep.accepts
        [ DT.MkDecl [] [DT.MkCon [], DT.MkCon [DT.SField (D.TCon Zero [])]]
        , DT.MkNewDecl [] (D.TCon Zero [])
        ]
        ( D.ECastR
            (D.ECastR (D.ECon Zero Zero [] [] [] [] []) (D.RCoSym (D.RCoNew (Succ Zero) [])))
            (D.RCoNew (Succ Zero) [])
        )
        :~: True
depNewtypeAccepted = Refl

-- | Second kernel at compile time: reject @case (MkAge Z) of ...@ on a newtype.
depCaseNewtypeRejected ::
    Dep.accepts
        [ DT.MkDecl [] [DT.MkCon [], DT.MkCon [DT.SField (D.TCon Zero [])]]
        , DT.MkNewDecl [] (D.TCon Zero [])
        ]
        ( D.ECase
            (D.ECastR (D.ECon Zero Zero [] [] [] [] []) (D.RCoSym (D.RCoNew (Succ Zero) [])))
            (D.TCon Zero [])
            [D.ELam (D.TCon Zero []) (D.EVar Zero)]
        )
        :~: False
depCaseNewtypeRejected = Refl
