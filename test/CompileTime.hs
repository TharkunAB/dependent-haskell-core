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
    depSurfaceBoolNotAccepted (..),
    depSurfaceBadRejected (..),
) where

import DHCore.Check (accepts (..))
import qualified DHCore.Dep.Force as Dep
import DHCore.Dep.Prim (Binary (..))
import DHCore.Dep.Prim.SequentialIO ()
import qualified DHCore.Dep.Surface as Surface
import DHCore.Dep.Surface.AST (
    Name (..),
    SAlt (..),
    SCon (..),
    SConArg (..),
    SDecl (..),
    SDef (..),
    SExpr (..),
    SKind (..),
    SProgram (..),
    STy (..),
 )
import qualified DHCore.Dep.Syntax as D
import qualified DHCore.Dep.Typing as DT
import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..))
import DHCore.Typing (Decl (..))
import DepCallByNeed ()
import DepComb ()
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
        [ DT.MkDecl [] [DT.MkCon [], DT.MkCon [DT.SField D.TMultMany (D.TCon 0)]]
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
        [ DT.MkDecl [] [DT.MkCon [], DT.MkCon [DT.SField D.TMultMany (D.TCon 0)]]
        , DT.MkNewDecl [] (D.TCon 0)
        ]
        ( D.ECase
            D.TMultMany
            (D.ECastR (D.ECon 0 0 [] [] [] [] []) (D.RCoSym (D.RCoNew 1 [])))
            (D.TCon 0)
            [D.ELam D.ModeP D.TMultMany (D.TCon 0) (D.EVar 0)]
        )
        :~: False
depCaseNewtypeRejected = Refl

-- | Surface Dependent Haskell frontend at compile time: @not False :: Bool@ accepted.
depSurfaceBoolNotAccepted ::
    Surface.acceptsSurface
        ( 'SProgram
            [ SDataDecl
                (MkName [BZero])
                []
                [ 'SCon (MkName [B1 BZero]) []
                , 'SCon (MkName [B2 BZero]) []
                ]
            ]
            [ SDefOpaque
                (MkName [B1 (B1 BZero)])
                (STArr (STCon (MkName [BZero])) (STCon (MkName [BZero])))
                ( SELam
                    STMultMany
                    (MkName [B2 (B1 BZero)])
                    (STCon (MkName [BZero]))
                    ( SECase
                        STMultMany
                        (SEVar (MkName [B2 (B1 BZero)]))
                        (STCon (MkName [BZero]))
                        (STCon (MkName [BZero]))
                        [ 'SAlt (MkName [B2 BZero]) [] (SECon (MkName [B1 BZero]) [] [])
                        , 'SAlt (MkName [B1 BZero]) [] (SECon (MkName [B2 BZero]) [] [])
                        ]
                    )
                )
            ]
            (SEApp (SEVar (MkName [B1 (B1 BZero)])) (SECon (MkName [B1 BZero]) [] []))
        )
        :~: True
depSurfaceBoolNotAccepted = Refl

-- | Surface Dependent Haskell frontend at compile time: @/\\a. \\(x :: a). x x@ rejected.
depSurfaceBadRejected ::
    Surface.acceptsSurface
        ( 'SProgram
            []
            []
            ( SETLam
                (MkName [BZero])
                SKType
                (SELam STMultMany (MkName [B1 BZero]) (STVar (MkName [BZero])) (SEApp (SEVar (MkName [B1 BZero])) (SEVar (MkName [B1 BZero]))))
            )
        )
        :~: False
depSurfaceBadRejected = Refl
