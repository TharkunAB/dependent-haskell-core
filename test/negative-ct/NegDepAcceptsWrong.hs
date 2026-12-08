{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- EXPECT-ERROR: GHC-83865
-- A false compile-time claim for the second kernel: matching directly on a
-- newtype value is rejected, so 'accepts' is False.
module NegDepAcceptsWrong where

import qualified DHCore.Dep.Force as Dep
import qualified DHCore.Dep.Syntax as D
import qualified DHCore.Dep.Typing as DT
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

wrong ::
    Dep.accepts
        [ DT.MkDecl [] [DT.MkCon [], DT.MkCon [DT.SField D.TMultMany (D.TCon Zero)]]
        , DT.MkNewDecl [] (D.TCon Zero)
        ]
        ( D.ECase
            D.TMultMany
            (D.ECastR (D.ECon Zero Zero [] [] [] [] []) (D.RCoSym (D.RCoNew (Succ Zero) [])))
            (D.TCon Zero)
            [D.ELam D.ModeP D.TMultMany (D.TCon Zero) (D.EVar Zero)]
        )
        :~: True
wrong = Refl
