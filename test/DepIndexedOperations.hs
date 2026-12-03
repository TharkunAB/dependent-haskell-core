{-# LANGUAGE DependentTypes #-}

-- | Open terms with distinct total and coercion bounds.
module DepIndexedOperations (indexedOperations, main) where

import Control.Monad (unless)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Sig (Is (..))
import qualified DHCore.Dep.Syntax as R
import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

type One = Succ Zero
type Two = Succ One
type Three = Succ Two
type Target = I.Bounds One Two

-- The raw syntax includes a hit and a remaining entry under three binders.
openTerm :: R.Expr
openTerm =
    R.EUnpackPack
        (R.TExists R.ExplicitExists (R.KFun (R.TVar 1) R.KType (R.KTy (R.TVar 2))) (R.TVar 2))
        (R.TVar 2)
        (R.EVar 0)
        ( R.ECaseLit
            (R.EVar 3)
            (R.TVar 4)
            []
            [ R.ECaseR
                (R.TVar 4)
                (R.EVar 4)
                fieldCo
                (R.TVar 5)
                [R.ECon 0 0 [R.TVar 4] [R.TagCo] [R.TVar 5] [fieldCo] [R.ECastR (R.EVar 5) fieldRCo]]
            ]
            (R.ECoApp (R.EVar 2) (R.CoVar 4))
        )
  where
    fieldCo = R.CoCaseR (R.CoVar 4) (R.CoVar 3) (R.CoRefl (R.TVar 4)) (R.CoVar 2) (R.CoVar 1) [R.CoVar 0]
    fieldRCo = R.RCoCon 0 [R.RANom fieldCo, R.RARep (R.RCoSub fieldCo), R.RAPhant (R.TVar 4) (R.TVar 5)]

-- | The cutoff has numerical index one in both finite spaces.
indexedOperations :: Bool
indexedOperations = case I.elaborateE 2 3 openTerm of
    Nothing -> False
    Just (I.ImageE (Is e) Refl) ->
        let co = I.CoSym (I.CoVar FZ) :: I.Co Target
            term = I.EApp (I.EVar FZ) (I.EVar (FS FZ)) :: I.Expr Target
            replacement = O.cohReplacement co term
            raw = R.cohRepl (I.forgetCo co) (I.forgetE term)
         in case O.forgetCohReplacement co term of
                Refl -> case O.forgetSubstE (FS FZ) (FS FZ) Refl replacement e of
                    Refl -> case O.forgetShiftE (FS (FS FZ)) (FS (FS FZ)) Refl e of
                        Refl ->
                            I.forgetE (O.substE (FS FZ) (FS FZ) replacement e) == R.substE 1 raw openTerm
                                && I.forgetE (O.shiftE (FS (FS FZ)) (FS (FS FZ)) e) == R.shiftE 2 openTerm
                                && promotedConstructor
                                && retainedConstructor

promotedConstructor :: Bool
promotedConstructor =
    let e = I.ECon 0 0 [] [R.TagTm] [] [] [I.EVar (FS FZ)] :: I.Expr Target
     in case O.forgetReflect e of
            Refl -> I.forgetTy (O.reflect e) == R.TPro 0 0 [] [R.TVar 1]

retainedConstructor :: Bool
retainedConstructor =
    let e = I.ECon 0 0 [] [R.TagRet] [] [] [I.EVar FZ] :: I.Expr Target
     in case O.forgetReflect e of
            Refl -> I.forgetTy (O.reflect e) == R.TTm (R.ECon 0 0 [] [R.TagRet] [] [] [R.EVar 0])

main :: IO ()
main = unless indexedOperations (fail "bounded weakening, coherent substitution or reflection") >> putStrLn "PASS bounded open operations and raw projection"
