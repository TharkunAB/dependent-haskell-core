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
        R.TMultMany
        (R.TExists R.ExplicitExists (R.KFun (R.TVar 1) R.KType (R.KTy (R.TVar 2))) (R.TVar 2))
        (R.TVar 2)
        (R.EVar 0)
        ( R.ECaseLit
            (R.EVar 3)
            (R.TVar 4)
            []
            [ R.ECaseR
                R.TMultMany
                (R.TVar 4)
                (R.EVar 4)
                fieldCo
                (R.TVar 5)
                [R.ECon 0 0 [R.TVar 4] [R.TagCo] [R.TVar 5] [R.RANom fieldCo, R.RARep (R.RCoVar 4)] [R.ECastR (R.EVar 5) fieldRCo]]
            ]
            (R.ECoApp (R.EVar 2) (R.CoVar 4))
        )
  where
    fieldCo = R.CoCaseR R.TMultMany (R.CoVar 4) (R.CoVar 3) (R.CoRefl (R.TVar 4)) (R.CoVar 2) (R.CoVar 1) [R.CoVar 0, R.CoGReflFun (R.TVar 5) (R.KCoAllDom (R.RCoVar 4)), R.CoKindDom (R.KCoTy (R.CoVar 4)), R.CoAllD R.ModeP (R.CoVar 4) (R.KCoFunK (R.CoVar 4) (R.KCoRefl R.KType) (R.KCoRefl R.KType)) (R.CoRefl (R.TApp (R.TVar 0) (R.TVar 6)))]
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
                                && representationalReplacement
                                && functionCoherenceReplacement

-- | Replace a representational assumption below a binder. Its total and local bounds differ.
representationalReplacement :: Bool
representationalReplacement =
    let w = I.RARep (I.RCoSym (I.RCoVar FZ)) :: I.RArg Target
        e = I.EVar (FS FZ) :: I.Expr Target
        body = I.ECoLamR I.TMatchability I.TMatchability (I.ECoAppR (I.EVar (FS FZ)) (I.RCoVar (FS (FS FZ)))) :: I.Expr (I.Bounds Two Three)
        replacement = O.cohEvidence w e
     in case O.forgetCohEvidence w e of
            Refl -> case O.forgetSubstE (FS FZ) (FS FZ) Refl replacement body of
                Refl ->
                    I.forgetE (O.substE (FS FZ) (FS FZ) replacement body)
                        == R.ECoLamR R.TMatchability R.TMatchability (R.ECoAppR (R.EVar 1) (R.RCoSym (R.RCoVar 1)))

-- | Replace role evidence inside higher-kinded coherence at an open cutoff.
functionCoherenceReplacement :: Bool
functionCoherenceReplacement =
    let proof = I.CoGReflFun (I.TVar (FS (FS FZ))) (I.KCoAllDom (I.RCoVar (FS FZ))) :: I.Co (I.Bounds Two Three)
        replacement = O.cohEvidence (I.RARep (I.RCoSym (I.RCoVar FZ))) (I.EVar (FS FZ)) :: O.Replacement Target
     in case O.forgetSubstCo (FS FZ) (FS FZ) Refl replacement proof of
            Refl -> I.forgetCo (O.substCo (FS FZ) (FS FZ) replacement proof) == R.CoGReflFun (R.TVar 1) (R.KCoAllDom (R.RCoSym (R.RCoVar 0)))

promotedConstructor :: Bool
promotedConstructor =
    let e = I.ECon 0 0 [] [R.TagTm] [] [] [I.EVar (FS FZ)] :: I.Expr Target
     in case O.forgetReflect e of
            Refl -> I.forgetTy (O.reflect e) == R.TPro 0 0 [] [R.TVar 1]

retainedConstructor :: Bool
retainedConstructor =
    let e = I.ECon 0 0 [] [R.TagPrim] [] [] [I.EVar FZ] :: I.Expr Target
     in case O.forgetReflect e of
            Refl -> I.forgetTy (O.reflect e) == R.TTm (R.ECon 0 0 [] [R.TagPrim] [] [] [R.EVar 0])

main :: IO ()
main = unless indexedOperations (fail "bounded weakening, coherent substitution or reflection") >> putStrLn "PASS bounded open operations and raw projection"
