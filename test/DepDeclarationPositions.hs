-- | Declaration requests may differ at one matchable parameter while retaining the same number of rigid heads.
module DepDeclarationPositions (positionFormationChecks) where

import DHCore.Dep.Check (DeclarationRequest (..), wfSig, wfSigPlan)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Decl (..), Entry (..))
import Data.Maybe (isJust, isNothing)
import Data.Nat.Dependent (Nat (..))

-- | The finite chain swaps the rigid position before both arguments become rigid.
positionFormationChecks :: [(String, Bool)]
positionFormationChecks =
    let z = Zero
        tag = Succ z
        idxA = Succ tag
        idxB = Succ idxA
        rigid = TCon (Succ idxB)
        fn = KFun matchableTy KType (KFun matchableTy KType KType)
        kindArgs = [fn, fn]
        ctx = [EType fn, EType fn]
        con d = foldl TApp (TCon d)
        via args = ECast (EFix (TFam z (reverse args)) (EVar z)) (CoFamily z z args (reverse args))
        piece i h a b next =
            let argument = con i [a, b, TTm (via next)]
                projection = CoAppR (CoRefl (TApp (TApp h argument) TMatchability))
             in TTm (ECast (EMatch Matchable) projection)
        rhs a b = con tag [piece idxA a a b [rigid, a], piece idxB b a b [a, rigid]]
        x = TVar (Succ z)
        y = TVar z
        sig =
            [ MkFamilyDecl kindArgs ClosedEquations [MkFamilyRule kindArgs [Capture, Capture] (rhs x y)]
            , MkDecl [KTy TMatchability, KTy TMatchability] []
            , MkDecl (kindArgs ++ [KTy (rhs rigid x)]) []
            , MkDecl (kindArgs ++ [KTy (rhs x rigid)]) []
            , MkDecl [KType, KType] []
            ]
     in [ ("reject separate rigid argument positions without a plan: the declaration kind depends on itself", isNothing (wfSig sig))
        , ("reject a checked intermediate declaration instance: the declaration kind depends on itself", isNothing (wfSigPlan sig [Instance ctx (rhs rigid x)]))
        , ("reject an ill-kinded intermediate declaration instance", isNothing (wfSigPlan sig [Instance ctx (TApp TMatchability TMatchability)]))
        ]
