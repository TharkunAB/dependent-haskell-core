{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Closed reducibility of an ordinary unary structural fixed point.
module DHCore.Dep.Logical.FixDataClosed (fixDataRedClosed) where

import DHCore.Dep.AppendixC.Determinacy (tyUnique)
import DHCore.Dep.Logical.FixDataApplication (ClosedCall (..), reduceDataCall)
import DHCore.Dep.Logical.FixDataCaseClosed (ClosedBody, closedStructuralCase)
import DHCore.Dep.Logical.FixDataFields (FixAltsShape)
import DHCore.Dep.Logical.FixDataSteps (UnfoldedDataFix, unaryBeta, unaryFixStep)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, dataFix (..))
import DHCore.Dep.Logical.NbE (ArrVal (..), Red0, RedArr (..))
import DHCore.Dep.Logical.Open.Steps (preserveNcs)
import DHCore.Dep.Logical.Skeleton (SkelTy (..))
import DHCore.Dep.Sig (Con, Decl (..), Is (..), Lookup, RoleTable, Sig)
import DHCore.Dep.Step (stepTarget)
import DHCore.Dep.Syntax (Expr (..), TermMode, Ty (..), tConApp (..))
import DHCore.Dep.Typing (HasType (..), NonCastSteps (..), Star (..), WfSig)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Every closed application is reducible when each branch premise is reducible.
fixDataRedClosed ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (args :: List Ty) (kept :: List SkelTy) (sk :: SkelTy) ->
    foreach (a :: Ty) (dom :: Ty) (tm :: TermMode) (mp :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    WfSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    FixAltsShape d (tConApp d args) Zero cs alts ->
    HasType sig [] (dataFix a dom tm mp [] q r alts) (TArr m mf mult (tConApp d args) res) ->
    ClosedBody sig rt sk d args kept cs (dataFix a dom tm mp [] q r alts) (UnfoldedDataFix (dataFix a dom tm mp [] q r alts) tm mp dom q r alts) alts ->
    Red0 sig rt (SKArr (SKCon d kept) sk) (dataFix a dom tm mp [] q r alts)
fixDataRedClosed sig rt d args kept sk a dom tm mp q r alts ws ld shapes df run =
    let fix = dataFix a dom tm mp [] q r alts
        step = unaryFixStep @sig @[] a dom tm mp q r alts
     in case stepTarget sig [] fix step of
            il@(Is (ELam tm1 mp1 dom1 body)) ->
                let lam = ELam tm1 mp1 dom1 body
                    unfold = NCSStep Refl step NCSRefl
                    dl = preserveNcs sig [] ws fix lam df unfold
                 in RedArr
                        il
                        (AVBareLam (Is tm1) (Is mp1) (Is dom1) (Is body) (StarStep step StarRefl))
                        ( \(Is u) dapp mu -> case dapp of
                            TyAppR dl' _ -> case tyUnique dl dl' of {}
                            TyApp dl' du -> case tyUnique dl dl' of
                                Refl ->
                                    case reduceDataCall sig rt d args sk fix lam q r alts u ws unfold (unaryBeta fix dom tm mp q r alts) dl du (closedStructuralCase sig rt d args kept sk fix lam q r alts ws ld shapes run) mu of
                                        ClosedCall _ result -> result
                        )
