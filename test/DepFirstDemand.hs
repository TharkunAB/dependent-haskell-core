{-# LANGUAGE DependentTypes #-}

-- | Test the first observed occurrence in local rules and strict runtime contexts.
module DepFirstDemand (firstDemandTests) where

import DHCore.Dep.EraseThm.Step
import DHCore.Dep.Prim (Binary (..))
import DHCore.Dep.ScopedSelector.Demand
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax (ExistsFlag (..), Expr (..), Kind (..), MatchFlag (..), PrimLit (..), SlotTag (..), TermMode (..), Ty (..))
import Data.Nat.Dependent (Nat (..))

firstDemandTests :: [(String, Bool)]
firstDemandTests =
    [
        ( "local let ignores a diverging suspended package"
        , case first [EFix TMatchability (EVar Zero)] (RLet (RVar Zero) RAbsurd) RSLet of
            BodyStep RSLet _ -> True
            _ -> False
        )
    ,
        ( "package supplies the lambda used for beta"
        , case first [EPack (TExists ImplicitExists KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)) TMatchability (ELam ModeP TMultMany TMatchability (EVar Zero))] (RApp (RVar Zero) RAbsurd) RSBeta of
            FirstDemand (InApp Variable) (Head Innermost RVLam) -> True
            _ -> False
        )
    ,
        ( "case observes the constructor of an already-valued package"
        , case first [EPack (TExists ImplicitExists KType TMatchability) TMatchability (EMatch Matchable)] (RCase (RVar Zero) [RAbsurd]) (RSCase ReadyEnd LHere) of
            FirstDemand (InCase Variable) (Head Innermost (RVCon ReadyEnd)) -> True
            _ -> False
        )
    ,
        ( "nested eliminators demand the enclosing package cursor"
        , case first [EMatch Unmatchable, EFix (TExists ImplicitExists KType TMatchability) (EVar Zero)] (RUnbox (RCoApp (RCaseR (RCaseLit (RVar (Succ (Succ Zero))) [] [] RAbsurd) []))) (RSUnboxCong (RSCoAppCong (RSCaseRScrut (RSCaseLitScrut RSFix)))) of
            FirstDemand (InUnbox (InCoApp (InCaseR (InCaseLit Variable)))) (Cursor (Enclosing Innermost) RSFix) -> True
            _ -> False
        )
    ,
        ( "strict constructor skips an erased and a lazy field"
        , case first [EFix (TExists ImplicitExists KType TMatchability) (EVar Zero)] (RCon Zero Zero [TagTy, TagTm, TagPrim] [RVar Zero, RVar Zero]) (RSConField (FieldPastErased EraseTy (FieldPastLazy LazyTm (FieldHere RSFix)))) of
            FirstDemand (InConstructor (PastErased EraseTy (PastLazy LazyTm (StrictHere Variable)))) (Cursor Innermost RSFix) -> True
            _ -> False
        )
    ,
        ( "a substituted literal enables a later strict field step"
        , case first [ELit (LWord BZero)] (RCon Zero Zero [TagPrim, TagPrim] [RVar Zero, RFix (RVar Zero)]) (RSConField (FieldPastPrim (FieldHere RSFix))) of
            FirstDemand (InConstructor (StrictHere Variable)) (Head Innermost RVLit) -> True
            _ -> False
        )
    ,
        ( "retained case demands the last unready constructor field"
        , case first [ELit (LWord BZero)] (RCaseR (RCon Zero Zero [TagPrim, TagPrim] [RLit (LWord BZero), RVar Zero]) [RAbsurd]) (RSCaseR (ReadyPrim (ReadyPrim ReadyEnd)) LHere) of
            FirstDemand (InCaseR (InConstructor (PastLiteral (StrictHere Variable)))) (Head Innermost RVLit) -> True
            _ -> False
        )
    ]
