{-# LANGUAGE DependentTypes #-}

-- | Force checked family declarations, signature-indexed instances and rejection controls.
module FamilyConformance (checkFamilyKernel) where

import Control.Monad (unless)
import DHCore.Dep.Check
import DHCore.Dep.EraseThm (eraseTerm)
import DHCore.Dep.Family.Equation
import DHCore.Dep.Family.Pattern
import DHCore.Dep.Force (coSize, derivSize, wfSigSize)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig
import DHCore.Dep.Step (CastRValue (..), Value (..))
import DHCore.Dep.Syntax
import Data.Maybe (isNothing)

checkFamilyKernel :: IO ()
checkFamilyKernel = do
    let bool = TCon 0
        other = TCon 1
        family = 2
        args = [KType]
        first = MkFamilyRule [] [Constructor 0 []] bool
        later = MkFamilyRule args [Capture] (TVar 0)
        dataDecl = MkDecl [] [MkCon []]
        sig = [dataDecl, dataDecl, MkFamilyDecl args ClosedEquations [first, later]]
        good = CoFamily family 0 [] [bool]
        fallback = CoFamily family 1 [other] [other]
        yes msg co l r = case coSynth sig NoRoles [] co of
            Just (CoSynth a b pf) | a == l && b == r && coSize pf > 0 -> pure ()
            _ -> fail msg
        no msg co = unless (isNothing (coSynth sig NoRoles [] co)) (fail msg)
    case wfSig sig of
        Just wf | wfSigSize wf > 0 -> pure ()
        _ -> fail "well-formed closed family rejected"
    yes "first axiom" good (TFam family [bool]) bool
    yes "later axiom" fallback (TFam family [other]) other
    yes "nominal congruence" (CoFamilyCong family [CoRefl bool]) (TFam family [bool]) (TFam family [bool])
    no "accepted forged LHS" (CoFamily family 0 [] [other])
    no "accepted earlier incompatible branch" (CoFamily family 1 [bool] [bool])
    no "accepted invalid branch index" (CoFamily family 2 [] [bool])
    no "accepted wrong argument count" (CoFamily family 1 [] [other])
    no "accepted family-based apartness" (CoFamily family 1 [TFam family [bool]] [TFam family [bool]])
    unless (isNothing (checkKind sig NoRoles [] (TCon family) KType)) (fail "family accepted as rigid constructor")
    unless (isNothing (wfSig [dataDecl, MkFamilyDecl args OpenEquations [first, later]])) (fail "overlapping open rules accepted")
    unless (isNothing (wfSig [dataDecl, MkFamilyDecl args ClosedEquations [MkFamilyRule [] [Capture] bool]])) (fail "wrong family capture count accepted")
    let withNew = sig ++ [MkNewDecl [] bool]
        forgedRole = RCoCon family [RARep (RCoNew 3 [])]
    unless (isNothing (checkRCoClosed withNew forgedRole)) (fail "family argument accepted representational newtype evidence")
    let con = ECon 0 0 [] [] [] [] []
        cast = ECast con (CoSym good)
    case checkClosed sig cast of
        Just (Checked ws t pf) | t == TFam family [bool] && derivSize pf > 0 -> case eval sig ws 2 cast pf of
            Evaluated v _ (VCastR (CRVCast _ _ _)) final | derivSize final > 0 && eraseTerm v == eraseTerm con && eraseTerm cast == eraseTerm con -> pure ()
            _ -> fail "family cast did not reach the erased constructor value"
        _ -> fail "family-headed constructor cast rejected"
    putStrLn "PASS checked family declarations, 3 nominal coercions, 9 rejection controls and constructor cast"
