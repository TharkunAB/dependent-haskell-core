{-# LANGUAGE DependentTypes #-}

-- | Closed evaluation and source boundaries for private existential binders.
module DepPrivate (privateTests) where

import DHCore.Dep.Check (Checked (..), checkClosed, checkKind, checkRCoClosed, checkRolesOf, stepOf, wfSig)
import DHCore.Dep.EraseThm (eraseTerm, rStepOf)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))

schema :: Ty
schema = TExists ExplicitExists KType TMatchability

packed :: Expr
packed = EPack schema TMatchability (EMatch Matchable)

original :: Expr
original = ELet schema packed (EVar Zero)

loop :: Expr
loop = EFix schema (EVar Zero)

-- | Return the term reached in the given number of steps with its derivation forced.
atStep :: Nat -> Expr -> Maybe Expr
atStep fuel e = case checkClosed [] e of
    Just (Checked ws _ de) -> case eval [] ws fuel e de of
        Evaluated result _ _ final | derivSize final > 0 -> Just result
        OutOfFuel result _ final | derivSize final > 0 -> Just result
        _ -> Nothing
    Nothing -> Nothing

-- | One demand advances its own package, while a second occurrence stays suspended.
occurrences :: Bool
occurrences =
    let body = ECaseMatch (EVar Zero) TMatchability (EVar Zero) (EMatch Unmatchable)
        source = EUnpack schema original TMatchability body
        first = ECaseMatch (EPrivateField schema original original) TMatchability (EPrivateField schema original original) (EMatch Unmatchable)
        second = ECaseMatch (EPrivateField schema original packed) TMatchability (EPrivateField schema original original) (EMatch Unmatchable)
     in atStep 1 source == Just first
            && atStep 2 source == Just second
            && rStepOf (eraseTerm source) == Just (eraseTerm first)
            && rStepOf (eraseTerm first) == Just (eraseTerm second)
            && fmap eraseTerm (atStep 40 source) == Just (eraseTerm (EMatch Matchable))

-- | The result retains its true private witness without forcing a looping package.
witnessOnly :: Bool
witnessOnly =
    let body = EPack schema (TVar (Succ Zero)) (EMatch Unmatchable)
        result = EPack schema (THidden loop) (EMatch Unmatchable)
     in atStep 5 (EUnpack schema loop schema body) == Just result && unreflect (THidden loop) == ETy (THidden loop)

-- | Only the typed reduction can produce private fields and their replay evidence.
privateBoundary :: Bool
privateBoundary = case wfSig [] of
    Nothing -> False
    Just ws ->
        let cr = checkRolesOf [] ws
            indexPackage = TExists ImplicitExists (KTy TMatchability) TMatchability
            indexValue = EPack indexPackage (TTm (EMatch Matchable)) (EMatch Unmatchable)
         in isNothing (checkKind [] cr [] (THidden original) KType)
                && isNothing (checkKind [] cr [] (THidden original) (KTy TMatchability))
                && isNothing (checkClosed [] (EPrivateField schema original packed))
                && isNothing (checkRCoClosed [] (RCoReplay TMatchability TMatchability original packed))
                && isNothing (checkClosed [] (EUnpack indexPackage indexValue TMatchability (EVar Zero)))
                && isNothing (stepOf [] (EUnpack indexPackage indexValue TMatchability (EVar Zero)))
                && isNothing (stepOf [] (EUnpack (TExists ExplicitExists (KUnboxed IntRep) TMatchability) packed TMatchability (EVar Zero)))

privateTests :: [(String, Bool)]
privateTests =
    [ ("two private fields advance independently in typed and runtime steps", occurrences)
    , ("a package retains the original hidden witness over divergence", witnessOnly)
    , ("private witnesses, fields and replay have no raw source introduction", privateBoundary)
    ]
