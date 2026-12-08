{-# LANGUAGE DependentTypes #-}

-- | Closed evaluation and source boundaries for private existential binders.
module DepPrivate (privateTests) where

import DHCore.Dep.Check (Checked (..), checkClosed, checkKind, checkRCoClosed, checkRolesOf, stepOf, wfSig)
import DHCore.Dep.EraseThm (eraseTerm, rStepOf)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Con (..), Decl (..), Slot (..))
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))

schema :: Ty
schema = TExists ExplicitExists KType TMatchability

packed :: Expr
packed = EPack schema TMatchability (EMatch Matchable)

original :: Expr
original = ELet TMultMany schema packed (EVar Zero)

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
        source = EUnpack TMultMany schema original TMatchability body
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
     in atStep 5 (EUnpack TMultMany schema loop schema body) == Just result && unreflect (THidden loop) == ETy (THidden loop)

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
                && isNothing (checkClosed [] (EUnpack TMultMany indexPackage indexValue TMatchability (EVar Zero)))
                && isNothing (stepOf [] cr (EUnpack TMultMany indexPackage indexValue TMatchability (EVar Zero)))
                && isNothing (stepOf [] cr (EUnpack TMultMany (TExists ExplicitExists (KUnboxed IntRep) TMatchability) packed TMatchability (EVar Zero)))

-- | Repacking the later occurrence must replay its own let after the first real observation.
observedAgain :: Bool
observedAgain =
    let sg = [MkDecl [KTy TMatchability] [MkCon [SField TMultMany TMatchability]]]
        sch = TExists ExplicitExists (KTy TMatchability) (TApp (TCon Zero) (TVar Zero))
        w = matchableTy
        x = ECon Zero Zero [w] [TagTm] [] [] [EMatch Matchable]
        end = EPack sch w x
        other = EPack sch unmatchableTy (ECon Zero Zero [unmatchableTy] [TagTm] [] [] [EMatch Matchable])
        original = ELet TMultMany sch end (EVar Zero)
        arm = ELam ModeP TMultMany TMatchability (EPack sch (TVar 2) (EVar 1))
        src = EObservedCase sch original original sch [arm]
        wrongArm = ELam ModeP TMultMany TMatchability (EPack sch unmatchableTy (EVar 1))
        at fuel = case checkClosed sg src of
            Just (Checked ws _ de) -> case eval sg ws fuel src de of
                OutOfFuel e _ d | derivSize d > 0 -> Just e
                Evaluated e _ _ d | derivSize d > 0 -> Just e
                _ -> Nothing
            Nothing -> Nothing
        before = EPack sch w (EObservedField sch original end)
        after = EPack sch w (EObservedField sch end end)
        cast = ECastR end (RCoRefl sch)
        castSource = EObservedCase sch cast cast sch [arm]
        adapted :: Expr -> Bool
        adapted (EPack _ (TTm (ECast (EMatch Matchable) (CoKindDom (KCoAllDom (RCoPackPush _ _ _ _))))) _) = True
        adapted _ = False
        castOK = case checkClosed sg castSource of
            Just (Checked ws _ d) -> case eval sg ws 40 castSource d of
                Evaluated e _ _ result -> derivSize result > 0 && adapted e && eraseTerm e == eraseTerm end
                _ -> False
            Nothing -> False
     in at 4 == Just before
            && at 5 == Just after
            && at 6 == Just end
            && rStepOf (eraseTerm before) == Just (eraseTerm after)
            && castOK
            && isNothing (checkClosed sg (EObservedCase sch original original sch [wrongArm]))
            && isNothing (checkClosed sg (EObservedCase sch original end sch [arm]))
            && isNothing (checkClosed sg (EObservedField sch original end))
            && eraseTerm other == eraseTerm end
            && isNothing (checkClosed sg (EObservedCase sch other end sch [arm]))

privateTests :: [(String, Bool)]
privateTests =
    [ ("a reifiable field resumes its original occurrence after the first observation", observedAgain)
    , ("two private fields advance independently in typed and runtime steps", occurrences)
    , ("a package retains the original hidden witness over divergence", witnessOnly)
    , ("private witnesses, fields and replay have no raw source introduction", privateBoundary)
    ]
