{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Closing a dynamic Bool index selects the nominal equation of its proof.
module OpenPointwise (main) where

import Control.Monad (unless)
import DHCore.Dep.Check (check, checkedRolesOf, wfSig)
import DHCore.Dep.Context (NoCoer (..), coEnds)
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Erase (eraseE (..), eraseReflect)
import DHCore.Dep.FunExt.ClosedEnum (logicalBoolSettlement)
import DHCore.Dep.FunExt.GroundArrow (GroundSettlement (..), GroundValue (..))
import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..))
import DHCore.Dep.FunExt.PointwiseNominal
import DHCore.Dep.FunExt.PointwiseOpen
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalBinding)
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.Neutral (Ne (..))
import DHCore.Dep.Logical.Open.FundBase (worldHere)
import DHCore.Dep.Logical.Open.Relation (World (..), worldId)
import DHCore.Dep.Logical.Open.SemSub (semSubId, semSubShift)
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..))
import DHCore.Dep.Logical.SubAction (actEAt, actTyAt (..))
import DHCore.Dep.Logical.SubActionWk (shiftSL (..))
import DHCore.Dep.Logical.SubstIdList (IdFixes (..), idSL (..))
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Logical.Wk (WkExt (..))
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing hiding (Sig)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Tuple (Unit)

-- | Exact Bool and nominal equality declarations.
sig :: Sig
sig = [MkDecl [] [MkCon [], MkCon []], MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]]

-- | The signature lookup for the pointwise nominal equation.
eqDecl :: Lookup sig (Succ Zero) NominalEqualityDecl
eqDecl = LThere LHere

-- | Bool is a logical runtime type in each context.
boolKind :: LogicalKind sig g L0 (TCon Zero) KType
boolKind = LKConApp (Is Zero) (Is []) LHere LKArgsNil

-- | Identity at the kernel Bool datatype.
identity :: Expr
identity = ELam ModeL TMultMany (TCon Zero) (EVar Zero)

-- | The endpoint that retains an actual application to the bound index.
leftEnd :: Nat -> Ty
leftEnd n = TTm (EApp identity (EVar n))

-- | Nominal equality between an identity application and the original index.
equation :: Nat -> Ty
equation n = tConApp (Succ Zero) [TCon Zero, leftEnd n, TVar n]

-- | A typed proof of the equation before case selection.
reflAtIndex :: Expr
reflAtIndex =
    ECon
        (Succ Zero)
        Zero
        [TCon Zero, leftEnd Zero, TVar Zero]
        [TagCo]
        []
        [RANom (CoSym (CoStep (EApp identity (EVar Zero)) (EVar Zero)))]
        []

-- | The witness first demands its retained input.
witness :: Expr
witness = ELamR ModeL Required TMultMany (TCon Zero) (ECase TMultMany (EVar Zero) (equation Zero) [reflAtIndex, reflAtIndex])

-- | Rebuild the equality proposition from the actual slot inside its arm.
arm :: Expr
arm =
    ECon
        (Succ Zero)
        Zero
        [TCon Zero, leftEnd (Succ Zero), TVar (Succ Zero)]
        [TagCo]
        []
        [RANom (CoVar Zero)]
        []

-- | Recover the ordinary open case typing and the logical witness typing.
checkFixture :: foreach (f :: Expr) (lhs :: Ty) (rhs :: Ty) (branch :: Expr) -> LogicalWfSig sig -> IO Unit
checkFixture f lhs rhs branch wf@(MkLogicalWfSig _ ws _ _) =
    let roles = checkedRolesOf sig ws
     in case ( check sig roles [ERet (TCon Zero)] (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs])
             , check sig roles [ERet (TCon Zero)] (ECase TMultMany (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) [ECoLam rhs lhs branch]) (tConApp (Succ Zero) [TCon Zero, lhs, rhs])
             ) of
            (Just dw, Just dc) -> case recognizeLogicalBinding sig roles [ERet (TCon Zero)] (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) dw of
                Just logical -> do
                    checkOpen f lhs rhs branch wf logical dc
                    checkClosed f lhs rhs branch wf logical dc (EApp identity (ECon Zero (Succ Zero) [] [] [] [] []))
                Nothing -> fail "open witness lacks logical typing"
            _ -> fail "kernel rejects the original open witness or case"

-- | The identity world for one retained Bool leaves the case neutral.
checkOpen ::
    foreach (f :: Expr) (lhs :: Ty) (rhs :: Ty) (branch :: Expr) ->
    LogicalWfSig sig ->
    LogicalHasType sig [ERet (TCon Zero)] L0 (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) ->
    HasType sig [ERet (TCon Zero)] (ECase TMultMany (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) [ECoLam rhs lhs branch]) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) ->
    IO Unit
checkOpen f lhs rhs branch wf@(MkLogicalWfSig rt ws ls lr@(MkLeastRoles rsig _)) logical typed =
    let wd = worldId (LWCRet boolKind LWCNil) (NTVRet NTVNil) (NCRet NCNil)
     in case openPointwiseMatch
            sig
            rt
            [ERet (TCon Zero)]
            [ERet (TCon Zero)]
            (idSL [ERet (TCon Zero)])
            (Succ Zero)
            TMultMany
            (EApp f (EVar Zero))
            (tConApp (Succ Zero) [TCon Zero, lhs, rhs])
            (TCon Zero)
            lhs
            rhs
            branch
            ws
            ls
            lr
            wd
            (semSubId sig rt rsig [ERet (TCon Zero)] wd (IFCons Refl IFNil))
            eqDecl
            logical
            typed of
            OpenPointwiseNeutral _ (NeCase (NeCase (NeVar EHere))) steps _ -> do
                unless (countSteps steps == 1) (fail "the open scrutinee did not retain the original demanded case")
                putStrLn "PASS retained variable keeps both the witness case and Refl case neutral"
                checkWeakened f lhs rhs branch wf logical typed
            _ -> fail "the open witness entered an arm"

-- | Extending the target preserves the older neutral index.
checkWeakened ::
    foreach (f :: Expr) (lhs :: Ty) (rhs :: Ty) (branch :: Expr) ->
    LogicalWfSig sig ->
    LogicalHasType sig [ERet (TCon Zero)] L0 (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) ->
    HasType sig [ERet (TCon Zero)] (ECase TMultMany (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) [ECoLam rhs lhs branch]) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) ->
    IO Unit
checkWeakened f lhs rhs branch (MkLogicalWfSig rt ws ls lr@(MkLeastRoles rsig _)) logical typed =
    let wf = LWCRet boolKind LWCNil
        wd = worldId wf (NTVRet NTVNil) (NCRet NCNil)
        ext = World (ExtStep (ERet (TCon Zero)) ExtId) (LWCRet boolKind wf) (NTVRet (NTVRet NTVNil)) (NCRet (NCRet NCNil))
        original = semSubId sig rt rsig [ERet (TCon Zero)] wd (IFCons Refl IFNil)
        weakened = semSubShift sig rt rsig [ERet (TCon Zero)] [ERet (TCon Zero)] (idSL [ERet (TCon Zero)]) (ERet (TCon Zero)) ext original
     in case openPointwiseMatch
            sig
            rt
            [ERet (TCon Zero), ERet (TCon Zero)]
            [ERet (TCon Zero)]
            (shiftSL (idSL [ERet (TCon Zero)]))
            (Succ Zero)
            TMultMany
            (EApp f (EVar Zero))
            (tConApp (Succ Zero) [TCon Zero, lhs, rhs])
            (TCon Zero)
            lhs
            rhs
            branch
            ws
            ls
            lr
            (worldHere ext)
            weakened
            eqDecl
            logical
            typed of
            OpenPointwiseNeutral _ (NeCase (NeCase (NeVar (EThere EHere)))) steps _ -> do
                unless (countSteps steps == 1) (fail "weakening changed the witness demand")
                putStrLn "PASS adding a retained binder leaves the older Bool index neutral"
            _ -> fail "the weakened witness changed the index or entered an arm"

-- | Apply the same checked open case at a closed Bool with a retained beta redex.
checkClosed ::
    foreach (f :: Expr) (lhs :: Ty) (rhs :: Ty) (branch :: Expr) ->
    LogicalWfSig sig ->
    LogicalHasType sig [ERet (TCon Zero)] L0 (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) ->
    HasType sig [ERet (TCon Zero)] (ECase TMultMany (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) [ECoLam rhs lhs branch]) (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) ->
    foreach (x :: Expr) ->
    IO Unit
checkClosed f lhs rhs branch wf@(MkLogicalWfSig _ ws _ _) logical typed x =
    let roles = checkedRolesOf sig ws
     in case check sig roles [] x (TCon Zero) of
            Just operand -> case recognizeLogicalBinding sig roles [] x (TCon Zero) operand of
                Just lx -> case closedRetainedPointwiseMatch sig Zero (Succ Zero) TMultMany f (tConApp (Succ Zero) [TCon Zero, lhs, rhs]) lhs rhs branch x wf eqDecl boolKind lx logical typed of
                    matched@(PointwiseMatch co evidence steps _) -> case coEnds sig [] co evidence of
                        Is2 right left -> do
                            unless (right == reflect x && left == TTm (EApp identity x)) (fail "the selected equation changed its closed endpoints")
                            unless (countSteps steps == 5) (fail ("unexpected argument/proof/case steps " ++ show (countSteps steps)))
                            let closedBranch = substE Zero (coerRepl co) (actEAt Zero (Succ Zero) (SLCons (RANom (CoRefl unitBody)) x SLNil) branch)
                                expectedBranch = ECon (Succ Zero) Zero [TCon Zero, TTm (EApp identity x), reflect x] [TagCo] [] [RANom co] []
                            unless (closedBranch == expectedBranch) (fail "the closed arm did not use the selected nominal slot")
                            case eqTy right (reflect x) of
                                Just Refl -> case eraseReflect x of
                                    Refl -> do
                                        unless
                                            ( observeOperand
                                                x
                                                wf
                                                lx
                                                (pointwiseMatchObservations sig left right wf matched (Succ Zero))
                                            )
                                            $ fail "the selected equation did not justify the original Bool observation"
                                        putStrLn "PASS closed noncanonical Bool selects its nominal slot and matches the actual Bool observation"
                                Nothing -> fail "the nominal slot has the wrong right endpoint"
                Nothing -> fail "closing operand lacks logical typing"
            Nothing -> fail "kernel rejects the closing operand"

-- | Instantiate the backwards observation with the actual retained operand's reduction.
observeOperand ::
    foreach (x :: Expr) ->
    LogicalWfSig sig ->
    LogicalHasType sig [] L0 x (TCon Zero) ->
    ConstructorObservation sig (Succ Zero) lhs (eraseE x) ->
    Bool
observeOperand x wf typed (ObserveSucc _ backward) =
    case logicalBoolSettlement sig Zero x wf LHere typed of
        GroundSettlement _ _ BoolFalse _ trace -> checkMatch (backward (Succ Zero) Zero [] trace)
        GroundSettlement _ _ BoolTrue _ trace -> checkMatch (backward (Succ Zero) (Succ Zero) [] trace)

-- | A matched Bool uses the same nullary constructor after reduction.
checkMatch :: ConstructorMatch sig Zero d i [] other -> Bool
checkMatch (MatchConstructor [] trace _) = countSteps trace > 0
checkMatch (MatchConstructor (_ : _) _ _) = False

-- | Count the checked small steps of the fixture.
countSteps :: Star step a b -> Int
countSteps StarRefl = 0
countSteps (StarStep _ rest) = 1 + countSteps rest

-- | Check both target worlds of the same proof.
main :: IO Unit
main = case (wfSig sig, checkLogicalSig sig) of
    (Just ws, Just ls) -> checkFixture witness (leftEnd Zero) (TVar Zero) arm (mkLogicalWfSig sig ws ls)
    _ -> fail "open pointwise fixture signature failed validation"
