{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Replay the two retained matches and the nominal Pair cast in an open world.
module OpenPointwisePair (main) where

import Control.Monad (unless)
import DHCore.Dep.Check (CheckRoles, check, checkKind, checkedRolesOf, wfSig)
import DHCore.Dep.Context (NoCoer (..), coEnds)
import DHCore.Dep.Eq (eqCo, eqE, eqTy)
import DHCore.Dep.FunExt.PointwiseNominal (NominalEqualityDecl)
import DHCore.Dep.FunExt.PointwisePair
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalBinding, recognizeLogicalKind0)
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..))
import DHCore.Dep.Logical.Neutral (Ne (..))
import DHCore.Dep.Logical.Open.Fundamental (fundamentalO)
import DHCore.Dep.Logical.Open.Relation (World, worldId)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubId)
import DHCore.Dep.Logical.SubActionWk (shiftSL (..))
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEntryAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubstIdList
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Logical.Wk (Wk (WkId))
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Subst (Hit (HitRet))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing hiding (Sig)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Unit)

-- | Bool, nominal equality, SBool and Pair with separate singleton fields.
fixtureSig :: Sig
fixtureSig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]
    , MkDecl [KTy (TCon Zero)]
        [ MkCon [SEq (MkEqn (TVar Zero) (TPro Zero Zero [] []))]
        , MkCon [SEq (MkEqn (TVar Zero) (TPro Zero (Succ Zero) [] []))]
        ]
    , MkDecl [KTy (TCon Zero), KTy (TCon Zero)]
        [ MkCon
            [ SField TMultMany (TApp (TCon (Succ (Succ Zero))) (TVar (Succ Zero)))
            , SField TMultMany (TApp (TCon (Succ (Succ Zero))) (TVar (Succ Zero)))
            ]
        ]
    ]

-- | The signature indices of the checked equality and pair.
nominal, pair :: Nat
nominal = Succ Zero
pair = Succ (Succ (Succ Zero))

-- | The lookup expected by the open nominal equality theorem.
eqDecl :: Lookup fixtureSig (Succ Zero) NominalEqualityDecl
eqDecl = LThere LHere

-- | Bool is a logical runtime type in each context.
boolKind :: LogicalKind fixtureSig g L0 (TCon Zero) KType
boolKind = LKConApp (Is Zero) (Is []) LHere LKArgsNil

-- | A distinct syntactic endpoint which computes to its operand.
identity :: Expr
identity = ELam ModeL TMultMany (TCon Zero) (EVar Zero)

-- | The left endpoint retains a reducible application to the exact operand.
lhs :: Expr -> Ty
lhs x = TTm (EApp identity x)

-- | The witness demands the retained operand before exposing the equation.
witness :: Expr
witness =
    let ts = [TCon Zero, TTm (EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) (EVar Zero)), TVar Zero]
        proof = ECon nominal Zero ts [TagCo] [] [RANom (CoSym (CoStep (EApp identity (EVar Zero)) (EVar Zero)))] []
     in ELamR ModeL Required TMultMany (TCon Zero) (ECase TMultMany (EVar Zero) (tConApp nominal ts) [proof, proof])

-- | Both operands share two retained Bool slots. The Pair is at the head.

-- | The retained Pair cast, after weakening the payload under both slots.
pairCasesSyntax ::
    foreach (p1 :: Expr) (l1 :: Ty) (r1 :: Ty) (p2 :: Expr) (l2 :: Ty) (r2 :: Ty) ->
    Is (PairCases (Succ (Succ (Succ Zero))) (EVar Zero) TMultMany p1 l1 r1 TMultMany p2 l2 r2)
pairCasesSyntax p1 l1 r1 p2 l2 r2 =
    Is
        ( ECase TMultMany p1 (tConApp (Succ (Succ (Succ Zero))) [r1, r2])
            [ ECoLam r1 l1
                ( ECase TMultMany (shiftE Zero p2) (shiftTy Zero (tConApp (Succ (Succ (Succ Zero))) [r1, r2]))
                    [ ECoLam (shiftTy Zero r2) (shiftTy Zero l2)
                        (ECastR (EVar (Succ (Succ Zero))) (RCoSub (CoCon (Succ (Succ (Succ Zero))) [CoSym (CoVar (Succ Zero)), CoSym (CoVar Zero)])))
                    ]
                )
            ]
        )

-- | Change only the two local coercion references in the original arm.
swapSlots :: Expr -> Expr
swapSlots (ECase q1 p1 out [ECoLam r1 l1 (ECase q2 p2 innerOut [ECoLam r2 l2 (ECastR payload (RCoSub (CoCon d [one, two])))])]) =
    ECase q1 p1 out [ECoLam r1 l1 (ECase q2 p2 innerOut [ECoLam r2 l2 (ECastR payload (RCoSub (CoCon d [two, one])))])]
swapSlots e = e

-- | The trace discriminates first neutral, second neutral and two selected equations.
data Wanted = FirstNeutral | SecondNeutral | Selected

-- | Build the shared world with the typed Pair available as a payload variable.
testWorld :: foreach (f :: Expr) (x :: Expr) (y :: Expr) -> LogicalWfSig fixtureSig -> Wanted -> IO Unit
testWorld f x y (MkLogicalWfSig rt ws ls lr@(MkLeastRoles rsig _)) expect =
    let roles = checkedRolesOf fixtureSig ws
        payload = tConApp pair [lhs x, lhs y]
     in case checkKind fixtureSig roles [ERet (TCon Zero), ERet (TCon Zero)] payload KType of
            Nothing -> fail "Pair payload type does not kind-check"
            Just kp -> case recognizeLogicalKind0 fixtureSig [ERet (TCon Zero), ERet (TCon Zero)] payload kp of
                Nothing -> fail "Pair payload type cannot enter the logical world"
                Just lp -> case eqTy (actTyAt (Succ (Succ Zero)) Zero (idSL [ERet (TCon Zero), ERet (TCon Zero)]) payload) payload of
                    Nothing -> fail "identity changed the Pair payload type"
                    Just Refl ->
                        let g = ETerm payload : [ERet (TCon Zero), ERet (TCon Zero)]
                            wc = LWCTerm lp (LWCRet boolKind (LWCRet boolKind LWCNil))
                            wd = worldId wc (NTVTerm (NTVRet (NTVRet NTVNil))) (NCTerm (NCRet (NCRet NCNil)))
                            ss = semSubId fixtureSig rt rsig g wd (IFCons Refl (IFCons Refl (IFCons Refl IFNil)))
                            ox = shiftE Zero x
                            oy = shiftE Zero y
                            pr = EApp f (EVar Zero)
                         in case logicalWitness f roles of
                                Nothing -> fail "open witness lacks logical typing"
                                Just logical ->
                                    case (logicalAt fixtureSig roles g ox, logicalAt fixtureSig roles g oy) of
                                        (Just lx, Just ly) ->
                                            case (eqE (actEAt (Succ (Succ (Succ Zero))) Zero (idSL g) ox) ox, eqE (actEAt (Succ (Succ (Succ Zero))) Zero (idSL g) oy) oy) of
                                                (Just Refl, Just Refl) ->
                                                    let redX = fundamentalO fixtureSig rt ws ls lr g g (idSL g) L0 ox (TCon Zero) wd ss lx
                                                        redY = fundamentalO fixtureSig rt ws ls lr g g (idSL g) L0 oy (TCon Zero) wd ss ly
                                                        subX = SSCons SSNil (SemHitO (HitRet (Is ox) (logicalToHasType fixtureSig lx)) LTHRet (SPRet boolKind redX))
                                                        subY = SSCons SSNil (SemHitO (HitRet (Is oy) (logicalToHasType fixtureSig ly)) LTHRet (SPRet boolKind redY))
                                                        one =
                                                            pointwiseWitnessAt fixtureSig rt g [ERet (TCon Zero)]
                                                                (SLCons (RANom (CoRefl unitBody)) ox SLNil)
                                                                (Succ Zero) pr (TCon Zero)
                                                                (TTm (EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) (EVar Zero)))
                                                                (TVar Zero) ws ls lr wd subX logical
                                                        two =
                                                            pointwiseWitnessAt fixtureSig rt g [ERet (TCon Zero)]
                                                                (SLCons (RANom (CoRefl unitBody)) oy SLNil)
                                                                (Succ Zero) pr (TCon Zero)
                                                                (TTm (EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) (EVar Zero)))
                                                                (TVar Zero) ws ls lr wd subY logical
                                                     in checkInstances rt g
                                                            (actEAt (Succ (Succ (Succ Zero))) Zero (SLCons (RANom (CoRefl unitBody)) ox SLNil) (EApp f (EVar Zero)))
                                                            (TTm (EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) ox)) (reflect ox)
                                                            (actEAt (Succ (Succ (Succ Zero))) Zero (SLCons (RANom (CoRefl unitBody)) oy SLNil) (EApp f (EVar Zero)))
                                                            (TTm (EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) oy)) (reflect oy) ws wd one two expect
                                                _ -> fail "identity changed a retained argument"
                                        _ -> fail "retained index lacks logical typing"

-- | Recover the logical witness at one open retained Bool.
logicalWitness ::
    foreach (f :: Expr) ->
    CheckRoles fixtureSig ->
    Maybe (LogicalHasType fixtureSig [ERet (TCon Zero)] L0 (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, TTm (EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) (EVar Zero)), TVar Zero]))
logicalWitness f roles =
    case check fixtureSig roles [ERet (TCon Zero)] (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, TTm (EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) (EVar Zero)), TVar Zero]) of
        Just typed -> recognizeLogicalBinding fixtureSig roles [ERet (TCon Zero)] (EApp f (EVar Zero)) (tConApp (Succ Zero) [TCon Zero, TTm (EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) (EVar Zero)), TVar Zero]) typed
        Nothing -> Nothing

-- | Run the standard kernel checker and recognize retained computing operands.
logicalAt :: foreach (s :: Sig) -> CheckRoles s -> foreach (g :: List Entry) (x :: Expr) -> Maybe (LogicalHasType s g L0 x (TCon Zero))
logicalAt s roles g x = case check s roles g x (TCon Zero) of
    Just typed -> recognizeLogicalBinding s roles g x (TCon Zero) typed
    Nothing -> Nothing

-- | Check the instantiated transport and a change to its final coercion slots.
checkInstances ::
    foreach (rt :: RoleTable) (g :: List Entry) (p1 :: Expr) (l1 :: Ty) (r1 :: Ty) (p2 :: Expr) (l2 :: Ty) (r2 :: Ty) ->
    WfSig fixtureSig ->
    World fixtureSig WkId g g ->
    PointwiseWitnessAt fixtureSig rt g (Succ Zero) p1 (TCon Zero) l1 r1 ->
    PointwiseWitnessAt fixtureSig rt g (Succ Zero) p2 (TCon Zero) l2 r2 ->
    Wanted ->
    IO Unit
checkInstances rt g p1 l1 r1 p2 l2 r2 ws wd one two expect =
    let roles = checkedRolesOf fixtureSig ws
        out = tConApp (Succ (Succ (Succ Zero))) [r1, r2]
     in case pairCasesSyntax p1 l1 r1 p2 l2 r2 of
            Is body -> case (check fixtureSig roles g body out, check fixtureSig roles g (swapSlots body) out) of
                (Just typed, Nothing) ->
                    case (expect, openPairTransport fixtureSig rt g (Succ Zero) (Succ (Succ (Succ Zero))) (EVar Zero) TMultMany p1 (TCon Zero) l1 r1 TMultMany p2 (TCon Zero) l2 r2 ws wd eqDecl one two typed) of
                        (FirstNeutral, PairFirstNeutral _ (NeCase (NeCase (NeVar (EThere (EThere EHere))))) steps _) -> do
                            unless (stepsCount steps == 1) (fail "first neutral trace demands the wrong index")
                            putStrLn "PASS outer neutral: only the older retained Bool was demanded"
                        (SecondNeutral, PairSecondNeutral co residual ev (NeCase (NeCase (NeVar (EThere EHere)))) steps _) ->
                            case coEnds fixtureSig g co ev of
                                Is2 right left -> do
                                    unless (stepsCount steps == 5 && right == r1 && left == l1 && keepsFirst co residual) (fail "inner neutral trace lost the outer equation")
                                    putStrLn "PASS inner neutral: the selected first equation remains under the second binder"
                        (Selected, PairTransported co1 co2 ev1 ev2 steps _) ->
                            case (coEnds fixtureSig g co1 ev1, coEnds fixtureSig g co2 ev2) of
                                (Is2 firstR firstL, Is2 secondR secondL) -> do
                                    unless (stepsCount steps == 8 && firstR == r1 && firstL == l1 && secondR == r2 && secondL == l2 && firstR /= secondR) $
                                        fail "the selected cast uses the wrong index order or endpoints"
                                    putStrLn "PASS both selected: distinct oriented equations in the actual Pair arm order"
                        _ -> fail "the nested matches selected a case out of order"
                (Just _, Just _) -> fail "kernel accepted the swapped coercion slots"
                (Nothing, _) -> fail "kernel rejects the original nested Pair cast"

-- | The inner arm retains the first equation and its own bound slot.
keepsFirst :: Co -> Expr -> Bool
keepsFirst co (ECase _ _ _ [ECoLam _ _ (ECastR (EVar (Succ Zero)) (RCoSub (CoCon _ [CoSym first, CoSym (CoVar Zero)])))]) =
    case eqCo first (shiftCo Zero co) of
        Just Refl -> True
        Nothing -> False
keepsFirst _ _ = False

-- | The number of steps in a checked transport trace.
stepsCount :: Star step a b -> Int
stepsCount StarRefl = 0
stepsCount (StarStep _ rest) = 1 + stepsCount rest

-- | Exercise distinct neutral indices and distinguishable selected indices.
main :: IO Unit
main = case wfSig fixtureSig of
    Nothing -> fail "invalid Pair fixture signature"
    Just ws -> case checkLogicalSig fixtureSig of
        Nothing -> fail "Pair fixture is outside the logical signature"
        Just ls -> do
            let false = ECon Zero Zero [] [] [] [] []
                true = ECon Zero (Succ Zero) [] [] [] [] []
                wf = mkLogicalWfSig fixtureSig ws ls
            testWorld witness (EVar (Succ Zero)) true wf FirstNeutral
            testWorld witness true (EVar Zero) wf SecondNeutral
            testWorld witness true false wf Selected
            putStrLn "PASS open Pair keeps case order, distinct nominal slots and typed residuals"
