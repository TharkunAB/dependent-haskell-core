{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

module TestLinkedBool (run) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed, checkedRolesOf)
import DHCore.Dep.Context (coEnds)
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Erase (eraseE)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Step (StepsTo, stepTarget)
import DHCore.Dep.Untyped (U (..))
import qualified Data.IntSet as Set
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))

import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Fresh (fTyTCon)

import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalBinding)
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Typing

import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing hiding (Sig)

import DHCoreHost.CheckedEnv (CheckedEntry (..), checkedEnvEntries, checkedEnvSig, closeInCheckedEnv)
import DHCoreHost.Link (checkLinkedOhs, linkOhsModules)
import DHCoreHost.OHS
import DHCoreHost.OpenPairReplay (checkOpenBody)
import DHCoreHost.PointwiseReplay
import GHC.List (List)
import GHC.Tuple (Unit)

-- | Recheck the logical provider and the original source-hidden client.
run :: FilePath -> FilePath -> FilePath -> IO Unit
run indexPath providerPath transportPath = do
    index <- readOhsFile indexPath >>= either fail pure
    provider <- readOhsFile providerPath >>= either fail pure
    transport <- readOhsFile transportPath >>= either fail pure
    (_, env) <- either fail pure (checkLinkedOhs True False True [index] provider)
    case reverse (checkedEnvEntries env) of
        CheckedEntry "BoolProvider.projectB" _ _ _ _ : _ -> do
            closed <- maybe (fail "missing reachable closure") pure (closeInCheckedEnv env (EVar Zero))
            let sig = checkedEnvSig env
            (reachable, remapped) <- either fail pure (reachableSignature sig closed)
            putStrLn ("reachable declarations: " ++ show (length reachable) ++ "/" ++ show (length sig))
            runClosedProvider reachable remapped
            checkOpaqueDependency index provider
            checkTransport index provider transport
        _ -> fail "target provider is not the final value slot"

-- Opaqueness removes the equation slot even when the value body is still present.
checkOpaqueDependency :: OhsModule -> OhsModule -> IO Unit
checkOpaqueDependency index provider = do
    let strip b
            | ohbName b == "flipB" = b{ohbStatus = OhsVerified, ohbEqAbiHash = Nothing}
            | otherwise = b
        flipRows = map strip (ohsBindings index)
    opaque <- either fail pure (stampOhsAbiHashes (index{ohsBindings = flipRows}))
    case linkOhsModules [opaque] provider of
        Left message
            | all (`isInfixOf` message) ["BoolIndexed", "flipB", "SlotEq"] ->
                putStrLn ("PASS opacity removes the imported slot: " ++ message)
            | otherwise -> fail ("unexpected opacity diagnostic: " ++ message)
        Right _ -> fail "provider unexpectedly linked without the defining equation"

runClosedProvider :: foreach (sig :: Sig) (closed :: Expr) -> IO Unit
runClosedProvider sig closed =
    case checkLogicalSig sig of
        Nothing -> fail "reachable signature is not strictly positive"
        Just positive -> case checkClosed sig closed of
            Nothing -> fail "ordinary typing rejects the whole closure"
            Just (Checked ws a d) -> case recognizeLogicalBinding sig (checkedRolesOf sig ws) [] closed a d of
                Nothing -> fail "logical recognition rejects the whole closure"
                Just logical -> case retainedArrow a of
                    Just (RetainedArrow vis mp b body) ->
                        case eqTy a (TPi ModeL vis mp (TCon b) body) of
                            Just Refl -> case lookupAt sig b of
                                Just (Found decl look) ->
                                    case sameDecl decl (MkDecl [] [MkCon [], MkCon []]) of
                                        Just Refl ->
                                            let wf = mkLogicalWfSig sig ws positive
                                             in do
                                                    putStrLn "PASS reconstructed actual closed provider LogicalHasType"
                                                    runBoolean sig b closed body Zero LHere wf look logical
                                                    runBoolean sig b closed body (Succ Zero) (LThere LHere) wf look logical
                                                    checkBottom sig b closed ws
                                        Nothing -> fail "unexpected Bool declaration"
                                Nothing -> fail "missing Bool declaration"
                            Nothing -> fail "retained signature changed"
                    Nothing -> fail ("provider is not a retained logical arrow: " ++ show a)

checkBottom :: foreach (sig :: Sig) (b :: Nat) (proof :: Expr) -> WfSig sig -> IO Unit
checkBottom sig b proof _ =
    case checkClosed sig (EApp proof (EFix (TCon b) (EVar Zero))) of
        Nothing -> fail "expected ordinary typing of the original proof at a looping Bool"
        Just (Checked ws a d) ->
            case recognizeLogicalBinding sig (checkedRolesOf sig ws) [] (EApp proof (EFix (TCon b) (EVar Zero))) a d of
                Nothing -> putStrLn "PASS logical witness rejects a selected ordinary looping Bool"
                Just _ -> fail "the loop received logical typing"

runBoolean ::
    forall mp vis.
    foreach (sig :: Sig) (b :: Nat) (proof :: Expr) (body :: Ty) (tag :: Nat) ->
    Lookup [MkCon [], MkCon []] tag (MkCon []) ->
    LogicalWfSig sig ->
    Lookup sig b (MkDecl [] [MkCon [], MkCon []]) ->
    LogicalHasType sig [] L0 proof (TPi ModeL vis mp (TCon b) body) ->
    IO Unit
runBoolean sig b proof body tag tagDecl wf boolDecl typed = do
    steps <-
        checkPointwiseInput
            sig
            b
            proof
            body
            (EApp (ELam ModeL TMultMany (TCon b) (EVar Zero)) (ECon b tag [] [] [] [] []))
            wf
            boolDecl
            (Succ Zero)
            (LThere LHere)
            typed
            (LTyApp (LTyLam KMultMany boolKind (LTyVar EHere (LLiftedResult (LKConApp (Is b) (Is []) boolDecl LKArgsNil))) (fTyTCon b)) (LTyCon boolDecl tagDecl LKArgsNil LSlotsNil))
    putStrLn ("PASS matched the actual projectB application and entered its typed arm in " ++ show steps ++ " steps")
  where
    boolKind = LKConApp (Is b) (Is []) boolDecl LKArgsNil

-- | Close the original saturated call. The payload is the linked example value.
checkTransport :: OhsModule -> OhsModule -> OhsModule -> IO Unit
checkTransport index provider transport = do
    let imports = [(ogiKey row, ogiSlot row) | row <- ohsGlobalImports transport]
        providers = if (GKBinding "BoolProvider" "projectB", SlotVal) `elem` imports then [provider] else []
        deps = index : providers
    putStrLn ("transport imports: " ++ show imports)
    (linked, env) <- either fail pure (checkLinkedOhs True False True deps transport)
    transportSlot <- entrySlot env "BoolTransport.transport"
    payloadSlot <- entrySlot env "BoolIndexed.example"
    b <- declSlot linked "GHC.Internal.Types" "Bool"
    d <- declSlot linked "GHC.Internal.Data.Type.Equality" ":~:"
    p <- declSlot linked "BoolIndexed" "Pair"
    let false = ECon b Zero [] [] [] [] []
        true = ECon b (Succ Zero) [] [] [] [] []
        app = EApp (EApp (EApp (EVar transportSlot) true) false) (EVar payloadSlot)
    closed <- maybe (fail "cannot close saturated transport and original payload") pure (closeInCheckedEnv env app)
    let sig = checkedEnvSig env
    closure <- maybe (fail "cannot close the open transport body over its imports") pure (closeInCheckedEnv env (EVar transportSlot))
    (openSig, openClosure) <- either fail pure (reachableSignature sig closure)
    case (findDecl openSig (MkDecl [] [MkCon [], MkCon []]), findDecl openSig (MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]])) of
        (Just openBool, Just openEq) -> do
            putStrLn ("open body reachable declarations " ++ show (length openSig) ++ "/" ++ show (length sig))
            checkOpenBody recognizeLogicalBinding openSig openBool openEq openClosure
        _ -> fail "the remapped open signature needs one Bool and one equality declaration"
    case checkClosed sig closed of
        Nothing -> fail "cannot type the closed saturated transport"
        Just (Checked ws _ typed) ->
            case eval sig ws (toNat 96) closed typed of
                OutOfFuel _ _ _ -> fail "transport exhausted the finite trace budget"
                Evaluated value steps _ final -> do
                    unless (derivSize final > 0) (fail "missing preserved result typing")
                    case eraseE value of
                        UCon pp Zero [UCon bool1 (Succ Zero) [], UCon bool2 Zero [], _, _]
                            | pp == Succ p && bool1 == Succ b && bool2 == Succ b -> pure ()
                        other -> fail ("unexpected transported payload: " ++ show other)
                    evidence <- either fail pure (selectedIndices sig ws b d closed typed steps)
                    unless (evidence == [Succ Zero, Zero]) $
                        fail ("selected pointwise coercions have indices " ++ show evidence)
                    putStrLn ("PASS actual saturated Pair transport selected True then False in " ++ show (traceLength steps) ++ " typed steps")
    mutated <- either fail pure (swapTransportSlots transport)
    case checkLinkedOhs True False True deps mutated of
        Left message
            | "transport" `isInfixOf` message ->
                putStrLn ("PASS actual nested Pair shape and swapped pointwise coercion rejection: " ++ message)
        Left message -> fail ("unexpected swapped-slot diagnostic: " ++ message)
        Right _ -> fail "swapped pointwise coercion slots type-checked"

-- | Recover an unambiguous declaration index after compacting the signature.
findDecl :: Sig -> Decl -> Maybe Nat
findDecl sig want = case [toNat i | (i, decl) <- zip [0 ..] sig, decl == want] of
    [slot] -> Just slot
    _ -> Nothing

-- | Each Refl case selects a checked single nominal slot and applies it to its arm.
selectedIndices ::
    forall a end.
    foreach (sig :: Sig) ->
    WfSig sig ->
    Nat ->
    Nat ->
    foreach (e :: Expr) -> HasType sig [] e a -> StepsTo sig [] e end -> Either String (List Nat)
selectedIndices _ _ _ _ _ _ StarRefl = Right []
selectedIndices sig ws b d e typing (StarStep step rest) =
    case stepTarget sig [] e step of
        Is next ->
            let after = preserve sig ws e typing step
                continue = selectedIndices sig ws b d next after rest
             in case step of
                    SCase _ _ -> case selectedIndex sig b d e typing of
                        Nothing -> continue
                        Just result -> case rest of
                            StarStep SCoBeta _ -> (:) <$> result <*> continue
                            _ -> Left "pointwise Refl arm did not consume its equality slot"
                    _ -> continue

-- | Inspect the nominal slot of a typed Refl scrutinee at its original index.
selectedIndex :: foreach (sig :: Sig) -> Nat -> Nat -> foreach (e :: Expr) -> HasType sig [] e a -> Maybe (Either String Nat)
selectedIndex sig b d (ECase _ (ECon eq Zero [_kind, _left, right] [TagCo] [] [RANom co] []) _ _) typing
    | eq == d =
        Just $ case typing of
            TyCase _ (TyCon _ _ _ (SlotsEq evidence SlotsNil)) _ _ _ _ ->
                case coEnds sig [] co evidence of
                    Is2 source _
                        | source == right -> originalIndex b right
                    _ -> Left "selected nominal slot does not start at the expected IdB endpoint"
selectedIndex _ _ _ _ _ = Nothing

-- | Read the concrete input of the imported IdB endpoint without reducing it.
originalIndex :: Nat -> Ty -> Either String Nat
originalIndex b (TTm (EApp (ELam ModeL _ (TCon b') (EVar Zero)) (ECon b'' tag [] [] [] [] [])))
    | b == b' && b == b'' = Right tag
originalIndex b (TPro b' tag [] [])
    | b == b' = Right tag
originalIndex _ other = Left ("unexpected IdB endpoint: " ++ show other)

-- | Change only the use of the two bound pointwise equations in the actual body.
swapTransportSlots :: OhsModule -> Either String OhsModule
swapTransportSlots m = do
    rows <- traverse swapRow (ohsBindings m)
    stampOhsAbiHashes (m{ohsBindings = rows})
  where
    swapRow row | ohbName row /= "transport" = Right row
    swapRow row = case ohbBody row >>= swap of
        Just body -> Right (row{ohbBody = Just body})
        Nothing -> Left "could not find the two pointwise slots in transport"
    swap (ELamR mode1 v1 mp1 a1 (ELamR mode2 v2 mp2 a2 (ELam mode3 mp3 a3 e))) =
        (ELamR mode1 v1 mp1 a1 . ELamR mode2 v2 mp2 a2 . ELam mode3 mp3 a3) <$> swapCase e
    swap _ = Nothing
    -- Check the same weakening equations used by PointwisePair.PairCases before
    -- changing the arm. Removing the outer binder and weakening again must
    -- recover the actual inner scrutinee and annotations.
    swapCase
        ( ECase
                q1
                e1
                r1
                [ ECoLam
                        l1
                        h1
                        ( ECase
                                q2
                                e2
                                r2
                                [ ECoLam
                                        l2
                                        h2
                                        (ECastR payload (RCoSub (CoCon p [CoSym (CoVar (Succ Zero)), CoSym (CoVar Zero)])))
                                    ]
                            )
                    ]
            )
        | let dropCo = coerRepl (CoRefl unitBody)
        , shiftE Zero (substE Zero dropCo e2) == e2
        , shiftTy Zero (substTy Zero dropCo q2) == q2
        , r2 == shiftTy Zero r1
        , shiftTy Zero (substTy Zero dropCo l2) == l2
        , shiftTy Zero (substTy Zero dropCo h2) == h2
        , r1 == tConApp p [l1, substTy Zero dropCo l2]
        , payload == EVar (Succ (Succ Zero)) =
            Just
                ( ECase
                    q1
                    e1
                    r1
                    [ ECoLam
                        l1
                        h1
                        ( ECase
                            q2
                            e2
                            r2
                            [ ECoLam
                                l2
                                h2
                                (ECastR payload (RCoSub (CoCon p [CoSym (CoVar Zero), CoSym (CoVar (Succ Zero))])))
                            ]
                        )
                    ]
                )
    swapCase _ = Nothing
