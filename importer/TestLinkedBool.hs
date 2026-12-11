{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

module TestLinkedBool (run) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), check, checkClosed, checkKind, checkedRolesOf)
import DHCore.Dep.Context (NoCoer (..), coEnds)
import DHCore.Dep.Eq (eqE, eqTy)
import DHCore.Dep.Erase (eraseE)
import DHCore.Dep.FunExt.PointwiseNominal (NominalEqualityDecl)
import DHCore.Dep.FunExt.PointwisePair
import DHCore.Dep.Logical.NbE (lenEntries (..))
import DHCore.Dep.Logical.Neutral (Ne (..))
import DHCore.Dep.Logical.Open.Relation (World, worldId)
import DHCore.Dep.Logical.Open.SemSub (SemSub, semSubId)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubstIdList (IdFixes (..), idSL (..))
import DHCore.Dep.Logical.Wk (Wk (WkId))
import DHCore.Dep.Roles (LeastRoles (..))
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

import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalBinding, recognizeLogicalKind0)
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Typing

import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing hiding (Sig)

import DHCoreHost.CheckedEnv (CheckedEntry (..), checkedEnvEntries, checkedEnvSig, closeInCheckedEnv)
import DHCoreHost.Link (checkLinkedOhs, linkOhsModules)
import DHCoreHost.OHS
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
            checkOpenBody openSig openBool openEq openClosure
        _ -> fail "the remapped open signature lost the Bool or equality declaration"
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

-- | Recover a declaration index after compacting the signature.
findDecl :: Sig -> Decl -> Maybe Nat
findDecl sig want = seek Zero sig
  where
    seek _ [] = Nothing
    seek n (decl : rest)
        | decl == want = Just n
        | otherwise = seek (Succ n) rest

-- | Recheck the two actual witnesses in the open client context.
checkOpenBody :: foreach (sig :: Sig) (b :: Nat) (d :: Nat) (closure :: Expr) -> IO Unit
checkOpenBody sig b d closure =
    case (checkLogicalSig sig, checkClosed sig closure) of
        (Just ls, Just (Checked ws _ typed)) ->
            case eval sig ws (toNat 16) closure typed of
                Evaluated (ELamR ModeL Required _ b1 (ELamR ModeL Required _ b2 (ELam ModeP _ payload body))) trace _ _
                    | b1 == TCon b && b2 == TCon b -> do
                        checkInOpenWorld sig b d payload body (mkLogicalWfSig sig ws ls)
                        putStrLn ("PASS actual open witnesses carry logical typing after " ++ show (traceLength trace) ++ " linking steps")
                _ -> fail "the linked transport did not expose its original three binders"
        (Nothing, _) -> fail "the reachable signature lacks logical positivity"
        _ -> fail "the kernel rejects the ordinary transport closure"

-- | Enter the common world with both retained arguments and the actual payload binder.
checkInOpenWorld ::
    foreach (sig :: Sig) (b :: Nat) (d :: Nat) (payload :: Ty) (body :: Expr) ->
    LogicalWfSig sig ->
    IO Unit
checkInOpenWorld sig b d payload body (MkLogicalWfSig rt ws ls lr@(MkLeastRoles rsig _)) =
    let roles = checkedRolesOf sig ws
        g = ETerm payload : [ERet (TCon b), ERet (TCon b)]
     in case (lookupAt sig b, lookupAt sig d, checkKind sig roles [ERet (TCon b), ERet (TCon b)] payload KType) of
            (Just (Found boolDecl boolLookup), Just (Found eqDecl eqLookup), Just kind) ->
                case (sameDecl boolDecl (MkDecl [] [MkCon [], MkCon []]), sameDecl eqDecl (MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]])) of
                    (Just Refl, Just Refl) ->
                        case (recognizeLogicalKind0 sig [ERet (TCon b), ERet (TCon b)] payload kind, eqTy (actTyAt (Succ (Succ Zero)) Zero (idSL [ERet (TCon b), ERet (TCon b)]) payload) payload) of
                            (Just lk, Just Refl) ->
                                let wc =
                                        LWCTerm lk
                                            ( LWCRet (LKConApp (Is b) (Is []) boolLookup LKArgsNil)
                                                (LWCRet (LKConApp (Is b) (Is []) boolLookup LKArgsNil) LWCNil)
                                            )
                                    wd = worldId wc (NTVTerm (NTVRet (NTVRet NTVNil))) (NCTerm (NCRet (NCRet NCNil)))
                                    ss = semSubId sig rt rsig g wd (IFCons Refl (IFCons Refl (IFCons Refl IFNil)))
                                 in checkActualCases sig rt g b d body ws ls lr wd ss eqLookup
                            _ -> fail "the linked Pair payload lacks logical kinding or identity action"
                    _ -> fail "the linked Bool or equality declaration changed"
            _ -> fail "the linked open world does not kind-check"

-- | The inputs of the theorem, recovered by inspecting the relocated linked body.
data OpenCaseParts = OpenCaseParts !Nat !Ty !Expr !Ty !Ty !Ty !Expr !Ty !Ty

openCaseParts :: Expr -> Maybe OpenCaseParts
openCaseParts (ECase q1 first (TApp (TApp (TCon pair) _) _) [ECoLam r1 l1 (ECase q2 second _ [ECoLam r2 l2 _])]) =
    let dropCo = coerRepl (CoRefl unitBody)
     in Just (OpenCaseParts pair q1 first l1 r1 (substTy Zero dropCo q2) (substE Zero dropCo second) (substTy Zero dropCo l2) (substTy Zero dropCo r2))
openCaseParts _ = Nothing

-- | Feed the actual checked case and its two rederived scrutinees into the theorem.
checkActualCases ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (b :: Nat) (d :: Nat) (body :: Expr) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    World sig WkId g g ->
    SemSub sig rt g (idSL g) g ->
    Lookup sig d NominalEqualityDecl ->
    IO Unit
checkActualCases sig rt g b d body ws ls lr wd ss eqDecl = case openCaseParts body of
    Nothing -> fail "the open client does not have the two pointwise cases"
    Just (OpenCaseParts pair q1 first l1 r1 q2 second l2 r2) ->
        case pairCases pair (EVar Zero) q1 first l1 r1 q2 second l2 r2 of
            Is expected -> case eqE body expected of
                Nothing -> fail "the relocated client has a different arm shape"
                Just Refl ->
                    case
                        ( check sig (checkedRolesOf sig ws) g expected (tConApp pair [r1, r2])
                        , checkOpenWitness sig rt g b d first l1 r1 ws ls lr wd ss
                        , checkOpenWitness sig rt g b d second l2 r2 ws ls lr wd ss
                        ) of
                        (Just typed, Just one, Just two) -> do
                            let roles = checkedRolesOf sig ws
                            case
                                ( check sig roles g first (tConApp d [TCon b, l2, r2])
                                , check sig roles g second (tConApp d [TCon b, l1, r1])
                                ) of
                                (Nothing, Nothing) -> putStrLn "PASS neither open witness types at the other retained index"
                                _ -> fail "an open witness received the other retained index's type"
                            case openPairTransport sig rt g d pair (EVar Zero) q1 first (TCon b) l1 r1 q2 second (TCon b) l2 r2 ws wd eqDecl one two typed of
                                PairFirstNeutral residual (NeCase _) trace _ -> do
                                    unless (traceLength trace > 0 && demandedIndex residual == Just (Succ (Succ Zero))) $
                                        fail "the first retained index's demand disappeared"
                                    putStrLn ("PASS actual client stays neutral at its first Refl case in " ++ show (traceLength trace) ++ " typed steps")
                                _ -> fail "the actual open client entered a Refl branch"
                        _ -> fail "the actual body or a pointwise application lacks the required typing"

-- | Read the demanded variable in the neutral residual of this replay.
demandedIndex :: Expr -> Maybe Nat
demandedIndex (ECase _ e _ _) = demandedIndex e
demandedIndex (ECaseR _ _ e _ _ _) = demandedIndex e
demandedIndex (ECast e _) = demandedIndex e
demandedIndex (ECastR e _) = demandedIndex e
demandedIndex (EVar n) = Just n
demandedIndex _ = Nothing

-- | Derive one witness and use the explicitly checked identity action.
checkOpenWitness ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (b :: Nat) (d :: Nat) (e :: Expr) (lhs :: Ty) (rhs :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    World sig WkId g g ->
    SemSub sig rt g (idSL g) g ->
    Maybe (PointwiseWitnessAt sig rt g d e (TCon b) lhs rhs)
checkOpenWitness sig rt g b d e lhs rhs ws ls lr wd ss =
    let roles = checkedRolesOf sig ws
        n = lenEntries g
     in case
            ( eqE (actEAt n Zero (idSL g) e) e
            , eqTy (actTyAt n Zero (idSL g) (TCon b)) (TCon b)
            , eqTy (actTyAt n Zero (idSL g) lhs) lhs
            , eqTy (actTyAt n Zero (idSL g) rhs) rhs
            ) of
            (Just Refl, Just Refl, Just Refl, Just Refl) ->
                case check sig roles g e (tConApp d [TCon b, lhs, rhs]) of
                    Just typed -> case recognizeLogicalBinding sig roles g e (tConApp d [TCon b, lhs, rhs]) typed of
                        Just logical -> Just (pointwiseWitnessAt sig rt g g (idSL g) d e (TCon b) lhs rhs ws ls lr wd ss logical)
                        Nothing -> Nothing
                    Nothing -> Nothing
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
