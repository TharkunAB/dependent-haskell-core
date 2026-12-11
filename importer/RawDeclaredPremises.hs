{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Replay first-order premises on source-hidden Core imports.
module RawDeclaredPremises (run, declaredIdentityRejected, bottomHasNoLogicalPremise, legacyBottomDiverges, strictEnumBottomDiverges) where

import Control.Monad (unless, when)
import DHCore.Dep.Check (checkIn, checkedRolesOf, wfSig)
import DHCore.Dep.Eq (eqE)
import DHCore.Dep.Fresh (FreshTy (FreshTyFlag))
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LinkedClosure (closeValue, continueAfterSteps, opaqueClosure)
import DHCore.Dep.Logical.DeclaredPremises
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig
import DHCore.Dep.Step (Star (..), Step (..), StepsTo, Value (..), stepUnique, valueNoStep)
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCoreHost.CheckedEnv (CheckedEnv, checkedEnvDepth, closeInCheckedEnv, evalInCheckedEnv, setCheckedEnvEval)
import DHCoreHost.Link (LinkedModule (lmBaseLevel), LinkedOhs (loSig, loTarget), bindingSlotWidth, checkLinkedOhs)
import DHCoreHost.OHS (GlobalKey (..), OhsBinding (..), OhsGlobalImport (..), OhsModule (..), OhsSlotRef (..), OhsStatus (..), readOhsFile, stampOhsAbiHashes)
import DHCoreHost.Traverse (toNat)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.Internal.Tuple (Unit)
import GHC.Tuple (Tuple4)
import qualified RawDeclaredIface

-- | The independent Bool signature used by the fixture.
type BoolSig = [MkDecl [] [MkCon [], MkCon []]]

-- | The retained signature for checking a concrete closure.
boolSig :: Is BoolSig
boolSig = Is [MkDecl [] [MkCon [], MkCon []]]

-- | False is the first Bool constructor.
type FalseBool = Nullary Zero Zero

-- | True is the second Bool constructor.
type TrueBool = Nullary Zero (Succ Zero)

-- | Return the other constructor after demanding the Bool.
type FlipBody = ECase TMultMany (EVar Zero) (TCon Zero) [TrueBool, FalseBool]

-- | The strict Bool case at an ordinary arrow.
type StrictFlip = ELam ModeP TMultMany (TCon Zero) FlipBody

-- | A fixed point that unfolds to itself.
type BottomBool = EFix (TCon Zero) (EVar Zero)

-- | The identity at either argument mode.
type Identity tm = ELam tm TMultMany (TCon Zero) (EVar Zero)

-- | The constant at a programmatic argument.
type IgnoreP = ELam ModeP TMultMany (TCon Zero) TrueBool

-- | A programmatic forwarder after linking a provider.
type Forward f = ELam ModeP TMultMany (TCon Zero) (EApp (shiftE Zero f) (EVar Zero))

-- | Ordinary typing of the identity at either arrow mode.
identityTy :: HasType BoolSig [] (Identity tm) (FirstOrderArrow tm Zero Zero)
identityTy = boolLambda (TyVar EHere)

-- | Wrap an ordinarily typed body in an ordinary Bool lambda.
boolLambda :: HasType BoolSig (ETerm (TCon Zero) : g) e (TCon Zero) -> HasType BoolSig g (ELam tm TMultMany (TCon Zero) e) (FirstOrderArrow tm Zero Zero)
boolLambda body = TyLam KMultMany (KCon LHere) body (FreshTyFlag Zero (TCon Zero) Refl)

-- | Ordinary typing of False.
falseType :: HasType BoolSig g FalseBool (TCon Zero)
falseType = TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil

-- | Ordinary typing of the nullary Bool constructor.
trueType :: HasType BoolSig g TrueBool (TCon Zero)
trueType = TyCon (lookupAlgInd LHere) (LThere LHere) KArgsNil SlotsNil

-- | The checked constant does not need reducibility of its operand.
ignoreP :: Certificate BoolSig DeclaredPremises ModeP Zero Zero IgnoreP
ignoreP =
    certify
        ModeP
        Zero
        (ECon Zero (Succ Zero) [] [] [] [] [])
        (boolLambda trueType)
        (Constructor (Is Zero) (Is (Succ Zero)) (lookupAlgInd LHere) (LThere LHere))

-- | The legacy result proof can use the all-finite premise.
legacyIdentity :: Certificate BoolSig AllFinitePremises ModeP Zero Zero (Identity ModeP)
legacyIdentity = certify ModeP Zero (EVar Zero) identityTy ParameterL

-- | A declared %L arrow permits the same use of the binder.
logicalIdentity :: Certificate BoolSig DeclaredPremises ModeL Zero Zero (Identity ModeL)
logicalIdentity = certify ModeL Zero (EVar Zero) identityTy ParameterL

-- | The forwarder uses only the imported constant certificate.
pass :: Certificate BoolSig DeclaredPremises ModeP Zero Zero (Forward IgnoreP)
pass =
    certify
        ModeP
        Zero
        (EApp (shiftE Zero (ELam ModeP TMultMany (TCon Zero) (ECon Zero (Succ Zero) [] [] [] [] []))) (EVar Zero))
        (boolLambda (TyApp (boolLambda trueType) (TyVar EHere)))
        (Apply ignoreP ParameterP)

-- | The matched binder requires the legacy finite premise.
strictFlip :: Certificate BoolSig AllFinitePremises ModeP Zero Zero StrictFlip
strictFlip =
    let a = TCon Zero
        alg = lookupAlgInd LHere
        yes = ECon Zero (Succ Zero) [] [] [] [] []
        no = ECon Zero Zero [] [] [] [] []
        typed =
            TyCase
                KMultMany
                (TyVar EHere)
                alg
                KArgsNil
                (LiftedResult (KCon LHere))
                (AltsCons SlotMultsNil trueType (AltsCons SlotMultsNil falseType AltsNil))
        choices =
            EnumCons
                (Constructor (Is Zero) (Is (Succ Zero)) alg (LThere LHere))
                (EnumCons (Constructor (Is Zero) (Is Zero) alg LHere) EnumNil)
     in certify
            ModeP
            Zero
            (ECase TMultMany (EVar Zero) a [yes, no])
            (boolLambda typed)
            (EnumCase (Is [MkDecl [] [MkCon [], MkCon []]]) (Is Zero) (Is Zero) (Is (EVar Zero)) (Is [yes, no]) alg typed ParameterL choices)

-- | False supplies ordinary typing and a zero-step reduction witness.
finiteFalse :: Actual BoolSig ModeL Zero FalseBool
finiteFalse =
    ActualL
        (Is (ECon Zero Zero [] [] [] [] []))
        falseType
        (ReturnsNullary (lookupAlgInd LHere) LHere StarRefl)

-- | True supplies ordinary typing and a zero-step reduction witness.
finiteBool :: Actual BoolSig ModeL Zero TrueBool
finiteBool =
    ActualL
        (Is (ECon Zero (Succ Zero) [] [] [] [] []))
        trueType
        (ReturnsNullary (lookupAlgInd LHere) (LThere LHere) StarRefl)

-- | The self-stepping fixed point supplies ordinary typing.
typedBottom :: Actual BoolSig ModeP Zero BottomBool
typedBottom = ActualP (Is (EFix (TCon Zero) (EVar Zero))) (TyFix (KCon LHere) (TyVar EHere))

-- | Apply the constant certificate at bottom.
ignoreBottom :: Actual BoolSig ModeL Zero (EApp IgnoreP BottomBool)
ignoreBottom = applyCertificate ignoreP typedBottom

-- | Apply the forwarding certificate at bottom.
passBottom :: Actual BoolSig ModeL Zero (EApp (Forward IgnoreP) BottomBool)
passBottom = applyCertificate pass typedBottom

-- | Apply the all-finite certificate to True.
legacyFinite :: Actual BoolSig ModeL Zero (EApp (Identity ModeP) TrueBool)
legacyFinite = applyCertificate legacyIdentity finiteBool

-- | Apply the declared logical arrow to True.
logicalFinite :: Actual BoolSig ModeL Zero (EApp (Identity ModeL) TrueBool)
logicalFinite = applyCertificate logicalIdentity finiteBool

-- | Returning a programmatic parameter cannot establish a logical result.
declaredIdentityRejected :: Body BoolSig ModeP Zero ModeL Zero (EVar Zero) -> Void
declaredIdentityRejected body = case body of {}

-- | A term that only steps to itself cannot reach a value.
selfStepNoValue :: Step sig [] e e -> StepsTo sig [] e v -> Value sig [] v -> Void
selfStepNoValue self StarRefl val = valueNoStep val self
selfStepNoValue self (StarStep step rest) val = case stepUnique self step of
    Refl -> selfStepNoValue self rest val

-- | The loop is well-typed but it supplies no legacy finite-input premise.
bottomHasNoLogicalPremise :: Actual BoolSig ModeL Zero BottomBool -> Void
bottomHasNoLogicalPremise (ActualL _ _ (ReturnsNullary _ _ steps)) =
    selfStepNoValue SFix steps (VCon ReadyEnd)

-- | Direct counterexample to admitting a legacy identity call on bottom.
legacyBottomDiverges :: ReturnsNullary BoolSig Zero (EApp (Identity ModeP) BottomBool) -> Void
legacyBottomDiverges (ReturnsNullary _ _ (StarStep step rest)) = case stepUnique SBeta step of
    Refl -> selfStepNoValue SFix rest (VCon ReadyEnd)

-- | The reached enum case keeps stepping its bottom scrutinee.
strictEnumBottomDiverges :: ReturnsNullary BoolSig Zero (EApp StrictFlip BottomBool) -> Void
strictEnumBottomDiverges (ReturnsNullary _ _ (StarStep step rest)) = case stepUnique SBeta step of
    Refl -> selfStepNoValue (SCaseScrut SFix) rest (VCon ReadyEnd)

-- | Replay the declarations linked by the source-hidden client.
run :: FilePath -> String -> FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> IO Unit
run libdir providerUnit providerIface consumerIface staleIface providerArtifact consumerArtifact = do
    provider <- readOhsFile providerArtifact >>= either fail pure
    consumer <- readOhsFile consumerArtifact >>= either fail pure
    unless (ohsModuleName provider == "ModeProvider" && ohsModuleName consumer == "ModeConsumer") $
        fail "wrong OHS modules for the GHC fixture"
    unless (all ((/= OhsAssumed) . ohbStatus) (ohsBindings provider ++ ohsBindings consumer)) $
        fail "unexpected assumptions in the declared-premises fixture"
    RawDeclaredIface.check libdir providerUnit providerIface consumerIface staleIface
    (linked, env) <- either fail pure (checkLinkedOhs True False False [provider] consumer)
    unless (loSig linked == [MkDecl [] [MkCon [], MkCon []]]) $
        fail "expected an independent Bool signature"
    let trueBody = ECon Zero (Succ Zero) [] [] [] [] []
    either fail pure (checkProvider provider "ignoreP" ModeP trueBody)
    either fail pure (checkProvider provider "idP" ModeP (EVar Zero))
    either fail pure (checkProvider provider "idL" ModeL (EVar Zero))
    -- Recompute the equation hash. The client imports the value slot.
    alteredProvider <- either fail pure (stampOhsAbiHashes provider{ohsBindings = map replaceIgnoreBody (ohsBindings provider)})
    _ <- either fail pure (checkLinkedOhs False False False [alteredProvider] consumer)
    case checkProvider alteredProvider "ignoreP" ModeP trueBody of
        Left "unexpected provider declaration: ignoreP" -> pure ()
        _ -> fail "expected type-correct looping body to fail the True proof check"
    (_, ignoreStatus, _, _) <- either fail pure (findBinding provider "ignoreP")
    (passSlots, passStatus, passTy, passBody) <- either fail pure (findBinding consumer "pass")
    let passLevel = lmBaseLevel (loTarget linked) + passSlots
    unless (passTy == arrow ModeP) (fail "unexpected type of pass")
    case passBody of
        ELam ModeP TMultMany (TCon Zero) (EApp (EVar f) (EVar Zero)) -> do
            checkImport provider consumer "ignoreP" (passSlots + 1) f
            let caller = ELam ModeP TMultMany (TCon Zero) (EApp (EVar (Succ Zero)) (EVar Zero))
            checkClosedPass "pass forwarder on bottom" env passLevel ignoreStatus passStatus caller passBottom
        -- The simplifier can eta-reduce the forwarder to the provider slot.
        EVar f -> do
            checkImport provider consumer "ignoreP" passSlots f
            checkClosedPass "pass alias on bottom" env passLevel ignoreStatus passStatus (EVar Zero) ignoreBottom
        _ -> fail ("expected pass to forward its parameter: " ++ show passBody)
    (_, identityStatus, _, _) <- either fail pure (findBinding provider "idP")
    (finiteSlots, finiteStatus, finiteTy, finiteBody) <- either fail pure (findBinding consumer "legacyFinite")
    case (finiteTy, finiteBody) of
        (TCon Zero, EApp (EVar f) (ECon Zero (Succ Zero) [] [] [] [] [])) -> do
            checkImport provider consumer "idP" finiteSlots f
            checkOpaqueFinite env (lmBaseLevel (loTarget linked) + finiteSlots) identityStatus finiteStatus
        _ -> fail ("expected legacyFinite to call idP on True: " ++ show finiteBody)
    expectTrue "ignoreP bottom" ignoreBottom
    expectTrue "logical idL True" logicalFinite
    expectTrue "strict flip False" (applyCertificate strictFlip finiteFalse)
    case applyCertificate strictFlip finiteBool of
        ActualL _ _ (ReturnsNullary _ LHere _) -> pure ()
        _ -> fail "strict flip True did not return False"
    putStrLn "PASS linked declaration premises, independent body and finite-input controls"

{- | Check the actual pruned closure and its reduction to a certified application.
Value slots are at the base level of each row. A transparent equation
occupies the next level. The expected closure uses only the provider
and caller rows. Its body references their values.
-}
checkClosedPass ::
    String ->
    CheckedEnv ->
    Int ->
    OhsStatus ->
    OhsStatus ->
    Expr ->
    Actual BoolSig ModeL Zero endpoint ->
    IO Unit
checkClosedPass label env passLevel providerStatus callerStatus caller proof = do
    let depth = checkedEnvDepth env
        reachedSlots = bindingSlotWidth providerStatus + bindingSlotWidth callerStatus
    unless (depth > reachedSlots && passLevel >= 0 && passLevel < depth) $
        fail "expected unused slots and a local pass value slot"
    let bottom = EFix (TCon Zero) (EVar Zero)
        usePass = EApp (EVar (toNat (depth - passLevel - 1))) bottom
        innerBody = EApp (EVar Zero) (shiftE Zero bottom)
        callerTy = arrow ModeP
        provider = ELam ModeP TMultMany (TCon Zero) (ECon Zero (Succ Zero) [] [] [] [] [])
    when (callerStatus == OhsTransparent) $ do
        let useEquation = EApp (EVar (toNat (depth - passLevel - 2))) bottom
        unless (evalInCheckedEnv (setCheckedEnvEval True env) (TCon Zero) useEquation == Just "not evaluated: the kernel rejects the closed expression") $
            fail "expected the kernel to reject calling the transparent equation slot"
    (callerSteps, inner) <- wrapValue callerStatus callerTy caller innerBody
    (providerSteps, expected) <- wrapValue providerStatus callerTy provider inner
    case closeInCheckedEnv env usePass of
        Just start
            | start == expected ->
                checkPrefix label start (toNat (callerSteps + providerSteps)) proof
        actual -> fail ("unexpected pruned closure: " ++ show actual ++ ", expected " ++ show expected)
  where
    wrapValue OhsVerified ty rhs body = pure (1, closeValue False ty rhs body)
    wrapValue OhsTransparent ty rhs body = pure (2, closeValue True ty rhs body)
    wrapValue _ _ _ _ = fail "closure requires a checked binding"

-- | Check the two opaque closures in the finite-input legacy control.
checkOpaqueFinite :: CheckedEnv -> Int -> OhsStatus -> OhsStatus -> IO Unit
checkOpaqueFinite env level providerStatus callerStatus = do
    unless (providerStatus == OhsVerified && callerStatus == OhsVerified) $
        fail "expected opaque idP and legacyFinite rows"
    let useLegacy = EVar (toNat (checkedEnvDepth env - level - 1))
        identity = ELam ModeP TMultMany (TCon Zero) (EVar Zero)
        operand = ECon Zero (Succ Zero) [] [] [] [] []
        call = EApp (EVar Zero) operand
        expected = opaqueClosure (arrow ModeP) identity (opaqueClosure (TCon Zero) call (EVar Zero))
    case closeInCheckedEnv env useLegacy of
        Just start
            | start == expected ->
                checkPrefix "legacyFinite" start (Succ (Succ Zero)) legacyFinite
        actual -> fail ("unexpected opaque closure: " ++ show actual ++ ", expected " ++ show expected)

-- | Check the evaluator's prefix and extend it with the certificate.
checkPrefix :: String -> foreach (start :: Expr) -> Nat -> Actual BoolSig ModeL Zero endpoint -> IO Unit
checkPrefix label start fuel proof@(ActualL (Is end) _ _) =
    case boolSig of
        Is sig -> case (wfSig sig, I.elaborateE Zero Zero start) of
            (Just ws, Just (I.ImageE (Is term) Refl)) ->
                case checkIn sig (checkedRolesOf sig ws) IC.Empty term (I.TCon Zero) of
                    Just ty -> case eval sig ws fuel start ty of
                        OutOfFuel target prefix _ ->
                            case eqE target end of
                                Just Refl -> do
                                    expectTrue label (continueAfterSteps start ty prefix proof)
                                    putStrLn ("PASS " ++ label ++ " reduces through " ++ show (natToInt fuel) ++ " pruned closure steps")
                                Nothing -> fail ("closure reduced to the wrong application: " ++ show target)
                        Evaluated target _ _ _ -> fail ("closure returned a value before reaching the certified application: " ++ show target)
                    Nothing -> fail "kernel rejected the pruned closure"
            _ -> fail "expected the pruned closure to have a finite de Bruijn image"

-- | Replace the provider body with the closed Bool loop.
replaceIgnoreBody :: OhsBinding -> OhsBinding
replaceIgnoreBody b
    | ohbName b == "ignoreP" =
        b{ohbBody = Just (ELam ModeP TMultMany (TCon Zero) (EFix (TCon Zero) (EVar Zero)))}
    | otherwise = b

-- | Check a closed provider against the exact declaration used by the proof.
checkProvider :: OhsModule -> String -> TermMode -> Expr -> Either String Unit
checkProvider artifact name tm body = do
    (_, _, ty, term) <- findBinding artifact name
    unless (ty == arrow tm && term == ELam tm TMultMany (TCon Zero) body) $
        Left ("unexpected provider declaration: " ++ name)

-- | Return a checked row with the width of its earlier local declarations.
findBinding :: OhsModule -> String -> Either String (Tuple4 Int OhsStatus Ty Expr)
findBinding artifact name = case break ((== name) . ohbName) (ohsBindings artifact) of
    (prefix, b : _)
        | ohbKey b == GKBinding (ohsModuleName artifact) name
        , ohbStatus b `elem` [OhsVerified, OhsTransparent]
        , Just ty <- ohbType b
        , Just body <- ohbBody b ->
            pure (sum (map (bindingSlotWidth . ohbStatus) prefix), ohbStatus b, ty, body)
    _ -> Left ("missing checked declaration: " ++ name)

-- | Resolve a client variable to its named value import.
checkImport :: OhsModule -> OhsModule -> String -> Int -> Nat -> IO Unit
checkImport provider client name localWidth index =
    case drop offset (reverse (ohsGlobalImports client)) of
        imported : _
            | offset >= 0
            , ogiKey imported == GKBinding (ohsModuleName provider) name
            , ogiSlot imported == SlotVal ->
                pure ()
        _ -> fail ("expected import of " ++ name ++ " at index " ++ show index)
  where
    offset = natToInt index - localWidth

-- | The ordinary Bool arrow used in the imported declarations.
arrow :: TermMode -> Ty
arrow tm = TArr tm (TTm (EMatch Unmatchable)) TMultMany (TCon Zero) (TCon Zero)

-- | Check which constructor the proof reaches.
expectTrue :: String -> Actual BoolSig ModeL Zero e -> IO Unit
expectTrue _ (ActualL _ _ (ReturnsNullary _ (LThere LHere) _)) = pure ()
expectTrue name _ = fail (name ++ " did not return True")
