{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Saturation, selection and demand controls for the binary result proof.
module BinaryPremiseChecks (main) where

import Control.Monad (unless)
import DHCore.Dep.Fresh (FreshTy (FreshTyFlag))
import DHCore.Dep.Logical.DeclaredBinaryPremises
import DHCore.Dep.Logical.DeclaredPremises (Actual (..), FirstOrderArrow, Nullary, Premises (..), ReturnsNullary (..))
import DHCore.Dep.Logical.Open.Steps (stepsStepFwd)
import DHCore.Dep.Sig
import DHCore.Dep.Step (Star (..), Step (..), StepsTo, Value (..), stepUnique, valueNoStep)
import DHCore.Dep.StrictFields (FieldsReady (ReadyEnd))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCoreHost.OHS (DeclKey (..), OhsBinding (..), OhsDeclEntry (..), OhsModule (..), OhsStatus (..), readOhsFile, stampOhsAbiHashes, writeOhsFile)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.Internal.Tuple (Unit)
import System.Environment (getArgs)

-- | Signature of the Bool model.
type BoolSig = [MkDecl [] [MkCon [], MkCon []]]

-- | Bool's False constructor.
type FalseBool = Nullary Zero Zero

-- | Bool's True constructor.
type TrueBool = Nullary Zero (Succ Zero)

-- | A term that only steps to itself.
type BottomBool = EFix (TCon Zero) (EVar Zero)

-- | A case on the outer binder of a binary lambda.
type MatchFirst f t = ECase TMultMany (EVar (Succ Zero)) (TCon Zero) [f, t]

-- | Kernel analog of the two curried source declarations.
type BoolBinary p q body = ELam p TMultMany (TCon Zero) (ELam q TMultMany (TCon Zero) body)

-- | The body of andBool.
type AndBody = MatchFirst FalseBool (EVar Zero)

-- | The body of orBool.
type OrBody = MatchFirst (EVar Zero) TrueBool

-- | Wrap an ordinarily typed body in an ordinary Bool lambda.
boolLambda :: HasType BoolSig (ETerm (TCon Zero) : g) e (TCon Zero) -> HasType BoolSig g (ELam tm TMultMany (TCon Zero) e) (FirstOrderArrow tm Zero Zero)
boolLambda body = TyLam KMultMany (KCon LHere) body (FreshTyFlag Zero (TCon Zero) Refl)

-- | Wrap an ordinarily typed body in two curried Bool lambdas.
boolBinary ::
    foreach (q :: TermMode) ->
    HasType BoolSig [ETerm (TCon Zero), ETerm (TCon Zero)] body (TCon Zero) ->
    HasType BoolSig [] (BoolBinary p q body) (BinaryArrow p q Zero Zero Zero)
boolBinary q body =
    TyLam
        KMultMany
        (KCon LHere)
        (boolLambda body)
        (FreshTyFlag Zero (TArr q (TTm (EMatch Unmatchable)) TMultMany (TCon Zero) (TCon Zero)) Refl)

-- | A case derivation whose alternatives share the surrounding binders.
caseFirst ::
    HasType BoolSig [ETerm (TCon Zero), ETerm (TCon Zero)] f (TCon Zero) ->
    HasType BoolSig [ETerm (TCon Zero), ETerm (TCon Zero)] t (TCon Zero) ->
    HasType BoolSig [ETerm (TCon Zero), ETerm (TCon Zero)] (MatchFirst f t) (TCon Zero)
caseFirst f t =
    TyCase
        KMultMany
        (TyVar (EThere EHere))
        (lookupAlgInd LHere)
        KArgsNil
        (LiftedResult (KCon LHere))
        (AltsCons SlotMultsNil f (AltsCons SlotMultsNil t AltsNil))

-- | Type False in any context.
falseType :: HasType BoolSig g FalseBool (TCon Zero)
falseType = TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil

-- | Type True in any context.
trueType :: HasType BoolSig g TrueBool (TCon Zero)
trueType = TyCon (lookupAlgInd LHere) (LThere LHere) KArgsNil SlotsNil

-- | Both arguments supply a finite premise for the legacy andBool.
andCertificate :: BinaryCertificate BoolSig AllFinitePremises ModeP ModeP Zero Zero Zero (BoolBinary ModeP ModeP AndBody)
andCertificate =
    let alg = lookupAlgInd LHere
     in certifyBinary
            AllFinitePremises
            ModeP
            ModeP
            Zero
            Zero
            (ECase TMultMany (EVar (Succ Zero)) (TCon Zero) [ECon Zero Zero [] [] [] [] [], EVar Zero])
            (boolBinary ModeP (caseFirst falseType (TyVar EHere)))
            (BinaryCase alg FirstParameter (BinaryCons (BinaryConstructor alg LHere) (BinaryCons SecondParameter BinaryNil)))

-- | Both arguments supply a finite premise for the legacy orBool.
orCertificate :: BinaryCertificate BoolSig AllFinitePremises ModeP ModeP Zero Zero Zero (BoolBinary ModeP ModeP OrBody)
orCertificate =
    let alg = lookupAlgInd LHere
     in certifyBinary
            AllFinitePremises
            ModeP
            ModeP
            Zero
            Zero
            (ECase TMultMany (EVar (Succ Zero)) (TCon Zero) [EVar Zero, ECon Zero (Succ Zero) [] [] [] [] []])
            (boolBinary ModeP (caseFirst (TyVar EHere) trueType))
            (BinaryCase alg FirstParameter (BinaryCons SecondParameter (BinaryCons (BinaryConstructor alg (LThere LHere)) BinaryNil)))

-- | The result uses the first argument and ignores the programmatic second.
firstCertificate :: BinaryCertificate BoolSig DeclaredPremises ModeL ModeP Zero Zero Zero (BoolBinary ModeL ModeP (EVar (Succ Zero)))
firstCertificate =
    certifyBinary
        DeclaredPremises
        ModeL
        ModeP
        Zero
        Zero
        (EVar (Succ Zero))
        (boolBinary ModeP (TyVar (EThere EHere)))
        FirstParameter

-- | The result uses the second argument and ignores the programmatic first.
secondCertificate :: BinaryCertificate BoolSig DeclaredPremises ModeP ModeL Zero Zero Zero (BoolBinary ModeP ModeL (EVar Zero))
secondCertificate =
    certifyBinary
        DeclaredPremises
        ModeP
        ModeL
        Zero
        Zero
        (EVar Zero)
        (boolBinary ModeL (TyVar EHere))
        SecondParameter

-- | False supplies both typing and its constructor result.
finiteFalse :: Actual BoolSig ModeL Zero FalseBool
finiteFalse = ActualL (Is (ECon Zero Zero [] [] [] [] [])) falseType (ReturnsNullary (lookupAlgInd LHere) LHere StarRefl)

-- | True supplies both typing and its constructor result.
finiteTrue :: Actual BoolSig ModeL Zero TrueBool
finiteTrue = ActualL (Is (ECon Zero (Succ Zero) [] [] [] [] [])) trueType (ReturnsNullary (lookupAlgInd LHere) (LThere LHere) StarRefl)

-- | A divergent argument can supply ordinary typing.
typedBottom :: Actual BoolSig ModeP Zero BottomBool
typedBottom = ActualP (Is (EFix (TCon Zero) (EVar Zero))) (TyFix (KCon LHere) (TyVar EHere))

-- | Individual andBool application using only the selected branch.
andFalseBottom :: StepsTo BoolSig [] (EApp (EApp (BoolBinary ModeP ModeP AndBody) FalseBool) BottomBool) FalseBool
andFalseBottom = StarStep (SAppL SBeta) (StarStep SBeta (StarStep (SCase ReadyEnd LHere) StarRefl))

-- | Individual orBool application using only the selected branch.
orTrueBottom :: StepsTo BoolSig [] (EApp (EApp (BoolBinary ModeP ModeP OrBody) TrueBool) BottomBool) TrueBool
orTrueBottom = StarStep (SAppL SBeta) (StarStep SBeta (StarStep (SCase ReadyEnd (LThere LHere)) StarRefl))

-- | In the other branch andBool demands the second operand.
andTrueBottomDiverges :: ReturnsNullary BoolSig Zero (EApp (EApp (BoolBinary ModeP ModeP AndBody) TrueBool) BottomBool) -> Void
andTrueBottomDiverges (ReturnsNullary _ _ steps) =
    let value = VCon ReadyEnd
        afterOuter = stepsStepFwd steps value (SAppL SBeta)
        afterInner = stepsStepFwd afterOuter value SBeta
        afterCase = stepsStepFwd afterInner value (SCase ReadyEnd (LThere LHere))
     in noValueAfterSelfStep SFix afterCase value

-- | In the other branch orBool demands the second operand.
orFalseBottomDiverges :: ReturnsNullary BoolSig Zero (EApp (EApp (BoolBinary ModeP ModeP OrBody) FalseBool) BottomBool) -> Void
orFalseBottomDiverges (ReturnsNullary _ _ steps) =
    let value = VCon ReadyEnd
        afterOuter = stepsStepFwd steps value (SAppL SBeta)
        afterInner = stepsStepFwd afterOuter value SBeta
        afterCase = stepsStepFwd afterInner value (SCase ReadyEnd LHere)
     in noValueAfterSelfStep SFix afterCase value

-- | A term whose only step is to itself cannot reach a value.
noValueAfterSelfStep :: Step sig [] e e -> StepsTo sig [] e v -> Value sig [] v -> Void
noValueAfterSelfStep self StarRefl val = valueNoStep val self
noValueAfterSelfStep self (StarStep step rest) val = case stepUnique self step of
    Refl -> noValueAfterSelfStep self rest val

-- | Obtain the Bool constructor from the application proof.
reachedBool :: Actual BoolSig ModeL Zero e -> Bool
reachedBool (ActualL _ _ (ReturnsNullary (LookupAlg LHere AlgInd) tag _)) =
    case tag of
        LHere -> False
        LThere LHere -> True
        LThere (LThere impossible) -> case impossible of {}

-- | Exercise all finite pairs and both mixed-mode applications.
main :: IO Unit
main = do
    paths <- getArgs
    case paths of
        ["--mutate", source, output] -> mutateProvider source output
        _ -> mapM_ checkDecoded paths >> checkProofs

-- | Exercise all finite pairs and both mixed-mode applications.
checkProofs :: IO Unit
checkProofs = do
    let andResults =
            [ reachedBool (applyBinary andCertificate finiteFalse finiteFalse)
            , reachedBool (applyBinary andCertificate finiteFalse finiteTrue)
            , reachedBool (applyBinary andCertificate finiteTrue finiteFalse)
            , reachedBool (applyBinary andCertificate finiteTrue finiteTrue)
            ]
        orResults =
            [ reachedBool (applyBinary orCertificate finiteFalse finiteFalse)
            , reachedBool (applyBinary orCertificate finiteFalse finiteTrue)
            , reachedBool (applyBinary orCertificate finiteTrue finiteFalse)
            , reachedBool (applyBinary orCertificate finiteTrue finiteTrue)
            ]
        mixed = [reachedBool (applyBinary firstCertificate finiteFalse typedBottom), reachedBool (applyBinary secondCertificate typedBottom finiteTrue)]
    unless (andResults == [False, False, False, True] && orResults == [False, True, True, True] && mixed == [False, True]) $
        fail "wrong result from binary premise proof"
    andFalseBottom `seq` orTrueBottom `seq` putStrLn "PASS binary premise model: 8 legacy pairs, 2 mixed bottom inputs and 2 short-circuit traces"

-- | Tie both Bool model bodies to the exact decoded branches of the library.
checkDecoded :: FilePath -> IO Unit
checkDecoded path = do
    artifact <- readOhsFile path >>= either fail pure
    unless (ohsModuleName artifact == "Data.Combinator.Dependent") $
        fail "expected the library combinator module"
    mapM_ (checkBody artifact) ["andBool", "orBool"]
  where
    checkBody artifact name = case [body | row <- ohsBindings artifact, ohbName row == name, ohbStatus row `elem` [OhsVerified, OhsTransparent], Just body <- [ohbBody row]] of
        [ELam ModeP TMultMany (TCon a) (ELam ModeP TMultMany (TCon b) (ECase TMultMany (EVar (Succ Zero)) (TCon d) arms))]
            | a == b
            , b == d
            , DeclDef (DKTyCon "GHC.Internal.Types" "Bool" []) (MkDecl [] [MkCon [], MkCon []]) _ : _ <- drop (natToInt d) (ohsDecls artifact)
            , let v = EVar Zero
            , let bool tag = ECon d tag [] [] [] [] []
            , arms == if name == "andBool" then [bool Zero, v] else [v, bool (Succ Zero)] ->
                pure ()
        _ -> fail ("unexpected decoded body for " ++ name ++ " in " ++ path)

-- | Replace one provider with a typed loop and recompute the artifact hashes.
mutateProvider :: FilePath -> FilePath -> IO Unit
mutateProvider source output = do
    artifact <- readOhsFile source >>= either fail pure
    let rows = ohsBindings artifact
    unless (ohsModuleName artifact == "MixedProvider" && length (filter ((== "second") . ohbName) rows) == 1) $
        fail "expected exactly one second in MixedProvider"
    changed <- either fail pure (stampOhsAbiHashes artifact{ohsBindings = map mutate rows})
    writeOhsFile output changed
  where
    mutate row
        | ohbName row == "second"
        , Just (ELam ModeP TMultMany (TCon a) (ELam ModeL TMultMany (TCon b) _)) <- ohbBody row =
            row{ohbBody = Just (ELam ModeP TMultMany (TCon a) (ELam ModeL TMultMany (TCon b) (EFix (TCon b) (EVar Zero))))}
    mutate row = row
