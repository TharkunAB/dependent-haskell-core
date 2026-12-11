{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Closed Bool and Empty controls for ground arrow observations.
module FunExtGroundArrow (
    boolTrueKind,
    boolIdentityType,
    boolConstantFalseType,
    boolIdentityAgreement,
    boolIdentityConstantApart,
    emptyTrueType,
    emptyFalseType,
    emptyConstantsAgreement,
    emptyProjectionUnsound,
    emptyLoopType,
    emptyLoopUnroll,
    emptyLoopHasNoCanonicalValue,
    emptyLogicalImpossible,
    closedLogicalBoolObservations,
    checkClosedLogicalGround,
    boolLoopType,
    boolLoopNoValue,
    emptyLoopNoValue,
) where

import DHCore.Dep.Check (wfSig)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.EraseThm (RStep (..), eraseSteps)
import DHCore.Dep.Fresh (fTyTCon)
import DHCore.Dep.FunExt.ClosedEnum (PointwiseCase (..), logicalBoolApplicationObservations, logicalBoolSettlement, logicalPointwiseCase)
import DHCore.Dep.FunExt.GroundArrow (GroundArrowObservations, GroundDatatype (..), GroundDecl (..), GroundRelatedApplications, GroundSettlement (..), GroundValue (..), groundArrowObservations, groundValueHasKind)
import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..))
import DHCore.Dep.FunExt.Tree (AllObservations)
import DHCore.Dep.Logical.Consistency (logicalConsistent)
import DHCore.Dep.Logical.NbE (ClosedSteps, ClosedValue)
import DHCore.Dep.Logical.Positivity (checkLogicalSig)
import DHCore.Dep.Logical.Typing (Level (..), LogicalAltsOk (..), LogicalHasType (..), LogicalKArgs (..), LogicalKind (..), LogicalRuntimeType (..), LogicalSlotsOk (..), LogicalWfSig, logicalToHasType, mkLogicalWfSig)
import DHCore.Dep.Par (FromConNom (..), ParNom (..), ParNomStar, conJoinNom, confluenceNom, fromConNom, parNomRefl)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Lookup (..), Sig, Slot (..), lookupAlgInd)
import DHCore.Dep.Step (stepUnique, valueNoStep)
import DHCore.Dep.Syntax (Co (CoRefl), Expr (..), Kind (..), MatchFlag (..), RArg (RANom), RetVis (Required), SlotTag (TagCo), TermMode (..), Ty (..), reflect (..), tConApp (..))
import DHCore.Dep.Typing (CoHas (CRefl), HasKind (..), HasType (..), KArgs (..), LookupEntry (..), SlotMultsOk (..), SlotsOk (..), Step (..), WfSig)
import DHCore.Dep.Untyped (U (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

-- | The signature has Bool, Empty, and equality of Bool indices.
groundSig :: Sig
groundSig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] []
    , MkDecl [KTy (TCon Zero), KTy (TCon Zero)] [MkCon [SEq (MkEqn (TVar (Succ Zero)) (TVar Zero))]]
    ]

-- | The two nullary constructors at the Bool index.
boolDeclaration :: GroundDecl groundSig BoolDatatype Zero
boolDeclaration = GroundBoolDecl LHere

-- | The declaration at the Empty index has no constructor.
emptyDeclaration :: GroundDecl groundSig EmptyDatatype (Succ Zero)
emptyDeclaration = GroundEmptyDecl (LThere LHere)

-- | The source Bool constructors.
boolFalse, boolTrue :: Expr
boolFalse = ECon Zero Zero [] [] [] [] []
boolTrue = ECon Zero (Succ Zero) [] [] [] [] []

-- | The reflected True constructor has kind Bool.
boolTrueKind :: HasKind groundSig [] (reflect boolTrue) (KTy (TCon Zero))
boolTrueKind = groundValueHasKind boolDeclaration BoolTrue

-- | A logical arrow from the given datatype to Bool.
type LogicalBoolArrow d = TArr ModeL (TTm (EMatch Unmatchable)) TMultMany (TCon d) (TCon Zero)

-- | A Bool identity and a function that always returns False.
boolIdentity, boolConstantFalse :: Expr
boolIdentity = ELam ModeL TMultMany (TCon Zero) (EVar Zero)
boolConstantFalse = ELam ModeL TMultMany (TCon Zero) boolFalse

-- | The closed Bool identity has the logical Bool arrow type.
boolIdentityType :: HasType groundSig [] boolIdentity (LogicalBoolArrow Zero)
boolIdentityType = TyLam KMultMany (KCon LHere) (TyVar EHere) (fTyTCon Zero)

-- | The closed Bool constant has the same logical arrow type.
boolConstantFalseType :: HasType groundSig [] boolConstantFalse (LogicalBoolArrow Zero)
boolConstantFalseType = TyLam KMultMany (KCon LHere) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (fTyTCon Zero)

-- | The erased Bool identity returns its argument by beta reduction.
boolIdentityBeta :: foreach (arg :: U) -> ParNomStar groundSig (UApp (eraseE boolIdentity) arg) arg
boolIdentityBeta arg = StarStep (PNBeta PNVar (parNomRefl arg)) StarRefl

-- | Identity preserves the common settlement of two arguments.
boolIdentityRelated :: GroundRelatedApplications groundSig BoolDatatype Zero BoolDatatype Zero boolIdentity boolIdentity
boolIdentityRelated a b _ _ (GroundSettlement v decl canonical left right) =
    GroundSettlement v decl canonical (starTrans (boolIdentityBeta (eraseE a)) left) (starTrans (boolIdentityBeta (eraseE b)) right)

-- | The generic bridge applies to the Bool domain and codomain.
boolIdentityAgreement :: GroundArrowObservations groundSig BoolDatatype Zero (eraseE boolIdentity) (eraseE boolIdentity)
boolIdentityAgreement = groundArrowObservations groundSig Zero boolIdentity boolIdentity boolDeclaration boolIdentityRelated

-- | The two Bool functions differ at True and observation depth one.
boolIdentityConstantApart :: GroundArrowObservations groundSig BoolDatatype Zero (eraseE boolIdentity) (eraseE boolConstantFalse) -> Void
boolIdentityConstantApart observations = case observations boolTrue BoolTrue (Succ Zero) of
    ObserveSucc forward _ -> case forward (Succ Zero) (Succ Zero) [] (boolIdentityBeta (eraseE boolTrue)) of
        MatchConstructor fields right _ ->
            case confluenceNom
                groundSig
                (UApp (eraseE boolConstantFalse) (eraseE boolTrue))
                (StarStep (PNBeta (parNomRefl (eraseE boolFalse)) (parNomRefl (eraseE boolTrue))) StarRefl)
                right of
                MkJoin fromFalse fromTrue -> case conJoinNom [] fields (MkJoin fromFalse fromTrue) of {}

-- | Two constants with the same Empty domain and different Bool results.
emptyTrue, emptyFalse :: Expr
emptyTrue = ELam ModeL TMultMany (TCon (Succ Zero)) boolTrue
emptyFalse = ELam ModeL TMultMany (TCon (Succ Zero)) boolFalse

-- | The True constant has the closed Empty to Bool arrow type.
emptyTrueType :: HasType groundSig [] emptyTrue (LogicalBoolArrow (Succ Zero))
emptyTrueType = TyLam KMultMany (KCon (LThere LHere)) (TyCon (lookupAlgInd LHere) (LThere LHere) KArgsNil SlotsNil) (fTyTCon Zero)

-- | The False constant has the same Empty to Bool arrow type.
emptyFalseType :: HasType groundSig [] emptyFalse (LogicalBoolArrow (Succ Zero))
emptyFalseType = TyLam KMultMany (KCon (LThere LHere)) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (fTyTCon Zero)

-- | An Empty argument pair cannot supply the canonical settlement premise.
emptyConstantsRelated :: GroundRelatedApplications groundSig EmptyDatatype (Succ Zero) BoolDatatype Zero emptyTrue emptyFalse
emptyConstantsRelated _ _ _ _ (GroundSettlement _ _ value _ _) = case value of {}

-- | The two functions agree pointwise on the empty set of canonical inputs.
emptyConstantsAgreement :: GroundArrowObservations groundSig EmptyDatatype (Succ Zero) (eraseE emptyTrue) (eraseE emptyFalse)
emptyConstantsAgreement = groundArrowObservations groundSig Zero emptyTrue emptyFalse emptyDeclaration emptyConstantsRelated

-- | Pointwise agreement over Empty cannot justify comparing the two results.
emptyProjectionUnsound ::
    ( GroundArrowObservations groundSig EmptyDatatype (Succ Zero) (eraseE emptyTrue) (eraseE emptyFalse) ->
      AllObservations groundSig (eraseE boolTrue) (eraseE boolFalse)
    ) ->
    Void
emptyProjectionUnsound project = case project emptyConstantsAgreement (Succ Zero) of
    ObserveSucc forward _ -> case forward (Succ Zero) (Succ Zero) [] StarRefl of
        MatchConstructor _ falseToTrue _ -> case fromConNom [] falseToTrue of {}

-- | A fixed point of the identity at Empty.
emptyLoop :: Expr
emptyLoop = EFix (TCon (Succ Zero)) (EVar Zero)

-- | The general kernel typing judgment admits this closed Empty term.
emptyLoopType :: HasType groundSig [] emptyLoop (TCon (Succ Zero))
emptyLoopType = TyFix (KCon (LThere LHere)) (TyVar EHere)

-- | The program term unrolls to itself under nominal parallel reduction.
emptyLoopUnroll :: ParNom groundSig (eraseE emptyLoop) (eraseE emptyLoop)
emptyLoopUnroll = PNUnroll PNVar

-- | The typed program term supplies no canonical Empty argument.
emptyLoopHasNoCanonicalValue :: GroundValue EmptyDatatype (Succ Zero) emptyLoop -> Void
emptyLoopHasNoCanonicalValue value = case value of {}

-- | The signature rejects a closed logical inhabitant of Empty.
emptyLogicalImpossible ::
    foreach (e :: Expr) ->
    LogicalWfSig groundSig ->
    LogicalHasType groundSig [] L0 e (TCon (Succ Zero)) ->
    Void
emptyLogicalImpossible e wf = logicalConsistent groundSig (Succ Zero) e wf (LThere LHere)

-- | Bool has a looping term in the ordinary typing judgment.
boolLoop :: Expr
boolLoop = EFix (TCon Zero) (EVar Zero)

-- | Ordinary typing accepts the loop at Bool.
boolLoopType :: HasType groundSig [] boolLoop (TCon Zero)
boolLoopType = TyFix (KCon LHere) (TyVar EHere)

-- | Every step of a self-stepping expression stays at the same nonvalue.
loopNoValue :: Step groundSig [] e e -> ClosedSteps groundSig e v -> ClosedValue groundSig v -> Void
loopNoValue loop StarRefl value = valueNoStep value loop
loopNoValue loop (StarStep step rest) value = case stepUnique loop step of
    Refl -> loopNoValue loop rest value

-- | Ordinary Bool can diverge.
boolLoopNoValue :: ClosedSteps groundSig boolLoop v -> ClosedValue groundSig v -> Void
boolLoopNoValue = loopNoValue SFix

-- | Ordinary Empty can diverge.
emptyLoopNoValue :: ClosedSteps groundSig emptyLoop v -> ClosedValue groundSig v -> Void
emptyLoopNoValue = loopNoValue SFix

-- | Bool is a logical runtime type in each context of the fixture.
logicalBoolKind :: LogicalKind groundSig g L0 (TCon Zero) KType
logicalBoolKind = LKConApp (Is Zero) (Is []) LHere LKArgsNil

-- | The closed logical input is an actual beta redex.
boolInput :: Expr
boolInput = EApp boolIdentity boolTrue

-- | The argument satisfies the logical typing premise before reduction.
logicalBoolInput :: LogicalHasType groundSig [] L0 boolInput (TCon Zero)
logicalBoolInput =
    LTyApp
        (LTyLam KMultMany logicalBoolKind (LTyVar EHere (LLiftedResult logicalBoolKind)) (fTyTCon Zero))
        (LTyCon LHere (LThere LHere) LKArgsNil LSlotsNil)

-- | The observation theorem accepts an arbitrary logical term at this argument.
closedLogicalBoolObservations ::
    LogicalWfSig groundSig ->
    AllObservations groundSig (eraseE (EApp boolIdentity boolInput)) (eraseE (EApp boolIdentity boolInput))
closedLogicalBoolObservations wf =
    logicalBoolApplicationObservations groundSig Zero Zero boolIdentity boolIdentity boolInput wf LHere logicalBoolInput boolIdentityRelated

-- | A term retained together with its checked pointwise witness type.
data CheckedBoolPointwise where
    CheckedBoolPointwise ::
        foreach (proof :: Expr) ->
        LogicalHasType groundSig [] L0 proof (TPi ModeL Required TMultMany (TCon Zero) (tConApp (Succ (Succ Zero)) [TVar Zero, TVar Zero])) ->
        CheckedBoolPointwise

-- | The retained witness evaluates its Bool argument before returning Refl.
logicalBoolPointwiseProof :: CheckedBoolPointwise
logicalBoolPointwiseProof =
    CheckedBoolPointwise
        ( ELamR
            ModeL
            Required
            TMultMany
            (TCon Zero)
            ( ECase
                TMultMany
                (EVar Zero)
                (TApp (TApp (TCon (Succ (Succ Zero))) (TVar Zero)) (TVar Zero))
                [ ECon (Succ (Succ Zero)) Zero [TVar Zero, TVar Zero] [TagCo] [] [RANom (CoRefl (TVar Zero))] []
                , ECon (Succ (Succ Zero)) Zero [TVar Zero, TVar Zero] [TagCo] [] [RANom (CoRefl (TVar Zero))] []
                ]
            )
        )
        ( let decl = LThere (LThere LHere)
              index = KVarR EHere
              args = LKArgsIdx index (LKArgsIdx index LKArgsNil)
              eqKind = LKConApp (Is (Succ (Succ Zero))) (Is [TVar Zero, TVar Zero]) decl args
              refl = LTyCon decl LHere args (LSlotsEq (CRefl index) LSlotsNil)
              arms = LAltsCons SlotMultsNil refl (LAltsCons SlotMultsNil refl LAltsNil)
           in LTyLamR
                KMultMany
                logicalBoolKind
                eqKind
                (LTyCase KMultMany (LTyVarR EHere logicalBoolKind) LHere LKArgsNil (LLiftedResult eqKind) arms)
        )

-- | Check settlement and the strict proof case in the validated signature.
checkClosedLogicalGround :: Bool
checkClosedLogicalGround = case (wfSig groundSig, checkLogicalSig groundSig) of
    (Just wf, Just positive) ->
        let checked = mkLogicalWfSig groundSig wf positive
         in case logicalBoolSettlement groundSig Zero boolInput checked LHere logicalBoolInput of
                GroundSettlement _ _ BoolFalse _ _ -> False
                GroundSettlement _ _ BoolTrue _ _ ->
                    observeInput checked
                        && case logicalBoolPointwiseProof of
                            CheckedBoolPointwise proof typedProof -> case logicalPointwiseCase
                                @TMultMany
                                @(TCon Zero)
                                @(ECoLam (reflect boolInput) (reflect boolInput) boolTrue)
                                groundSig
                                (Succ (Succ Zero))
                                [KTy (TCon Zero), KTy (TCon Zero)]
                                [SEq (MkEqn (TVar (Succ Zero)) (TVar Zero))]
                                [reflect boolInput, reflect boolInput]
                                proof
                                boolInput
                                checked
                                (LThere (LThere LHere))
                                typedProof
                                logicalBoolInput
                                Refl of
                                PointwiseCase _ _ _ trace -> checkDemand wf proof typedProof trace
    _ -> False

-- | Apply the observation at depth one to the actual beta reduction of the input.
observeInput :: LogicalWfSig groundSig -> Bool
observeInput wf = case closedLogicalBoolObservations wf (Succ Zero) of
    ObserveSucc forward _ ->
        let beta = boolIdentityBeta (eraseE boolInput)
            trueTrace = starTrans beta (boolIdentityBeta (eraseE boolTrue))
         in case forward (Succ Zero) (Succ Zero) [] trueTrace of
                MatchConstructor [] _ _ -> True
                MatchConstructor (_ : _) _ _ -> False

-- | The selected case has logical typing with a locally bound coercion.
logicalProjection ::
    LogicalHasType groundSig [] L0 proof (TPi ModeL Required TMultMany (TCon Zero) (tConApp (Succ (Succ Zero)) [TVar Zero, TVar Zero])) ->
    LogicalHasType
        groundSig
        []
        L0
        ( ECase
            TMultMany
            (EApp proof boolInput)
            (TCon Zero)
            [ECoLam (reflect boolInput) (reflect boolInput) boolTrue]
        )
        (TCon Zero)
logicalProjection typedProof =
    let idx = KTm (logicalToHasType groundSig logicalBoolInput) Refl
        arm = LTyCoLam idx idx logicalBoolKind (LTyCon LHere (LThere LHere) LKArgsNil LSlotsNil)
     in LTyCase
            KMultMany
            (LTyAppR typedProof logicalBoolInput)
            (LThere (LThere LHere))
            (LKArgsIdx idx (LKArgsIdx idx LKArgsNil))
            (LLiftedResult logicalBoolKind)
            (LAltsCons (SlotMultsEq SlotMultsNil) arm LAltsNil)

-- | The proof application, argument case and outer match survive erasure.
checkDemand ::
    WfSig groundSig ->
    foreach (proof :: Expr) ->
    LogicalHasType groundSig [] L0 proof (TPi ModeL Required TMultMany (TCon Zero) (tConApp (Succ (Succ Zero)) [TVar Zero, TVar Zero])) ->
    ClosedSteps
        groundSig
        ( ECase
            TMultMany
            (EApp proof boolInput)
            (TCon Zero)
            [ECoLam (reflect boolInput) (reflect boolInput) boolTrue]
        )
        end ->
    Bool
checkDemand
    wf
    proof
    typedProof
    trace@( StarStep
                (SCaseScrut SBetaR)
                ( StarStep
                        (SCaseScrut (SCaseScrut SBeta))
                        (StarStep (SCaseScrut (SCase _ _)) (StarStep (SCase _ _) StarRefl))
                    )
            ) =
        case eraseSteps
            groundSig
            wf
            ( ECase
                TMultMany
                (EApp proof boolInput)
                (TCon Zero)
                [ECoLam (reflect boolInput) (reflect boolInput) boolTrue]
            )
            (logicalToHasType groundSig (logicalProjection typedProof))
            trace of
            StarStep
                (RSCaseScrut RSBeta)
                ( StarStep
                        (RSCaseScrut (RSCaseScrut RSBeta))
                        (StarStep (RSCaseScrut (RSCase _ _)) (StarStep (RSCase _ _) StarRefl))
                    ) -> True
            _ -> False
checkDemand _ _ _ _ = False
