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
) where

import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.Fresh (fTyTCon)
import DHCore.Dep.FunExt.GroundArrow (GroundArrowObservations, GroundDatatype (..), GroundDecl (..), GroundRelatedApplications, GroundSettlement (..), GroundValue (..), groundArrowObservations, groundValueHasKind)
import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..))
import DHCore.Dep.FunExt.Tree (AllObservations)
import DHCore.Dep.Par (FromConNom (..), ParNom (..), ParNomStar, conJoinNom, confluenceNom, fromConNom, parNomRefl)
import DHCore.Dep.Sig (Con (..), Decl (..), Lookup (..), Sig, lookupAlgInd)
import DHCore.Dep.Syntax (Expr (..), Kind (..), MatchFlag (..), TermMode (..), Ty (..), reflect (..))
import DHCore.Dep.Typing (HasKind (..), HasType (..), KArgs (..), LookupEntry (..), SlotsOk (..))
import DHCore.Dep.Untyped (U (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Void (Void)

-- | The signature has Bool first and a constructorless datatype second.
groundSig :: Sig
groundSig = [MkDecl [] [MkCon [], MkCon []], MkDecl [] []]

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
