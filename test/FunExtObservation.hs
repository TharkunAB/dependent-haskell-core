{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compile-time controls for finite observations of erased Nat terms.
module FunExtObservation (
    natDeclaration,
    oneTwoAtOne,
    oneTwoApartAtTwo,
    betaObservation,
    recoverBetaTree,
    closedBetaTerm,
    closedBetaReduct,
    recoverSettlement,
    settlementObservations,
    closedNatValueKind,
    logicalNatApplicationKind,
    logicalNatApplicationObservations,
    forwardedNatIdentityType,
    natIdentityObservations,
    constantNatZeroType,
    identityConstantNatApart,
    closedLogicalNatSettlement,
    funExtShift,
    funExtProofSubstitution,
    funExtCastErasure,
) where

import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (eraseE (..), eraseReflect, eraseTy (..))
import DHCore.Dep.Fresh (fTyTCon)
import DHCore.Dep.FunExt.ClosedNat (logicalNatSettlement)
import DHCore.Dep.FunExt.GroundArrow (GroundArrowObservations, GroundDatatype (..), GroundDecl (..), GroundRelatedApplications, GroundSettlement (..), GroundValue (..), groundArrowObservations)
import DHCore.Dep.FunExt.Nat (natValue (..), natValueHasKind, natValueHasType, natValueTree)
import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..), observeJoin, observeSym)
import DHCore.Dep.FunExt.Tree (AllObservations, ConstructorTree, SameTree (..), observationsSameTree, reachesObservedTree, sameTreeObservations)
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Logical.Positivity (DeclBoundTy (..), LogicalParamKinds (..), LogicalSig, StrictPosCon (..), StrictPosCons (..), StrictPosDecl (..), StrictPosDecls (..), StrictPosSlots (..), StrictPosTy (..), UniformSelfArgs (..))
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType (..), LogicalKArgs (..), LogicalKind (..), LogicalRuntimeType (..), LogicalSlotsOk (..), mkLogicalWfSig)
import DHCore.Dep.Par (FromConNom (..), ParNom (..), ParNomStar, ParsNom (..), conJoinNom, confluenceNom, fromConNom, parNomRefl)
import DHCore.Dep.Sig (Con (..), Decl (..), Lookup (..), Sig, Slot (..), lookupAlgInd)
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), MatchFlag (..), SlotTag (..), TermMode (..), Ty (..), reflect (..), shiftCo (..), substCo (..), termRepl (..))
import DHCore.Dep.Typing (HasKind (..), HasType (..), KArgs (..), LookupEntry (..), SlotsOk (..), WfCon (..), WfCons (..), WfDecls (..), WfKinds (..), WfSig, WfSlots (..))
import DHCore.Dep.Untyped (U (..))
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import FunExtGroundArrow ()

-- | The Nat declaration used by the logical recursion rule.
natSig :: Sig
natSig = [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]

-- | The fixture uses the same declaration as the logical recursion rule.
natDeclaration :: natSig :~: [NatDecl TMultMany Zero]
natDeclaration = Refl

-- | Zero in kernel syntax.
natZero :: Expr
natZero = natValue Zero Zero

-- | Successor in kernel syntax.
natSucc :: Expr -> Expr
natSucc e = ECon Zero (Succ Zero) [] [TagTm] [] [] [e]

-- | The two terms expose the same outer constructor.
oneTwoAtOne :: ConstructorObservation natSig (Succ Zero) (eraseE (natSucc natZero)) (eraseE (natSucc (natSucc natZero)))
oneTwoAtOne =
    ObserveSucc
        ( \_ _ _ trace -> case fromConNom [eraseE natZero] trace of
            FromConNom (ACons2 _ ANil2) -> MatchConstructor [eraseE (natSucc natZero)] StarRefl (ACons2 ObserveZero ANil2)
        )
        ( \_ _ _ trace -> case fromConNom [eraseE (natSucc natZero)] trace of
            FromConNom (ACons2 _ ANil2) -> MatchConstructor [eraseE natZero] StarRefl (ACons2 ObserveZero ANil2)
        )

-- | Looking at the field exposes Zero on the left and Successor on the right.
oneTwoApartAtTwo :: ConstructorObservation natSig (Succ (Succ Zero)) (eraseE (natSucc natZero)) (eraseE (natSucc (natSucc natZero))) -> Void
oneTwoApartAtTwo (ObserveSucc forward _) =
    case forward (Succ Zero) (Succ Zero) [eraseE natZero] StarRefl of
        MatchConstructor _ trace (ACons2 (ObserveSucc fieldForward _) ANil2) ->
            case fromConNom [eraseE (natSucc natZero)] trace of
                FromConNom (ACons2 fieldTrace ANil2) ->
                    case fieldForward (Succ Zero) Zero [] StarRefl of
                        MatchConstructor _ impossible _ ->
                            case fromConNom [eraseE natZero] (starTrans fieldTrace impossible) of {}

-- | A successor with a beta redex in its field.
betaTerm :: Expr
betaTerm = natSucc (EApp (ELam ModeP TMultMany (TCon Zero) (EVar Zero)) natZero)

-- | The field reduction supplies agreement at every depth.
betaObservations :: AllObservations natSig (eraseE betaTerm) (eraseE (natSucc natZero))
betaObservations depth =
    observeJoin
        natSig
        depth
        (eraseE betaTerm)
        (eraseE (natSucc natZero))
        (MkJoin (StarStep (PNCon (PNCons (PNBeta PNVar (parNomRefl (eraseE natZero))) PNNil)) StarRefl) StarRefl)

-- | A term and its beta reduct agree even when we inspect the field.
betaObservation :: ConstructorObservation natSig (Succ (Succ Zero)) (eraseE betaTerm) (eraseE (natSucc natZero))
betaObservation = betaObservations (Succ (Succ Zero))

-- | One successor is a constructor tree of depth two.
oneTree :: ConstructorTree (Succ (Succ Zero)) (eraseE (natSucc natZero))
oneTree = natValueTree Zero (Succ Zero)

-- | Depth-two agreement recovers the exact tree from a term with a redex.
recoverBetaTree :: ParNomStar natSig (eraseE betaTerm) (eraseE (natSucc natZero))
recoverBetaTree = reachesObservedTree oneTree (observeSym betaObservation)

-- | Type a successor of a closed Nat term.
typeNatSucc :: HasType natSig [] e (TCon Zero) -> HasType natSig [] (natSucc e) (TCon Zero)
typeNatSucc e = TyCon (lookupAlgInd LHere) (LThere LHere) KArgsNil (SlotsField e SlotsNil)

-- | Type zero in the empty context.
typeNatZero :: HasType natSig [] natZero (TCon Zero)
typeNatZero = natValueHasType Zero LHere

-- | The term with the beta redex is a closed Nat term.
closedBetaTerm :: HasType natSig [] betaTerm (TCon Zero)
closedBetaTerm = typeNatSucc (TyApp (TyLam KMultMany (KCon LHere) (TyVar EHere) (fTyTCon Zero)) typeNatZero)

-- | Its reduct is a closed term of the same type.
closedBetaReduct :: HasType natSig [] (natSucc natZero) (TCon Zero)
closedBetaReduct = natValueHasType (Succ Zero) LHere

-- | Transfer settlement from the constructor tree to the term with a redex.
recoverSettlement :: SameTree natSig (eraseE (natSucc natZero)) (eraseE betaTerm)
recoverSettlement =
    observationsSameTree
        natSig
        (eraseE (natSucc natZero))
        (SameTree (Succ (Succ Zero)) (eraseE (natSucc natZero)) oneTree StarRefl StarRefl)
        (\depth -> observeSym (betaObservations depth))

-- | The recovered common tree gives agreement at every finite depth.
settlementObservations :: AllObservations natSig (eraseE (natSucc natZero)) (eraseE betaTerm)
settlementObservations = sameTreeObservations natSig (eraseE (natSucc natZero)) (eraseE betaTerm) recoverSettlement

-- | The logical arrow over the test Nat declaration.
type LogicalNatArrow = TArr ModeL (TTm (EMatch Unmatchable)) TMultMany (TCon Zero) (TCon Zero)

-- | The identity lambda at the logical Nat arrow.
logicalNatIdentity :: Expr
logicalNatIdentity = ELam ModeL TMultMany (TCon Zero) (EVar Zero)

-- | The identity can be typed both at the top level and under another lambda.
logicalNatIdentityType :: HasType natSig g logicalNatIdentity LogicalNatArrow
logicalNatIdentityType = TyLam KMultMany (KCon LHere) (TyVar EHere) (fTyTCon Zero)

-- | Apply the identity lambda to a canonical Nat argument.
logicalNatApplication :: Nat -> Expr
logicalNatApplication n = EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) (natValue Zero n)

-- | The kernel types the application in the empty context for every numeral.
logicalNatApplicationType :: foreach (n :: Nat) -> HasType natSig [] (logicalNatApplication n) (TCon Zero)
logicalNatApplicationType n = TyApp logicalNatIdentityType (natValueHasType n LHere)

-- | The reflected argument has Nat as its index kind.
closedNatValueKind :: foreach (n :: Nat) -> HasKind natSig [] (reflect (natValue Zero n)) (KTy (TCon Zero))
closedNatValueKind n = natValueHasKind n LHere

-- | The reflected application has the same index kind as its argument.
logicalNatApplicationKind :: foreach (n :: Nat) -> HasKind natSig [] (reflect (logicalNatApplication n)) (KTy (TCon Zero))
logicalNatApplicationKind n = KTm (logicalNatApplicationType n) Refl

-- | After reflection, the application and its numeral agree at every depth.
logicalNatApplicationObservations ::
    foreach (n :: Nat) ->
    AllObservations natSig (eraseTy (reflect (logicalNatApplication n))) (eraseTy (reflect (natValue Zero n)))
logicalNatApplicationObservations n = case eraseReflect (natValue Zero n) of
    Refl ->
        sameTreeObservations
            natSig
            (eraseE (logicalNatApplication n))
            (eraseE (natValue Zero n))
            ( SameTree
                (Succ n)
                (eraseE (natValue Zero n))
                (natValueTree Zero n)
                (identityBeta (eraseE (natValue Zero n)))
                StarRefl
            )

-- | An application of the erased identity reduces to its argument.
identityBeta :: foreach (a :: U) -> ParNomStar natSig (UApp (eraseE logicalNatIdentity) a) a
identityBeta a = StarStep (PNBeta PNVar (parNomRefl a)) StarRefl

-- | A second lambda forwards its argument to the closed identity.
forwardedNatIdentity :: Expr
forwardedNatIdentity = ELam ModeL TMultMany (TCon Zero) (EApp logicalNatIdentity (EVar Zero))

-- | The forwarding lambda has the same closed logical arrow type.
forwardedNatIdentityType :: HasType natSig [] forwardedNatIdentity LogicalNatArrow
forwardedNatIdentityType =
    TyLam KMultMany (KCon LHere) (TyApp logicalNatIdentityType (TyVar EHere)) (fTyTCon Zero)

-- | Each application preserves the settlement of its own argument.
relatedNatIdentities :: GroundRelatedApplications natSig NatDatatype Zero NatDatatype Zero logicalNatIdentity forwardedNatIdentity
relatedNatIdentities a b _ _ (GroundSettlement v decl value left right) =
    GroundSettlement
        v
        decl
        value
        (starTrans (identityBeta (eraseE a)) left)
        ( StarStep
            (PNBeta (PNApp (PNLam PNVar) PNVar) (parNomRefl (eraseE b)))
            (starTrans (identityBeta (eraseE b)) right)
        )

-- | The bridge gives every canonical input the same observations on both sides.
natIdentityObservations :: GroundArrowObservations natSig NatDatatype Zero (eraseE logicalNatIdentity) (eraseE forwardedNatIdentity)
natIdentityObservations = groundArrowObservations natSig Zero logicalNatIdentity forwardedNatIdentity (GroundNatDecl LHere) relatedNatIdentities

-- | A logical lambda that returns zero for every argument.
constantNatZero :: Expr
constantNatZero = ELam ModeL TMultMany (TCon Zero) natZero

-- | The constant lambda has the same type as the identities.
constantNatZeroType :: HasType natSig [] constantNatZero LogicalNatArrow
constantNatZeroType =
    TyLam KMultMany (KCon LHere) (TyCon (lookupAlgInd LHere) LHere KArgsNil SlotsNil) (fTyTCon Zero)

-- | Identity and constant zero disagree at input one and depth one.
identityConstantNatApart :: GroundArrowObservations natSig NatDatatype Zero (eraseE logicalNatIdentity) (eraseE constantNatZero) -> Void
identityConstantNatApart observations =
    case observations (natValue Zero (Succ Zero)) (NatValue (Succ Zero)) (Succ Zero) of
        ObserveSucc forward _ ->
            case forward (Succ Zero) (Succ Zero) [eraseE natZero] (identityBeta (eraseE (natValue Zero (Succ Zero)))) of
                MatchConstructor fields right _ ->
                    case confluenceNom
                        natSig
                        (UApp (eraseE constantNatZero) (eraseE (natValue Zero (Succ Zero))))
                        (StarStep (PNBeta (parNomRefl (eraseE natZero)) (parNomRefl (eraseE (natValue Zero (Succ Zero))))) StarRefl)
                        right of
                        MkJoin fromZero fromSucc -> case conJoinNom [] fields (MkJoin fromZero fromSucc) of {}

-- | Keep the scoped image of a signature field.
scopedField :: forall {d :: Nat} {n :: Nat}. foreach (tree :: I.Ty (I.Bounds d n)) -> I.ScopedTy d n (I.forgetTy tree)
scopedField tree = I.ImageTy (Is tree) Refl

-- | The Nat declaration has a well-formed recursive field.
wfNatSig :: WfSig natSig
wfNatSig =
    WfDeclsCons
        WfKindsNil
        ( WfConsCons
            (WfCon WfSlotsNil)
            ( WfConsCons
                (WfCon (WfSlotsField KMultMany (scopedField I.TMultMany) (KCon LHere) (scopedField (I.TCon Zero)) WfSlotsNil))
                WfConsNil
            )
        )
        WfDeclsNil

-- | The self field is strictly positive in this declaration.
positiveNatSig :: LogicalSig natSig
positiveNatSig =
    SPDeclsCons
        ( SPDeclData
            LPKNil
            (SPConsCons (StrictPosCon SPSNil) (SPConsCons (StrictPosCon (SPSField DBMultMany (SPSelf Refl USANil) SPSNil)) SPConsNil))
        )
        SPDeclsNil

-- | Nat is a logical runtime type in each context used by the fixture.
logicalNatKind :: LogicalKind natSig g L0 (TCon Zero) KType
logicalNatKind = LKConApp (Is Zero) (Is []) LHere LKArgsNil

-- | S applied to an identity redex is a closed logical Nat term.
logicalBetaTerm :: LogicalHasType natSig [] L0 betaTerm (TCon Zero)
logicalBetaTerm =
    LTyCon
        LHere
        (LThere LHere)
        LKArgsNil
        ( LSlotsField
            ( LTyApp
                (LTyLam KMultMany logicalNatKind (LTyVar EHere (LLiftedResult logicalNatKind)) (fTyTCon Zero))
                (LTyCon LHere LHere LKArgsNil LSlotsNil)
            )
            LSlotsNil
        )

-- | The closed theorem settles the redex in the field of the constructor.
closedLogicalNatSettlement :: GroundSettlement natSig NatDatatype Zero (eraseE betaTerm) (eraseE betaTerm)
closedLogicalNatSettlement = logicalNatSettlement natSig Zero betaTerm (mkLogicalWfSig natSig wfNatSig positiveNatSig) LHere logicalBetaTerm

-- | A raw coercion with free variables in the endpoints and proof.
rawFunExt :: Co
rawFunExt = CoFunExt (Succ Zero) (TVar Zero) (TVar (Succ Zero)) (EVar Zero)

-- | Shifting reaches all fields except the declaration index.
funExtShift :: shiftCo Zero rawFunExt :~: CoFunExt (Succ Zero) (TVar (Succ Zero)) (TVar (Succ (Succ Zero))) (EVar (Succ Zero))
funExtShift = Refl

-- | A let substitution can replace the proof variable with an expression.
funExtProofSubstitution :: substCo Zero (termRepl natZero) rawFunExt :~: CoFunExt (Succ Zero) (reflect natZero) (TVar Zero) natZero
funExtProofSubstitution = Refl

-- | A cast discards the raw coercion on the nominal-erasure path.
funExtCastErasure :: eraseE (ECast natZero rawFunExt) :~: eraseE natZero
funExtCastErasure = Refl
