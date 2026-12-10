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
) where

import DHCore.Dep.Erase (eraseE (..), eraseReflect, eraseTy (..))
import DHCore.Dep.Fresh (fTyTCon)
import DHCore.Dep.FunExt.Nat (natValue (..), natValueHasKind, natValueHasType, natValueTree)
import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..), observeJoin, observeSym)
import DHCore.Dep.FunExt.Tree (AllObservations, ConstructorTree, SameTree (..), observationsSameTree, reachesObservedTree, sameTreeObservations)
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Par (FromConNom (..), ParNom (..), ParNomStar, ParsNom (..), fromConNom, parNomRefl)
import DHCore.Dep.Sig (Con (..), Decl (..), Lookup (..), Sig, Slot (..), lookupAlgInd)
import DHCore.Dep.Syntax (Expr (..), Kind (..), SlotTag (..), TermMode (..), Ty (..), reflect (..))
import DHCore.Dep.Typing (HasKind (..), HasType (..), KArgs (..), LookupEntry (..), SlotsOk (..))
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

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

-- | Apply a logical identity lambda to a canonical Nat argument.
logicalNatApplication :: Nat -> Expr
logicalNatApplication n = EApp (ELam ModeL TMultMany (TCon Zero) (EVar Zero)) (natValue Zero n)

-- | The kernel types the application in the empty context for every numeral.
logicalNatApplicationType :: foreach (n :: Nat) -> HasType natSig [] (logicalNatApplication n) (TCon Zero)
logicalNatApplicationType n =
    TyApp (TyLam KMultMany (KCon LHere) (TyVar EHere) (fTyTCon Zero)) (natValueHasType n LHere)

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
                (StarStep (PNBeta PNVar (parNomRefl (eraseE (natValue Zero n)))) StarRefl)
                StarRefl
            )
