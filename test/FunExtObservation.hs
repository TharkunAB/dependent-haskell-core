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
) where

import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.FunExt.Observation (ConstructorMatch (..), ConstructorObservation (..), observeJoin, observeSym)
import DHCore.Dep.FunExt.Tree (ConstructorTree (..), reachesObservedTree)
import DHCore.Dep.Logical.FixNatSyntax (NatDecl)
import DHCore.Dep.Par (FromConNom (..), ParNom (..), ParNomStar, ParsNom (..), fromConNom, parNomRefl)
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), SlotTag (..), TermMode (..), Ty (..))
import Data.List.Dependent.All (All (..), All2 (..))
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
natZero = ECon Zero Zero [] [] [] [] []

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

-- | A term and its beta reduct agree even when we inspect the field.
betaObservation :: ConstructorObservation natSig (Succ (Succ Zero)) (eraseE betaTerm) (eraseE (natSucc natZero))
betaObservation =
    observeJoin
        natSig
        (Succ (Succ Zero))
        (eraseE betaTerm)
        (eraseE (natSucc natZero))
        (MkJoin (StarStep (PNCon (PNCons (PNBeta PNVar (parNomRefl (eraseE natZero))) PNNil)) StarRefl) StarRefl)

-- | One successor is a constructor tree of depth two.
oneTree :: ConstructorTree (Succ (Succ Zero)) (eraseE (natSucc natZero))
oneTree =
    TreeCon
        (Succ Zero)
        (Succ Zero)
        [eraseE natZero]
        (AllCons (TreeCon (Succ Zero) Zero [] AllNil) AllNil)

-- | Depth-two agreement recovers the exact tree from a term with a redex.
recoverBetaTree :: ParNomStar natSig (eraseE betaTerm) (eraseE (natSucc natZero))
recoverBetaTree = reachesObservedTree oneTree (observeSym betaObservation)
