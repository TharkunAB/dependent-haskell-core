{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Closed selection chooses the first match and leaves unknown arguments stuck.
module FamilySelect where

import DHCore.Dep.Family.Equation
import DHCore.Dep.Family.Match
import DHCore.Dep.Family.Pattern
import DHCore.Dep.Family.Select
import DHCore.Dep.Par (ParNom (..), ParsNom (..))
import DHCore.Dep.Sig (Decl (..), Is (..))
import DHCore.Dep.Syntax (Kind (..), TermMode (..), Ty (..))
import DHCore.Dep.Untyped
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))

type TestFamily = [MkFamilyRule [] [Constructor Zero []] (TCon Zero), MkFamilyRule [KType] [Capture] (TVar Zero)]

-- | The first branch wins even when the fallback also matches.
firstWins :: findBranch TestFamily [UNode Zero Zero []] :~: Just (MkChosenRhs (TCon Zero) [])
firstWins = Refl

-- | A distinct head permits the fallback and preserves the exact argument.
laterWins :: findBranch TestFamily [UNode Zero (Succ Zero) []] :~: Just (MkChosenRhs (TVar Zero) [UNode Zero (Succ Zero) []])
laterWins = Refl

-- | A variable cannot rule out the first branch.
stuckVariable :: findBranch TestFamily [UVar Zero] :~: Nothing
stuckVariable = Refl

-- | Reduction of an argument can expose a match. Its original head proves no clash.
stuckBeta :: findBranch TestFamily [UApp (ULam (UVar Zero)) (UNode Zero Zero [])] :~: Nothing
stuckBeta = Refl

type ClosedPick = [MkDecl [] [], MkFamilyDecl [KType] ClosedEquations TestFamily]

-- | The erased type family takes one nominal parallel step at the selected branch.
firstReduction :: ParNom ClosedPick (UFam (Succ Zero) [UNode Zero Zero []]) (UNode Zero Zero [])
firstReduction =
    PNFamilyBeta
        (Is [MkFamilyRule [] [Constructor Zero []] (TCon Zero), MkFamilyRule [KType] [Capture] (TVar Zero)])
        (Is (TCon Zero))
        (Is [])
        (MatchHere (MatchCons (Is []) (MatchCon (Is []) Refl MatchNil) MatchNil))
        (PNCons (PNNode PNNil) PNNil)
        (MatchHere (MatchCons (Is []) (MatchCon (Is []) Refl MatchNil) MatchNil))

-- | An unreduced family never supplies the mismatch needed to choose the fallback.
stuckFamily :: findBranch TestFamily [UFam Zero []] :~: Nothing
stuckFamily = Refl
