{-# LANGUAGE DependentTypes #-}

-- | The ordered equations of one type family in the signature.
module DHCore.Dep.Family.Equation (FamilyRule (..), patternArgs (..), nextVar (..), consistentRules (..)) where

import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Syntax (Kind, Ty (..), tConApp (..))
import Data.Nat.Dependent (Nat (..), eqNat (..))
import GHC.List (List)

{- | Store the kinds of the captured variables, the saturated patterns and the result.
The RHS uses de Bruijn indices into the left-to-right capture vector.
-}
data FamilyRule = MkFamilyRule (List Kind) (List FamilyPat) Ty
    deriving (Eq, Show)

-- | Construct the LHS with one distinct de Bruijn variable for each capture.
patternArgs :: Nat -> List FamilyPat -> List Ty
patternArgs _ [] = []
patternArgs n (p : ps) = patternTy n p : patternArgs (afterPat n p) ps

patternTy :: Nat -> FamilyPat -> Ty
patternTy n Capture = TVar n
patternTy n (Constructor d ps) = tConApp d (patternArgs n ps)

-- | Return the first index beyond the capture vector.
nextVar :: Nat -> List FamilyPat -> Nat
nextVar n [] = n
nextVar n (p : ps) = nextVar (afterPat n p) ps

afterPat :: Nat -> FamilyPat -> Nat
afterPat n Capture = Succ n
afterPat n (Constructor _ ps) = nextVar n ps

-- | Require pairwise rigid mismatch for open equations. Closed uses check priority.
consistentRules :: FamilyMode -> List FamilyRule -> Bool
consistentRules ClosedEquations _ = True
consistentRules OpenEquations [] = True
consistentRules OpenEquations (MkFamilyRule _ ps _ : rs) = both (allApart ps rs) (consistentRules OpenEquations rs)

both :: Bool -> Bool -> Bool
both False _ = False
both True b = b

eitherPat :: Bool -> Bool -> Bool
eitherPat True _ = True
eitherPat False b = b

allApart :: List FamilyPat -> List FamilyRule -> Bool
allApart _ [] = True
allApart ps (MkFamilyRule _ qs _ : rest) = both (apartPats ps qs) (allApart ps rest)

apartPats :: List FamilyPat -> List FamilyPat -> Bool
apartPats [] _ = False
apartPats (_ : _) [] = False
apartPats (p : ps) (q : qs) = eitherPat (apartPat p q) (apartPats ps qs)

apartPat :: FamilyPat -> FamilyPat -> Bool
apartPat Capture _ = False
apartPat (Constructor _ _) Capture = False
apartPat (Constructor d ps) (Constructor e qs) = apartAt (eqNat d e) ps qs

apartAt :: Bool -> List FamilyPat -> List FamilyPat -> Bool
apartAt False _ _ = True
apartAt True ps qs = apartPats ps qs
