{-# LANGUAGE DependentTypes #-}

-- | The ordered equations of one type family in the signature.
module DHCore.Dep.Family.Equation (
    FamilyRule (..),
    patternArgs (..),
    patternArgsFrom (..),
    nextVar (..),
    remainingVars (..),
    consistentRules (..),
) where

import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Syntax (Kind, Ty (..), tConApp (..))
import Data.Nat.Dependent (Nat (..), eqNat (..), minus (..))
import GHC.List (List)

{- | Store the kinds of the captured variables, the saturated patterns and the result.
Bind the captures in pattern order. The rightmost capture has index zero.
-}
data FamilyRule = MkFamilyRule (List Kind) (List FamilyPat) Ty
    deriving (Eq, Show)

-- | Construct the LHS with one distinct de Bruijn variable for each capture.
patternArgs :: Nat -> List FamilyPat -> List Ty
patternArgs n ps = patternArgsFrom (nextVar n ps) ps

-- | Draw captures from the high end of the remaining index range.
patternArgsFrom :: Nat -> List FamilyPat -> List Ty
patternArgsFrom _ [] = []
patternArgsFrom n (p : ps) = patternTy n p : patternArgsFrom (remainingVars n p) ps

{- Note [Promoted family patterns]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Reconstruct a promoted family pattern with an empty parameter telescope.
KPro checks the declaration, constructor and instantiated field kinds
when WfFamilyRules checks this LHS. This restricts the rule to a datatype
with no parameters. The erased matcher observes the declaration, tag
and fields. Erasure discards the parameter arguments of TPro.
-}

patternTy :: Nat -> FamilyPat -> Ty
patternTy n Capture = TVar (remainingVars n Capture)
patternTy n (Constructor d ps) = tConApp d (patternArgsFrom n ps)
patternTy n (Promoted d i ps) = TPro d i [] (patternArgsFrom n ps)

-- | Return the upper bound after consuming all captures in one pattern.
remainingVars :: Nat -> FamilyPat -> Nat
remainingVars n Capture = minus n (Succ Zero)
remainingVars n (Constructor _ ps) = minus n (nextVar Zero ps)
remainingVars n (Promoted _ _ ps) = minus n (nextVar Zero ps)

-- | Return the first index beyond the capture vector.
nextVar :: Nat -> List FamilyPat -> Nat
nextVar n [] = n
nextVar n (p : ps) = nextVar (afterPat n p) ps

afterPat :: Nat -> FamilyPat -> Nat
afterPat n Capture = Succ n
afterPat n (Constructor _ ps) = nextVar n ps
afterPat n (Promoted _ _ ps) = nextVar n ps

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
apartPat (Constructor d ps) (Constructor e qs) = apartAt (eqNat d e) ps qs
apartPat (Promoted d i ps) (Promoted e j qs)
    | eqNat i j = apartAt (eqNat d e) ps qs
    | otherwise = True
apartPat _ _ = False

apartAt :: Bool -> List FamilyPat -> List FamilyPat -> Bool
apartAt False _ _ = True
apartAt True ps qs = apartPats ps qs
