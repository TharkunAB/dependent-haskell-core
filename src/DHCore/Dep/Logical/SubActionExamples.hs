{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Closed instances of the list action of "DHCore.Dep.Logical.SubAction".
The type checker evaluates each one. See Note [Composing list actions].
-}
module DHCore.Dep.Logical.SubActionExamples (
    idList2 (..),
    idZero (..),
    idOne (..),
    idFive (..),
    compList1 (..),
    compList2 (..),
    compInScope (..),
    compOutOfScope (..),
) where

import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Syntax hiding (shiftEN)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | The identity list of a context with two entries, at target length 2.
idList2 :: SubList
idList2 = SLCons (RANom (CoRefl unitBody)) (EVar Zero) (SLCons (RANom (CoRefl unitBody)) (EVar (Succ Zero)) SLNil)

-- Negative example (not compiled). In a context whose entry 0 is a term,
-- the list @SLCons (RANom (CoVar Zero)) (ETy unitBody) SLNil@ is the identity
-- of a coercion entry. It does not fix @ECoVar@-sorted syntax at index 0
-- when the entry is a term: the coercion slot of the replacement is the
-- dummy coercion, so a 'CoVar' at a term index is not fixed.

-- | Variable 0 is fixed.
idZero :: actEAt (Succ (Succ Zero)) Zero idList2 (EVar Zero) :~: EVar Zero
idZero = Refl

-- | Variable 1 is fixed.
idOne :: actEAt (Succ (Succ Zero)) Zero idList2 (EVar (Succ Zero)) :~: EVar (Succ Zero)
idOne = Refl

-- | Variable 5 is out of scope and is fixed: the nil clause shifts by 2 and the two replacements close two gaps.
idFive :: actEAt (Succ (Succ Zero)) Zero idList2 (EVar (Succ (Succ (Succ (Succ (Succ Zero)))))) :~: EVar (Succ (Succ (Succ (Succ (Succ Zero)))))
idFive = Refl

-- | A list from a context with one entry to a context with two entries.
compList1 :: SubList
compList1 = SLCons (RANom (CoRefl unitBody)) (EVar (Succ Zero)) SLNil

-- | A list from a context with two entries to a context with three entries.
compList2 :: SubList
compList2 = SLCons (RANom (CoRefl unitBody)) (EVar (Succ (Succ Zero))) (SLCons (RANom (CoRefl unitBody)) (EVar Zero) SLNil)

-- | The composition law at the variable in scope.
compInScope :: actEAt (Succ (Succ (Succ Zero))) Zero (compSL (Succ (Succ (Succ Zero))) compList1 compList2) (EVar Zero) :~: actEAt (Succ (Succ (Succ Zero))) Zero compList2 (actEAt (Succ (Succ Zero)) Zero compList1 (EVar Zero))
compInScope = Refl

-- | The composition law at the out-of-scope variable 4.
compOutOfScope :: actEAt (Succ (Succ (Succ Zero))) Zero (compSL (Succ (Succ (Succ Zero))) compList1 compList2) (EVar (Succ (Succ (Succ (Succ Zero))))) :~: actEAt (Succ (Succ (Succ Zero))) Zero compList2 (actEAt (Succ (Succ Zero)) Zero compList1 (EVar (Succ (Succ (Succ (Succ Zero))))))
compOutOfScope = Refl
