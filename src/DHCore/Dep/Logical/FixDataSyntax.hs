{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The ordinary case syntax used by first-order structural recursion.
module DHCore.Dep.Logical.FixDataSyntax (
    DataFixAlt (..),
    DeclHead (..),
    FieldChoice (..),
    FixAltsShape (..),
    UniformFields (..),
    ihContext (..),
    positionCount (..),
    BranchContext,
    BranchResult,
    DataPremises (..),
    applyDirectCalls (..),
    dataFixAlts (..),
    dataFix (..),
) where

import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsE (..), lamsLen (..), shiftLamBs (..), telCtx (..))
import DHCore.Dep.Sig (Con (..), Slot (..))
import DHCore.Dep.Syntax (Expr (..), TermMode, Ty (..), shiftE (..), shiftTyN (..), substE (..), termRepl (..))
import DHCore.Dep.Typing (Entry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import GHC.List (List)

{- Note [Structural case alternatives]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The branch premise has one induction hypothesis for each direct recursive
field. Those hypotheses are the first variables in the body, in field
order. Below them are the field binders, any arguments after the
scrutinee, the scrutinee itself, and the outer context. The fixed-point
binder is absent from the premise.

The reconstruction inserts the fixed-point binder immediately below the
scrutinee. It substitutes the call on each field for the corresponding
induction hypothesis. The alternatives use ordinary field lambdas.
-}

-- | The field binders, direct recursive field indices, and premise body.
data DataFixAlt = MkDataFixAlt (List LamB) (List Nat) Expr

{- | Replace the induction hypotheses from cutoff @c@. The fixed-point
binder has index @self@ and each field has its index after the hypotheses
are removed. See Note [Structural case alternatives].
-}
applyDirectCalls :: Nat -> Nat -> List Nat -> Expr -> Expr
applyDirectCalls c self [] e = shiftE (plus c self) e
applyDirectCalls c self (p : ps) e =
    substE
        c
        (termRepl (EApp (EVar (plus c self)) (EVar (plus c p))))
        (applyDirectCalls (Succ c) self ps e)

-- | Reconstruct the alternatives under @n@ trailing arguments.
dataFixAlts :: Nat -> List DataFixAlt -> List Expr
dataFixAlts _ [] = []
dataFixAlts n (MkDataFixAlt fields recs body : alts) =
    lamsE (shiftLamBs (Succ n) fields) (applyDirectCalls Zero (lamsLen (Succ n) fields) recs body)
        : dataFixAlts n alts

-- | Reconstruct the fixed point with an ordinary case on its first argument.
dataFix :: Ty -> Ty -> TermMode -> Ty -> List LamB -> Ty -> Ty -> List DataFixAlt -> Expr
dataFix a d tm mp bs q r alts =
    EFix a (ELam tm mp d (lamsE (shiftLamBs (Succ Zero) bs) (ECase q (EVar (lamsLen Zero bs)) r (dataFixAlts (lamsLen Zero bs) alts))))

-- | The declared type is an ordinary application headed by this datatype.
type DeclHead :: Nat -> Ty -> Type
data DeclHead d t where
    DeclHead :: DeclHead d (TCon d)
    DeclApp :: DeclHead d f -> DeclHead d (TApp f a)

-- | Select only ordinary fields whose declared type is headed by @d@.
type FieldChoice :: Nat -> List Slot -> List Bool -> Type
data FieldChoice d slots chosen where
    NoFields :: FieldChoice d [] []
    SkipField :: FieldChoice d slots chosen -> FieldChoice d (SField m t : slots) (False : chosen)
    TakeField ::
        DeclHead d t ->
        FieldChoice d slots chosen ->
        FieldChoice d (SField m t : slots) (True : chosen)

-- | Each chosen argument has the datatype weakened by its enclosing binders.
type UniformFields :: Ty -> Nat -> List LamB -> List Bool -> List Nat -> Type
data UniformFields a k bs mask ps where
    UniformEnd :: UniformFields a k [] [] []
    UniformSkip :: UniformFields a (Succ k) bs mask ps -> UniformFields a k (b : bs) (False : mask) ps
    UniformSelect ::
        UniformFields a (Succ k) bs mask ps ->
        UniformFields a k (MkLamB m mp (shiftTyN k a) : bs) (True : mask) (lamsLen Zero bs : ps)

-- | One ordinary alternative for every declared constructor.
type FixAltsShape :: Nat -> Ty -> Nat -> List Con -> List DataFixAlt -> Type
data FixAltsShape d a t cs alts where
    FixAltsEnd :: FixAltsShape d a t [] []
    FixAltsCons ::
        FieldChoice d slots mask ->
        UniformFields a (Succ t) bs mask ps ->
        FixAltsShape d a t cs alts ->
        FixAltsShape d a t (MkCon slots : cs) (MkDataFixAlt bs ps e : alts)

-- | The hypothesis binders have the weakened result type of a recursive call.
ihContext :: Nat -> Ty -> Nat -> List Entry -> List Entry
ihContext _ _ Zero g = g
ihContext n b (Succ h) g = ETerm (shiftTyN (plus h n) b) : ihContext n b h g

-- | The number of selected field positions.
positionCount :: List Nat -> Nat
positionCount [] = Zero
positionCount (_ : ps) = Succ (positionCount ps)

-- | The context of the branch before the fixed-point binder is inserted.
type BranchContext depth recursive g bs ps = ihContext (lamsLen depth bs) recursive (positionCount ps) (telCtx bs g)

-- | The body result under the scrutinee, fields, and recursive result binders.
type BranchResult depth result bs ps = shiftTyN (plus (positionCount ps) (lamsLen depth bs)) result

-- | One field telescope and one body premise for every alternative.
type DataPremises :: (List Entry -> List LamB -> Type) -> (List Entry -> Expr -> Ty -> Type) -> Nat -> Ty -> Ty -> List Entry -> List DataFixAlt -> Type
data DataPremises k h depth recursive result g alts where
    PremisesEnd :: DataPremises k h depth recursive result g []
    PremiseCons ::
        k g bs ->
        h (BranchContext depth recursive g bs ps) e (BranchResult depth result bs ps) ->
        DataPremises k h depth recursive result g as ->
        DataPremises k h depth recursive result g (MkDataFixAlt bs ps e : as)
