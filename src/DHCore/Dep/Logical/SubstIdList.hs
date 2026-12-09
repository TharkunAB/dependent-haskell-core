{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wno-unused-matches #-}

{- | The identity list of a context. The right sides spell out the closed type
'unitBody', because the type checker does not reduce a function whose right
side names a top-level constant. See Note [The identity typed list] in "DHCore.Dep.Logical.SubstId".
-}
module DHCore.Dep.Logical.SubstIdList (
    idK (..),
    idE (..),
    idSL (..),
    IdFixes (..),
) where

import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Logical.SubActionWk
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing (Entry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:))
import GHC.List (List)

-- | The argument of the identity replacement of an entry.
idK :: Entry -> RArg
idK (EType k) = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
idK (ETerm a) = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
idK (ERet a) = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
idK (ETypeR a) = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
idK (ECoer t1 t2) = RANom (CoVar Zero)
idK (ECoerR t1 t2) = RARep (RCoVar Zero)
idK (ESizeOrd p) = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
idK (ESizeSub a b) = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))

-- | The expression of the identity replacement of an entry.
idE :: Entry -> Expr
idE (EType k) = EVar Zero
idE (ETerm a) = EVar Zero
idE (ERet a) = EVar Zero
idE (ETypeR a) = EVar Zero
idE (ECoer t1 t2) = ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
idE (ECoerR t1 t2) = ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
idE (ESizeOrd p) = ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))
idE (ESizeSub a b) = ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))

-- | The identity list of a context. See Note [The identity typed list].
idSL :: List Entry -> SubList
idSL [] = SLNil
idSL (en : g) = SLCons (idK en) (idE en) (shiftSL (idSL g))

-- | The identity law on the entries of a context. An obligation, not a law.
type IdFixes :: List Entry -> Type
data IdFixes g where
    IFNil :: IdFixes []
    IFCons :: actEntryAt (lenEntries g) Zero (idSL g) en :~: en -> IdFixes g -> IdFixes (en : g)
