{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Contexts whose entry annotations can mention only earlier binders.
module DHCore.Dep.Indexed.Context where

import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Operations as O
import DHCore.Dep.Sig (Is (..))
import qualified DHCore.Dep.Typing as R
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | In an expression context, coercions and terms share the local telescope.
type Local n = I.Bounds n n

-- | An annotation in the scope before its binder.
data Entry n
    = TypeVar (I.Kind (Local n))
    | TermVar (I.Ty (Local n))
    | RetainedVar (I.Ty (Local n))
    | NominalVar (I.Ty (Local n)) (I.Ty (Local n))
    | RepresentationalVar (I.Ty (Local n)) (I.Ty (Local n))
    | RelevantTypeVar (I.Ty (Local n))

-- | The newest entry extends the scope of its tail.
data Context n where
    Empty :: Context Zero
    Extend :: Entry n -> Context n -> Context (Succ n)

-- | Project one bounded entry to the typing judgment.
forgetEntry :: forall {n :: Nat}. Entry n -> R.Entry
forgetEntry (TypeVar k) = R.EType (I.forgetK k)
forgetEntry (TermVar a) = R.ETerm (I.forgetTy a)
forgetEntry (RetainedVar a) = R.ERet (I.forgetTy a)
forgetEntry (NominalVar a b) = R.ECoer (I.forgetTy a) (I.forgetTy b)
forgetEntry (RepresentationalVar a b) = R.ECoerR (I.forgetTy a) (I.forgetTy b)
forgetEntry (RelevantTypeVar a) = R.ETypeR (I.forgetTy a)

-- | Project the telescope in the order used by lookup.
forgetContext :: forall {n :: Nat}. Context n -> List R.Entry
forgetContext Empty = []
forgetContext (Extend en g) = forgetEntry en : forgetContext g

-- | The projected telescope has exactly its index as length.
contextLength :: forall {n :: Nat}. foreach (g :: Context n) -> R.lenCtx (forgetContext g) :~: n
contextLength Empty = Refl
contextLength (Extend _ g) = case contextLength g of Refl -> Refl

-- | Shift the types in an entry across its next binder.
weakenEntry :: forall {n :: Nat}. Entry n -> Entry (Succ n)
weakenEntry (TypeVar k) = TypeVar (O.shiftK FZ FZ k)
weakenEntry (TermVar a) = TermVar (O.shiftTy FZ FZ a)
weakenEntry (RetainedVar a) = RetainedVar (O.shiftTy FZ FZ a)
weakenEntry (NominalVar a b) = NominalVar (O.shiftTy FZ FZ a) (O.shiftTy FZ FZ b)
weakenEntry (RepresentationalVar a b) = RepresentationalVar (O.shiftTy FZ FZ a) (O.shiftTy FZ FZ b)
weakenEntry (RelevantTypeVar a) = RelevantTypeVar (O.shiftTy FZ FZ a)

-- | Entry weakening commutes with projection.
forgetWeakenEntry :: forall {n :: Nat}. foreach (en :: Entry n) -> forgetEntry (weakenEntry en) :~: R.shiftEntry Zero (forgetEntry en)
forgetWeakenEntry (TypeVar k) = case O.forgetShiftK FZ FZ Refl k of Refl -> Refl
forgetWeakenEntry (TermVar a) = case O.forgetShiftTy FZ FZ Refl a of Refl -> Refl
forgetWeakenEntry (RetainedVar a) = case O.forgetShiftTy FZ FZ Refl a of Refl -> Refl
forgetWeakenEntry (NominalVar a b) = case O.forgetShiftTy FZ FZ Refl a of Refl -> case O.forgetShiftTy FZ FZ Refl b of Refl -> Refl
forgetWeakenEntry (RepresentationalVar a b) = case O.forgetShiftTy FZ FZ Refl a of Refl -> case O.forgetShiftTy FZ FZ Refl b of Refl -> Refl
forgetWeakenEntry (RelevantTypeVar a) = case O.forgetShiftTy FZ FZ Refl a of Refl -> Refl

-- | The selected entry is in the scope of the whole context.
data Found (g :: Context n) (i :: Fin n) where
    Found :: Is (en :: Entry n) -> R.LookupEntry (forgetContext g) (finToNat i) (forgetEntry en) -> Found (g :: Context n) i

-- | A finite variable has an entry at every permitted position.
lookupEntry :: forall {n :: Nat}. foreach (g :: Context n) (i :: Fin n) -> Found g i
lookupEntry Empty i = absurdFin i
lookupEntry (Extend en _) FZ = case forgetWeakenEntry en of Refl -> Found (Is (weakenEntry en)) R.EHere
lookupEntry (Extend _ g) (FS i) = case lookupEntry g i of
    Found (Is en) p -> case forgetWeakenEntry en of Refl -> Found (Is (weakenEntry en)) (R.EThere p)

-- | The empty telescope has no variable.
absurdFin :: Fin Zero -> a
absurdFin i = case i of {}
