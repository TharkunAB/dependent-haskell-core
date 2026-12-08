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
    | SizeOrdVar (I.Ty (Local n))
    | SizeSubVar (I.Ty (Local n)) (I.Ty (Local n))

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
forgetEntry (SizeOrdVar p) = R.ESizeOrd (I.forgetTy p)
forgetEntry (SizeSubVar a b) = R.ESizeSub (I.forgetTy a) (I.forgetTy b)

-- | Project the telescope in the order used by lookup.
forgetContext :: forall {n :: Nat}. Context n -> List R.Entry
forgetContext Empty = []
forgetContext (Extend en g) = forgetEntry en : forgetContext g

-- | The projected telescope has exactly its index as length.
contextLength :: forall {n :: Nat}. foreach (g :: Context n) -> R.lenCtx (forgetContext g) :~: n
contextLength Empty = Refl
contextLength (Extend _ g) = case contextLength g of Refl -> Refl

-- | Shift the types in an entry at a finite cutoff.
weakenEntry :: forall {n :: Nat}. Fin (Succ n) -> Entry n -> Entry (Succ n)
weakenEntry c (TypeVar k) = TypeVar (O.shiftK c c k)
weakenEntry c (TermVar a) = TermVar (O.shiftTy c c a)
weakenEntry c (RetainedVar a) = RetainedVar (O.shiftTy c c a)
weakenEntry c (NominalVar a b) = NominalVar (O.shiftTy c c a) (O.shiftTy c c b)
weakenEntry c (RepresentationalVar a b) = RepresentationalVar (O.shiftTy c c a) (O.shiftTy c c b)
weakenEntry c (RelevantTypeVar a) = RelevantTypeVar (O.shiftTy c c a)
weakenEntry c (SizeOrdVar p) = SizeOrdVar (O.shiftTy c c p)
weakenEntry c (SizeSubVar a b) = SizeSubVar (O.shiftTy c c a) (O.shiftTy c c b)

-- | Entry weakening commutes with projection.
forgetWeakenEntry :: forall {n :: Nat}. foreach (c :: Fin (Succ n)) (en :: Entry n) -> forgetEntry (weakenEntry c en) :~: R.shiftEntry (finToNat c) (forgetEntry en)
forgetWeakenEntry c (TypeVar k) = case O.forgetShiftK c c Refl k of Refl -> Refl
forgetWeakenEntry c (TermVar a) = case O.forgetShiftTy c c Refl a of Refl -> Refl
forgetWeakenEntry c (RetainedVar a) = case O.forgetShiftTy c c Refl a of Refl -> Refl
forgetWeakenEntry c (NominalVar a b) = case O.forgetShiftTy c c Refl a of Refl -> case O.forgetShiftTy c c Refl b of Refl -> Refl
forgetWeakenEntry c (RepresentationalVar a b) = case O.forgetShiftTy c c Refl a of Refl -> case O.forgetShiftTy c c Refl b of Refl -> Refl
forgetWeakenEntry c (RelevantTypeVar a) = case O.forgetShiftTy c c Refl a of Refl -> Refl
forgetWeakenEntry c (SizeOrdVar p) = case O.forgetShiftTy c c Refl p of Refl -> Refl
forgetWeakenEntry c (SizeSubVar a b) = case O.forgetShiftTy c c Refl a of Refl -> case O.forgetShiftTy c c Refl b of Refl -> Refl

-- | Substitute through an entry at a finite cutoff.
substEntry :: forall {n :: Nat}. Fin (Succ n) -> O.Replacement (Local n) -> Entry (Succ n) -> Entry n
substEntry c v (TypeVar k) = TypeVar (O.substK c c v k)
substEntry c v (TermVar a) = TermVar (O.substTy c c v a)
substEntry c v (RetainedVar a) = RetainedVar (O.substTy c c v a)
substEntry c v (NominalVar a b) = NominalVar (O.substTy c c v a) (O.substTy c c v b)
substEntry c v (RepresentationalVar a b) = RepresentationalVar (O.substTy c c v a) (O.substTy c c v b)
substEntry c v (RelevantTypeVar a) = RelevantTypeVar (O.substTy c c v a)
substEntry c v (SizeOrdVar p) = SizeOrdVar (O.substTy c c v p)
substEntry c v (SizeSubVar a b) = SizeSubVar (O.substTy c c v a) (O.substTy c c v b)

-- | Entry substitution commutes with projection.
forgetSubstEntry :: forall {n :: Nat}. foreach (c :: Fin (Succ n)) (v :: O.Replacement (Local n)) (en :: Entry (Succ n)) -> forgetEntry (substEntry c v en) :~: R.substEntry (finToNat c) (O.forgetReplacement v) (forgetEntry en)
forgetSubstEntry c v (TypeVar k) = case O.forgetSubstK c c Refl v k of Refl -> Refl
forgetSubstEntry c v (TermVar a) = case O.forgetSubstTy c c Refl v a of Refl -> Refl
forgetSubstEntry c v (RetainedVar a) = case O.forgetSubstTy c c Refl v a of Refl -> Refl
forgetSubstEntry c v (NominalVar a b) = case O.forgetSubstTy c c Refl v a of Refl -> case O.forgetSubstTy c c Refl v b of Refl -> Refl
forgetSubstEntry c v (RepresentationalVar a b) = case O.forgetSubstTy c c Refl v a of Refl -> case O.forgetSubstTy c c Refl v b of Refl -> Refl
forgetSubstEntry c v (RelevantTypeVar a) = case O.forgetSubstTy c c Refl v a of Refl -> Refl
forgetSubstEntry c v (SizeOrdVar p) = case O.forgetSubstTy c c Refl v p of Refl -> Refl
forgetSubstEntry c v (SizeSubVar a b) = case O.forgetSubstTy c c Refl v a of Refl -> case O.forgetSubstTy c c Refl v b of Refl -> Refl

-- | The selected entry is in the scope of the whole context.
data Found (g :: Context n) (i :: Fin n) where
    Found :: Is (en :: Entry n) -> R.LookupEntry (forgetContext g) (finToNat i) (forgetEntry en) -> Found (g :: Context n) i

-- | A finite variable has an entry at every permitted position.
lookupEntry :: forall {n :: Nat}. foreach (g :: Context n) (i :: Fin n) -> Found g i
lookupEntry Empty i = absurdFin i
lookupEntry (Extend en _) FZ = case forgetWeakenEntry FZ en of Refl -> Found (Is (weakenEntry FZ en)) R.EHere
lookupEntry (Extend _ g) (FS i) = case lookupEntry g i of
    Found (Is en) p -> case forgetWeakenEntry FZ en of Refl -> Found (Is (weakenEntry FZ en)) (R.EThere p)

-- | The empty telescope has no variable.
absurdFin :: Fin Zero -> a
absurdFin i = case i of {}
