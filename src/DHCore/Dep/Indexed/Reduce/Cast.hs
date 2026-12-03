{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Constructor targets and value evidence for the finite step rules.
module DHCore.Dep.Indexed.Reduce.Cast (value, castValue, pushNominal, pushRepresentational) where

import Control.Monad.Chain.Dependent (bindDecMaybe)
import qualified DHCore.Dep.Ends as R
import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Ends (coTargetArgs, rcoTargetArgs)
import DHCore.Dep.Indexed.Reduce.Binder (Reduced (..))
import DHCore.Dep.Indexed.Reduce.Push
import DHCore.Dep.Indexed.Reduce.Value (castValue, value)
import DHCore.Dep.Sig (Is (..), Sig)
import qualified DHCore.Dep.Step as R
import DHCore.Dep.StrictFields (FieldsReady)
import qualified DHCore.Dep.Syntax as R
import DHCore.Type (decEqNat)
import Data.Decision (Dec (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Finite constructor cast targets]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In a local telescope the endpoint proof recovers the argument vector
from weakening at the scope boundary. A declaration has separate bounds
for coercions and terms. Check its vector against both bounds. The push traversals construct each
slot in its original scope and return its projection equation.
-}

-- | Move a nominal cast through a ready constructor.
pushNominal :: foreach (d :: Nat) (n :: Nat) (sig :: Sig) (tag :: Nat) (j :: Nat) (ts :: List (Ty (Bounds d n))) (ord :: List R.SlotTag) (xs :: List (Ty (Bounds d n))) (ks :: List (RArg (Bounds d n))) (es :: List (Expr (Bounds d n))) (co :: Co (Bounds d n)) (sp :: R.ConSpine) -> sp :~: R.conEndOf (R.coRight sig (forgetCo co)) -> FieldsReady R.ELit ord (forgetEs es) -> Maybe (Reduced sig (Bounds d n) (R.ECast (R.ECon tag j (forgetTys ts) ord (forgetTys xs) (forgetRArgs ks) (forgetEs es)) (forgetCo co)))
pushNominal d n sig tag j _ ord xs ks es co (R.IsConSpine target rawArgs) Refl ready =
    bindDecMaybe (decEqNat tag target) $ \Refl -> do
        ImageTys (Is ts) Refl <- case decEqNat d n of
            Yes Refl -> Just (coTargetArgs n sig co Refl)
            No _ -> elaborateTys d n rawArgs
        case castExistentials ord j co xs Zero xs ks es of
            ImageTys (Is xs') Refl -> case castEvidence ord j co xs Zero ks es ks es of
                ImageRArgs (Is ks') Refl -> case castFields ord j co xs Zero ks es ks es of
                    ImageEs (Is es') Refl -> Just (Reduced (ECon tag j ts ord xs' ks' es') (R.SPush ready Refl))
pushNominal _ _ _ tag j ts ord xs ks es co R.IsCastSpine Refl r = Just (Reduced (ECastR (ECon tag j ts ord xs ks es) (RCoSub co)) (R.SCastCon r Refl))
pushNominal _ _ _ _ _ _ _ _ _ _ _ R.NoConSpine _ _ = Nothing

-- | Move a representational cast through a ready constructor.
pushRepresentational :: foreach (d :: Nat) (n :: Nat) (sig :: Sig) (tag :: Nat) (j :: Nat) (ts :: List (Ty (Bounds d n))) (ord :: List R.SlotTag) (xs :: List (Ty (Bounds d n))) (ks :: List (RArg (Bounds d n))) (es :: List (Expr (Bounds d n))) (co :: RCo (Bounds d n)) (sp :: R.ConSpine) -> sp :~: R.conEndOf (R.rcoRight sig (forgetRCo co)) -> FieldsReady R.ELit ord (forgetEs es) -> Maybe (Reduced sig (Bounds d n) (R.ECastR (R.ECon tag j (forgetTys ts) ord (forgetTys xs) (forgetRArgs ks) (forgetEs es)) (forgetRCo co)))
pushRepresentational d n sig tag j _ ord xs ks es co (R.IsConSpine target rawArgs) Refl ready =
    bindDecMaybe (decEqNat tag target) $ \Refl -> do
        ImageTys (Is ts) Refl <- case decEqNat d n of
            Yes Refl -> Just (rcoTargetArgs n sig co Refl)
            No _ -> elaborateTys d n rawArgs
        case castExistentialsR ord j co xs Zero xs ks es of
            ImageTys (Is xs') Refl -> case castEvidenceR ord j co xs Zero ks es ks es of
                ImageRArgs (Is ks') Refl -> case castFieldsR ord j co xs Zero ks es ks es of
                    ImageEs (Is es') Refl -> Just (Reduced (ECon tag j ts ord xs' ks' es') (R.SPushRCon ready Refl))
pushRepresentational _ _ _ _ _ _ _ _ _ _ _ R.IsCastSpine _ _ = Nothing
pushRepresentational _ _ _ _ _ _ _ _ _ _ _ R.NoConSpine _ _ = Nothing
