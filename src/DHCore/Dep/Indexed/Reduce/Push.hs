{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Push casts into finite constructor arguments at their declared roles.
module DHCore.Dep.Indexed.Reduce.Push (castExistentials, castEvidence, castFields, castExistentialsR, castEvidenceR, castFieldsR) where

import qualified DHCore.Dep.Ends as R
import DHCore.Dep.Indexed
import DHCore.Dep.Indexed.Reflect (forgetUnreflect, unreflect (..))
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Syntax (SlotTag (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Transport an equation slot at its required role.
evidenceNom :: forall {d :: Nat} {n :: Nat}. foreach (j :: Nat) (co :: Co (Bounds d n)) (xs :: List (Ty (Bounds d n))) (k :: Nat) (kos0 :: List (RArg (Bounds d n))) (es0 :: List (Expr (Bounds d n))) (c :: RArg (Bounds d n)) -> ImageRArg (Bounds d n) (R.pushEvidenceNom j (forgetCo co) (forgetTys xs) k (forgetRArgs kos0) (forgetEs es0) (forgetRArg c))
evidenceNom j co xs k kos0 es0 (RANom c) = ImageRArg (Is (RANom (CoTrans (CoSym (CoField j k xs kos0 es0 co)) (CoTrans c (CoField j (Succ k) xs kos0 es0 co))))) Refl
evidenceNom j co xs k kos0 es0 (RARep c) = ImageRArg (Is (RARep (RCoTrans (RCoSym (RCoSub (CoField j k xs kos0 es0 co))) (RCoTrans c (RCoSub (CoField j (Succ k) xs kos0 es0 co)))))) Refl
evidenceNom _ _ _ _ _ _ (RAPhant t u) = ImageRArg (Is (RAPhant t u)) Refl

-- | Build the existential arguments of a constructor after a nominal cast.
castExistentials :: forall {d :: Nat} {n :: Nat}. foreach (ord :: List SlotTag) (j :: Nat) (co :: Co (Bounds d n)) (xs :: List (Ty (Bounds d n))) (k :: Nat) (xs0 :: List (Ty (Bounds d n))) (kos0 :: List (RArg (Bounds d n))) (es0 :: List (Expr (Bounds d n))) -> ImageTys (Bounds d n) (R.pushXsOrd ord j (forgetCo co) (forgetTys xs) k (forgetTys xs0) (forgetRArgs kos0) (forgetEs es0))
castExistentials tags j co xs k xs0 kos0 es0 = case tags of
    [] -> ImageTys (Is []) Refl
    tag : ord -> case tag of
        TagTy -> case xs of
            x : xs -> case castExistentials ord j co xs k xs0 kos0 es0 of
                ImageTys (Is rest) Refl -> ImageTys (Is ((x) : rest)) Refl
            [] -> castExistentials ord j co [] k xs0 kos0 es0
        TagTyK -> case xs of
            x : xs -> case forgetUnreflect x of
                Refl -> case castExistentials ord j co xs (Succ k) xs0 kos0 es0 of
                    ImageTys (Is rest) Refl -> ImageTys (Is ((TTm (ECast (unreflect x) (CoField j k xs0 kos0 es0 co))) : rest)) Refl
            [] -> castExistentials ord j co [] (Succ k) xs0 kos0 es0
        TagTyArr -> case xs of
            x : xs -> case castExistentials ord j co xs (Succ k) xs0 kos0 es0 of
                ImageTys (Is rest) Refl -> ImageTys (Is ((TCast x (RCoSym (RCoSub (CoField j k xs0 kos0 es0 co)))) : rest)) Refl
            [] -> castExistentials ord j co [] (Succ k) xs0 kos0 es0
        TagCo -> castExistentials ord j co xs (Succ (Succ k)) xs0 kos0 es0
        TagTm -> castExistentials ord j co xs (Succ k) xs0 kos0 es0
        TagPrim -> castExistentials ord j co xs (Succ k) xs0 kos0 es0
        TagRet -> castExistentials ord j co xs (Succ k) xs0 kos0 es0

-- | Build the equation arguments of a constructor after a nominal cast.
castEvidence :: forall {d :: Nat} {n :: Nat}. foreach (ord :: List SlotTag) (j :: Nat) (co :: Co (Bounds d n)) (xs :: List (Ty (Bounds d n))) (k :: Nat) (kos :: List (RArg (Bounds d n))) (es :: List (Expr (Bounds d n))) (kos0 :: List (RArg (Bounds d n))) (es0 :: List (Expr (Bounds d n))) -> ImageRArgs (Bounds d n) (R.pushKosOrd ord j (forgetCo co) (forgetTys xs) k (forgetRArgs kos) (forgetEs es) (forgetRArgs kos0) (forgetEs es0))
castEvidence tags j co xs k kos es kos0 es0 = case tags of
    [] -> ImageRArgs (Is []) Refl
    tag : ord -> case tag of
        TagTy -> castEvidence ord j co xs k kos es kos0 es0
        TagTyK -> castEvidence ord j co xs (Succ k) kos es kos0 es0
        TagTyArr -> castEvidence ord j co xs (Succ k) kos es kos0 es0
        TagCo -> case kos of
            c : kos -> case evidenceNom j co xs k kos0 es0 c of
                ImageRArg (Is arg) Refl -> case castEvidence ord j co xs (Succ (Succ k)) kos es kos0 es0 of
                    ImageRArgs (Is rest) Refl -> ImageRArgs (Is (arg : rest)) Refl
            [] -> castEvidence ord j co xs (Succ (Succ k)) [] es kos0 es0
        TagTm -> case es of
            _ : es -> castEvidence ord j co xs (Succ k) kos es kos0 es0
            [] -> castEvidence ord j co xs (Succ k) kos [] kos0 es0
        TagPrim -> case es of
            _ : es -> castEvidence ord j co xs (Succ k) kos es kos0 es0
            [] -> castEvidence ord j co xs (Succ k) kos [] kos0 es0
        TagRet -> case es of
            _ : es -> castEvidence ord j co xs (Succ k) kos es kos0 es0
            [] -> castEvidence ord j co xs (Succ k) kos [] kos0 es0

-- | Build the term fields of a constructor after a nominal cast.
castFields :: forall {d :: Nat} {n :: Nat}. foreach (ord :: List SlotTag) (j :: Nat) (co :: Co (Bounds d n)) (xs :: List (Ty (Bounds d n))) (k :: Nat) (kos :: List (RArg (Bounds d n))) (es :: List (Expr (Bounds d n))) (kos0 :: List (RArg (Bounds d n))) (es0 :: List (Expr (Bounds d n))) -> ImageEs (Bounds d n) (R.pushEsOrd ord j (forgetCo co) (forgetTys xs) k (forgetRArgs kos) (forgetEs es) (forgetRArgs kos0) (forgetEs es0))
castFields tags j co xs k kos es kos0 es0 = case tags of
    [] -> ImageEs (Is []) Refl
    tag : ord -> case tag of
        TagTy -> castFields ord j co xs k kos es kos0 es0
        TagTyK -> castFields ord j co xs (Succ k) kos es kos0 es0
        TagTyArr -> castFields ord j co xs (Succ k) kos es kos0 es0
        TagCo -> case kos of
            _ : kos -> castFields ord j co xs (Succ (Succ k)) kos es kos0 es0
            [] -> castFields ord j co xs (Succ (Succ k)) [] es kos0 es0
        TagTm -> case es of
            e : es -> case castFields ord j co xs (Succ k) kos es kos0 es0 of
                ImageEs (Is rest) Refl -> ImageEs (Is ((ECast e (CoField j k xs kos0 es0 co)) : rest)) Refl
            [] -> castFields ord j co xs (Succ k) kos [] kos0 es0
        TagPrim -> case es of
            e : es -> case castFields ord j co xs (Succ k) kos es kos0 es0 of
                ImageEs (Is rest) Refl -> ImageEs (Is ((e) : rest)) Refl
            [] -> castFields ord j co xs (Succ k) kos [] kos0 es0
        TagRet -> case es of
            e : es -> case castFields ord j co xs (Succ k) kos es kos0 es0 of
                ImageEs (Is rest) Refl -> ImageEs (Is ((ECast e (CoField j k xs kos0 es0 co)) : rest)) Refl
            [] -> castFields ord j co xs (Succ k) kos [] kos0 es0

-- | Transport an equation slot at its required role.
evidenceRep :: forall {d :: Nat} {n :: Nat}. foreach (j :: Nat) (rco :: RCo (Bounds d n)) (xs :: List (Ty (Bounds d n))) (k :: Nat) (kos0 :: List (RArg (Bounds d n))) (es0 :: List (Expr (Bounds d n))) (c :: RArg (Bounds d n)) -> ImageRArg (Bounds d n) (R.pushEvidenceRep j (forgetRCo rco) (forgetTys xs) k (forgetRArgs kos0) (forgetEs es0) (forgetRArg c))
evidenceRep j rco xs k kos0 es0 (RANom c) = ImageRArg (Is (RANom (CoTrans (CoSym (CoFieldR j k xs kos0 es0 rco)) (CoTrans c (CoFieldR j (Succ k) xs kos0 es0 rco))))) Refl
evidenceRep j rco xs k kos0 es0 (RARep c) = ImageRArg (Is (RARep (RCoTrans (RCoSym (RCoField j k xs kos0 es0 rco)) (RCoTrans c (RCoField j (Succ k) xs kos0 es0 rco))))) Refl
evidenceRep _ _ _ _ _ _ (RAPhant t u) = ImageRArg (Is (RAPhant t u)) Refl

-- | Build the existential arguments of a constructor after a representational cast.
castExistentialsR :: forall {d :: Nat} {n :: Nat}. foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo (Bounds d n)) (xs :: List (Ty (Bounds d n))) (k :: Nat) (xs0 :: List (Ty (Bounds d n))) (kos0 :: List (RArg (Bounds d n))) (es0 :: List (Expr (Bounds d n))) -> ImageTys (Bounds d n) (R.pushXsOrdR ord j (forgetRCo rco) (forgetTys xs) k (forgetTys xs0) (forgetRArgs kos0) (forgetEs es0))
castExistentialsR tags j rco xs k xs0 kos0 es0 = case tags of
    [] -> ImageTys (Is []) Refl
    tag : ord -> case tag of
        TagTy -> case xs of
            x : xs -> case castExistentialsR ord j rco xs k xs0 kos0 es0 of
                ImageTys (Is rest) Refl -> ImageTys (Is ((x) : rest)) Refl
            [] -> castExistentialsR ord j rco [] k xs0 kos0 es0
        TagTyK -> case xs of
            x : xs -> case forgetUnreflect x of
                Refl -> case castExistentialsR ord j rco xs (Succ k) xs0 kos0 es0 of
                    ImageTys (Is rest) Refl -> ImageTys (Is ((TTm (ECast (unreflect x) (CoFieldR j k xs0 kos0 es0 rco))) : rest)) Refl
            [] -> castExistentialsR ord j rco [] (Succ k) xs0 kos0 es0
        TagTyArr -> case xs of
            x : xs -> case castExistentialsR ord j rco xs (Succ k) xs0 kos0 es0 of
                ImageTys (Is rest) Refl -> ImageTys (Is ((TCast x (RCoSym (RCoSub (CoFieldR j k xs0 kos0 es0 rco)))) : rest)) Refl
            [] -> castExistentialsR ord j rco [] (Succ k) xs0 kos0 es0
        TagCo -> castExistentialsR ord j rco xs (Succ (Succ k)) xs0 kos0 es0
        TagTm -> castExistentialsR ord j rco xs (Succ k) xs0 kos0 es0
        TagPrim -> castExistentialsR ord j rco xs (Succ k) xs0 kos0 es0
        TagRet -> castExistentialsR ord j rco xs (Succ k) xs0 kos0 es0

-- | Build the equation arguments of a constructor after a representational cast.
castEvidenceR :: forall {d :: Nat} {n :: Nat}. foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo (Bounds d n)) (xs :: List (Ty (Bounds d n))) (k :: Nat) (kos :: List (RArg (Bounds d n))) (es :: List (Expr (Bounds d n))) (kos0 :: List (RArg (Bounds d n))) (es0 :: List (Expr (Bounds d n))) -> ImageRArgs (Bounds d n) (R.pushKosOrdR ord j (forgetRCo rco) (forgetTys xs) k (forgetRArgs kos) (forgetEs es) (forgetRArgs kos0) (forgetEs es0))
castEvidenceR tags j rco xs k kos es kos0 es0 = case tags of
    [] -> ImageRArgs (Is []) Refl
    tag : ord -> case tag of
        TagTy -> castEvidenceR ord j rco xs k kos es kos0 es0
        TagTyK -> castEvidenceR ord j rco xs (Succ k) kos es kos0 es0
        TagTyArr -> castEvidenceR ord j rco xs (Succ k) kos es kos0 es0
        TagCo -> case kos of
            c : kos -> case evidenceRep j rco xs k kos0 es0 c of
                ImageRArg (Is arg) Refl -> case castEvidenceR ord j rco xs (Succ (Succ k)) kos es kos0 es0 of
                    ImageRArgs (Is rest) Refl -> ImageRArgs (Is (arg : rest)) Refl
            [] -> castEvidenceR ord j rco xs (Succ (Succ k)) [] es kos0 es0
        TagTm -> case es of
            _ : es -> castEvidenceR ord j rco xs (Succ k) kos es kos0 es0
            [] -> castEvidenceR ord j rco xs (Succ k) kos [] kos0 es0
        TagPrim -> case es of
            _ : es -> castEvidenceR ord j rco xs (Succ k) kos es kos0 es0
            [] -> castEvidenceR ord j rco xs (Succ k) kos [] kos0 es0
        TagRet -> case es of
            _ : es -> castEvidenceR ord j rco xs (Succ k) kos es kos0 es0
            [] -> castEvidenceR ord j rco xs (Succ k) kos [] kos0 es0

-- | Build the term fields of a constructor after a representational cast.
castFieldsR :: forall {d :: Nat} {n :: Nat}. foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo (Bounds d n)) (xs :: List (Ty (Bounds d n))) (k :: Nat) (kos :: List (RArg (Bounds d n))) (es :: List (Expr (Bounds d n))) (kos0 :: List (RArg (Bounds d n))) (es0 :: List (Expr (Bounds d n))) -> ImageEs (Bounds d n) (R.pushEsOrdR ord j (forgetRCo rco) (forgetTys xs) k (forgetRArgs kos) (forgetEs es) (forgetRArgs kos0) (forgetEs es0))
castFieldsR tags j rco xs k kos es kos0 es0 = case tags of
    [] -> ImageEs (Is []) Refl
    tag : ord -> case tag of
        TagTy -> castFieldsR ord j rco xs k kos es kos0 es0
        TagTyK -> castFieldsR ord j rco xs (Succ k) kos es kos0 es0
        TagTyArr -> castFieldsR ord j rco xs (Succ k) kos es kos0 es0
        TagCo -> case kos of
            _ : kos -> castFieldsR ord j rco xs (Succ (Succ k)) kos es kos0 es0
            [] -> castFieldsR ord j rco xs (Succ (Succ k)) [] es kos0 es0
        TagTm -> case es of
            e : es -> case castFieldsR ord j rco xs (Succ k) kos es kos0 es0 of
                ImageEs (Is rest) Refl -> ImageEs (Is ((ECastR e (RCoField j k xs kos0 es0 rco)) : rest)) Refl
            [] -> castFieldsR ord j rco xs (Succ k) kos [] kos0 es0
        TagPrim -> case es of
            e : es -> case castFieldsR ord j rco xs (Succ k) kos es kos0 es0 of
                ImageEs (Is rest) Refl -> ImageEs (Is ((e) : rest)) Refl
            [] -> castFieldsR ord j rco xs (Succ k) kos [] kos0 es0
        TagRet -> case es of
            e : es -> case castFieldsR ord j rco xs (Succ k) kos es kos0 es0 of
                ImageEs (Is rest) Refl -> ImageEs (Is ((ECastR e (RCoField j k xs kos0 es0 rco)) : rest)) Refl
            [] -> castFieldsR ord j rco xs (Succ k) kos [] kos0 es0
