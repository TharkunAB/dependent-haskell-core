{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The structural shape under substitutions below the branch binders.
module DHCore.Dep.Logical.FixDataShape (
    actFixAltsShape,
    actFixAltsShapeAt,
    actShiftedTy,
    fixAltScope,
    cutoffArgLen,
) where

import DHCore.Arith (LE (LEZero), plusSucc)
import DHCore.Dep.Logical.FixDataAct (FieldsThrough (..), FixAltScope (..), actStructuralAlts (..), hypothesisCutoff (..))
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), FixAltsShape (..), UniformFields (..), positionCount (..))
import DHCore.Dep.Logical.FixNat (lamsLenMono)
import DHCore.Dep.Logical.FixNatAct (actLamBs (..), lamsLenAct)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsLen (..))
import DHCore.Dep.Logical.NbE (SubList, plusZeroR')
import DHCore.Dep.Logical.SubAction (actTyAt (..), actTyShift)
import DHCore.Dep.Syntax (Ty, shiftTyN (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Closing the outer context commutes with weakening a field annotation.
actShiftedTy ::
    foreach (n :: Nat) (c :: Nat) (k :: Nat) (sl :: SubList) (a :: Ty) ->
    actTyAt n (plus k c) sl (shiftTyN k a) :~: shiftTyN k (actTyAt n c sl a)
actShiftedTy _ _ Zero _ _ = Refl
actShiftedTy n c (Succ k) sl a =
    case actTyShift Zero (plus k c) n LEZero sl (shiftTyN k a) of
        Refl -> case actShiftedTy n c k sl a of Refl -> Refl

-- | The selected fields still have the instantiated scrutinee type.
actUniformFieldsAt ::
    foreach (n :: Nat) (c :: Nat) (k :: Nat) (sl :: SubList) (a :: Ty) (bs :: List LamB) ->
    UniformFields a k bs mask ps ->
    UniformFields (actTyAt n c sl a) k (actLamBs n (plus k c) sl bs) mask ps
actUniformFieldsAt _ _ _ _ _ [] UniformEnd = UniformEnd
actUniformFieldsAt n c k sl a (MkLamB _ _ _ : bs) (UniformSkip fs) =
    UniformSkip (actUniformFieldsAt n c (Succ k) sl a bs fs)
actUniformFieldsAt n c k sl a (MkLamB _ _ _ : bs) (UniformSelect fs) =
    case actShiftedTy n c k sl a of
        Refl -> case lamsLenAct Zero n (plus (Succ k) c) sl bs of
            Refl -> UniformSelect (actUniformFieldsAt n c (Succ k) sl a bs fs)

-- | Instantiate a structural match under a prefix of binders.
actFixAltsShapeAt ::
    foreach (n :: Nat) (c :: Nat) (t :: Nat) (sl :: SubList) (a :: Ty) (alts :: List DataFixAlt) ->
    FixAltsShape d a t cs alts ->
    FixAltsShape d (actTyAt n c sl a) t cs (actStructuralAlts n (plus (Succ t) c) sl alts)
actFixAltsShapeAt _ _ _ _ _ [] FixAltsEnd = FixAltsEnd
actFixAltsShapeAt n c t sl a (MkDataFixAlt bs _ _ : as) (FixAltsCons fs us rest) =
    FixAltsCons fs (actUniformFieldsAt n c (Succ t) sl a bs us) (actFixAltsShapeAt n c t sl a as rest)

-- | Instantiate the structural match at the ambient context.
actFixAltsShape ::
    foreach (n :: Nat) (t :: Nat) (sl :: SubList) (a :: Ty) (alts :: List DataFixAlt) ->
    FixAltsShape d a t cs alts ->
    FixAltsShape d (actTyAt n Zero sl a) t cs (actStructuralAlts n (Succ t) sl alts)
actFixAltsShape n t sl a alts shape = case plusZeroR' (Succ t) of
    Refl -> actFixAltsShapeAt n Zero t sl a alts shape

-- | The selected positions are below the surrounding branch depth.
fieldsInScope ::
    foreach (k :: Nat) (bs :: List LamB) ->
    UniformFields a k bs mask ps ->
    FieldsThrough (lamsLen k bs) ps
fieldsInScope _ [] UniformEnd = NoFieldsThrough
fieldsInScope k (_ : bs) (UniformSkip fs) = fieldsInScope (Succ k) bs fs
fieldsInScope k (_ : bs) (UniformSelect fs) =
    OneFieldThrough (lamsLenMono Zero (Succ k) bs LEZero) (fieldsInScope (Succ k) bs fs)

-- | Every recursive call in the match has an in-scope argument.
fixAltScope ::
    foreach (t :: Nat) (alts :: List DataFixAlt) ->
    FixAltsShape d a t cs alts ->
    FixAltScope t alts
fixAltScope _ [] FixAltsEnd = ScopeNil
fixAltScope t (MkDataFixAlt bs _ _ : as) (FixAltsCons _ us rest) =
    ScopeCons (fieldsInScope (Succ t) bs us) (fixAltScope t as rest)

-- | The branch action cutoff includes all hypothesis binders.
cutoffArgLen ::
    foreach (c :: Nat) (k :: Nat) (ps :: List Nat) ->
    hypothesisCutoff c k ps :~: plus c (plus (positionCount ps) k)
cutoffArgLen c k [] = Refl
cutoffArgLen c k (_ : ps) =
    case cutoffArgLen (Succ c) k ps of
        Refl -> case plusSucc c (plus (positionCount ps) k) of Refl -> Refl
