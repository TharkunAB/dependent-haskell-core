{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Reduction of a structural branch with its recursive premises.
module DHCore.Dep.Logical.FixDataBranch (
    FieldIHs (..),
    StructuralBranch (..),
    ActiveCase,
    structuralBranch,
) where

import DHCore.Dep.Logical.FixDataAct (BoundFields (..), boundTerms (..), recursiveArgs (..))
import DHCore.Dep.Logical.FixDataFields (CodeChoice (..), FieldTypes (..), UniformFields (..), selectFieldTypes, shiftUniformFields, typeFields)
import DHCore.Dep.Logical.FixDataForce (CastIH (..), FieldCasts (..))
import DHCore.Dep.Logical.FixDataInduction (DirectIH (..))
import DHCore.Dep.Logical.FixDataSteps (LamArgs (..), bindArg (..), bindArgs (..), bindArgsCons, bindArgsNil, ordinaryTags (..), selectFixBranch, selectStructuralHead, shiftLamArgs, simpleDataCase)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), applyDirectCalls (..), dataFixAlts (..))
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB, lamsE (..), lamsLen (..), shiftLamBs (..))
import DHCore.Dep.Logical.NbE (SubList (..))
import DHCore.Dep.Logical.Open.Steps (preserveNcs, wrapCS (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEsAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtCase, actEAtVarZero)
import DHCore.Dep.Sig (Is (..), Lookup (..), Sig)
import DHCore.Dep.StrictFields (FieldsReady)
import DHCore.Dep.Syntax (Expr (..), Ty, applyArgs (..))
import DHCore.Dep.Typing (Entry, HasType, NonCastSteps, StepsTo, WfSig)
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The recursive results in their field order.
type FieldIHs :: (Expr -> Type) -> List Bool -> List Expr -> List Expr -> Type
data FieldIHs p mask fs recs where
    FieldsEnd :: FieldIHs p [] [] []
    FieldsSkip :: FieldIHs p mask fs recs -> FieldIHs p (False : mask) (f : fs) recs
    FieldsUse :: p f -> FieldIHs p mask fs recs -> FieldIHs p (True : mask) (f : fs) (f : recs)

data SomeFieldIHs p mask fs where
    SomeFieldIHs :: foreach (recs :: List Expr) -> FieldIHs p mask fs recs -> SomeFieldIHs p mask fs

-- | Apply each original field hypothesis with the cast pushed into that field.
collectFieldIH ::
    foreach (es :: List Expr) ->
    CodeChoice codes mask ->
    FieldCasts es fs ->
    FieldTypes sig g a mask fs ->
    All2 (DirectIH (CastIH sig g a p)) codes es ->
    SomeFieldIHs p mask fs
collectFieldIH [] NoCodes FCNil FieldTypeEnd ANil2 = SomeFieldIHs [] FieldsEnd
collectFieldIH (_ : es) (SkipCode choice) (FCCons _ cs) (FieldTypeSkip ts) (ACons2 _ is) =
    case collectFieldIH es choice cs ts is of
        SomeFieldIHs rs ps -> SomeFieldIHs rs (FieldsSkip ps)
collectFieldIH (e : es) (TakeCode choice) (FCCons (Is cast) cs) (FieldTypeSelect t ts) (ACons2 ih is) =
    case ih of
        AtOther impossible -> case impossible of {}
        AtSelf (CastIH h) ->
            case collectFieldIH es choice cs ts is of
                SomeFieldIHs rs ps -> SomeFieldIHs (wrapCS cast e : rs) (FieldsUse (h (Is e) (Is cast) t) ps)

-- | Binding fields moves the previous entries below the new entries.
lookupUnderFields ::
    foreach (sl :: SubList) (bs :: List LamB) (es :: List Expr) (p :: Nat) ->
    LamArgs bs es ->
    Lookup (boundTerms sl) p e ->
    Lookup (boundTerms (bindArgs es sl)) (lamsLen p bs) e
lookupUnderFields sl [] [] _ NoArgs at = case bindArgsNil sl of Refl -> at
lookupUnderFields sl (_ : bs) (e : es) p (OneArg rest) at =
    case bindArgsCons e es sl of
        Refl ->
            lookupUnderFields
                (bindArg e sl)
                bs
                es
                (Succ p)
                rest
                (LThere at)

-- | These fields are bound at the indices named by the branch.
boundSelection ::
    foreach (sl :: SubList) (bs :: List LamB) (es :: List Expr) ->
    LamArgs bs es ->
    UniformFields a k bs mask ps ->
    FieldIHs p mask es recs ->
    BoundFields (bindArgs es sl) ps recs
boundSelection _ [] [] NoArgs UniformEnd FieldsEnd = NoBoundFields
boundSelection sl (_ : bs) (e : es) (OneArg args) (UniformSkip fs) (FieldsSkip ihs) =
    case bindArgsCons e es sl of
        Refl -> boundSelection (bindArg e sl) bs es args fs ihs
boundSelection sl (_ : bs) (e : es) (OneArg args) (UniformSelect fs) (FieldsUse _ ihs) =
    case bindArgsCons e es sl of
        Refl ->
            BoundField
                (lookupUnderFields (bindArg e sl) bs es Zero args LHere)
                (boundSelection (bindArg e sl) bs es args fs ihs)

-- | The arguments and the fixed point to substitute into the active case.
type CaseArgs w f = bindArg w (bindArg f SLNil)

-- | The active branch syntax with the fixed point and scrutinee bound.
type ActiveCase w f q r alts = actEAt Zero Zero (CaseArgs w f) (ECase q (EVar Zero) r (dataFixAlts Zero alts))

-- | The recursive inputs and the steps to the branch's premise.
type StructuralBranch :: Sig -> List Entry -> (Expr -> Type) -> List Bool -> List Expr -> Expr -> Expr -> Expr -> Expr -> Type
data StructuralBranch sig g p mask fs e w f eCase where
    StructuralBranch ::
        foreach (recs :: List Expr) ->
        FieldIHs p mask fs recs ->
        NonCastSteps sig g eCase (actEAt Zero Zero (recursiveArgs recs f (appSL (bindArgs fs (bindArg w SLNil)) SLNil)) e) ->
        StructuralBranch sig g p mask fs e w f eCase

-- | The case reduces to the premise with all its recursive calls justified.
structuralBranch ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (a :: Ty) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) (bs :: List LamB) (ps :: List Nat) (e :: Expr) ->
    foreach (w :: Expr) (f :: Expr) (es :: List Expr) (fs :: List Expr) ->
    Lookup alts j (MkDataFixAlt bs ps e) ->
    CodeChoice codes mask ->
    UniformFields a (Succ Zero) bs mask ps ->
    LamArgs bs fs ->
    FieldCasts es fs ->
    All2 (DirectIH (CastIH sig g a p)) codes es ->
    StepsTo sig g w (ECon d j ts (ordinaryTags fs) [] [] fs) ->
    FieldsReady ELit (ordinaryTags fs) fs ->
    HasType sig g (ActiveCase w f q r alts) t ->
    StructuralBranch sig g p mask fs e w f (ActiveCase w f q r alts)
structuralBranch sig g ws a q r alts bs ps e w f es fs at codes uniform args cast ih st ready dcase =
    let sl = bindArg w (bindArg f SLNil)
        altsE = dataFixAlts Zero alts
        bs' = shiftLamBs (Succ Zero) bs
        body = applyDirectCalls Zero (lamsLen (Succ Zero) bs) ps e
        chosen = actEAt Zero Zero sl (lamsE bs' body)
     in case actEAtCase Zero Zero sl q (EVar Zero) r altsE of
            Refl -> case actEAtVarZero Zero Zero (bindArg f SLNil) of
                Refl ->
                    let dapp =
                            preserveNcs
                                sig
                                g
                                ws
                                (ECase (actTyAt Zero Zero sl q) w (actTyAt Zero Zero sl r) (actEsAt Zero Zero sl altsE))
                                (applyArgs chosen fs)
                                dcase
                                (selectStructuralHead chosen fs st ready (selectFixBranch sl alts at))
                        args' = shiftLamArgs (Succ Zero) bs args
                        uf = shiftUniformFields a (Succ Zero) bs uniform
                        typed = typeFields sig g ws Zero sl bs' body fs args' dapp
                        fields = selectFieldTypes Zero a sl SLNil bs' fs args' uf typed
                     in case collectFieldIH es codes cast fields ih of
                            SomeFieldIHs recs rr -> StructuralBranch recs rr (simpleDataCase q r alts bs ps e w f fs recs at args (boundSelection (bindArg w SLNil) bs fs args uniform rr) st ready)
