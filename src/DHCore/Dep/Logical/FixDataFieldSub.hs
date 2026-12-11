{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Extend the semantic substitution by the selected constructor's fields.
module DHCore.Dep.Logical.FixDataFieldSub (FieldKinds (..), closeDataFields, openDataFields) where

import DHCore.Arith (plusSucc, plusZero)
import DHCore.Dep.AppendixC.Determinacy (tyUnique)
import DHCore.Dep.Logical.FixDataFieldSem (ClosedRelation (..), FieldAt (..), OpenRelation (..), SlotValues (..))
import DHCore.Dep.Logical.FixDataFields (FieldTyping (..))
import DHCore.Dep.Logical.FixDataSteps (bindArg (..), bindArgs (..), bindArgsCons)
import DHCore.Dep.Logical.FixNat (appSL (..))
import DHCore.Dep.Logical.FixNatAct (actLamBs (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), shiftLamBs (..), telCtx (..))
import DHCore.Dep.Logical.NbE (CloseSub (..), LogicalTypeHit (..), Red1 (..), SemHit (..), SubList (..), closeEntryAtTerm, closeLogicalRuntime, lenEntries (..))
import DHCore.Dep.Logical.Open.FixNatN (dropTyF)
import DHCore.Dep.Logical.Open.FundBase (logicalRuntimeSubstList)
import qualified DHCore.Dep.Logical.Open.Relation as O
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk)
import DHCore.Dep.Logical.SubAction (actTyAt (..), closeTAtEq, lenSL (..))
import DHCore.Dep.Logical.Typing (FieldKinds (..), Level (L0), LogicalRuntimeType)
import DHCore.Dep.Sig (Is (..), RoleTable, Sig)
import DHCore.Dep.Subst (Hit (HitTerm))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Appending ambient replacements acts below the preceding branch entries.
actTyAtAppend ::
    foreach (n :: Nat) (c :: Nat) (pre :: SubList) (rest :: SubList) (a :: Ty) ->
    actTyAt n c (appSL pre rest) a :~: actTyAt Zero c pre (actTyAt n (plus c (lenSL pre)) rest a)
actTyAtAppend _ c SLNil _ _ = case plusZero c of Refl -> Refl
actTyAtAppend n c (SLCons _ _ pre) rest a =
    case actTyAtAppend n (Succ c) pre rest a of
        Refl -> case plusSucc c (lenSL pre) of Refl -> Refl

-- | The number of entries includes the scrutinee and all preceding fields.
scrutineeDepth :: foreach (pre :: SubList) (w :: Expr) -> lenSL (appSL pre (bindArg w SLNil)) :~: Succ (lenSL pre)
scrutineeDepth SLNil _ = Refl
scrutineeDepth (SLCons _ _ pre) w = case scrutineeDepth pre w of Refl -> Refl

-- | Combining the outer substitution with the branch precedes field binding.
appendScrutinee ::
    foreach (pre :: SubList) (w :: Expr) (ambient :: SubList) ->
    appSL pre (bindArg w ambient) :~: appSL (appSL pre (bindArg w SLNil)) ambient
appendScrutinee SLNil _ _ = Refl
appendScrutinee (SLCons _ _ pre) w ambient = case appendScrutinee pre w ambient of Refl -> Refl

-- | The actual alternative and its premise assign the same type to each field.
fieldAnnotation ::
    foreach (n :: Nat) (pre :: SubList) (w :: Expr) (f :: Expr) (ambient :: SubList) (a :: Ty) ->
    actTyAt Zero Zero (appSL pre (bindArg w (bindArg f SLNil))) (shiftTy (Succ (lenSL pre)) (actTyAt n (Succ (lenSL pre)) ambient a))
        :~: actTyAt n Zero (appSL pre (bindArg w ambient)) a
fieldAnnotation n pre w f ambient a =
    case appendScrutinee pre w ambient of
        Refl -> case actTyAtAppend n Zero (appSL pre (bindArg w SLNil)) ambient a of
            Refl -> case scrutineeDepth pre w of
                Refl -> dropTyF Zero Zero pre dummy w dummy f SLNil (actTyAt n (Succ (lenSL pre)) ambient a)
  where
    dummy = RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))

-- | Extend the source closing substitution by all bound constructor fields.
closeDataFields ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (pre :: SubList) (w :: Expr) (f :: Expr) (ambient :: SubList) (bs :: List LamB) (es :: List Expr) ->
    FieldKinds sig g bs ->
    FieldTyping sig [] Zero (appSL pre (bindArg w (bindArg f SLNil))) (shiftLamBs (Succ (lenSL pre)) (actLamBs Zero (Succ (lenSL pre)) ambient bs)) b es r ->
    SlotValues (FieldAt sig []) (ClosedRelation sig rt) slots es env ->
    CloseSub sig rt g (appSL pre (bindArg w ambient)) ->
    CloseSub sig rt (telCtx bs g) (bindArgs es (appSL pre (bindArg w ambient)))
closeDataFields _ _ _ _ _ _ _ [] [] FieldKindsEnd (TypedEnd _) SVEnd cs = cs
closeDataFields sig rt g pre w f ambient (MkLamB _ _ a : bs) (e : es) (FieldKindsCons k ks) (TypedField de ds) (SVField (FieldAt dv) (ClosedRelation rv) vs) cs =
    let sl = appSL pre (bindArg w ambient)
     in case fieldAnnotation Zero pre w f ambient a of
            Refl -> case tyUnique dv de of
                Refl -> case closeTAtEq Zero sl a of
                    Refl -> case closeEntryAtTerm Zero sl a of
                        Refl -> case bindArgsCons e es sl of
                            Refl ->
                                closeDataFields
                                    sig
                                    rt
                                    (ETerm a : g)
                                    (bindArg e pre)
                                    w
                                    f
                                    ambient
                                    bs
                                    es
                                    ks
                                    ds
                                    vs
                                    (CSCons cs (SHTerm (Is e) de (R1Base (closeLogicalRuntime sig rt g sl a cs k) rv)))

-- | Extend an open semantic substitution at its current world.
openDataFields ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (pre :: SubList) (w :: Expr) (f :: Expr) (ambient :: SubList) (bs :: List LamB) (es :: List Expr) ->
    FieldKinds sig g bs ->
    FieldTyping sig gt Zero (appSL pre (bindArg w (bindArg f SLNil))) (shiftLamBs (Succ (lenSL pre)) (actLamBs (lenEntries gt) (Succ (lenSL pre)) ambient bs)) b es r ->
    SlotValues (FieldAt sig gt) (OpenRelation sig rt gt) slots es env ->
    SemSub sig rt gt (appSL pre (bindArg w ambient)) g ->
    SemSub sig rt gt (bindArgs es (appSL pre (bindArg w ambient))) (telCtx bs g)
openDataFields _ _ _ _ _ _ _ _ [] [] FieldKindsEnd (TypedEnd _) SVEnd ss = ss
openDataFields sig rt gt g pre w f ambient (MkLamB _ _ a : bs) (e : es) (FieldKindsCons k ks) (TypedField de ds) (SVField (FieldAt dv) (OpenRelation rv) vs) ss =
    let sl = appSL pre (bindArg w ambient)
     in case fieldAnnotation (lenEntries gt) pre w f ambient a of
            Refl -> case tyUnique dv de of
                Refl -> case bindArgsCons e es sl of
                    Refl ->
                        openDataFields
                            sig
                            rt
                            gt
                            (ETerm a : g)
                            (bindArg e pre)
                            w
                            f
                            ambient
                            bs
                            es
                            ks
                            ds
                            vs
                            ( SSCons
                                ss
                                ( SemHitO
                                    (HitTerm (Is e) de)
                                    LTHTerm
                                    (SPTerm (O.R1Base (logicalRuntimeSubstList sig gt g sl [] a (semSubToSubOk ss) k) rv))
                                )
                            )
