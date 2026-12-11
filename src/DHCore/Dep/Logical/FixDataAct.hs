{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The ambient and branch substitutions of a structural fixed point.
module DHCore.Dep.Logical.FixDataAct (
    FieldsThrough (..),
    FixAltScope (..),
    actStructuralAlts (..),
    actFixAlts,
    actDataFix,
    BoundFields (..),
    boundTerms (..),
    recursiveArgs (..),
    hypothesisCutoff (..),
) where

import DHCore.Arith (LE (..), addLeL, addLtL, leAddR, leRefl, leSuccR, leToLtSucc, leTrans, plusSucc, plusZero)
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..), applyDirectCalls (..), dataFix (..), dataFixAlts (..))
import DHCore.Dep.Logical.FixNat (appSL (..), lamsLenMono, lamsLenSucc)
import DHCore.Dep.Logical.FixNatAct (actEAtFix, actEAtVarLt, actLamBs (..), actLamsE, actReplAtTerm, lamsLenAct)
import DHCore.Dep.Logical.FixNatSyntax (LamB, lamsE (..), lamsLen (..), shiftLamBs (..))
import DHCore.Dep.Logical.NbE (DummyK, SubList (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEShift, actEShiftN, actEsAt (..), actTyAt (..), lenSL (..))
import DHCore.Dep.Logical.SubActionCompE (actESubst)
import DHCore.Dep.Logical.SubActionCon (actEAtApp, actEAtCase, actEAtLam, actEAtVarZero, actEsAtCons, actEsAtNil)
import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Every listed field position is at or below @q@.
type FieldsThrough :: Nat -> List Nat -> Type
data FieldsThrough q ps where
    NoFieldsThrough :: FieldsThrough q []
    OneFieldThrough :: LE p q -> FieldsThrough q ps -> FieldsThrough q (p : ps)

-- | The ambient cutoff before the induction hypotheses are substituted.
hypothesisCutoff :: Nat -> Nat -> List Nat -> Nat
hypothesisCutoff c q [] = plus c q
hypothesisCutoff c q (_ : ps) = hypothesisCutoff (Succ c) q ps

{- | An ambient action above the fixed point and the recursive fields
commutes with insertion of the calls in the premise.
-}
actDirectCalls ::
    foreach (n :: Nat) (c :: Nat) (q :: Nat) (self :: Nat) (ps :: List Nat) (sl :: SubList) (e :: Expr) ->
    LE self q ->
    FieldsThrough q ps ->
    actEAt n (plus c (Succ q)) sl (applyDirectCalls c self ps e)
        :~: applyDirectCalls c self ps (actEAt n (hypothesisCutoff c q ps) sl e)
actDirectCalls n c q self [] sl e le NoFieldsThrough =
    case plusSucc c q of
        Refl -> actEShift (plus c self) (plus c q) n (addLeL c le) sl e
actDirectCalls n c q self (p : ps) sl e le (OneFieldThrough field rest) =
    let cutoff = plus c (Succ q)
        f = EVar (plus c self)
        x = EVar (plus c p)
     in case actESubst c cutoff n (leAddR @(Succ q) c) sl (termRepl (EApp f x)) (applyDirectCalls (Succ c) self ps e) of
            Refl -> case actReplAtTerm n cutoff sl (EApp f x) of
                Refl -> case actEAtApp n cutoff sl f x of
                    Refl -> case actEAtVarLt n cutoff sl (plus c self) (addLtL c (leToLtSucc le)) of
                        Refl -> case actEAtVarLt n cutoff sl (plus c p) (addLtL c (leToLtSucc field)) of
                            Refl -> case actDirectCalls n (Succ c) q self ps sl e le rest of
                                Refl -> Refl

-- | Each alternative's recursive-call positions refer to fields in scope.
type FixAltScope :: Nat -> List DataFixAlt -> Type
data FixAltScope t as where
    ScopeNil :: FixAltScope t []
    ScopeCons :: FieldsThrough (lamsLen (Succ t) bs) ps -> FixAltScope t as -> FixAltScope t (MkDataFixAlt bs ps e : as)

-- | An ambient action leaves the branch binders and hypotheses in scope.
actStructuralAlts :: Nat -> Nat -> SubList -> List DataFixAlt -> List DataFixAlt
actStructuralAlts _ _ _ [] = []
actStructuralAlts n c sl (MkDataFixAlt bs ps e : as) =
    MkDataFixAlt (actLamBs n c sl bs) ps (actEAt n (hypothesisCutoff Zero (lamsLen c bs) ps) sl e) : actStructuralAlts n c sl as

-- | A greater cutoff leaves the same recursive fields in scope.
weakenThrough :: LE before after -> FieldsThrough before ps -> FieldsThrough after ps
weakenThrough _ NoFieldsThrough = NoFieldsThrough
weakenThrough le (OneFieldThrough p ps) = OneFieldThrough (leTrans p le) (weakenThrough le ps)

-- | Acting on a case alternative preserves its recursive-call positions.
actFixAlts ::
    foreach (n :: Nat) (c :: Nat) (t :: Nat) (sl :: SubList) (alts :: List DataFixAlt) ->
    LE (Succ t) c ->
    FixAltScope t alts ->
    actEsAt n (Succ c) sl (dataFixAlts t alts) :~: dataFixAlts t (actStructuralAlts n c sl alts)
actFixAlts n c _ sl [] _ ScopeNil = actEsAtNil n (Succ c) sl
actFixAlts n c t sl (MkDataFixAlt bs ps e : as) le (ScopeCons scope rest) =
    let body = applyDirectCalls Zero (lamsLen (Succ t) bs) ps e
     in case actEsAtCons n (Succ c) sl (lamsE (shiftLamBs (Succ t) bs) body) (dataFixAlts t as) of
            Refl -> case actLamsE n c (Succ t) sl bs body le of
                Refl -> case lamsLenSucc c bs of
                    Refl -> case lamsLenAct (Succ t) n c sl bs of
                        Refl -> case actDirectCalls n Zero (lamsLen c bs) (lamsLen (Succ t) bs) ps sl e (lamsLenMono (Succ t) c bs le) (weakenThrough (lamsLenMono (Succ t) c bs le) scope) of
                            Refl -> case actFixAlts n c t sl as le rest of
                                Refl -> Refl

-- | A substitution below the fixed point gives an instantiated structural fixed point.
actDataFix ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) (a :: Ty) (d :: Ty) (tm :: TermMode) (mp :: Ty) (bs :: List LamB) (q :: Ty) (r :: Ty) (alts :: List DataFixAlt) ->
    FixAltScope (lamsLen Zero bs) alts ->
    actEAt n c sl (dataFix a d tm mp bs q r alts)
        :~: dataFix
                (actTyAt n c sl a)
                (actTyAt n (Succ c) sl d)
                tm
                (actTyAt n (Succ c) sl mp)
                (actLamBs n (Succ c) sl bs)
                (actTyAt n (Succ (lamsLen (Succ c) bs)) sl q)
                (actTyAt n (Succ (lamsLen (Succ c) bs)) sl r)
                (actStructuralAlts n (lamsLen (Succ c) bs) sl alts)
actDataFix n c sl a d tm mp bs q r alts scope =
    let width = lamsLen Zero bs
        depth = lamsLen (Succ c) bs
        cas = ECase q (EVar width) r (dataFixAlts width alts)
        body = lamsE (shiftLamBs (Succ Zero) bs) cas
     in case actEAtFix n c sl a (ELam tm mp d body) of
            Refl -> case actEAtLam n (Succ c) sl tm mp d body of
                Refl -> case actLamsE n (Succ c) (Succ Zero) sl bs cas (LESucc LEZero) of
                    Refl -> case lamsLenSucc (Succ c) bs of
                        Refl -> case lamsLenAct Zero n (Succ c) sl bs of
                            Refl -> case lamsLenSucc Zero bs of
                                Refl -> case lamsLenMono (Succ Zero) (Succ c) bs (LESucc LEZero) of
                                    le -> case actEAtCase n (Succ depth) sl q (EVar width) r (dataFixAlts width alts) of
                                        Refl -> case actEAtVarLt n (Succ depth) sl width (leToLtSucc (leTrans (leSuccR (leRefl width)) le)) of
                                            Refl -> case actFixAlts n depth width sl alts le scope of
                                                Refl -> Refl

-- | The expressions in a list substitution, from its innermost binder.
boundTerms :: SubList -> List Expr
boundTerms SLNil = []
boundTerms (SLCons _ e rest) = e : boundTerms rest

-- | The field positions select the values in the same order as the hypotheses.
type BoundFields :: SubList -> List Nat -> List Expr -> Type
data BoundFields sl ps es where
    NoBoundFields :: BoundFields sl [] []
    BoundField ::
        Lookup (boundTerms sl) p e ->
        BoundFields sl ps es ->
        BoundFields sl (p : ps) (e : es)

-- | The semantic substitution for the induction hypotheses.
recursiveArgs :: List Expr -> Expr -> SubList -> SubList
recursiveArgs [] _ sl = sl
recursiveArgs (e : es) f sl =
    SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (EApp f e) (recursiveArgs es f sl)
