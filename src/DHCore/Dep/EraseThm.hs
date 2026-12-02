{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Type erasure for the second kernel (Eisenberg's thesis, section 5.11).

This module defines the untyped runtime calculus ('RTerm'), the erasure
translation ('eraseTerm') that strips all types, coercions, nominal casts
('ECast'), and representational/newtype casts ('ECastR'), and proves:

  * 'irrelSubst': well-typed expressions do not depend at run time on
    erased type variables ('EType') or coercion variables ('ECoer');
  * 'eraseStep' (Theorem C.83, simulation): every typed step either
    simulates as one 'RStep' or erases to zero steps (all cast and push
    rules erase silently);
  * 'eraseSteps': multi-step simulation over 'StepsTo';
  * 'rStepNotValue' (Lemma C.84, expression redexes);
  * 'typesDoNotBlock' (Theorem C.86, types do not prevent evaluation);
  * 'reflectStep' and 'reflectSteps' (converse erasure simulation, System DC
    Lemma 5.13): every erased step or multi-step trace from @eraseTerm e@ is
    matched by a finite typed reduction sequence @StepsTo sig e e'@ whose
    target erases to the same runtime term.

See Note [Type erasure with value type lambdas].
-}
module DHCore.Dep.EraseThm (
    RTerm (..),
    eraseTerm (..),
    eraseTerms (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRVar (..),
    substRTerm (..),
    substRTerms (..),
    rApplyOrd (..),
    RValue (..),
    RStep (..),
    Star (..),
    RStepsTo,
    AtIrrel (..),
    OptStep (..),
    SimStep,
    SimStepW (..),
    ReflectStep (..),
    ReflectSteps (..),
    doubleNat (..),
    headCastWeight (..),
    eraseShift (..),
    eraseShiftEs (..),
    eraseSubst (..),
    eraseSubstEs (..),
    irrelSubst (..),
    eraseValue (..),
    rValueNoStep (..),
    rStepUnique (..),
    eraseStepW (..),
    eraseStep (..),
    eraseSteps (..),
    rStepNotValue (..),
    typesDoNotBlock (..),
    reflectStepBound (..),
    reflectStep (..),
    reflectSteps (..),
    rStepOf (..),
    evalRTerm (..),
) where

import DHCore.Dep.Context (Is (..), lookupVal)
import DHCore.Dep.Ends (coRight (..), conEndOf (..), nthMay (..), pushEsOrd (..), pushEsOrdR (..), pushKosOrd (..), pushKosOrdR (..), pushXsOrd (..), pushXsOrdR (..), rcoRight (..))
import DHCore.Dep.Eval (Progress (..), progress)
import DHCore.Dep.Preserve (preserve)
import DHCore.Dep.Sig (Con (..), Decl (..), Slot (..), lookupUnique, slotOrder (..))
import DHCore.Dep.Step (CastRValue (..), LamValue (..), Step (..), StepsTo, Value (..), applyOrd (..))
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    Kind (..),
    RCo (RCoCoInst, RCoCod, RCoDom, RCoInst, RCoInstArr, RCoInstK, RCoInstR, RCoPiDom, RCoSub, RCoSym, RCoTrans),
    Repl (..),
    SlotTag (..),
    Ty (..),
    coerRepl (..),
    replE (..),
    shiftE (..),
    shiftEs (..),
    shiftRepl (..),
    substE (..),
    substEVar (..),
    substEs (..),
    termRepl (..),
    typeRepl (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    Entry (..),
    HasType (..),
    Lookup (..),
    LookupEntry (..),
    Sig,
    SlotsOk (..),
    WfSig,
 )
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..), LTNat, leRefl, ltLeTrans, ltSuccToLe, notLtZero)
import Data.Relation.Rewriting.Dependent (OptStep (..), Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Type erasure with value type lambdas]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Pico (Eisenberg's thesis, section 5.11), irrelevant lambdas step under
their binder, so Figure 5.19 erases an irrelevant abstraction completely
and keeps coercion abstractions as 0-bit markers (@\bullet. e@ and @e \bullet@)
so that a closed coercion abstraction does not expose a stuck body.

The second kernel treats 'ETLam' as a value ('VTLam', matching lazy GHC Core
type abstractions) rather than stepping under it. Accordingly, 'eraseTerm'
erases 'ETLam' and 'ETApp' to 0-bit markers 'RBox' and 'RUnbox' with no type
payload, just as 'ECoLam' and 'ECoApp' erase to 'RCoLam' and 'RCoApp'. All
types, type arguments, coercions, nominal casts ('ECast'), and
representational/newtype casts ('ECastR') are erased completely, and every
cast or push step simulates in zero runtime steps ('SimZero').
-}

-- | Runtime terms of the type-erased calculus (no types, coercions, or casts).
data RTerm
    = RVar Nat
    | RLam RTerm
    | RApp RTerm RTerm
    | RBox RTerm
    | RUnbox RTerm
    | RCoLam RTerm
    | RCoApp RTerm
    | RCon Nat Nat (List SlotTag) (List RTerm)
    | RCase RTerm (List RTerm)
    | RCaseR RTerm (List RTerm)
    | RLet RTerm RTerm
    | RFix RTerm
    | RAbsurd
    deriving (Eq, Show)

-- | Erase all types, coercions, nominal casts, and representational casts from an expression.
eraseTerm :: Expr -> RTerm
eraseTerm (EVar x) = RVar x
eraseTerm (ELam _ b) = RLam (eraseTerm b)
eraseTerm (ELamR _ b) = RLam (eraseTerm b)
eraseTerm (EApp f e) = RApp (eraseTerm f) (eraseTerm e)
eraseTerm (ETLam _ b) = RBox (eraseTerm b)
eraseTerm (ETApp e _) = RUnbox (eraseTerm e)
eraseTerm (ECoLam _ _ b) = RCoLam (eraseTerm b)
eraseTerm (ECoApp f _) = RCoApp (eraseTerm f)
eraseTerm (ECast e _) = eraseTerm e
eraseTerm (ECastR e _) = eraseTerm e
eraseTerm (ECon d i _ ord _ _ es) = RCon d i ord (eraseTerms es)
eraseTerm (ECase e _ alts) = RCase (eraseTerm e) (eraseTerms alts)
eraseTerm (ECaseR _ e _ _ alts) = RCaseR (eraseTerm e) (eraseTerms alts)
eraseTerm (ELet _ e b) = RLet (eraseTerm e) (eraseTerm b)
eraseTerm (EFix _ e) = RFix (eraseTerm e)
eraseTerm (ETy _) = RAbsurd
eraseTerm (EAbsurd _ _) = RAbsurd

-- | Erase each expression of a list.
eraseTerms :: List Expr -> List RTerm
eraseTerms [] = []
eraseTerms (e : es) = eraseTerm e : eraseTerms es

-- | Shift free runtime variables at or above cutoff @c@ by one.
shiftRTerm :: Nat -> RTerm -> RTerm
shiftRTerm c (RVar x) = RVar (shiftVar c x)
shiftRTerm c (RLam b) = RLam (shiftRTerm (Succ c) b)
shiftRTerm c (RApp f e) = RApp (shiftRTerm c f) (shiftRTerm c e)
shiftRTerm c (RBox b) = RBox (shiftRTerm (Succ c) b)
shiftRTerm c (RUnbox e) = RUnbox (shiftRTerm c e)
shiftRTerm c (RCoLam b) = RCoLam (shiftRTerm (Succ c) b)
shiftRTerm c (RCoApp e) = RCoApp (shiftRTerm c e)
shiftRTerm c (RCon d i ord es) = RCon d i ord (shiftRTerms c es)
shiftRTerm c (RCase e alts) = RCase (shiftRTerm c e) (shiftRTerms c alts)
shiftRTerm c (RCaseR e alts) = RCaseR (shiftRTerm c e) (shiftRTerms c alts)
shiftRTerm c (RLet e b) = RLet (shiftRTerm c e) (shiftRTerm (Succ c) b)
shiftRTerm c (RFix e) = RFix (shiftRTerm (Succ c) e)
shiftRTerm _ RAbsurd = RAbsurd

-- | Shift each runtime term of a list.
shiftRTerms :: Nat -> List RTerm -> List RTerm
shiftRTerms _ [] = []
shiftRTerms c (e : es) = shiftRTerm c e : shiftRTerms c es

-- | Runtime substitution at one variable occurrence.
substRVar :: RTerm -> Maybe Nat -> RTerm
substRVar s Nothing = s
substRVar _ (Just y) = RVar y

-- | Substitute @s@ for de Bruijn index @c@ in a runtime term.
substRTerm :: Nat -> RTerm -> RTerm -> RTerm
substRTerm c s (RVar x) = substRVar s (thick c x)
substRTerm c s (RLam b) = RLam (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RApp f e) = RApp (substRTerm c s f) (substRTerm c s e)
substRTerm c s (RBox b) = RBox (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RUnbox e) = RUnbox (substRTerm c s e)
substRTerm c s (RCoLam b) = RCoLam (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RCoApp e) = RCoApp (substRTerm c s e)
substRTerm c s (RCon d i ord es) = RCon d i ord (substRTerms c s es)
substRTerm c s (RCase e alts) = RCase (substRTerm c s e) (substRTerms c s alts)
substRTerm c s (RCaseR e alts) = RCaseR (substRTerm c s e) (substRTerms c s alts)
substRTerm c s (RLet e b) = RLet (substRTerm c s e) (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RFix e) = RFix (substRTerm (Succ c) (shiftRTerm Zero s) e)
substRTerm _ _ RAbsurd = RAbsurd

-- | Substitute @s@ for index @c@ in each runtime term of a list.
substRTerms :: Nat -> RTerm -> List RTerm -> List RTerm
substRTerms _ _ [] = []
substRTerms c s (e : es) = substRTerm c s e : substRTerms c s es

-- | Apply a runtime case alternative in telescope slot order.
rApplyOrd :: List SlotTag -> RTerm -> List RTerm -> RTerm
rApplyOrd [] alt _ = alt
rApplyOrd (TagTy : ord) alt es = rApplyOrd ord (RUnbox alt) es
rApplyOrd (TagTyK : ord) alt es = rApplyOrd ord (RUnbox alt) es
rApplyOrd (TagTyArr : ord) alt es = rApplyOrd ord (RUnbox alt) es
rApplyOrd (TagCo : ord) alt es = rApplyOrd ord (RCoApp alt) es
rApplyOrd (TagTm : _) alt [] = alt
rApplyOrd (TagTm : ord) alt (e : es) = rApplyOrd ord (RApp alt e) es
rApplyOrd (TagRet : _) alt [] = alt
rApplyOrd (TagRet : ord) alt (e : es) = rApplyOrd ord (RApp alt e) es

-- | Values of the type-erased runtime calculus.
type RValue :: RTerm -> Type
data RValue r where
    RVLam :: RValue (RLam b)
    RVBox :: RValue (RBox b)
    RVCoLam :: RValue (RCoLam b)
    RVCon :: RValue (RCon d i ord es)

-- | Single-step call-by-name operational semantics of the erased calculus.
type RStep :: RTerm -> RTerm -> Type
data RStep r r' where
    RSBeta :: RStep (RApp (RLam b) e) (substRTerm Zero e b)
    RSUnbox :: RStep (RUnbox (RBox b)) (substRTerm Zero RAbsurd b)
    RSCoBeta :: RStep (RCoApp (RCoLam b)) (substRTerm Zero RAbsurd b)
    RSAppL :: RStep f f' -> RStep (RApp f e) (RApp f' e)
    RSUnboxCong :: RStep e e' -> RStep (RUnbox e) (RUnbox e')
    RSCoAppCong :: RStep f f' -> RStep (RCoApp f) (RCoApp f')
    RSCaseScrut :: RStep e e' -> RStep (RCase e alts) (RCase e' alts)
    RSCase :: Lookup alts i alt -> RStep (RCase (RCon d i ord es) alts) (rApplyOrd ord alt es)
    RSCaseRScrut :: RStep e e' -> RStep (RCaseR e alts) (RCaseR e' alts)
    RSCaseR :: Lookup alts i alt -> RStep (RCaseR (RCon d i ord es) alts) (RCoApp (rApplyOrd ord alt es))
    RSLet :: RStep (RLet e b) (substRTerm Zero e b)
    RSFix :: RStep (RFix e) (substRTerm Zero (RFix e) e)

-- | Reflexive-transitive closure of 'RStep'.
type RStepsTo = Star RStep

-- | Evidence that position @c@ of context @g@ is an irrelevant binder ('EType' or 'ECoer').
type AtIrrel :: List Entry -> Nat -> Type
data AtIrrel g c where
    AtIrrelType :: LookupEntry g c (EType k) -> AtIrrel g c
    AtIrrelCoer :: LookupEntry g c (ECoer t1 t2) -> AtIrrel g c

-- | Advance an irrelevance witness under one additional binder.
atIrrelStep :: AtIrrel g c -> AtIrrel (ent : g) (Succ c)
atIrrelStep (AtIrrelType l) = AtIrrelType (EThere l)
atIrrelStep (AtIrrelCoer l) = AtIrrelCoer (EThere l)

-- | Erasure commutes with shifting on expressions.
eraseShift :: foreach (c :: Nat) (e :: Expr) -> eraseTerm (shiftE c e) :~: shiftRTerm c (eraseTerm e)
eraseShift _ (EVar _) = Refl
eraseShift c (ELam _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ELamR _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (EApp f e) = case eraseShift c f of
    Refl -> case eraseShift c e of Refl -> Refl
eraseShift c (ETLam _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ETApp e _) = case eraseShift c e of Refl -> Refl
eraseShift c (ECoLam _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ECoApp f _) = case eraseShift c f of Refl -> Refl
eraseShift c (ECast e _) = eraseShift c e
eraseShift c (ECastR e _) = eraseShift c e
eraseShift c (ECon _ _ _ _ _ _ es) = case eraseShiftEs c es of Refl -> Refl
eraseShift c (ECase e _ alts) = case eraseShift c e of
    Refl -> case eraseShiftEs c alts of Refl -> Refl
eraseShift c (ECaseR _ e _ _ alts) = case eraseShift c e of
    Refl -> case eraseShiftEs c alts of Refl -> Refl
eraseShift c (ELet _ e b) = case eraseShift c e of
    Refl -> case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (EFix _ e) = case eraseShift (Succ c) e of Refl -> Refl
eraseShift _ (ETy _) = Refl
eraseShift _ (EAbsurd _ _) = Refl

-- | Erasure commutes with shifting on lists of expressions.
eraseShiftEs :: foreach (c :: Nat) (es :: List Expr) -> eraseTerms (shiftEs c es) :~: shiftRTerms c (eraseTerms es)
eraseShiftEs _ [] = Refl
eraseShiftEs c (e : es) = case eraseShift c e of
    Refl -> case eraseShiftEs c es of Refl -> Refl

-- | Helper for variable substitution under erasure.
eraseSubstVar :: foreach (r :: Repl) (m :: Maybe Nat) -> eraseTerm (substEVar r m) :~: substRVar (eraseTerm (replE r)) m
eraseSubstVar (Repl _ _ _) Nothing = Refl
eraseSubstVar _ (Just _) = Refl

-- | Erasure commutes with substitution on expressions for any replacement.
eraseSubst ::
    foreach (c :: Nat) (r :: Repl) (e :: Expr) ->
    eraseTerm (substE c r e) :~: substRTerm c (eraseTerm (replE r)) (eraseTerm e)
eraseSubst c r (EVar x) = eraseSubstVar r (thick c x)
eraseSubst c (Repl rt rc re) (ELam _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c (Repl rt rc re) (ELamR _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c r (EApp f e) = case eraseSubst c r f of
    Refl -> case eraseSubst c r e of Refl -> Refl
eraseSubst c (Repl rt rc re) (ETLam _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c r (ETApp e _) = case eraseSubst c r e of Refl -> Refl
eraseSubst c (Repl rt rc re) (ECoLam _ _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c r (ECoApp f _) = case eraseSubst c r f of Refl -> Refl
eraseSubst c r (ECast e _) = eraseSubst c r e
eraseSubst c r (ECastR e _) = eraseSubst c r e
eraseSubst c r (ECon _ _ _ _ _ _ es) = case eraseSubstEs c r es of Refl -> Refl
eraseSubst c r (ECase e _ alts) = case eraseSubst c r e of
    Refl -> case eraseSubstEs c r alts of Refl -> Refl
eraseSubst c r (ECaseR _ e _ _ alts) = case eraseSubst c r e of
    Refl -> case eraseSubstEs c r alts of Refl -> Refl
eraseSubst c (Repl rt rc re) (ELet _ e b) = case eraseSubst c (Repl rt rc re) e of
    Refl -> case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
        Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c (Repl rt rc re) (EFix _ e) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) e of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst _ _ (ETy _) = Refl
eraseSubst _ _ (EAbsurd _ _) = Refl

-- | Erasure commutes with substitution on lists of expressions.
eraseSubstEs ::
    foreach (c :: Nat) (r :: Repl) (es :: List Expr) ->
    eraseTerms (substEs c r es) :~: substRTerms c (eraseTerm (replE r)) (eraseTerms es)
eraseSubstEs _ _ [] = Refl
eraseSubstEs c r (e : es) = case eraseSubst c r e of
    Refl -> case eraseSubstEs c r es of Refl -> Refl

-- | Pushing a nominal cast into well-typed constructor fields does not change their erased terms.
erasePushEsOrd ::
    forall sig g xs ts.
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    eraseTerms (pushEsOrd (slotOrder slots) j co xs0 k kos es kos0 es0) :~: eraseTerms es
erasePushEsOrd [] _ _ _ _ _ _ _ _ SlotsNil = Refl
erasePushEsOrd (SEx KType : slots) j co xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrd slots j co xs0 k kos es kos0 es0 rest
erasePushEsOrd (SEx (KTy _) : slots) j co xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrd slots j co xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrd (SEx (KFun _ _) : slots) j co xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrd slots j co xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrd (SEq _ : slots) j co xs0 k kos es kos0 es0 (SlotsEq _ rest) = case kos of
    _ : kos' -> erasePushEsOrd slots j co xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrd (SField _ : slots) j co xs0 k kos es kos0 es0 (SlotsField _ rest) = case es of
    _ : es' -> case erasePushEsOrd slots j co xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl
erasePushEsOrd (SRField _ : slots) j co xs0 k kos es kos0 es0 (SlotsFieldR _ rest) = case es of
    _ : es' -> case erasePushEsOrd slots j co xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl

-- | Pushing a representational cast into well-typed constructor fields does not change their erased terms.
erasePushEsOrdR ::
    forall sig g xs ts.
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs0 :: List Ty) (k :: Nat) (kos :: List Co) (es :: List Expr) (kos0 :: List Co) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    eraseTerms (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0) :~: eraseTerms es
erasePushEsOrdR [] _ _ _ _ _ _ _ _ SlotsNil = Refl
erasePushEsOrdR (SEx KType : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrdR slots j rco xs0 k kos es kos0 es0 rest
erasePushEsOrdR (SEx (KTy _) : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrdR slots j rco xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrdR (SEx (KFun _ _) : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrdR slots j rco xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrdR (SEq _ : slots) j rco xs0 k kos es kos0 es0 (SlotsEq _ rest) = case kos of
    _ : kos' -> erasePushEsOrdR slots j rco xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrdR (SField _ : slots) j rco xs0 k kos es kos0 es0 (SlotsField _ rest) = case es of
    _ : es' -> case erasePushEsOrdR slots j rco xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl
erasePushEsOrdR (SRField _ : slots) j rco xs0 k kos es kos0 es0 (SlotsFieldR _ rest) = case es of
    _ : es' -> case erasePushEsOrdR slots j rco xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl

-- | Erasing a well-typed telescope application matches 'rApplyOrd'.
eraseApplyOrd ::
    forall sig g ts.
    foreach (slots :: List Slot) (alt :: Expr) (xs :: List Ty) (kos :: List Co) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    eraseTerm (applyOrd (slotOrder slots) alt xs kos es) :~: rApplyOrd (slotOrder slots) (eraseTerm alt) (eraseTerms es)
eraseApplyOrd [] _ [] [] [] SlotsNil = Refl
eraseApplyOrd (SEx KType : slots) alt (x : xs) kos es (SlotsEx _ rest) =
    eraseApplyOrd slots (ETApp alt x) xs kos es rest
eraseApplyOrd (SEx (KTy _) : slots) alt (x : xs) kos es (SlotsEx _ rest) =
    eraseApplyOrd slots (ETApp alt x) xs kos es rest
eraseApplyOrd (SEx (KFun _ _) : slots) alt (x : xs) kos es (SlotsEx _ rest) =
    eraseApplyOrd slots (ETApp alt x) xs kos es rest
eraseApplyOrd (SEq _ : slots) alt xs (ko : kos) es (SlotsEq _ rest) =
    eraseApplyOrd slots (ECoApp alt ko) xs kos es rest
eraseApplyOrd (SField _ : slots) alt xs kos (e : es) (SlotsField _ rest) =
    eraseApplyOrd slots (EApp alt e) xs kos es rest
eraseApplyOrd (SRField _ : slots) alt xs kos (e : es) (SlotsFieldR _ rest) =
    eraseApplyOrd slots (EApp alt e) xs kos es rest

-- | The slots of a constructor looked up in a signature, as a retained value.
conSlotsVal :: forall d ks cs j slots. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Lookup cs j (MkCon slots) -> Is slots
conSlotsVal sig ld lc = case lookupVal sig ld of
    Is decl -> case decl of
        MkDecl _ cs' -> case lookupVal cs' lc of
            Is con -> case con of
                MkCon slots' -> Is slots'

-- | Looking up an alternative commutes with 'eraseTerms'.
eraseLookup ::
    forall i alt.
    foreach (alts :: List Expr) ->
    Lookup alts i alt ->
    Lookup (eraseTerms alts) i (eraseTerm alt)
eraseLookup (_ : _) LHere = LHere
eraseLookup (_ : alts) (LThere l) = LThere (eraseLookup alts l)

-- | Empty type for refuting impossible equalities without polymorphic bottoming.
data Absurd

-- | If @thick c x = Nothing@, then @c = x@.
thickNothingEq :: foreach (c :: Nat) (x :: Nat) -> thick c x :~: Nothing -> c :~: x
thickNothingEq Zero Zero Refl = Refl
thickNothingEq (Succ c) (Succ x) eq = case maybeSuccNothing (thick c x) eq of
    eq' -> case thickNothingEq c x eq' of Refl -> Refl
  where
    maybeSuccNothing :: foreach (m :: Maybe Nat) -> maybeSucc m :~: Nothing -> m :~: Nothing
    maybeSuccNothing Nothing Refl = Refl

-- | Uniqueness of context entry lookup at the same index.
lookupEntryUnique :: LookupEntry g x e1 -> LookupEntry g x e2 -> e1 :~: e2
lookupEntryUnique EHere EHere = Refl
lookupEntryUnique (EThere l1) (EThere l2) = case lookupEntryUnique l1 l2 of Refl -> Refl

-- | Refute @thick c x = Nothing@ when @c@ is irrelevant and @x@ is not.
thickNotIrrelEq ::
    forall g e1.
    foreach (c :: Nat) (x :: Nat) ->
    AtIrrel g c ->
    LookupEntry g x e1 ->
    (forall k. e1 :~: EType k -> Absurd) ->
    (forall t1 t2. e1 :~: ECoer t1 t2 -> Absurd) ->
    thick c x :~: Nothing ->
    Absurd
thickNotIrrelEq c x ai lx noTy noCo eq = case thickNothingEq c x eq of
    Refl -> case ai of
        AtIrrelType lc -> case lookupEntryUnique lx lc of
            Refl -> noTy Refl
        AtIrrelCoer lc -> case lookupEntryUnique lx lc of
            Refl -> noCo Refl

-- | Substituting at an irrelevant variable position does not change a variable lookup.
irrelSubstVar ::
    forall g e1.
    foreach (c :: Nat) (x :: Nat) (s :: RTerm) ->
    AtIrrel g c ->
    LookupEntry g x e1 ->
    (forall k. e1 :~: EType k -> Absurd) ->
    (forall t1 t2. e1 :~: ECoer t1 t2 -> Absurd) ->
    substRVar s (thick c x) :~: substRVar RAbsurd (thick c x)
irrelSubstVar c x s ai lx noTy noCo = go (thick c x) Refl
  where
    go :: foreach (m :: Maybe Nat) -> thick c x :~: m -> substRVar s m :~: substRVar RAbsurd m
    go Nothing eq = case thickNotIrrelEq c x ai lx noTy noCo eq of {}
    go (Just _) _ = Refl

{- | Variable irrelevance: substituting any runtime term at an irrelevant
binder ('EType' or 'ECoer') has the same effect as substituting 'RAbsurd'
on the erasure of any well-typed expression.
-}
irrelSubst ::
    forall sig g a.
    foreach (c :: Nat) (s :: RTerm) (e :: Expr) ->
    AtIrrel g c ->
    HasType sig g e a ->
    substRTerm c s (eraseTerm e) :~: substRTerm c RAbsurd (eraseTerm e)
irrelSubst c s (EVar x) ai (TyVar l) = irrelSubstVar c x s ai l (\case {}) (\case {})
irrelSubst c s (EVar x) ai (TyVarR l) = irrelSubstVar c x s ai l (\case {}) (\case {})
irrelSubst c s (EVar x) ai (TyVarTR l) = irrelSubstVar c x s ai l (\case {}) (\case {})
irrelSubst c s (ELam _ b) ai (TyLam _ db _) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ELamR _ b) ai (TyLamR _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (EApp f e) ai (TyApp df de) =
    case irrelSubst c s f ai df of
        Refl -> case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (EApp f e) ai (TyAppR df de) =
    case irrelSubst c s f ai df of
        Refl -> case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (ETLam _ b) ai (TyTLam _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ETApp e _) ai (TyTApp de _) =
    case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (ECoLam _ _ b) ai (TyCoLam _ _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ECoApp f _) ai (TyCoApp df _) =
    case irrelSubst c s f ai df of Refl -> Refl
irrelSubst c s (ECast e _) ai (TyCast de _ _) = irrelSubst c s e ai de
irrelSubst c s (ECastR e _) ai (TyCastR de _ _) = irrelSubst c s e ai de
irrelSubst c s (ECon _ _ _ _ _ _ es) ai (TyCon _ _ _ slotsOk) =
    case irrelSubstSlots c s es ai slotsOk of Refl -> Refl
irrelSubst c s (ECase e _ alts) ai (TyCase de _ _ _ ok) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubstAlts c s alts ai ok of Refl -> Refl
irrelSubst c s (ECaseR _ e _ _ alts) ai (TyCaseR de _ _ _ _ _ ok) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubstAltsR c s alts ai ok of Refl -> Refl
irrelSubst c s (ELet _ e b) ai (TyLet _ de db _) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (EFix _ e) ai (TyFix _ de) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) e (atIrrelStep ai) de of Refl -> Refl
irrelSubst _ _ (EAbsurd _ _) _ TyAbsurd{} = Refl
irrelSubst _ _ (ETy _) _ d = case d of {}

-- | Irrelevance on the field expressions of a constructor application.
irrelSubstSlots ::
    forall sig g slots xs kos ts.
    foreach (c :: Nat) (s :: RTerm) (es :: List Expr) ->
    AtIrrel g c ->
    SlotsOk sig g slots xs kos es ts ->
    substRTerms c s (eraseTerms es) :~: substRTerms c RAbsurd (eraseTerms es)
irrelSubstSlots _ _ [] _ SlotsNil = Refl
irrelSubstSlots c s es ai (SlotsEx _ rest) = irrelSubstSlots c s es ai rest
irrelSubstSlots c s es ai (SlotsEq _ rest) = irrelSubstSlots c s es ai rest
irrelSubstSlots c s (e : es) ai (SlotsField de rest) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubstSlots c s es ai rest of Refl -> Refl
irrelSubstSlots c s (e : es) ai (SlotsFieldR de rest) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubstSlots c s es ai rest of Refl -> Refl

-- | Irrelevance on ordinary match alternatives.
irrelSubstAlts ::
    forall sig g cs ts r.
    foreach (c :: Nat) (s :: RTerm) (alts :: List Expr) ->
    AtIrrel g c ->
    AltsOk sig g alts cs ts r ->
    substRTerms c s (eraseTerms alts) :~: substRTerms c RAbsurd (eraseTerms alts)
irrelSubstAlts _ _ [] _ AltsNil = Refl
irrelSubstAlts c s (a : as) ai (AltsCons da rest) =
    case irrelSubst c s a ai da of
        Refl -> case irrelSubstAlts c s as ai rest of Refl -> Refl

-- | Irrelevance on retained match alternatives.
irrelSubstAltsR ::
    forall sig g cs ts ix d j0 r.
    foreach (c :: Nat) (s :: RTerm) (alts :: List Expr) ->
    AtIrrel g c ->
    AltsROk sig g alts cs ts ix d j0 r ->
    substRTerms c s (eraseTerms alts) :~: substRTerms c RAbsurd (eraseTerms alts)
irrelSubstAltsR _ _ [] _ AltsRNil = Refl
irrelSubstAltsR c s (a : as) ai (AltsRCons _ da rest) =
    case irrelSubst c s a ai da of
        Refl -> case irrelSubstAltsR c s as ai rest of Refl -> Refl

-- | Values of the typed kernel erase to runtime values.
eraseValue :: Value sig v -> RValue (eraseTerm v)
eraseValue VLam = RVLam
eraseValue VLamR = RVLam
eraseValue VTLam = RVBox
eraseValue VCoLam = RVCoLam
eraseValue VCon = RVCon
eraseValue (VCastR (CRVLam LVLam)) = RVLam
eraseValue (VCastR (CRVLam LVLamR)) = RVLam
eraseValue (VCastR (CRVLam LVTLam)) = RVBox
eraseValue (VCastR (CRVLam LVCoLam)) = RVCoLam
eraseValue (VCastR (CRVNew _ _)) = RVCon
eraseValue (VCastR (CRVCast _)) = RVCon

-- | Runtime values do not take an 'RStep'.
rValueNoStep :: RValue r -> RStep r r' -> Absurd
rValueNoStep RVLam st = case st of {}
rValueNoStep RVBox st = case st of {}
rValueNoStep RVCoLam st = case st of {}
rValueNoStep RVCon st = case st of {}

-- | Determinism of the runtime step relation.
rStepUnique :: RStep r r1 -> RStep r r2 -> r1 :~: r2
rStepUnique RSBeta RSBeta = Refl
rStepUnique RSBeta (RSAppL st) = case rValueNoStep RVLam st of {}
rStepUnique (RSAppL st) RSBeta = case rValueNoStep RVLam st of {}
rStepUnique RSUnbox RSUnbox = Refl
rStepUnique RSUnbox (RSUnboxCong st) = case rValueNoStep RVBox st of {}
rStepUnique (RSUnboxCong st) RSUnbox = case rValueNoStep RVBox st of {}
rStepUnique RSCoBeta RSCoBeta = Refl
rStepUnique RSCoBeta (RSCoAppCong st) = case rValueNoStep RVCoLam st of {}
rStepUnique (RSCoAppCong st) RSCoBeta = case rValueNoStep RVCoLam st of {}
rStepUnique (RSAppL s1) (RSAppL s2) = case rStepUnique s1 s2 of Refl -> Refl
rStepUnique (RSUnboxCong s1) (RSUnboxCong s2) = case rStepUnique s1 s2 of Refl -> Refl
rStepUnique (RSCoAppCong s1) (RSCoAppCong s2) = case rStepUnique s1 s2 of Refl -> Refl
rStepUnique (RSCaseScrut s1) (RSCaseScrut s2) = case rStepUnique s1 s2 of Refl -> Refl
rStepUnique (RSCase _) (RSCaseScrut st) = case rValueNoStep RVCon st of {}
rStepUnique (RSCaseScrut st) (RSCase _) = case rValueNoStep RVCon st of {}
rStepUnique (RSCase l1) (RSCase l2) = case lookupUnique l1 l2 of Refl -> Refl
rStepUnique (RSCaseRScrut s1) (RSCaseRScrut s2) = case rStepUnique s1 s2 of Refl -> Refl
rStepUnique (RSCaseR _) (RSCaseRScrut st) = case rValueNoStep RVCon st of {}
rStepUnique (RSCaseRScrut st) (RSCaseR _) = case rValueNoStep RVCon st of {}
rStepUnique (RSCaseR l1) (RSCaseR l2) = case lookupUnique l1 l2 of Refl -> Refl
rStepUnique RSLet RSLet = Refl
rStepUnique RSFix RSFix = Refl

-- | Outcome of simulating one typed step in the erased calculus.
type SimStep e e' = OptStep RStep (eraseTerm e) (eraseTerm e')

{- | Double a natural number. Used in 'headCastWeight' so that pushing a
representational cast across an application head ('SPushRApp', 'SPushRTApp',
'SPushRCoApp') strictly decreases the measure from @2 * (w + 1)@ to @2 * w + 1@.
-}
doubleNat :: Nat -> Nat
doubleNat Zero = Zero
doubleNat (Succ n) = Succ (Succ (doubleNat n))

-- | 'doubleNat' strictly preserves '<'.
doubleLT :: forall {m :: Nat} {n :: Nat}. LTNat m n -> LTNat (doubleNat m) (doubleNat n)
doubleLT (LESucc LEZero) = LESucc LEZero
doubleLT (LESucc (LESucc h)) = LESucc (LESucc (doubleLT (LESucc h)))

-- | Every natural is strictly less than its successor.
ltStep1 :: foreach (n :: Nat) -> LTNat n (Succ n)
ltStep1 Zero = LESucc LEZero
ltStep1 (Succ n) = LESucc (ltStep1 n)

-- | Every natural is strictly less than its double successor.
ltStep2 :: foreach (n :: Nat) -> LTNat n (Succ (Succ n))
ltStep2 Zero = LESucc LEZero
ltStep2 (Succ n) = LESucc (ltStep2 n)

{- Note [Head cast weight for converse erasure simulation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every zero-step typed reduction in 'Step' either simplifies or pushes a cast on
the active evaluation spine:

  * 'ECast' has weight @w + 2@ and 'ECastR' has weight @w + 1@, so downgrading
    a nominal cast to representational ('SCastLam', 'SCastCon'), composing casts
    ('SCastNomR', 'SCastRTrans'), and pushing a cast into a constructor
    ('SPush', 'SPushRCon') strictly decrease the weight.
  * Eliminations ('EApp', 'ETApp', 'ECoApp') double their head weight @2 * w@,
    so pushing a representational cast outward ('SPushRApp', 'SPushRAppR',
    'SPushRTApp', 'SPushRTAppK', 'SPushRTAppArr', 'SPushRCoApp') drops the
    weight from @2 * (w + 1) = 2 * w + 2@ to @2 * w + 1@.
  * Case expressions inherit the weight of their scrutinee, and every congruence
    rule preserves strict decrease.

Because every zero-step typed reduction strictly decreases 'headCastWeight',
only finitely many administrative cast/push steps can precede a runtime step,
giving a structurally total proof of converse erasure simulation
('reflectStepBound', 'reflectStep', 'reflectSteps').
-}

-- | Decreasing weight measure for administrative (zero-step) typed cast/push reductions.
headCastWeight :: Expr -> Nat
headCastWeight (ECast e _) = Succ (Succ (headCastWeight e))
headCastWeight (ECastR e _) = Succ (headCastWeight e)
headCastWeight (EApp f _) = doubleNat (headCastWeight f)
headCastWeight (ETApp e _) = doubleNat (headCastWeight e)
headCastWeight (ECoApp f _) = doubleNat (headCastWeight f)
headCastWeight (ECase e _ _) = headCastWeight e
headCastWeight (ECaseR _ e _ _ _) = headCastWeight e
headCastWeight _ = Zero

-- | Simulation outcome enriched with strict 'headCastWeight' decrease on zero-step reductions.
type SimStepW :: Expr -> Expr -> Type
data SimStepW e e' where
    SimZeroW :: eraseTerm e :~: eraseTerm e' -> LTNat (headCastWeight e') (headCastWeight e) -> SimStepW e e'
    SimOneW :: RStep (eraseTerm e) (eraseTerm e') -> SimStepW e e'

{- | Weighted single-step simulation: every typed step either takes one runtime
'RStep' or erases to the same runtime term with strictly smaller 'headCastWeight'.
-}
eraseStepW ::
    forall g a e'.
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig g e a ->
    Step sig e e' ->
    SimStepW e e'
eraseStepW sig e d st = case st of
    SBeta -> case e of
        EApp (ELam _ b) arg -> case eraseSubst Zero (termRepl arg) b of
            Refl -> SimOneW RSBeta
    SBetaR -> case e of
        EApp (ELamR _ b) arg -> case eraseSubst Zero (termRepl arg) b of
            Refl -> SimOneW RSBeta
    STBeta -> case e of
        ETApp (ETLam _ b) t -> case d of
            TyTApp (TyTLam _ db) _ -> case eraseSubst Zero (typeRepl t) b of
                Refl -> case irrelSubst Zero (eraseTerm (replE (typeRepl t))) b (AtIrrelType EHere) db of
                    Refl -> SimOneW RSUnbox
    SCoBeta -> case e of
        ECoApp (ECoLam _ _ b) co -> case eraseSubst Zero (coerRepl co) b of
            Refl -> SimOneW RSCoBeta
    SAppL st' -> case e of
        EApp f _ -> case d of
            TyApp df _ -> case eraseStepW sig f df st' of
                SimZeroW Refl lt -> SimZeroW Refl (doubleLT lt)
                SimOneW rs -> SimOneW (RSAppL rs)
            TyAppR df _ -> case eraseStepW sig f df st' of
                SimZeroW Refl lt -> SimZeroW Refl (doubleLT lt)
                SimOneW rs -> SimOneW (RSAppL rs)
    STAppL st' -> case e of
        ETApp e0 _ -> case d of
            TyTApp de _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (doubleLT lt)
                SimOneW rs -> SimOneW (RSUnboxCong rs)
    SCoAppL st' -> case e of
        ECoApp f _ -> case d of
            TyCoApp df _ -> case eraseStepW sig f df st' of
                SimZeroW Refl lt -> SimZeroW Refl (doubleLT lt)
                SimOneW rs -> SimOneW (RSCoAppCong rs)
    SCastCong st' -> case e of
        ECast e0 _ -> case d of
            TyCast de _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (LESucc (LESucc lt))
                SimOneW rs -> SimOneW rs
    SCastLam _ -> case e of
        ECast v _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SCastCon _ -> case e of
        ECast v _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SPush _ -> case e of
        ECast (ECon _ j _ _ xs kos es) co -> case d of
            TyCast (TyCon ld lc _ slotsOk) _ _ -> case conSlotsVal sig ld lc of
                Is slots -> case erasePushEsOrd slots j co xs Zero kos es kos es slotsOk of
                    Refl -> SimZeroW Refl (LESucc LEZero)
    SCastNomR _ -> case e of
        ECast (ECastR v _) _ -> SimZeroW Refl (ltStep2 (Succ (headCastWeight v)))
    SCastRCong st' -> case e of
        ECastR e0 _ -> case d of
            TyCastR de _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (LESucc lt)
                SimOneW rs -> SimOneW rs
    SCastRTrans _ -> case e of
        ECastR (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SPushRCon _ -> case e of
        ECastR (ECon _ j _ _ xs kos es) rco -> case d of
            TyCastR (TyCon ld lc _ slotsOk) _ _ -> case conSlotsVal sig ld lc of
                Is slots -> case erasePushEsOrdR slots j rco xs Zero kos es kos es slotsOk of
                    Refl -> SimZeroW Refl (LESucc LEZero)
    SPushRApp -> case e of
        EApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRAppR -> case e of
        EApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTApp -> case e of
        ETApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTAppK -> case e of
        ETApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTAppArr -> case e of
        ETApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRCoApp -> case e of
        ECoApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SCaseScrut st' -> case e of
        ECase e0 _ _ -> case d of
            TyCase de _ _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseScrut rs)
    SCase la -> case e of
        ECase (ECon _ _ _ _ xs kos es) _ alts -> case d of
            TyCase (TyCon ld lc _ slotsOk) _ _ _ _ -> case conSlotsVal sig ld lc of
                Is slots -> case lookupVal alts la of
                    Is alt -> case eraseApplyOrd slots alt xs kos es slotsOk of
                        Refl -> SimOneW (RSCase (eraseLookup alts la))
    SCaseRScrut st' -> case e of
        ECaseR _ e0 _ _ _ -> case d of
            TyCaseR de _ _ _ _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseRScrut rs)
    SCaseR la -> case e of
        ECaseR _ (ECon _ _ _ _ [] [] es) _ _ alts -> case d of
            TyCaseR (TyCon ld lc _ slotsOk) _ _ _ _ _ _ -> case conSlotsVal sig ld lc of
                Is slots -> case lookupVal alts la of
                    Is alt -> case eraseApplyOrd slots alt [] [] es slotsOk of
                        Refl -> SimOneW (RSCaseR (eraseLookup alts la))
    SLet -> case e of
        ELet _ e0 b -> case eraseSubst Zero (termRepl e0) b of
            Refl -> SimOneW RSLet
    SFix -> case e of
        EFix a e0 -> case eraseSubst Zero (termRepl (EFix a e0)) e0 of
            Refl -> SimOneW RSFix

{- | Theorem C.83 (Type erasure / simulation): every step of a well-typed
expression either takes one step in the erased calculus or erases to the
same runtime term (zero runtime cost for casts and push rules).
-}
eraseStep ::
    forall g a e'.
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig g e a ->
    Step sig e e' ->
    SimStep e e'
eraseStep sig e d st = case eraseStepW sig e d st of
    SimZeroW Refl _ -> OptZero
    SimOneW rs -> OptOne rs

-- | Recover the retained target expression of a single 'Step'.
stepTarget :: forall e'. foreach (sig :: Sig) (e :: Expr) -> Step sig e e' -> Is e'
stepTarget sig e st = case st of
    SBeta -> case e of EApp (ELam _ b) arg -> Is (substE Zero (termRepl arg) b)
    SBetaR -> case e of EApp (ELamR _ b) arg -> Is (substE Zero (termRepl arg) b)
    STBeta -> case e of ETApp (ETLam _ b) t -> Is (substE Zero (typeRepl t) b)
    SCoBeta -> case e of ECoApp (ECoLam _ _ b) co -> Is (substE Zero (coerRepl co) b)
    SAppL st' -> case e of
        EApp f arg -> case stepTarget sig f st' of
            Is f' -> Is (EApp f' arg)
    STAppL st' -> case e of
        ETApp e0 t -> case stepTarget sig e0 st' of
            Is e' -> Is (ETApp e' t)
    SCoAppL st' -> case e of
        ECoApp f co -> case stepTarget sig f st' of
            Is f' -> Is (ECoApp f' co)
    SCastCong st' -> case e of
        ECast e0 co -> case stepTarget sig e0 st' of
            Is e' -> Is (ECast e' co)
    SCastLam _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastCon _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SPush eq -> case e of
        ECast (ECon d j _ ord xs kos es) co -> case coRightTarget (conEndOf (coRight sig co)) eq of
            Is ts2 -> Is (ECon d j ts2 ord (pushXsOrd ord j co xs Zero xs kos es) (pushKosOrd ord j co xs Zero kos es kos es) (pushEsOrd ord j co xs Zero kos es kos es))
    SCastNomR _ -> case e of ECast (ECastR v rco) co -> Is (ECastR v (RCoTrans rco (RCoSub co)))
    SCastRCong st' -> case e of
        ECastR e0 rco -> case stepTarget sig e0 st' of
            Is e' -> Is (ECastR e' rco)
    SCastRTrans _ -> case e of ECastR (ECastR v r1) r2 -> Is (ECastR v (RCoTrans r1 r2))
    SPushRCon eq -> case e of
        ECastR (ECon d j _ ord xs kos es) rco -> case coRightTarget (conEndOf (rcoRight sig rco)) eq of
            Is ts2 -> Is (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
    SPushRApp -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoDom rco)))) (RCoCod rco))
    SPushRAppR -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoPiDom rco)))) (RCoInstR rco arg))
    SPushRTApp -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v t) (RCoInst rco t))
    SPushRTAppK -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoAllDom rco))))) (RCoInstK rco t))
    SPushRTAppArr -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TCast t rco)) (RCoInstArr rco t))
    SPushRCoApp -> case e of
        ECoApp (ECastR v rco) co -> Is (ECastR (ECoApp v (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
    SCaseScrut st' -> case e of
        ECase e0 r alts -> case stepTarget sig e0 st' of
            Is e' -> Is (ECase e' r alts)
    SCase la -> case e of
        ECase (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts la of
            Is alt -> Is (applyOrd ord alt xs kos es)
    SCaseRScrut st' -> case e of
        ECaseR i e0 co r alts -> case stepTarget sig e0 st' of
            Is e' -> Is (ECaseR i e' (CoTrans co (CoStep e0 e')) r alts)
    SCaseR la -> case e of
        ECaseR _ (ECon _ _ _ ord [] [] es) co _ alts -> case lookupVal alts la of
            Is alt -> Is (ECoApp (applyOrd ord alt [] [] es) co)
    SLet -> case e of ELet _ e0 b -> Is (substE Zero (termRepl e0) b)
    SFix -> case e of EFix a e0 -> Is (substE Zero (termRepl (EFix a e0)) e0)

-- | Recover the retained argument list from @s :~: IsConSpine d ts@.
coRightTarget :: forall d ts. foreach (s :: ConSpine) -> s :~: IsConSpine d ts -> Is ts
coRightTarget (IsConSpine _ ts') Refl = Is ts'
coRightTarget NoConSpine eq = case eq of {}

-- | Multi-step simulation: a typed reduction sequence erases to a runtime reduction sequence.
eraseSteps ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    StepsTo sig e e' ->
    RStepsTo (eraseTerm e) (eraseTerm e')
eraseSteps _ _ _ _ StarRefl = StarRefl
eraseSteps sig ws e de (StarStep st rest) = case stepTarget sig e st of
    Is e1 -> case preserve sig ws e de st of
        de1 -> case eraseStep sig e de st of
            OptZero -> eraseSteps sig ws e1 de1 rest
            OptOne rs -> StarStep rs (eraseSteps sig ws e1 de1 rest)

-- | Lemma C.84 (Expression redexes): if the erased term steps, the typed expression is not a value.
rStepNotValue ::
    RStep (eraseTerm e) r' ->
    Value sig e ->
    Absurd
rStepNotValue rs v = rValueNoStep (eraseValue v) rs

-- | Outcome of Theorem C.86: a typed step either performs the runtime step or clears a cast/push.
type ReflectStep :: Sig -> Expr -> RTerm -> Type
data ReflectStep sig e r' where
    ReflectZero :: foreach (e' :: Expr) -> Step sig e e' -> eraseTerm e' :~: eraseTerm e -> ReflectStep sig e r'
    ReflectOne :: foreach (e' :: Expr) -> Step sig e e' -> eraseTerm e' :~: r' -> ReflectStep sig e r'

{- | Theorem C.86 (Types do not prevent evaluation): if a closed well-typed
expression erases to a term that steps to @r'@, then the typed expression
takes a step @e -> e'@ whose erasure is either @r'@ or still @eraseTerm e@.
-}
typesDoNotBlock ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    RStep (eraseTerm e) r' ->
    ReflectStep sig e r'
typesDoNotBlock sig ws e d rs = case progress sig ws e d of
    Done v -> case rStepNotValue rs v of {}
    Next e' st -> case eraseStep sig e d st of
        OptZero -> ReflectZero e' st Refl
        OptOne rs' -> case rStepUnique rs' rs of
            Refl -> ReflectOne e' st Refl

-- | Outcome of converse erasure simulation: a finite typed reduction matching an erased target.
type ReflectSteps :: Sig -> Expr -> RTerm -> Type
data ReflectSteps sig e r' where
    ReflectSteps :: foreach (e' :: Expr) -> StepsTo sig e e' -> eraseTerm e' :~: r' -> ReflectSteps sig e r'

-- | Multi-step preservation along a 'StepsTo' trace.
preserveSteps ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    StepsTo sig e e' ->
    HasType sig [] e' a
preserveSteps _ _ _ d StarRefl = d
preserveSteps sig ws e d (StarStep st rest) = case stepTarget sig e st of
    Is e1 -> preserveSteps sig ws e1 (preserve sig ws e d st) rest

{- | Weight-bounded converse erasure simulation. Structurally recursive on the
upper bound @n@ of 'headCastWeight e'.
See Note [Head cast weight for converse erasure simulation].
-}
reflectStepBound ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (n :: Nat) (e :: Expr) ->
    LE (headCastWeight e) n ->
    HasType sig [] e a ->
    RStep (eraseTerm e) r' ->
    ReflectSteps sig e r'
reflectStepBound sig ws n e bound d rs = case progress sig ws e d of
    Done v -> case rStepNotValue rs v of {}
    Next e' st -> case eraseStepW sig e d st of
        SimOneW rs' -> case rStepUnique rs' rs of
            Refl -> ReflectSteps e' (starSingle st) Refl
        SimZeroW eq lt -> case n of
            Zero -> case notLtZero (ltLeTrans lt bound) of {}
            Succ n' ->
                let d' = preserve sig ws e d st
                    bound' = ltSuccToLe (ltLeTrans lt bound)
                 in case eq of
                        Refl -> case reflectStepBound sig ws n' e' bound' d' rs of
                            ReflectSteps e2 ss2 eq2 -> ReflectSteps e2 (StarStep st ss2) eq2

{- | Single-step converse erasure simulation (System DC, Lemma 5.13): if the
erasure of a closed well-typed expression takes a runtime step to @r'@, then
the typed expression reduces in finitely many steps to an expression whose
erasure is @r'@.
-}
reflectStep ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    RStep (eraseTerm e) r' ->
    ReflectSteps sig e r'
reflectStep sig ws e d rs =
    reflectStepBound sig ws (headCastWeight e) e (leRefl (headCastWeight e)) d rs

{- | Multi-step converse erasure simulation: every finite erased reduction
sequence from @eraseTerm e@ is matched by a finite typed reduction sequence
from @e@ ending at the same erased term.
-}
reflectSteps ::
    forall a r'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    RStepsTo (eraseTerm e) r' ->
    ReflectSteps sig e r'
reflectSteps _ _ e _ StarRefl = ReflectSteps e StarRefl Refl
reflectSteps sig ws e d (StarStep rs rest) =
    case reflectStep sig ws e d rs of
        ReflectSteps e1 ss1 Refl ->
            let d1 = preserveSteps sig ws e d ss1
             in case reflectSteps sig ws e1 d1 rest of
                    ReflectSteps e2 ss2 eq2 -> ReflectSteps e2 (starTrans ss1 ss2) eq2

-- | Executable single-step runtime evaluator for testing against the typed evaluator.
rStepOf :: RTerm -> Maybe RTerm
rStepOf (RApp (RLam b) e) = Just (substRTerm Zero e b)
rStepOf (RApp f e) = case rStepOf f of
    Just f' -> Just (RApp f' e)
    Nothing -> Nothing
rStepOf (RUnbox (RBox b)) = Just (substRTerm Zero RAbsurd b)
rStepOf (RUnbox e) = case rStepOf e of
    Just e' -> Just (RUnbox e')
    Nothing -> Nothing
rStepOf (RCoApp (RCoLam b)) = Just (substRTerm Zero RAbsurd b)
rStepOf (RCoApp f) = case rStepOf f of
    Just f' -> Just (RCoApp f')
    Nothing -> Nothing
rStepOf (RCase (RCon _ i ord es) alts) = case nthMay alts i of
    Just alt -> Just (rApplyOrd ord alt es)
    Nothing -> Nothing
rStepOf (RCase e alts) = case rStepOf e of
    Just e' -> Just (RCase e' alts)
    Nothing -> Nothing
rStepOf (RCaseR (RCon _ i ord es) alts) = case nthMay alts i of
    Just alt -> Just (RCoApp (rApplyOrd ord alt es))
    Nothing -> Nothing
rStepOf (RCaseR e alts) = case rStepOf e of
    Just e' -> Just (RCaseR e' alts)
    Nothing -> Nothing
rStepOf (RLet e b) = Just (substRTerm Zero e b)
rStepOf (RFix e) = Just (substRTerm Zero (RFix e) e)
rStepOf (RVar _) = Nothing
rStepOf (RLam _) = Nothing
rStepOf (RBox _) = Nothing
rStepOf (RCoLam _) = Nothing
rStepOf (RCon _ _ _ _) = Nothing
rStepOf RAbsurd = Nothing

-- | Fuel-bounded runtime evaluator on erased terms.
evalRTerm :: Nat -> RTerm -> Maybe RTerm
evalRTerm Zero _ = Nothing
evalRTerm (Succ fuel) r = case rStepOf r of
    Nothing -> Just r
    Just r' -> evalRTerm fuel r'
