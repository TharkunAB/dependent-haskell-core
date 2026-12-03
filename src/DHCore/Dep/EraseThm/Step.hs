{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The runtime calculus and the single-step erasure theorem for dependent Core.
The proof of 'eraseStep' uses the typing derivation and the typed step.
See Note [Type erasure with value type lambdas].
-}
module DHCore.Dep.EraseThm.Step (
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
    RStepsTo,
    AtIrrel (..),
    SimStep,
    SimStepW (..),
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
    eraseOpenPack (..),
    eraseStepW (..),
    eraseStep (..),
    rStepOf (..),
    evalRTerm (..),
    Absurd,
    stepTarget (..),
) where

import DHCore.Dep.Check (Found (..), lookupAt)
import DHCore.Dep.Context (Is (..), Is2 (..), lookupVal)
import DHCore.Dep.Ends (coRight (..), conEndOf (..), pushEsOrd (..), pushEsOrdR (..), pushKosOrd (..), pushKosOrdR (..), pushXsOrd (..), pushXsOrdR (..), rcoRight (..))
import DHCore.Dep.EraseThm.Runtime
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftInstRTerm, shiftInstRTerms, shiftShiftRTerm, substSubstRTerm, substSubstRTerms)
import DHCore.Dep.Prim (PrimLit)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Slot (..), lookupUnique, slotOrder (..))
import DHCore.Dep.Step (CastRValue (..), LamValue (..), PrimFieldReduction (..), Step (..), Value (..), applyOrd (..), pushedParts (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (RCoCoInst, RCoFunDom, RCoFunInst, RCoInst, RCoInstArr, RCoInstK, RCoRCoArrL, RCoRCoArrR, RCoRCoInst, RCoReplay, RCoSub, RCoSym, RCoTrans),
    Repl (..),
    SlotTag (..),
    Ty (..),
    coerRepl (..),
    instTy (..),
    matchFlagTag (..),
    openPackArms (..),
    openPackBody (..),
    repRepl (..),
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
    LitBranches (..),
    Lookup (..),
    LookupEntry (..),
    Sig,
    SlotsOk (..),
 )
import DHCore.Type (maybeSucc (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (LE (..), LTNat, addLtR)
import Data.Relation.Rewriting.Dependent (OptStep (..), Star)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Erasure uses only the operand derivation of a cast.
type CastOperand :: Sig -> List Entry -> Expr -> Type
data CastOperand sig g e where
    CastOperand :: HasType sig g e t -> CastOperand sig g e

nominalOperand :: HasType sig g (ECast e co) t -> CastOperand sig g e
nominalOperand (TyCast de _ _) = CastOperand de
nominalOperand (TyCastPrim de _) = CastOperand de

representationalOperand :: HasType sig g (ECastR e co) t -> CastOperand sig g e
representationalOperand (TyCastR de _ _) = CastOperand de
representationalOperand (TyCastRPrim de _) = CastOperand de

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

-- | Erase all types, coercions, nominal casts, and representational casts from an expression.
eraseTerm :: Expr -> RTerm
eraseTerm (EVar x) = RVar x
eraseTerm (ELam _ b) = RLam (eraseTerm b)
eraseTerm (ELamR vis _ b) = RLam (eraseTerm b)
eraseTerm (EApp f e) = RApp (eraseTerm f) (eraseTerm e)
eraseTerm (ETLam _ b) = RBox (eraseTerm b)
eraseTerm (ETApp e _) = RUnbox (eraseTerm e)
eraseTerm (ECoLam _ _ b) = RCoLam (eraseTerm b)
eraseTerm (ECoLamR _ _ b) = RCoLam (eraseTerm b)
eraseTerm (ECoApp f _) = RCoApp (eraseTerm f)
eraseTerm (ECoAppR f _) = RCoApp (eraseTerm f)
eraseTerm (ECast e _) = eraseTerm e
eraseTerm (ECastR e _) = eraseTerm e
eraseTerm (ELit l) = RLit l
eraseTerm (EMatch m) = RCon Zero (matchFlagTag m) [] []
eraseTerm (EPack _ _ payload) = eraseTerm payload
eraseTerm (EObservedField _ cur _) = eraseTerm cur
eraseTerm (EPrivateField _ _ cur) = eraseTerm cur
eraseTerm (EUnpack _ p _ body) = RLet (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm body))
eraseTerm (EObservedCase _ orig cur _ arms) = RCase (eraseTerm cur) (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
eraseTerm (EUnpackNested _ p _ arms) = RCase (eraseTerm p) (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
eraseTerm (EUnpackCase _ p _ arms) = RCase (eraseTerm p) (substRTerms Zero RAbsurd (eraseTerms arms))
eraseTerm (EUnpackPack _ _ payload body) =
    RLet (eraseTerm payload) (substRTerm (Succ Zero) RAbsurd (eraseTerm body))
eraseTerm (ECon d i _ ord _ _ es) = RCon (Succ d) i ord (eraseTerms es)
eraseTerm (ECaseMatch e _ m u) = RCase (eraseTerm e) [eraseTerm m, eraseTerm u]
eraseTerm (ECaseLit e _ keys arms def) = RCaseLit (eraseTerm e) keys (eraseTerms arms) (eraseTerm def)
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

-- | Apply a runtime case alternative in telescope slot order.
rApplyOrd :: List SlotTag -> RTerm -> List RTerm -> RTerm
rApplyOrd [] alt _ = alt
rApplyOrd (TagTy : ord) alt es = rApplyOrd ord (RUnbox alt) es
rApplyOrd (TagTyK : ord) alt es = rApplyOrd ord (RUnbox alt) es
rApplyOrd (TagTyArr : ord) alt es = rApplyOrd ord (RUnbox alt) es
rApplyOrd (TagCo : ord) alt es = rApplyOrd ord (RCoApp alt) es
rApplyOrd (TagPrim : _) alt [] = alt
rApplyOrd (TagPrim : ord) alt (e : es) = rApplyOrd ord (RApp alt (RLam (shiftRTerm Zero e))) es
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
    RVLit :: RValue (RLit lit)
    RVCon :: FieldsReady RLit ord es -> RValue (RCon d i ord es)

-- | Single-step call-by-name operational semantics of the erased calculus.
type RStep :: RTerm -> RTerm -> Type
data RStep r r' where
    RSConField :: FieldStep RLit RStep ord es fs -> RStep (RCon d i ord es) (RCon d i ord fs)
    RSBeta :: RStep (RApp (RLam b) e) (substRTerm Zero e b)
    RSUnbox :: RStep (RUnbox (RBox b)) (substRTerm Zero RAbsurd b)
    RSCoBeta :: RStep (RCoApp (RCoLam b)) (substRTerm Zero RAbsurd b)
    RSAppL :: RStep f f' -> RStep (RApp f e) (RApp f' e)
    RSUnboxCong :: RStep e e' -> RStep (RUnbox e) (RUnbox e')
    RSCoAppCong :: RStep f f' -> RStep (RCoApp f) (RCoApp f')
    RSCaseLitScrut :: RStep e e' -> RStep (RCaseLit e keys arms def) (RCaseLit e' keys arms def)
    RSLitCase :: RStep (RCaseLit (RLit l) keys arms def) (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def))
    RSCaseScrut :: RStep e e' -> RStep (RCase e alts) (RCase e' alts)
    RSCase :: FieldsReady RLit ord es -> Lookup alts i alt -> RStep (RCase (RCon d i ord es) alts) (rApplyOrd ord alt es)
    RSCaseRScrut :: RStep e e' -> RStep (RCaseR e alts) (RCaseR e' alts)
    RSCaseR :: FieldsReady RLit ord es -> Lookup alts i alt -> RStep (RCaseR (RCon d i ord es) alts) (RCoApp (rApplyOrd ord alt es))
    RSLet :: RStep (RLet e b) (substRTerm Zero e b)
    RSFix :: RStep (RFix e) (substRTerm Zero (RFix e) e)

-- | Reflexive-transitive closure of 'RStep'.
type RStepsTo = Star RStep

-- | Evidence that position @c@ of context @g@ is an irrelevant binder ('EType' or 'ECoer').
type AtIrrel :: List Entry -> Nat -> Type
data AtIrrel g c where
    AtIrrelType :: LookupEntry g c (EType k) -> AtIrrel g c
    AtIrrelRep :: LookupEntry g c (ECoerR t1 t2) -> AtIrrel g c
    AtIrrelCoer :: LookupEntry g c (ECoer t1 t2) -> AtIrrel g c

-- | Runtime substitution in the arms uses the original occurrence and erases the witness.
eraseObservedArms ::
    forall sig g k a cs ts r.
    foreach (w :: Ty) (suspended :: Expr) (arms :: List Expr) ->
    AltsOk sig (ETerm a : EType k : g) arms cs ts r ->
    eraseTerms (substEs Zero (termRepl suspended) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
        :~: substRTerms Zero (eraseTerm suspended) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))
eraseObservedArms _ _ [] AltsNil = Refl
eraseObservedArms w s (e : es) (AltsCons d ds) = case eraseOpenPack w s e d of
    RSLet -> case eraseObservedArms w s es ds of Refl -> Refl

-- | Advance an irrelevance witness under one additional binder.
atIrrelStep :: AtIrrel g c -> AtIrrel (ent : g) (Succ c)
atIrrelStep (AtIrrelType l) = AtIrrelType (EThere l)
atIrrelStep (AtIrrelCoer l) = AtIrrelCoer (EThere l)
atIrrelStep (AtIrrelRep l) = AtIrrelRep (EThere l)

-- | Erasure commutes with shifting on expressions.
eraseShift :: foreach (c :: Nat) (e :: Expr) -> eraseTerm (shiftE c e) :~: shiftRTerm c (eraseTerm e)
eraseShift _ (EVar _) = Refl
eraseShift c (ELam _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ELamR vis _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (EApp f e) = case eraseShift c f of
    Refl -> case eraseShift c e of Refl -> Refl
eraseShift c (ETLam _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ETApp e _) = case eraseShift c e of Refl -> Refl
eraseShift c (ECoLam _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ECoLamR _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ECoApp f _) = case eraseShift c f of Refl -> Refl
eraseShift c (ECoAppR f _) = case eraseShift c f of Refl -> Refl
eraseShift c (ECast e _) = eraseShift c e
eraseShift c (ECastR e _) = eraseShift c e
eraseShift _ (EMatch _) = Refl
eraseShift _ (ELit _) = Refl
eraseShift c (EPack _ _ payload) = eraseShift c payload
eraseShift c (EObservedField _ cur _) = eraseShift c cur
eraseShift c (EPrivateField _ _ cur) = eraseShift c cur
eraseShift c (EObservedCase _ orig p _ arms) = case eraseShift c orig of
    Refl -> case eraseShift c p of
        Refl -> case eraseShiftEs (Succ (Succ c)) arms of
            Refl -> case shiftInstRTerms Zero c LEZero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)) of
                Refl -> case shiftInstRTerms (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd (eraseTerms arms) of
                    Refl -> Refl
eraseShift c (EUnpackNested _ p _ arms) = case eraseShift c p of
    Refl -> case eraseShiftEs (Succ (Succ c)) arms of
        Refl -> case shiftInstRTerms Zero c LEZero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)) of
            Refl -> case shiftInstRTerms (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd (eraseTerms arms) of
                Refl -> Refl
eraseShift c (EUnpackCase _ p _ arms) = case eraseShift c p of
    Refl -> case eraseShiftEs (Succ c) arms of
        Refl -> case shiftInstRTerms Zero c LEZero RAbsurd (eraseTerms arms) of Refl -> Refl
eraseShift c (EUnpack _ payload _ body) = case eraseShift c payload of
    Refl -> case eraseShift (Succ (Succ c)) body of
        Refl -> case shiftInstRTerm (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd (eraseTerm body) of
            Refl -> Refl
eraseShift c (EUnpackPack _ _ payload body) = case eraseShift c payload of
    Refl -> case eraseShift (Succ (Succ c)) body of
        Refl -> case shiftInstRTerm (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd (eraseTerm body) of
            Refl -> Refl
eraseShift c (ECon _ _ _ _ _ _ es) = case eraseShiftEs c es of Refl -> Refl
eraseShift c (ECaseMatch e _ m u) = case eraseShift c e of
    Refl -> case eraseShift c m of
        Refl -> case eraseShift c u of Refl -> Refl
eraseShift c (ECaseLit e _ _ arms def) = case eraseShift c e of
    Refl -> case eraseShiftEs (Succ c) arms of
        Refl -> case eraseShift (Succ c) def of Refl -> Refl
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
eraseSubst c (Repl rt rc re) (ELamR vis _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c r (EApp f e) = case eraseSubst c r f of
    Refl -> case eraseSubst c r e of Refl -> Refl
eraseSubst c (Repl rt rc re) (ETLam _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c r (ETApp e _) = case eraseSubst c r e of Refl -> Refl
eraseSubst c (Repl rt rc re) (ECoLam _ _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c (Repl rt rc re) (ECoLamR _ _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c r (ECoApp f _) = case eraseSubst c r f of Refl -> Refl
eraseSubst c r (ECoAppR f _) = case eraseSubst c r f of Refl -> Refl
eraseSubst c r (ECast e _) = eraseSubst c r e
eraseSubst c r (ECastR e _) = eraseSubst c r e
eraseSubst _ _ (EMatch _) = Refl
eraseSubst _ _ (ELit _) = Refl
eraseSubst c r (EPack _ _ payload) = eraseSubst c r payload
eraseSubst c s (EObservedField _ cur _) = eraseSubst c s cur
eraseSubst c s (EPrivateField _ _ cur) = eraseSubst c s cur
eraseSubst c rep@(Repl _ _ re) (EObservedCase _ orig p _ arms) = case eraseSubst c rep orig of
    Refl -> case eraseSubst c rep p of
        Refl -> case eraseSubstEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero rep)) arms of
            Refl -> case eraseShift Zero (shiftE Zero re) of
                Refl -> case eraseShift Zero re of
                    Refl -> case substSubstRTerms Zero c LEZero (eraseTerm re) (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)) of
                        Refl -> case substSubstRTerms (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero (eraseTerm re)) RAbsurd (eraseTerms arms) of
                            Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (eraseTerm re) of Refl -> Refl
eraseSubst c rep@(Repl _ _ re) (EUnpackNested _ p _ arms) = case eraseSubst c rep p of
    Refl -> case eraseSubstEs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero rep)) arms of
        Refl -> case eraseShift Zero (shiftE Zero re) of
            Refl -> case eraseShift Zero re of
                Refl -> case substSubstRTerms Zero c LEZero (eraseTerm re) RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)) of
                    Refl -> case substSubstRTerms (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero (eraseTerm re)) RAbsurd (eraseTerms arms) of
                        Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (eraseTerm re) of Refl -> Refl
eraseSubst c rep@(Repl _ _ re) (EUnpackCase _ p _ arms) = case eraseSubst c rep p of
    Refl -> case eraseSubstEs (Succ c) (shiftRepl Zero rep) arms of
        Refl -> case eraseShift Zero re of
            Refl -> case substSubstRTerms Zero c LEZero (eraseTerm re) RAbsurd (eraseTerms arms) of Refl -> Refl
eraseSubst c (Repl rt rc re) (EUnpack _ payload _ body) = case eraseSubst c (Repl rt rc re) payload of
    Refl -> case eraseSubst (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (Repl rt rc re))) body of
        Refl -> case eraseShift Zero (shiftE Zero re) of
            Refl -> case eraseShift Zero re of
                Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (eraseTerm re) of
                    Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero (eraseTerm re)) RAbsurd (eraseTerm body) of
                        Refl -> Refl
eraseSubst c (Repl rt rc re) (EUnpackPack _ _ payload body) = case eraseSubst c (Repl rt rc re) payload of
    Refl -> case eraseSubst (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (Repl rt rc re))) body of
        Refl -> case eraseShift Zero (shiftE Zero re) of
            Refl -> case eraseShift Zero re of
                Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (eraseTerm re) of
                    Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero (eraseTerm re)) RAbsurd (eraseTerm body) of
                        Refl -> Refl
eraseSubst c r (ECon _ _ _ _ _ _ es) = case eraseSubstEs c r es of Refl -> Refl
eraseSubst c r (ECaseMatch e _ m u) = case eraseSubst c r e of
    Refl -> case eraseSubst c r m of
        Refl -> case eraseSubst c r u of Refl -> Refl
eraseSubst c r@(Repl _ _ re) (ECaseLit e _ _ arms def) = case eraseSubst c r e of
    Refl -> case eraseSubstEs (Succ c) (shiftRepl Zero r) arms of
        Refl -> case eraseSubst (Succ c) (shiftRepl Zero r) def of
            Refl -> case eraseShift Zero re of Refl -> Refl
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
    foreach (slots :: List Slot) (j :: Nat) (co :: Co) (xs0 :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    eraseTerms (pushEsOrd (slotOrder slots) j co xs0 k kos es kos0 es0) :~: eraseTerms es
erasePushEsOrd [] _ _ _ _ _ _ _ _ SlotsNil = Refl
erasePushEsOrd (SEx (KUnboxed _) : slots) j co xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrd slots j co xs0 k kos es kos0 es0 rest
erasePushEsOrd (SEx KType : slots) j co xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrd slots j co xs0 k kos es kos0 es0 rest
erasePushEsOrd (SEx (KTy _) : slots) j co xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrd slots j co xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrd (SEx (KFun _ _ _) : slots) j co xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrd slots j co xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrd (SEq _ : slots) j co xs0 k kos es kos0 es0 (SlotsEq _ rest) = case kos of
    _ : kos' -> erasePushEsOrd slots j co xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrd (SEqR _ : slots) j co xs0 k kos es kos0 es0 (SlotsEqR _ rest) = case kos of
    _ : kos' -> erasePushEsOrd slots j co xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrd (SPrimField _ : slots) j co xs0 k kos es kos0 es0 (SlotsPrim _ rest) = case es of
    _ : es' -> case erasePushEsOrd slots j co xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl
erasePushEsOrd (SField _ : slots) j co xs0 k kos es kos0 es0 (SlotsField _ rest) = case es of
    _ : es' -> case erasePushEsOrd slots j co xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl
erasePushEsOrd (SRField _ : slots) j co xs0 k kos es kos0 es0 (SlotsFieldR _ rest) = case es of
    _ : es' -> case erasePushEsOrd slots j co xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl

-- | Pushing a representational cast into well-typed constructor fields does not change their erased terms.
erasePushEsOrdR ::
    forall sig g xs ts.
    foreach (slots :: List Slot) (j :: Nat) (rco :: RCo) (xs0 :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    eraseTerms (pushEsOrdR (slotOrder slots) j rco xs0 k kos es kos0 es0) :~: eraseTerms es
erasePushEsOrdR [] _ _ _ _ _ _ _ _ SlotsNil = Refl
erasePushEsOrdR (SEx (KUnboxed _) : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrdR slots j rco xs0 k kos es kos0 es0 rest
erasePushEsOrdR (SEx KType : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrdR slots j rco xs0 k kos es kos0 es0 rest
erasePushEsOrdR (SEx (KTy _) : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrdR slots j rco xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrdR (SEx (KFun _ _ _) : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrdR slots j rco xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrdR (SEq _ : slots) j rco xs0 k kos es kos0 es0 (SlotsEq _ rest) = case kos of
    _ : kos' -> erasePushEsOrdR slots j rco xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrdR (SEqR _ : slots) j rco xs0 k kos es kos0 es0 (SlotsEqR _ rest) = case kos of
    _ : kos' -> erasePushEsOrdR slots j rco xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrdR (SPrimField _ : slots) j rco xs0 k kos es kos0 es0 (SlotsPrim _ rest) = case es of
    _ : es' -> case erasePushEsOrdR slots j rco xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl
erasePushEsOrdR (SField _ : slots) j rco xs0 k kos es kos0 es0 (SlotsField _ rest) = case es of
    _ : es' -> case erasePushEsOrdR slots j rco xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl
erasePushEsOrdR (SRField _ : slots) j rco xs0 k kos es kos0 es0 (SlotsFieldR _ rest) = case es of
    _ : es' -> case erasePushEsOrdR slots j rco xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl

-- | Erasing a well-typed telescope application matches 'rApplyOrd'.
eraseApplyOrd ::
    forall sig g ts.
    foreach (slots :: List Slot) (alt :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    eraseTerm (applyOrd (slotOrder slots) alt xs kos es) :~: rApplyOrd (slotOrder slots) (eraseTerm alt) (eraseTerms es)
eraseApplyOrd [] _ [] [] [] SlotsNil = Refl
eraseApplyOrd (SEx (KUnboxed _) : slots) alt (x : xs) kos es (SlotsEx _ rest) =
    eraseApplyOrd slots (ETApp alt x) xs kos es rest
eraseApplyOrd (SEx KType : slots) alt (x : xs) kos es (SlotsEx _ rest) =
    eraseApplyOrd slots (ETApp alt x) xs kos es rest
eraseApplyOrd (SEx (KTy _) : slots) alt (x : xs) kos es (SlotsEx _ rest) =
    eraseApplyOrd slots (ETApp alt x) xs kos es rest
eraseApplyOrd (SEx (KFun _ _ _) : slots) alt (x : xs) kos es (SlotsEx _ rest) =
    eraseApplyOrd slots (ETApp alt x) xs kos es rest
eraseApplyOrd (SEq _ : slots) alt xs (RANom ko : kos) es (SlotsEq _ rest) =
    eraseApplyOrd slots (ECoApp alt ko) xs kos es rest
eraseApplyOrd (SEqR _ : slots) alt xs (RARep ko : kos) es (SlotsEqR _ rest) =
    eraseApplyOrd slots (ECoAppR alt ko) xs kos es rest
eraseApplyOrd (SPrimField _ : slots) alt xs kos (e : es) (SlotsPrim _ rest) = case eraseShift Zero e of
    Refl -> eraseApplyOrd slots (EApp alt (ELam TMatchability (shiftE Zero e))) xs kos es rest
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
    (forall t1 t2. e1 :~: ECoerR t1 t2 -> Absurd) ->
    thick c x :~: Nothing ->
    Absurd
thickNotIrrelEq c x ai lx noTy noCo noRep eq = case thickNothingEq c x eq of
    Refl -> case ai of
        AtIrrelType lc -> case lookupEntryUnique lx lc of
            Refl -> noTy Refl
        AtIrrelCoer lc -> case lookupEntryUnique lx lc of
            Refl -> noCo Refl
        AtIrrelRep lc -> case lookupEntryUnique lx lc of
            Refl -> noRep Refl

-- | Substituting at an irrelevant variable position does not change a variable lookup.
irrelSubstVar ::
    forall g e1.
    foreach (c :: Nat) (x :: Nat) (s :: RTerm) ->
    AtIrrel g c ->
    LookupEntry g x e1 ->
    (forall k. e1 :~: EType k -> Absurd) ->
    (forall t1 t2. e1 :~: ECoer t1 t2 -> Absurd) ->
    (forall t1 t2. e1 :~: ECoerR t1 t2 -> Absurd) ->
    substRVar s (thick c x) :~: substRVar RAbsurd (thick c x)
irrelSubstVar c x s ai lx noTy noCo noRep = go (thick c x) Refl
  where
    go :: foreach (m :: Maybe Nat) -> thick c x :~: m -> substRVar s m :~: substRVar RAbsurd m
    go Nothing eq = case thickNotIrrelEq c x ai lx noTy noCo noRep eq of {}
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
irrelSubst c s (EVar x) ai (TyVar l) = irrelSubstVar c x s ai l (\case {}) (\case {}) (\case {})
irrelSubst c s (EVar x) ai (TyVarR l) = irrelSubstVar c x s ai l (\case {}) (\case {}) (\case {})
irrelSubst c s (EVar x) ai (TyVarTR l) = irrelSubstVar c x s ai l (\case {}) (\case {}) (\case {})
irrelSubst c s (ELam _ b) ai (TyLam _ db _) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ELamR vis _ b) ai (TyLamR _ _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (EApp f e) ai (TyApp df de) =
    case irrelSubst c s f ai df of
        Refl -> case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (EApp f e) ai (TyAppR df de) =
    case irrelSubst c s f ai df of
        Refl -> case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (ETLam _ b) ai (TyTLam _ _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ETApp e _) ai (TyTApp de _) =
    case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (ECoLam _ _ b) ai (TyCoLam _ _ _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ECoLamR _ _ b) ai (TyCoLamR _ _ _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ECoApp f _) ai (TyCoApp df _) =
    case irrelSubst c s f ai df of Refl -> Refl
irrelSubst c s (ECoAppR f _) ai (TyCoAppR df _) =
    case irrelSubst c s f ai df of Refl -> Refl
irrelSubst c s (ECast e _) ai (TyCastPrim de _) = irrelSubst c s e ai de
irrelSubst c s (ECast e _) ai (TyCast de _ _) = irrelSubst c s e ai de
irrelSubst c s (ECastR e _) ai (TyCastRPrim de _) = irrelSubst c s e ai de
irrelSubst c s (ECastR e _) ai (TyCastR de _ _) = irrelSubst c s e ai de
irrelSubst _ _ (EMatch _) _ TyMatch = Refl
irrelSubst _ _ (ELit _) _ TyLit = Refl
irrelSubst c s (EPack _ _ payload) ai (TyPack _ _ dp) = irrelSubst c s payload ai dp
irrelSubst c s (EObservedField _ cur _) ai (TyObservedField _ dq _ _) = irrelSubst c s cur ai dq
irrelSubst c s (EPrivateField _ _ cur) ai (TyPrivateField _ _ _ dq _) = irrelSubst c s cur ai dq
irrelSubst c s (EObservedCase _ orig p _ arms) ai (TyObservedCase _ _ _ do0 dp _ _ _ _ da) = case irrelSubst c s orig ai do0 of
    Refl -> case irrelSubst c s p ai dp of
        Refl -> case substSubstRTerms Zero c LEZero s (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)) of
            Refl -> case substSubstRTerms Zero c LEZero RAbsurd (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)) of
                Refl -> case substSubstRTerms (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero s) RAbsurd (eraseTerms arms) of
                    Refl -> case substSubstRTerms (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd RAbsurd (eraseTerms arms) of
                        Refl -> case irrelSubstAlts (Succ (Succ c)) (shiftRTerm (Succ Zero) (shiftRTerm Zero s)) arms (atIrrelStep (atIrrelStep ai)) da of Refl -> Refl
irrelSubst c s (EUnpackNested _ p _ arms) ai (TyUnpackNested _ _ _ dp _ _ _ da) = case irrelSubst c s p ai dp of
    Refl -> case substSubstRTerms Zero c LEZero s RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)) of
        Refl -> case substSubstRTerms Zero c LEZero RAbsurd RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)) of
            Refl -> case substSubstRTerms (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero s) RAbsurd (eraseTerms arms) of
                Refl -> case substSubstRTerms (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd RAbsurd (eraseTerms arms) of
                    Refl -> case irrelSubstAlts (Succ (Succ c)) (shiftRTerm (Succ Zero) (shiftRTerm Zero s)) arms (atIrrelStep (atIrrelStep ai)) da of Refl -> Refl
irrelSubst c s (EUnpackCase _ p _ arms) ai (TyUnpackCase _ _ _ dp _ _ _ da) = case irrelSubst c s p ai dp of
    Refl -> case substSubstRTerms Zero c LEZero s RAbsurd (eraseTerms arms) of
        Refl -> case substSubstRTerms Zero c LEZero RAbsurd RAbsurd (eraseTerms arms) of
            Refl -> case irrelSubstAlts (Succ c) (shiftRTerm Zero s) arms (atIrrelStep ai) da of Refl -> Refl
irrelSubst c s (EUnpack _ payload _ body) ai (TyUnpack _ _ dp db) = case irrelSubst c s payload ai dp of
    Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero s) RAbsurd (eraseTerm body) of
        Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd RAbsurd (eraseTerm body) of
            Refl -> case irrelSubst (Succ (Succ c)) (shiftRTerm (Succ Zero) (shiftRTerm Zero s)) body (atIrrelStep (atIrrelStep ai)) db of
                Refl -> Refl
irrelSubst c s (EUnpackPack _ _ payload body) ai (TyUnpackPack _ (TyPack _ _ dp) db) = case irrelSubst c s payload ai dp of
    Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero s) RAbsurd (eraseTerm body) of
        Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd RAbsurd (eraseTerm body) of
            Refl -> case irrelSubst (Succ (Succ c)) (shiftRTerm (Succ Zero) (shiftRTerm Zero s)) body (atIrrelStep (atIrrelStep ai)) db of
                Refl -> Refl
irrelSubst c s (ECon _ _ _ _ _ _ es) ai (TyCon _ _ _ slotsOk) =
    case irrelSubstSlots c s es ai slotsOk of Refl -> Refl
irrelSubst c s (ECaseMatch e _ m u) ai (TyCaseMatch de _ dm du) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubst c s m ai dm of
            Refl -> case irrelSubst c s u ai du of Refl -> Refl
irrelSubst c s (ECaseLit e _ _ arms def) ai (TyCaseLit de _ _ ds dd) = case irrelSubst c s e ai de of
    Refl -> case irrelLitArms (Succ c) (shiftRTerm Zero s) arms (atIrrelStep ai) ds of
        Refl -> case irrelSubst (Succ c) (shiftRTerm Zero s) def (atIrrelStep ai) dd of Refl -> Refl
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

-- | Replacing an irrelevant binder leaves every literal alternative unchanged.
irrelLitArms ::
    foreach (c :: Nat) (s :: RTerm) (arms :: List Expr) ->
    AtIrrel g c ->
    LitBranches sig g ks arms t ->
    substRTerms c s (eraseTerms arms) :~: substRTerms c RAbsurd (eraseTerms arms)
irrelLitArms _ _ [] _ LBNil = Refl
irrelLitArms c s (b : bs) ir (LBCons db rest) = case irrelSubst c s b ir db of
    Refl -> case irrelLitArms c s bs ir rest of Refl -> Refl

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
irrelSubstSlots c s es ai (SlotsEqR _ rest) = irrelSubstSlots c s es ai rest
irrelSubstSlots c s (e : es) ai (SlotsField de rest) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubstSlots c s es ai rest of Refl -> Refl
irrelSubstSlots c s (e : es) ai (SlotsPrim de rest) =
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
eraseValue VCoLamR = RVCoLam
eraseValue VMatch = RVCon ReadyEnd
eraseValue (VCastR CRVMatch) = RVCon ReadyEnd
eraseValue VLit = RVLit
eraseValue (VCon ready) = RVCon (eraseReady ready)
eraseValue (VPack vp) = eraseValue vp
eraseValue (VCastR CRVLit) = RVLit
eraseValue (VCastR (CRVPack vp)) = eraseValue vp
eraseValue (VCastR (CRVLam LVLam)) = RVLam
eraseValue (VCastR (CRVLam LVLamR)) = RVLam
eraseValue (VCastR (CRVLam LVTLam)) = RVBox
eraseValue (VCastR (CRVLam LVCoLam)) = RVCoLam
eraseValue (VCastR (CRVLam LVCoLamR)) = RVCoLam
eraseValue (VCastR (CRVNew ready _ _)) = RVCon (eraseReady ready)
eraseValue (VCastR (CRVCast ready _)) = RVCon (eraseReady ready)

-- | Every strict field of an erased constructor remains a literal.
eraseReady :: FieldsReady ELit ord es -> FieldsReady RLit ord (eraseTerms es)
eraseReady ReadyEnd = ReadyEnd
eraseReady (ReadyErased t rest) = ReadyErased t (eraseReady rest)
eraseReady (ReadyLazy t rest) = ReadyLazy t (eraseReady rest)
eraseReady (ReadyPrim rest) = ReadyPrim (eraseReady rest)

-- | Runtime values do not take an 'RStep'.
rValueNoStep :: RValue r -> RStep r r' -> Absurd
rValueNoStep RVLam st = case st of {}
rValueNoStep RVBox st = case st of {}
rValueNoStep RVCoLam st = case st of {}
rValueNoStep RVLit st = case st of {}
rValueNoStep (RVCon ready) (RSConField st) = readyNoFieldStep runtimeLiteralStill ready st

-- | An observed runtime literal has no reduction.
runtimeLiteralStill :: RStep (RLit l) e -> a
runtimeLiteralStill s = case s of {}

-- | Determinism of the runtime step relation.
rStepUnique :: RStep r r1 -> RStep r r2 -> r1 :~: r2
rStepUnique (RSConField s) (RSConField t) = case fieldStepUnique runtimeLiteralStill rStepUnique s t of Refl -> Refl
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
rStepUnique (RSCaseLitScrut s1) (RSCaseLitScrut s2) = case rStepUnique s1 s2 of Refl -> Refl
rStepUnique RSLitCase RSLitCase = Refl
rStepUnique RSLitCase (RSCaseLitScrut st) = case rValueNoStep RVLit st of {}
rStepUnique (RSCaseLitScrut st) RSLitCase = case rValueNoStep RVLit st of {}
rStepUnique (RSCaseScrut s1) (RSCaseScrut s2) = case rStepUnique s1 s2 of Refl -> Refl
rStepUnique (RSCase ready _) (RSCaseScrut st) = case rValueNoStep (RVCon ready) st of {}
rStepUnique (RSCaseScrut st) (RSCase ready _) = case rValueNoStep (RVCon ready) st of {}
rStepUnique (RSCase _ l1) (RSCase _ l2) = case lookupUnique l1 l2 of Refl -> Refl
rStepUnique (RSCaseRScrut s1) (RSCaseRScrut s2) = case rStepUnique s1 s2 of Refl -> Refl
rStepUnique (RSCaseR ready _) (RSCaseRScrut st) = case rValueNoStep (RVCon ready) st of {}
rStepUnique (RSCaseRScrut st) (RSCaseR ready _) = case rValueNoStep (RVCon ready) st of {}
rStepUnique (RSCaseR _ l1) (RSCaseR _ l2) = case lookupUnique l1 l2 of Refl -> Refl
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
in "DHCore.Dep.EraseThm".
-}

-- | Decreasing weight measure for administrative (zero-step) typed cast/push reductions.
headCastWeight :: Expr -> Nat
headCastWeight (ECast e _) = Succ (Succ (headCastWeight e))
headCastWeight (ECastR e _) = Succ (headCastWeight e)
headCastWeight (EPack _ _ payload) = headCastWeight payload
headCastWeight (EApp f _) = doubleNat (headCastWeight f)
headCastWeight (ETApp e _) = doubleNat (headCastWeight e)
headCastWeight (ECoApp f _) = doubleNat (headCastWeight f)
headCastWeight (ECoAppR f _) = doubleNat (headCastWeight f)
headCastWeight (ECon _ _ _ ord _ _ es) = fieldsWeight ord es
headCastWeight (ECaseMatch e _ _ _) = headCastWeight e
headCastWeight (ECaseLit e _ _ _ _) = headCastWeight e
headCastWeight (EObservedField _ cur _) = Succ (Succ (headCastWeight cur))
headCastWeight (EPrivateField _ _ cur) = Succ (Succ (headCastWeight cur))
headCastWeight (EObservedCase _ _ cur _ _) = Succ (headCastWeight cur)
headCastWeight (EUnpackNested _ p _ _) = Succ (Succ (headCastWeight p))
headCastWeight (EUnpackCase _ p _ _) = Succ (headCastWeight p)
headCastWeight (ECase e _ _) = headCastWeight e
headCastWeight (ECaseR _ e _ _ _) = headCastWeight e
headCastWeight _ = Zero

-- | Only demanded fields contribute to cast work below a constructor.
fieldsWeight :: List SlotTag -> List Expr -> Nat
fieldsWeight [] _ = Zero
fieldsWeight (TagTy : ord) es = fieldsWeight ord es
fieldsWeight (TagTyK : ord) es = fieldsWeight ord es
fieldsWeight (TagTyArr : ord) es = fieldsWeight ord es
fieldsWeight (TagCo : ord) es = fieldsWeight ord es
fieldsWeight (TagTm : ord) (_ : es) = fieldsWeight ord es
fieldsWeight (TagRet : ord) (_ : es) = fieldsWeight ord es
fieldsWeight (TagPrim : ord) (e : es) = plus (headCastWeight e) (fieldsWeight ord es)
fieldsWeight (TagTm : _) [] = Zero
fieldsWeight (TagRet : _) [] = Zero
fieldsWeight (TagPrim : _) [] = Zero

-- | A fully observed constructor has no demanded cast work.
readyWeight :: foreach (ord :: List SlotTag) (es :: List Expr) -> FieldsReady ELit ord es -> fieldsWeight ord es :~: Zero
readyWeight [] _ ReadyEnd = Refl
readyWeight (_ : ord) es (ReadyErased t r) = case t of
    EraseTy -> readyWeight ord es r
    EraseTyK -> readyWeight ord es r
    EraseTyArr -> readyWeight ord es r
    EraseCo -> readyWeight ord es r
readyWeight (_ : ord) (_ : es) (ReadyLazy t r) = case t of
    LazyTm -> readyWeight ord es r
    LazyRet -> readyWeight ord es r
readyWeight (TagPrim : ord) (ELit _ : es) (ReadyPrim r) = readyWeight ord es r

-- | Fixed primitive types retain their observed literals through a constructor push.
pushEsOrdRReady ::
    foreach (ord :: List SlotTag) (j :: Nat) (rco :: RCo) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    FieldsReady ELit ord es -> FieldsReady ELit ord (pushEsOrdR ord j rco xs k kos es kos0 es0)
pushEsOrdRReady [] _ _ _ _ _ _ _ _ ReadyEnd = ReadyEnd
pushEsOrdRReady (_ : ord) j rco xs k kos es kos0 es0 (ReadyErased tag r) = case tag of
    EraseTy -> ReadyErased EraseTy (pushEsOrdRReady ord j rco xs k kos es kos0 es0 r)
    EraseTyK -> ReadyErased EraseTyK (pushEsOrdRReady ord j rco xs (Succ k) kos es kos0 es0 r)
    EraseTyArr -> ReadyErased EraseTyArr (pushEsOrdRReady ord j rco xs (Succ k) kos es kos0 es0 r)
    EraseCo -> case kos of
        [] -> ReadyErased EraseCo (pushEsOrdRReady ord j rco xs (Succ (Succ k)) [] es kos0 es0 r)
        _ : rest -> ReadyErased EraseCo (pushEsOrdRReady ord j rco xs (Succ (Succ k)) rest es kos0 es0 r)
pushEsOrdRReady (_ : ord) j rco xs k kos (_ : es) kos0 es0 (ReadyLazy t r) = case t of
    LazyTm -> ReadyLazy LazyTm (pushEsOrdRReady ord j rco xs (Succ k) kos es kos0 es0 r)
    LazyRet -> ReadyLazy LazyRet (pushEsOrdRReady ord j rco xs (Succ k) kos es kos0 es0 r)
pushEsOrdRReady (TagPrim : ord) j rco xs k kos (ELit _ : es) kos0 es0 (ReadyPrim r) = ReadyPrim (pushEsOrdRReady ord j rco xs (Succ k) kos es kos0 es0 r)

-- | Fixed primitive types retain their observed literals through a constructor push.
pushEsOrdReady ::
    foreach (ord :: List SlotTag) (j :: Nat) (co :: Co) (xs :: List Ty) (k :: Nat) (kos :: List RArg) (es :: List Expr) (kos0 :: List RArg) (es0 :: List Expr) ->
    FieldsReady ELit ord es -> FieldsReady ELit ord (pushEsOrd ord j co xs k kos es kos0 es0)
pushEsOrdReady [] _ _ _ _ _ _ _ _ ReadyEnd = ReadyEnd
pushEsOrdReady (_ : ord) j co xs k kos es kos0 es0 (ReadyErased tag r) = case tag of
    EraseTy -> ReadyErased EraseTy (pushEsOrdReady ord j co xs k kos es kos0 es0 r)
    EraseTyK -> ReadyErased EraseTyK (pushEsOrdReady ord j co xs (Succ k) kos es kos0 es0 r)
    EraseTyArr -> ReadyErased EraseTyArr (pushEsOrdReady ord j co xs (Succ k) kos es kos0 es0 r)
    EraseCo -> case kos of
        [] -> ReadyErased EraseCo (pushEsOrdReady ord j co xs (Succ (Succ k)) [] es kos0 es0 r)
        _ : rest -> ReadyErased EraseCo (pushEsOrdReady ord j co xs (Succ (Succ k)) rest es kos0 es0 r)
pushEsOrdReady (_ : ord) j co xs k kos (_ : es) kos0 es0 (ReadyLazy t r) = case t of
    LazyTm -> ReadyLazy LazyTm (pushEsOrdReady ord j co xs (Succ k) kos es kos0 es0 r)
    LazyRet -> ReadyLazy LazyRet (pushEsOrdReady ord j co xs (Succ k) kos es kos0 es0 r)
pushEsOrdReady (TagPrim : ord) j co xs k kos (ELit _ : es) kos0 es0 (ReadyPrim r) = ReadyPrim (pushEsOrdReady ord j co xs (Succ k) kos es kos0 es0 r)

-- | Simulation outcome enriched with strict 'headCastWeight' decrease on zero-step reductions.
type SimStepW :: Expr -> Expr -> Type
data SimStepW e e' where
    SimZeroW :: eraseTerm e :~: eraseTerm e' -> LTNat (headCastWeight e') (headCastWeight e) -> SimStepW e e'
    SimOneW :: RStep (eraseTerm e) (eraseTerm e') -> SimStepW e e'

-- | A strict field takes one runtime step or loses demanded cast work.
data SimFields ord es fs where
    FieldZero :: eraseTerms es :~: eraseTerms fs -> LTNat (fieldsWeight ord fs) (fieldsWeight ord es) -> SimFields ord es fs
    FieldOne :: FieldStep RLit RStep ord (eraseTerms es) (eraseTerms fs) -> SimFields ord es fs

-- | Erasing one selected strict field preserves the runtime evaluation context.
simFields ::
    foreach (sig :: Sig) (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env -> FieldStep ELit (PrimFieldReduction sig) (slotOrder slots) es fs -> SimFields (slotOrder slots) es fs
simFields _ [] [] SlotsNil st = case st of {}
simFields sig (SEx KType : slots) es (SlotsEx _ rest) st = case simFields sig slots es rest (pastErased EraseTy st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseTy rs)
simFields sig (SEx (KUnboxed _) : slots) es (SlotsEx _ rest) st = case simFields sig slots es rest (pastErased EraseTy st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseTy rs)
simFields sig (SEx (KTy _) : slots) es (SlotsEx _ rest) st = case simFields sig slots es rest (pastErased EraseTyK st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseTyK rs)
simFields sig (SEx (KFun _ _ _) : slots) es (SlotsEx _ rest) st = case simFields sig slots es rest (pastErased EraseTyArr st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseTyArr rs)
simFields sig (SEq _ : slots) es (SlotsEq _ rest) st = case simFields sig slots es rest (pastErased EraseCo st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseCo rs)
simFields sig (SEqR _ : slots) es (SlotsEqR _ rest) st = case simFields sig slots es rest (pastErased EraseCo st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseCo rs)
simFields sig (SField _ : slots) (_ : es) (SlotsField _ rest) st = case pastLazy LazyTm st of
    LazyTail q -> case simFields sig slots es rest q of
        FieldZero Refl lt -> FieldZero Refl lt
        FieldOne rs -> FieldOne (FieldPastLazy LazyTm rs)
simFields sig (SRField _ : slots) (_ : es) (SlotsFieldR _ rest) st = case pastLazy LazyRet st of
    LazyTail q -> case simFields sig slots es rest q of
        FieldZero Refl lt -> FieldZero Refl lt
        FieldOne rs -> FieldOne (FieldPastLazy LazyRet rs)
simFields sig (SPrimField _ : slots) (e : es) (SlotsPrim de rest) st = case st of
    FieldHere (FieldReduces q) -> case eraseStepW sig e de q of
        SimZeroW Refl lt -> FieldZero Refl (addLtR (headCastWeight e) lt (fieldsWeight (slotOrder slots) es))
        SimOneW rs -> FieldOne (FieldHere rs)
    FieldHere FieldDropsCast -> case e of
        ECastR (ELit _) _ -> FieldZero Refl (ltStep1 (fieldsWeight (slotOrder slots) es))
    FieldPastPrim q -> case e of
        ELit _ -> case simFields sig slots es rest q of
            FieldZero Refl lt -> FieldZero Refl lt
            FieldOne rs -> FieldOne (FieldPastPrim rs)
    FieldPastErased t _ -> case t of {}
    FieldPastLazy t _ -> case t of {}

{- | The payload binder is at index zero. Substitute the witness under that
binder first. The witness is irrelevant at runtime, so opening takes one lazy
let step for every payload.
-}
eraseOpenPack ::
    forall sig g k a t.
    foreach (w :: Ty) (payload :: Expr) (body :: Expr) ->
    HasType sig (ETerm a : EType k : g) body t ->
    RStep
        (RLet (eraseTerm payload) (substRTerm (Succ Zero) RAbsurd (eraseTerm body)))
        (eraseTerm (openPackBody w payload body))
eraseOpenPack w payload body d =
    case eraseSubst Zero (termRepl payload) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) body) of
        Refl -> case eraseSubst (Succ Zero) (shiftRepl Zero (typeRepl w)) body of
            Refl -> case irrelSubst (Succ Zero) (eraseTerm (replE (shiftRepl Zero (typeRepl w)))) body (AtIrrelType (EThere EHere)) d of
                Refl -> RSLet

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
    SConField field -> case e of
        ECon _ _ _ _ _ _ es -> case d of
            TyCon ld lc _ ok -> case conSlotsVal sig ld lc of
                Is slots -> case simFields sig slots es ok field of
                    FieldZero Refl lt -> SimZeroW Refl lt
                    FieldOne rs -> SimOneW (RSConField rs)
    SBeta -> case e of
        EApp (ELam _ b) arg -> case eraseSubst Zero (termRepl arg) b of
            Refl -> SimOneW RSBeta
    SBetaR -> case e of
        EApp (ELamR vis _ b) arg -> case eraseSubst Zero (termRepl arg) b of
            Refl -> SimOneW RSBeta
    STBeta -> case e of
        ETApp (ETLam _ b) t -> case d of
            TyTApp (TyTLam _ _ db) _ -> case eraseSubst Zero (typeRepl t) b of
                Refl -> case irrelSubst Zero (eraseTerm (replE (typeRepl t))) b (AtIrrelType EHere) db of
                    Refl -> SimOneW RSUnbox
    SCoBeta -> case e of
        ECoApp (ECoLam _ _ b) co -> case eraseSubst Zero (coerRepl co) b of
            Refl -> SimOneW RSCoBeta
    SCoBetaR -> case e of
        ECoAppR (ECoLamR _ _ b) co -> case eraseSubst Zero (repRepl co) b of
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
    SCoAppLR st' -> case e of
        ECoAppR f _ -> case d of
            TyCoAppR df _ -> case eraseStepW sig f df st' of
                SimZeroW Refl lt -> SimZeroW Refl (doubleLT lt)
                SimOneW rs -> SimOneW (RSCoAppCong rs)
    SCastCong st' -> case e of
        ECast e0 _ -> case nominalOperand d of
            CastOperand de -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (LESucc (LESucc lt))
                SimOneW rs -> SimOneW rs
    SCastLam _ -> case e of
        ECast v _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SCastMatch -> case e of
        ECast (EMatch _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastLit -> case e of
        ECast (ELit _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastPack _ -> case e of
        ECast (EPack _ _ payload) _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight payload)))
    SUnpack _ -> case e of EUnpack schema p _ body -> case d of TyUnpack _ _ _ db -> SimOneW (eraseOpenPack (THidden p) (EPrivateField schema p p) body db)
    SSuspendScrut st' -> case e of
        EPrivateField _ _ cur -> case d of
            TyPrivateField _ _ _ dq _ -> case eraseStepW sig cur dq st' of
                SimOneW rs -> SimOneW rs
                SimZeroW Refl lt -> SimZeroW Refl (LESucc (LESucc lt))
    SSuspendPack _ _ -> case e of EPrivateField _ _ (EPack _ _ field) -> SimZeroW Refl (ltStep1 (Succ (headCastWeight field)))
    SSuspendCast _ _ -> case e of EPrivateField _ _ (ECastR (EPack _ _ field) _) -> SimZeroW Refl (ltStep1 (Succ (Succ (headCastWeight field))))
    SObservedScrut st -> case e of
        EObservedCase _ _ cur _ _ -> case d of
            TyObservedCase _ _ _ _ dq _ _ _ _ _ -> case eraseStepW sig cur dq st of
                SimOneW rs -> SimOneW (RSCaseScrut rs)
                SimZeroW Refl lt -> SimZeroW Refl (LESucc lt)
    SObservedFieldScrut st -> case e of
        EObservedField _ cur _ -> case d of
            TyObservedField _ dq _ _ -> case eraseStepW sig cur dq st of
                SimOneW rs -> SimOneW rs
                SimZeroW Refl lt -> SimZeroW Refl (LESucc (LESucc lt))
    SObservedPack _ -> case e of
        EObservedCase schema orig cur@(EPack _ w field) _ arms -> case d of
            TyObservedCase _ _ _ _ _ _ _ _ _ da -> case eraseObservedArms w (EObservedField schema orig cur) arms da of
                Refl -> SimZeroW Refl (ltStep1 (headCastWeight field))
    SObservedCast _ -> case e of
        EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR (EPack (TExists f k1 b1) w field) gamma) _ arms -> case d of
            TyObservedCase _ _ _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 b2 w field gamma of
                Is2 w2 _ -> case eraseObservedArms w2 (EObservedField schema orig cur) arms da of
                    Refl -> SimZeroW Refl (ltStep1 (Succ (headCastWeight field)))
    SObservedFieldPack _ -> case e of EObservedField _ (EPack _ _ field) _ -> SimZeroW Refl (ltStep2 (headCastWeight field))
    SObservedFieldCast _ -> case e of EObservedField _ (ECastR (EPack _ _ field) _) _ -> SimZeroW Refl (ltStep2 (Succ (headCastWeight field)))
    SNestedScrut st' -> case e of
        EUnpackNested _ p _ _ -> case d of
            TyUnpackNested _ _ _ dp _ _ _ _ -> case eraseStepW sig p dp st' of
                SimOneW rs -> SimOneW (RSCaseScrut rs)
                SimZeroW Refl lt -> SimZeroW Refl (LESucc (LESucc lt))
    SNestedPack _ -> case e of
        EUnpackNested _ (EPack _ w field) _ arms -> case d of
            TyUnpackNested _ _ _ _ _ _ _ da ->
                let rep = shiftRepl Zero (typeRepl w)
                 in case eraseSubstEs (Succ Zero) rep arms of
                        Refl -> case irrelSubstAlts (Succ Zero) (eraseTerm (replE rep)) arms (AtIrrelType (EThere EHere)) da of
                            Refl -> SimZeroW Refl (ltStep1 (Succ (headCastWeight field)))
    SNestedCast _ -> case e of
        EUnpackNested (TExists _ k2 inner) (ECastR (EPack (TExists f k1 b1) w field) co) _ arms -> case d of
            TyUnpackNested _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 inner w field co of
                Is2 w2 _ ->
                    let rep = shiftRepl Zero (typeRepl w2)
                     in case eraseSubstEs (Succ Zero) rep arms of
                            Refl -> case irrelSubstAlts (Succ Zero) (eraseTerm (replE rep)) arms (AtIrrelType (EThere EHere)) da of
                                Refl -> SimZeroW Refl (ltStep1 (Succ (Succ (headCastWeight field))))
    SOpenCaseScrut st' -> case e of
        EUnpackCase _ p _ _ -> case d of
            TyUnpackCase _ _ _ dp _ _ _ _ -> case eraseStepW sig p dp st' of
                SimOneW rs -> SimOneW (RSCaseScrut rs)
                SimZeroW Refl lt -> SimZeroW Refl (LESucc lt)
    SOpenCasePack _ -> case e of
        EUnpackCase _ (EPack _ w payload) _ arms -> case d of
            TyUnpackCase _ _ _ _ _ _ _ da -> case eraseSubstEs Zero (typeRepl w) arms of
                Refl -> case irrelSubstAlts Zero (eraseTerm (unreflect w)) arms (AtIrrelType EHere) da of
                    Refl -> SimZeroW Refl (ltStep1 (headCastWeight payload))
    SOpenCaseCast _ -> case e of
        EUnpackCase (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w payload) co) _ arms -> case d of
            TyUnpackCase _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 b2 w payload co of
                Is2 w2 _ -> case eraseSubstEs Zero (typeRepl w2) arms of
                    Refl -> case irrelSubstAlts Zero (eraseTerm (unreflect w2)) arms (AtIrrelType EHere) da of
                        Refl -> SimZeroW Refl (ltStep1 (Succ (headCastWeight payload)))
    SUnpackPack -> case e of
        EUnpackPack _ w payload body -> case d of
            TyUnpackPack _ _ db -> SimOneW (eraseOpenPack w payload body db)
    SPackCong st' -> case e of
        EPack _ _ payload -> case d of
            TyPack _ _ dp -> case eraseStepW sig payload dp st' of
                SimOneW rs -> SimOneW rs
                SimZeroW Refl lt -> SimZeroW Refl lt
    SCastCon ready _ -> case e of
        ECast v _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SPush ready _ -> case e of
        ECast (ECon _ j _ ord xs kos es) co -> case nominalOperand d of
            CastOperand (TyCon ld lc _ slotsOk) -> case conSlotsVal sig ld lc of
                Is slots -> case erasePushEsOrd slots j co xs Zero kos es kos es slotsOk of
                    Refl -> case readyWeight ord es ready of
                        Refl -> case readyWeight ord (pushEsOrd ord j co xs Zero kos es kos es) (pushEsOrdReady ord j co xs Zero kos es kos es ready) of
                            Refl -> SimZeroW Refl (ltStep2 Zero)
    SCastNomR _ -> case e of
        ECast (ECastR v _) _ -> SimZeroW Refl (ltStep2 (Succ (headCastWeight v)))
    SCastRCong st' -> case e of
        ECastR e0 _ -> case representationalOperand d of
            CastOperand de -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (LESucc lt)
                SimOneW rs -> SimOneW rs
    SCastRTrans _ -> case e of
        ECastR (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SPushRCon ready _ -> case e of
        ECastR (ECon _ j _ ord xs kos es) rco -> case representationalOperand d of
            CastOperand (TyCon ld lc _ slotsOk) -> case conSlotsVal sig ld lc of
                Is slots -> case erasePushEsOrdR slots j rco xs Zero kos es kos es slotsOk of
                    Refl -> case readyWeight ord es ready of
                        Refl -> case readyWeight ord (pushEsOrdR ord j rco xs Zero kos es kos es) (pushEsOrdRReady ord j rco xs Zero kos es kos es ready) of
                            Refl -> SimZeroW Refl (ltStep1 Zero)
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
    SPushRCoAppR -> case e of
        ECoAppR (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SCaseMatchScrut st' -> case e of
        ECaseMatch e0 _ _ _ -> case d of
            TyCaseMatch de _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseScrut rs)
    SCaseMatchM -> case e of
        ECaseMatch (EMatch Matchable) _ _ _ -> SimOneW (RSCase ReadyEnd LHere)
    SCaseMatchCastM -> case e of
        ECaseMatch (ECastR (EMatch Matchable) _) _ _ _ -> SimOneW (RSCase ReadyEnd LHere)
    SCaseMatchU -> case e of
        ECaseMatch (EMatch Unmatchable) _ _ _ -> SimOneW (RSCase ReadyEnd (LThere LHere))
    SCaseMatchCastU -> case e of
        ECaseMatch (ECastR (EMatch Unmatchable) _) _ _ _ -> SimOneW (RSCase ReadyEnd (LThere LHere))
    SCaseLitScrut st' -> case e of
        ECaseLit e0 _ _ _ _ -> case d of
            TyCaseLit de _ _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseLitScrut rs)
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> SimOneW (eraseLitCase l keys arms def)
    SLitCaseCast -> case e of
        ECaseLit (ECastR (ELit l) _) _ keys arms def -> SimOneW (eraseLitCase l keys arms def)
    SCaseScrut st' -> case e of
        ECase e0 _ _ -> case d of
            TyCase de _ _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseScrut rs)
    SCase ready la -> case e of
        ECase (ECon _ _ _ _ xs kos es) _ alts -> case d of
            TyCase (TyCon ld lc _ slotsOk) _ _ _ _ -> case conSlotsVal sig ld lc of
                Is slots -> case lookupVal alts la of
                    Is alt -> case eraseApplyOrd slots alt xs kos es slotsOk of
                        Refl -> SimOneW (RSCase (eraseReady ready) (eraseLookup alts la))
    SCaseRScrut st' -> case e of
        ECaseR _ e0 _ _ _ -> case d of
            TyCaseR de _ _ _ _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseRScrut rs)
    SCaseR ready la -> case e of
        ECaseR _ (ECon _ _ _ _ [] [] es) _ _ alts -> case d of
            TyCaseR (TyCon ld lc _ slotsOk) _ _ _ _ _ _ -> case conSlotsVal sig ld lc of
                Is slots -> case lookupVal alts la of
                    Is alt -> case eraseApplyOrd slots alt [] [] es slotsOk of
                        Refl -> SimOneW (RSCaseR (eraseReady ready) (eraseLookup alts la))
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

-- | Runtime erasure commutes with selecting a literal branch or the default.
eraseBranchAt ::
    foreach (i :: Maybe Nat) (arms :: List Expr) (def :: Expr) ->
    eraseTerm (branchAt i arms def) :~: branchAt i (eraseTerms arms) (eraseTerm def)
eraseBranchAt Nothing _ _ = Refl
eraseBranchAt (Just _) [] _ = Refl
eraseBranchAt (Just Zero) (_ : _) _ = Refl
eraseBranchAt (Just (Succ i)) (_ : arms) def = eraseBranchAt (Just i) arms def

-- | A literal case substitutes the observed unboxed value in one runtime step.
eraseLitCase ::
    foreach (l :: PrimLit) (keys :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    RStep
        (RCaseLit (RLit l) keys (eraseTerms arms) (eraseTerm def))
        (eraseTerm (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)))
eraseLitCase l keys arms def = case eraseSubst Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
    Refl -> case eraseBranchAt (findLit l keys) arms def of Refl -> RSLitCase

-- | Recover the retained target expression of a single 'Step'.
fieldTarget :: foreach (sig :: Sig) (es :: List Expr) -> FieldStep ELit (PrimFieldReduction sig) ord es fs -> Is fs
fieldTarget sig (e : es) (FieldHere (FieldReduces s)) = case stepTarget sig e s of Is v -> Is (v : es)
fieldTarget _ (ECastR (ELit l) _ : es) (FieldHere FieldDropsCast) = Is (ELit l : es)
fieldTarget sig (e : es) (FieldPastPrim s) = case fieldTarget sig es s of Is fs -> Is (e : fs)
fieldTarget sig (e : es) (FieldPastLazy _ s) = case fieldTarget sig es s of Is fs -> Is (e : fs)
fieldTarget sig es (FieldPastErased _ s) = fieldTarget sig es s

-- | Recover the target of an ordinary term reduction.
stepTarget :: forall e'. foreach (sig :: Sig) (e :: Expr) -> Step sig e e' -> Is e'
stepTarget sig e st = case st of
    SConField s -> case e of
        ECon d i ts ord xs kos es -> case fieldTarget sig es s of Is fs -> Is (ECon d i ts ord xs kos fs)
    SBeta -> case e of EApp (ELam _ b) arg -> Is (substE Zero (termRepl arg) b)
    SBetaR -> case e of EApp (ELamR vis _ b) arg -> Is (substE Zero (termRepl arg) b)
    STBeta -> case e of ETApp (ETLam _ b) t -> Is (substE Zero (typeRepl t) b)
    SCoBeta -> case e of ECoApp (ECoLam _ _ b) co -> Is (substE Zero (coerRepl co) b)
    SCoBetaR -> case e of ECoAppR (ECoLamR _ _ b) co -> Is (substE Zero (repRepl co) b)
    SAppL st' -> case e of
        EApp f arg -> case stepTarget sig f st' of
            Is f' -> Is (EApp f' arg)
    STAppL st' -> case e of
        ETApp e0 t -> case stepTarget sig e0 st' of
            Is e' -> Is (ETApp e' t)
    SCoAppL st' -> case e of
        ECoApp f co -> case stepTarget sig f st' of
            Is f' -> Is (ECoApp f' co)
    SCoAppLR st' -> case e of
        ECoAppR f co -> case stepTarget sig f st' of
            Is f' -> Is (ECoAppR f' co)
    SCastCong st' -> case e of
        ECast e0 co -> case stepTarget sig e0 st' of
            Is e' -> Is (ECast e' co)
    SCastLam _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMatch -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastLit -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastPack _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SUnpack _ -> case e of EUnpack schema p _ body -> Is (openPackBody (THidden p) (EPrivateField schema p p) body)
    SSuspendScrut s -> case e of EPrivateField schema orig cur -> case stepTarget sig cur s of Is q -> Is (EPrivateField schema orig q)
    SSuspendPack _ _ -> case e of EPrivateField (TExists _ k b) orig cur@(EPack _ w field) -> Is (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur))
    SSuspendCast _ _ -> case e of
        EPrivateField (TExists _ k b) orig cur@(ECastR (EPack (TExists f k1 b1) w field) gamma) -> case pushedParts f k1 b1 k b w field gamma of
            Is2 w2 e2 -> Is (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur))
    SObservedScrut s -> case e of EObservedCase schema orig cur r arms -> case stepTarget sig cur s of Is q -> Is (EObservedCase schema orig q r arms)
    SObservedFieldScrut s -> case e of EObservedField schema cur end -> case stepTarget sig cur s of Is q -> Is (EObservedField schema q end)
    SObservedPack _ -> case e of EObservedCase schema orig cur@(EPack _ w field) r arms -> Is (ECase field r (openPackArms w (EObservedField schema orig cur) arms))
    SObservedFieldPack _ -> case e of EObservedField _ (EPack _ _ field) _ -> Is field
    SObservedCast _ -> case e of EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR (EPack (TExists f k1 b1) w field) co) r arms -> case pushedParts f k1 b1 k2 b2 w field co of Is2 w2 e2 -> Is (ECase e2 r (openPackArms w2 (EObservedField schema orig cur) arms))
    SObservedFieldCast _ -> case e of EObservedField (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w field) co) _ -> case pushedParts f k1 b1 k2 b2 w field co of Is2 _ e2 -> Is e2
    SNestedScrut s -> case e of EUnpackNested t p r arms -> case stepTarget sig p s of Is q -> Is (EUnpackNested t q r arms)
    SNestedPack _ -> case e of EUnpackNested (TExists _ _ inner) (EPack _ w p) r arms -> Is (EUnpackCase (instTy inner w) p r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
    SNestedCast _ -> case e of EUnpackNested (TExists _ k2 inner) (ECastR (EPack (TExists f k1 b1) w p) co) r arms -> case pushedParts f k1 b1 k2 inner w p co of Is2 w2 e2 -> Is (EUnpackCase (instTy inner w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms))
    SOpenCaseScrut s -> case e of EUnpackCase t p r arms -> case stepTarget sig p s of Is p' -> Is (EUnpackCase t p' r arms)
    SOpenCasePack _ -> case e of EUnpackCase _ (EPack _ w p) r arms -> Is (ECase p r (substEs Zero (typeRepl w) arms))
    SOpenCaseCast _ -> case e of EUnpackCase (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w p) co) r arms -> case pushedParts f k1 b1 k2 b2 w p co of Is2 w2 e2 -> Is (ECase e2 r (substEs Zero (typeRepl w2) arms))
    SUnpackPack -> case e of EUnpackPack _ w payload body -> Is (openPackBody w payload body)
    SPackCong st' -> case e of
        EPack schema w payload -> case stepTarget sig payload st' of
            Is payload' -> Is (EPack schema w payload')
    SCastCon _ _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SPush _ eq -> case e of
        ECast (ECon d j _ ord xs kos es) co -> case coRightTarget (conEndOf (coRight sig co)) eq of
            Is ts2 -> Is (ECon d j ts2 ord (pushXsOrd ord j co xs Zero xs kos es) (pushKosOrd ord j co xs Zero kos es kos es) (pushEsOrd ord j co xs Zero kos es kos es))
    SCastNomR _ -> case e of ECast (ECastR v rco) co -> Is (ECastR v (RCoTrans rco (RCoSub co)))
    SCastRCong st' -> case e of
        ECastR e0 rco -> case stepTarget sig e0 st' of
            Is e' -> Is (ECastR e' rco)
    SCastRTrans _ -> case e of ECastR (ECastR v r1) r2 -> Is (ECastR v (RCoTrans r1 r2))
    SPushRCon _ eq -> case e of
        ECastR (ECon d j _ ord xs kos es) rco -> case coRightTarget (conEndOf (rcoRight sig rco)) eq of
            Is ts2 -> Is (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
    SPushRApp -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRAppR -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRTApp -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v t) (RCoInst rco t))
    SPushRTAppK -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoAllDom rco))))) (RCoInstK rco t))
    SPushRTAppArr -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TCast t rco)) (RCoInstArr rco t))
    SPushRCoApp -> case e of
        ECoApp (ECastR v rco) co -> Is (ECastR (ECoApp v (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
    SPushRCoAppR -> case e of
        ECoAppR (ECastR v rco) co -> Is (ECastR (ECoAppR v (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
    SCaseMatchScrut st' -> case e of
        ECaseMatch e0 r m u -> case stepTarget sig e0 st' of
            Is e' -> Is (ECaseMatch e' r m u)
    SCaseMatchM -> case e of
        ECaseMatch _ _ m _ -> Is m
    SCaseMatchCastM -> case e of
        ECaseMatch _ _ m _ -> Is m
    SCaseMatchU -> case e of
        ECaseMatch _ _ _ u -> Is u
    SCaseMatchCastU -> case e of
        ECaseMatch _ _ _ u -> Is u
    SCaseLitScrut st' -> case e of
        ECaseLit e0 r keys arms def -> case stepTarget sig e0 st' of
            Is e' -> Is (ECaseLit e' r keys arms def)
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> Is (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def))
    SLitCaseCast -> case e of
        ECaseLit (ECastR (ELit l) _) _ keys arms def -> Is (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def))
    SCaseScrut st' -> case e of
        ECase e0 r alts -> case stepTarget sig e0 st' of
            Is e' -> Is (ECase e' r alts)
    SCase _ la -> case e of
        ECase (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts la of
            Is alt -> Is (applyOrd ord alt xs kos es)
    SCaseRScrut st' -> case e of
        ECaseR i e0 co r alts -> case stepTarget sig e0 st' of
            Is e' -> Is (ECaseR i e' (CoTrans co (CoStep e0 e')) r alts)
    SCaseR _ la -> case e of
        ECaseR _ (ECon _ _ _ ord [] [] es) co _ alts -> case lookupVal alts la of
            Is alt -> Is (ECoApp (applyOrd ord alt [] [] es) co)
    SLet -> case e of ELet _ e0 b -> Is (substE Zero (termRepl e0) b)
    SFix -> case e of EFix a e0 -> Is (substE Zero (termRepl (EFix a e0)) e0)

-- | Recover the retained argument list from @s :~: IsConSpine d ts@.
coRightTarget :: forall d ts. foreach (s :: ConSpine) -> s :~: IsConSpine d ts -> Is ts
coRightTarget (IsConSpine _ ts') Refl = Is ts'
coRightTarget NoConSpine eq = case eq of {}

-- | A runtime successor and the reduction that justifies it.
data RuntimeStep (e :: RTerm) where
    RuntimeStep :: Is v -> RStep e v -> RuntimeStep e

-- | An erased primitive field must reach a literal before its enclosing constructor.
runtimeObservation :: foreach (e :: RTerm) -> Maybe (Observation RLit RStep e)
runtimeObservation (RLit l) = Just (Observed (Is l))
runtimeObservation e = case runtimeStep e of
    Just (RuntimeStep v s) -> Just (Reduces v s)
    Nothing -> Nothing

-- | The executable evaluator returns the reduction from the runtime calculus.
runtimeStep :: foreach (e :: RTerm) -> Maybe (RuntimeStep e)
runtimeStep (RApp (RLam b) e) = Just (RuntimeStep (Is (substRTerm Zero e b)) RSBeta)
runtimeStep (RUnbox (RBox b)) = Just (RuntimeStep (Is (substRTerm Zero RAbsurd b)) RSUnbox)
runtimeStep (RCoApp (RCoLam b)) = Just (RuntimeStep (Is (substRTerm Zero RAbsurd b)) RSCoBeta)
runtimeStep (RCaseLit (RLit l) keys arms def) = Just (RuntimeStep (Is (substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def))) RSLitCase)
runtimeStep (RApp f e) = case runtimeStep f of
    Just (RuntimeStep (Is v) s) -> Just (RuntimeStep (Is (RApp v e)) (RSAppL s))
    Nothing -> Nothing
runtimeStep (RUnbox e) = case runtimeStep e of
    Just (RuntimeStep (Is v) s) -> Just (RuntimeStep (Is (RUnbox v)) (RSUnboxCong s))
    Nothing -> Nothing
runtimeStep (RCoApp f) = case runtimeStep f of
    Just (RuntimeStep (Is v) s) -> Just (RuntimeStep (Is (RCoApp v)) (RSCoAppCong s))
    Nothing -> Nothing
runtimeStep (RCaseLit e keys arms def) = case runtimeStep e of
    Just (RuntimeStep (Is v) s) -> Just (RuntimeStep (Is (RCaseLit v keys arms def)) (RSCaseLitScrut s))
    Nothing -> Nothing
runtimeStep (RCase (RCon d i ord es) alts) = case scanFields runtimeObservation ord es of
    Just (AllReady ready) -> case lookupAt alts i of
        Just (Found alt l) -> Just (RuntimeStep (Is (rApplyOrd ord alt es)) (RSCase ready l))
        Nothing -> Nothing
    Just (NextField (Is fs) st) -> Just (RuntimeStep (Is (RCase (RCon d i ord fs) alts)) (RSCaseScrut (RSConField st)))
    Nothing -> Nothing
runtimeStep (RCase e alts) = case runtimeStep e of
    Just (RuntimeStep (Is v) s) -> Just (RuntimeStep (Is (RCase v alts)) (RSCaseScrut s))
    Nothing -> Nothing
runtimeStep (RCaseR (RCon d i ord es) alts) = case scanFields runtimeObservation ord es of
    Just (AllReady ready) -> case lookupAt alts i of
        Just (Found alt l) -> Just (RuntimeStep (Is (RCoApp (rApplyOrd ord alt es))) (RSCaseR ready l))
        Nothing -> Nothing
    Just (NextField (Is fs) st) -> Just (RuntimeStep (Is (RCaseR (RCon d i ord fs) alts)) (RSCaseRScrut (RSConField st)))
    Nothing -> Nothing
runtimeStep (RCaseR e alts) = case runtimeStep e of
    Just (RuntimeStep (Is v) s) -> Just (RuntimeStep (Is (RCaseR v alts)) (RSCaseRScrut s))
    Nothing -> Nothing
runtimeStep (RLet e b) = Just (RuntimeStep (Is (substRTerm Zero e b)) RSLet)
runtimeStep (RFix b) = Just (RuntimeStep (Is (substRTerm Zero (RFix b) b)) RSFix)
runtimeStep (RCon d i ord es) = case scanFields runtimeObservation ord es of
    Just (NextField (Is fs) s) -> Just (RuntimeStep (Is (RCon d i ord fs)) (RSConField s))
    _ -> Nothing
runtimeStep (RVar _) = Nothing
runtimeStep (RLam _) = Nothing
runtimeStep (RBox _) = Nothing
runtimeStep (RCoLam _) = Nothing
runtimeStep (RLit _) = Nothing
runtimeStep RAbsurd = Nothing

-- | Return the selected successor in the runtime calculus.
rStepOf :: RTerm -> Maybe RTerm
rStepOf e = case runtimeStep e of
    Just (RuntimeStep (Is v) _) -> Just v
    Nothing -> Nothing

-- | Fuel-bounded runtime evaluator on erased terms.
evalRTerm :: Nat -> RTerm -> Maybe RTerm
evalRTerm Zero _ = Nothing
evalRTerm (Succ fuel) r = case rStepOf r of
    Nothing -> Just r
    Just r' -> evalRTerm fuel r'
