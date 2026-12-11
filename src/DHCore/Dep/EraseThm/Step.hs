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
    CastOperand (..),
    nominalOperand,
    representationalOperand,
    eraseLookup,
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
    subMultWeight (..),
    sizeSubWeight (..),
    headCastWeight (..),
    readyWeight,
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

import DHCore.Dep.Context (Is (..), Is2 (..), algKinds, lookupEntryUnique, lookupVal)
import DHCore.Dep.Ends (conPushTy (..), kpushEs (..), kpushKos (..), kpushNextEq (..), kpushParams (..), kpushXs (..), pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.EraseThm.Runtime
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftInstRTerm, shiftInstRTerms, shiftShiftRTerm, shiftSubstRTerm, substShiftRTerm, substSubstRTerm, substSubstRTerms)
import DHCore.Dep.Prim (PrimLit (..), PrimTy (..))
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (AlgDecl (..), AlgEq (..), Con (..), Decl (..), Found (..), LookupAlg (..), Slot (..), lookupAlgUnique, lookupAt, lookupUnique, slotOrder (..))
import DHCore.Dep.Step (CastRValue (..), LamValue (..), PrimFieldReduction (..), Step (..), Value (..), applyOrd (..), pushedParts (..), stepTarget (..))
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (RCoCoInst, RCoFunDom, RCoFunInst, RCoInst, RCoInstArr, RCoInstK, RCoRCoArrL, RCoRCoArrR, RCoRCoInst, RCoReplay, RCoSub, RCoSym, RCoTrans),
    Repl (..),
    SizeOrdEv (..),
    SizeSubEv (..),
    SlotTag (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    coerRepl (..),
    instSizeSubDelay (..),
    instTy (..),
    matchFlagTag (..),
    openPackArms (..),
    openPackBody (..),
    reflect (..),
    repRepl (..),
    replE (..),
    replSizeSub (..),
    shiftE (..),
    shiftEs (..),
    shiftRepl (..),
    shiftSizeSub (..),
    sizeOrdRepl (..),
    sizeSubRepl (..),
    substE (..),
    substEVar (..),
    substEs (..),
    substParams (..),
    substSizeSub (..),
    substSizeSubVar (..),
    substSubMultCo (..),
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
nominalOperand (TyCastSolo de _ _) = CastOperand de
nominalOperand (TyCastPrim de _) = CastOperand de

representationalOperand :: HasType sig g (ECastR e co) t -> CastOperand sig g e
representationalOperand (TyCastR de _ _) = CastOperand de
representationalOperand (TyCastRSolo de _ _) = CastOperand de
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
eraseTerm (ELam _ _ _ b) = RLam (eraseTerm b)
eraseTerm (ELamR _ _ _ _ b) = RLam (eraseTerm b)
eraseTerm (ESolo e) = eraseNativeSolo (eraseTerm e)
eraseTerm (ECaseSolo producer arm) = RApp (eraseTerm producer) (eraseTerm arm)
eraseTerm (EIntAdd w f e) = RIntAdd w (eraseTerm f) (eraseTerm e)
eraseTerm (EApp f e) = RApp (eraseTerm f) (eraseTerm e)
eraseTerm (ETLam _ _ b) = RBox (eraseTerm b)
eraseTerm (ETApp e _) = RUnbox (eraseTerm e)
eraseTerm (ECoLam _ _ b) = RCoLam (eraseTerm b)
eraseTerm (ECoLamR _ _ b) = RCoLam (eraseTerm b)
eraseTerm (ECoApp f _) = RCoApp (eraseTerm f)
eraseTerm (ECoAppR f _) = RCoApp (eraseTerm f)
eraseTerm (ECast e _) = eraseTerm e
eraseTerm (ECastR e _) = eraseTerm e
eraseTerm (ESubMult e _) = eraseTerm e
eraseTerm (ELit l) = RLit l
eraseTerm (EMatch m) = RCon Zero (matchFlagTag m) [] []
eraseTerm EMultOne = RCon Zero (Succ (Succ Zero)) [] []
eraseTerm EMultMany = RCon Zero (Succ (Succ (Succ Zero))) [] []
eraseTerm (EMultMul p q) = RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [eraseTerm p, eraseTerm q]
eraseTerm ESize0 = RCon Zero (Succ (Succ (Succ (Succ (Succ Zero))))) [] []
eraseTerm (ESizeUp i) = RCon Zero (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) [TagTm] [eraseTerm i]
eraseTerm (ESizeMax i j) = RCon Zero (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) [TagTm, TagTm] [eraseTerm i, eraseTerm j]
eraseTerm (ESizeFin i) = RCon Zero (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) [TagTm] [eraseTerm i]
eraseTerm ESizeInfty = RCon Zero (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) [] []
eraseTerm (EPack _ _ payload) = eraseTerm payload
eraseTerm (EObservedField _ cur _) = eraseTerm cur
eraseTerm (EPrivateField _ _ cur) = eraseTerm cur
eraseTerm (EUnpack _ _ p _ body) = RLet (eraseTerm p) (substRTerm (Succ Zero) RAbsurd (eraseTerm body))
eraseTerm (EObservedCase _ orig cur _ arms) = RCase (eraseTerm cur) (substRTerms Zero (eraseTerm orig) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
eraseTerm (EUnpackNested _ p _ arms) = RCase (eraseTerm p) (substRTerms Zero RAbsurd (substRTerms (Succ Zero) RAbsurd (eraseTerms arms)))
eraseTerm (EUnpackCase _ p _ arms) = RCase (eraseTerm p) (substRTerms Zero RAbsurd (eraseTerms arms))
eraseTerm (EUnpackPack _ _ _ payload body) =
    RLet (eraseTerm payload) (substRTerm (Succ Zero) RAbsurd (eraseTerm body))
eraseTerm (ECon d i _ ord _ _ es) = RCon (Succ d) i ord (eraseTerms es)
eraseTerm (ECaseMatch e _ m u) = RCase (eraseTerm e) [eraseTerm m, eraseTerm u]
eraseTerm (ECaseLit e _ keys arms def) = RCaseLit (eraseTerm e) keys (eraseTerms arms) (eraseTerm def)
eraseTerm (ECase _ e _ alts) = RCase (eraseTerm e) (eraseTerms alts)
eraseTerm (ECaseR _ _ e _ _ alts) = RCaseR (eraseTerm e) (eraseTerms alts)
eraseTerm (ELet _ _ e b) = RLet (eraseTerm e) (eraseTerm b)
eraseTerm (EFix _ e) = RFix (eraseTerm e)
eraseTerm (ETy _) = RAbsurd
eraseTerm (EAbsurd _ _) = RAbsurd
eraseTerm (ESizeOrdLam _ b) = RCoLam (eraseTerm b)
eraseTerm (ESizeSubLam _ _ b) = RCoLam (eraseTerm b)
eraseTerm (ESizeOrdApp f _) = RCoApp (eraseTerm f)
eraseTerm (ESizeSubApp f _) = RCoApp (eraseTerm f)
eraseTerm (EDelay _ _ _ body) = RBox (shiftRTerm Zero (eraseTerm body))
eraseTerm (EForce _ _ d) = RCoApp (RUnbox (RUnbox (eraseTerm d)))
eraseTerm (ECoerceSize e _) = eraseTerm e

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
    RSIntAddLeft :: RStep a a' -> RStep (RIntAdd w a b) (RIntAdd w a' b)
    RSIntAddRight :: RStep b b' -> RStep (RIntAdd w (RLit (LInt n)) b) (RIntAdd w (RLit (LInt n)) b')
    RSIntAddValues :: RStep (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) (RLit (LInt (addMachineInt w a b)))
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
    forall sig g q k a cs ts r.
    foreach (w :: Ty) (suspended :: Expr) (arms :: List Expr) ->
    AltsOk sig (ETerm a : EType k : g) q arms cs ts r ->
    eraseTerms (substEs Zero (termRepl suspended) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
        :~: substRTerms Zero (eraseTerm suspended) (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))
eraseObservedArms _ _ [] AltsNil = Refl
eraseObservedArms w s (e : es) (AltsCons _ d ds) = case eraseOpenPack w s e d of
    RSLet -> case eraseObservedArms w s es ds of Refl -> Refl

-- | Advance an irrelevance witness under one additional binder.
atIrrelStep :: AtIrrel g c -> AtIrrel (ent : g) (Succ c)
atIrrelStep (AtIrrelType l) = AtIrrelType (EThere l)
atIrrelStep (AtIrrelCoer l) = AtIrrelCoer (EThere l)
atIrrelStep (AtIrrelRep l) = AtIrrelRep (EThere l)

-- | Erasure commutes with shifting on expressions.
eraseShift :: foreach (c :: Nat) (e :: Expr) -> eraseTerm (shiftE c e) :~: shiftRTerm c (eraseTerm e)
eraseShift _ (EVar _) = Refl
eraseShift c (ELam _ _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ELamR _ _ _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ESolo e) = case eraseShift c e of
    Refl -> case shiftShiftRTerm (LEZero :: LE Zero c) (eraseTerm e) of Refl -> Refl
eraseShift c (ECaseSolo e arm) = case eraseShift c e of
    Refl -> case eraseShift c arm of Refl -> Refl
eraseShift c (EIntAdd _ f e) = case eraseShift c f of
    Refl -> case eraseShift c e of Refl -> Refl
eraseShift c (EApp f e) = case eraseShift c f of
    Refl -> case eraseShift c e of Refl -> Refl
eraseShift c (ETLam _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ETApp e _) = case eraseShift c e of Refl -> Refl
eraseShift c (ECoLam _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ECoLamR _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ECoApp f _) = case eraseShift c f of Refl -> Refl
eraseShift c (ECoAppR f _) = case eraseShift c f of Refl -> Refl
eraseShift c (ECast e _) = eraseShift c e
eraseShift c (ECastR e _) = eraseShift c e
eraseShift c (ESubMult e _) = eraseShift c e
eraseShift _ (EMatch _) = Refl
eraseShift _ EMultOne = Refl
eraseShift _ EMultMany = Refl
eraseShift c (EMultMul p q) = case eraseShift c p of
    Refl -> case eraseShift c q of Refl -> Refl
eraseShift _ ESize0 = Refl
eraseShift c (ESizeUp i) = case eraseShift c i of Refl -> Refl
eraseShift c (ESizeMax i j) = case eraseShift c i of
    Refl -> case eraseShift c j of Refl -> Refl
eraseShift c (ESizeFin i) = case eraseShift c i of Refl -> Refl
eraseShift _ ESizeInfty = Refl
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
eraseShift c (EUnpack _ _ payload _ body) = case eraseShift c payload of
    Refl -> case eraseShift (Succ (Succ c)) body of
        Refl -> case shiftInstRTerm (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd (eraseTerm body) of
            Refl -> Refl
eraseShift c (EUnpackPack _ _ _ payload body) = case eraseShift c payload of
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
eraseShift c (ECase _ e _ alts) = case eraseShift c e of
    Refl -> case eraseShiftEs c alts of Refl -> Refl
eraseShift c (ECaseR _ _ e _ _ alts) = case eraseShift c e of
    Refl -> case eraseShiftEs c alts of Refl -> Refl
eraseShift c (ELet _ _ e b) = case eraseShift c e of
    Refl -> case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (EFix _ e) = case eraseShift (Succ c) e of Refl -> Refl
eraseShift _ (ETy _) = Refl
eraseShift _ (EAbsurd _ _) = Refl
eraseShift c (ESizeOrdLam _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ESizeSubLam _ _ b) = case eraseShift (Succ c) b of Refl -> Refl
eraseShift c (ESizeOrdApp f _) = case eraseShift c f of Refl -> Refl
eraseShift c (ESizeSubApp f _) = case eraseShift c f of Refl -> Refl
eraseShift c (EDelay _ _ _ body) = case eraseShift c body of
    Refl -> case shiftShiftRTerm (LEZero :: LE Zero c) (eraseTerm body) of Refl -> Refl
eraseShift c (EForce _ _ d) = case eraseShift c d of Refl -> Refl
eraseShift c (ECoerceSize e _) = eraseShift c e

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
eraseSubst c (Repl rt rc re) (ELam _ _ _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c (Repl rt rc re) (ELamR _ _ _ _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c r (ESolo e) = case eraseSubst c r e of
    Refl -> case shiftSubstRTerm Zero c LEZero (eraseTerm (replE r)) (eraseTerm e) of Refl -> Refl
eraseSubst c r (ECaseSolo e arm) = case eraseSubst c r e of
    Refl -> case eraseSubst c r arm of Refl -> Refl
eraseSubst c r (EIntAdd _ f e) = case eraseSubst c r f of
    Refl -> case eraseSubst c r e of Refl -> Refl
eraseSubst c r (EApp f e) = case eraseSubst c r f of
    Refl -> case eraseSubst c r e of Refl -> Refl
eraseSubst c (Repl rt rc re) (ETLam _ _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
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
eraseSubst c r (ESubMult e _) = eraseSubst c r e
eraseSubst _ _ (EMatch _) = Refl
eraseSubst _ _ EMultOne = Refl
eraseSubst _ _ EMultMany = Refl
eraseSubst c r (EMultMul p q) = case eraseSubst c r p of
    Refl -> case eraseSubst c r q of Refl -> Refl
eraseSubst _ _ ESize0 = Refl
eraseSubst c r (ESizeUp i) = case eraseSubst c r i of Refl -> Refl
eraseSubst c r (ESizeMax i j) = case eraseSubst c r i of
    Refl -> case eraseSubst c r j of Refl -> Refl
eraseSubst c r (ESizeFin i) = case eraseSubst c r i of Refl -> Refl
eraseSubst _ _ ESizeInfty = Refl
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
eraseSubst c (Repl rt rc re) (EUnpack _ _ payload _ body) = case eraseSubst c (Repl rt rc re) payload of
    Refl -> case eraseSubst (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (Repl rt rc re))) body of
        Refl -> case eraseShift Zero (shiftE Zero re) of
            Refl -> case eraseShift Zero re of
                Refl -> case shiftShiftRTerm (LEZero :: LE Zero Zero) (eraseTerm re) of
                    Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero (eraseTerm re)) RAbsurd (eraseTerm body) of
                        Refl -> Refl
eraseSubst c (Repl rt rc re) (EUnpackPack _ _ _ payload body) = case eraseSubst c (Repl rt rc re) payload of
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
eraseSubst c r (ECase _ e _ alts) = case eraseSubst c r e of
    Refl -> case eraseSubstEs c r alts of Refl -> Refl
eraseSubst c r (ECaseR _ _ e _ _ alts) = case eraseSubst c r e of
    Refl -> case eraseSubstEs c r alts of Refl -> Refl
eraseSubst c (Repl rt rc re) (ELet _ _ e b) = case eraseSubst c (Repl rt rc re) e of
    Refl -> case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
        Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c (Repl rt rc re) (EFix _ e) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) e of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst _ _ (ETy _) = Refl
eraseSubst _ _ (EAbsurd _ _) = Refl
eraseSubst c (Repl rt rc re) (ESizeOrdLam _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c (Repl rt rc re) (ESizeSubLam _ _ b) = case eraseSubst (Succ c) (shiftRepl Zero (Repl rt rc re)) b of
    Refl -> case eraseShift Zero re of Refl -> Refl
eraseSubst c r (ESizeOrdApp f _) = case eraseSubst c r f of Refl -> Refl
eraseSubst c r (ESizeSubApp f _) = case eraseSubst c r f of Refl -> Refl
eraseSubst c r@(Repl _ _ re) (EDelay _ _ _ body) = case eraseSubst c r body of
    Refl -> case shiftSubstRTerm Zero c LEZero (eraseTerm re) (eraseTerm body) of Refl -> Refl
eraseSubst c r (EForce _ _ d) = case eraseSubst c r d of Refl -> Refl
eraseSubst c r (ECoerceSize e _) = eraseSubst c r e

-- | Erasure commutes with substitution on lists of expressions.
eraseSubstEs ::
    foreach (c :: Nat) (r :: Repl) (es :: List Expr) ->
    eraseTerms (substEs c r es) :~: substRTerms c (eraseTerm (replE r)) (eraseTerms es)
eraseSubstEs _ _ [] = Refl
eraseSubstEs c r (e : es) = case eraseSubst c r e of
    Refl -> case eraseSubstEs c r es of Refl -> Refl

-- | Pushing a nominal cast via @build_kpush_co@ into well-typed constructor fields does not change their erased terms.
eraseKPushEs ::
    forall sig g ts.
    foreach (slots :: List Slot) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    eraseTerms (kpushEs slots c xs kos es) :~: eraseTerms es
eraseKPushEs [] _ _ _ _ SlotsNil = Refl
eraseKPushEs (SEx (KUnboxed _) : slots) c (x : xs) kos es (SlotsEx _ rest) =
    eraseKPushEs slots (CoInst c (CoRefl x)) xs kos es rest
eraseKPushEs (SEx KType : slots) c (x : xs) kos es (SlotsEx _ rest) =
    eraseKPushEs slots (CoInst c (CoRefl x)) xs kos es rest
eraseKPushEs (SEx (KTy _) : slots) c (x : xs) kos es (SlotsEx _ rest) =
    eraseKPushEs slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es rest
eraseKPushEs (SEx (KFun _ _ _) : slots) c (x : xs) kos es (SlotsEx _ rest) =
    eraseKPushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es rest
eraseKPushEs (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es (SlotsEx _ rest) =
    eraseKPushEs slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es rest
eraseKPushEs (SEq _ : slots) c xs (ko : kos) es (SlotsEq _ rest) =
    eraseKPushEs slots (kpushNextEq c ko) xs kos es rest
eraseKPushEs (SEqR _ : slots) c xs (_ : kos) es (SlotsEqR _ rest) =
    eraseKPushEs slots (CoCod (CoCod c)) xs kos es rest
eraseKPushEs (SPrimField _ : slots) c xs kos (_ : es) (SlotsPrim _ rest) =
    case eraseKPushEs slots c xs kos es rest of Refl -> Refl
eraseKPushEs (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es (SlotsSizeOrd _ rest) =
    eraseKPushEs slots (CoSizeArrCod c) xs kos es rest
eraseKPushEs (SField _ _ : slots) c xs kos (e : es) (SlotsField _ rest) =
    case eraseKPushEs slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es rest of Refl -> Refl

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
erasePushEsOrdR (SEx (KCoFun _ _ _) : slots) j rco xs0 k kos es kos0 es0 (SlotsEx _ rest) =
    erasePushEsOrdR slots j rco xs0 (Succ k) kos es kos0 es0 rest
erasePushEsOrdR (SEq _ : slots) j rco xs0 k kos es kos0 es0 (SlotsEq _ rest) = case kos of
    _ : kos' -> erasePushEsOrdR slots j rco xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrdR (SEqR _ : slots) j rco xs0 k kos es kos0 es0 (SlotsEqR _ rest) = case kos of
    _ : kos' -> erasePushEsOrdR slots j rco xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrdR (SPrimField _ : slots) j rco xs0 k kos es kos0 es0 (SlotsPrim _ rest) = case es of
    _ : es' -> case erasePushEsOrdR slots j rco xs0 (Succ k) kos es' kos0 es0 rest of Refl -> Refl
erasePushEsOrdR (SSizeOrd _ _ _ _ : slots) j rco xs0 k kos es kos0 es0 (SlotsSizeOrd _ rest) = case kos of
    _ : kos' -> erasePushEsOrdR slots j rco xs0 (Succ (Succ k)) kos' es kos0 es0 rest
erasePushEsOrdR (SField _ _ : slots) j rco xs0 k kos es kos0 es0 (SlotsField _ rest) = case es of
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
eraseApplyOrd (SEx (KCoFun _ _ _) : slots) alt (x : xs) kos es (SlotsEx _ rest) =
    eraseApplyOrd slots (ETApp alt x) xs kos es rest
eraseApplyOrd (SEq _ : slots) alt xs (RANom ko : kos) es (SlotsEq _ rest) =
    eraseApplyOrd slots (ECoApp alt ko) xs kos es rest
eraseApplyOrd (SEqR _ : slots) alt xs (RARep ko : kos) es (SlotsEqR _ rest) =
    eraseApplyOrd slots (ECoAppR alt ko) xs kos es rest
eraseApplyOrd (SPrimField _ : slots) alt xs kos (e : es) (SlotsPrim _ rest) = case eraseShift Zero e of
    Refl -> eraseApplyOrd slots (EApp alt (ELam ModeP TMultMany TMatchability (shiftE Zero e))) xs kos es rest
eraseApplyOrd (SSizeOrd _ _ _ _ : slots) alt xs (RASizeOrd ev : kos) es (SlotsSizeOrd _ rest) =
    eraseApplyOrd slots (ESizeOrdApp alt ev) xs kos es rest
eraseApplyOrd (SField _ _ : slots) alt xs kos (e : es) (SlotsField _ rest) =
    eraseApplyOrd slots (EApp alt e) xs kos es rest

-- | The slots of a constructor looked up in a signature, as a retained value.
conSlotsVal :: forall d ks cs j slots. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Lookup cs j (MkCon slots) -> Is slots
conSlotsVal sig (LookupAlg ld alg) lc = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs' -> case lookupVal cs' lc of
                Is con -> case con of
                    MkCon slots' -> Is slots'
        AlgCo -> case decl of
            MkCoDecl _ cs' -> case lookupVal cs' lc of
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
irrelSubst c s (ELam _ _ _ b) ai (TyLam _ _ db _) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ELamR _ _ _ _ b) ai (TyLamR _ _ _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ESolo e) ai (TySolo _ de) =
    case shiftSubstRTerm Zero c LEZero s (eraseTerm e) of
        Refl -> case shiftSubstRTerm Zero c LEZero RAbsurd (eraseTerm e) of
            Refl -> case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (ECaseSolo producer arm) ai (TyCaseSolo _ dp da _) =
    case irrelSubst c s producer ai dp of
        Refl -> case irrelSubst c s arm ai da of Refl -> Refl
irrelSubst c s (EIntAdd _ f e) ai (TyIntAdd df de) =
    case irrelSubst c s f ai df of
        Refl -> case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (EApp f e) ai (TyApp df de) =
    case irrelSubst c s f ai df of
        Refl -> case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (EApp f e) ai (TyAppR df de) =
    case irrelSubst c s f ai df of
        Refl -> case irrelSubst c s e ai de of Refl -> Refl
irrelSubst c s (ETLam _ _ b) ai (TyTLam _ _ db) =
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
irrelSubst c s (ECast e _) ai (TyCastSolo de _ _) = irrelSubst c s e ai de
irrelSubst c s (ECastR e _) ai (TyCastRSolo de _ _) = irrelSubst c s e ai de
irrelSubst c s (ECast e _) ai (TyCastPrim de _) = irrelSubst c s e ai de
irrelSubst c s (ECast e _) ai (TyCast de _ _) = irrelSubst c s e ai de
irrelSubst c s (ECastR e _) ai (TyCastRPrim de _) = irrelSubst c s e ai de
irrelSubst c s (ECastR e _) ai (TyCastR de _ _) = irrelSubst c s e ai de
irrelSubst c s (ESubMult e _) ai (TySubMult de _) = irrelSubst c s e ai de
irrelSubst _ _ (EMatch _) _ TyMatch = Refl
irrelSubst _ _ EMultOne _ TyMultOne = Refl
irrelSubst _ _ EMultMany _ TyMultMany = Refl
irrelSubst c s (EMultMul p q) ai (TyMultMul dp dq) =
    case irrelSubst c s p ai dp of
        Refl -> case irrelSubst c s q ai dq of Refl -> Refl
irrelSubst _ _ ESize0 _ TySize0 = Refl
irrelSubst c s (ESizeUp i) ai (TySizeUp di) =
    case irrelSubst c s i ai di of Refl -> Refl
irrelSubst c s (ESizeMax i j) ai (TySizeMax di dj) =
    case irrelSubst c s i ai di of
        Refl -> case irrelSubst c s j ai dj of Refl -> Refl
irrelSubst c s (ESizeFin i) ai (TySizeFin di) =
    case irrelSubst c s i ai di of Refl -> Refl
irrelSubst _ _ ESizeInfty _ TySizeInfty = Refl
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
irrelSubst c s (EUnpack _ _ payload _ body) ai (TyUnpack _ _ _ dp db) = case irrelSubst c s payload ai dp of
    Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) (shiftRTerm Zero s) RAbsurd (eraseTerm body) of
        Refl -> case substSubstRTerm (Succ Zero) (Succ c) (LESucc LEZero) RAbsurd RAbsurd (eraseTerm body) of
            Refl -> case irrelSubst (Succ (Succ c)) (shiftRTerm (Succ Zero) (shiftRTerm Zero s)) body (atIrrelStep (atIrrelStep ai)) db of
                Refl -> Refl
irrelSubst c s (EUnpackPack _ _ _ payload body) ai (TyUnpackPack _ _ (TyPack _ _ dp) db) = case irrelSubst c s payload ai dp of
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
irrelSubst c s (ECase _ e _ alts) ai (TyCase _ de _ _ _ ok) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubstAlts c s alts ai ok of Refl -> Refl
irrelSubst c s (ECaseR _ _ e _ _ alts) ai (TyCaseR _ de _ _ _ _ _ ok) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubstAltsR c s alts ai ok of Refl -> Refl
irrelSubst c s (ELet _ _ e b) ai (TyLet _ _ de db _ _) =
    case irrelSubst c s e ai de of
        Refl -> case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (EFix _ e) ai (TyFix _ de) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) e (atIrrelStep ai) de of Refl -> Refl
irrelSubst _ _ (EAbsurd _ _) _ TyAbsurd{} = Refl
irrelSubst _ _ (ETy _) _ d = case d of {}
irrelSubst c s (ESizeOrdLam _ b) ai (TySizeOrdLam _ _ _ _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ESizeSubLam _ _ b) ai (TySizeSubLam _ _ _ _ db) =
    case irrelSubst (Succ c) (shiftRTerm Zero s) b (atIrrelStep ai) db of Refl -> Refl
irrelSubst c s (ESizeOrdApp f _) ai (TySizeOrdApp df _) =
    case irrelSubst c s f ai df of Refl -> Refl
irrelSubst c s (ESizeSubApp f _) ai (TySizeSubApp df _) =
    case irrelSubst c s f ai df of Refl -> Refl
irrelSubst c s (EDelay _ _ _ body) ai (TyDelay _ _ db) =
    case shiftSubstRTerm Zero c LEZero s (eraseTerm body) of
        Refl -> case shiftSubstRTerm Zero c LEZero RAbsurd (eraseTerm body) of
            Refl -> case irrelSubst c s body ai db of Refl -> Refl
irrelSubst c s (EForce _ _ d) ai (TyForce dd _ _) =
    case irrelSubst c s d ai dd of Refl -> Refl
irrelSubst c s (ECoerceSize e _) ai (TyCoerceSize de _) =
    irrelSubst c s e ai de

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
irrelSubstSlots c s es ai (SlotsSizeOrd _ rest) = irrelSubstSlots c s es ai rest

-- | Irrelevance on ordinary match alternatives.
irrelSubstAlts ::
    forall sig g q cs ts r.
    foreach (c :: Nat) (s :: RTerm) (alts :: List Expr) ->
    AtIrrel g c ->
    AltsOk sig g q alts cs ts r ->
    substRTerms c s (eraseTerms alts) :~: substRTerms c RAbsurd (eraseTerms alts)
irrelSubstAlts _ _ [] _ AltsNil = Refl
irrelSubstAlts c s (a : as) ai (AltsCons _ da rest) =
    case irrelSubst c s a ai da of
        Refl -> case irrelSubstAlts c s as ai rest of Refl -> Refl

-- | Irrelevance on retained match alternatives.
irrelSubstAltsR ::
    forall sig g q cs ts ix d j0 r.
    foreach (c :: Nat) (s :: RTerm) (alts :: List Expr) ->
    AtIrrel g c ->
    AltsROk sig g q alts cs ts ix d j0 r ->
    substRTerms c s (eraseTerms alts) :~: substRTerms c RAbsurd (eraseTerms alts)
irrelSubstAltsR _ _ [] _ AltsRNil = Refl
irrelSubstAltsR c s (a : as) ai (AltsRCons _ _ da rest) =
    case irrelSubst c s a ai da of
        Refl -> case irrelSubstAltsR c s as ai rest of Refl -> Refl

-- | Values of the typed kernel erase to runtime values.
eraseValue :: Value sig g v -> RValue (eraseTerm v)
eraseValue VLam = RVLam
eraseValue VLamR = RVLam
eraseValue VTLam = RVBox
eraseValue VCoLam = RVCoLam
eraseValue VCoLamR = RVCoLam
eraseValue VMatch = RVCon ReadyEnd
eraseValue VMultOne = RVCon ReadyEnd
eraseValue VMultMany = RVCon ReadyEnd
eraseValue VMultMul = RVCon (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))
eraseValue VSize0 = RVCon ReadyEnd
eraseValue VSizeUp = RVCon (ReadyLazy LazyTm ReadyEnd)
eraseValue VSizeMax = RVCon (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))
eraseValue VSizeFin = RVCon (ReadyLazy LazyTm ReadyEnd)
eraseValue VSizeInfty = RVCon ReadyEnd
eraseValue VSizeOrdLam = RVCoLam
eraseValue VSizeSubLam = RVCoLam
eraseValue VDelay = RVBox
eraseValue (VCoerceSize _ vv) = eraseValue vv
eraseValue (VSubMult _ vv) = eraseValue vv
eraseValue (VCastR CRVMatch) = RVCon ReadyEnd
eraseValue (VCastR CRVMultOne) = RVCon ReadyEnd
eraseValue (VCastR CRVMultMany) = RVCon ReadyEnd
eraseValue (VCastR CRVMultMul) = RVCon (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))
eraseValue (VCastR CRVSize0) = RVCon ReadyEnd
eraseValue (VCastR CRVSizeUp) = RVCon (ReadyLazy LazyTm ReadyEnd)
eraseValue (VCastR CRVSizeMax) = RVCon (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd))
eraseValue (VCastR CRVSizeFin) = RVCon (ReadyLazy LazyTm ReadyEnd)
eraseValue (VCastR CRVSizeInfty) = RVCon ReadyEnd
eraseValue (VCastR CRVDelay) = RVBox
eraseValue (VCastR (CRVCoerceSize _ vv)) = eraseValue vv
eraseValue (VCastR (CRVSubMult _ vv)) = eraseValue vv
eraseValue VSolo = RVLam
eraseValue VLit = RVLit
eraseValue (VCon ready) = RVCon (eraseReady ready)
eraseValue (VPack vp) = eraseValue vp
eraseValue (VCastR CRVSolo) = RVLam
eraseValue (VCastR CRVLit) = RVLit
eraseValue (VCastR (CRVPack vp)) = eraseValue vp
eraseValue (VCastR (CRVLam LVLam)) = RVLam
eraseValue (VCastR (CRVLam LVLamR)) = RVLam
eraseValue (VCastR (CRVLam LVTLam)) = RVBox
eraseValue (VCastR (CRVLam LVCoLam)) = RVCoLam
eraseValue (VCastR (CRVLam LVCoLamR)) = RVCoLam
eraseValue (VCastR (CRVLam LVSizeOrdLam)) = RVCoLam
eraseValue (VCastR (CRVLam LVSizeSubLam)) = RVCoLam
eraseValue (VCastR (CRVNew ready _ _ _)) = RVCon (eraseReady ready)
eraseValue (VCastR (CRVCast ready _ _)) = RVCon (eraseReady ready)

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
rStepUnique (RSIntAddLeft s) (RSIntAddLeft t) = case rStepUnique s t of Refl -> Refl
rStepUnique (RSIntAddRight s) (RSIntAddRight t) = case rStepUnique s t of Refl -> Refl
rStepUnique (RSIntAddLeft s) (RSIntAddRight _) = case rValueNoStep RVLit s of {}
rStepUnique (RSIntAddRight _) (RSIntAddLeft s) = case rValueNoStep RVLit s of {}
rStepUnique (RSIntAddLeft s) RSIntAddValues = case rValueNoStep RVLit s of {}
rStepUnique RSIntAddValues (RSIntAddLeft s) = case rValueNoStep RVLit s of {}
rStepUnique (RSIntAddRight s) RSIntAddValues = case rValueNoStep RVLit s of {}
rStepUnique RSIntAddValues (RSIntAddRight s) = case rValueNoStep RVLit s of {}
rStepUnique RSIntAddValues RSIntAddValues = Refl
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

-- | Associativity of natural addition.
plusAssoc :: foreach (a :: Nat) (b :: Nat) (c :: Nat) -> plus (plus a b) c :~: plus a (plus b c)
plusAssoc Zero _ _ = Refl
plusAssoc (Succ a) b c = case plusAssoc a b c of Refl -> Refl

-- | Right successor law for natural addition.
plusSuccR :: foreach (a :: Nat) (b :: Nat) -> plus a (Succ b) :~: Succ (plus a b)
plusSuccR Zero _ = Refl
plusSuccR (Succ a) b = case plusSuccR a b of Refl -> Refl

-- | Left monotonicity of addition for '<'.
addLtL :: foreach (k :: Nat) -> LTNat a b -> LTNat (plus k a) (plus k b)
addLtL Zero lt = lt
addLtL (Succ k) lt = LESucc (addLtL k lt)

-- | Doubling distributes over addition.
doublePlus :: foreach (a :: Nat) (b :: Nat) -> doubleNat (plus a b) :~: plus (doubleNat a) (doubleNat b)
doublePlus Zero _ = Refl
doublePlus (Succ a) b = case doublePlus a b of Refl -> Refl

leStepR :: LE a b -> LE a (Succ b)
leStepR LEZero = LEZero
leStepR (LESucc p) = LESucc (leStepR p)

leRefl :: foreach (n :: Nat) -> LE n n
leRefl Zero = LEZero
leRefl (Succ n) = LESucc (leRefl n)

leDouble :: foreach (n :: Nat) -> LE n (doubleNat n)
leDouble Zero = LEZero
leDouble (Succ n) = LESucc (leStepR (leDouble n))

lePlusLeft :: foreach (b :: Nat) (c :: Nat) -> LE c (plus b c)
lePlusLeft Zero c = leRefl c
lePlusLeft (Succ b) c = leStepR (lePlusLeft b c)

lePlusRight :: foreach (a :: Nat) (b :: Nat) (c :: Nat) -> LE a b -> LE (plus a c) (plus b c)
lePlusRight Zero b c LEZero = lePlusLeft b c
lePlusRight (Succ a) (Succ b) c (LESucc p) = LESucc (lePlusRight a b c p)

-- | Positive weight of a directed sub-multiplicity coercion for administrative termination.
subMultWeight :: SubMultCo -> Nat
subMultWeight (SMCoRefl _) = Succ Zero
subMultWeight (SMCoOne _ _ _ _ _) = Succ Zero
subMultWeight (SMCoArr _ _ _ _ sc2) = Succ (subMultWeight sc2)
subMultWeight (SMCoAll _ _ _ sc) = Succ (subMultWeight sc)
subMultWeight (SMCoPi _ _ _ _ sc) = Succ (subMultWeight sc)
subMultWeight (SMCoTrans c1 c2) = Succ (plus (subMultWeight c2) (subMultWeight c1))

-- | Substitution preserves 'subMultWeight'.
subMultWeightSubst :: foreach (c :: Nat) (r :: Repl) (sc :: SubMultCo) -> subMultWeight (substSubMultCo c r sc) :~: subMultWeight sc
subMultWeightSubst _ _ (SMCoRefl _) = Refl
subMultWeightSubst _ _ (SMCoOne _ _ _ _ _) = Refl
subMultWeightSubst c r (SMCoArr _ _ _ _ sc2) = case subMultWeightSubst c r sc2 of Refl -> Refl
subMultWeightSubst c r (SMCoAll _ _ _ sc) = case subMultWeightSubst (Succ c) (shiftRepl Zero r) sc of Refl -> Refl
subMultWeightSubst c r (SMCoPi _ _ _ _ sc) = case subMultWeightSubst (Succ c) (shiftRepl Zero r) sc of Refl -> Refl
subMultWeightSubst c r (SMCoTrans c1 c2) = case subMultWeightSubst c r c1 of
    Refl -> case subMultWeightSubst c r c2 of Refl -> Refl

-- | Pushing an atomic 'SubMultCo' out of a doubling head strictly decreases weight.
subMultPushLT ::
    foreach (k :: Nat) (w :: Nat) ->
    LTNat (plus k (doubleNat w)) (Succ (Succ (doubleNat (plus k w))))
subMultPushLT k w = case doublePlus k w of
    Refl -> LESucc (leStepR (lePlusRight k (doubleNat k) (doubleNat w) (leDouble k)))

-- | Positive weight of a sized-subtyping coercion for administrative termination.
sizeSubWeight :: SizeSubEv -> Nat
sizeSubWeight (SSubVar _) = Succ Zero
sizeSubWeight (SubRefl _) = Succ Zero
sizeSubWeight (SubTrans s1 s2) = Succ (plus (sizeSubWeight s2) (sizeSubWeight s1))
sizeSubWeight (SubCast sc _) = Succ (Succ (Succ (Succ (Succ (sizeSubWeight sc)))))
sizeSubWeight (SubFun _ _ _ _ s2) = Succ (sizeSubWeight s2)
sizeSubWeight (SubDelay _ _ _ _ _ _ pw) = Succ (sizeSubWeight pw)

-- | Shifting preserves 'sizeSubWeight'.
sizeSubWeightShift :: foreach (c :: Nat) (sc :: SizeSubEv) -> sizeSubWeight (shiftSizeSub c sc) :~: sizeSubWeight sc
sizeSubWeightShift _ (SSubVar _) = Refl
sizeSubWeightShift _ (SubRefl _) = Refl
sizeSubWeightShift c (SubTrans s1 s2) = case sizeSubWeightShift c s1 of
    Refl -> case sizeSubWeightShift c s2 of Refl -> Refl
sizeSubWeightShift c (SubCast sc _) = case sizeSubWeightShift c sc of Refl -> Refl
sizeSubWeightShift c (SubFun _ _ _ _ s2) = case sizeSubWeightShift c s2 of Refl -> Refl
sizeSubWeightShift c (SubDelay _ _ _ _ _ _ pw) = case sizeSubWeightShift (Succ (Succ c)) pw of Refl -> Refl

-- | Substituting a unit-weight replacement preserves 'sizeSubWeight'.
sizeSubWeightSubst ::
    foreach (c :: Nat) (r :: Repl) (sc :: SizeSubEv) ->
    sizeSubWeight (replSizeSub r) :~: Succ Zero ->
    sizeSubWeight (substSizeSub c r sc) :~: sizeSubWeight sc
sizeSubWeightSubst c r (SSubVar x) eq = go (thick c x)
  where
    go :: foreach (m :: Maybe Nat) -> sizeSubWeight (substSizeSubVar r m) :~: Succ Zero
    go Nothing = eq
    go (Just _) = Refl
sizeSubWeightSubst _ _ (SubRefl _) _ = Refl
sizeSubWeightSubst c r (SubTrans s1 s2) eq = case sizeSubWeightSubst c r s1 eq of
    Refl -> case sizeSubWeightSubst c r s2 eq of Refl -> Refl
sizeSubWeightSubst c r (SubCast sc _) eq = case sizeSubWeightSubst c r sc eq of Refl -> Refl
sizeSubWeightSubst c r (SubFun _ _ _ _ s2) eq = case sizeSubWeightSubst c r s2 eq of Refl -> Refl
sizeSubWeightSubst c r (SubDelay _ _ _ _ _ _ pw) eq =
    case shiftReplWeight Zero r eq of
        eq1 -> case shiftReplWeight Zero (shiftRepl Zero r) eq1 of
            eq2 -> case sizeSubWeightSubst (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero r)) pw eq2 of Refl -> Refl
  where
    shiftReplWeight ::
        foreach (d :: Nat) (rep :: Repl) ->
        sizeSubWeight (replSizeSub rep) :~: Succ Zero ->
        sizeSubWeight (replSizeSub (shiftRepl d rep)) :~: Succ Zero
    shiftReplWeight d (Repl _ (RASizeSub ev) _) eq' = case sizeSubWeightShift d ev of Refl -> eq'
    shiftReplWeight _ (Repl _ (RANom _) _) _ = Refl
    shiftReplWeight _ (Repl _ (RARep _) _) _ = Refl
    shiftReplWeight _ (Repl _ (RAPhant _ _) _) _ = Refl
    shiftReplWeight _ (Repl _ (RASizeOrd _) _) _ = Refl

-- | Instantiating the pointwise witness of 'SubDelay' preserves 'sizeSubWeight'.
sizeSubWeightInstDelay ::
    foreach (pw :: SizeSubEv) (j :: Ty) (ev :: SizeOrdEv) ->
    sizeSubWeight (instSizeSubDelay pw j ev) :~: sizeSubWeight pw
sizeSubWeightInstDelay pw j ev =
    case sizeSubWeightSubst Zero (sizeOrdRepl ev) (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl j)) pw) Refl of
        Refl -> sizeSubWeightSubst (Succ Zero) (shiftRepl Zero (typeRepl j)) pw Refl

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
headCastWeight (ESubMult e sc) = plus (subMultWeight sc) (headCastWeight e)
headCastWeight (ECoerceSize e sc) = plus (sizeSubWeight sc) (headCastWeight e)
headCastWeight (EPack _ _ payload) = headCastWeight payload
headCastWeight (EApp f _) = doubleNat (headCastWeight f)
headCastWeight (ETApp e _) = doubleNat (headCastWeight e)
headCastWeight (ECoApp f _) = doubleNat (headCastWeight f)
headCastWeight (ECoAppR f _) = doubleNat (headCastWeight f)
headCastWeight (ESizeOrdApp f _) = doubleNat (headCastWeight f)
headCastWeight (ESizeSubApp f _) = doubleNat (headCastWeight f)
headCastWeight (EForce _ _ d) = doubleNat (headCastWeight d)
headCastWeight (ECon _ _ _ ord _ _ es) = fieldsWeight ord es
headCastWeight (ECaseMatch e _ _ _) = headCastWeight e
headCastWeight (ESolo _) = Zero
headCastWeight (ECaseSolo e _) = headCastWeight e
headCastWeight (EIntAdd _ a b) = plus (headCastWeight a) (headCastWeight b)
headCastWeight (ECaseLit e _ _ _ _) = headCastWeight e
headCastWeight (EObservedField _ cur _) = Succ (Succ (headCastWeight cur))
headCastWeight (EPrivateField _ _ cur) = Succ (Succ (headCastWeight cur))
headCastWeight (EObservedCase _ _ cur _ _) = Succ (headCastWeight cur)
headCastWeight (EUnpackNested _ p _ _) = Succ (Succ (headCastWeight p))
headCastWeight (EUnpackCase _ p _ _) = Succ (headCastWeight p)
headCastWeight (ECase _ e _ _) = headCastWeight e
headCastWeight (ECaseR _ _ e _ _ _) = headCastWeight e
headCastWeight _ = Zero

-- | Only demanded fields contribute to cast work below a constructor.
fieldsWeight :: List SlotTag -> List Expr -> Nat
fieldsWeight [] _ = Zero
fieldsWeight (TagTy : ord) es = fieldsWeight ord es
fieldsWeight (TagTyK : ord) es = fieldsWeight ord es
fieldsWeight (TagTyArr : ord) es = fieldsWeight ord es
fieldsWeight (TagCo : ord) es = fieldsWeight ord es
fieldsWeight (TagTm : ord) (_ : es) = fieldsWeight ord es
fieldsWeight (TagPrim : ord) (e : es) = plus (headCastWeight e) (fieldsWeight ord es)
fieldsWeight (TagTm : _) [] = Zero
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
pushEsOrdRReady (TagPrim : ord) j rco xs k kos (ELit _ : es) kos0 es0 (ReadyPrim r) = ReadyPrim (pushEsOrdRReady ord j rco xs (Succ k) kos es kos0 es0 r)

-- | Fixed primitive types retain their observed literals through a @build_kpush_co@ push.
kpushEsReady ::
    forall sig g ts.
    foreach (slots :: List Slot) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es ts ->
    FieldsReady ELit (slotOrder slots) es ->
    FieldsReady ELit (slotOrder slots) (kpushEs slots c xs kos es)
kpushEsReady [] _ _ _ _ SlotsNil ReadyEnd = ReadyEnd
kpushEsReady (SEx KType : slots) c (x : xs) kos es (SlotsEx _ rest) ready = case ready of
    ReadyErased EraseTy r -> ReadyErased EraseTy (kpushEsReady slots (CoInst c (CoRefl x)) xs kos es rest r)
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SEx (KUnboxed _) : slots) c (x : xs) kos es (SlotsEx _ rest) ready = case ready of
    ReadyErased EraseTy r -> ReadyErased EraseTy (kpushEsReady slots (CoInst c (CoRefl x)) xs kos es rest r)
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SEx (KTy _) : slots) c (x : xs) kos es (SlotsEx _ rest) ready = case ready of
    ReadyErased EraseTyK r -> ReadyErased EraseTyK (kpushEsReady slots (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c))))) xs kos es rest r)
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SEx (KFun _ _ _) : slots) c (x : xs) kos es (SlotsEx _ rest) ready = case ready of
    ReadyErased EraseTyArr r -> ReadyErased EraseTyArr (kpushEsReady slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es rest r)
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SEx (KCoFun _ _ _) : slots) c (x : xs) kos es (SlotsEx _ rest) ready = case ready of
    ReadyErased EraseTyArr r -> ReadyErased EraseTyArr (kpushEsReady slots (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c)))) xs kos es rest r)
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SEq _ : slots) c xs (ko : kos) es (SlotsEq _ rest) ready = case ready of
    ReadyErased EraseCo r -> ReadyErased EraseCo (kpushEsReady slots (kpushNextEq c ko) xs kos es rest r)
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SEqR _ : slots) c xs (_ : kos) es (SlotsEqR _ rest) ready = case ready of
    ReadyErased EraseCo r -> ReadyErased EraseCo (kpushEsReady slots (CoCod (CoCod c)) xs kos es rest r)
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SPrimField _ : slots) c xs kos (e : es) (SlotsPrim _ rest) ready = case ready of
    ReadyPrim r -> case e of
        ELit _ -> ReadyPrim (kpushEsReady slots c xs kos es rest r)
    ReadyErased er _ -> case er of {}
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SSizeOrd _ _ _ _ : slots) c xs (_ : kos) es (SlotsSizeOrd _ rest) ready = case ready of
    ReadyErased EraseCo r -> ReadyErased EraseCo (kpushEsReady slots (CoSizeArrCod c) xs kos es rest r)
    ReadyLazy lz _ -> case lz of {}
kpushEsReady (SField _ _ : slots) c xs kos (e : es) (SlotsField _ rest) ready = case ready of
    ReadyLazy LazyTm r -> ReadyLazy LazyTm (kpushEsReady slots (CoInstR c (CoGRefl (reflect e) (CoPiDom c))) xs kos es rest r)
    ReadyErased er _ -> case er of {}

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
    forall g1 g2 xs kos env fs.
    foreach (sig :: Sig) (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig g1 slots xs kos es env -> FieldStep ELit (PrimFieldReduction sig g2) (slotOrder slots) es fs -> SimFields (slotOrder slots) es fs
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
simFields sig (SEx (KCoFun _ _ _) : slots) es (SlotsEx _ rest) st = case simFields sig slots es rest (pastErased EraseTyArr st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseTyArr rs)
simFields sig (SEq _ : slots) es (SlotsEq _ rest) st = case simFields sig slots es rest (pastErased EraseCo st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseCo rs)
simFields sig (SEqR _ : slots) es (SlotsEqR _ rest) st = case simFields sig slots es rest (pastErased EraseCo st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseCo rs)
simFields sig (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd _ rest) st = case simFields sig slots es rest (pastErased EraseCo st) of
    FieldZero Refl lt -> FieldZero Refl lt
    FieldOne rs -> FieldOne (FieldPastErased EraseCo rs)
simFields sig (SField _ _ : slots) (_ : es) (SlotsField _ rest) st = case pastLazy LazyTm st of
    LazyTail q -> case simFields sig slots es rest q of
        FieldZero Refl lt -> FieldZero Refl lt
        FieldOne rs -> FieldOne (FieldPastLazy LazyTm rs)
simFields sig (SPrimField _ : slots) (e : es) (SlotsPrim de rest) st = case st of
    FieldHere (FieldReduces q) -> case eraseStepW sig e de q of
        SimZeroW Refl lt -> FieldZero Refl (addLtR (headCastWeight e) lt (fieldsWeight (slotOrder slots) es))
        SimOneW rs -> FieldOne (FieldHere rs)
    FieldHere (FieldDropsCast _) -> case e of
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
    forall g1 g2 a e'.
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig g1 e a ->
    Step sig g2 e e' ->
    SimStepW e e'
eraseStepW sig e d st = case st of
    SConField field -> case e of
        ECon _ _ _ _ _ _ es -> case d of
            TyCon ld lc _ ok -> case conSlotsVal sig ld lc of
                Is slots -> case simFields sig slots es ok field of
                    FieldZero Refl lt -> SimZeroW Refl lt
                    FieldOne rs -> SimOneW (RSConField rs)
    SBeta -> case e of
        EApp (ELam _ _ _ b) arg -> case eraseSubst Zero (termRepl arg) b of
            Refl -> SimOneW RSBeta
    SBetaR -> case e of
        EApp (ELamR _ _ _ _ b) arg -> case eraseSubst Zero (termRepl arg) b of
            Refl -> SimOneW RSBeta
    STBeta -> case e of
        ETApp (ETLam _ _ b) t -> case d of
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
    SCastCong _ st' -> case e of
        ECast e0 _ -> case nominalOperand d of
            CastOperand de -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (LESucc (LESucc lt))
                SimOneW rs -> SimOneW rs
    SCastLam _ -> case e of
        ECast v _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SCastMatch -> case e of
        ECast (EMatch _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastMultOne -> case e of
        ECast EMultOne _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastMultMany -> case e of
        ECast EMultMany _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastMultMul -> case e of
        ECast (EMultMul _ _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastSize0 -> case e of
        ECast ESize0 _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastSizeUp -> case e of
        ECast (ESizeUp _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastSizeMax -> case e of
        ECast (ESizeMax _ _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastSizeFin -> case e of
        ECast (ESizeFin _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastSizeInfty -> case e of
        ECast ESizeInfty _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastSubMult _ _ -> case e of
        ECast v _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SCastDelay -> case e of
        ECast (EDelay _ _ _ _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastCoerceSize _ _ -> case e of
        ECast v _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SCastSolo -> case e of
        ECast (ESolo _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastLit -> case e of
        ECast (ELit _) _ -> SimZeroW Refl (ltStep1 (Succ Zero))
    SCastPack _ -> case e of
        ECast (EPack _ _ payload) _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight payload)))
    SUnpack _ -> case e of EUnpack _ schema p _ body -> case d of TyUnpack _ _ _ _ db -> SimOneW (eraseOpenPack (THidden p) (EPrivateField schema p p) body db)
    SSuspendScrut st' -> case e of
        EPrivateField _ _ cur -> case d of
            TyPrivateField _ _ _ dq _ -> case eraseStepW sig cur dq st' of
                SimOneW rs -> SimOneW rs
                SimZeroW Refl lt -> SimZeroW Refl (LESucc (LESucc lt))
    SSuspendPack _ _ -> case e of EPrivateField _ _ (EPack _ _ field) -> SimZeroW Refl (ltStep1 (Succ (headCastWeight field)))
    SSuspendCast _ _ _ -> case e of EPrivateField _ _ (ECastR (EPack _ _ field) _) -> SimZeroW Refl (ltStep1 (Succ (Succ (headCastWeight field))))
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
    SObservedCast _ _ -> case e of
        EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR (EPack (TExists f k1 b1) w field) gamma) _ arms -> case d of
            TyObservedCase _ _ _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 b2 w field gamma of
                Is2 w2 _ -> case eraseObservedArms w2 (EObservedField schema orig cur) arms da of
                    Refl -> SimZeroW Refl (ltStep1 (Succ (headCastWeight field)))
    SObservedFieldPack _ -> case e of EObservedField _ (EPack _ _ field) _ -> SimZeroW Refl (ltStep2 (headCastWeight field))
    SObservedFieldCast _ _ -> case e of EObservedField _ (ECastR (EPack _ _ field) _) _ -> SimZeroW Refl (ltStep2 (Succ (headCastWeight field)))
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
    SNestedCast _ _ -> case e of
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
    SOpenCaseCast _ _ -> case e of
        EUnpackCase (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w payload) co) _ arms -> case d of
            TyUnpackCase _ _ _ _ _ _ _ da -> case pushedParts f k1 b1 k2 b2 w payload co of
                Is2 w2 _ -> case eraseSubstEs Zero (typeRepl w2) arms of
                    Refl -> case irrelSubstAlts Zero (eraseTerm (unreflect w2)) arms (AtIrrelType EHere) da of
                        Refl -> SimZeroW Refl (ltStep1 (Succ (headCastWeight payload)))
    SUnpackPack -> case e of
        EUnpackPack _ _ w payload body -> case d of
            TyUnpackPack _ _ _ db -> SimOneW (eraseOpenPack w payload body db)
    SPackCong st' -> case e of
        EPack _ _ payload -> case d of
            TyPack _ _ dp -> case eraseStepW sig payload dp st' of
                SimOneW rs -> SimOneW rs
                SimZeroW Refl lt -> SimZeroW Refl lt
    SCastCon ready _ _ -> case e of
        ECast v _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SPush ld lc ready _ _ -> case e of
        ECast (ECon _ _ _ _ xs kos es) co -> case nominalOperand d of
            CastOperand (TyCon ld' lc' _ slotsOk) -> case lookupAlgUnique ld ld' of
                AlgEq Refl Refl -> case lookupUnique lc lc' of
                    Refl -> case algKinds sig ld of
                        Is ks -> case conSlotsVal sig ld lc of
                            Is slots ->
                                let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                 in case eraseKPushEs slots c0 xs kos es slotsOk of
                                        Refl -> case readyWeight (slotOrder slots) es ready of
                                            Refl -> case readyWeight (slotOrder slots) (kpushEs slots c0 xs kos es) (kpushEsReady slots c0 xs kos es slotsOk ready) of
                                                Refl -> SimZeroW Refl (ltStep2 Zero)
    SCastTrans -> case e of
        ECast (ECast v _) _ -> SimZeroW Refl (ltStep2 (Succ (Succ (headCastWeight v))))
    SCastNomR -> case e of
        ECast (ECastR v _) _ -> SimZeroW Refl (ltStep2 (Succ (headCastWeight v)))
    SCastRCong _ st' -> case e of
        ECastR e0 _ -> case representationalOperand d of
            CastOperand de -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (LESucc lt)
                SimOneW rs -> SimOneW rs
    SCastRNom -> case e of
        ECastR (ECast v _) _ -> SimZeroW Refl (ltStep2 (Succ (headCastWeight v)))
    SCastRTrans -> case e of
        ECastR (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (headCastWeight v)))
    SPushRCon ready _ _ -> case e of
        ECastR (ECon _ j _ ord xs kos es) rco -> case representationalOperand d of
            CastOperand (TyCon ld lc _ slotsOk) -> case conSlotsVal sig ld lc of
                Is slots -> case erasePushEsOrdR slots j rco xs Zero kos es kos es slotsOk of
                    Refl -> case readyWeight ord es ready of
                        Refl -> case readyWeight ord (pushEsOrdR ord j rco xs Zero kos es kos es) (pushEsOrdRReady ord j rco xs Zero kos es kos es ready) of
                            Refl -> SimZeroW Refl (ltStep1 Zero)
    SSubMultRefl -> case e of
        ESubMult e0 (SMCoRefl _) -> SimZeroW Refl (ltStep1 (headCastWeight e0))
    SSubMultTrans -> case e of
        ESubMult e0 (SMCoTrans c1 c2) ->
            case plusAssoc (subMultWeight c2) (subMultWeight c1) (headCastWeight e0) of
                Refl -> SimZeroW Refl (ltStep1 (plus (subMultWeight c2) (plus (subMultWeight c1) (headCastWeight e0))))
    SSubMultCong _ st' -> case e of
        ESubMult e0 sc -> case d of
            TySubMult de _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (addLtL (subMultWeight sc) lt)
                SimOneW rs -> SimOneW rs
    SSubMultAppOne _ -> case e of
        EApp (ESubMult v (SMCoOne _ _ _ _ _)) _ -> SimZeroW Refl (ltStep2 (doubleNat (headCastWeight v)))
    SSubMultAppArr _ -> case e of
        EApp (ESubMult v (SMCoArr _ _ _ _ sc2)) _ -> SimZeroW Refl (subMultPushLT (subMultWeight sc2) (headCastWeight v))
    SSubMultTApp _ -> case e of
        ETApp (ESubMult v (SMCoAll _ _ _ sc)) t -> case subMultWeightSubst Zero (typeRepl t) sc of
            Refl -> SimZeroW Refl (subMultPushLT (subMultWeight sc) (headCastWeight v))
    SSubMultAppPi _ -> case e of
        EApp (ESubMult v (SMCoPi _ _ _ _ sc)) arg -> case subMultWeightSubst Zero (termRepl arg) sc of
            Refl -> SimZeroW Refl (subMultPushLT (subMultWeight sc) (headCastWeight v))
    SPushRApp -> case e of
        EApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRAppR -> case e of
        EApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRAppSM _ _ -> case e of
        EApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRAppCS _ -> case e of
        EApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTApp _ -> case e of
        ETApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTAppK _ -> case e of
        ETApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTAppArr _ _ -> case e of
        ETApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTAppSM _ _ -> case e of
        ETApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTAppKSM _ _ -> case e of
        ETApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRTAppArrSM _ _ _ -> case e of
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
    SCaseSoloScrut s -> case e of
        ECaseSolo producer _ -> case d of
            TyCaseSolo _ dp _ _ -> case eraseStepW sig producer dp s of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSAppL rs)
    SCaseSolo -> case e of
        ECaseSolo (ESolo field) arm -> case substShiftRTerm Zero (eraseTerm arm) (eraseTerm field) of
            Refl -> SimOneW RSBeta
    SCaseSoloCast _ -> case e of
        ECaseSolo (ECastR (ESolo field) _) arm -> case substShiftRTerm Zero (eraseTerm arm) (eraseTerm field) of
            Refl -> SimOneW RSBeta
    SIntAddLeft s -> case e of
        EIntAdd _ a b -> case d of
            TyIntAdd da _ -> case erasePrimitiveObservation sig a da s of
                SimZeroW Refl lt -> SimZeroW Refl (addLtR (headCastWeight a) lt (headCastWeight b))
                SimOneW rs -> SimOneW (RSIntAddLeft rs)
    SIntAddRight s -> case e of
        EIntAdd _ (ELit (LInt _)) b -> case d of
            TyIntAdd _ db -> case erasePrimitiveObservation sig b db s of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSIntAddRight rs)
    SIntAddValues -> SimOneW RSIntAddValues
    SCaseLitScrut st' -> case e of
        ECaseLit e0 _ _ _ _ -> case d of
            TyCaseLit de _ _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseLitScrut rs)
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> SimOneW (eraseLitCase l keys arms def)
    SLitCaseCast _ -> case e of
        ECaseLit (ECastR (ELit l) _) _ keys arms def -> SimOneW (eraseLitCase l keys arms def)
    SCaseScrut st' -> case e of
        ECase _ e0 _ _ -> case d of
            TyCase _ de _ _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseScrut rs)
    SCase ready la -> case e of
        ECase _ (ECon _ _ _ _ xs kos es) _ alts -> case d of
            TyCase _ (TyCon ld lc _ slotsOk) _ _ _ _ -> case conSlotsVal sig ld lc of
                Is slots -> case lookupVal alts la of
                    Is alt -> case eraseApplyOrd slots alt xs kos es slotsOk of
                        Refl -> SimOneW (RSCase (eraseReady ready) (eraseLookup alts la))
    SCaseRScrut st' -> case e of
        ECaseR _ _ e0 _ _ _ -> case d of
            TyCaseR _ de _ _ _ _ _ _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl lt
                SimOneW rs -> SimOneW (RSCaseRScrut rs)
    SCaseR ready la -> case e of
        ECaseR _ _ (ECon _ _ _ _ [] [] es) _ _ alts -> case d of
            TyCaseR _ (TyCon ld lc _ slotsOk) _ _ _ _ _ _ -> case conSlotsVal sig ld lc of
                Is slots -> case lookupVal alts la of
                    Is alt -> case eraseApplyOrd slots alt [] [] es slotsOk of
                        Refl -> SimOneW (RSCaseR (eraseReady ready) (eraseLookup alts la))
    SLet -> case e of
        ELet _ _ e0 b -> case eraseSubst Zero (termRepl e0) b of
            Refl -> SimOneW RSLet
    SFix -> case e of
        EFix a e0 -> case eraseSubst Zero (termRepl (EFix a e0)) e0 of
            Refl -> SimOneW RSFix
    SSizeOrdBeta -> case e of
        ESizeOrdApp (ESizeOrdLam _ b) ev -> case eraseSubst Zero (sizeOrdRepl ev) b of
            Refl -> SimOneW RSCoBeta
    SSizeSubBeta -> case e of
        ESizeSubApp (ESizeSubLam _ _ b) sc -> case eraseSubst Zero (sizeSubRepl sc) b of
            Refl -> SimOneW RSCoBeta
    SSizeOrdAppL st' -> case e of
        ESizeOrdApp f _ -> case d of
            TySizeOrdApp df _ -> case eraseStepW sig f df st' of
                SimZeroW Refl lt -> SimZeroW Refl (doubleLT lt)
                SimOneW rs -> SimOneW (RSCoAppCong rs)
    SSizeSubAppL st' -> case e of
        ESizeSubApp f _ -> case d of
            TySizeSubApp df _ -> case eraseStepW sig f df st' of
                SimZeroW Refl lt -> SimZeroW Refl (doubleLT lt)
                SimOneW rs -> SimOneW (RSCoAppCong rs)
    SForceCong st' -> case e of
        EForce _ _ d0 -> case d of
            TyForce dd _ _ -> case eraseStepW sig d0 dd st' of
                SimZeroW Refl lt -> SimZeroW Refl (doubleLT lt)
                SimOneW rs -> SimOneW (RSCoAppCong (RSUnboxCong (RSUnboxCong rs)))
    SForceBeta -> case e of
        EForce _ _ (EDelay _ _ _ body) -> case substShiftRTerm Zero RAbsurd (eraseTerm body) of
            Refl -> SimOneW (RSCoAppCong (RSUnboxCong RSUnbox))
    SForceSubDelay _ -> case e of
        EForce j ev (ECoerceSize v (SubDelay _ _ _ _ _ _ pw)) ->
            case sizeSubWeightInstDelay pw j ev of
                Refl -> SimZeroW Refl (subMultPushLT (sizeSubWeight pw) (headCastWeight v))
    SCoerceSizeRefl -> case e of
        ECoerceSize e0 (SubRefl _) -> SimZeroW Refl (ltStep1 (headCastWeight e0))
    SCoerceSizeTrans -> case e of
        ECoerceSize e0 (SubTrans s1 s2) ->
            case plusAssoc (sizeSubWeight s2) (sizeSubWeight s1) (headCastWeight e0) of
                Refl -> SimZeroW Refl (ltStep1 (plus (sizeSubWeight s2) (plus (sizeSubWeight s1) (headCastWeight e0))))
    SCoerceSizeCast -> case e of
        ECoerceSize e0 (SubCast sc _) ->
            case plusSuccR (sizeSubWeight sc) (Succ (headCastWeight e0)) of
                Refl -> case plusSuccR (sizeSubWeight sc) (headCastWeight e0) of
                    Refl -> SimZeroW Refl (ltStep1 (Succ (Succ (Succ (Succ (plus (sizeSubWeight sc) (headCastWeight e0)))))))
    SCoerceSizeCong _ st' -> case e of
        ECoerceSize e0 sc -> case d of
            TyCoerceSize de _ -> case eraseStepW sig e0 de st' of
                SimZeroW Refl lt -> SimZeroW Refl (addLtL (sizeSubWeight sc) lt)
                SimOneW rs -> SimOneW rs
    SCoerceSizeAppFun _ -> case e of
        EApp (ECoerceSize v (SubFun _ _ _ _ s2)) _ ->
            SimZeroW Refl (subMultPushLT (sizeSubWeight s2) (headCastWeight v))
    SPushRSizeOrdAppLt _ -> case e of
        ESizeOrdApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRSizeOrdAppLe _ -> case e of
        ESizeOrdApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRSizeSubApp _ -> case e of
        ESizeSubApp (ECastR v _) _ -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))
    SPushRForce _ _ -> case e of
        EForce _ _ (ECastR v _) -> SimZeroW Refl (ltStep1 (Succ (doubleNat (headCastWeight v))))

{- | Theorem C.83 (Type erasure / simulation): every step of a well-typed
expression either takes one step in the erased calculus or erases to the
same runtime term (zero runtime cost for casts and push rules).
-}
eraseStep ::
    forall g1 g2 a e'.
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig g1 e a ->
    Step sig g2 e e' ->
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

-- | A primitive observation either erases to a step or removes a cast.
erasePrimitiveObservation ::
    foreach (sig :: Sig) (e :: Expr) ->
    HasType sig gt e (TPrim p) ->
    PrimFieldReduction sig gs e e' ->
    SimStepW e e'
erasePrimitiveObservation sig e d (FieldReduces s) = eraseStepW sig e d s
erasePrimitiveObservation _ (ECastR (ELit _) _) _ (FieldDropsCast _) = SimZeroW Refl (ltStep1 Zero)

-- | A literal case substitutes the observed unboxed value in one runtime step.
eraseLitCase ::
    foreach (l :: PrimLit) (keys :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    RStep
        (RCaseLit (RLit l) keys (eraseTerms arms) (eraseTerm def))
        (eraseTerm (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def)))
eraseLitCase l keys arms def = case eraseSubst Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
    Refl -> case eraseBranchAt (findLit l keys) arms def of Refl -> RSLitCase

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
runtimeStep (RIntAdd w (RLit (LInt a)) (RLit (LInt b))) =
    Just (RuntimeStep (Is (RLit (LInt (addMachineInt w a b)))) RSIntAddValues)
runtimeStep (RIntAdd w (RLit (LInt a)) b) = case runtimeStep b of
    Just (RuntimeStep (Is b') s) -> Just (RuntimeStep (Is (RIntAdd w (RLit (LInt a)) b')) (RSIntAddRight s))
    Nothing -> Nothing
runtimeStep (RIntAdd w a b) = case runtimeStep a of
    Just (RuntimeStep (Is a') s) -> Just (RuntimeStep (Is (RIntAdd w a' b)) (RSIntAddLeft s))
    Nothing -> Nothing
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
