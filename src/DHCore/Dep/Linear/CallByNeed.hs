{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Graded call-by-need usage checking, erasure simulation from 'UsageOk',
call-by-need usage preservation across all rules of
"DHCore.Dep.EraseThm.CallByNeed.NeedStep", and the single-use operational
guarantee for linear @RLet@ heap bindings.

See Note [Call-by-need linear heap semantics and single-use guarantee].
-}
module DHCore.Dep.Linear.CallByNeed (
    -- * Erased linear signatures and types
    eraseLTy (..),
    eraseLEntry (..),
    eraseLEnv (..),
    eraseLinField (..),
    eraseLinCon (..),
    eraseLinDecl (..),
    eraseLinSig (..),

    -- * Graded call-by-need usage judgment on RTerm
    RFieldsUsageOk (..),
    RAltsUsageOk (..),
    RAltsRUsageOk (..),
    RLitAltsUsageOk (..),
    NeedUsageOk (..),
    needUsageOkLen,
    needUsageOkBF,

    -- * Weakening and substitution on RTerm
    needUsageShift,
    needUsageShiftN,
    NeedSubstResult (..),
    needUsageSubstIrrel,
    needUsageSubstTerm,

    -- * Erasure bridge from source UsageOk to NeedUsageOk
    EraseUsageResult (..),
    eraseUsageOk,
    RAltsSubstResult (..),
    rAltsUsageShift,
    rAltsUsageSubstIrrel,
    rAltsUsageSubstTerm,

    -- * Demand decomposition and single-use guarantee
    spentNotDemanded,
    NeedStepResult (..),
    needUsagePreserve,
    needUsagePreserveStar,
) where

import DHCore.Dep.EraseThm.CallByNeed (
    LiftField (..),
    NeedCtx (..),
    NeedCtxReady (..),
    NeedField (..),
    NeedFieldReady (..),
    NeedStep (..),
    NeedStepsTo,
    ctxDepth (..),
    fillNeedCtx (..),
    fillNeedField (..),
    needStepTarget,
    plusSuccR,
    plusZeroR,
    shiftN (..),
 )
import DHCore.Dep.EraseThm.Runtime (
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
 )
import DHCore.Dep.EraseThm.Step (
    RValue (..),
    eraseTerm (..),
    eraseTerms (..),
    rApplyOrd (..),
 )
import DHCore.Dep.Linear.Mult
import DHCore.Dep.Linear.Preserve
import DHCore.Dep.Linear.Usage
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Is (..), Lookup (..), lookupUnique, lookupVal)
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldStep (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), SlotTag (..), matchFlagTag (..))
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Call-by-need linear heap semantics and single-use guarantee]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"DHCore.Dep.EraseThm.CallByNeed" models call-by-need evaluation directly on
'RTerm' via explicit shared 'RLet' frames without a separate global heap.
In particular, 'NDeref' copies an evaluated 'RValue' @v@ into the demanded
focus @fillNeedCtx q (RVar (ctxDepth q))@ while syntactically retaining the
outer @RLet v (...)@ frame:

  RLet v (fillNeedCtx q (RVar d))  -->  RLet v (fillNeedCtx q (shiftN (Succ d) v))

Following GraD's heap semantics (Choudhury et al., POPL 2021, §4.3 Fig. 10),
'NeedUsageOk' grades each @RLet@ frame with a remaining-usage state:

  * 'NULetLive' carries a non-zero multiplicity @pm :: Mult@ and charges
    @addCtx db (scaleCtx pm de)@, requiring @SubUsage d0 (UMult pm)@.
  * 'NULetSpent' holds an evaluated 'RValue' @v@ whose binding has already
    been consumed (@SubUsage d0 UZero@), contributing @0 · dv = zeroCtx@
    to the outer context so a dead linear binding is never double-counted.

When 'NDeref' fires on @RLet v (fillNeedCtx q (RVar d))@:

  1. 'spentNotDemanded' proves that a 'NULetSpent' binding can never appear
     at the demanded focus of any 'NeedCtx' (refutation @-> Void@).
  2. For a 'NULetLive' binding, 'needCtxDecompose' splits the head usage of
     the body as @uAdd dRest (UMult k) <= UMult pm@ (where @k :: Mult@ is the
     product of enclosing case/constructor/let-rhs multiplicities).
     - If @dRest == UZero@ (the focus is the last occurrence — always true
       when @pm == MOne@), the binding transitions @NULetLive -> NULetSpent@
       with @SubMult k pm@, transferring @k · dv <= pm · dv@ into the body.
     - If @dRest == UMult _@ (another occurrence remains), then @MMany <= pm@
       and the binding stays 'NULetLive' with @addCtx (scaleCtx pm dv) (scaleCtx k dv) <= scaleCtx pm dv@.

Together, 'spentNotDemanded' and 'needUsagePreserve' prove both graded
call-by-need usage preservation across all rules of 'NeedStep' and the
single-use operational guarantee: once a linear @RLet@ is dereferenced, it
becomes spent and can never be forced or dereferenced a second time.
-}

-- ---------------------------------------------------------------------------
-- Erasure of LTy, LEnv, and LinSig matching DHCore.Dep.EraseThm.Step
-- ---------------------------------------------------------------------------

{- | Erase a graded type skeleton to runtime datatype numbering (@Matchability@ at 0,
user datatypes shifted by 1, existentials unwrapped).
-}
eraseLTy :: LTy -> LTy
eraseLTy LBase = LBase
eraseLTy LMatch = LCon Zero
eraseLTy LMult = LMult
eraseLTy (LCon d) = LCon (Succ d)
eraseLTy (LArr m a b) = LArr m (eraseLTy a) (eraseLTy b)
eraseLTy (LAll b) = LAll (eraseLTy b)
eraseLTy (LAllM b) = LAllM (eraseLTy b)
eraseLTy (LCoArr b) = LCoArr (eraseLTy b)
eraseLTy (LExists a) = eraseLTy a

-- | Erase a 'SubLTy' derivation through 'eraseLTy'.
eraseSubLTy :: SubLTy sc a b -> SubLTy sc (eraseLTy a) (eraseLTy b)
eraseSubLTy SLTCRefl = SLTCRefl
eraseSubLTy (SLTCOne d) = SLTCOne d
eraseSubLTy (SLTCArr s1 s2) = SLTCArr (eraseSubLTy s1) (eraseSubLTy s2)
eraseSubLTy (SLTCAll s) = SLTCAll (eraseSubLTy s)
eraseSubLTy (SLTCPi s) = SLTCPi (eraseSubLTy s)
eraseSubLTy (SLTCTrans (Is mid) s1 s2) = SLTCTrans (Is (eraseLTy mid)) (eraseSubLTy s1) (eraseSubLTy s2)

-- | Erase one environment entry.
eraseLEntry :: LEntry -> LEntry
eraseLEntry LEIrrel = LEIrrel
eraseLEntry (LETerm a) = LETerm (eraseLTy a)

-- | Erase a lexical environment.
eraseLEnv :: LEnv -> LEnv
eraseLEnv [] = []
eraseLEnv (e : es) = eraseLEntry e : eraseLEnv es

-- | Erase a constructor field specification.
eraseLinField :: LinField -> LinField
eraseLinField (MkLinField m a) = MkLinField m (eraseLTy a)

-- | Erase a list of constructor field specifications.
eraseLinFields :: List LinField -> List LinField
eraseLinFields [] = []
eraseLinFields (f : fs) = eraseLinField f : eraseLinFields fs

-- | Erase a constructor specification.
eraseLinCon :: LinCon -> LinCon
eraseLinCon (MkLinCon ord fs) = MkLinCon ord (eraseLinFields fs)

-- | Erase a datatype declaration.
eraseLinDecl :: LinDecl -> LinDecl
eraseLinDecl [] = []
eraseLinDecl (c : cs) = eraseLinCon c : eraseLinDecl cs

-- | Erase a list of datatype declarations.
eraseLinDecls :: LinSig -> LinSig
eraseLinDecls [] = []
eraseLinDecls (d : ds) = eraseLinDecl d : eraseLinDecls ds

-- | Erase a 'LinSig', prepending the 2-constructor @Matchability@ datatype at index 0.
eraseLinSig :: LinSig -> LinSig
eraseLinSig lsig = [MkLinCon [] [], MkLinCon [] []] : eraseLinDecls lsig

-- | Helper: @eraseLTy@ commutes with @altLTy@.
eraseAltLTy ::
    forall r.
    foreach (q :: Mult) (ord :: List SlotTag) (fs :: List LinField) ->
    eraseLTy (altLTy q ord fs r) :~: altLTy q ord (eraseLinFields fs) (eraseLTy r)
eraseAltLTy _ [] _ = Refl
eraseAltLTy q (TagTy : ord) fs = case eraseAltLTy @r q ord fs of Refl -> Refl
eraseAltLTy q (TagTyK : ord) fs = case eraseAltLTy @r q ord fs of Refl -> Refl
eraseAltLTy q (TagTyArr : ord) fs = case eraseAltLTy @r q ord fs of Refl -> Refl
eraseAltLTy q (TagCo : ord) fs = case eraseAltLTy @r q ord fs of Refl -> Refl
eraseAltLTy q (TagTm : ord) (MkLinField _ _ : fs) = case eraseAltLTy @r q ord fs of Refl -> Refl
eraseAltLTy q (TagPrim : ord) (MkLinField _ _ : fs) = case eraseAltLTy @r q ord fs of Refl -> Refl
eraseAltLTy _ (TagTm : _) [] = Refl
eraseAltLTy _ (TagPrim : _) [] = Refl

-- | Helper: @eraseLTy@ commutes with @altRLTy@.
eraseAltRLTy ::
    forall r.
    foreach (q :: Mult) (ord :: List SlotTag) (fs :: List LinField) ->
    eraseLTy (altRLTy q ord fs r) :~: altRLTy q ord (eraseLinFields fs) (eraseLTy r)
eraseAltRLTy q ord fs = eraseAltLTy @(LCoArr r) q ord fs

-- | Helper: @Lookup@ maps through @eraseLEnv@.
lookupEraseLEnv :: Lookup env x e -> Lookup (eraseLEnv env) x (eraseLEntry e)
lookupEraseLEnv LHere = LHere
lookupEraseLEnv (LThere l) = LThere (lookupEraseLEnv l)

-- | Helper: @Lookup@ maps through @eraseLinDecl@.
lookupEraseLinDecl :: Lookup cs i c -> Lookup (eraseLinDecl cs) i (eraseLinCon c)
lookupEraseLinDecl LHere = LHere
lookupEraseLinDecl (LThere l) = LThere (lookupEraseLinDecl l)

-- | Helper: @Lookup@ maps through @eraseLinDecls@.
lookupEraseLinDecls :: Lookup lsig d cs -> Lookup (eraseLinDecls lsig) d (eraseLinDecl cs)
lookupEraseLinDecls LHere = LHere
lookupEraseLinDecls (LThere l) = LThere (lookupEraseLinDecls l)

-- | Helper: @Lookup@ maps through @eraseLinSig@ (shifted by 1 for @Matchability@).
lookupEraseLinSig :: Lookup lsig d cs -> Lookup (eraseLinSig lsig) (Succ d) (eraseLinDecl cs)
lookupEraseLinSig l = LThere (lookupEraseLinDecls l)

-- | Helper: @zeroCtx@ is invariant under @eraseLEnv@.
zeroCtxErase :: foreach (env :: LEnv) -> zeroCtx (eraseLEnv env) :~: zeroCtx env
zeroCtxErase [] = Refl
zeroCtxErase (_ : xs) = case zeroCtxErase xs of Refl -> Refl

-- | Helper: @singleCtx@ is invariant under @eraseLEnv@.
singleCtxErase :: foreach (env :: LEnv) (x :: Nat) -> singleCtx (eraseLEnv env) x :~: singleCtx env x
singleCtxErase [] _ = Refl
singleCtxErase (_ : xs) Zero = case zeroCtxErase xs of Refl -> Refl
singleCtxErase (_ : xs) (Succ n) = case singleCtxErase xs n of Refl -> Refl

-- | Helper: @SameLen@ transports across @eraseLEnv@.
sameLenErase :: SameLen env d -> SameLen (eraseLEnv env) d
sameLenErase SameLenNil = SameLenNil
sameLenErase (SameLenCons x y r) = SameLenCons (eraseLEntry x) y (sameLenErase r)

-- ---------------------------------------------------------------------------
-- Graded call-by-need usage judgment on RTerm
-- ---------------------------------------------------------------------------

-- | Constructor field usage checking on erased 'RTerm' lists.
type RFieldsUsageOk :: LinSig -> LEnv -> List SlotTag -> List LinField -> List RTerm -> UsageCtx -> Type
data RFieldsUsageOk lsig env ord fs es delta where
    RFUsNil :: Is env -> RFieldsUsageOk lsig env [] [] [] (zeroCtx env)
    RFUsTy :: RFieldsUsageOk lsig env ord fs es delta -> RFieldsUsageOk lsig env (TagTy : ord) fs es delta
    RFUsTyK :: RFieldsUsageOk lsig env ord fs es delta -> RFieldsUsageOk lsig env (TagTyK : ord) fs es delta
    RFUsTyArr :: RFieldsUsageOk lsig env ord fs es delta -> RFieldsUsageOk lsig env (TagTyArr : ord) fs es delta
    RFUsCo :: RFieldsUsageOk lsig env ord fs es delta -> RFieldsUsageOk lsig env (TagCo : ord) fs es delta
    RFUsTm ::
        Is m ->
        NeedUsageOk lsig env e a deltaE ->
        RFieldsUsageOk lsig env ord fs es deltaRest ->
        RFieldsUsageOk lsig env (TagTm : ord) (MkLinField m a : fs) (e : es) (addCtx (scaleCtx m deltaE) deltaRest)
    RFUsPrim ::
        Is m ->
        NeedUsageOk lsig env e LBase deltaE ->
        RFieldsUsageOk lsig env ord fs es deltaRest ->
        RFieldsUsageOk lsig env (TagPrim : ord) (MkLinField m LBase : fs) (e : es) (addCtx (scaleCtx m deltaE) deltaRest)

-- | Case alternatives usage checking on erased 'RTerm' lists.
type RAltsUsageOk :: LinSig -> LEnv -> Mult -> List LinCon -> List RTerm -> LTy -> UsageCtx -> Type
data RAltsUsageOk lsig env q cs alts r delta where
    RAUsEmpty :: BotFreeCtx delta -> SameLen env delta -> RAltsUsageOk lsig env q [] [] r delta
    RAUsOne :: NeedUsageOk lsig env alt (altLTy q ord fs r) delta -> RAltsUsageOk lsig env q [MkLinCon ord fs] [alt] r delta
    RAUsCons ::
        NeedUsageOk lsig env alt (altLTy q ord fs r) deltaAlt ->
        RAltsUsageOk lsig env q (c2 : cs) (a2 : alts) r deltaRest ->
        RAltsUsageOk lsig env q (MkLinCon ord fs : c2 : cs) (alt : a2 : alts) r (supCtx deltaAlt deltaRest)

-- | Retained case alternatives usage checking on erased 'RTerm' lists.
type RAltsRUsageOk :: LinSig -> LEnv -> Mult -> List LinCon -> List RTerm -> LTy -> UsageCtx -> Type
data RAltsRUsageOk lsig env q cs alts r delta where
    RARUsEmpty :: BotFreeCtx delta -> SameLen env delta -> RAltsRUsageOk lsig env q [] [] r delta
    RARUsOne :: NeedUsageOk lsig env alt (altRLTy q ord fs r) delta -> RAltsRUsageOk lsig env q [MkLinCon ord fs] [alt] r delta
    RARUsCons ::
        NeedUsageOk lsig env alt (altRLTy q ord fs r) deltaAlt ->
        RAltsRUsageOk lsig env q (c2 : cs) (a2 : alts) r deltaRest ->
        RAltsRUsageOk lsig env q (MkLinCon ord fs : c2 : cs) (alt : a2 : alts) r (supCtx deltaAlt deltaRest)

-- | Literal case branch usage checking on erased 'RTerm' lists.
type RLitAltsUsageOk :: LinSig -> LEnv -> Mult -> List RTerm -> LTy -> UsageCtx -> Type
data RLitAltsUsageOk lsig env q arms r delta where
    RLUsNil ::
        NeedUsageOk lsig (LETerm LBase : env) def r (d0 : dd) ->
        SubUsage d0 (UMult q) ->
        RLitAltsUsageOk lsig env q [def] r dd
    RLUsCons ::
        NeedUsageOk lsig (LETerm LBase : env) arm r (d0 : da) ->
        SubUsage d0 (UMult q) ->
        RLitAltsUsageOk lsig env q (a2 : rest) r dr ->
        RLitAltsUsageOk lsig env q (arm : a2 : rest) r (supCtx da dr)

-- | Graded call-by-need usage judgment on erased 'RTerm' with live/spent @RLet@ frames.
type NeedUsageOk :: LinSig -> LEnv -> RTerm -> LTy -> UsageCtx -> Type
data NeedUsageOk lsig env e a delta where
    NUVar ::
        Is env ->
        Is x ->
        Lookup env x (LETerm a) ->
        NeedUsageOk lsig env (RVar x) a (singleCtx env x)
    NULit ::
        Is env ->
        NeedUsageOk lsig env (RLit l) LBase (zeroCtx env)
    NUMultOne ::
        Is env ->
        NeedUsageOk lsig env (RCon Zero (Succ (Succ Zero)) [] []) LMult (zeroCtx env)
    NUMultMany ::
        Is env ->
        NeedUsageOk lsig env (RCon Zero (Succ (Succ (Succ Zero))) [] []) LMult (zeroCtx env)
    NUMultMul ::
        NeedUsageOk lsig env p LMult dp ->
        NeedUsageOk lsig env q LMult dq ->
        NeedUsageOk lsig env (RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [p, q]) LMult (addCtx dp dq)
    NUSubMult ::
        SubLTy sc a b ->
        NeedUsageOk lsig env e a delta ->
        NeedUsageOk lsig env e b delta
    NULam ::
        NeedUsageOk lsig (LETerm a : env) b r (d0 : delta) ->
        SubUsage d0 (UMult pm) ->
        NeedUsageOk lsig env (RLam b) (LArr pm a r) delta
    NUApp ::
        Is pm ->
        NeedUsageOk lsig env f (LArr pm a r) df ->
        NeedUsageOk lsig env arg a da ->
        NeedUsageOk lsig env (RApp f arg) r (addCtx df (scaleCtx pm da))
    NUBox ::
        NeedUsageOk lsig (LEIrrel : env) b r (d0 : delta) ->
        SubUsage d0 UZero ->
        NeedUsageOk lsig env (RBox b) (LAll r) delta
    NUUnbox ::
        NeedUsageOk lsig env e (LAll r) delta ->
        NeedUsageOk lsig env (RUnbox e) r delta
    NUCoLam ::
        NeedUsageOk lsig (LEIrrel : env) b r (d0 : delta) ->
        SubUsage d0 UZero ->
        NeedUsageOk lsig env (RCoLam b) (LCoArr r) delta
    NUCoApp ::
        NeedUsageOk lsig env f (LCoArr r) delta ->
        NeedUsageOk lsig env (RCoApp f) r delta
    NUCon ::
        Lookup lsig d cs ->
        Lookup cs i (MkLinCon ord fs) ->
        RFieldsUsageOk lsig env ord fs es delta ->
        NeedUsageOk lsig env (RCon d i ord es) (LCon d) delta
    NUCase ::
        Is q ->
        Lookup lsig d cs ->
        NeedUsageOk lsig env scrut (LCon d) ds ->
        RAltsUsageOk lsig env q cs alts r da ->
        NeedUsageOk lsig env (RCase scrut alts) r (addCtx (scaleCtx q ds) da)
    NUCaseR ::
        Is q ->
        Lookup lsig d cs ->
        NeedUsageOk lsig env scrut (LCon d) ds ->
        RAltsRUsageOk lsig env q cs alts r da ->
        NeedUsageOk lsig env (RCaseR scrut alts) r (addCtx (scaleCtx q ds) da)
    NUCaseLit ::
        Is q ->
        Is arms ->
        Is def ->
        NeedUsageOk lsig env scrut LBase ds ->
        RLitAltsUsageOk lsig env q (appendRDef arms def) r da ->
        NeedUsageOk lsig env (RCaseLit scrut ks arms def) r (addCtx (scaleCtx q ds) da)
    -- | Live shared heap binding @RLet e b@ at multiplicity @pm@.
    NULetLive ::
        Is pm ->
        NeedUsageOk lsig env e a de ->
        NeedUsageOk lsig (LETerm a : env) b r (d0 : db) ->
        SubUsage d0 (UMult pm) ->
        NeedUsageOk lsig env (RLet e b) r (addCtx db (scaleCtx pm de))
    -- | Spent linear heap binding @RLet v b@ whose value has already been dereferenced once.
    NULetSpent ::
        Is v ->
        RValue v ->
        NeedUsageOk lsig env v a dv ->
        NeedUsageOk lsig (LETerm a : env) b r (d0 : db) ->
        SubUsage d0 UZero ->
        NeedUsageOk lsig env (RLet v b) r db
    NUFix ::
        NeedUsageOk lsig (LETerm a : env) e a (d0 : de) ->
        NeedUsageOk lsig env (RFix e) a (scaleCtx MMany de)
    NUAbsurd ::
        BotFreeCtx delta ->
        SameLen env delta ->
        NeedUsageOk lsig env RAbsurd a delta

-- | Append the default literal branch on erased 'RTerm' lists.
appendRDef :: List RTerm -> RTerm -> List RTerm
appendRDef [] def = [def]
appendRDef (a : as) def = a : appendRDef as def

-- | Length invariant of 'RFieldsUsageOk'.
rFieldsUsageOkLen :: RFieldsUsageOk lsig env ord fs es delta -> SameLen env delta
rFieldsUsageOkLen (RFUsNil (Is env)) = zeroCtxLen env
rFieldsUsageOkLen (RFUsTy dr) = rFieldsUsageOkLen dr
rFieldsUsageOkLen (RFUsTyK dr) = rFieldsUsageOkLen dr
rFieldsUsageOkLen (RFUsTyArr dr) = rFieldsUsageOkLen dr
rFieldsUsageOkLen (RFUsCo dr) = rFieldsUsageOkLen dr
rFieldsUsageOkLen (RFUsTm (Is m) de dr) = addCtxLen (scaleCtxLen m (needUsageOkLen de)) (rFieldsUsageOkLen dr)
rFieldsUsageOkLen (RFUsPrim (Is m) de dr) = addCtxLen (scaleCtxLen m (needUsageOkLen de)) (rFieldsUsageOkLen dr)

-- | 'BotFreeCtx' invariant of 'RFieldsUsageOk'.
rFieldsUsageOkBF :: RFieldsUsageOk lsig env ord fs es delta -> BotFreeCtx delta
rFieldsUsageOkBF (RFUsNil (Is env)) = zeroCtxBF env
rFieldsUsageOkBF (RFUsTy dr) = rFieldsUsageOkBF dr
rFieldsUsageOkBF (RFUsTyK dr) = rFieldsUsageOkBF dr
rFieldsUsageOkBF (RFUsTyArr dr) = rFieldsUsageOkBF dr
rFieldsUsageOkBF (RFUsCo dr) = rFieldsUsageOkBF dr
rFieldsUsageOkBF (RFUsTm (Is m) de dr) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen m (needUsageOkLen de))) (rFieldsUsageOkLen dr)) (scaleCtxBF m (needUsageOkBF de)) (rFieldsUsageOkBF dr)
rFieldsUsageOkBF (RFUsPrim (Is m) de dr) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen m (needUsageOkLen de))) (rFieldsUsageOkLen dr)) (scaleCtxBF m (needUsageOkBF de)) (rFieldsUsageOkBF dr)

-- | Length invariant of 'RAltsUsageOk'.
rAltsUsageOkLen :: RAltsUsageOk lsig env q cs alts r delta -> SameLen env delta
rAltsUsageOkLen (RAUsEmpty _ l) = l
rAltsUsageOkLen (RAUsOne d) = needUsageOkLen d
rAltsUsageOkLen (RAUsCons d r) = supCtxLen (needUsageOkLen d) (rAltsUsageOkLen r)

-- | 'BotFreeCtx' invariant of 'RAltsUsageOk'.
rAltsUsageOkBF :: RAltsUsageOk lsig env q cs alts r delta -> BotFreeCtx delta
rAltsUsageOkBF (RAUsEmpty bf _) = bf
rAltsUsageOkBF (RAUsOne d) = needUsageOkBF d
rAltsUsageOkBF (RAUsCons d r) = supCtxBF (sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsUsageOkLen r)) (needUsageOkBF d) (rAltsUsageOkBF r)

-- | Length invariant of 'RAltsRUsageOk'.
rAltsRUsageOkLen :: RAltsRUsageOk lsig env q cs alts r delta -> SameLen env delta
rAltsRUsageOkLen (RARUsEmpty _ l) = l
rAltsRUsageOkLen (RARUsOne d) = needUsageOkLen d
rAltsRUsageOkLen (RARUsCons d r) = supCtxLen (needUsageOkLen d) (rAltsRUsageOkLen r)

-- | 'BotFreeCtx' invariant of 'RAltsRUsageOk'.
rAltsRUsageOkBF :: RAltsRUsageOk lsig env q cs alts r delta -> BotFreeCtx delta
rAltsRUsageOkBF (RARUsEmpty bf _) = bf
rAltsRUsageOkBF (RARUsOne d) = needUsageOkBF d
rAltsRUsageOkBF (RARUsCons d r) = supCtxBF (sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsRUsageOkLen r)) (needUsageOkBF d) (rAltsRUsageOkBF r)

-- | Length invariant of 'RLitAltsUsageOk'.
rLitAltsUsageOkLen :: RLitAltsUsageOk lsig env q arms r delta -> SameLen env delta
rLitAltsUsageOkLen (RLUsNil d _) = case needUsageOkLen d of SameLenCons _ _ l -> l
rLitAltsUsageOkLen (RLUsCons d _ r) = case needUsageOkLen d of SameLenCons _ _ l -> supCtxLen l (rLitAltsUsageOkLen r)

-- | 'BotFreeCtx' invariant of 'RLitAltsUsageOk'.
rLitAltsUsageOkBF :: RLitAltsUsageOk lsig env q arms r delta -> BotFreeCtx delta
rLitAltsUsageOkBF (RLUsNil d _) = case needUsageOkBF d of BFCCons _ _ bf -> bf
rLitAltsUsageOkBF (RLUsCons d _ r) = case (needUsageOkLen d, needUsageOkBF d) of
    (SameLenCons _ _ l, BFCCons _ _ bf) -> supCtxBF (sameLenTrans (sameLenSym l) (rLitAltsUsageOkLen r)) bf (rLitAltsUsageOkBF r)

-- | Length invariant of 'NeedUsageOk'.
needUsageOkLen :: NeedUsageOk lsig env e a delta -> SameLen env delta
needUsageOkLen (NUVar (Is env) (Is x) _) = singleCtxLen env x
needUsageOkLen (NULit (Is env)) = zeroCtxLen env
needUsageOkLen (NUMultOne (Is env)) = zeroCtxLen env
needUsageOkLen (NUMultMany (Is env)) = zeroCtxLen env
needUsageOkLen (NUMultMul dp dq) = addCtxLen (needUsageOkLen dp) (needUsageOkLen dq)
needUsageOkLen (NUSubMult _ d) = needUsageOkLen d
needUsageOkLen (NULam d _) = case needUsageOkLen d of SameLenCons _ _ l -> l
needUsageOkLen (NUApp (Is pm) df da) = addCtxLen (needUsageOkLen df) (scaleCtxLen pm (needUsageOkLen da))
needUsageOkLen (NUBox d _) = case needUsageOkLen d of SameLenCons _ _ l -> l
needUsageOkLen (NUUnbox d) = needUsageOkLen d
needUsageOkLen (NUCoLam d _) = case needUsageOkLen d of SameLenCons _ _ l -> l
needUsageOkLen (NUCoApp d) = needUsageOkLen d
needUsageOkLen (NUCon _ _ dfs) = rFieldsUsageOkLen dfs
needUsageOkLen (NUCase (Is q) _ ds da) = addCtxLen (scaleCtxLen q (needUsageOkLen ds)) (rAltsUsageOkLen da)
needUsageOkLen (NUCaseR (Is q) _ ds da) = addCtxLen (scaleCtxLen q (needUsageOkLen ds)) (rAltsRUsageOkLen da)
needUsageOkLen (NUCaseLit (Is q) _ _ ds da) = addCtxLen (scaleCtxLen q (needUsageOkLen ds)) (rLitAltsUsageOkLen da)
needUsageOkLen (NULetLive (Is pm) de db _) = case needUsageOkLen db of SameLenCons _ _ lb -> addCtxLen lb (scaleCtxLen pm (needUsageOkLen de))
needUsageOkLen (NULetSpent _ _ _ db _) = case needUsageOkLen db of SameLenCons _ _ lb -> lb
needUsageOkLen (NUFix de) = case needUsageOkLen de of SameLenCons _ _ l -> scaleCtxLen MMany l
needUsageOkLen (NUAbsurd _ l) = l

-- | 'BotFreeCtx' invariant of 'NeedUsageOk'.
needUsageOkBF :: NeedUsageOk lsig env e a delta -> BotFreeCtx delta
needUsageOkBF (NUVar (Is env) (Is x) _) = singleCtxBF env x
needUsageOkBF (NULit (Is env)) = zeroCtxBF env
needUsageOkBF (NUMultOne (Is env)) = zeroCtxBF env
needUsageOkBF (NUMultMany (Is env)) = zeroCtxBF env
needUsageOkBF (NUMultMul dp dq) =
    addCtxBF
        (sameLenTrans (sameLenSym (needUsageOkLen dp)) (needUsageOkLen dq))
        (needUsageOkBF dp)
        (needUsageOkBF dq)
needUsageOkBF (NUSubMult _ d) = needUsageOkBF d
needUsageOkBF (NULam d _) = case needUsageOkBF d of BFCCons _ _ bf -> bf
needUsageOkBF (NUApp (Is pm) df da) =
    addCtxBF (sameLenTrans (sameLenSym (needUsageOkLen df)) (scaleCtxLen pm (needUsageOkLen da))) (needUsageOkBF df) (scaleCtxBF pm (needUsageOkBF da))
needUsageOkBF (NUBox d _) = case needUsageOkBF d of BFCCons _ _ bf -> bf
needUsageOkBF (NUUnbox d) = needUsageOkBF d
needUsageOkBF (NUCoLam d _) = case needUsageOkBF d of BFCCons _ _ bf -> bf
needUsageOkBF (NUCoApp d) = needUsageOkBF d
needUsageOkBF (NUCon _ _ dfs) = rFieldsUsageOkBF dfs
needUsageOkBF (NUCase (Is q) _ ds da) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen q (needUsageOkLen ds))) (rAltsUsageOkLen da)) (scaleCtxBF q (needUsageOkBF ds)) (rAltsUsageOkBF da)
needUsageOkBF (NUCaseR (Is q) _ ds da) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen q (needUsageOkLen ds))) (rAltsRUsageOkLen da)) (scaleCtxBF q (needUsageOkBF ds)) (rAltsRUsageOkBF da)
needUsageOkBF (NUCaseLit (Is q) _ _ ds da) =
    addCtxBF (sameLenTrans (sameLenSym (scaleCtxLen q (needUsageOkLen ds))) (rLitAltsUsageOkLen da)) (scaleCtxBF q (needUsageOkBF ds)) (rLitAltsUsageOkBF da)
needUsageOkBF (NULetLive (Is pm) de db _) = case (needUsageOkLen db, needUsageOkBF db) of
    (SameLenCons _ _ lb, BFCCons _ _ bfb) ->
        addCtxBF (sameLenTrans (sameLenSym lb) (scaleCtxLen pm (needUsageOkLen de))) bfb (scaleCtxBF pm (needUsageOkBF de))
needUsageOkBF (NULetSpent _ _ _ db _) = case needUsageOkBF db of BFCCons _ _ bf -> bf
needUsageOkBF (NUFix de) = case needUsageOkBF de of BFCCons _ _ bf -> scaleCtxBF MMany bf
needUsageOkBF (NUAbsurd bf _) = bf

-- ---------------------------------------------------------------------------
-- Weakening and substitution on RTerm
-- ---------------------------------------------------------------------------

-- | Helper: @shiftRValue@ preserves 'RValue'.
shiftRValue :: foreach (c :: Nat) (v :: RTerm) -> RValue v -> RValue (shiftRTerm c v)
shiftRValue _ (RLam _) RVLam = RVLam
shiftRValue _ (RBox _) RVBox = RVBox
shiftRValue _ (RCoLam _) RVCoLam = RVCoLam
shiftRValue _ (RLit _) RVLit = RVLit
shiftRValue c (RCon _ _ ord es) (RVCon r) = RVCon (shiftFieldsReadyR c ord es r)
  where
    shiftFieldsReadyR ::
        foreach (k :: Nat) (o :: List SlotTag) (ts :: List RTerm) ->
        FieldsReady RLit o ts ->
        FieldsReady RLit o (shiftRTerms k ts)
    shiftFieldsReadyR _ [] _ ReadyEnd = ReadyEnd
    shiftFieldsReadyR k (_ : o) (RLit _ : ts) (ReadyPrim rest) = ReadyPrim (shiftFieldsReadyR k o ts rest)
    shiftFieldsReadyR k (_ : o) (_ : ts) (ReadyLazy t rest) = ReadyLazy t (shiftFieldsReadyR k o ts rest)
    shiftFieldsReadyR k (_ : o) ts (ReadyErased t rest) = ReadyErased t (shiftFieldsReadyR k o ts rest)

-- | Helper: @appendRDef@ commutes with @shiftRTerms@.
shiftAppendRDef :: foreach (c :: Nat) (arms :: List RTerm) (def :: RTerm) -> shiftRTerms c (appendRDef arms def) :~: appendRDef (shiftRTerms c arms) (shiftRTerm c def)
shiftAppendRDef _ [] _ = Refl
shiftAppendRDef c (_ : arms) def = case shiftAppendRDef c arms def of Refl -> Refl

-- | Helper: @appendRDef@ commutes with @substRTerms@.
substAppendRDef :: foreach (c :: Nat) (s :: RTerm) (arms :: List RTerm) (def :: RTerm) -> substRTerms c s (appendRDef arms def) :~: appendRDef (substRTerms c s arms) (substRTerm c s def)
substAppendRDef _ _ [] _ = Refl
substAppendRDef c s (_ : arms) def = case substAppendRDef c s arms def of Refl -> Refl

-- | Weakening for 'RFieldsUsageOk'.
rFieldsUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    RFieldsUsageOk lsig env ord fs es delta ->
    RFieldsUsageOk lsig (insertAt c ent env) ord fs (shiftRTerms c es) (insertAt c UZero delta)
rFieldsUsageShift c ent (RFUsNil (Is env)) = case insertAtZeroCtx c ent env of Refl -> RFUsNil (Is (insertAt c ent env))
rFieldsUsageShift c ent (RFUsTy dr) = RFUsTy (rFieldsUsageShift c ent dr)
rFieldsUsageShift c ent (RFUsTyK dr) = RFUsTyK (rFieldsUsageShift c ent dr)
rFieldsUsageShift c ent (RFUsTyArr dr) = RFUsTyArr (rFieldsUsageShift c ent dr)
rFieldsUsageShift c ent (RFUsCo dr) = RFUsCo (rFieldsUsageShift c ent dr)
rFieldsUsageShift c ent (RFUsTm (Is m) de dr) =
    let lde = needUsageOkLen de
        l = sameLenTrans (sameLenSym (scaleCtxLen m lde)) (rFieldsUsageOkLen dr)
     in case sameLenR lde of
            Is deltaE -> case uScaleZeroEq m of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c m UZero deltaE of
                        Refl -> RFUsTm (Is m) (needUsageShift c ent de) (rFieldsUsageShift c ent dr)
rFieldsUsageShift c ent (RFUsPrim (Is m) de dr) =
    let lde = needUsageOkLen de
        l = sameLenTrans (sameLenSym (scaleCtxLen m lde)) (rFieldsUsageOkLen dr)
     in case sameLenR lde of
            Is deltaE -> case uScaleZeroEq m of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c m UZero deltaE of
                        Refl -> RFUsPrim (Is m) (needUsageShift c ent de) (rFieldsUsageShift c ent dr)

-- | Weakening for 'RAltsUsageOk'.
rAltsUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    RAltsUsageOk lsig env q cs alts r delta ->
    RAltsUsageOk lsig (insertAt c ent env) q cs (shiftRTerms c alts) r (insertAt c UZero delta)
rAltsUsageShift c ent (RAUsEmpty bf l) = RAUsEmpty (insertAtBF c UZero BFZero bf) (insertAtLen c ent UZero l)
rAltsUsageShift c ent (RAUsOne d) = RAUsOne (needUsageShift c ent d)
rAltsUsageShift c ent (RAUsCons d dr) =
    let l = sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsUsageOkLen dr)
     in case insertAtSupCtx c UZero UZero l of
            Refl -> RAUsCons (needUsageShift c ent d) (rAltsUsageShift c ent dr)

-- | Weakening for 'RAltsRUsageOk'.
rAltsRUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    RAltsRUsageOk lsig env q cs alts r delta ->
    RAltsRUsageOk lsig (insertAt c ent env) q cs (shiftRTerms c alts) r (insertAt c UZero delta)
rAltsRUsageShift c ent (RARUsEmpty bf l) = RARUsEmpty (insertAtBF c UZero BFZero bf) (insertAtLen c ent UZero l)
rAltsRUsageShift c ent (RARUsOne d) = RARUsOne (needUsageShift c ent d)
rAltsRUsageShift c ent (RARUsCons d dr) =
    let l = sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsRUsageOkLen dr)
     in case insertAtSupCtx c UZero UZero l of
            Refl -> RARUsCons (needUsageShift c ent d) (rAltsRUsageShift c ent dr)

-- | Weakening for 'RLitAltsUsageOk'.
rLitAltsUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    RLitAltsUsageOk lsig env q arms r delta ->
    RLitAltsUsageOk lsig (insertAt c ent env) q (shiftRTerms (Succ c) arms) r (insertAt c UZero delta)
rLitAltsUsageShift c ent (RLUsNil d sub) = RLUsNil (needUsageShift (Succ c) ent d) sub
rLitAltsUsageShift c ent (RLUsCons d sub dr) = case needUsageOkLen d of
    SameLenCons _ _ ld ->
        let l = sameLenTrans (sameLenSym ld) (rLitAltsUsageOkLen dr)
         in case insertAtSupCtx c UZero UZero l of
                Refl -> RLUsCons (needUsageShift (Succ c) ent d) sub (rLitAltsUsageShift c ent dr)

-- | Weakening for 'NeedUsageOk'.
needUsageShift ::
    foreach (c :: Nat) (ent :: LEntry) ->
    NeedUsageOk lsig env e a delta ->
    NeedUsageOk lsig (insertAt c ent env) (shiftRTerm c e) a (insertAt c UZero delta)
needUsageShift c ent (NUVar (Is env) (Is x) l) = case insertAtSingleCtx c ent env x l of
    Refl -> NUVar (Is (insertAt c ent env)) (Is (shiftVar c x)) (lookupInsertAt c ent l)
needUsageShift c ent (NULit (Is env)) = case insertAtZeroCtx c ent env of
    Refl -> NULit (Is (insertAt c ent env))
needUsageShift c ent (NUMultOne (Is env)) = case insertAtZeroCtx c ent env of
    Refl -> NUMultOne (Is (insertAt c ent env))
needUsageShift c ent (NUMultMany (Is env)) = case insertAtZeroCtx c ent env of
    Refl -> NUMultMany (Is (insertAt c ent env))
needUsageShift c ent (NUMultMul dp dq) =
    let l = sameLenTrans (sameLenSym (needUsageOkLen dp)) (needUsageOkLen dq)
     in case insertAtAddCtx c UZero UZero l of
            Refl -> NUMultMul (needUsageShift c ent dp) (needUsageShift c ent dq)
needUsageShift c ent (NUSubMult s d) = NUSubMult s (needUsageShift c ent d)
needUsageShift c ent (NULam d sub) = NULam (needUsageShift (Succ c) ent d) sub
needUsageShift c ent (NUApp (Is pm) df da) =
    let lda = needUsageOkLen da
        l = sameLenTrans (sameLenSym (needUsageOkLen df)) (scaleCtxLen pm lda)
     in case sameLenR lda of
            Is deltaA -> case uScaleZeroEq pm of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c pm UZero deltaA of
                        Refl -> NUApp (Is pm) (needUsageShift c ent df) (needUsageShift c ent da)
needUsageShift c ent (NUBox d sub) = NUBox (needUsageShift (Succ c) ent d) sub
needUsageShift c ent (NUUnbox d) = NUUnbox (needUsageShift c ent d)
needUsageShift c ent (NUCoLam d sub) = NUCoLam (needUsageShift (Succ c) ent d) sub
needUsageShift c ent (NUCoApp d) = NUCoApp (needUsageShift c ent d)
needUsageShift c ent (NUCon ld li dfs) = NUCon ld li (rFieldsUsageShift c ent dfs)
needUsageShift c ent (NUCase (Is q) ld ds da) =
    let lds = needUsageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (rAltsUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case uScaleZeroEq q of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c q UZero deltaS of
                        Refl -> NUCase (Is q) ld (needUsageShift c ent ds) (rAltsUsageShift c ent da)
needUsageShift c ent (NUCaseR (Is q) ld ds da) =
    let lds = needUsageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (rAltsRUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case uScaleZeroEq q of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c q UZero deltaS of
                        Refl -> NUCaseR (Is q) ld (needUsageShift c ent ds) (rAltsRUsageShift c ent da)
needUsageShift c ent (NUCaseLit (Is q) (Is arms) (Is def) ds da) =
    let lds = needUsageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (rLitAltsUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case uScaleZeroEq q of
                Refl -> case insertAtAddCtx c UZero UZero l of
                    Refl -> case insertAtScaleCtx c q UZero deltaS of
                        Refl -> case shiftAppendRDef (Succ c) arms def of
                            Refl -> NUCaseLit (Is q) (Is (shiftRTerms (Succ c) arms)) (Is (shiftRTerm (Succ c) def)) (needUsageShift c ent ds) (rLitAltsUsageShift c ent da)
needUsageShift c ent (NULetLive (Is pm) de db sub) = case needUsageOkLen db of
    SameLenCons _ _ lb ->
        let lde = needUsageOkLen de
            l = sameLenTrans (sameLenSym lb) (scaleCtxLen pm lde)
         in case sameLenR lde of
                Is deltaE -> case uScaleZeroEq pm of
                    Refl -> case insertAtAddCtx c UZero UZero l of
                        Refl -> case insertAtScaleCtx c pm UZero deltaE of
                            Refl -> NULetLive (Is pm) (needUsageShift c ent de) (needUsageShift (Succ c) ent db) sub
needUsageShift c ent (NULetSpent (Is v) rv dv db sub) =
    NULetSpent (Is (shiftRTerm c v)) (shiftRValue c v rv) (needUsageShift c ent dv) (needUsageShift (Succ c) ent db) sub
needUsageShift c ent (NUFix de) = case needUsageOkLen de of
    SameLenCons _ _ l -> case sameLenR l of
        Is deltaE -> case insertAtScaleCtx c MMany UZero deltaE of
            Refl -> NUFix (needUsageShift (Succ c) ent de)
needUsageShift c ent (NUAbsurd bf l) =
    NUAbsurd (insertAtBF c UZero BFZero bf) (insertAtLen c ent UZero l)

-- | Append @pre@ onto @env@ and @zeroCtx pre@ onto @delta@ via @shiftN@.
appendLEnv :: LEnv -> LEnv -> LEnv
appendLEnv [] ys = ys
appendLEnv (x : xs) ys = x : appendLEnv xs ys

-- | Append two usage contexts.
appendCtx :: UsageCtx -> UsageCtx -> UsageCtx
appendCtx [] ys = ys
appendCtx (x : xs) ys = x : appendCtx xs ys

-- | Length of a list as a 'Nat'.
listLen :: List a -> Nat
listLen [] = Zero
listLen (_ : xs) = Succ (listLen xs)

-- | Iterated weakening of 'NeedUsageOk' across a prefix of binders @pre@.
needUsageShiftN ::
    foreach (pre :: LEnv) ->
    NeedUsageOk lsig env e a delta ->
    NeedUsageOk lsig (appendLEnv pre env) (shiftN (listLen pre) e) a (appendCtx (zeroCtx pre) delta)
needUsageShiftN [] d = d
needUsageShiftN (ent : pre) d = needUsageShift Zero ent (needUsageShiftN pre d)

-- | Result of substitution on 'NeedUsageOk'.
data NeedSubstResult lsig env e a bound where
    NeedSubstResult ::
        foreach (delta :: UsageCtx) ->
        NeedUsageOk lsig env e a delta ->
        SubCtx delta bound ->
        NeedSubstResult lsig env e a bound

-- | Result of substitution on 'RFieldsUsageOk'.
data RFieldsSubstResult lsig env ord fs es bound where
    RFieldsSubstResult ::
        foreach (delta :: UsageCtx) ->
        RFieldsUsageOk lsig env ord fs es delta ->
        SubCtx delta bound ->
        RFieldsSubstResult lsig env ord fs es bound

-- | Result of substitution on 'RAltsUsageOk'.
data RAltsSubstResult lsig env q cs alts r bound where
    RAltsSubstResult ::
        foreach (delta :: UsageCtx) ->
        RAltsUsageOk lsig env q cs alts r delta ->
        SubCtx delta bound ->
        RAltsSubstResult lsig env q cs alts r bound

-- | Result of substitution on 'RAltsRUsageOk'.
data RAltsRSubstResult lsig env q cs alts r bound where
    RAltsRSubstResult ::
        foreach (delta :: UsageCtx) ->
        RAltsRUsageOk lsig env q cs alts r delta ->
        SubCtx delta bound ->
        RAltsRSubstResult lsig env q cs alts r bound

-- | Result of substitution on 'RLitAltsUsageOk'.
data RLitAltsSubstResult lsig env q arms r bound where
    RLitAltsSubstResult ::
        foreach (delta :: UsageCtx) ->
        RLitAltsUsageOk lsig env q arms r delta ->
        SubCtx delta bound ->
        RLitAltsSubstResult lsig env q arms r bound

-- | Helper: @substRTerm@ preserves 'RValue'.
substRValueNeed :: foreach (c :: Nat) (s :: RTerm) (v :: RTerm) -> RValue v -> RValue (substRTerm c s v)
substRValueNeed _ _ (RLam _) RVLam = RVLam
substRValueNeed _ _ (RBox _) RVBox = RVBox
substRValueNeed _ _ (RCoLam _) RVCoLam = RVCoLam
substRValueNeed _ _ (RLit _) RVLit = RVLit
substRValueNeed c s (RCon _ _ ord es) (RVCon r) = RVCon (substFieldsReadyR c s ord es r)
  where
    substFieldsReadyR ::
        foreach (k :: Nat) (u :: RTerm) (o :: List SlotTag) (ts :: List RTerm) ->
        FieldsReady RLit o ts ->
        FieldsReady RLit o (substRTerms k u ts)
    substFieldsReadyR _ _ [] _ ReadyEnd = ReadyEnd
    substFieldsReadyR k u (_ : o) (RLit _ : ts) (ReadyPrim rest) = ReadyPrim (substFieldsReadyR k u o ts rest)
    substFieldsReadyR k u (_ : o) (_ : ts) (ReadyLazy t rest) = ReadyLazy t (substFieldsReadyR k u o ts rest)
    substFieldsReadyR k u (_ : o) ts (ReadyErased t rest) = ReadyErased t (substFieldsReadyR k u o ts rest)

-- | Irrelevant substitution for 'RFieldsUsageOk'.
rFieldsUsageSubstIrrel ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c LEIrrel ->
    RFieldsUsageOk lsig env ord fs es delta ->
    RFieldsSubstResult lsig (removeAt c env) ord fs (substRTerms c s es) (removeAt c delta)
rFieldsUsageSubstIrrel c _ _ (RFUsNil (Is env)) = case removeAtZeroCtx c env of
    Refl -> RFieldsSubstResult (zeroCtx (removeAt c env)) (RFUsNil (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
rFieldsUsageSubstIrrel c s lc (RFUsTy dr) = case rFieldsUsageSubstIrrel c s lc dr of
    RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTy dr') sub
rFieldsUsageSubstIrrel c s lc (RFUsTyK dr) = case rFieldsUsageSubstIrrel c s lc dr of
    RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyK dr') sub
rFieldsUsageSubstIrrel c s lc (RFUsTyArr dr) = case rFieldsUsageSubstIrrel c s lc dr of
    RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyArr dr') sub
rFieldsUsageSubstIrrel c s lc (RFUsCo dr) = case rFieldsUsageSubstIrrel c s lc dr of
    RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsCo dr') sub
rFieldsUsageSubstIrrel c s lc (RFUsTm (Is m) de dr) =
    let lde = needUsageOkLen de
        l = sameLenTrans (sameLenSym (scaleCtxLen m lde)) (rFieldsUsageOkLen dr)
     in case sameLenR lde of
            Is deltaE -> case (needUsageSubstIrrel c s lc de, rFieldsUsageSubstIrrel c s lc dr) of
                (NeedSubstResult dE' de' subE, RFieldsSubstResult dR' dr' subR) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c m deltaE of
                            Refl -> RFieldsSubstResult (addCtx (scaleCtx m dE') dR') (RFUsTm (Is m) de' dr') (subCtxAdd (subCtxScaleBF m m (needUsageOkBF de') SMRefl subE) subR)
rFieldsUsageSubstIrrel c s lc (RFUsPrim (Is m) de dr) =
    let lde = needUsageOkLen de
        l = sameLenTrans (sameLenSym (scaleCtxLen m lde)) (rFieldsUsageOkLen dr)
     in case sameLenR lde of
            Is deltaE -> case (needUsageSubstIrrel c s lc de, rFieldsUsageSubstIrrel c s lc dr) of
                (NeedSubstResult dE' de' subE, RFieldsSubstResult dR' dr' subR) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c m deltaE of
                            Refl -> RFieldsSubstResult (addCtx (scaleCtx m dE') dR') (RFUsPrim (Is m) de' dr') (subCtxAdd (subCtxScaleBF m m (needUsageOkBF de') SMRefl subE) subR)

-- | Irrelevant substitution for 'RAltsUsageOk'.
rAltsUsageSubstIrrel ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c LEIrrel ->
    RAltsUsageOk lsig env q cs alts r delta ->
    RAltsSubstResult lsig (removeAt c env) q cs (substRTerms c s alts) r (removeAt c delta)
rAltsUsageSubstIrrel c _ _ (RAUsEmpty bf l) =
    case sameLenR (removeAtLen c l) of
        Is dRem -> RAltsSubstResult dRem (RAUsEmpty (removeAtBF c bf) (removeAtLen c l)) (subCtxRefl dRem)
rAltsUsageSubstIrrel c s lc (RAUsOne d) = case needUsageSubstIrrel c s lc d of
    NeedSubstResult d' de' sub -> RAltsSubstResult d' (RAUsOne de') sub
rAltsUsageSubstIrrel c s lc (RAUsCons d dr) =
    let l = sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsUsageOkLen dr)
     in case (needUsageSubstIrrel c s lc d, rAltsUsageSubstIrrel c s lc dr) of
            (NeedSubstResult d1' d' sub1, RAltsSubstResult d2' dr' sub2) ->
                case removeAtSupCtx c l of
                    Refl ->
                        let lRem = removeAtLen c l
                         in RAltsSubstResult (supCtx d1' d2') (RAUsCons d' dr') (subCtxSupLub (subCtxTrans sub1 (subCtxSupL lRem)) (subCtxTrans sub2 (subCtxSupR lRem)))

-- | Irrelevant substitution for 'RAltsRUsageOk'.
rAltsRUsageSubstIrrel ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c LEIrrel ->
    RAltsRUsageOk lsig env q cs alts r delta ->
    RAltsRSubstResult lsig (removeAt c env) q cs (substRTerms c s alts) r (removeAt c delta)
rAltsRUsageSubstIrrel c _ _ (RARUsEmpty bf l) =
    case sameLenR (removeAtLen c l) of
        Is dRem -> RAltsRSubstResult dRem (RARUsEmpty (removeAtBF c bf) (removeAtLen c l)) (subCtxRefl dRem)
rAltsRUsageSubstIrrel c s lc (RARUsOne d) = case needUsageSubstIrrel c s lc d of
    NeedSubstResult d' de' sub -> RAltsRSubstResult d' (RARUsOne de') sub
rAltsRUsageSubstIrrel c s lc (RARUsCons d dr) =
    let l = sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsRUsageOkLen dr)
     in case (needUsageSubstIrrel c s lc d, rAltsRUsageSubstIrrel c s lc dr) of
            (NeedSubstResult d1' d' sub1, RAltsRSubstResult d2' dr' sub2) ->
                case removeAtSupCtx c l of
                    Refl ->
                        let lRem = removeAtLen c l
                         in RAltsRSubstResult (supCtx d1' d2') (RARUsCons d' dr') (subCtxSupLub (subCtxTrans sub1 (subCtxSupL lRem)) (subCtxTrans sub2 (subCtxSupR lRem)))

-- | Irrelevant substitution for 'RLitAltsUsageOk'.
rLitAltsUsageSubstIrrel ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c LEIrrel ->
    RLitAltsUsageOk lsig env q arms r delta ->
    RLitAltsSubstResult lsig (removeAt c env) q (substRTerms (Succ c) (shiftRTerm Zero s) arms) r (removeAt c delta)
rLitAltsUsageSubstIrrel c s lc (RLUsNil d sub0) = case needUsageSubstIrrel (Succ c) (shiftRTerm Zero s) (LThere lc) d of
    NeedSubstResult dRes_ d'Der (SCCons _ u0 subH subT) -> case dRes_ of
        _ : d' ->
            RLitAltsSubstResult d' (RLUsNil d'Der (subUsageTrans u0 subH sub0)) subT
rLitAltsUsageSubstIrrel c s lc (RLUsCons d sub0 dr) = case needUsageOkLen d of
    SameLenCons _ _ ld ->
        let l = sameLenTrans (sameLenSym ld) (rLitAltsUsageOkLen dr)
         in case (needUsageSubstIrrel (Succ c) (shiftRTerm Zero s) (LThere lc) d, rLitAltsUsageSubstIrrel c s lc dr) of
                (NeedSubstResult dRes_ d' (SCCons _ u0 subH sub1), RLitAltsSubstResult d2' dr' sub2) -> case dRes_ of
                    _ : d1' ->
                        case removeAtSupCtx c l of
                            Refl ->
                                let lRem = removeAtLen c l
                                 in RLitAltsSubstResult (supCtx d1' d2') (RLUsCons d' (subUsageTrans u0 subH sub0) dr') (subCtxSupLub (subCtxTrans sub1 (subCtxSupL lRem)) (subCtxTrans sub2 (subCtxSupR lRem)))

-- | Irrelevant substitution on 'NeedUsageOk' (for 'NUnbox', 'NCoBeta', and erased witnesses).
needUsageSubstIrrel ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c LEIrrel ->
    NeedUsageOk lsig env e a delta ->
    NeedSubstResult lsig (removeAt c env) (substRTerm c s e) a (removeAt c delta)
needUsageSubstIrrel c _ lc (NUVar (Is env) (Is x) lx) = case thickLookup env c x lx of
    TLHit _ lxAtC _ _ -> case lookupUnique lc lxAtC of {}
    TLMiss y eq ly eqRem _ -> case eq of
        Refl -> case eqRem of
            Refl -> NeedSubstResult (singleCtx (removeAt c env) y) (NUVar (Is (removeAt c env)) (Is y) ly) (subCtxRefl (singleCtx (removeAt c env) y))
needUsageSubstIrrel c _ _ (NULit (Is env)) = case removeAtZeroCtx c env of
    Refl -> NeedSubstResult (zeroCtx (removeAt c env)) (NULit (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
needUsageSubstIrrel c _ _ (NUMultOne (Is env)) = case removeAtZeroCtx c env of
    Refl -> NeedSubstResult (zeroCtx (removeAt c env)) (NUMultOne (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
needUsageSubstIrrel c _ _ (NUMultMany (Is env)) = case removeAtZeroCtx c env of
    Refl -> NeedSubstResult (zeroCtx (removeAt c env)) (NUMultMany (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
needUsageSubstIrrel c s lc (NUMultMul dp dq) =
    let l = sameLenTrans (sameLenSym (needUsageOkLen dp)) (needUsageOkLen dq)
     in case (needUsageSubstIrrel c s lc dp, needUsageSubstIrrel c s lc dq) of
            (NeedSubstResult dp' dpD subP, NeedSubstResult dq' dqD subQ) ->
                case removeAtAddCtx c l of
                    Refl -> NeedSubstResult (addCtx dp' dq') (NUMultMul dpD dqD) (subCtxAdd subP subQ)
needUsageSubstIrrel c s lc (NUSubMult subS d) = case needUsageSubstIrrel c s lc d of
    NeedSubstResult d' de' sub -> NeedSubstResult d' (NUSubMult subS de') sub
needUsageSubstIrrel c s lc (NULam d sub0) = case needUsageSubstIrrel (Succ c) (shiftRTerm Zero s) (LThere lc) d of
    NeedSubstResult dRes_ d' (SCCons _ u0 subH subT) -> case dRes_ of _ : db' -> NeedSubstResult db' (NULam d' (subUsageTrans u0 subH sub0)) subT
needUsageSubstIrrel c s lc (NUApp (Is pm) df da) =
    let lda = needUsageOkLen da
        l = sameLenTrans (sameLenSym (needUsageOkLen df)) (scaleCtxLen pm lda)
     in case sameLenR lda of
            Is deltaA -> case (needUsageSubstIrrel c s lc df, needUsageSubstIrrel c s lc da) of
                (NeedSubstResult df' dfD subF, NeedSubstResult da' daD subA) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c pm deltaA of
                            Refl -> NeedSubstResult (addCtx df' (scaleCtx pm da')) (NUApp (Is pm) dfD daD) (subCtxAdd subF (subCtxScaleBF pm pm (needUsageOkBF daD) SMRefl subA))
needUsageSubstIrrel c s lc (NUBox d sub0) = case needUsageSubstIrrel (Succ c) (shiftRTerm Zero s) (LThere lc) d of
    NeedSubstResult dRes_ d' (SCCons _ u0 subH subT) -> case dRes_ of _ : db' -> NeedSubstResult db' (NUBox d' (subUsageTrans u0 subH sub0)) subT
needUsageSubstIrrel c s lc (NUUnbox d) = case needUsageSubstIrrel c s lc d of
    NeedSubstResult d' de' sub -> NeedSubstResult d' (NUUnbox de') sub
needUsageSubstIrrel c s lc (NUCoLam d sub0) = case needUsageSubstIrrel (Succ c) (shiftRTerm Zero s) (LThere lc) d of
    NeedSubstResult dRes_ d' (SCCons _ u0 subH subT) -> case dRes_ of _ : db' -> NeedSubstResult db' (NUCoLam d' (subUsageTrans u0 subH sub0)) subT
needUsageSubstIrrel c s lc (NUCoApp d) = case needUsageSubstIrrel c s lc d of
    NeedSubstResult d' de' sub -> NeedSubstResult d' (NUCoApp de') sub
needUsageSubstIrrel c s lc (NUCon ld li dfs) = case rFieldsUsageSubstIrrel c s lc dfs of
    RFieldsSubstResult d' dfs' sub -> NeedSubstResult d' (NUCon ld li dfs') sub
needUsageSubstIrrel c s lc (NUCase (Is q) ld ds da) =
    let lds = needUsageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (rAltsUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case (needUsageSubstIrrel c s lc ds, rAltsUsageSubstIrrel c s lc da) of
                (NeedSubstResult ds' dsD subS, RAltsSubstResult da' daD subA) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c q deltaS of
                            Refl -> NeedSubstResult (addCtx (scaleCtx q ds') da') (NUCase (Is q) ld dsD daD) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) subA)
needUsageSubstIrrel c s lc (NUCaseR (Is q) ld ds da) =
    let lds = needUsageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (rAltsRUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case (needUsageSubstIrrel c s lc ds, rAltsRUsageSubstIrrel c s lc da) of
                (NeedSubstResult ds' dsD subS, RAltsRSubstResult da' daD subA) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c q deltaS of
                            Refl -> NeedSubstResult (addCtx (scaleCtx q ds') da') (NUCaseR (Is q) ld dsD daD) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) subA)
needUsageSubstIrrel c s lc (NUCaseLit (Is q) (Is arms) (Is def) ds da) =
    let lds = needUsageOkLen ds
        l = sameLenTrans (sameLenSym (scaleCtxLen q lds)) (rLitAltsUsageOkLen da)
     in case sameLenR lds of
            Is deltaS -> case (needUsageSubstIrrel c s lc ds, rLitAltsUsageSubstIrrel c s lc da) of
                (NeedSubstResult ds' dsD subS, RLitAltsSubstResult da' daD subA) ->
                    case removeAtAddCtx c l of
                        Refl -> case removeAtScaleCtx c q deltaS of
                            Refl -> case substAppendRDef (Succ c) (shiftRTerm Zero s) arms def of
                                Refl ->
                                    NeedSubstResult
                                        (addCtx (scaleCtx q ds') da')
                                        (NUCaseLit (Is q) (Is (substRTerms (Succ c) (shiftRTerm Zero s) arms)) (Is (substRTerm (Succ c) (shiftRTerm Zero s) def)) dsD daD)
                                        (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) subA)
needUsageSubstIrrel c s lc (NULetLive (Is pm) de db sub0) = case needUsageOkLen db of
    SameLenCons _ _ lb ->
        let lde = needUsageOkLen de
            l = sameLenTrans (sameLenSym lb) (scaleCtxLen pm lde)
         in case sameLenR lde of
                Is deltaE -> case (needUsageSubstIrrel c s lc de, needUsageSubstIrrel (Succ c) (shiftRTerm Zero s) (LThere lc) db) of
                    (NeedSubstResult de' deD subE, NeedSubstResult dRes_ dbD (SCCons _ u0 subH subB)) -> case dRes_ of
                        _ : db' ->
                            case removeAtAddCtx c l of
                                Refl -> case removeAtScaleCtx c pm deltaE of
                                    Refl -> NeedSubstResult (addCtx db' (scaleCtx pm de')) (NULetLive (Is pm) deD dbD (subUsageTrans u0 subH sub0)) (subCtxAdd subB (subCtxScaleBF pm pm (needUsageOkBF deD) SMRefl subE))
needUsageSubstIrrel c s lc (NULetSpent (Is v) rv dv db sub0) =
    case (needUsageSubstIrrel c s lc dv, needUsageSubstIrrel (Succ c) (shiftRTerm Zero s) (LThere lc) db) of
        (NeedSubstResult _ dvD _, NeedSubstResult dRes_ dbD (SCCons _ u0 subH subB)) -> case dRes_ of
            _ : db' ->
                NeedSubstResult db' (NULetSpent (Is (substRTerm c s v)) (substRValueNeed c s v rv) dvD dbD (subUsageTrans u0 subH sub0)) subB
needUsageSubstIrrel c s lc (NUFix de) = case needUsageOkLen de of
    SameLenCons _ _ l -> case sameLenR l of
        Is deltaE -> case needUsageSubstIrrel (Succ c) (shiftRTerm Zero s) (LThere lc) de of
            NeedSubstResult dRes_ deD (SCCons _ _ _ subE) -> case dRes_ of
                _ : de' ->
                    case needUsageOkBF deD of
                        BFCCons _ _ bfDeD -> case removeAtScaleCtx c MMany deltaE of
                            Refl -> NeedSubstResult (scaleCtx MMany de') (NUFix deD) (subCtxScaleBF MMany MMany bfDeD SMRefl subE)
needUsageSubstIrrel c _ _ (NUAbsurd bf l) =
    case sameLenR (removeAtLen c l) of
        Is dRem -> NeedSubstResult dRem (NUAbsurd (removeAtBF c bf) (removeAtLen c l)) (subCtxRefl dRem)

-- | Runtime term substitution for 'RFieldsUsageOk'.
rFieldsUsageSubstTerm ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c (LETerm b) ->
    NeedUsageOk lsig (removeAt c env) s b deltaV ->
    RFieldsUsageOk lsig env ord fs es delta ->
    RFieldsSubstResult lsig (removeAt c env) ord fs (substRTerms c s es) (combineSubstCtx c delta deltaV)
rFieldsUsageSubstTerm c _ _ dv (RFUsNil (Is env)) =
    let ldv = needUsageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> RFieldsSubstResult (zeroCtx (removeAt c env)) (RFUsNil (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
rFieldsUsageSubstTerm c s lc dv (RFUsTy dr) = case rFieldsUsageSubstTerm c s lc dv dr of
    RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTy dr') sub
rFieldsUsageSubstTerm c s lc dv (RFUsTyK dr) = case rFieldsUsageSubstTerm c s lc dv dr of
    RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyK dr') sub
rFieldsUsageSubstTerm c s lc dv (RFUsTyArr dr) = case rFieldsUsageSubstTerm c s lc dv dr of
    RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyArr dr') sub
rFieldsUsageSubstTerm c s lc dv (RFUsCo dr) = case rFieldsUsageSubstTerm c s lc dv dr of
    RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsCo dr') sub
rFieldsUsageSubstTerm c s lc dv (RFUsTm (Is m) de dr) =
    let lde = needUsageOkLen de
        ldr = rFieldsUsageOkLen dr
        ldv = needUsageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen m lde)) ldr
     in case (sameLenR lde, sameLenR ldr, sameLenR ldv) of
            (Is deltaE, Is deltaR, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv de, rFieldsUsageSubstTerm c s lc dv dr) of
                    (NeedSubstResult dE' de' subE, RFieldsSubstResult dR' dr' subR) ->
                        let lRemE = sameLenTrans (sameLenSym (removeAtLen c lde)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen m lde))) ldv
                            bfE = needUsageOkBF de
                            bfR = rFieldsUsageOkBF dr
                            bfV = needUsageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF m m (needUsageOkBF de') SMRefl subE) (combineSubstScale c m deltaE deltaV lRemE bfE bfV)
                            subComb = combineSubstAdd c (scaleCtx m deltaE) deltaR deltaV l12 lRemSc (scaleCtxBF m bfE) bfR bfV
                         in RFieldsSubstResult (addCtx (scaleCtx m dE') dR') (RFUsTm (Is m) de' dr') (subCtxTrans (subCtxAdd subScale subR) subComb)
rFieldsUsageSubstTerm c s lc dv (RFUsPrim (Is m) de dr) =
    let lde = needUsageOkLen de
        ldr = rFieldsUsageOkLen dr
        ldv = needUsageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen m lde)) ldr
     in case (sameLenR lde, sameLenR ldr, sameLenR ldv) of
            (Is deltaE, Is deltaR, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv de, rFieldsUsageSubstTerm c s lc dv dr) of
                    (NeedSubstResult dE' de' subE, RFieldsSubstResult dR' dr' subR) ->
                        let lRemE = sameLenTrans (sameLenSym (removeAtLen c lde)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen m lde))) ldv
                            bfE = needUsageOkBF de
                            bfR = rFieldsUsageOkBF dr
                            bfV = needUsageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF m m (needUsageOkBF de') SMRefl subE) (combineSubstScale c m deltaE deltaV lRemE bfE bfV)
                            subComb = combineSubstAdd c (scaleCtx m deltaE) deltaR deltaV l12 lRemSc (scaleCtxBF m bfE) bfR bfV
                         in RFieldsSubstResult (addCtx (scaleCtx m dE') dR') (RFUsPrim (Is m) de' dr') (subCtxTrans (subCtxAdd subScale subR) subComb)

-- | Runtime term substitution for 'RAltsUsageOk'.
rAltsUsageSubstTerm ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c (LETerm b) ->
    NeedUsageOk lsig (removeAt c env) s b deltaV ->
    RAltsUsageOk lsig env q cs alts r delta ->
    RAltsSubstResult lsig (removeAt c env) q cs (substRTerms c s alts) r (combineSubstCtx c delta deltaV)
rAltsUsageSubstTerm c _ _ dv (RAUsEmpty bf l) =
    case (sameLenR l, sameLenR (needUsageOkLen dv)) of
        (Is delta, Is deltaV) ->
            let lComb = combineSubstCtxLen c delta l (needUsageOkLen dv)
                bfComb = combineSubstCtxBF c delta (sameLenTrans (sameLenSym (removeAtLen c l)) (needUsageOkLen dv)) bf (needUsageOkBF dv)
             in RAltsSubstResult (combineSubstCtx c delta deltaV) (RAUsEmpty bfComb lComb) (subCtxRefl (combineSubstCtx c delta deltaV))
rAltsUsageSubstTerm c s lc dv (RAUsOne d) = case needUsageSubstTerm c s lc dv d of
    NeedSubstResult d' de' sub -> RAltsSubstResult d' (RAUsOne de') sub
rAltsUsageSubstTerm c s lc dv (RAUsCons d dr) =
    let l1 = needUsageOkLen d
        l2 = rAltsUsageOkLen dr
        l12 = sameLenTrans (sameLenSym l1) l2
     in case (sameLenR l1, sameLenR l2, sameLenR (needUsageOkLen dv)) of
            (Is d1, Is d2, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv d, rAltsUsageSubstTerm c s lc dv dr) of
                    (NeedSubstResult d1' d' sub1, RAltsSubstResult d2' dr' sub2) ->
                        let lC1 = combineSubstCtxLen c d1 l1 (needUsageOkLen dv)
                            lC2 = combineSubstCtxLen c d2 l2 (needUsageOkLen dv)
                            lC12 = sameLenTrans (sameLenSym lC1) lC2
                            subSup = subCtxSupLub (subCtxTrans sub1 (subCtxSupL lC12)) (subCtxTrans sub2 (subCtxSupR lC12))
                         in RAltsSubstResult (supCtx d1' d2') (RAUsCons d' dr') (subCtxTrans subSup (combineSubstSup c d1 d2 deltaV l12 (needUsageOkBF d) (rAltsUsageOkBF dr) (needUsageOkBF dv)))

-- | Runtime term substitution for 'RAltsRUsageOk'.
rAltsRUsageSubstTerm ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c (LETerm b) ->
    NeedUsageOk lsig (removeAt c env) s b deltaV ->
    RAltsRUsageOk lsig env q cs alts r delta ->
    RAltsRSubstResult lsig (removeAt c env) q cs (substRTerms c s alts) r (combineSubstCtx c delta deltaV)
rAltsRUsageSubstTerm c _ _ dv (RARUsEmpty bf l) =
    case (sameLenR l, sameLenR (needUsageOkLen dv)) of
        (Is delta, Is deltaV) ->
            let lComb = combineSubstCtxLen c delta l (needUsageOkLen dv)
                bfComb = combineSubstCtxBF c delta (sameLenTrans (sameLenSym (removeAtLen c l)) (needUsageOkLen dv)) bf (needUsageOkBF dv)
             in RAltsRSubstResult (combineSubstCtx c delta deltaV) (RARUsEmpty bfComb lComb) (subCtxRefl (combineSubstCtx c delta deltaV))
rAltsRUsageSubstTerm c s lc dv (RARUsOne d) = case needUsageSubstTerm c s lc dv d of
    NeedSubstResult d' de' sub -> RAltsRSubstResult d' (RARUsOne de') sub
rAltsRUsageSubstTerm c s lc dv (RARUsCons d dr) =
    let l1 = needUsageOkLen d
        l2 = rAltsRUsageOkLen dr
        l12 = sameLenTrans (sameLenSym l1) l2
     in case (sameLenR l1, sameLenR l2, sameLenR (needUsageOkLen dv)) of
            (Is d1, Is d2, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv d, rAltsRUsageSubstTerm c s lc dv dr) of
                    (NeedSubstResult d1' d' sub1, RAltsRSubstResult d2' dr' sub2) ->
                        let lC1 = combineSubstCtxLen c d1 l1 (needUsageOkLen dv)
                            lC2 = combineSubstCtxLen c d2 l2 (needUsageOkLen dv)
                            lC12 = sameLenTrans (sameLenSym lC1) lC2
                            subSup = subCtxSupLub (subCtxTrans sub1 (subCtxSupL lC12)) (subCtxTrans sub2 (subCtxSupR lC12))
                         in RAltsRSubstResult (supCtx d1' d2') (RARUsCons d' dr') (subCtxTrans subSup (combineSubstSup c d1 d2 deltaV l12 (needUsageOkBF d) (rAltsRUsageOkBF dr) (needUsageOkBF dv)))

-- | Runtime term substitution for 'RLitAltsUsageOk'.
rLitAltsUsageSubstTerm ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c (LETerm b) ->
    NeedUsageOk lsig (removeAt c env) s b deltaV ->
    RLitAltsUsageOk lsig env q arms r delta ->
    RLitAltsSubstResult lsig (removeAt c env) q (substRTerms (Succ c) (shiftRTerm Zero s) arms) r (combineSubstCtx c delta deltaV)
rLitAltsUsageSubstTerm c s lc dv (RLUsNil d sub0) = case (needUsageOkLen d, needUsageOkBF d, sameLenR (needUsageOkLen dv)) of
    (SameLenCons _ u0 ld, BFCCons _ _ bfd, Is deltaV) -> case sameLenR ld of
        Is deltaD ->
            let dv' = needUsageShift Zero (LETerm LBase) dv
             in case combineSubstBinder c u0 deltaD deltaV bfd of
                    Refl -> case needUsageSubstTerm (Succ c) (shiftRTerm Zero s) (LThere lc) dv' d of
                        NeedSubstResult dRes_ d'Der (SCCons _ _ subH subT) -> case dRes_ of
                            _ : d' ->
                                RLitAltsSubstResult d' (RLUsNil d'Der (subUsageTrans u0 subH sub0)) subT
rLitAltsUsageSubstTerm c s lc dv (RLUsCons d sub0 dr) = case (needUsageOkLen d, needUsageOkBF d, sameLenR (needUsageOkLen dv)) of
    (SameLenCons _ u0 ld, BFCCons _ _ bfd, Is deltaV) ->
        let l2 = rLitAltsUsageOkLen dr
            l12 = sameLenTrans (sameLenSym ld) l2
         in case (sameLenR ld, sameLenR l2) of
                (Is d1, Is d2) ->
                    let dv' = needUsageShift Zero (LETerm LBase) dv
                     in case combineSubstBinder c u0 d1 deltaV bfd of
                            Refl -> case (needUsageSubstTerm (Succ c) (shiftRTerm Zero s) (LThere lc) dv' d, rLitAltsUsageSubstTerm c s lc dv dr) of
                                (NeedSubstResult dRes_ d' (SCCons _ _ subH sub1), RLitAltsSubstResult d2' dr' sub2) -> case dRes_ of
                                    _ : d1' ->
                                        let lC1 = combineSubstCtxLen c d1 ld (needUsageOkLen dv)
                                            lC2 = combineSubstCtxLen c d2 l2 (needUsageOkLen dv)
                                            lC12 = sameLenTrans (sameLenSym lC1) lC2
                                            subSup = subCtxSupLub (subCtxTrans sub1 (subCtxSupL lC12)) (subCtxTrans sub2 (subCtxSupR lC12))
                                         in RLitAltsSubstResult (supCtx d1' d2') (RLUsCons d' (subUsageTrans u0 subH sub0) dr') (subCtxTrans subSup (combineSubstSup c d1 d2 deltaV l12 bfd (rLitAltsUsageOkBF dr) (needUsageOkBF dv)))

-- | Runtime term substitution on 'NeedUsageOk'.
needUsageSubstTerm ::
    foreach (c :: Nat) (s :: RTerm) ->
    Lookup env c (LETerm b) ->
    NeedUsageOk lsig (removeAt c env) s b deltaV ->
    NeedUsageOk lsig env e a delta ->
    NeedSubstResult lsig (removeAt c env) (substRTerm c s e) a (combineSubstCtx c delta deltaV)
needUsageSubstTerm c _ lc dv (NUVar (Is env) (Is x) lx) =
    let ldv = needUsageOkLen dv
     in case sameLenR ldv of
            Is deltaV -> case thickLookup env c x lx of
                TLHit eq lxAtC eqRem eqAt -> case eq of
                    Refl -> case lookupUnique lc lxAtC of
                        Refl -> case eqRem of
                            Refl -> case eqAt of
                                Refl -> case scaleUOneCtx deltaV of
                                    Refl -> case addCtxZeroL ldv of
                                        Refl -> NeedSubstResult deltaV dv (subCtxRefl deltaV)
                TLMiss y eq ly eqRem eqAt -> case eq of
                    Refl -> case eqRem of
                        Refl -> case eqAt of
                            Refl -> case scaleUZeroCtx ldv of
                                Refl -> case addCtxZeroR (singleCtxLen (removeAt c env) y) of
                                    Refl -> NeedSubstResult (singleCtx (removeAt c env) y) (NUVar (Is (removeAt c env)) (Is y) ly) (subCtxRefl (singleCtx (removeAt c env) y))
needUsageSubstTerm c _ _ dv (NULit (Is env)) =
    let ldv = needUsageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> NeedSubstResult (zeroCtx (removeAt c env)) (NULit (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
needUsageSubstTerm c _ _ dv (NUMultOne (Is env)) =
    let ldv = needUsageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> NeedSubstResult (zeroCtx (removeAt c env)) (NUMultOne (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
needUsageSubstTerm c _ _ dv (NUMultMany (Is env)) =
    let ldv = needUsageOkLen dv
     in case removeAtZeroCtx c env of
            Refl -> case usageAtZeroCtx c env of
                Refl -> case scaleUZeroCtx ldv of
                    Refl -> case addCtxZeroR (zeroCtxLen (removeAt c env)) of
                        Refl -> NeedSubstResult (zeroCtx (removeAt c env)) (NUMultMany (Is (removeAt c env))) (subCtxRefl (zeroCtx (removeAt c env)))
needUsageSubstTerm c s lc dv (NUMultMul dp dq) =
    let ldp = needUsageOkLen dp
        ldq = needUsageOkLen dq
        ldv = needUsageOkLen dv
        l12 = sameLenTrans (sameLenSym ldp) ldq
     in case (sameLenR ldp, sameLenR ldq, sameLenR ldv) of
            (Is deltaP, Is deltaQ, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv dp, needUsageSubstTerm c s lc dv dq) of
                    (NeedSubstResult dp' dpD subP, NeedSubstResult dq' dqD subQ) ->
                        let lRemP = sameLenTrans (sameLenSym (removeAtLen c ldp)) ldv
                            subComb = combineSubstAdd c deltaP deltaQ deltaV l12 lRemP (needUsageOkBF dp) (needUsageOkBF dq) (needUsageOkBF dv)
                         in NeedSubstResult (addCtx dp' dq') (NUMultMul dpD dqD) (subCtxTrans (subCtxAdd subP subQ) subComb)
needUsageSubstTerm c s lc dv (NUSubMult subS d) = case needUsageSubstTerm c s lc dv d of
    NeedSubstResult d' de' sub -> NeedSubstResult d' (NUSubMult subS de') sub
needUsageSubstTerm c s lc dv (NULam d sub0) = case (needUsageOkLen d, needUsageOkBF d, sameLenR (needUsageOkLen dv)) of
    (SameLenCons (LETerm a) u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = needUsageShift Zero (LETerm a) dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case needUsageSubstTerm (Succ c) (shiftRTerm Zero s) (LThere lc) dv' d of
                        NeedSubstResult dRes_ d' (SCCons _ _ subH subT) -> case dRes_ of
                            _ : db' ->
                                NeedSubstResult db' (NULam d' (subUsageTrans u0 subH sub0)) subT
needUsageSubstTerm c s lc dv (NUApp (Is pm) df da) =
    let ldf = needUsageOkLen df
        lda = needUsageOkLen da
        ldv = needUsageOkLen dv
        l12 = sameLenTrans (sameLenSym ldf) (scaleCtxLen pm lda)
     in case (sameLenR ldf, sameLenR lda, sameLenR ldv) of
            (Is deltaF, Is deltaA, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv df, needUsageSubstTerm c s lc dv da) of
                    (NeedSubstResult df' dfD subF, NeedSubstResult da' daD subA) ->
                        let lRemF = sameLenTrans (sameLenSym (removeAtLen c ldf)) ldv
                            lRemA = sameLenTrans (sameLenSym (removeAtLen c lda)) ldv
                            bfF = needUsageOkBF df
                            bfA = needUsageOkBF da
                            bfV = needUsageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF pm pm (needUsageOkBF daD) SMRefl subA) (combineSubstScale c pm deltaA deltaV lRemA bfA bfV)
                            subComb = combineSubstAdd c deltaF (scaleCtx pm deltaA) deltaV l12 lRemF bfF (scaleCtxBF pm bfA) bfV
                         in NeedSubstResult (addCtx df' (scaleCtx pm da')) (NUApp (Is pm) dfD daD) (subCtxTrans (subCtxAdd subF subScale) subComb)
needUsageSubstTerm c s lc dv (NUBox d sub0) = case (needUsageOkLen d, needUsageOkBF d, sameLenR (needUsageOkLen dv)) of
    (SameLenCons _ u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = needUsageShift Zero LEIrrel dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case needUsageSubstTerm (Succ c) (shiftRTerm Zero s) (LThere lc) dv' d of
                        NeedSubstResult dRes_ d' (SCCons _ _ subH subT) -> case dRes_ of _ : db' -> NeedSubstResult db' (NUBox d' (subUsageTrans u0 subH sub0)) subT
needUsageSubstTerm c s lc dv (NUUnbox d) = case needUsageSubstTerm c s lc dv d of
    NeedSubstResult d' de' sub -> NeedSubstResult d' (NUUnbox de') sub
needUsageSubstTerm c s lc dv (NUCoLam d sub0) = case (needUsageOkLen d, needUsageOkBF d, sameLenR (needUsageOkLen dv)) of
    (SameLenCons _ u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = needUsageShift Zero LEIrrel dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case needUsageSubstTerm (Succ c) (shiftRTerm Zero s) (LThere lc) dv' d of
                        NeedSubstResult dRes_ d' (SCCons _ _ subH subT) -> case dRes_ of _ : db' -> NeedSubstResult db' (NUCoLam d' (subUsageTrans u0 subH sub0)) subT
needUsageSubstTerm c s lc dv (NUCoApp d) = case needUsageSubstTerm c s lc dv d of
    NeedSubstResult d' de' sub -> NeedSubstResult d' (NUCoApp de') sub
needUsageSubstTerm c s lc dv (NUCon ld li dfs) = case rFieldsUsageSubstTerm c s lc dv dfs of
    RFieldsSubstResult d' dfs' sub -> NeedSubstResult d' (NUCon ld li dfs') sub
needUsageSubstTerm c s lc dv (NUCase (Is q) ld ds da) =
    let lds = needUsageOkLen ds
        lda = rAltsUsageOkLen da
        ldv = needUsageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen q lds)) lda
     in case (sameLenR lds, sameLenR lda, sameLenR ldv) of
            (Is deltaS, Is deltaA, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv ds, rAltsUsageSubstTerm c s lc dv da) of
                    (NeedSubstResult ds' dsD subS, RAltsSubstResult da' daD subA) ->
                        let lRemS = sameLenTrans (sameLenSym (removeAtLen c lds)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q lds))) ldv
                            bfS = needUsageOkBF ds
                            bfA = rAltsUsageOkBF da
                            bfV = needUsageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) (combineSubstScale c q deltaS deltaV lRemS bfS bfV)
                            subComb = combineSubstAdd c (scaleCtx q deltaS) deltaA deltaV l12 lRemSc (scaleCtxBF q bfS) bfA bfV
                         in NeedSubstResult (addCtx (scaleCtx q ds') da') (NUCase (Is q) ld dsD daD) (subCtxTrans (subCtxAdd subScale subA) subComb)
needUsageSubstTerm c s lc dv (NUCaseR (Is q) ld ds da) =
    let lds = needUsageOkLen ds
        lda = rAltsRUsageOkLen da
        ldv = needUsageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen q lds)) lda
     in case (sameLenR lds, sameLenR lda, sameLenR ldv) of
            (Is deltaS, Is deltaA, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv ds, rAltsRUsageSubstTerm c s lc dv da) of
                    (NeedSubstResult ds' dsD subS, RAltsRSubstResult da' daD subA) ->
                        let lRemS = sameLenTrans (sameLenSym (removeAtLen c lds)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q lds))) ldv
                            bfS = needUsageOkBF ds
                            bfA = rAltsRUsageOkBF da
                            bfV = needUsageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) (combineSubstScale c q deltaS deltaV lRemS bfS bfV)
                            subComb = combineSubstAdd c (scaleCtx q deltaS) deltaA deltaV l12 lRemSc (scaleCtxBF q bfS) bfA bfV
                         in NeedSubstResult (addCtx (scaleCtx q ds') da') (NUCaseR (Is q) ld dsD daD) (subCtxTrans (subCtxAdd subScale subA) subComb)
needUsageSubstTerm c s lc dv (NUCaseLit (Is q) (Is arms) (Is def) ds da) =
    let lds = needUsageOkLen ds
        lda = rLitAltsUsageOkLen da
        ldv = needUsageOkLen dv
        l12 = sameLenTrans (sameLenSym (scaleCtxLen q lds)) lda
     in case (sameLenR lds, sameLenR lda, sameLenR ldv) of
            (Is deltaS, Is deltaA, Is deltaV) ->
                case (needUsageSubstTerm c s lc dv ds, rLitAltsUsageSubstTerm c s lc dv da) of
                    (NeedSubstResult ds' dsD subS, RLitAltsSubstResult da' daD subA) ->
                        let lRemS = sameLenTrans (sameLenSym (removeAtLen c lds)) ldv
                            lRemSc = sameLenTrans (sameLenSym (removeAtLen c (scaleCtxLen q lds))) ldv
                            bfS = needUsageOkBF ds
                            bfA = rLitAltsUsageOkBF da
                            bfV = needUsageOkBF dv
                            subScale = subCtxTrans (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) (combineSubstScale c q deltaS deltaV lRemS bfS bfV)
                            subComb = combineSubstAdd c (scaleCtx q deltaS) deltaA deltaV l12 lRemSc (scaleCtxBF q bfS) bfA bfV
                         in case substAppendRDef (Succ c) (shiftRTerm Zero s) arms def of
                                Refl -> NeedSubstResult (addCtx (scaleCtx q ds') da') (NUCaseLit (Is q) (Is (substRTerms (Succ c) (shiftRTerm Zero s) arms)) (Is (substRTerm (Succ c) (shiftRTerm Zero s) def)) dsD daD) (subCtxTrans (subCtxAdd subScale subA) subComb)
needUsageSubstTerm c s lc dv (NULetLive (Is pm) de db sub0) = case (needUsageOkLen db, needUsageOkBF db) of
    (SameLenCons (LETerm a) u0 lb, BFCCons _ _ bfb) ->
        let lde = needUsageOkLen de
            ldv = needUsageOkLen dv
            l12 = sameLenTrans (sameLenSym lb) (scaleCtxLen pm lde)
         in case (sameLenR lde, sameLenR lb, sameLenR ldv) of
                (Is deltaE, Is deltaB, Is deltaV) ->
                    let dv' = needUsageShift Zero (LETerm a) dv
                     in case combineSubstBinder c u0 deltaB deltaV bfb of
                            Refl -> case (needUsageSubstTerm c s lc dv de, needUsageSubstTerm (Succ c) (shiftRTerm Zero s) (LThere lc) dv' db) of
                                (NeedSubstResult de' deD subE, NeedSubstResult dRes_ dbD (SCCons _ _ subH subB)) -> case dRes_ of
                                    _ : db' ->
                                        let lRemE = sameLenTrans (sameLenSym (removeAtLen c lde)) ldv
                                            lRemB = sameLenTrans (sameLenSym (removeAtLen c lb)) ldv
                                            bfE = needUsageOkBF de
                                            bfV = needUsageOkBF dv
                                            subScale = subCtxTrans (subCtxScaleBF pm pm (needUsageOkBF deD) SMRefl subE) (combineSubstScale c pm deltaE deltaV lRemE bfE bfV)
                                            subComb = combineSubstAdd c deltaB (scaleCtx pm deltaE) deltaV l12 lRemB bfb (scaleCtxBF pm bfE) bfV
                                         in NeedSubstResult (addCtx db' (scaleCtx pm de')) (NULetLive (Is pm) deD dbD (subUsageTrans u0 subH sub0)) (subCtxTrans (subCtxAdd subB subScale) subComb)
needUsageSubstTerm c s lc dv (NULetSpent (Is v) rv dval db sub0) = case (needUsageOkLen db, needUsageOkBF db, sameLenR (needUsageOkLen dv)) of
    (SameLenCons (LETerm a) u0 lb, BFCCons _ _ bfb, Is deltaV) -> case sameLenR lb of
        Is deltaB ->
            let dv' = needUsageShift Zero (LETerm a) dv
             in case combineSubstBinder c u0 deltaB deltaV bfb of
                    Refl -> case (needUsageSubstTerm c s lc dv dval, needUsageSubstTerm (Succ c) (shiftRTerm Zero s) (LThere lc) dv' db) of
                        (NeedSubstResult _ dvalD _, NeedSubstResult dRes_ dbD (SCCons _ _ subH subB)) -> case dRes_ of
                            _ : db' ->
                                NeedSubstResult db' (NULetSpent (Is (substRTerm c s v)) (substRValueNeed c s v rv) dvalD dbD (subUsageTrans u0 subH sub0)) subB
needUsageSubstTerm c s lc dv (NUFix de) = case (needUsageOkLen de, needUsageOkBF de) of
    (SameLenCons (LETerm a) u0 l, BFCCons _ _ bfe) ->
        let ldv = needUsageOkLen dv
         in case (sameLenR l, sameLenR ldv) of
                (Is deltaE, Is deltaV) ->
                    let dv' = needUsageShift Zero (LETerm a) dv
                     in case combineSubstBinder c u0 deltaE deltaV bfe of
                            Refl -> case needUsageSubstTerm (Succ c) (shiftRTerm Zero s) (LThere lc) dv' de of
                                NeedSubstResult dRes_ deD (SCCons _ _ _ subE) -> case dRes_ of
                                    _ : de' ->
                                        case needUsageOkBF deD of
                                            BFCCons _ _ bfDeD ->
                                                let lRemE = sameLenTrans (sameLenSym (removeAtLen c l)) ldv
                                                 in NeedSubstResult (scaleCtx MMany de') (NUFix deD) (subCtxTrans (subCtxScaleBF MMany MMany bfDeD SMRefl subE) (combineSubstScale c MMany deltaE deltaV lRemE bfe (needUsageOkBF dv)))
needUsageSubstTerm c _ _ dv (NUAbsurd bf l) =
    case (sameLenR l, sameLenR (needUsageOkLen dv)) of
        (Is delta, Is deltaV) ->
            let lComb = combineSubstCtxLen c delta l (needUsageOkLen dv)
                bfComb = combineSubstCtxBF c delta (sameLenTrans (sameLenSym (removeAtLen c l)) (needUsageOkLen dv)) bf (needUsageOkBF dv)
             in NeedSubstResult (combineSubstCtx c delta deltaV) (NUAbsurd bfComb lComb) (subCtxRefl (combineSubstCtx c delta deltaV))

-- ---------------------------------------------------------------------------
-- Erasure bridge: UsageOk -> NeedUsageOk (bounded by original delta!)
-- ---------------------------------------------------------------------------

-- | Helper: @eraseTerms@ commutes with @appendDef@.
eraseAppendDef :: foreach (arms :: List Expr) (def :: Expr) -> eraseTerms (appendDef arms def) :~: appendRDef (eraseTerms arms) (eraseTerm def)
eraseAppendDef [] _ = Refl
eraseAppendDef (_ : arms) def = case eraseAppendDef arms def of Refl -> Refl

-- | Result of erasing a 'UsageOk' derivation to 'NeedUsageOk'.
data EraseUsageResult lsig env r a bound where
    EraseUsageResult ::
        foreach (delta :: UsageCtx) ->
        NeedUsageOk lsig env r a delta ->
        SubCtx delta bound ->
        EraseUsageResult lsig env r a bound

-- | Recover a datatype declaration from a 'LinSig' lookup.
lookupLinDecl :: foreach (lsig :: LinSig) -> Lookup lsig d cs -> Is cs
lookupLinDecl (cs : _) LHere = Is cs
lookupLinDecl (_ : rest) (LThere l) = lookupLinDecl rest l

-- | Erase 'FieldsUsageOk' to 'RFieldsUsageOk'.
eraseFieldsUsageOk ::
    foreach (lsig :: LinSig) (es :: List Expr) ->
    FieldsUsageOk lsig env ord xs kos fs es delta ->
    RFieldsSubstResult (eraseLinSig lsig) (eraseLEnv env) ord (eraseLinFields fs) (eraseTerms es) delta
eraseFieldsUsageOk lsig es dfs = case dfs of
    FUsNil (Is env) -> case zeroCtxErase env of
        Refl -> RFieldsSubstResult (zeroCtx env) (RFUsNil (Is (eraseLEnv env))) (subCtxRefl (zeroCtx env))
    FUsTy dr -> case eraseFieldsUsageOk lsig es dr of
        RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTy dr') sub
    FUsTyK dr -> case eraseFieldsUsageOk lsig es dr of
        RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyK dr') sub
    FUsTyArr dr -> case eraseFieldsUsageOk lsig es dr of
        RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyArr dr') sub
    FUsCo dr -> case eraseFieldsUsageOk lsig es dr of
        RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsCo dr') sub
    FUsTm (Is m) de dr -> case es of
        e : es' -> case (eraseUsageOk lsig e de, eraseFieldsUsageOk lsig es' dr) of
            (EraseUsageResult dE' de' subE, RFieldsSubstResult dR' dr' subR) ->
                RFieldsSubstResult (addCtx (scaleCtx m dE') dR') (RFUsTm (Is m) de' dr') (subCtxAdd (subCtxScaleBF m m (needUsageOkBF de') SMRefl subE) subR)
    FUsPrim (Is m) de dr -> case es of
        e : es' -> case (eraseUsageOk lsig e de, eraseFieldsUsageOk lsig es' dr) of
            (EraseUsageResult dE' de' subE, RFieldsSubstResult dR' dr' subR) ->
                RFieldsSubstResult (addCtx (scaleCtx m dE') dR') (RFUsPrim (Is m) de' dr') (subCtxAdd (subCtxScaleBF m m (needUsageOkBF de') SMRefl subE) subR)

-- | Erase 'AltsUsageOk' to 'RAltsUsageOk'.
eraseAltsUsageOk ::
    forall r env delta.
    foreach (lsig :: LinSig) (q :: Mult) (cs :: List LinCon) (alts :: List Expr) ->
    AltsUsageOk lsig env q cs alts r delta ->
    RAltsSubstResult (eraseLinSig lsig) (eraseLEnv env) q (eraseLinDecl cs) (eraseTerms alts) (eraseLTy r) delta
eraseAltsUsageOk lsig q cs alts da = case da of
    AUsEmpty bf l -> case sameLenR l of
        Is delta -> RAltsSubstResult delta (RAUsEmpty bf (sameLenErase l)) (subCtxRefl delta)
    AUsOne d -> case cs of
        c1 : _ -> case c1 of
            MkLinCon ord fs -> case alts of
                alt : _ -> case eraseAltLTy @r q ord fs of
                    Refl -> case eraseUsageOk lsig alt d of
                        EraseUsageResult d' de' sub -> RAltsSubstResult d' (RAUsOne de') sub
    AUsCons d dr -> case cs of
        c1 : csRest -> case c1 of
            MkLinCon ord fs -> case alts of
                alt : altsRest ->
                    let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsUsageOkLen dr)
                     in case eraseAltLTy @r q ord fs of
                            Refl -> case (eraseUsageOk lsig alt d, eraseAltsUsageOk @r lsig q csRest altsRest dr) of
                                (EraseUsageResult d1' d' sub1, RAltsSubstResult d2' dr' sub2) ->
                                    RAltsSubstResult (supCtx d1' d2') (RAUsCons d' dr') (subCtxSupLub (subCtxTrans sub1 (subCtxSupL l)) (subCtxTrans sub2 (subCtxSupR l)))

-- | Erase 'AltsRUsageOk' to 'RAltsRUsageOk'.
eraseAltsRUsageOk ::
    forall r env delta.
    foreach (lsig :: LinSig) (q :: Mult) (cs :: List LinCon) (alts :: List Expr) ->
    AltsRUsageOk lsig env q cs alts r delta ->
    RAltsRSubstResult (eraseLinSig lsig) (eraseLEnv env) q (eraseLinDecl cs) (eraseTerms alts) (eraseLTy r) delta
eraseAltsRUsageOk lsig q cs alts da = case da of
    ARUsEmpty bf l -> case sameLenR l of
        Is delta -> RAltsRSubstResult delta (RARUsEmpty bf (sameLenErase l)) (subCtxRefl delta)
    ARUsOne d -> case cs of
        c1 : _ -> case c1 of
            MkLinCon ord fs -> case alts of
                alt : _ -> case eraseAltRLTy @r q ord fs of
                    Refl -> case eraseUsageOk lsig alt d of
                        EraseUsageResult d' de' sub -> RAltsRSubstResult d' (RARUsOne de') sub
    ARUsCons d dr -> case cs of
        c1 : csRest -> case c1 of
            MkLinCon ord fs -> case alts of
                alt : altsRest ->
                    let l = sameLenTrans (sameLenSym (usageOkLen d)) (altsRUsageOkLen dr)
                     in case eraseAltRLTy @r q ord fs of
                            Refl -> case (eraseUsageOk lsig alt d, eraseAltsRUsageOk @r lsig q csRest altsRest dr) of
                                (EraseUsageResult d1' d' sub1, RAltsRSubstResult d2' dr' sub2) ->
                                    RAltsRSubstResult (supCtx d1' d2') (RARUsCons d' dr') (subCtxSupLub (subCtxTrans sub1 (subCtxSupL l)) (subCtxTrans sub2 (subCtxSupR l)))

-- | Erase 'LitAltsUsageOk' to 'RLitAltsUsageOk'.
eraseLitAltsUsageOk ::
    foreach (lsig :: LinSig) (arms :: List Expr) ->
    LitAltsUsageOk lsig env q arms r delta ->
    RLitAltsSubstResult (eraseLinSig lsig) (eraseLEnv env) q (eraseTerms arms) (eraseLTy r) delta
eraseLitAltsUsageOk lsig arms da = case da of
    LUsNil d sub0 -> case arms of
        def : _ -> case eraseUsageOk lsig def d of
            EraseUsageResult dRes_ d'Der (SCCons _ u0 subH subT) -> case dRes_ of
                _ : d' -> RLitAltsSubstResult d' (RLUsNil d'Der (subUsageTrans u0 subH sub0)) subT
    LUsCons d sub0 dr -> case arms of
        arm : rest -> case usageOkLen d of
            SameLenCons _ _ ld ->
                let l = sameLenTrans (sameLenSym ld) (litAltsUsageOkLen dr)
                 in case (eraseUsageOk lsig arm d, eraseLitAltsUsageOk lsig rest dr) of
                        (EraseUsageResult dRes_ d' (SCCons _ u0 subH sub1), RLitAltsSubstResult d2' dr' sub2) -> case dRes_ of
                            _ : d1' -> RLitAltsSubstResult (supCtx d1' d2') (RLUsCons d' (subUsageTrans u0 subH sub0) dr') (subCtxSupLub (subCtxTrans sub1 (subCtxSupL l)) (subCtxTrans sub2 (subCtxSupR l)))

-- | Matchability lookup helper for 'EMatch'.
matchConLookup :: foreach (m :: MatchFlag) -> Lookup [MkLinCon [] [], MkLinCon [] []] (matchFlagTag m) (MkLinCon [] [])
matchConLookup Matchable = LHere
matchConLookup Unmatchable = LThere LHere

{- | Erasure bridge: every source 'UsageOk' derivation erases to a 'NeedUsageOk' derivation
on 'eraseTerm e' with @SubCtx delta' delta@.
-}
eraseUsageOk ::
    foreach (lsig :: LinSig) (e :: Expr) ->
    UsageOk lsig env e a delta ->
    EraseUsageResult (eraseLinSig lsig) (eraseLEnv env) (eraseTerm e) (eraseLTy a) delta
eraseUsageOk _ (EVar _) (UVar (Is env) (Is x) lx) = case singleCtxErase env x of
    Refl -> EraseUsageResult (singleCtx env x) (NUVar (Is (eraseLEnv env)) (Is x) (lookupEraseLEnv lx)) (subCtxRefl (singleCtx env x))
eraseUsageOk _ (EMatch m) (UMatch (Is env)) = case zeroCtxErase env of
    Refl -> EraseUsageResult (zeroCtx env) (NUCon LHere (matchConLookup m) (RFUsNil (Is (eraseLEnv env)))) (subCtxRefl (zeroCtx env))
eraseUsageOk _ EMultOne (UMultOne (Is env)) = case zeroCtxErase env of
    Refl -> EraseUsageResult (zeroCtx env) (NUMultOne (Is (eraseLEnv env))) (subCtxRefl (zeroCtx env))
eraseUsageOk _ EMultMany (UMultMany (Is env)) = case zeroCtxErase env of
    Refl -> EraseUsageResult (zeroCtx env) (NUMultMany (Is (eraseLEnv env))) (subCtxRefl (zeroCtx env))
eraseUsageOk lsig (EMultMul p q) (UMultMul dp dq) = case (eraseUsageOk lsig p dp, eraseUsageOk lsig q dq) of
    (EraseUsageResult dp' dpD subP, EraseUsageResult dq' dqD subQ) ->
        EraseUsageResult (addCtx dp' dq') (NUMultMul dpD dqD) (subCtxAdd subP subQ)
eraseUsageOk _ (ELit _) (ULit (Is env)) = case zeroCtxErase env of
    Refl -> EraseUsageResult (zeroCtx env) (NULit (Is (eraseLEnv env))) (subCtxRefl (zeroCtx env))
eraseUsageOk lsig (ELam _ _ _ b) (ULam d sub0) = case eraseUsageOk lsig b d of
    EraseUsageResult dRes_ d' (SCCons _ u0 h0 subB) -> case dRes_ of
        _ : db' -> EraseUsageResult db' (NULam d' (subUsageTrans u0 h0 sub0)) subB
eraseUsageOk lsig (ELamR _ _ _ _ b) (ULamR d sub0) = case eraseUsageOk lsig b d of
    EraseUsageResult dRes_ d' (SCCons _ u0 h0 subB) -> case dRes_ of
        _ : db' -> EraseUsageResult db' (NULam d' (subUsageTrans u0 h0 sub0)) subB
eraseUsageOk lsig (EApp f arg) (UApp (Is pm) df da) = case (eraseUsageOk lsig f df, eraseUsageOk lsig arg da) of
    (EraseUsageResult df' dfD subF, EraseUsageResult da' daD subA) ->
        EraseUsageResult (addCtx df' (scaleCtx pm da')) (NUApp (Is pm) dfD daD) (subCtxAdd subF (subCtxScaleBF pm pm (needUsageOkBF daD) SMRefl subA))
eraseUsageOk lsig (ETLam _ _ b) (UTLam d sub0) = case eraseUsageOk lsig b d of
    EraseUsageResult dRes_ d' (SCCons _ u0 h0 subB) -> case dRes_ of
        _ : db' -> EraseUsageResult db' (NUBox d' (subUsageTrans u0 h0 sub0)) subB
eraseUsageOk lsig (ETApp e _) (UTApp d) = case eraseUsageOk lsig e d of
    EraseUsageResult d' de' sub -> EraseUsageResult d' (NUUnbox de') sub
eraseUsageOk lsig (ECoLam _ _ b) (UCoLam d sub0) = case eraseUsageOk lsig b d of
    EraseUsageResult dRes_ d' (SCCons _ u0 h0 subB) -> case dRes_ of
        _ : db' -> EraseUsageResult db' (NUCoLam d' (subUsageTrans u0 h0 sub0)) subB
eraseUsageOk lsig (ECoLamR _ _ b) (UCoLamR d sub0) = case eraseUsageOk lsig b d of
    EraseUsageResult dRes_ d' (SCCons _ u0 h0 subB) -> case dRes_ of
        _ : db' -> EraseUsageResult db' (NUCoLam d' (subUsageTrans u0 h0 sub0)) subB
eraseUsageOk lsig (ECoApp f _) (UCoApp d) = case eraseUsageOk lsig f d of
    EraseUsageResult d' de' sub -> EraseUsageResult d' (NUCoApp de') sub
eraseUsageOk lsig (ECoAppR f _) (UCoAppR d) = case eraseUsageOk lsig f d of
    EraseUsageResult d' de' sub -> EraseUsageResult d' (NUCoApp de') sub
eraseUsageOk lsig (ESizeOrdApp f _) (USizeOrdApp d) = case eraseUsageOk lsig f d of
    EraseUsageResult d' de' sub -> EraseUsageResult d' (NUCoApp de') sub
eraseUsageOk lsig (ESizeSubApp f _) (USizeSubApp d) = case eraseUsageOk lsig f d of
    EraseUsageResult d' de' sub -> EraseUsageResult d' (NUCoApp de') sub
eraseUsageOk lsig (ECast e _) (UCast d) = eraseUsageOk lsig e d
eraseUsageOk lsig (ECastR e _) (UCastR d) = eraseUsageOk lsig e d
eraseUsageOk lsig (ESubMult e _) (USubMult s d) = case eraseUsageOk lsig e d of
    EraseUsageResult d' de' sub -> EraseUsageResult d' (NUSubMult (eraseSubLTy s) de') sub
eraseUsageOk lsig (ECon _ _ _ _ _ _ es) (UCon ld li dfs) = case eraseFieldsUsageOk lsig es dfs of
    RFieldsSubstResult d' dfs' sub -> EraseUsageResult d' (NUCon (lookupEraseLinSig ld) (lookupEraseLinDecl li) dfs') sub
eraseUsageOk lsig (ECase _ scrut _ alts) (UCase (Is q) ld ds da) = case lookupLinDecl lsig ld of
    Is cs -> case (eraseUsageOk lsig scrut ds, eraseAltsUsageOk lsig q cs alts da) of
        (EraseUsageResult ds' dsD subS, RAltsSubstResult da' daD subA) ->
            EraseUsageResult (addCtx (scaleCtx q ds') da') (NUCase (Is q) (lookupEraseLinSig ld) dsD daD) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) subA)
eraseUsageOk lsig (ECaseR _ _ scrut _ _ alts) (UCaseR (Is q) ld ds da) = case lookupLinDecl lsig ld of
    Is cs -> case (eraseUsageOk lsig scrut ds, eraseAltsRUsageOk lsig q cs alts da) of
        (EraseUsageResult ds' dsD subS, RAltsRSubstResult da' daD subA) ->
            EraseUsageResult (addCtx (scaleCtx q ds') da') (NUCaseR (Is q) (lookupEraseLinSig ld) dsD daD) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) subA)
eraseUsageOk lsig (ECaseMatch scrut _ m u) (UCaseMatch (Is q) ds dm du) =
    let lmu = sameLenTrans (sameLenSym (usageOkLen dm)) (usageOkLen du)
     in case (eraseUsageOk lsig scrut ds, eraseUsageOk lsig m dm, eraseUsageOk lsig u du) of
            (EraseUsageResult ds' dsD subS, EraseUsageResult dm' dmD subM, EraseUsageResult du' duD subU) ->
                EraseUsageResult
                    (addCtx (scaleCtx q ds') (supCtx dm' du'))
                    (NUCase (Is q) LHere dsD (RAUsCons dmD (RAUsOne duD)))
                    (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) (subCtxSupLub (subCtxTrans subM (subCtxSupL lmu)) (subCtxTrans subU (subCtxSupR lmu))))
eraseUsageOk lsig (ECaseLit scrut _ _ _ _) (UCaseLit (Is q) (Is arms) (Is def) ds da) = case eraseAppendDef arms def of
    Refl -> case (eraseUsageOk lsig scrut ds, eraseLitAltsUsageOk lsig (appendDef arms def) da) of
        (EraseUsageResult ds' dsD subS, RLitAltsSubstResult da' daD subA) ->
            EraseUsageResult (addCtx (scaleCtx q ds') da') (NUCaseLit (Is q) (Is (eraseTerms arms)) (Is (eraseTerm def)) dsD daD) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) subA)
eraseUsageOk lsig (ELet _ _ rhs _) (ULet (Is pm) (Is b) de db sub0 _) = case (eraseUsageOk lsig rhs de, eraseUsageOk lsig b db) of
    (EraseUsageResult de' deD subE, EraseUsageResult dRes_ dbD (SCCons _ u0 h0 subB)) -> case dRes_ of
        _ : db' -> EraseUsageResult (addCtx db' (scaleCtx pm de')) (NULetLive (Is pm) deD dbD (subUsageTrans u0 h0 sub0)) (subCtxAdd subB (subCtxScaleBF pm pm (needUsageOkBF deD) SMRefl subE))
eraseUsageOk lsig (EFix _ body) (UFix de) = case eraseUsageOk lsig body de of
    EraseUsageResult dRes_ deD (SCCons _ _ _ subE) -> case dRes_ of
        _ : de' -> case needUsageOkBF deD of
            BFCCons _ _ bfDeD -> EraseUsageResult (scaleCtx MMany de') (NUFix deD) (subCtxScaleBF MMany MMany bfDeD SMRefl subE)
eraseUsageOk lsig (EPack _ _ payload) (UPack d) = eraseUsageOk lsig payload d
eraseUsageOk lsig (EUnpack _ _ p _ body) (UUnpack (Is q) dp db sub0 _) = case (eraseUsageOk lsig p dp, eraseUsageOk lsig body db) of
    (EraseUsageResult dp' dpD subP, EraseUsageResult _ dbD (SCCons _ u0 h0 (SCCons _ _ _ subB))) ->
        case needUsageSubstIrrel (Succ Zero) RAbsurd (LThere LHere) dbD of
            NeedSubstResult dRes_ db2D (SCCons _ u0' h0' subB2) -> case dRes_ of
                _ : db2 ->
                    let sub0' = subUsageTrans u0' h0' (subUsageTrans u0 h0 sub0)
                     in EraseUsageResult (addCtx db2 (scaleCtx q dp')) (NULetLive (Is q) dpD db2D sub0') (subCtxAdd (subCtxTrans subB2 subB) (subCtxScaleBF q q (needUsageOkBF dpD) SMRefl subP))
eraseUsageOk lsig (EUnpackPack _ _ _ payload body) (UUnpackPack (Is q) dp db sub0 _) = case (eraseUsageOk lsig payload dp, eraseUsageOk lsig body db) of
    (EraseUsageResult dp' dpD subP, EraseUsageResult _ dbD (SCCons _ u0 h0 (SCCons _ _ _ subB))) ->
        case needUsageSubstIrrel (Succ Zero) RAbsurd (LThere LHere) dbD of
            NeedSubstResult dRes_ db2D (SCCons _ u0' h0' subB2) -> case dRes_ of
                _ : db2 ->
                    let sub0' = subUsageTrans u0' h0' (subUsageTrans u0 h0 sub0)
                     in EraseUsageResult (addCtx db2 (scaleCtx q dp')) (NULetLive (Is q) dpD db2D sub0') (subCtxAdd (subCtxTrans subB2 subB) (subCtxScaleBF q q (needUsageOkBF dpD) SMRefl subP))
eraseUsageOk lsig (EUnpackCase _ p _ arms) (UUnpackCase (Is q) ld dp da _) = case lookupLinDecl lsig ld of
    Is cs -> case (eraseUsageOk lsig p dp, eraseAltsUsageOk lsig q cs arms da) of
        (EraseUsageResult dp' dpD subP, RAltsSubstResult _ daD (SCCons _ _ _ subA)) ->
            case rAltsUsageSubstIrrel Zero RAbsurd LHere daD of
                RAltsSubstResult da2 da2D subA2 ->
                    EraseUsageResult (addCtx (scaleCtx q dp') da2) (NUCase (Is q) (lookupEraseLinSig ld) dpD da2D) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dpD) SMRefl subP) (subCtxTrans subA2 subA))
eraseUsageOk lsig (EUnpackNested _ p _ arms) (UUnpackNested (Is q) ld dp da _ _) = case lookupLinDecl lsig ld of
    Is cs -> case (eraseUsageOk lsig p dp, eraseAltsUsageOk lsig q cs arms da) of
        (EraseUsageResult dp' dpD subP, RAltsSubstResult _ daD (SCCons _ _ _ (SCCons _ _ _ subA))) ->
            case rAltsUsageSubstIrrel (Succ Zero) RAbsurd (LThere LHere) daD of
                RAltsSubstResult _ da1D (SCCons _ _ _ subA1) ->
                    case rAltsUsageSubstIrrel Zero RAbsurd LHere da1D of
                        RAltsSubstResult da2 da2D subA2 ->
                            EraseUsageResult (addCtx (scaleCtx q dp') da2) (NUCase (Is q) (lookupEraseLinSig ld) dpD da2D) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dpD) SMRefl subP) (subCtxTrans subA2 (subCtxTrans subA1 subA)))
eraseUsageOk lsig (EPrivateField _ _ cur) (UPrivateField d) = eraseUsageOk lsig cur d
eraseUsageOk lsig (EObservedField _ cur _) (UObservedField d) = eraseUsageOk lsig cur d
eraseUsageOk lsig (EObservedCase _ orig p _ arms) (UObservedCase (Is q) (Is d0) ld dorig dp da _) = case lookupLinDecl lsig ld of
    Is cs -> case (eraseUsageOk lsig orig dorig, eraseUsageOk lsig p dp, eraseAltsUsageOk lsig q cs arms da) of
        (EraseUsageResult dorig' dorigD subO, EraseUsageResult dp' dpD subP, RAltsSubstResult dRes_ daD (SCCons _ _ h0 (SCCons _ _ _ subA))) -> case dRes_ of
            d0' : _ ->
                case rAltsUsageSubstIrrel (Succ Zero) RAbsurd (LThere LHere) daD of
                    RAltsSubstResult dRes_ da1D (SCCons _ _ h0' subA1) -> case dRes_ of
                        d0'' : _ ->
                            case rAltsUsageOkBF da1D of
                                BFCCons _ b0'' _ ->
                                    case rAltsUsageSubstTerm Zero (eraseTerm orig) LHere dorigD da1D of
                                        RAltsSubstResult da2 da2D subA2 ->
                                            let subD0 = subUsageTrans d0' h0' h0
                                                subTail = subCtxTrans subA2 (subCtxAdd (subCtxTrans subA1 subA) (subCtxScaleUBF d0'' d0 b0'' (needUsageOkBF dorigD) subD0 subO))
                                             in EraseUsageResult (addCtx (scaleCtx q dp') da2) (NUCase (Is q) (lookupEraseLinSig ld) dpD da2D) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dpD) SMRefl subP) subTail)
eraseUsageOk _ (EAbsurd _ _) (UAbsurd bf l) =
    case sameLenR l of
        Is delta -> EraseUsageResult delta (NUAbsurd bf (sameLenErase l)) (subCtxRefl delta)

-- ---------------------------------------------------------------------------
-- Prefix splitting, context algebra, demand decomposition, and NeedStep
-- ---------------------------------------------------------------------------

-- | Result of one call-by-need step on 'NeedUsageOk'.
data NeedStepResult lsig env e' a delta where
    NeedStepResult ::
        foreach (delta' :: UsageCtx) ->
        NeedUsageOk lsig env e' a delta' ->
        SubCtx delta' delta ->
        NeedStepResult lsig env e' a delta

-- | Lookup at depth @listLen pre@ in @appendLEnv pre (ent : env)@.
lookupAtPrefix :: forall ent env. foreach (pre :: LEnv) -> Lookup (appendLEnv pre (ent : env)) (listLen pre) ent
lookupAtPrefix [] = LHere
lookupAtPrefix (_ : pre) = LThere (lookupAtPrefix @ent @env pre)

-- | Shift a runtime term @v@ past @pre@ and one target binder @ent@.
needUsageShiftN1 ::
    foreach (pre :: LEnv) (ent :: LEntry) ->
    NeedUsageOk lsig env v a dv ->
    NeedUsageOk lsig (appendLEnv pre (ent : env)) (shiftN (Succ (listLen pre)) v) a (appendCtx (zeroCtx pre) (UZero : dv))
needUsageShiftN1 [] ent dv = needUsageShift Zero ent dv
needUsageShiftN1 (e0 : pre) ent dv = needUsageShift Zero e0 (needUsageShiftN1 pre ent dv)

-- | Split a usage context aligned with @appendLEnv pre (ent : envOuter)@.
data SplitAt pre envOuter delta where
    SplitAt ::
        foreach (dPre :: UsageCtx) (d0 :: Usage) (dOuter :: UsageCtx) ->
        SameLen pre dPre ->
        SameLen envOuter dOuter ->
        delta :~: appendCtx dPre (d0 : dOuter) ->
        SplitAt pre envOuter delta

-- | Decompose a usage context along @appendLEnv pre (ent : envOuter)@.
splitAtPre ::
    forall ent envOuter delta.
    foreach (pre :: LEnv) ->
    SameLen (appendLEnv pre (ent : envOuter)) delta ->
    SplitAt pre envOuter delta
splitAtPre [] (SameLenCons _ d0 lOut) = case sameLenR lOut of
    Is dOut -> SplitAt [] d0 dOut SameLenNil lOut Refl
splitAtPre (_ : pre) (SameLenCons e0 u lRest) = case splitAtPre @ent pre lRest of
    SplitAt dPre d0 dOut lPre lOut Refl -> SplitAt (u : dPre) d0 dOut (SameLenCons e0 u lPre) lOut Refl

-- | Split 'BotFreeCtx' across @appendCtx dPre (d0 : dOuter)@.
data SplitBF dPre d0 dOuter where
    SplitBF :: BotFreeCtx dPre -> BotFree d0 -> BotFreeCtx dOuter -> SplitBF dPre d0 dOuter

splitBFAt ::
    foreach (dPre :: UsageCtx) (d0 :: Usage) (dOuter :: UsageCtx) ->
    BotFreeCtx (appendCtx dPre (d0 : dOuter)) ->
    SplitBF dPre d0 dOuter
splitBFAt [] _ _ (BFCCons _ b0 bOut) = SplitBF BFCNil b0 bOut
splitBFAt (_ : pre) d0 dOuter (BFCCons u b rest) = case splitBFAt pre d0 dOuter rest of
    SplitBF bPre b0 bOut -> SplitBF (BFCCons u b bPre) b0 bOut

-- | Split 'SubCtx' across @appendCtx@.
data SplitSubCtx p1 p2 o1 o2 where
    SplitSubCtx :: SubCtx p1 p2 -> SubCtx o1 o2 -> SplitSubCtx p1 p2 o1 o2

splitSubCtx ::
    SameLen pre p1 ->
    SameLen pre p2 ->
    SubCtx (appendCtx p1 o1) (appendCtx p2 o2) ->
    SplitSubCtx p1 p2 o1 o2
splitSubCtx SameLenNil SameLenNil sub = SplitSubCtx SCNil sub
splitSubCtx (SameLenCons _ _ l1) (SameLenCons _ _ l2) (SCCons u v subH subT) = case splitSubCtx l1 l2 subT of
    SplitSubCtx sp so -> SplitSubCtx (SCCons u v subH sp) so

-- | Concatenate two 'SubCtx' proofs.
subCtxAppend :: SubCtx p1 p2 -> SubCtx o1 o2 -> SubCtx (appendCtx p1 o1) (appendCtx p2 o2)
subCtxAppend SCNil so = so
subCtxAppend (SCCons u v h t) so = SCCons u v h (subCtxAppend t so)

-- | @addCtx@ commutes with @appendCtx@.
appendCtxAdd ::
    SameLen p1 p2 ->
    foreach (o1 :: UsageCtx) (o2 :: UsageCtx) ->
    addCtx (appendCtx p1 o1) (appendCtx p2 o2) :~: appendCtx (addCtx p1 p2) (addCtx o1 o2)
appendCtxAdd SameLenNil _ _ = Refl
appendCtxAdd (SameLenCons _ _ l) o1 o2 = case appendCtxAdd l o1 o2 of Refl -> Refl

-- | @scaleCtx@ commutes with @appendCtx@.
appendCtxScale ::
    foreach (m :: Mult) (p :: UsageCtx) (o :: UsageCtx) ->
    scaleCtx m (appendCtx p o) :~: appendCtx (scaleCtx m p) (scaleCtx m o)
appendCtxScale _ [] _ = Refl
appendCtxScale m (_ : p) o = case appendCtxScale m p o of Refl -> Refl

-- | @singleCtx@ at index @listLen pre@ in @appendLEnv pre (ent : envOuter)@.
singleCtxAtPrefix ::
    foreach (pre :: LEnv) (ent :: LEntry) (envOuter :: LEnv) ->
    singleCtx (appendLEnv pre (ent : envOuter)) (listLen pre) :~: appendCtx (zeroCtx pre) (UMult MOne : zeroCtx envOuter)
singleCtxAtPrefix [] _ _ = Refl
singleCtxAtPrefix (_ : pre) ent envOuter = case singleCtxAtPrefix pre ent envOuter of Refl -> Refl

-- | Scaling by 'MOne' is the identity on 'Usage'.
uScaleOneEq :: foreach (u :: Usage) -> uScale MOne u :~: u
uScaleOneEq UBot = Refl
uScaleOneEq UZero = Refl
uScaleOneEq (UMult _) = Refl

-- | Scaling by 'MOne' is the identity on 'UsageCtx'.
scaleCtxOneEq :: foreach (d :: UsageCtx) -> scaleCtx MOne d :~: d
scaleCtxOneEq [] = Refl
scaleCtxOneEq (u : us) = case uScaleOneEq u of
    Refl -> case scaleCtxOneEq us of Refl -> Refl

-- | Helper: @uScale p (UMult q) == UMult (mMul p q)@.
uScaleMultEq :: foreach (p :: Mult) (q :: Mult) -> uScale p (UMult q) :~: UMult (mMul p q)
uScaleMultEq MOne _ = Refl
uScaleMultEq MMany _ = Refl
uScaleMultEq (MVar _) _ = Refl
uScaleMultEq (MMul _ _) _ = Refl

-- | Helper: reverse scaling associativity @uScale p (uScale q u) <= uScale (mMul p q) u@ on 'BotFree'.
subUsageScaleUMulAssocRevBF ::
    foreach (p :: Mult) (q :: Mult) (u :: Usage) ->
    BotFree u ->
    SubUsage (uScale p (uScale q u)) (uScale (mMul p q) u)
subUsageScaleUMulAssocRevBF p q UZero BFZero =
    case uScaleZeroEq q of
        Refl -> case uScaleZeroEq p of
            Refl -> case uScaleZeroEq (mMul p q) of Refl -> SUZero
subUsageScaleUMulAssocRevBF p q (UMult r) (BFMult _) =
    case uScaleMultEq q r of
        Refl -> case uScaleMultEq p (mMul q r) of
            Refl -> case uScaleMultEq (mMul p q) r of
                Refl -> SUMult (subMultMulAssocR p q r)

-- | Pointwise reverse scaling associativity on 'BotFreeCtx'.
subCtxScaleUMulAssocRevBF ::
    foreach (p :: Mult) (q :: Mult) ->
    BotFreeCtx d ->
    SubCtx (scaleCtx p (scaleCtx q d)) (scaleCtx (mMul p q) d)
subCtxScaleUMulAssocRevBF _ _ BFCNil = SCNil
subCtxScaleUMulAssocRevBF p q (BFCCons u b r) =
    SCCons (uScale p (uScale q u)) (uScale (mMul p q) u) (subUsageScaleUMulAssocRevBF p q u b) (subCtxScaleUMulAssocRevBF p q r)

-- | Helper: @(a + b) + c == (a + c) + b@.
addCtxShuffle3 :: SameLen a b -> SameLen b c -> addCtx (addCtx a b) c :~: addCtx (addCtx a c) b
addCtxShuffle3 SameLenNil SameLenNil = Refl
addCtxShuffle3 (SameLenCons a b r1) (SameLenCons _ c r2) =
    case addCtxShuffle3 r1 r2 of
        Refl -> case uAddAssoc a b c of
            Refl -> case uAddComm b c of
                Refl -> case uAddAssoc a c b of Refl -> Refl

-- | Helper: reusable absorption @uAdd (uScale pm u) (uScale pm u) <= uScale pm u@ when @MMany <= pm@.
subUsageManyAbsorbBF ::
    foreach (pm :: Mult) (u :: Usage) ->
    SubMult MMany pm ->
    BotFree u ->
    SubUsage (uAdd (uScale pm u) (uScale pm u)) (uScale pm u)
subUsageManyAbsorbBF pm UZero _ BFZero = case uScaleZeroEq pm of Refl -> SUZero
subUsageManyAbsorbBF pm (UMult s) subManyPi (BFMult _) = case uScaleMultEq pm s of
    Refl -> SUMult (SMTrans pm subManyPi (subMultMulL pm s))

-- | Pointwise reusable absorption @addCtx (scaleCtx pm d) (scaleCtx pm d) <= scaleCtx pm d@ when @MMany <= pm@.
subCtxManyAbsorbBF ::
    foreach (pm :: Mult) ->
    SubMult MMany pm ->
    BotFreeCtx d ->
    SubCtx (addCtx (scaleCtx pm d) (scaleCtx pm d)) (scaleCtx pm d)
subCtxManyAbsorbBF _ _ BFCNil = SCNil
subCtxManyAbsorbBF pm subManyPi (BFCCons u b r) =
    SCCons (uAdd (uScale pm u) (uScale pm u)) (uScale pm u) (subUsageManyAbsorbBF pm u subManyPi b) (subCtxManyAbsorbBF pm subManyPi r)

-- | Helper: any @uAdd dRest (UMult k) <= UZero@ is absurd for 'BotFree' @dRest@.
addNonZeroNotZero :: foreach (dRest :: Usage) (k :: Mult) -> BotFree dRest -> SubUsage (uAdd dRest (UMult k)) UZero -> Void
addNonZeroNotZero UZero _ BFZero d = case d of {}
addNonZeroNotZero (UMult _) _ (BFMult _) d = case d of {}

{- | Combine a scaled sub-focus @m · (dPre, u, dOut)@ with a sibling context @(dPre2, u2, dOut2)@
in @addCtx (scaleCtx m sub) sib@ (used by 'NCCase', 'NCCaseR', 'NCCaseLit', 'NFHere').
-}
scaleFocusSubHead ::
    foreach (m :: Mult) (k :: Mult) (dRest :: Usage) (u :: Usage) (u2 :: Usage) ->
    BotFree dRest ->
    SubUsage (uAdd dRest (UMult k)) u ->
    SubUsage (uAdd (uAdd (uScale m dRest) u2) (UMult (mMul m k))) (uAdd (uScale m u) u2)
scaleFocusSubHead m k dRest u u2 bfRest subHead =
    case uScaleMultEq m k of
        Refl ->
            subUsageTrans
                (uAdd (uAdd (uScale m dRest) (uScale m (UMult k))) u2)
                ( case uAddAssoc (uScale m dRest) u2 (UMult (mMul m k)) of
                    Refl -> case uAddComm u2 (UMult (mMul m k)) of
                        Refl -> case uAddAssoc (uScale m dRest) (UMult (mMul m k)) u2 of
                            Refl -> subUsageRefl (uAdd (uAdd (uScale m dRest) (UMult (mMul m k))) u2)
                )
                ( subUsageAdd
                    (uAdd (uScale m dRest) (uScale m (UMult k)))
                    (uScale m u)
                    u2
                    u2
                    ( subUsageTrans
                        (uScale m (uAdd dRest (UMult k)))
                        (subUsageScaleAddDistRevBF m dRest (UMult k) bfRest (BFMult k))
                        (subUsageScaleBF m m (uAdd dRest (UMult k)) u (botFreeAdd bfRest (BFMult k)) SMRefl subHead)
                    )
                    (subUsageRefl u2)
                )

{- | Combine a scaled sub-focus @m · (dPre, u, dOut)@ added on the right of a sibling context
@addCtx sib (scaleCtx m sub)@ (used by 'NCLetRhs').
-}
scaleFocusRightSubHead ::
    foreach (m :: Mult) (k :: Mult) (dRest :: Usage) (u :: Usage) (u2 :: Usage) ->
    BotFree dRest ->
    SubUsage (uAdd dRest (UMult k)) u ->
    SubUsage (uAdd (uAdd u2 (uScale m dRest)) (UMult (mMul m k))) (uAdd u2 (uScale m u))
scaleFocusRightSubHead m k dRest u u2 bfRest subHead =
    case uScaleMultEq m k of
        Refl -> case uAddAssoc u2 (uScale m dRest) (UMult (mMul m k)) of
            Refl ->
                subUsageAdd
                    u2
                    u2
                    (uAdd (uScale m dRest) (uScale m (UMult k)))
                    (uScale m u)
                    (subUsageRefl u2)
                    ( subUsageTrans
                        (uScale m (uAdd dRest (UMult k)))
                        (subUsageScaleAddDistRevBF m dRest (UMult k) bfRest (BFMult k))
                        (subUsageScaleBF m m (uAdd dRest (UMult k)) u (botFreeAdd bfRest (BFMult k)) SMRefl subHead)
                    )

{- | Prefix-generalized decomposition of a demanded focus @fillNeedCtx q (RVar (plus (ctxDepth q) (listLen pre)))@
targeting the variable @LETerm a@ immediately after @pre@.
-}
data FocusDecompAt lsig pre envOuter a q r delta where
    FocusDecompAt ::
        Is k ->
        Is dPre ->
        Is d0 ->
        Is dRest ->
        Is dOuter ->
        SameLen pre dPre ->
        SameLen envOuter dOuter ->
        delta :~: appendCtx dPre (d0 : dOuter) ->
        BotFree dRest ->
        SubUsage (uAdd dRest (UMult k)) d0 ->
        (SubUsage d0 UZero -> Void) ->
        ( forall v dv.
          NeedUsageOk lsig envOuter v a dv ->
          NeedStepResult
            lsig
            (appendLEnv pre (LETerm a : envOuter))
            (fillNeedCtx q (shiftN (Succ (plus (ctxDepth q) (listLen pre))) v))
            r
            (appendCtx dPre (dRest : addCtx dOuter (scaleCtx k dv)))
        ) ->
        FocusDecompAt lsig pre envOuter a q r delta

-- | Prefix-generalized field decomposition for 'NCCon'.
data FocusDecompFieldAt lsig pre envOuter a ord fs nf q delta where
    FocusDecompFieldAt ::
        Is k ->
        Is dPre ->
        Is d0 ->
        Is dRest ->
        Is dOuter ->
        SameLen pre dPre ->
        SameLen envOuter dOuter ->
        delta :~: appendCtx dPre (d0 : dOuter) ->
        BotFree dRest ->
        SubUsage (uAdd dRest (UMult k)) d0 ->
        (SubUsage d0 UZero -> Void) ->
        ( forall v dv.
          NeedUsageOk lsig envOuter v a dv ->
          RFieldsSubstResult
            lsig
            (appendLEnv pre (LETerm a : envOuter))
            ord
            fs
            (fillNeedField nf (fillNeedCtx q (shiftN (Succ (plus (ctxDepth q) (listLen pre))) v)))
            (appendCtx dPre (dRest : addCtx dOuter (scaleCtx k dv)))
        ) ->
        FocusDecompFieldAt lsig pre envOuter a ord fs nf q delta

{- | Helper: combine @scaleCtx m@ around a re-plugged derivation with a sibling @dSib@ on the right:
@addCtx (scaleCtx m outPlug) dSib <= appendCtx (addCtx (scaleCtx m dPreS) dPreA) (uAdd (uScale m dRestS) uA : addCtx (addCtx (scaleCtx m dOutS) dOutA) (scaleCtx (mMul m k) dv))@.
-}
scalePlugAddR ::
    foreach (m :: Mult) (k :: Mult) (dPreS :: UsageCtx) (dRestS :: Usage) (dOutS :: UsageCtx) (dPreA :: UsageCtx) (uA :: Usage) (dOutA :: UsageCtx) (dv :: UsageCtx) ->
    SameLen pre dPreS ->
    SameLen pre dPreA ->
    SameLen envOuter dOutS ->
    SameLen envOuter dOutA ->
    SameLen envOuter dv ->
    BotFreeCtx dOutS ->
    BotFreeCtx dv ->
    BotFreeCtx outPlug ->
    SubCtx outPlug (appendCtx dPreS (dRestS : addCtx dOutS (scaleCtx k dv))) ->
    SubCtx
        (addCtx (scaleCtx m outPlug) (appendCtx dPreA (uA : dOutA)))
        (appendCtx (addCtx (scaleCtx m dPreS) dPreA) (uAdd (uScale m dRestS) uA : addCtx (addCtx (scaleCtx m dOutS) dOutA) (scaleCtx (mMul m k) dv)))
scalePlugAddR m k dPreS dRestS dOutS dPreA uA dOutA dv lPreS lPreA lOutS lOutA ldv bfOutS bfV bfPlug subPlug =
    let lPre = sameLenTrans (sameLenSym (scaleCtxLen m lPreS)) lPreA
        lOut = sameLenTrans (sameLenSym lOutS) (scaleCtxLen k ldv)
        lScMS = scaleCtxLen m lOutS
        lScMKV = scaleCtxLen (mMul m k) ldv
        lA = sameLenTrans (sameLenSym lScMS) lScMKV
        lB = sameLenTrans (sameLenSym lScMKV) lOutA
        subSc = subCtxScaleBF m m bfPlug SMRefl subPlug
     in case appendCtxScale m dPreS (dRestS : addCtx dOutS (scaleCtx k dv)) of
            Refl ->
                let subDist =
                        subCtxAppend
                            (subCtxRefl (scaleCtx m dPreS))
                            ( SCCons
                                (uScale m dRestS)
                                (uScale m dRestS)
                                (subUsageRefl (uScale m dRestS))
                                ( subCtxTrans
                                    (subCtxScaleAddDistBF m lOut bfOutS (scaleCtxBF k bfV))
                                    (subCtxAdd (subCtxRefl (scaleCtx m dOutS)) (subCtxScaleUMulAssocRevBF m k bfV))
                                )
                            )
                    sub1 = subCtxTrans subSc subDist
                 in case appendCtxAdd lPre (uScale m dRestS : addCtx (scaleCtx m dOutS) (scaleCtx (mMul m k) dv)) (uA : dOutA) of
                        Refl -> case addCtxShuffle3 lA lB of
                            Refl -> subCtxAdd sub1 (subCtxRefl (appendCtx dPreA (uA : dOutA)))

{- | Helper: combine a sibling @dSib@ on the left with @scaleCtx m@ around a re-plugged derivation on the right:
@addCtx dSib (scaleCtx m outPlug) <= appendCtx (addCtx dPreB (scaleCtx m dPreR)) (uAdd uB (uScale m dRestR) : addCtx (addCtx dOutB (scaleCtx m dOutR)) (scaleCtx (mMul m k) dv))@.
-}
scalePlugAddL ::
    foreach (m :: Mult) (k :: Mult) (dPreR :: UsageCtx) (dRestR :: Usage) (dOutR :: UsageCtx) (dPreB :: UsageCtx) (uB :: Usage) (dOutB :: UsageCtx) (dv :: UsageCtx) ->
    SameLen pre dPreR ->
    SameLen pre dPreB ->
    SameLen envOuter dOutR ->
    SameLen envOuter dOutB ->
    SameLen envOuter dv ->
    BotFreeCtx dOutR ->
    BotFreeCtx dv ->
    BotFreeCtx outPlug ->
    SubCtx outPlug (appendCtx dPreR (dRestR : addCtx dOutR (scaleCtx k dv))) ->
    SubCtx
        (addCtx (appendCtx dPreB (uB : dOutB)) (scaleCtx m outPlug))
        (appendCtx (addCtx dPreB (scaleCtx m dPreR)) (uAdd uB (uScale m dRestR) : addCtx (addCtx dOutB (scaleCtx m dOutR)) (scaleCtx (mMul m k) dv)))
scalePlugAddL m k dPreR dRestR dOutR dPreB uB dOutB dv lPreR lPreB lOutR lOutB ldv bfOutR bfV bfPlug subPlug =
    let lPre = sameLenTrans (sameLenSym lPreB) (scaleCtxLen m lPreR)
        lOut = sameLenTrans (sameLenSym lOutR) (scaleCtxLen k ldv)
        lScMR = scaleCtxLen m lOutR
        lScMKV = scaleCtxLen (mMul m k) ldv
        lA = sameLenTrans (sameLenSym lOutB) lScMR
        lB = sameLenTrans (sameLenSym lScMR) lScMKV
        subSc = subCtxScaleBF m m bfPlug SMRefl subPlug
     in case appendCtxScale m dPreR (dRestR : addCtx dOutR (scaleCtx k dv)) of
            Refl ->
                let subDist =
                        subCtxAppend
                            (subCtxRefl (scaleCtx m dPreR))
                            ( SCCons
                                (uScale m dRestR)
                                (uScale m dRestR)
                                (subUsageRefl (uScale m dRestR))
                                ( subCtxTrans
                                    (subCtxScaleAddDistBF m lOut bfOutR (scaleCtxBF k bfV))
                                    (subCtxAdd (subCtxRefl (scaleCtx m dOutR)) (subCtxScaleUMulAssocRevBF m k bfV))
                                )
                            )
                    sub1 = subCtxTrans subSc subDist
                 in case appendCtxAdd lPre (uB : dOutB) (uScale m dRestR : addCtx (scaleCtx m dOutR) (scaleCtx (mMul m k) dv)) of
                        Refl -> case addCtxAssoc lA lB of
                            Refl -> subCtxAdd (subCtxRefl (appendCtx dPreB (uB : dOutB))) sub1

-- | Helper: add a sibling usage on the right of a focus head bound.
addFocusSubHead ::
    foreach (k :: Mult) (dRest :: Usage) (u :: Usage) (uSib :: Usage) ->
    SubUsage (uAdd dRest (UMult k)) u ->
    SubUsage (uAdd (uAdd dRest uSib) (UMult k)) (uAdd u uSib)
addFocusSubHead k dRest u uSib subHead =
    case uAddAssoc dRest uSib (UMult k) of
        Refl -> case uAddComm uSib (UMult k) of
            Refl -> case uAddAssoc dRest (UMult k) uSib of
                Refl -> subUsageAdd (uAdd dRest (UMult k)) u uSib uSib subHead (subUsageRefl uSib)

-- | Helper: add a sibling usage on the left of a focus head bound.
addLeftFocusSubHead ::
    foreach (k :: Mult) (uSib :: Usage) (dRest :: Usage) (u :: Usage) ->
    SubUsage (uAdd dRest (UMult k)) u ->
    SubUsage (uAdd (uAdd uSib dRest) (UMult k)) (uAdd uSib u)
addLeftFocusSubHead k uSib dRest u subHead =
    case uAddAssoc uSib dRest (UMult k) of
        Refl -> subUsageAdd uSib uSib (uAdd dRest (UMult k)) u (subUsageRefl uSib) subHead

-- | Prefix-generalized field decomposition for 'NCCon'.
needFieldDecompAt ::
    forall lsig envOuter a ord fs delta.
    foreach (nf :: NeedField) (q :: NeedCtx) (pre :: LEnv) ->
    NeedFieldReady ord nf ->
    NeedCtxReady q ->
    RFieldsUsageOk lsig (appendLEnv pre (LETerm a : envOuter)) ord fs (fillNeedField nf (fillNeedCtx q (RVar (plus (ctxDepth q) (listLen pre))))) delta ->
    FocusDecompFieldAt lsig pre envOuter a ord fs nf q delta
needFieldDecompAt (NFHere _) q pre NFRHere rdyQ (RFUsPrim (Is m) de dr) =
    case (focusDecompAt q pre rdyQ de, splitAtPre @(LETerm a) pre (rFieldsUsageOkLen dr)) of
        (FocusDecompAt (Is k) (Is dPreE) (Is uE) (Is dRestE) (Is dOutE) lPreE lOutE eqE bfRestE subHeadE _ replugE, SplitAt dPreR uR dOutR lPreR lOutR eqR) ->
            case (eqE, eqR) of
                (Refl, Refl) ->
                    case (splitBFAt dPreE uE dOutE (needUsageOkBF de), splitBFAt dPreR uR dOutR (rFieldsUsageOkBF dr)) of
                        (SplitBF _ _ bfOutE, SplitBF _ bfUR _) ->
                            let bfRest' = botFreeAdd (botFreeScale m bfRestE) bfUR
                                subHead' = scaleFocusSubHead m k dRestE uE uR bfRestE subHeadE
                                lPre = sameLenTrans (sameLenSym (scaleCtxLen m lPreE)) lPreR
                             in case appendCtxScale m dPreE (uE : dOutE) of
                                    Refl -> case appendCtxAdd lPre (uScale m uE : scaleCtx m dOutE) (uR : dOutR) of
                                        Refl ->
                                            FocusDecompFieldAt
                                                (Is (mMul m k))
                                                (Is (addCtx (scaleCtx m dPreE) dPreR))
                                                (Is (uAdd (uScale m uE) uR))
                                                (Is (uAdd (uScale m dRestE) uR))
                                                (Is (addCtx (scaleCtx m dOutE) dOutR))
                                                (addCtxLen (scaleCtxLen m lPreE) lPreR)
                                                (addCtxLen (scaleCtxLen m lOutE) lOutR)
                                                Refl
                                                bfRest'
                                                subHead'
                                                (\subZ -> addNonZeroNotZero (uAdd (uScale m dRestE) uR) (mMul m k) bfRest' (subUsageTrans (uAdd (uScale m uE) uR) subHead' subZ))
                                                ( \dv ->
                                                    case (replugE dv, sameLenR (needUsageOkLen dv)) of
                                                        (NeedStepResult outPlug dPlug subPlug, Is deltaV) ->
                                                            RFieldsSubstResult
                                                                (addCtx (scaleCtx m outPlug) (appendCtx dPreR (uR : dOutR)))
                                                                (RFUsPrim (Is m) dPlug dr)
                                                                (scalePlugAddR m k dPreE dRestE dOutE dPreR uR dOutR deltaV lPreE lPreR lOutE lOutR (needUsageOkLen dv) bfOutE (needUsageOkBF dv) (needUsageOkBF dPlug) subPlug)
                                                )
needFieldDecompAt (NFAfterPrim _ nf) q pre (NFRAfterPrim rdyF) rdyQ (RFUsPrim (Is m) de dr) =
    case (splitAtPre @(LETerm a) pre (needUsageOkLen de), needFieldDecompAt nf q pre rdyF rdyQ dr) of
        (SplitAt dPreE uE dOutE lPreE lOutE eqE, FocusDecompFieldAt (Is k) (Is dPreR) (Is uR) (Is dRestR) (Is dOutR) lPreR lOutR eqR bfRestR subHeadR _ replugR) ->
            case (eqE, eqR) of
                (Refl, Refl) ->
                    case splitBFAt dPreE uE dOutE (needUsageOkBF de) of
                        SplitBF _ bfUE _ ->
                            let bfRest' = botFreeAdd (botFreeScale m bfUE) bfRestR
                                subHead' = addLeftFocusSubHead k (uScale m uE) dRestR uR subHeadR
                                lPre = sameLenTrans (sameLenSym (scaleCtxLen m lPreE)) lPreR
                             in case appendCtxScale m dPreE (uE : dOutE) of
                                    Refl -> case appendCtxAdd lPre (uScale m uE : scaleCtx m dOutE) (uR : dOutR) of
                                        Refl ->
                                            FocusDecompFieldAt
                                                (Is k)
                                                (Is (addCtx (scaleCtx m dPreE) dPreR))
                                                (Is (uAdd (uScale m uE) uR))
                                                (Is (uAdd (uScale m uE) dRestR))
                                                (Is (addCtx (scaleCtx m dOutE) dOutR))
                                                (addCtxLen (scaleCtxLen m lPreE) lPreR)
                                                (addCtxLen (scaleCtxLen m lOutE) lOutR)
                                                Refl
                                                bfRest'
                                                subHead'
                                                (\subZ -> addNonZeroNotZero (uAdd (uScale m uE) dRestR) k bfRest' (subUsageTrans (uAdd (uScale m uE) uR) subHead' subZ))
                                                ( \dv ->
                                                    case (replugR dv, sameLenR (needUsageOkLen dv)) of
                                                        (RFieldsSubstResult outPlug drPlug subPlug, Is deltaV) ->
                                                            let lA = sameLenTrans (sameLenSym (scaleCtxLen m lOutE)) lOutR
                                                                lB = sameLenTrans (sameLenSym lOutR) (scaleCtxLen k (needUsageOkLen dv))
                                                             in case appendCtxAdd lPre (uScale m uE : scaleCtx m dOutE) (dRestR : addCtx dOutR (scaleCtx k deltaV)) of
                                                                    Refl -> case addCtxAssoc lA lB of
                                                                        Refl ->
                                                                            RFieldsSubstResult
                                                                                (addCtx (scaleCtx m (appendCtx dPreE (uE : dOutE))) outPlug)
                                                                                (RFUsPrim (Is m) de drPlug)
                                                                                (subCtxAdd (subCtxRefl (appendCtx (scaleCtx m dPreE) (uScale m uE : scaleCtx m dOutE))) subPlug)
                                                )
needFieldDecompAt (NFAfterLazy _ nf) q pre (NFRAfterLazy LazyTm rdyF) rdyQ (RFUsTm (Is m) de dr) =
    case (splitAtPre @(LETerm a) pre (needUsageOkLen de), needFieldDecompAt nf q pre rdyF rdyQ dr) of
        (SplitAt dPreE uE dOutE lPreE lOutE eqE, FocusDecompFieldAt (Is k) (Is dPreR) (Is uR) (Is dRestR) (Is dOutR) lPreR lOutR eqR bfRestR subHeadR _ replugR) ->
            case (eqE, eqR) of
                (Refl, Refl) ->
                    case splitBFAt dPreE uE dOutE (needUsageOkBF de) of
                        SplitBF _ bfUE _ ->
                            let bfRest' = botFreeAdd (botFreeScale m bfUE) bfRestR
                                subHead' = addLeftFocusSubHead k (uScale m uE) dRestR uR subHeadR
                                lPre = sameLenTrans (sameLenSym (scaleCtxLen m lPreE)) lPreR
                             in case appendCtxScale m dPreE (uE : dOutE) of
                                    Refl -> case appendCtxAdd lPre (uScale m uE : scaleCtx m dOutE) (uR : dOutR) of
                                        Refl ->
                                            FocusDecompFieldAt
                                                (Is k)
                                                (Is (addCtx (scaleCtx m dPreE) dPreR))
                                                (Is (uAdd (uScale m uE) uR))
                                                (Is (uAdd (uScale m uE) dRestR))
                                                (Is (addCtx (scaleCtx m dOutE) dOutR))
                                                (addCtxLen (scaleCtxLen m lPreE) lPreR)
                                                (addCtxLen (scaleCtxLen m lOutE) lOutR)
                                                Refl
                                                bfRest'
                                                subHead'
                                                (\subZ -> addNonZeroNotZero (uAdd (uScale m uE) dRestR) k bfRest' (subUsageTrans (uAdd (uScale m uE) uR) subHead' subZ))
                                                ( \dv ->
                                                    case (replugR dv, sameLenR (needUsageOkLen dv)) of
                                                        (RFieldsSubstResult outPlug drPlug subPlug, Is deltaV) ->
                                                            let lA = sameLenTrans (sameLenSym (scaleCtxLen m lOutE)) lOutR
                                                                lB = sameLenTrans (sameLenSym lOutR) (scaleCtxLen k (needUsageOkLen dv))
                                                             in case appendCtxAdd lPre (uScale m uE : scaleCtx m dOutE) (dRestR : addCtx dOutR (scaleCtx k deltaV)) of
                                                                    Refl -> case addCtxAssoc lA lB of
                                                                        Refl ->
                                                                            RFieldsSubstResult
                                                                                (addCtx (scaleCtx m (appendCtx dPreE (uE : dOutE))) outPlug)
                                                                                (RFUsTm (Is m) de drPlug)
                                                                                (subCtxAdd (subCtxRefl (appendCtx (scaleCtx m dPreE) (uScale m uE : scaleCtx m dOutE))) subPlug)
                                                )
needFieldDecompAt (NFAfterErased nf) q pre (NFRAfterErased er rdyF) rdyQ dfs = case er of
    EraseTy -> case dfs of
        RFUsTy dr -> case needFieldDecompAt nf q pre rdyF rdyQ dr of
            FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ replug ->
                FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ (\dv -> case replug dv of RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTy dr') sub)
    EraseTyK -> case dfs of
        RFUsTyK dr -> case needFieldDecompAt nf q pre rdyF rdyQ dr of
            FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ replug ->
                FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ (\dv -> case replug dv of RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyK dr') sub)
    EraseTyArr -> case dfs of
        RFUsTyArr dr -> case needFieldDecompAt nf q pre rdyF rdyQ dr of
            FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ replug ->
                FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ (\dv -> case replug dv of RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyArr dr') sub)
    EraseCo -> case dfs of
        RFUsCo dr -> case needFieldDecompAt nf q pre rdyF rdyQ dr of
            FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ replug ->
                FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ (\dv -> case replug dv of RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsCo dr') sub)

needFieldReadyNil :: NeedFieldReady [] nf -> r
needFieldReadyNil r = case r of {}

needFieldReadyTwoTm :: NeedFieldReady (TagTm : TagTm : []) nf -> r
needFieldReadyTwoTm (NFRAfterLazy LazyTm (NFRAfterLazy LazyTm r2)) = needFieldReadyNil r2
needFieldReadyTwoTm (NFRAfterLazy LazyTm (NFRAfterErased e _)) = case e of {}
needFieldReadyTwoTm (NFRAfterErased e _) = case e of {}

fieldStepTwoTm :: FieldStep lit red (TagTm : TagTm : []) es es' -> r
fieldStepTwoTm (FieldPastLazy LazyTm (FieldPastLazy LazyTm fs2)) = case fs2 of {}
fieldStepTwoTm (FieldPastLazy LazyTm (FieldPastErased e _)) = case e of {}
fieldStepTwoTm (FieldPastErased e _) = case e of {}

liftFieldTwoTm :: LiftField (TagTm : TagTm : []) es rhs fs -> r
liftFieldTwoTm (LFAfterLazy LazyTm (LFAfterLazy LazyTm lf2)) = case lf2 of {}
liftFieldTwoTm (LFAfterLazy LazyTm (LFAfterErased e _)) = case e of {}
liftFieldTwoTm (LFAfterErased e _) = case e of {}

-- | Wrap a 'FocusDecompAt' replug continuation with 'NUSubMult'.
liftFocusSub ::
    SubLTy sc r r' ->
    FocusDecompAt lsig pre envOuter a q r delta ->
    FocusDecompAt lsig pre envOuter a q r' delta
liftFocusSub s (FocusDecompAt ik ip iu ir io lp lo eq bfr sh rz replug) =
    FocusDecompAt ik ip iu ir io lp lo eq bfr sh rz (\dv -> case replug dv of NeedStepResult d' dPlug sub -> NeedStepResult d' (NUSubMult s dPlug) sub)

-- | Prefix-generalized demand decomposition for 'NeedCtx'.
focusDecompAt ::
    forall lsig envOuter a r delta.
    foreach (q :: NeedCtx) (pre :: LEnv) ->
    NeedCtxReady q ->
    NeedUsageOk lsig (appendLEnv pre (LETerm a : envOuter)) (fillNeedCtx q (RVar (plus (ctxDepth q) (listLen pre)))) r delta ->
    FocusDecompAt lsig pre envOuter a q r delta
focusDecompAt NCHole pre NCRHole d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt NCHole pre NCRHole d')
    NUVar (Is env) _ lx ->
        case lookupUnique lx (lookupAtPrefix @(LETerm a) @envOuter pre) of
            Refl -> case lookupVal env lx of
                Is entA -> case splitAtPre @(LETerm a) @envOuter pre (zeroCtxLen env) of
                    SplitAt _ _ _ _ lOut _ -> case sameLenL lOut of
                        Is envOut -> case singleCtxAtPrefix pre entA envOut of
                            Refl ->
                                FocusDecompAt
                                    (Is MOne)
                                    (Is (zeroCtx pre))
                                    (Is (UMult MOne))
                                    (Is UZero)
                                    (Is (zeroCtx envOut))
                                    (zeroCtxLen pre)
                                    (zeroCtxLen envOut)
                                    Refl
                                    BFZero
                                    (SUMult SMRefl)
                                    notOneLeZero
                                    ( \dv ->
                                        case sameLenR (needUsageOkLen dv) of
                                            Is deltaV -> case scaleCtxOneEq deltaV of
                                                Refl -> case addCtxZeroL (needUsageOkLen dv) of
                                                    Refl ->
                                                        NeedStepResult
                                                            (appendCtx (zeroCtx pre) (UZero : deltaV))
                                                            (needUsageShiftN1 pre entA dv)
                                                            (subCtxRefl (appendCtx (zeroCtx pre) (UZero : deltaV)))
                                    )
focusDecompAt (NCApp q arg) pre (NCRApp rdyQ) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCApp q arg) pre (NCRApp rdyQ) d')
    NUApp (Is pm) df da ->
        case (focusDecompAt q pre rdyQ df, splitAtPre @(LETerm a) pre (needUsageOkLen da)) of
            (FocusDecompAt (Is k) (Is dPreF) (Is uF) (Is dRestF) (Is dOutF) lPreF lOutF eqF bfRestF subHeadF _ replugF, SplitAt dPreA uA dOutA lPreA lOutA eqA) ->
                case (eqF, eqA) of
                    (Refl, Refl) ->
                        case splitBFAt dPreA uA dOutA (needUsageOkBF da) of
                            SplitBF _ bfUA _ ->
                                let bfRest' = botFreeAdd bfRestF (botFreeScale pm bfUA)
                                    subHead' = addFocusSubHead k dRestF uF (uScale pm uA) subHeadF
                                    lPre = sameLenTrans (sameLenSym lPreF) (scaleCtxLen pm lPreA)
                                 in case appendCtxScale pm dPreA (uA : dOutA) of
                                        Refl -> case appendCtxAdd lPre (uF : dOutF) (uScale pm uA : scaleCtx pm dOutA) of
                                            Refl ->
                                                FocusDecompAt
                                                    (Is k)
                                                    (Is (addCtx dPreF (scaleCtx pm dPreA)))
                                                    (Is (uAdd uF (uScale pm uA)))
                                                    (Is (uAdd dRestF (uScale pm uA)))
                                                    (Is (addCtx dOutF (scaleCtx pm dOutA)))
                                                    (addCtxLen lPreF (scaleCtxLen pm lPreA))
                                                    (addCtxLen lOutF (scaleCtxLen pm lOutA))
                                                    Refl
                                                    bfRest'
                                                    subHead'
                                                    (\subZ -> addNonZeroNotZero (uAdd dRestF (uScale pm uA)) k bfRest' (subUsageTrans (uAdd uF (uScale pm uA)) subHead' subZ))
                                                    ( \dv ->
                                                        case (replugF dv, sameLenR (needUsageOkLen dv)) of
                                                            (NeedStepResult outPlug dfPlug subPlug, Is deltaV) ->
                                                                let lA = sameLenTrans (sameLenSym lOutF) (scaleCtxLen k (needUsageOkLen dv))
                                                                    lB = sameLenTrans (sameLenSym (scaleCtxLen k (needUsageOkLen dv))) (scaleCtxLen pm lOutA)
                                                                 in case appendCtxAdd lPre (dRestF : addCtx dOutF (scaleCtx k deltaV)) (uScale pm uA : scaleCtx pm dOutA) of
                                                                        Refl -> case addCtxShuffle3 lA lB of
                                                                            Refl ->
                                                                                NeedStepResult
                                                                                    (addCtx outPlug (scaleCtx pm (appendCtx dPreA (uA : dOutA))))
                                                                                    (NUApp (Is pm) dfPlug da)
                                                                                    (subCtxAdd subPlug (subCtxRefl (appendCtx (scaleCtx pm dPreA) (uScale pm uA : scaleCtx pm dOutA))))
                                                    )
focusDecompAt (NCUnbox q) pre (NCRUnbox rdyQ) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCUnbox q) pre (NCRUnbox rdyQ) d')
    NUUnbox d0 -> case focusDecompAt q pre rdyQ d0 of
        FocusDecompAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ replug ->
            FocusDecompAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ (\dv -> case replug dv of NeedStepResult d' dPlug sub -> NeedStepResult d' (NUUnbox dPlug) sub)
focusDecompAt (NCCoApp q) pre (NCRCoApp rdyQ) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCCoApp q) pre (NCRCoApp rdyQ) d')
    NUCoApp d0 -> case focusDecompAt q pre rdyQ d0 of
        FocusDecompAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ replug ->
            FocusDecompAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ (\dv -> case replug dv of NeedStepResult d' dPlug sub -> NeedStepResult d' (NUCoApp dPlug) sub)
focusDecompAt (NCCase q alts) pre (NCRCase rdyQ) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCCase q alts) pre (NCRCase rdyQ) d')
    NUCase (Is m) ld ds da ->
        case (focusDecompAt q pre rdyQ ds, splitAtPre @(LETerm a) pre (rAltsUsageOkLen da)) of
            (FocusDecompAt (Is k) (Is dPreS) (Is uS) (Is dRestS) (Is dOutS) lPreS lOutS eqS bfRestS subHeadS _ replugS, SplitAt dPreA uA dOutA lPreA lOutA eqA) ->
                case (eqS, eqA) of
                    (Refl, Refl) ->
                        case (splitBFAt dPreS uS dOutS (needUsageOkBF ds), splitBFAt dPreA uA dOutA (rAltsUsageOkBF da)) of
                            (SplitBF _ _ bfOutS, SplitBF _ bfUA _) ->
                                let bfRest' = botFreeAdd (botFreeScale m bfRestS) bfUA
                                    subHead' = scaleFocusSubHead m k dRestS uS uA bfRestS subHeadS
                                    lPre = sameLenTrans (sameLenSym (scaleCtxLen m lPreS)) lPreA
                                 in case appendCtxScale m dPreS (uS : dOutS) of
                                        Refl -> case appendCtxAdd lPre (uScale m uS : scaleCtx m dOutS) (uA : dOutA) of
                                            Refl ->
                                                FocusDecompAt
                                                    (Is (mMul m k))
                                                    (Is (addCtx (scaleCtx m dPreS) dPreA))
                                                    (Is (uAdd (uScale m uS) uA))
                                                    (Is (uAdd (uScale m dRestS) uA))
                                                    (Is (addCtx (scaleCtx m dOutS) dOutA))
                                                    (addCtxLen (scaleCtxLen m lPreS) lPreA)
                                                    (addCtxLen (scaleCtxLen m lOutS) lOutA)
                                                    Refl
                                                    bfRest'
                                                    subHead'
                                                    (\subZ -> addNonZeroNotZero (uAdd (uScale m dRestS) uA) (mMul m k) bfRest' (subUsageTrans (uAdd (uScale m uS) uA) subHead' subZ))
                                                    ( \dv ->
                                                        case (replugS dv, sameLenR (needUsageOkLen dv)) of
                                                            (NeedStepResult outPlug dPlug subPlug, Is deltaV) ->
                                                                NeedStepResult
                                                                    (addCtx (scaleCtx m outPlug) (appendCtx dPreA (uA : dOutA)))
                                                                    (NUCase (Is m) ld dPlug da)
                                                                    (scalePlugAddR m k dPreS dRestS dOutS dPreA uA dOutA deltaV lPreS lPreA lOutS lOutA (needUsageOkLen dv) bfOutS (needUsageOkBF dv) (needUsageOkBF dPlug) subPlug)
                                                    )
focusDecompAt (NCCaseR q alts) pre (NCRCaseR rdyQ) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCCaseR q alts) pre (NCRCaseR rdyQ) d')
    NUCaseR (Is m) ld ds da ->
        case (focusDecompAt q pre rdyQ ds, splitAtPre @(LETerm a) pre (rAltsRUsageOkLen da)) of
            (FocusDecompAt (Is k) (Is dPreS) (Is uS) (Is dRestS) (Is dOutS) lPreS lOutS eqS bfRestS subHeadS _ replugS, SplitAt dPreA uA dOutA lPreA lOutA eqA) ->
                case (eqS, eqA) of
                    (Refl, Refl) ->
                        case (splitBFAt dPreS uS dOutS (needUsageOkBF ds), splitBFAt dPreA uA dOutA (rAltsRUsageOkBF da)) of
                            (SplitBF _ _ bfOutS, SplitBF _ bfUA _) ->
                                let bfRest' = botFreeAdd (botFreeScale m bfRestS) bfUA
                                    subHead' = scaleFocusSubHead m k dRestS uS uA bfRestS subHeadS
                                    lPre = sameLenTrans (sameLenSym (scaleCtxLen m lPreS)) lPreA
                                 in case appendCtxScale m dPreS (uS : dOutS) of
                                        Refl -> case appendCtxAdd lPre (uScale m uS : scaleCtx m dOutS) (uA : dOutA) of
                                            Refl ->
                                                FocusDecompAt
                                                    (Is (mMul m k))
                                                    (Is (addCtx (scaleCtx m dPreS) dPreA))
                                                    (Is (uAdd (uScale m uS) uA))
                                                    (Is (uAdd (uScale m dRestS) uA))
                                                    (Is (addCtx (scaleCtx m dOutS) dOutA))
                                                    (addCtxLen (scaleCtxLen m lPreS) lPreA)
                                                    (addCtxLen (scaleCtxLen m lOutS) lOutA)
                                                    Refl
                                                    bfRest'
                                                    subHead'
                                                    (\subZ -> addNonZeroNotZero (uAdd (uScale m dRestS) uA) (mMul m k) bfRest' (subUsageTrans (uAdd (uScale m uS) uA) subHead' subZ))
                                                    ( \dv ->
                                                        case (replugS dv, sameLenR (needUsageOkLen dv)) of
                                                            (NeedStepResult outPlug dPlug subPlug, Is deltaV) ->
                                                                NeedStepResult
                                                                    (addCtx (scaleCtx m outPlug) (appendCtx dPreA (uA : dOutA)))
                                                                    (NUCaseR (Is m) ld dPlug da)
                                                                    (scalePlugAddR m k dPreS dRestS dOutS dPreA uA dOutA deltaV lPreS lPreA lOutS lOutA (needUsageOkLen dv) bfOutS (needUsageOkBF dv) (needUsageOkBF dPlug) subPlug)
                                                    )
focusDecompAt (NCIntAddLeft w q b) pre (NCRIntAddLeft ready) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCIntAddLeft w q b) pre (NCRIntAddLeft ready) d')
focusDecompAt (NCIntAddRight w a q) pre (NCRIntAddRight ready) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCIntAddRight w a q) pre (NCRIntAddRight ready) d')
focusDecompAt (NCCaseLit q ks arms0 def0) pre (NCRCaseLit rdyQ) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCCaseLit q ks arms0 def0) pre (NCRCaseLit rdyQ) d')
    NUCaseLit (Is m) (Is arms) (Is def) ds da ->
        case (focusDecompAt q pre rdyQ ds, splitAtPre @(LETerm a) pre (rLitAltsUsageOkLen da)) of
            (FocusDecompAt (Is k) (Is dPreS) (Is uS) (Is dRestS) (Is dOutS) lPreS lOutS eqS bfRestS subHeadS _ replugS, SplitAt dPreA uA dOutA lPreA lOutA eqA) ->
                case (eqS, eqA) of
                    (Refl, Refl) ->
                        case (splitBFAt dPreS uS dOutS (needUsageOkBF ds), splitBFAt dPreA uA dOutA (rLitAltsUsageOkBF da)) of
                            (SplitBF _ _ bfOutS, SplitBF _ bfUA _) ->
                                let bfRest' = botFreeAdd (botFreeScale m bfRestS) bfUA
                                    subHead' = scaleFocusSubHead m k dRestS uS uA bfRestS subHeadS
                                    lPre = sameLenTrans (sameLenSym (scaleCtxLen m lPreS)) lPreA
                                 in case appendCtxScale m dPreS (uS : dOutS) of
                                        Refl -> case appendCtxAdd lPre (uScale m uS : scaleCtx m dOutS) (uA : dOutA) of
                                            Refl ->
                                                FocusDecompAt
                                                    (Is (mMul m k))
                                                    (Is (addCtx (scaleCtx m dPreS) dPreA))
                                                    (Is (uAdd (uScale m uS) uA))
                                                    (Is (uAdd (uScale m dRestS) uA))
                                                    (Is (addCtx (scaleCtx m dOutS) dOutA))
                                                    (addCtxLen (scaleCtxLen m lPreS) lPreA)
                                                    (addCtxLen (scaleCtxLen m lOutS) lOutA)
                                                    Refl
                                                    bfRest'
                                                    subHead'
                                                    (\subZ -> addNonZeroNotZero (uAdd (uScale m dRestS) uA) (mMul m k) bfRest' (subUsageTrans (uAdd (uScale m uS) uA) subHead' subZ))
                                                    ( \dv ->
                                                        case (replugS dv, sameLenR (needUsageOkLen dv)) of
                                                            (NeedStepResult outPlug dPlug subPlug, Is deltaV) ->
                                                                NeedStepResult
                                                                    (addCtx (scaleCtx m outPlug) (appendCtx dPreA (uA : dOutA)))
                                                                    (NUCaseLit (Is m) (Is arms) (Is def) dPlug da)
                                                                    (scalePlugAddR m k dPreS dRestS dOutS dPreA uA dOutA deltaV lPreS lPreA lOutS lOutA (needUsageOkLen dv) bfOutS (needUsageOkBF dv) (needUsageOkBF dPlug) subPlug)
                                                    )
focusDecompAt (NCCon dC iC ordC nf q) pre (NCRCon rdyF rdyQ) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCCon dC iC ordC nf q) pre (NCRCon rdyF rdyQ) d')
    NUCon ld li dfs ->
        case needFieldDecompAt nf q pre rdyF rdyQ dfs of
            FocusDecompFieldAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ replug ->
                FocusDecompAt (Is k) (Is dPre) (Is u) (Is dRest) (Is dOut) lPre lOut eq bfRest subHead refZ (\dv -> case replug dv of RFieldsSubstResult d' dfs' sub -> NeedStepResult d' (NUCon ld li dfs') sub)
    NUMultOne _ -> needFieldReadyNil rdyF
    NUMultMany _ -> needFieldReadyNil rdyF
    NUMultMul _ _ -> needFieldReadyTwoTm rdyF
focusDecompAt (NCLet eL q) pre (NCRLet rdyQ) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCLet eL q) pre (NCRLet rdyQ) d')
    NULetLive (Is pm) de db sub0 ->
        case needUsageOkLen db of
            SameLenCons (LETerm b) _ _ -> case plusSuccR (ctxDepth q) (listLen pre) of
                Refl -> case (focusDecompAt q (LETerm b : pre) rdyQ db, splitAtPre @(LETerm a) pre (needUsageOkLen de)) of
                    (FocusDecompAt (Is k) _ (Is uB) (Is dRestB) (Is dOutB) (SameLenCons _ h0 lPreB) lOutB eqB bfRestB subHeadB _ replugB, SplitAt dPreE uE dOutE lPreE lOutE eqE) ->
                        case (eqB, eqE) of
                            (Refl, Refl) ->
                                case splitBFAt dPreE uE dOutE (needUsageOkBF de) of
                                    SplitBF _ bfUE _ ->
                                        let bfRest' = botFreeAdd bfRestB (botFreeScale pm bfUE)
                                            subHead' = addFocusSubHead k dRestB uB (uScale pm uE) subHeadB
                                            lPre = sameLenTrans (sameLenSym lPreB) (scaleCtxLen pm lPreE)
                                         in case sameLenR lPreB of
                                                Is dPreB -> case appendCtxScale pm dPreE (uE : dOutE) of
                                                    Refl -> case appendCtxAdd lPre (uB : dOutB) (uScale pm uE : scaleCtx pm dOutE) of
                                                        Refl ->
                                                            FocusDecompAt
                                                                (Is k)
                                                                (Is (addCtx dPreB (scaleCtx pm dPreE)))
                                                                (Is (uAdd uB (uScale pm uE)))
                                                                (Is (uAdd dRestB (uScale pm uE)))
                                                                (Is (addCtx dOutB (scaleCtx pm dOutE)))
                                                                (addCtxLen lPreB (scaleCtxLen pm lPreE))
                                                                (addCtxLen lOutB (scaleCtxLen pm lOutE))
                                                                Refl
                                                                bfRest'
                                                                subHead'
                                                                (\subZ -> addNonZeroNotZero (uAdd dRestB (uScale pm uE)) k bfRest' (subUsageTrans (uAdd uB (uScale pm uE)) subHead' subZ))
                                                                ( \dv ->
                                                                    case (replugB dv, sameLenR (needUsageOkLen dv)) of
                                                                        (NeedStepResult dRes_ dbPlug (SCCons _ _ subH subTail), Is deltaV) -> case dRes_ of
                                                                            _ : outPlug ->
                                                                                let lA = sameLenTrans (sameLenSym lOutB) (scaleCtxLen k (needUsageOkLen dv))
                                                                                    lB = sameLenTrans (sameLenSym (scaleCtxLen k (needUsageOkLen dv))) (scaleCtxLen pm lOutE)
                                                                                 in case appendCtxAdd lPre (dRestB : addCtx dOutB (scaleCtx k deltaV)) (uScale pm uE : scaleCtx pm dOutE) of
                                                                                        Refl -> case addCtxShuffle3 lA lB of
                                                                                            Refl ->
                                                                                                NeedStepResult
                                                                                                    (addCtx outPlug (scaleCtx pm (appendCtx dPreE (uE : dOutE))))
                                                                                                    (NULetLive (Is pm) de dbPlug (subUsageTrans h0 subH sub0))
                                                                                                    (subCtxAdd subTail (subCtxRefl (appendCtx (scaleCtx pm dPreE) (uScale pm uE : scaleCtx pm dOutE))))
                                                                )
    NULetSpent (Is v) rv de db sub0 ->
        case needUsageOkLen db of
            SameLenCons (LETerm b) _ _ -> case plusSuccR (ctxDepth q) (listLen pre) of
                Refl -> case focusDecompAt q (LETerm b : pre) rdyQ db of
                    FocusDecompAt (Is k) _ (Is uB) (Is dRestB) (Is dOutB) (SameLenCons _ h0 lPreB) lOutB eqB bfRestB subHeadB refZB replugB ->
                        case eqB of
                            Refl -> case sameLenR lPreB of
                                Is dPreB ->
                                    FocusDecompAt
                                        (Is k)
                                        (Is dPreB)
                                        (Is uB)
                                        (Is dRestB)
                                        (Is dOutB)
                                        lPreB
                                        lOutB
                                        Refl
                                        bfRestB
                                        subHeadB
                                        refZB
                                        ( \dv ->
                                            case replugB dv of
                                                NeedStepResult dRes_ dbPlug (SCCons _ _ subH subTail) -> case dRes_ of
                                                    _ : outPlug ->
                                                        NeedStepResult outPlug (NULetSpent (Is v) rv de dbPlug (subUsageTrans h0 subH sub0)) subTail
                                        )
focusDecompAt (NCLetRhs qRhs qBody) pre (NCRLetRhs rdyRhs rdyBody) d = case d of
    NUSubMult s d' -> liftFocusSub s (focusDecompAt (NCLetRhs qRhs qBody) pre (NCRLetRhs rdyRhs rdyBody) d')
    NULetLive (Is pm) dRhs dBody sub0 ->
        case needUsageOkLen dBody of
            SameLenCons _ _ lb -> case (focusDecompAt qRhs pre rdyRhs dRhs, splitAtPre @(LETerm a) pre lb) of
                (FocusDecompAt (Is k) (Is dPreR) (Is uR) (Is dRestR) (Is dOutR) lPreR lOutR eqR bfRestR subHeadR _ replugR, SplitAt dPreB uB dOutB lPreB lOutB eqB) ->
                    case (eqR, eqB) of
                        (Refl, Refl) ->
                            case (splitBFAt dPreR uR dOutR (needUsageOkBF dRhs), needUsageOkBF dBody) of
                                (SplitBF _ _ bfOutR, BFCCons _ _ bfTailB) ->
                                    case splitBFAt dPreB uB dOutB bfTailB of
                                        SplitBF _ bfUB _ ->
                                            let bfRest' = botFreeAdd bfUB (botFreeScale pm bfRestR)
                                                subHead' = scaleFocusRightSubHead pm k dRestR uR uB bfRestR subHeadR
                                                lPre = sameLenTrans (sameLenSym lPreB) (scaleCtxLen pm lPreR)
                                             in case appendCtxScale pm dPreR (uR : dOutR) of
                                                    Refl -> case appendCtxAdd lPre (uB : dOutB) (uScale pm uR : scaleCtx pm dOutR) of
                                                        Refl ->
                                                            FocusDecompAt
                                                                (Is (mMul pm k))
                                                                (Is (addCtx dPreB (scaleCtx pm dPreR)))
                                                                (Is (uAdd uB (uScale pm uR)))
                                                                (Is (uAdd uB (uScale pm dRestR)))
                                                                (Is (addCtx dOutB (scaleCtx pm dOutR)))
                                                                (addCtxLen lPreB (scaleCtxLen pm lPreR))
                                                                (addCtxLen lOutB (scaleCtxLen pm lOutR))
                                                                Refl
                                                                bfRest'
                                                                subHead'
                                                                (\subZ -> addNonZeroNotZero (uAdd uB (uScale pm dRestR)) (mMul pm k) bfRest' (subUsageTrans (uAdd uB (uScale pm uR)) subHead' subZ))
                                                                ( \dv ->
                                                                    case (replugR dv, sameLenR (needUsageOkLen dv)) of
                                                                        (NeedStepResult outPlug dRhsPlug subPlug, Is deltaV) ->
                                                                            NeedStepResult
                                                                                (addCtx (appendCtx dPreB (uB : dOutB)) (scaleCtx pm outPlug))
                                                                                (NULetLive (Is pm) dRhsPlug dBody sub0)
                                                                                (scalePlugAddL pm k dPreR dRestR dOutR dPreB uB dOutB deltaV lPreR lPreB lOutR lOutB (needUsageOkLen dv) bfOutR (needUsageOkBF dv) (needUsageOkBF dRhsPlug) subPlug)
                                                                )
    NULetSpent _ _ _ dBody sub0 ->
        case plusZeroR (ctxDepth qBody) of
            Refl -> case focusDecompAt qBody [] rdyBody dBody of
                FocusDecompAt _ _ _ _ _ SameLenNil _ Refl _ _ refZ _ -> case refZ sub0 of {}

{- | Single-use refutation: a spent linear @RLet@ binding (@SubUsage d0 UZero@) can never
appear at the demanded focus of any call-by-need evaluation context.
-}
spentNotDemanded ::
    foreach (q :: NeedCtx) ->
    NeedCtxReady q ->
    NeedUsageOk lsig (LETerm a : env) (fillNeedCtx q (RVar (ctxDepth q))) r (d0 : db) ->
    SubUsage d0 UZero ->
    Void
spentNotDemanded q rdy db sub0 = case plusZeroR (ctxDepth q) of
    Refl -> case focusDecompAt q [] rdy db of
        FocusDecompAt _ _ _ _ _ SameLenNil _ Refl _ _ refZ _ -> refZ sub0

-- ---------------------------------------------------------------------------
-- Helpers for NeedStep preservation (NCase, NCaseR, NCaseLit, NConField, NLiftConField)
-- ---------------------------------------------------------------------------

-- | Result of looking up an alternative in 'RAltsUsageOk'.
data RAltFound lsig env q ord fs alt r dAlts where
    RAltFound ::
        foreach (dAlt :: UsageCtx) ->
        NeedUsageOk lsig env alt (altLTy q ord fs r) dAlt ->
        SubCtx dAlt dAlts ->
        RAltFound lsig env q ord fs alt r dAlts

rLookupAlt ::
    RAltsUsageOk lsig env q cs alts r dAlts ->
    Lookup cs i (MkLinCon ord fs) ->
    Lookup alts i alt ->
    RAltFound lsig env q ord fs alt r dAlts
rLookupAlt (RAUsEmpty _ _) l _ = case l of {}
rLookupAlt (RAUsOne d) LHere LHere = case sameLenR (needUsageOkLen d) of
    Is dAlt -> RAltFound dAlt d (subCtxRefl dAlt)
rLookupAlt (RAUsOne _) (LThere l) _ = case l of {}
rLookupAlt (RAUsCons d dr) LHere LHere =
    let l = sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsUsageOkLen dr)
     in case sameLenR (needUsageOkLen d) of
            Is dAlt -> RAltFound dAlt d (subCtxSupL l)
rLookupAlt (RAUsCons d dr) (LThere lc) (LThere la) =
    let l = sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsUsageOkLen dr)
     in case rLookupAlt dr lc la of
            RAltFound dAlt da sub -> RAltFound dAlt da (subCtxTrans sub (subCtxSupR l))

-- | Result of looking up a retained alternative in 'RAltsRUsageOk'.
data RAltRFound lsig env q ord fs alt r dAlts where
    RAltRFound ::
        foreach (dAlt :: UsageCtx) ->
        NeedUsageOk lsig env alt (altRLTy q ord fs r) dAlt ->
        SubCtx dAlt dAlts ->
        RAltRFound lsig env q ord fs alt r dAlts

rLookupAltR ::
    RAltsRUsageOk lsig env q cs alts r dAlts ->
    Lookup cs i (MkLinCon ord fs) ->
    Lookup alts i alt ->
    RAltRFound lsig env q ord fs alt r dAlts
rLookupAltR (RARUsEmpty _ _) l _ = case l of {}
rLookupAltR (RARUsOne d) LHere LHere = case sameLenR (needUsageOkLen d) of
    Is dAlt -> RAltRFound dAlt d (subCtxRefl dAlt)
rLookupAltR (RARUsOne _) (LThere l) _ = case l of {}
rLookupAltR (RARUsCons d dr) LHere LHere =
    let l = sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsRUsageOkLen dr)
     in case sameLenR (needUsageOkLen d) of
            Is dAlt -> RAltRFound dAlt d (subCtxSupL l)
rLookupAltR (RARUsCons d dr) (LThere lc) (LThere la) =
    let l = sameLenTrans (sameLenSym (needUsageOkLen d)) (rAltsRUsageOkLen dr)
     in case rLookupAltR dr lc la of
            RAltRFound dAlt da sub -> RAltRFound dAlt da (subCtxTrans sub (subCtxSupR l))

-- | Result of looking up a literal branch in 'RLitAltsUsageOk'.
data RLitBranchFound lsig env q arm r dAlts where
    RLitBranchFound ::
        foreach (d0 :: Usage) (dArm :: UsageCtx) ->
        NeedUsageOk lsig (LETerm LBase : env) arm r (d0 : dArm) ->
        SubUsage d0 (UMult q) ->
        SubCtx dArm dAlts ->
        RLitBranchFound lsig env q arm r dAlts

rLookupLitBranch ::
    foreach (m :: Maybe Nat) (arms :: List RTerm) (def :: RTerm) ->
    RLitAltsUsageOk lsig env q (appendRDef arms def) r dAlts ->
    RLitBranchFound lsig env q (branchAt m arms def) r dAlts
rLookupLitBranch m arms def da = case m of
    Nothing -> case arms of
        [] -> case da of
            RLUsNil d sub0 -> case needUsageOkLen d of
                SameLenCons _ d0 l -> case sameLenR l of
                    Is dArm -> RLitBranchFound d0 dArm d sub0 (subCtxRefl dArm)
        _ : rest -> case rest of
            [] -> case da of
                RLUsCons d _ dr -> case needUsageOkLen d of
                    SameLenCons _ _ ld ->
                        let l = sameLenTrans (sameLenSym ld) (rLitAltsUsageOkLen dr)
                         in case rLookupLitBranch Nothing [] def dr of
                                RLitBranchFound d0 dArm dDef sub0 sub -> RLitBranchFound d0 dArm dDef sub0 (subCtxTrans sub (subCtxSupR l))
            _ : _ -> case da of
                RLUsCons d _ dr -> case needUsageOkLen d of
                    SameLenCons _ _ ld ->
                        let l = sameLenTrans (sameLenSym ld) (rLitAltsUsageOkLen dr)
                         in case rLookupLitBranch Nothing rest def dr of
                                RLitBranchFound d0 dArm dDef sub0 sub -> RLitBranchFound d0 dArm dDef sub0 (subCtxTrans sub (subCtxSupR l))
    Just k -> case arms of
        [] -> case da of
            RLUsNil d sub0 -> case needUsageOkLen d of
                SameLenCons _ d0 l -> case sameLenR l of
                    Is dArm -> RLitBranchFound d0 dArm d sub0 (subCtxRefl dArm)
        _ : rest -> case k of
            Zero -> case rest of
                [] -> case da of
                    RLUsCons d sub0 dr -> case needUsageOkLen d of
                        SameLenCons _ d0 ld ->
                            let l = sameLenTrans (sameLenSym ld) (rLitAltsUsageOkLen dr)
                             in case sameLenR ld of
                                    Is dArm -> RLitBranchFound d0 dArm d sub0 (subCtxSupL l)
                _ : _ -> case da of
                    RLUsCons d sub0 dr -> case needUsageOkLen d of
                        SameLenCons _ d0 ld ->
                            let l = sameLenTrans (sameLenSym ld) (rLitAltsUsageOkLen dr)
                             in case sameLenR ld of
                                    Is dArm -> RLitBranchFound d0 dArm d sub0 (subCtxSupL l)
            Succ k' -> case rest of
                [] -> case da of
                    RLUsCons d _ dr -> case needUsageOkLen d of
                        SameLenCons _ _ ld ->
                            let l = sameLenTrans (sameLenSym ld) (rLitAltsUsageOkLen dr)
                             in case rLookupLitBranch (Just k') [] def dr of
                                    RLitBranchFound d0 dArm dDef sub0 sub -> RLitBranchFound d0 dArm dDef sub0 (subCtxTrans sub (subCtxSupR l))
                _ : _ -> case da of
                    RLUsCons d _ dr -> case needUsageOkLen d of
                        SameLenCons _ _ ld ->
                            let l = sameLenTrans (sameLenSym ld) (rLitAltsUsageOkLen dr)
                             in case rLookupLitBranch (Just k') rest def dr of
                                    RLitBranchFound d0 dArm dDef sub0 sub -> RLitBranchFound d0 dArm dDef sub0 (subCtxTrans sub (subCtxSupR l))

-- | Usage preservation for 'rApplyOrd' on erased constructor fields.
rApplyOrdUsage ::
    foreach (q :: Mult) (es :: List RTerm) ->
    NeedUsageOk lsig env alt (altLTy q ord fs r) dAlt ->
    RFieldsUsageOk lsig env ord fs es dFields ->
    NeedStepResult lsig env (rApplyOrd ord alt es) r (addCtx (scaleCtx q dFields) dAlt)
rApplyOrdUsage q [] dAlt (RFUsNil (Is env)) =
    case scaleZeroCtx q env of
        Refl -> case addCtxZeroL (needUsageOkLen dAlt) of
            Refl -> case sameLenR (needUsageOkLen dAlt) of
                Is da -> NeedStepResult da dAlt (subCtxRefl da)
rApplyOrdUsage q es dAlt (RFUsTy dr) = rApplyOrdUsage q es (NUUnbox dAlt) dr
rApplyOrdUsage q es dAlt (RFUsTyK dr) = rApplyOrdUsage q es (NUUnbox dAlt) dr
rApplyOrdUsage q es dAlt (RFUsTyArr dr) = rApplyOrdUsage q es (NUUnbox dAlt) dr
rApplyOrdUsage q es dAlt (RFUsCo dr) = rApplyOrdUsage q es (NUCoApp dAlt) dr
rApplyOrdUsage q (_ : es) dAlt (RFUsTm (Is m) de dr) =
    let lde = needUsageOkLen de
        ldr = rFieldsUsageOkLen dr
        lalt = needUsageOkLen dAlt
        lScM = scaleCtxLen m lde
        l12 = sameLenTrans (sameLenSym lScM) ldr
        dNext = NUApp (Is (mMul q m)) dAlt de
     in case (sameLenR lde, sameLenR ldr, sameLenR lalt) of
            (Is deltaE, Is deltaR, Is deltaAlt) ->
                case rApplyOrdUsage q es dNext dr of
                    NeedStepResult dOut dOutDer subOut ->
                        let lScQdr = scaleCtxLen q ldr
                            lScQScM = scaleCtxLen q lScM
                            bfE = needUsageOkBF de
                            bfR = rFieldsUsageOkBF dr
                            step1 = subCtxAdd (subCtxRefl (scaleCtx q deltaR)) (subCtxAdd (subCtxRefl deltaAlt) (subCtxScaleUMulAssocBF q m bfE))
                            lA = sameLenTrans (sameLenSym lScQdr) lalt
                            lB = sameLenTrans (sameLenSym lalt) lScQScM
                            subRearrange =
                                case addCtxRearrange3 lA lB of
                                    Refl -> subCtxAdd (subCtxScaleAddDistRev q l12 (scaleCtxBF m bfE) bfR) (subCtxRefl deltaAlt)
                         in NeedStepResult dOut dOutDer (subCtxTrans subOut (subCtxTrans step1 subRearrange))
rApplyOrdUsage q (_ : es) dAlt (RFUsPrim (Is m) de dr) =
    let lde = needUsageOkLen de
        ldr = rFieldsUsageOkLen dr
        lalt = needUsageOkLen dAlt
        lScM = scaleCtxLen m lde
        l12 = sameLenTrans (sameLenSym lScM) ldr
        deThunk = NULam (needUsageShift Zero (LETerm LBase) de) subUsageZeroMany
        dNext = NUApp (Is (mMul q m)) dAlt deThunk
     in case (sameLenR lde, sameLenR ldr, sameLenR lalt) of
            (Is deltaE, Is deltaR, Is deltaAlt) ->
                case rApplyOrdUsage q es dNext dr of
                    NeedStepResult dOut dOutDer subOut ->
                        let lScQdr = scaleCtxLen q ldr
                            lScQScM = scaleCtxLen q lScM
                            bfE = needUsageOkBF de
                            bfR = rFieldsUsageOkBF dr
                            step1 = subCtxAdd (subCtxRefl (scaleCtx q deltaR)) (subCtxAdd (subCtxRefl deltaAlt) (subCtxScaleUMulAssocBF q m bfE))
                            lA = sameLenTrans (sameLenSym lScQdr) lalt
                            lB = sameLenTrans (sameLenSym lalt) lScQScM
                            subRearrange =
                                case addCtxRearrange3 lA lB of
                                    Refl -> subCtxAdd (subCtxScaleAddDistRev q l12 (scaleCtxBF m bfE) bfR) (subCtxRefl deltaAlt)
                         in NeedStepResult dOut dOutDer (subCtxTrans subOut (subCtxTrans step1 subRearrange))

-- | Usage preservation for strict primitive field reduction inside 'RCon'.
rFieldStepUsage ::
    foreach (es :: List RTerm) ->
    RFieldsUsageOk lsig env ord fs es delta ->
    FieldStep RLit NeedStep ord es es' ->
    RFieldsSubstResult lsig env ord fs es' delta
rFieldStepUsage es dfs fstp = case fstp of
    FieldHere st -> case dfs of
        RFUsPrim (Is m) de dr -> case es of
            e : _ -> case needUsagePreserve e de st of
                NeedStepResult dE' de' subE ->
                    case sameLenR (rFieldsUsageOkLen dr) of
                        Is deltaR -> RFieldsSubstResult (addCtx (scaleCtx m dE') deltaR) (RFUsPrim (Is m) de' dr) (subCtxAdd (subCtxScaleBF m m (needUsageOkBF de') SMRefl subE) (subCtxRefl deltaR))
    FieldPastPrim st -> case dfs of
        RFUsPrim (Is m) de dr -> case es of
            _ : es' -> case rFieldStepUsage es' dr st of
                RFieldsSubstResult dR' dr' subR ->
                    case sameLenR (needUsageOkLen de) of
                        Is deltaE -> RFieldsSubstResult (addCtx (scaleCtx m deltaE) dR') (RFUsPrim (Is m) de dr') (subCtxAdd (subCtxRefl (scaleCtx m deltaE)) subR)
    FieldPastLazy LazyTm st -> case dfs of
        RFUsTm (Is m) de dr -> case es of
            _ : es' -> case rFieldStepUsage es' dr st of
                RFieldsSubstResult dR' dr' subR ->
                    case sameLenR (needUsageOkLen de) of
                        Is deltaE -> RFieldsSubstResult (addCtx (scaleCtx m deltaE) dR') (RFUsTm (Is m) de dr') (subCtxAdd (subCtxRefl (scaleCtx m deltaE)) subR)
    FieldPastErased er st -> case er of
        EraseTy -> case dfs of
            RFUsTy dr -> case rFieldStepUsage es dr st of
                RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTy dr') sub
        EraseTyK -> case dfs of
            RFUsTyK dr -> case rFieldStepUsage es dr st of
                RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyK dr') sub
        EraseTyArr -> case dfs of
            RFUsTyArr dr -> case rFieldStepUsage es dr st of
                RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsTyArr dr') sub
        EraseCo -> case dfs of
            RFUsCo dr -> case rFieldStepUsage es dr st of
                RFieldsSubstResult d dr' sub -> RFieldsSubstResult d (RFUsCo dr') sub

{- | Helper: @NLiftCase@ / @NLiftLet@ / @LFHere@ algebraic bound:
@addCtx (addCtx (scaleCtx q dTail) dSib) (scaleCtx (mMul q rho) dE) <= addCtx (scaleCtx q (addCtx dTail (scaleCtx rho dE))) dSib@.
-}
liftScaleBound ::
    foreach (q :: Mult) (rho :: Mult) ->
    SameLen dTail dE ->
    SameLen dTail dSib ->
    BotFreeCtx dTail ->
    BotFreeCtx dE ->
    SubCtx
        (addCtx (addCtx (scaleCtx q dTail) dSib) (scaleCtx (mMul q rho) dE))
        (addCtx (scaleCtx q (addCtx dTail (scaleCtx rho dE))) dSib)
liftScaleBound q rho lTE lTS bfTail bfE =
    case (sameLenL lTE, sameLenR lTE, sameLenR lTS) of
        (Is dTail, Is dE, Is dSib) ->
            let l12 = scaleCtxLen rho lTE
                lA = sameLenTrans (sameLenSym (scaleCtxLen q (sameLenRefl dTail))) lTS
                lB = sameLenTrans (sameLenSym lTS) (scaleCtxLen (mMul q rho) lTE)
             in case addCtxShuffle3 lA lB of
                    Refl ->
                        subCtxAdd
                            ( subCtxTrans
                                (subCtxAdd (subCtxRefl (scaleCtx q dTail)) (subCtxScaleUMulAssocBF q rho bfE))
                                (subCtxScaleAddDistRev q l12 bfTail (scaleCtxBF rho bfE))
                            )
                            (subCtxRefl dSib)

-- | Result of floating an 'RLet' out of a constructor argument list via 'LiftField'.
data LiftFieldResult lsig env ord fs rhs fs' delta where
    LFLive ::
        Is pm ->
        Is b ->
        Is d0 ->
        Is dBody ->
        Is dRhs ->
        NeedUsageOk lsig env rhs b dRhs ->
        RFieldsUsageOk lsig (LETerm b : env) ord fs fs' (d0 : dBody) ->
        SubUsage d0 (UMult pm) ->
        SubCtx (addCtx dBody (scaleCtx pm dRhs)) delta ->
        LiftFieldResult lsig env ord fs rhs fs' delta
    LFSpent ::
        Is v ->
        Is b ->
        Is d0 ->
        Is dBody ->
        RValue v ->
        NeedUsageOk lsig env v b dVal ->
        RFieldsUsageOk lsig (LETerm b : env) ord fs fs' (d0 : dBody) ->
        SubUsage d0 UZero ->
        SubCtx dBody delta ->
        LiftFieldResult lsig env ord fs v fs' delta

-- | First-order chain of 'SubLTy' subtyping steps for call-by-need peeling.
data NeedCast a b where
    NCId :: NeedCast a a
    NCStep :: SubLTy sc a b -> NeedCast b c -> NeedCast a c

applyNeedCast :: NeedCast a b -> NeedUsageOk lsig env e a d -> NeedUsageOk lsig env e b d
applyNeedCast NCId d = d
applyNeedCast (NCStep s rest) d = applyNeedCast rest (NUSubMult s d)

compNeedCast :: NeedCast a b -> NeedCast b c -> NeedCast a c
compNeedCast NCId g = g
compNeedCast (NCStep s f) g = NCStep s (compNeedCast f g)

-- | View of a 'SubLTy' targeting an arrow 'LArr'.
data SubLTyArrView a1 pm a2 r2 where
    SLAV ::
        Is m1 ->
        a1 :~: LArr m1 a1Dom r1 ->
        SubMult m1 pm ->
        NeedCast a2 a1Dom ->
        NeedCast r1 r2 ->
        SubLTyArrView a1 pm a2 r2

subLTyArrView :: foreach (pm :: Mult) -> SubLTy sc a1 (LArr pm a2 r2) -> SubLTyArrView a1 pm a2 r2
subLTyArrView pm SLTCRefl = SLAV (Is pm) Refl SMRefl NCId NCId
subLTyArrView _ (SLTCOne subOneW) = SLAV (Is MOne) Refl subOneW NCId NCId
subLTyArrView pm (SLTCArr s1 s2) = SLAV (Is pm) Refl SMRefl (NCStep s1 NCId) (NCStep s2 NCId)
subLTyArrView pm (SLTCPi s2) = SLAV (Is pm) Refl SMRefl NCId (NCStep s2 NCId)
subLTyArrView pm (SLTCTrans _ s1 s2) = case subLTyArrView pm s2 of
    SLAV (Is mMid) Refl subM2 fArg2 fRes2 -> case subLTyArrView mMid s1 of
        SLAV (Is m1) Refl subM1 fArg1 fRes1 ->
            SLAV (Is m1) Refl (SMTrans mMid subM1 subM2) (compNeedCast fArg2 fArg1) (compNeedCast fRes1 fRes2)

-- | View of a 'SubLTy' targeting a polymorphic 'LAll'.
data SubLTyAllView a1 r2 where
    SLAllV ::
        a1 :~: LAll r1 ->
        NeedCast r1 r2 ->
        SubLTyAllView a1 r2

subLTyAllView :: SubLTy sc a1 (LAll r2) -> SubLTyAllView a1 r2
subLTyAllView SLTCRefl = SLAllV Refl NCId
subLTyAllView (SLTCAll s) = SLAllV Refl (NCStep s NCId)
subLTyAllView (SLTCTrans _ s1 s2) = case subLTyAllView s2 of
    SLAllV Refl f2 -> case subLTyAllView s1 of
        SLAllV Refl f1 -> SLAllV Refl (compNeedCast f1 f2)

-- | Peel 'NUSubMult' layers around an 'NULam' for 'NBeta'.
nbetaPeel ::
    foreach (pm :: Mult) ->
    NeedUsageOk lsig env (RLam b) (LArr pm a r) df ->
    NeedUsageOk lsig env arg a da ->
    NeedStepResult lsig env (RLet arg b) r (addCtx df (scaleCtx pm da))
nbetaPeel pm (NULam db sub0) de = case (needUsageOkLen db, sameLenR (needUsageOkLen de)) of
    (SameLenCons _ _ lb, Is deltaE) -> case sameLenR lb of
        Is deltaB -> NeedStepResult (addCtx deltaB (scaleCtx pm deltaE)) (NULetLive (Is pm) de db sub0) (subCtxRefl (addCtx deltaB (scaleCtx pm deltaE)))
nbetaPeel pm (NUSubMult sub df') da = case subLTyArrView pm sub of
    SLAV (Is m1) Refl subM fArg fRes -> case nbetaPeel m1 df' (applyNeedCast fArg da) of
        NeedStepResult d' d'Der subD -> case (sameLenR (needUsageOkLen df'), sameLenR (needUsageOkLen da)) of
            (Is deltaF, Is deltaA) ->
                NeedStepResult
                    d'
                    (applyNeedCast fRes d'Der)
                    (subCtxTrans subD (subCtxAdd (subCtxRefl deltaF) (subCtxScaleBF m1 pm (needUsageOkBF da) subM (subCtxRefl deltaA))))

-- | Peel 'NUSubMult' layers around an 'NUBox' for 'NUnbox'.
nunboxPeel ::
    NeedUsageOk lsig env (RBox b) (LAll r) d ->
    NeedStepResult lsig env (substRTerm Zero RAbsurd b) r d
nunboxPeel (NUBox db _) = case needUsageSubstIrrel Zero RAbsurd LHere db of
    NeedSubstResult d' d'Der sub -> NeedStepResult d' d'Der sub
nunboxPeel (NUSubMult s d) = case subLTyAllView s of
    SLAllV Refl f -> case nunboxPeel d of
        NeedStepResult d' d'Der sub -> NeedStepResult d' (applyNeedCast f d'Der) sub

-- | Peel 'NUSubMult' layers around an 'NUCoLam' for 'NCoBeta'.
ncobetaPeel ::
    NeedUsageOk lsig env (RCoLam b) (LCoArr r) d ->
    NeedStepResult lsig env (substRTerm Zero RAbsurd b) r d
ncobetaPeel (NUCoLam db _) = case needUsageSubstIrrel Zero RAbsurd LHere db of
    NeedSubstResult d' d'Der sub -> NeedStepResult d' d'Der sub
ncobetaPeel (NUSubMult s d) = case subLTyCoArrRefl s of Refl -> ncobetaPeel d

-- | Peel 'NUSubMult' layers around an 'NUCon' at datatype type 'LCon'.
data NeedConView lsig env d d' i ord es delta where
    NCVCon ::
        d :~: d' ->
        Lookup lsig d cs ->
        Lookup cs i (MkLinCon ord fs) ->
        RFieldsUsageOk lsig env ord fs es delta ->
        NeedConView lsig env d d' i ord es delta

peelNeedCon :: NeedUsageOk lsig env (RCon d i ord es) (LCon d') delta -> NeedConView lsig env d d' i ord es delta
peelNeedCon (NUCon ld li dfs) = NCVCon Refl ld li dfs
peelNeedCon (NUSubMult s d) = case subLTyConRefl s of Refl -> peelNeedCon d

-- | Peel 'NUSubMult' layers around an 'NULit'.
data NeedLitView env delta where
    NLVLit ::
        Is env ->
        delta :~: zeroCtx env ->
        NeedLitView env delta

peelNeedLit :: NeedUsageOk lsig env (RLit l) LBase delta -> NeedLitView env delta
peelNeedLit (NULit ienv) = NLVLit ienv Refl
peelNeedLit (NUSubMult s d) = case subLTyBaseRefl s of Refl -> peelNeedLit d

-- | Peel 'NUSubMult' layers around an 'RLet' derivation.
data NeedLetView lsig env e1 e2 a delta where
    NLVLive ::
        Is rho ->
        NeedUsageOk lsig env e1 b de ->
        NeedUsageOk lsig (LETerm b : env) e2 a (d0 : df) ->
        SubUsage d0 (UMult rho) ->
        NeedLetView lsig env e1 e2 a (addCtx df (scaleCtx rho de))
    NLVSpent ::
        Is v ->
        RValue v ->
        NeedUsageOk lsig env v b de ->
        NeedUsageOk lsig (LETerm b : env) e2 a (d0 : df) ->
        SubUsage d0 UZero ->
        NeedLetView lsig env v e2 a df

peelNeedLet :: NeedUsageOk lsig env (RLet e1 e2) a delta -> NeedLetView lsig env e1 e2 a delta
peelNeedLet (NULetLive irho de df sub0) = NLVLive irho de df sub0
peelNeedLet (NULetSpent iv rv de df sub0) = NLVSpent iv rv de df sub0
peelNeedLet (NUSubMult s d) = case peelNeedLet d of
    NLVLive irho de df sub0 -> NLVLive irho de (NUSubMult s df) sub0
    NLVSpent iv rv de df sub0 -> NLVSpent iv rv de (NUSubMult s df) sub0

liftFieldUsage ::
    RFieldsUsageOk lsig env ord fs es delta ->
    LiftField ord es rhs fs' ->
    LiftFieldResult lsig env ord fs rhs fs' delta
liftFieldUsage dfs lf = case lf of
    LFHere -> case dfs of
        RFUsPrim (Is m) dLet dr -> case peelNeedLet dLet of
            NLVLive (Is rho) dRhs dBody sub0 ->
                case (needUsageOkLen dBody, needUsageOkBF dBody) of
                    (SameLenCons (LETerm b) d0 lB, BFCCons _ bf0 bfB) ->
                        let dr' = rFieldsUsageShift Zero (LETerm b) dr
                            lRhs = needUsageOkLen dRhs
                            lR = rFieldsUsageOkLen dr
                            lBRhs = sameLenTrans (sameLenSym lB) lRhs
                            lBR = sameLenTrans (sameLenSym lB) lR
                         in case (sameLenR lB, sameLenR lRhs, sameLenR lR) of
                                (Is deltaB, Is deltaRhs, Is deltaR) ->
                                    case uScaleMultEq m rho of
                                        Refl ->
                                            LFLive
                                                (Is (mMul m rho))
                                                (Is b)
                                                (Is (uAdd (uScale m d0) UZero))
                                                (Is (addCtx (scaleCtx m deltaB) deltaR))
                                                (Is deltaRhs)
                                                dRhs
                                                (RFUsPrim (Is m) dBody dr')
                                                (case uAddZeroR (uScale m d0) of Refl -> subUsageScaleBF m m d0 (UMult rho) bf0 SMRefl sub0)
                                                (liftScaleBound m rho lBRhs lBR bfB (needUsageOkBF dRhs))
            NLVSpent (Is v) rv dVal dBody sub0 ->
                case (needUsageOkLen dBody, needUsageOkBF dBody) of
                    (SameLenCons (LETerm b) d0 lB, BFCCons _ bf0 _) ->
                        let dr' = rFieldsUsageShift Zero (LETerm b) dr
                         in case (sameLenR lB, sameLenR (rFieldsUsageOkLen dr)) of
                                (Is deltaB, Is deltaR) ->
                                    case uScaleZeroEq m of
                                        Refl ->
                                            LFSpent
                                                (Is v)
                                                (Is b)
                                                (Is (uAdd (uScale m d0) UZero))
                                                (Is (addCtx (scaleCtx m deltaB) deltaR))
                                                rv
                                                dVal
                                                (RFUsPrim (Is m) dBody dr')
                                                (case uAddZeroR (uScale m d0) of Refl -> subUsageScaleBF m m d0 UZero bf0 SMRefl sub0)
                                                (subCtxRefl (addCtx (scaleCtx m deltaB) deltaR))
    LFAfterPrim lf' -> case dfs of
        RFUsPrim (Is m) de dr -> case liftFieldUsage dr lf' of
            LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD dr' sub0 subR ->
                case rFieldsUsageOkLen dr' of
                    SameLenCons _ _ lBody ->
                        let de' = needUsageShift Zero (LETerm b) de
                            lE = needUsageOkLen de
                            lA = sameLenTrans (sameLenSym (scaleCtxLen m lE)) lBody
                            lB = sameLenTrans (sameLenSym lBody) (scaleCtxLen pm (needUsageOkLen dRhsD))
                         in case sameLenR lE of
                                Is deltaE -> case uScaleZeroEq m of
                                    Refl -> case uAddZeroL d0 of
                                        Refl -> case addCtxAssoc lA lB of
                                            Refl ->
                                                LFLive
                                                    (Is pm)
                                                    (Is b)
                                                    (Is d0)
                                                    (Is (addCtx (scaleCtx m deltaE) dBody))
                                                    (Is dRhs)
                                                    dRhsD
                                                    (RFUsPrim (Is m) de' dr')
                                                    sub0
                                                    (subCtxAdd (subCtxRefl (scaleCtx m deltaE)) subR)
            LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal dr' sub0 subR ->
                let de' = needUsageShift Zero (LETerm b) de
                 in case sameLenR (needUsageOkLen de) of
                        Is deltaE -> case uScaleZeroEq m of
                            Refl -> case uAddZeroL d0 of
                                Refl ->
                                    LFSpent
                                        (Is v)
                                        (Is b)
                                        (Is d0)
                                        (Is (addCtx (scaleCtx m deltaE) dBody))
                                        rv
                                        dVal
                                        (RFUsPrim (Is m) de' dr')
                                        sub0
                                        (subCtxAdd (subCtxRefl (scaleCtx m deltaE)) subR)
    LFAfterLazy LazyTm lf' -> case dfs of
        RFUsTm (Is m) de dr -> case liftFieldUsage dr lf' of
            LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD dr' sub0 subR ->
                case rFieldsUsageOkLen dr' of
                    SameLenCons _ _ lBody ->
                        let de' = needUsageShift Zero (LETerm b) de
                            lE = needUsageOkLen de
                            lA = sameLenTrans (sameLenSym (scaleCtxLen m lE)) lBody
                            lB = sameLenTrans (sameLenSym lBody) (scaleCtxLen pm (needUsageOkLen dRhsD))
                         in case sameLenR lE of
                                Is deltaE -> case uScaleZeroEq m of
                                    Refl -> case uAddZeroL d0 of
                                        Refl -> case addCtxAssoc lA lB of
                                            Refl ->
                                                LFLive
                                                    (Is pm)
                                                    (Is b)
                                                    (Is d0)
                                                    (Is (addCtx (scaleCtx m deltaE) dBody))
                                                    (Is dRhs)
                                                    dRhsD
                                                    (RFUsTm (Is m) de' dr')
                                                    sub0
                                                    (subCtxAdd (subCtxRefl (scaleCtx m deltaE)) subR)
            LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal dr' sub0 subR ->
                let de' = needUsageShift Zero (LETerm b) de
                 in case sameLenR (needUsageOkLen de) of
                        Is deltaE -> case uScaleZeroEq m of
                            Refl -> case uAddZeroL d0 of
                                Refl ->
                                    LFSpent
                                        (Is v)
                                        (Is b)
                                        (Is d0)
                                        (Is (addCtx (scaleCtx m deltaE) dBody))
                                        rv
                                        dVal
                                        (RFUsTm (Is m) de' dr')
                                        sub0
                                        (subCtxAdd (subCtxRefl (scaleCtx m deltaE)) subR)
    LFAfterErased er lf' -> case er of
        EraseTy -> case dfs of
            RFUsTy dr -> case liftFieldUsage dr lf' of
                LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD dr' sub0 sub -> LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD (RFUsTy dr') sub0 sub
                LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal dr' sub0 sub -> LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal (RFUsTy dr') sub0 sub
        EraseTyK -> case dfs of
            RFUsTyK dr -> case liftFieldUsage dr lf' of
                LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD dr' sub0 sub -> LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD (RFUsTyK dr') sub0 sub
                LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal dr' sub0 sub -> LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal (RFUsTyK dr') sub0 sub
        EraseTyArr -> case dfs of
            RFUsTyArr dr -> case liftFieldUsage dr lf' of
                LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD dr' sub0 sub -> LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD (RFUsTyArr dr') sub0 sub
                LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal dr' sub0 sub -> LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal (RFUsTyArr dr') sub0 sub
        EraseCo -> case dfs of
            RFUsCo dr -> case liftFieldUsage dr lf' of
                LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD dr' sub0 sub -> LFLive (Is pm) (Is b) (Is d0) (Is dBody) (Is dRhs) dRhsD (RFUsCo dr') sub0 sub
                LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal dr' sub0 sub -> LFSpent (Is v) (Is b) (Is d0) (Is dBody) rv dVal (RFUsCo dr') sub0 sub

-- | Graded call-by-need usage preservation across all 25 constructors of 'NeedStep'.
needUsagePreserve ::
    foreach (e :: RTerm) ->
    NeedUsageOk lsig env e a delta ->
    NeedStep e e' ->
    NeedStepResult lsig env e' a delta
needUsagePreserve e (NUSubMult sub d) st = case needUsagePreserve e d st of
    NeedStepResult d' d'Der subD -> NeedStepResult d' (NUSubMult sub d'Der) subD
needUsagePreserve e d st = case st of
    NBeta -> case d of
        NUApp (Is pm) dFun de -> nbetaPeel pm dFun de
    NFix -> case d of
        NUFix de -> case (needUsageOkLen de, needUsageOkBF de) of
            (SameLenCons _ d0 l, BFCCons _ _ bfe) -> case sameLenR l of
                Is deltaE -> case scaleUCtxMultEq MMany (scaleCtx MMany deltaE) of
                    Refl ->
                        NeedStepResult
                            (addCtx deltaE (scaleCtx MMany (scaleCtx MMany deltaE)))
                            (NULetLive (Is MMany) (NUFix de) de (subUsageMany d0))
                            (subCtxFixAbsorbBF (UMult MMany) (BFMult MMany) bfe)
    NUnbox -> case d of
        NUUnbox dBox -> nunboxPeel dBox
    NCoBeta -> case d of
        NUCoApp dCoLam -> ncobetaPeel dCoLam
    NCase _ hit -> case d of
        NUCase (Is q) ld dCon da -> case e of
            RCase (RCon _ _ _ es) _ -> case peelNeedCon dCon of
                NCVCon Refl ld' li dfs -> case lookupUnique ld ld' of
                    Refl -> case rLookupAlt da li hit of
                        RAltFound _ dAlt subAlt -> case rApplyOrdUsage q es dAlt dfs of
                            NeedStepResult dOut dOutDer subOut -> case sameLenR (rFieldsUsageOkLen dfs) of
                                Is dFields -> NeedStepResult dOut dOutDer (subCtxTrans subOut (subCtxAdd (subCtxRefl (scaleCtx q dFields)) subAlt))
    NCaseR _ hit -> case d of
        NUCaseR (Is q) ld dCon da -> case e of
            RCaseR (RCon _ _ _ es) _ -> case peelNeedCon dCon of
                NCVCon Refl ld' li dfs -> case lookupUnique ld ld' of
                    Refl -> case rLookupAltR da li hit of
                        RAltRFound _ dAlt subAlt -> case rApplyOrdUsage q es dAlt dfs of
                            NeedStepResult dOut dOutDer subOut -> case sameLenR (rFieldsUsageOkLen dfs) of
                                Is dFields -> NeedStepResult dOut (NUCoApp dOutDer) (subCtxTrans subOut (subCtxAdd (subCtxRefl (scaleCtx q dFields)) subAlt))
    NCaseLit -> case d of
        NUCaseLit (Is q) (Is arms) (Is def) dLit da -> case e of
            RCaseLit (RLit l) keys _ _ -> case peelNeedLit dLit of
                NLVLit (Is env) Refl -> case scaleZeroCtx q env of
                    Refl -> case addCtxZeroL (rLitAltsUsageOkLen da) of
                        Refl -> case rLookupLitBranch (findLit l keys) arms def da of
                            RLitBranchFound d0 _ dArmDer _ subArm -> case needUsageOkBF dArmDer of
                                BFCCons _ b0 _ -> case needUsageSubstTerm Zero (RLit l) LHere (NULit (Is env)) dArmDer of
                                    NeedSubstResult d' d'Der subSubst -> case scaleUZeroRCtx d0 env b0 of
                                        Refl -> case addCtxZeroR (subCtxLenR (rLitAltsUsageOkLen da) subArm) of
                                            Refl -> NeedStepResult d' d'Der (subCtxTrans subSubst subArm)
    NConField fs -> case d of
        NUCon ld li dfs -> case e of
            RCon _ _ _ es -> case rFieldStepUsage es dfs fs of
                RFieldsSubstResult d' dfs' sub -> NeedStepResult d' (NUCon ld li dfs') sub
        NUMultOne _ -> case fs of {}
        NUMultMany _ -> case fs of {}
        NUMultMul _ _ -> fieldStepTwoTm fs
    NAppL st' -> case d of
        NUApp (Is pm) df da -> case e of
            RApp f _ -> case needUsagePreserve f df st' of
                NeedStepResult df' dfD subF -> case sameLenR (needUsageOkLen da) of
                    Is deltaA -> NeedStepResult (addCtx df' (scaleCtx pm deltaA)) (NUApp (Is pm) dfD da) (subCtxAdd subF (subCtxRefl (scaleCtx pm deltaA)))
    NUnboxCong st' -> case d of
        NUUnbox de -> case e of
            RUnbox e0 -> case needUsagePreserve e0 de st' of
                NeedStepResult d' d'Der sub -> NeedStepResult d' (NUUnbox d'Der) sub
    NCoAppCong st' -> case d of
        NUCoApp df -> case e of
            RCoApp f -> case needUsagePreserve f df st' of
                NeedStepResult d' d'Der sub -> NeedStepResult d' (NUCoApp d'Der) sub
    NCaseScrut st' -> case d of
        NUCase (Is q) ld ds da -> case e of
            RCase scrut _ -> case needUsagePreserve scrut ds st' of
                NeedStepResult ds' dsD subS -> case sameLenR (rAltsUsageOkLen da) of
                    Is dAlts -> NeedStepResult (addCtx (scaleCtx q ds') dAlts) (NUCase (Is q) ld dsD da) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) (subCtxRefl dAlts))
    NCaseRScrut st' -> case d of
        NUCaseR (Is q) ld ds da -> case e of
            RCaseR scrut _ -> case needUsagePreserve scrut ds st' of
                NeedStepResult ds' dsD subS -> case sameLenR (rAltsRUsageOkLen da) of
                    Is dAlts -> NeedStepResult (addCtx (scaleCtx q ds') dAlts) (NUCaseR (Is q) ld dsD da) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) (subCtxRefl dAlts))
    NCaseLitScrut st' -> case d of
        NUCaseLit (Is q) (Is arms) (Is def) ds da -> case e of
            RCaseLit scrut _ _ _ -> case needUsagePreserve scrut ds st' of
                NeedStepResult ds' dsD subS -> case sameLenR (rLitAltsUsageOkLen da) of
                    Is dAlts -> NeedStepResult (addCtx (scaleCtx q ds') dAlts) (NUCaseLit (Is q) (Is arms) (Is def) dsD da) (subCtxAdd (subCtxScaleBF q q (needUsageOkBF dsD) SMRefl subS) (subCtxRefl dAlts))
    NLetBody st' -> case d of
        NULetLive (Is pm) de db sub0 -> case e of
            RLet _ b -> case needUsagePreserve b db st' of
                NeedStepResult dRes_ dbD (SCCons _ u0 subH subB) -> case dRes_ of
                    _ : db' -> case sameLenR (needUsageOkLen de) of
                        Is deltaE -> NeedStepResult (addCtx db' (scaleCtx pm deltaE)) (NULetLive (Is pm) de dbD (subUsageTrans u0 subH sub0)) (subCtxAdd subB (subCtxRefl (scaleCtx pm deltaE)))
        NULetSpent (Is v) rv dv db sub0 -> case e of
            RLet _ b -> case needUsagePreserve b db st' of
                NeedStepResult dRes_ dbD (SCCons _ u0 subH subB) -> case dRes_ of _ : db' -> NeedStepResult db' (NULetSpent (Is v) rv dv dbD (subUsageTrans u0 subH sub0)) subB
    NDeref (Is q) rv rdy -> case d of
        NULetLive (Is pm) dv db sub0 -> case e of
            RLet v _ -> case plusZeroR (ctxDepth q) of
                Refl -> case focusDecompAt q [] rdy db of
                    FocusDecompAt (Is k) _ (Is d0) (Is dRest) (Is dOut) SameLenNil lOut Refl bfRest subHead _ replug ->
                        case (replug dv, sameLenR (needUsageOkLen dv)) of
                            (NeedStepResult dRes_ db'Der (SCCons _ _ subH subTail), Is deltaV) -> case dRes_ of
                                _ : db' ->
                                    let subAll = subUsageTrans d0 subHead sub0
                                        bfV = needUsageOkBF dv
                                     in case bfRest of
                                            BFZero -> case subAll of
                                                SUMult subKPi ->
                                                    NeedStepResult
                                                        db'
                                                        (NULetSpent (Is v) rv dv db'Der subH)
                                                        (subCtxTrans subTail (subCtxAdd (subCtxRefl dOut) (subCtxScaleBF k pm bfV subKPi (subCtxRefl deltaV))))
                                            BFMult r -> case subAll of
                                                SUMult subManyPi ->
                                                    let lA = sameLenTrans (sameLenSym lOut) (scaleCtxLen k (needUsageOkLen dv))
                                                        lB = sameLenTrans (sameLenSym (scaleCtxLen k (needUsageOkLen dv))) (scaleCtxLen pm (needUsageOkLen dv))
                                                        subStep1 = subCtxAdd subTail (subCtxRefl (scaleCtx pm deltaV))
                                                        subStep2 =
                                                            case addCtxAssoc lA lB of
                                                                Refl ->
                                                                    subCtxAdd
                                                                        (subCtxRefl dOut)
                                                                        ( subCtxTrans
                                                                            (subCtxAdd (subCtxScaleBF k pm bfV (SMTrans MMany SMMany subManyPi) (subCtxRefl deltaV)) (subCtxRefl (scaleCtx pm deltaV)))
                                                                            (subCtxManyAbsorbBF pm subManyPi bfV)
                                                                        )
                                                     in NeedStepResult
                                                            (addCtx db' (scaleCtx pm deltaV))
                                                            (NULetLive (Is pm) dv db'Der (subUsageTrans (UMult r) subH (SUMult (SMTrans MMany SMMany subManyPi))))
                                                            (subCtxTrans subStep1 subStep2)
        NULetSpent _ _ _ db sub0 -> case spentNotDemanded q rdy db sub0 of {}
    NForce (Is q) rdy st' -> case d of
        NULetLive (Is pm) de db sub0 -> case e of
            RLet e0 _ -> case needUsagePreserve e0 de st' of
                NeedStepResult de' deD subE -> case needUsageOkLen db of
                    SameLenCons _ _ lb -> case sameLenR lb of
                        Is dbTail -> NeedStepResult (addCtx dbTail (scaleCtx pm de')) (NULetLive (Is pm) deD db sub0) (subCtxAdd (subCtxRefl dbTail) (subCtxScaleBF pm pm (needUsageOkBF deD) SMRefl subE))
        NULetSpent _ _ _ db sub0 -> case spentNotDemanded q rdy db sub0 of {}
    NLiftLet -> case d of
        NULetLive (Is pm) dInner db sub1 -> case peelNeedLet dInner of
            NLVLive (Is rho) de1 de2 sub2 ->
                case (needUsageOkLen de2, needUsageOkBF de2, needUsageOkLen db, needUsageOkBF db) of
                    (SameLenCons (LETerm a1) d02 l2, BFCCons _ bf02 bf2, SameLenCons _ _ lb, BFCCons _ _ _) ->
                        let db' = needUsageShift (Succ Zero) (LETerm a1) db
                            lE1 = needUsageOkLen de1
                            lScPi2 = scaleCtxLen pm l2
                            lScPi1 = scaleCtxLen (mMul pm rho) lE1
                            lA = sameLenTrans (sameLenSym lb) lScPi2
                            lB = sameLenTrans (sameLenSym lScPi2) lScPi1
                            l12 = sameLenTrans (sameLenSym l2) (scaleCtxLen rho lE1)
                         in case (sameLenR l2, sameLenR lE1, sameLenR lb) of
                                (Is d2, Is d1, Is dB) -> case uScaleMultEq pm rho of
                                    Refl -> case uAddZeroL (uScale pm d02) of
                                        Refl ->
                                            NeedStepResult
                                                (addCtx (addCtx dB (scaleCtx pm d2)) (scaleCtx (mMul pm rho) d1))
                                                (NULetLive (Is (mMul pm rho)) de1 (NULetLive (Is pm) de2 db' sub1) (subUsageScaleBF pm pm d02 (UMult rho) bf02 SMRefl sub2))
                                                ( case addCtxAssoc lA lB of
                                                    Refl ->
                                                        subCtxAdd
                                                            (subCtxRefl dB)
                                                            ( subCtxTrans
                                                                (subCtxAdd (subCtxRefl (scaleCtx pm d2)) (subCtxScaleUMulAssocBF pm rho (needUsageOkBF de1)))
                                                                (subCtxScaleAddDistRev pm l12 bf2 (scaleCtxBF rho (needUsageOkBF de1)))
                                                            )
                                                )
            NLVSpent (Is v1) rv1 de1 de2 sub2 ->
                case (needUsageOkLen de2, needUsageOkBF de2, needUsageOkLen db) of
                    (SameLenCons (LETerm a1) d02 l2, BFCCons _ bf02 _, SameLenCons _ _ lb) ->
                        let db' = needUsageShift (Succ Zero) (LETerm a1) db
                         in case (sameLenR l2, sameLenR lb) of
                                (Is d2, Is dB) -> case uScaleZeroEq pm of
                                    Refl -> case uAddZeroL (uScale pm d02) of
                                        Refl ->
                                            NeedStepResult
                                                (addCtx dB (scaleCtx pm d2))
                                                (NULetSpent (Is v1) rv1 de1 (NULetLive (Is pm) de2 db' sub1) (subUsageScaleBF pm pm d02 UZero bf02 SMRefl sub2))
                                                (subCtxRefl (addCtx dB (scaleCtx pm d2)))
        NULetSpent _ rv _ _ _ -> case rv of {}
    NLiftApp -> case d of
        NUApp (Is pm) dFun da -> case peelNeedLet dFun of
            NLVLive (Is rho) de df sub0 -> case needUsageOkLen df of
                SameLenCons (LETerm b) d0 lf ->
                    let da' = needUsageShift Zero (LETerm b) da
                        lE = needUsageOkLen de
                        lA = needUsageOkLen da
                        l1 = sameLenTrans (sameLenSym lf) (scaleCtxLen pm lA)
                        l2 = sameLenTrans (sameLenSym (scaleCtxLen pm lA)) (scaleCtxLen rho lE)
                     in case (sameLenR lf, sameLenR lE, sameLenR lA) of
                            (Is dF, Is dE, Is dA) -> case uScaleZeroEq pm of
                                Refl -> case uAddZeroR d0 of
                                    Refl -> case addCtxShuffle3 l1 l2 of
                                        Refl ->
                                            NeedStepResult
                                                (addCtx (addCtx dF (scaleCtx pm dA)) (scaleCtx rho dE))
                                                (NULetLive (Is rho) de (NUApp (Is pm) df da') sub0)
                                                (subCtxRefl (addCtx (addCtx dF (scaleCtx pm dA)) (scaleCtx rho dE)))
            NLVSpent (Is v) rv de df sub0 -> case needUsageOkLen df of
                SameLenCons (LETerm b) d0 lf ->
                    let da' = needUsageShift Zero (LETerm b) da
                     in case (sameLenR lf, sameLenR (needUsageOkLen da)) of
                            (Is dF, Is dA) -> case uScaleZeroEq pm of
                                Refl -> case uAddZeroR d0 of
                                    Refl ->
                                        NeedStepResult
                                            (addCtx dF (scaleCtx pm dA))
                                            (NULetSpent (Is v) rv de (NUApp (Is pm) df da') sub0)
                                            (subCtxRefl (addCtx dF (scaleCtx pm dA)))
    NLiftUnbox -> case d of
        NUUnbox dInner -> case peelNeedLet dInner of
            NLVLive (Is rho) de df sub0 -> case (needUsageOkLen df, sameLenR (needUsageOkLen de)) of
                (SameLenCons _ _ lf, Is dE) -> case sameLenR lf of
                    Is dF -> NeedStepResult (addCtx dF (scaleCtx rho dE)) (NULetLive (Is rho) de (NUUnbox df) sub0) (subCtxRefl (addCtx dF (scaleCtx rho dE)))
            NLVSpent (Is v) rv de df sub0 -> case needUsageOkLen df of
                SameLenCons _ _ lf -> case sameLenR lf of
                    Is dF -> NeedStepResult dF (NULetSpent (Is v) rv de (NUUnbox df) sub0) (subCtxRefl dF)
    NLiftCoApp -> case d of
        NUCoApp dInner -> case peelNeedLet dInner of
            NLVLive (Is rho) de df sub0 -> case (needUsageOkLen df, sameLenR (needUsageOkLen de)) of
                (SameLenCons _ _ lf, Is dE) -> case sameLenR lf of
                    Is dF -> NeedStepResult (addCtx dF (scaleCtx rho dE)) (NULetLive (Is rho) de (NUCoApp df) sub0) (subCtxRefl (addCtx dF (scaleCtx rho dE)))
            NLVSpent (Is v) rv de df sub0 -> case needUsageOkLen df of
                SameLenCons _ _ lf -> case sameLenR lf of
                    Is dF -> NeedStepResult dF (NULetSpent (Is v) rv de (NUCoApp df) sub0) (subCtxRefl dF)
    NLiftCase -> case d of
        NUCase (Is q) ld dScrut da -> case peelNeedLet dScrut of
            NLVLive (Is rho) de df sub0 -> case (needUsageOkLen df, needUsageOkBF df) of
                (SameLenCons (LETerm b) d0 lf, BFCCons _ bf0 bfF) ->
                    let da' = rAltsUsageShift Zero (LETerm b) da
                        lE = needUsageOkLen de
                        lA = rAltsUsageOkLen da
                        lFE = sameLenTrans (sameLenSym lf) lE
                        lFA = sameLenTrans (sameLenSym lf) lA
                     in case (sameLenR lf, sameLenR lE, sameLenR lA) of
                            (Is dF, Is dE, Is dA) -> case uScaleMultEq q rho of
                                Refl -> case uAddZeroR (uScale q d0) of
                                    Refl ->
                                        NeedStepResult
                                            (addCtx (addCtx (scaleCtx q dF) dA) (scaleCtx (mMul q rho) dE))
                                            (NULetLive (Is (mMul q rho)) de (NUCase (Is q) ld df da') (subUsageScaleBF q q d0 (UMult rho) bf0 SMRefl sub0))
                                            (liftScaleBound q rho lFE lFA bfF (needUsageOkBF de))
            NLVSpent (Is v) rv de df sub0 -> case (needUsageOkLen df, needUsageOkBF df) of
                (SameLenCons (LETerm b) d0 lf, BFCCons _ bf0 _) ->
                    let da' = rAltsUsageShift Zero (LETerm b) da
                     in case (sameLenR lf, sameLenR (rAltsUsageOkLen da)) of
                            (Is dF, Is dA) -> case uScaleZeroEq q of
                                Refl -> case uAddZeroR (uScale q d0) of
                                    Refl ->
                                        NeedStepResult
                                            (addCtx (scaleCtx q dF) dA)
                                            (NULetSpent (Is v) rv de (NUCase (Is q) ld df da') (subUsageScaleBF q q d0 UZero bf0 SMRefl sub0))
                                            (subCtxRefl (addCtx (scaleCtx q dF) dA))
    NLiftCaseR -> case d of
        NUCaseR (Is q) ld dScrut da -> case peelNeedLet dScrut of
            NLVLive (Is rho) de df sub0 -> case (needUsageOkLen df, needUsageOkBF df) of
                (SameLenCons (LETerm b) d0 lf, BFCCons _ bf0 bfF) ->
                    let da' = rAltsRUsageShift Zero (LETerm b) da
                        lE = needUsageOkLen de
                        lA = rAltsRUsageOkLen da
                        lFE = sameLenTrans (sameLenSym lf) lE
                        lFA = sameLenTrans (sameLenSym lf) lA
                     in case (sameLenR lf, sameLenR lE, sameLenR lA) of
                            (Is dF, Is dE, Is dA) -> case uScaleMultEq q rho of
                                Refl -> case uAddZeroR (uScale q d0) of
                                    Refl ->
                                        NeedStepResult
                                            (addCtx (addCtx (scaleCtx q dF) dA) (scaleCtx (mMul q rho) dE))
                                            (NULetLive (Is (mMul q rho)) de (NUCaseR (Is q) ld df da') (subUsageScaleBF q q d0 (UMult rho) bf0 SMRefl sub0))
                                            (liftScaleBound q rho lFE lFA bfF (needUsageOkBF de))
            NLVSpent (Is v) rv de df sub0 -> case (needUsageOkLen df, needUsageOkBF df) of
                (SameLenCons (LETerm b) d0 lf, BFCCons _ bf0 _) ->
                    let da' = rAltsRUsageShift Zero (LETerm b) da
                     in case (sameLenR lf, sameLenR (rAltsRUsageOkLen da)) of
                            (Is dF, Is dA) -> case uScaleZeroEq q of
                                Refl -> case uAddZeroR (uScale q d0) of
                                    Refl ->
                                        NeedStepResult
                                            (addCtx (scaleCtx q dF) dA)
                                            (NULetSpent (Is v) rv de (NUCaseR (Is q) ld df da') (subUsageScaleBF q q d0 UZero bf0 SMRefl sub0))
                                            (subCtxRefl (addCtx (scaleCtx q dF) dA))
    NLiftCaseLit -> case d of
        NUCaseLit (Is q) (Is arms) (Is def) dScrut da -> case peelNeedLet dScrut of
            NLVLive (Is rho) de df sub0 -> case (needUsageOkLen df, needUsageOkBF df) of
                (SameLenCons (LETerm b) d0 lf, BFCCons _ bf0 bfF) ->
                    let da' = rLitAltsUsageShift Zero (LETerm b) da
                        lE = needUsageOkLen de
                        lA = rLitAltsUsageOkLen da
                        lFE = sameLenTrans (sameLenSym lf) lE
                        lFA = sameLenTrans (sameLenSym lf) lA
                     in case (sameLenR lf, sameLenR lE, sameLenR lA) of
                            (Is dF, Is dE, Is dA) -> case shiftAppendRDef (Succ Zero) arms def of
                                Refl -> case uScaleMultEq q rho of
                                    Refl -> case uAddZeroR (uScale q d0) of
                                        Refl ->
                                            NeedStepResult
                                                (addCtx (addCtx (scaleCtx q dF) dA) (scaleCtx (mMul q rho) dE))
                                                (NULetLive (Is (mMul q rho)) de (NUCaseLit (Is q) (Is (shiftRTerms (Succ Zero) arms)) (Is (shiftRTerm (Succ Zero) def)) df da') (subUsageScaleBF q q d0 (UMult rho) bf0 SMRefl sub0))
                                                (liftScaleBound q rho lFE lFA bfF (needUsageOkBF de))
            NLVSpent (Is v) rv de df sub0 -> case (needUsageOkLen df, needUsageOkBF df) of
                (SameLenCons (LETerm b) d0 lf, BFCCons _ bf0 _) ->
                    let da' = rLitAltsUsageShift Zero (LETerm b) da
                     in case (sameLenR lf, sameLenR (rLitAltsUsageOkLen da)) of
                            (Is dF, Is dA) -> case shiftAppendRDef (Succ Zero) arms def of
                                Refl -> case uScaleZeroEq q of
                                    Refl -> case uAddZeroR (uScale q d0) of
                                        Refl ->
                                            NeedStepResult
                                                (addCtx (scaleCtx q dF) dA)
                                                (NULetSpent (Is v) rv de (NUCaseLit (Is q) (Is (shiftRTerms (Succ Zero) arms)) (Is (shiftRTerm (Succ Zero) def)) df da') (subUsageScaleBF q q d0 UZero bf0 SMRefl sub0))
                                                (subCtxRefl (addCtx (scaleCtx q dF) dA))
    NLiftConField lf -> case d of
        NUCon ld li dfs -> case liftFieldUsage dfs lf of
            LFLive (Is pm) _ _ (Is dBody) (Is dRhs) dRhsD dfs' sub0 sub ->
                NeedStepResult (addCtx dBody (scaleCtx pm dRhs)) (NULetLive (Is pm) dRhsD (NUCon ld li dfs') sub0) sub
            LFSpent (Is v) _ _ (Is dBody) rv dVal dfs' sub0 sub ->
                NeedStepResult dBody (NULetSpent (Is v) rv dVal (NUCon ld li dfs') sub0) sub
        NUMultOne _ -> case lf of {}
        NUMultMany _ -> case lf of {}
        NUMultMul _ _ -> liftFieldTwoTm lf

-- | Multi-step graded call-by-need usage preservation across 'NeedStepsTo'.
needUsagePreserveStar ::
    foreach (e :: RTerm) ->
    NeedUsageOk lsig env e a delta ->
    NeedStepsTo e e' ->
    NeedStepResult lsig env e' a delta
needUsagePreserveStar _ d StarRefl = case sameLenR (needUsageOkLen d) of
    Is delta -> NeedStepResult delta d (subCtxRefl delta)
needUsagePreserveStar e d (StarStep st rest) = case needStepTarget e st of
    Is mid -> case needUsagePreserve e d st of
        NeedStepResult _ dMid sub1 -> case needUsagePreserveStar mid dMid rest of
            NeedStepResult dFinal dFinalDer sub2 -> NeedStepResult dFinal dFinalDer (subCtxTrans sub2 sub1)
