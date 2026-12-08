{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Post-hoc scoping extraction for the second kernel (Eisenberg's thesis,
Appendix C, Lemma C.12).

See Note [Pre-11c raw coercion leaves and erased scoping].
-}
module DHCore.Dep.AppendixC.Scoping (
    -- * Pre-11c raw scoping counterexample
    unscopedCo (..),
    unscopedExpr (..),
    unscopedCoTyped (..),
    unscopedExprTyped (..),
    unscopedCoNotImage (..),
    unscopedExprNotImage (..),

    -- * Runtime-erased scoping (unconditional on raw HasType)
    ScopedRTerm (..),
    ScopedRTerms (..),
    lookupEntryLtLen (..),
    eraseTermScoped (..),
    eraseTermsScoped (..),

    -- * Coercion-erased scoping (unconditional on derivations / WfCtx)
    ScopedU (..),
    ScopedUs (..),
    WfEntryScopedU (..),
    WfCtxScopedU (..),
    TyScopedU (..),
    wfKindScopedU (..),
    kindTyScopedU (..),
    tyExprScopedU (..),
    tyTypeScopedU (..),
    tyScopedU (..),
    wfCtxScopedU (..),

    -- * Signature raw scoping (Lemma C.12 part 7)
    KindsImage (..),
    SlotsImage (..),
    ConsImage (..),
    FamilyRulesImage (..),
    DeclScoped (..),
    sigDeclScoped (..),
) where

import DHCore.Arith (LE (..), LTNat, ltZeroSucc)
import DHCore.Dep.Context (Is (..), Is2 (..), coEnds, conPartsKArgs, rcoEnds, sizeSubEnds, subMultEnds, typeOfD)
import DHCore.Dep.Erase (
    conArgsUOrd (..),
    eraseE (..),
    eraseEs (..),
    eraseInstCo,
    eraseInstRCo,
    eraseInstTm,
    eraseInstTy,
    eraseKind (..),
    eraseShiftTy,
    eraseSubstTy,
    eraseTy (..),
    eraseTys (..),
    erasedPackWitness,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..), shiftRTerm (..), shiftRTerms (..), substRTerm (..), substRTerms (..))
import DHCore.Dep.EraseThm.Step (Absurd, eraseTerm (..), eraseTerms (..))
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Indexed (ImageCo (..), ImageE (..))
import qualified DHCore.Dep.Indexed as I
import DHCore.Dep.LocalContext (LookedUpWf (..), WfCtx (..), WfEntry (..), lookupEntryWfWith)
import DHCore.Dep.Retained (FunView (..), RetFunView (..), mkRetFun (..), retFunView)
import DHCore.Dep.Sig (AlgDecl (..), Con (..), Decl (..), Eqn (..), LookupAlg (..), Slot (..), lookupVal, slotOrder (..))
import DHCore.Dep.Step (PackedWitness (..), witnessOfPack)
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (RCoPackPush),
    SizeOrdEv,
    SizeSubEv (..),
    SlotTag (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    applyTyArgs (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    shiftTy (..),
    tConApp (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (
    AltsOk (..),
    AltsROk (..),
    CoHas (..),
    Entry (..),
    HasKind (..),
    HasType (..),
    KArgs (..),
    KFields (..),
    LitBranches (..),
    Lookup (..),
    LookupEntry (..),
    RuntimeType (..),
    Sig,
    SizeSubHas (..),
    SlotsOk (..),
    SubMultHas (..),
    WfCon (..),
    WfCons (..),
    WfDecls (..),
    WfFamilyRules (..),
    WfKind (..),
    WfKinds (..),
    WfNew (..),
    WfSig,
    WfSlots (..),
    lenCtx (..),
    paramCtx (..),
    relCtx (..),
 )
import DHCore.Dep.Untyped (U (..), shiftU (..), shiftUs (..), substShiftU, substU (..), substUs (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Fin.Dependent (Fin)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Pre-11c raw coercion leaves and erased scoping]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In the current kernel (before Slice 11c adds kinding premises to every
coercion leaf and to 'KCast'), six coercion constructors omit scoping
premises on part of their syntax: 'CRefl', 'RCRefl', 'RCoArgsPhant',
'CPro', 'CCall', and 'CStep'. Consequently, raw 'I.ImageCo' and 'I.ImageE'
scoping cannot hold unconditionally on raw 'CoHas' or 'HasType'
derivations: 'unscopedCo' and 'unscopedExpr' below witness an empty-context
derivation containing an unbound @TVar Zero@ inside 'CoRefl'.

All erased scoping properties and signature raw scoping hold
unconditionally right now:

  * 'eraseTermScoped' proves that the runtime erasure @eraseTerm e@ of any
    well-typed expression has every free variable strictly below @lenCtx g@
    (with no 'WfSig' or 'WfCtx' premise).
  * 'wfKindScopedU', 'kindTyScopedU', and 'tyExprScopedU' prove that the
    coercion erasures of every well-formed kind, well-kinded type, and
    well-typed expression have all free variables strictly below @lenCtx g@
    (with no 'WfSig' or 'WfCtx' premise).
  * 'tyTypeScopedU' and 'wfCtxScopedU' prove that under 'WfCtx sig g', the
    coercion erasure of the output type @a@ of any @HasType sig g e a@ and
    of every entry of @g@ is scoped below @lenCtx g@.
  * 'sigDeclScoped' extracts exact raw 'I.ImageK' and 'I.ImageTy' scoping
    for every declaration of a well-formed signature (Lemma C.12 part 7).
-}

-- | Empty-context nominal coercion carrying an unbound @TVar Zero@ inside 'CoRefl'.
unscopedCo :: Co
unscopedCo = CoDom (CoRefl (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TVar Zero)))

-- | Empty-context well-typed expression carrying 'unscopedCo'.
unscopedExpr :: Expr
unscopedExpr = ECast (EMatch Matchable) unscopedCo

-- | 'unscopedCo' is derivable in the empty context before Slice 11c.
unscopedCoTyped :: CoHas [] [] unscopedCo TMatchability TMatchability
unscopedCoTyped = CDom OrdinaryFun OrdinaryFun CRefl

-- | 'unscopedExpr' has type 'TMatchability' in the empty context before Slice 11c.
unscopedExprTyped :: HasType [] [] unscopedExpr TMatchability
unscopedExprTyped = TyCast TyMatch unscopedCoTyped KMatchability

scopedECast ::
    foreach (e :: I.Expr (I.Bounds d n)) ->
    I.forgetE e :~: ECast e0 co0 ->
    I.ImageCo (I.Bounds d n) co0
scopedECast (I.ECast _ c) Refl = ImageCo (Is c) Refl
scopedECast (I.EVar _) eq = case eq of {}
scopedECast (I.EMatch _) eq = case eq of {}
scopedECast I.EMultOne eq = case eq of {}
scopedECast I.EMultMany eq = case eq of {}
scopedECast (I.EMultMul _ _) eq = case eq of {}
scopedECast (I.ELam _ _ _ _) eq = case eq of {}
scopedECast (I.ELamR _ _ _ _ _) eq = case eq of {}
scopedECast (I.EApp _ _) eq = case eq of {}
scopedECast (I.ETLam _ _ _) eq = case eq of {}
scopedECast (I.ETApp _ _) eq = case eq of {}
scopedECast (I.ECoLam _ _ _) eq = case eq of {}
scopedECast (I.ECoLamR _ _ _) eq = case eq of {}
scopedECast (I.EPack _ _ _) eq = case eq of {}
scopedECast (I.EUnpack _ _ _ _ _) eq = case eq of {}
scopedECast (I.EObservedCase _ _ _ _ _) eq = case eq of {}
scopedECast (I.EObservedField _ _ _) eq = case eq of {}
scopedECast (I.EPrivateField _ _ _) eq = case eq of {}
scopedECast (I.EUnpackNested _ _ _ _) eq = case eq of {}
scopedECast (I.EUnpackCase _ _ _ _) eq = case eq of {}
scopedECast (I.EUnpackPack _ _ _ _ _) eq = case eq of {}
scopedECast (I.ECoApp _ _) eq = case eq of {}
scopedECast (I.ECoAppR _ _) eq = case eq of {}
scopedECast (I.ECastR _ _) eq = case eq of {}
scopedECast (I.ESubMult _ _) eq = case eq of {}
scopedECast (I.ECon _ _ _ _ _ _ _) eq = case eq of {}
scopedECast (I.ECaseLit _ _ _ _ _) eq = case eq of {}
scopedECast (I.ECase _ _ _ _) eq = case eq of {}
scopedECast (I.ECaseMatch _ _ _ _) eq = case eq of {}
scopedECast (I.ECaseR _ _ _ _ _ _) eq = case eq of {}
scopedECast (I.ELet _ _ _ _) eq = case eq of {}
scopedECast (I.EFix _ _) eq = case eq of {}
scopedECast (I.ELit _) eq = case eq of {}
scopedECast (I.ETy _) eq = case eq of {}
scopedECast (I.EAbsurd _ _) eq = case eq of {}
scopedECast I.ESize0 eq = case eq of {}
scopedECast (I.ESizeUp _) eq = case eq of {}
scopedECast (I.ESizeMax _ _) eq = case eq of {}
scopedECast (I.ESizeFin _) eq = case eq of {}
scopedECast I.ESizeInfty eq = case eq of {}
scopedECast (I.ESizeOrdLam _ _) eq = case eq of {}
scopedECast (I.ESizeSubLam _ _ _) eq = case eq of {}
scopedECast (I.ESizeOrdApp _ _) eq = case eq of {}
scopedECast (I.ESizeSubApp _ _) eq = case eq of {}
scopedECast (I.EDelay _ _ _ _) eq = case eq of {}
scopedECast (I.EForce _ _ _) eq = case eq of {}
scopedECast (I.ECoerceSize _ _) eq = case eq of {}

scopedCoDom ::
    foreach (c :: I.Co (I.Bounds d n)) ->
    I.forgetCo c :~: CoDom c0 ->
    I.ImageCo (I.Bounds d n) c0
scopedCoDom (I.CoDom c) Refl = ImageCo (Is c) Refl
scopedCoDom (I.CoVar _) eq = case eq of {}
scopedCoDom (I.CoRefl _) eq = case eq of {}
scopedCoDom (I.CoSym _) eq = case eq of {}
scopedCoDom (I.CoTrans _ _) eq = case eq of {}
scopedCoDom (I.CoCon _ _) eq = case eq of {}
scopedCoDom (I.CoFamily _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoFamilyCong _ _) eq = case eq of {}
scopedCoDom (I.CoApp _ _) eq = case eq of {}
scopedCoDom (I.CoCApp _ _ _) eq = case eq of {}
scopedCoDom (I.CoAppL _) eq = case eq of {}
scopedCoDom (I.CoAppR _) eq = case eq of {}
scopedCoDom (I.CoPro _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoStep _ _) eq = case eq of {}
scopedCoDom (I.CoNth _ _) eq = case eq of {}
scopedCoDom (I.CoCall _ _) eq = case eq of {}
scopedCoDom (I.CoCase _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoCaseR _ _ _ _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoFieldR _ _ _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoCoArrL _) eq = case eq of {}
scopedCoDom (I.CoCoArrR _) eq = case eq of {}
scopedCoDom (I.CoKindDom _) eq = case eq of {}
scopedCoDom (I.CoMultMul _ _) eq = case eq of {}
scopedCoDom (I.CoSelMult _) eq = case eq of {}
scopedCoDom (I.CoSelMultR _) eq = case eq of {}
scopedCoDom (I.CoArr _ _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoAllD _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoAll _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoExists _ _) eq = case eq of {}
scopedCoDom (I.CoPi _ _ _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoPiD _ _ _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoCoArr _ _ _) eq = case eq of {}
scopedCoDom (I.CoPiDom _) eq = case eq of {}
scopedCoDom (I.CoCod _) eq = case eq of {}
scopedCoDom (I.CoInst _ _) eq = case eq of {}
scopedCoDom (I.CoInstR _ _) eq = case eq of {}
scopedCoDom (I.CoCoInst _ _ _) eq = case eq of {}
scopedCoDom (I.CoGRefl _ _) eq = case eq of {}
scopedCoDom (I.CoGReflFun _ _) eq = case eq of {}
scopedCoDom (I.CoLam _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoLamR _ _ _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoTLam _ _ _) eq = case eq of {}
scopedCoDom (I.CoCoLam _ _ _) eq = case eq of {}
scopedCoDom (I.CoFix _ _) eq = case eq of {}
scopedCoDom (I.CoLet _ _ _ _) eq = case eq of {}
scopedCoDom (I.CoAbsurd _ _ _) eq = case eq of {}
scopedCoDom (I.CoSizeUp _) eq = case eq of {}
scopedCoDom (I.CoSizeUpDom _) eq = case eq of {}
scopedCoDom (I.CoSizeMax _ _) eq = case eq of {}
scopedCoDom (I.CoSizeFin _) eq = case eq of {}
scopedCoDom (I.CoSizeFinDom _) eq = case eq of {}
scopedCoDom (I.CoSizeLt _ _ _) eq = case eq of {}
scopedCoDom (I.CoSizeLe _ _ _) eq = case eq of {}
scopedCoDom (I.CoSizeOrdL _) eq = case eq of {}
scopedCoDom (I.CoSizeOrdR _) eq = case eq of {}
scopedCoDom (I.CoSizeSub _ _) eq = case eq of {}
scopedCoDom (I.CoSizeSubL _) eq = case eq of {}
scopedCoDom (I.CoSizeSubR _) eq = case eq of {}
scopedCoDom (I.CoDelayed _ _ _) eq = case eq of {}
scopedCoDom (I.CoDelayedSize _) eq = case eq of {}
scopedCoDom (I.CoDelayedFn _) eq = case eq of {}
scopedCoDom (I.CoSizeArr _ _) eq = case eq of {}
scopedCoDom (I.CoSizeArrDom _) eq = case eq of {}
scopedCoDom (I.CoSizeArrCod _) eq = case eq of {}

scopedCoRefl ::
    foreach (c :: I.Co (I.Bounds d n)) ->
    I.forgetCo c :~: CoRefl t0 ->
    I.ImageTy (I.Bounds d n) t0
scopedCoRefl (I.CoRefl t) Refl = I.ImageTy (Is t) Refl
scopedCoRefl (I.CoVar _) eq = case eq of {}
scopedCoRefl (I.CoSym _) eq = case eq of {}
scopedCoRefl (I.CoTrans _ _) eq = case eq of {}
scopedCoRefl (I.CoCon _ _) eq = case eq of {}
scopedCoRefl (I.CoFamily _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoFamilyCong _ _) eq = case eq of {}
scopedCoRefl (I.CoApp _ _) eq = case eq of {}
scopedCoRefl (I.CoCApp _ _ _) eq = case eq of {}
scopedCoRefl (I.CoAppL _) eq = case eq of {}
scopedCoRefl (I.CoAppR _) eq = case eq of {}
scopedCoRefl (I.CoPro _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoStep _ _) eq = case eq of {}
scopedCoRefl (I.CoNth _ _) eq = case eq of {}
scopedCoRefl (I.CoCall _ _) eq = case eq of {}
scopedCoRefl (I.CoCase _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoCaseR _ _ _ _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoFieldR _ _ _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoCoArrL _) eq = case eq of {}
scopedCoRefl (I.CoCoArrR _) eq = case eq of {}
scopedCoRefl (I.CoKindDom _) eq = case eq of {}
scopedCoRefl (I.CoMultMul _ _) eq = case eq of {}
scopedCoRefl (I.CoSelMult _) eq = case eq of {}
scopedCoRefl (I.CoSelMultR _) eq = case eq of {}
scopedCoRefl (I.CoArr _ _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoAllD _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoAll _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoExists _ _) eq = case eq of {}
scopedCoRefl (I.CoPi _ _ _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoPiD _ _ _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoCoArr _ _ _) eq = case eq of {}
scopedCoRefl (I.CoPiDom _) eq = case eq of {}
scopedCoRefl (I.CoDom _) eq = case eq of {}
scopedCoRefl (I.CoCod _) eq = case eq of {}
scopedCoRefl (I.CoInst _ _) eq = case eq of {}
scopedCoRefl (I.CoInstR _ _) eq = case eq of {}
scopedCoRefl (I.CoCoInst _ _ _) eq = case eq of {}
scopedCoRefl (I.CoGRefl _ _) eq = case eq of {}
scopedCoRefl (I.CoGReflFun _ _) eq = case eq of {}
scopedCoRefl (I.CoLam _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoLamR _ _ _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoTLam _ _ _) eq = case eq of {}
scopedCoRefl (I.CoCoLam _ _ _) eq = case eq of {}
scopedCoRefl (I.CoFix _ _) eq = case eq of {}
scopedCoRefl (I.CoLet _ _ _ _) eq = case eq of {}
scopedCoRefl (I.CoAbsurd _ _ _) eq = case eq of {}
scopedCoRefl (I.CoSizeUp _) eq = case eq of {}
scopedCoRefl (I.CoSizeUpDom _) eq = case eq of {}
scopedCoRefl (I.CoSizeMax _ _) eq = case eq of {}
scopedCoRefl (I.CoSizeFin _) eq = case eq of {}
scopedCoRefl (I.CoSizeFinDom _) eq = case eq of {}
scopedCoRefl (I.CoSizeLt _ _ _) eq = case eq of {}
scopedCoRefl (I.CoSizeLe _ _ _) eq = case eq of {}
scopedCoRefl (I.CoSizeOrdL _) eq = case eq of {}
scopedCoRefl (I.CoSizeOrdR _) eq = case eq of {}
scopedCoRefl (I.CoSizeSub _ _) eq = case eq of {}
scopedCoRefl (I.CoSizeSubL _) eq = case eq of {}
scopedCoRefl (I.CoSizeSubR _) eq = case eq of {}
scopedCoRefl (I.CoDelayed _ _ _) eq = case eq of {}
scopedCoRefl (I.CoDelayedSize _) eq = case eq of {}
scopedCoRefl (I.CoDelayedFn _) eq = case eq of {}
scopedCoRefl (I.CoSizeArr _ _) eq = case eq of {}
scopedCoRefl (I.CoSizeArrDom _) eq = case eq of {}
scopedCoRefl (I.CoSizeArrCod _) eq = case eq of {}

scopedTArrCod ::
    foreach (t :: I.Ty (I.Bounds d n)) ->
    I.forgetTy t :~: TArr tm m mp a b ->
    I.ImageTy (I.Bounds d n) b
scopedTArrCod (I.TArr _ _ _ _ b) Refl = I.ImageTy (Is b) Refl
scopedTArrCod (I.TVar _) eq = case eq of {}
scopedTArrCod I.TMatchability eq = case eq of {}
scopedTArrCod I.TMultiplicity eq = case eq of {}
scopedTArrCod I.TMultOne eq = case eq of {}
scopedTArrCod I.TMultMany eq = case eq of {}
scopedTArrCod (I.TMultMul _ _) eq = case eq of {}
scopedTArrCod (I.THidden _) eq = case eq of {}
scopedTArrCod (I.TAll _ _ _ _) eq = case eq of {}
scopedTArrCod (I.TExists _ _ _) eq = case eq of {}
scopedTArrCod (I.TPi _ _ _ _ _) eq = case eq of {}
scopedTArrCod (I.TCoArr _ _ _) eq = case eq of {}
scopedTArrCod (I.TCoArrR _ _ _) eq = case eq of {}
scopedTArrCod (I.TCon _) eq = case eq of {}
scopedTArrCod (I.TFam _ _) eq = case eq of {}
scopedTArrCod (I.TPrim _) eq = case eq of {}
scopedTArrCod (I.TApp _ _) eq = case eq of {}
scopedTArrCod (I.TCast _ _) eq = case eq of {}
scopedTArrCod (I.TCApp _ _) eq = case eq of {}
scopedTArrCod (I.TPro _ _ _ _) eq = case eq of {}
scopedTArrCod (I.TTm _) eq = case eq of {}
scopedTArrCod I.TSize eq = case eq of {}
scopedTArrCod I.TExtSize eq = case eq of {}
scopedTArrCod I.TSize0 eq = case eq of {}
scopedTArrCod (I.TSizeUp _) eq = case eq of {}
scopedTArrCod (I.TSizeMax _ _) eq = case eq of {}
scopedTArrCod (I.TSizeFin _) eq = case eq of {}
scopedTArrCod I.TSizeInfty eq = case eq of {}
scopedTArrCod (I.TSizeLt _ _ _) eq = case eq of {}
scopedTArrCod (I.TSizeLe _ _ _) eq = case eq of {}
scopedTArrCod (I.TSizeSub _ _) eq = case eq of {}
scopedTArrCod (I.TDelayed _ _ _) eq = case eq of {}
scopedTArrCod (I.TSizeArr _ _) eq = case eq of {}

finZeroAbsurd :: Fin Zero -> Absurd
finZeroAbsurd i = case i of {}

scopedTVarZero ::
    foreach (t :: I.Ty (I.Bounds d Zero)) ->
    I.forgetTy t :~: TVar x ->
    Absurd
scopedTVarZero (I.TVar i) Refl = finZeroAbsurd i
scopedTVarZero I.TMatchability eq = case eq of {}
scopedTVarZero I.TMultiplicity eq = case eq of {}
scopedTVarZero I.TMultOne eq = case eq of {}
scopedTVarZero I.TMultMany eq = case eq of {}
scopedTVarZero (I.TMultMul _ _) eq = case eq of {}
scopedTVarZero (I.THidden _) eq = case eq of {}
scopedTVarZero (I.TArr _ _ _ _ _) eq = case eq of {}
scopedTVarZero (I.TAll _ _ _ _) eq = case eq of {}
scopedTVarZero (I.TExists _ _ _) eq = case eq of {}
scopedTVarZero (I.TPi _ _ _ _ _) eq = case eq of {}
scopedTVarZero (I.TCoArr _ _ _) eq = case eq of {}
scopedTVarZero (I.TCoArrR _ _ _) eq = case eq of {}
scopedTVarZero (I.TCon _) eq = case eq of {}
scopedTVarZero (I.TFam _ _) eq = case eq of {}
scopedTVarZero (I.TPrim _) eq = case eq of {}
scopedTVarZero (I.TApp _ _) eq = case eq of {}
scopedTVarZero (I.TCast _ _) eq = case eq of {}
scopedTVarZero (I.TCApp _ _) eq = case eq of {}
scopedTVarZero (I.TPro _ _ _ _) eq = case eq of {}
scopedTVarZero (I.TTm _) eq = case eq of {}
scopedTVarZero I.TSize eq = case eq of {}
scopedTVarZero I.TExtSize eq = case eq of {}
scopedTVarZero I.TSize0 eq = case eq of {}
scopedTVarZero (I.TSizeUp _) eq = case eq of {}
scopedTVarZero (I.TSizeMax _ _) eq = case eq of {}
scopedTVarZero (I.TSizeFin _) eq = case eq of {}
scopedTVarZero I.TSizeInfty eq = case eq of {}
scopedTVarZero (I.TSizeLt _ _ _) eq = case eq of {}
scopedTVarZero (I.TSizeLe _ _ _) eq = case eq of {}
scopedTVarZero (I.TSizeSub _ _) eq = case eq of {}
scopedTVarZero (I.TDelayed _ _ _) eq = case eq of {}
scopedTVarZero (I.TSizeArr _ _) eq = case eq of {}

-- | 'unscopedCo' has no closed raw scoped elaboration.
unscopedCoNotImage :: I.ImageCo (I.Bounds Zero Zero) unscopedCo -> Absurd
unscopedCoNotImage (ImageCo (Is c) eq) = case scopedCoDom c eq of
    ImageCo (Is c1) eq1 -> case scopedCoRefl c1 eq1 of
        I.ImageTy (Is t) eq2 -> case scopedTArrCod t eq2 of
            I.ImageTy (Is t2) eq3 -> scopedTVarZero t2 eq3

-- | 'unscopedExpr' has no closed raw scoped elaboration.
unscopedExprNotImage :: I.ImageE (I.Bounds Zero Zero) unscopedExpr -> Absurd
unscopedExprNotImage (ImageE (Is e) eq) = unscopedCoNotImage (scopedECast e eq)

-- | Every free variable of an 'RTerm' is strictly below @n@.
type ScopedRTerm :: Nat -> RTerm -> Type
data ScopedRTerm n r where
    SRVar :: LTNat x n -> ScopedRTerm n (RVar x)
    SRLam :: ScopedRTerm (Succ n) b -> ScopedRTerm n (RLam b)
    SRApp :: ScopedRTerm n f -> ScopedRTerm n a -> ScopedRTerm n (RApp f a)
    SRBox :: ScopedRTerm (Succ n) b -> ScopedRTerm n (RBox b)
    SRUnbox :: ScopedRTerm n e -> ScopedRTerm n (RUnbox e)
    SRCoLam :: ScopedRTerm (Succ n) b -> ScopedRTerm n (RCoLam b)
    SRCoApp :: ScopedRTerm n e -> ScopedRTerm n (RCoApp e)
    SRCon :: ScopedRTerms n es -> ScopedRTerm n (RCon d i ord es)
    SRCase :: ScopedRTerm n e -> ScopedRTerms n alts -> ScopedRTerm n (RCase e alts)
    SRCaseR :: ScopedRTerm n e -> ScopedRTerms n alts -> ScopedRTerm n (RCaseR e alts)
    SRCaseLit :: ScopedRTerm n e -> ScopedRTerms (Succ n) arms -> ScopedRTerm (Succ n) def -> ScopedRTerm n (RCaseLit e keys arms def)
    SRLet :: ScopedRTerm n a -> ScopedRTerm (Succ n) b -> ScopedRTerm n (RLet a b)
    SRFix :: ScopedRTerm (Succ n) e -> ScopedRTerm n (RFix e)
    SRLit :: ScopedRTerm n (RLit l)
    SRAbsurd :: ScopedRTerm n RAbsurd

-- | Every 'RTerm' of a list has all free variables strictly below @n@.
type ScopedRTerms :: Nat -> List RTerm -> Type
data ScopedRTerms n rs where
    SRsNil :: ScopedRTerms n []
    SRsCons :: ScopedRTerm n r -> ScopedRTerms n rs -> ScopedRTerms n (r : rs)

-- | A valid context lookup index is strictly less than the context length.
lookupEntryLtLen :: LookupEntry g x en -> LTNat x (lenCtx g)
lookupEntryLtLen EHere = ltZeroSucc
lookupEntryLtLen (EThere l) = LESucc (lookupEntryLtLen l)

-- | @lenCtx (relCtx g) :~: lenCtx g@.
lenRelCtx :: foreach (g :: List Entry) -> lenCtx (relCtx g) :~: lenCtx g
lenRelCtx [] = Refl
lenRelCtx (_ : g) = case lenRelCtx g of
    Refl -> Refl

-- | Weakening of 'LTNat' across a shift.
shiftVarBound :: foreach (c :: Nat) (x :: Nat) -> LTNat x n -> LTNat (shiftVar c x) (Succ n)
shiftVarBound Zero _ lt = LESucc lt
shiftVarBound (Succ _) Zero _ = ltZeroSucc
shiftVarBound (Succ c) (Succ x) (LESucc lt) = LESucc (shiftVarBound c x lt)

-- | Shifting preserves 'ScopedRTerm' into @Succ n@.
scopedRTermShift :: foreach (c :: Nat) (r :: RTerm) -> ScopedRTerm n r -> ScopedRTerm (Succ n) (shiftRTerm c r)
scopedRTermShift c (RVar x) (SRVar lt) = SRVar (shiftVarBound c x lt)
scopedRTermShift c (RLam b) (SRLam sb) = SRLam (scopedRTermShift (Succ c) b sb)
scopedRTermShift c (RApp f a) (SRApp sf sa) = SRApp (scopedRTermShift c f sf) (scopedRTermShift c a sa)
scopedRTermShift c (RBox b) (SRBox sb) = SRBox (scopedRTermShift (Succ c) b sb)
scopedRTermShift c (RUnbox e) (SRUnbox se) = SRUnbox (scopedRTermShift c e se)
scopedRTermShift c (RCoLam b) (SRCoLam sb) = SRCoLam (scopedRTermShift (Succ c) b sb)
scopedRTermShift c (RCoApp e) (SRCoApp se) = SRCoApp (scopedRTermShift c e se)
scopedRTermShift c (RCon _ _ _ es) (SRCon ses) = SRCon (scopedRTermsShift c es ses)
scopedRTermShift c (RCase e alts) (SRCase se sal) = SRCase (scopedRTermShift c e se) (scopedRTermsShift c alts sal)
scopedRTermShift c (RCaseR e alts) (SRCaseR se sal) = SRCaseR (scopedRTermShift c e se) (scopedRTermsShift c alts sal)
scopedRTermShift c (RCaseLit e _ arms def) (SRCaseLit se sa sd) =
    SRCaseLit (scopedRTermShift c e se) (scopedRTermsShift (Succ c) arms sa) (scopedRTermShift (Succ c) def sd)
scopedRTermShift c (RLet a b) (SRLet sa sb) = SRLet (scopedRTermShift c a sa) (scopedRTermShift (Succ c) b sb)
scopedRTermShift c (RFix e) (SRFix se) = SRFix (scopedRTermShift (Succ c) e se)
scopedRTermShift _ (RLit _) SRLit = SRLit
scopedRTermShift _ RAbsurd SRAbsurd = SRAbsurd

-- | Shifting preserves 'ScopedRTerms' into @Succ n@.
scopedRTermsShift :: foreach (c :: Nat) (rs :: List RTerm) -> ScopedRTerms n rs -> ScopedRTerms (Succ n) (shiftRTerms c rs)
scopedRTermsShift _ [] SRsNil = SRsNil
scopedRTermsShift c (r : rs) (SRsCons sr srs) = SRsCons (scopedRTermShift c r sr) (scopedRTermsShift c rs srs)

-- | Thickening preserves strict bounds when @c <= n@ and @x < Succ n@.
thickBound :: foreach (c :: Nat) (n :: Nat) (x :: Nat) -> LE c n -> LTNat x (Succ n) -> thick c x :~: Just y -> LTNat y n
thickBound Zero _ Zero _ _ eq = case eq of {}
thickBound Zero _ (Succ _) _ (LESucc lt) Refl = lt
thickBound (Succ _) Zero _ le _ _ = case le of {}
thickBound (Succ _) (Succ _) Zero _ _ Refl = ltZeroSucc
thickBound (Succ c) (Succ n) (Succ x) (LESucc le) (LESucc lt) eq =
    case thick c x of
        Nothing -> case eq of {}
        Just _ -> case eq of
            Refl -> LESucc (thickBound c n x le lt Refl)

-- | Variable case of 'scopedRTermSubst'.
scopedRVarSubst ::
    foreach (c :: Nat) (n :: Nat) (x :: Nat) (s :: RTerm) ->
    LE c n ->
    ScopedRTerm n s ->
    LTNat x (Succ n) ->
    ScopedRTerm n (substRTerm c s (RVar x))
scopedRVarSubst c n x _ le ss lt = case thick c x of
    Nothing -> ss
    Just _ -> SRVar (thickBound c n x le lt Refl)

-- | Substitution at @c <= n@ lowers 'ScopedRTerm' from @Succ n@ to @n@.
scopedRTermSubst ::
    foreach (c :: Nat) (n :: Nat) (s :: RTerm) (r :: RTerm) ->
    LE c n ->
    ScopedRTerm n s ->
    ScopedRTerm (Succ n) r ->
    ScopedRTerm n (substRTerm c s r)
scopedRTermSubst c n s (RVar x) le ss (SRVar lt) = scopedRVarSubst c n x s le ss lt
scopedRTermSubst c n s (RLam b) le ss (SRLam sb) =
    SRLam (scopedRTermSubst (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (scopedRTermShift Zero s ss) sb)
scopedRTermSubst c n s (RApp f a) le ss (SRApp sf sa) =
    SRApp (scopedRTermSubst c n s f le ss sf) (scopedRTermSubst c n s a le ss sa)
scopedRTermSubst c n s (RBox b) le ss (SRBox sb) =
    SRBox (scopedRTermSubst (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (scopedRTermShift Zero s ss) sb)
scopedRTermSubst c n s (RUnbox e) le ss (SRUnbox se) = SRUnbox (scopedRTermSubst c n s e le ss se)
scopedRTermSubst c n s (RCoLam b) le ss (SRCoLam sb) =
    SRCoLam (scopedRTermSubst (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (scopedRTermShift Zero s ss) sb)
scopedRTermSubst c n s (RCoApp e) le ss (SRCoApp se) = SRCoApp (scopedRTermSubst c n s e le ss se)
scopedRTermSubst c n s (RCon _ _ _ es) le ss (SRCon ses) = SRCon (scopedRTermsSubst c n s es le ss ses)
scopedRTermSubst c n s (RCase e alts) le ss (SRCase se sal) =
    SRCase (scopedRTermSubst c n s e le ss se) (scopedRTermsSubst c n s alts le ss sal)
scopedRTermSubst c n s (RCaseR e alts) le ss (SRCaseR se sal) =
    SRCaseR (scopedRTermSubst c n s e le ss se) (scopedRTermsSubst c n s alts le ss sal)
scopedRTermSubst c n s (RCaseLit e _ arms def) le ss (SRCaseLit se sa sd) =
    SRCaseLit
        (scopedRTermSubst c n s e le ss se)
        (scopedRTermsSubst (Succ c) (Succ n) (shiftRTerm Zero s) arms (LESucc le) (scopedRTermShift Zero s ss) sa)
        (scopedRTermSubst (Succ c) (Succ n) (shiftRTerm Zero s) def (LESucc le) (scopedRTermShift Zero s ss) sd)
scopedRTermSubst c n s (RLet a b) le ss (SRLet sa sb) =
    SRLet
        (scopedRTermSubst c n s a le ss sa)
        (scopedRTermSubst (Succ c) (Succ n) (shiftRTerm Zero s) b (LESucc le) (scopedRTermShift Zero s ss) sb)
scopedRTermSubst c n s (RFix e) le ss (SRFix se) =
    SRFix (scopedRTermSubst (Succ c) (Succ n) (shiftRTerm Zero s) e (LESucc le) (scopedRTermShift Zero s ss) se)
scopedRTermSubst _ _ _ (RLit _) _ _ SRLit = SRLit
scopedRTermSubst _ _ _ RAbsurd _ _ SRAbsurd = SRAbsurd

-- | Substitution at @c <= n@ lowers 'ScopedRTerms' from @Succ n@ to @n@.
scopedRTermsSubst ::
    foreach (c :: Nat) (n :: Nat) (s :: RTerm) (rs :: List RTerm) ->
    LE c n ->
    ScopedRTerm n s ->
    ScopedRTerms (Succ n) rs ->
    ScopedRTerms n (substRTerms c s rs)
scopedRTermsSubst _ _ _ [] _ _ SRsNil = SRsNil
scopedRTermsSubst c n s (r : rs) le ss (SRsCons sr srs) =
    SRsCons (scopedRTermSubst c n s r le ss sr) (scopedRTermsSubst c n s rs le ss srs)

-- | Lemma C.12 (runtime erasure): every well-typed expression erases to a well-scoped 'RTerm'.
eraseTermScoped ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e a ->
    ScopedRTerm (lenCtx g) (eraseTerm e)
eraseTermScoped _ _ (EVar _) (TyVar l) = SRVar (lookupEntryLtLen l)
eraseTermScoped _ _ (EVar _) (TyVarR l) = SRVar (lookupEntryLtLen l)
eraseTermScoped _ _ (EVar _) (TyVarTR l) = SRVar (lookupEntryLtLen l)
eraseTermScoped _ _ (EMatch _) TyMatch = SRCon SRsNil
eraseTermScoped _ _ EMultOne TyMultOne = SRCon SRsNil
eraseTermScoped _ _ EMultMany TyMultMany = SRCon SRsNil
eraseTermScoped sig g (EMultMul p q) (TyMultMul dp dq) =
    SRCon (SRsCons (eraseTermScoped sig g p dp) (SRsCons (eraseTermScoped sig g q dq) SRsNil))
eraseTermScoped _ _ (ELit _) TyLit = SRLit
eraseTermScoped sig g (ELam _ _ a body) (TyLam _ _ db _) = SRLam (eraseTermScoped sig (ETerm a : g) body db)
eraseTermScoped sig g (ELamR _ _ _ a body) (TyLamR _ _ _ db) = SRLam (eraseTermScoped sig (ERet a : g) body db)
eraseTermScoped sig g (EApp f e) (TyApp df de) = SRApp (eraseTermScoped sig g f df) (eraseTermScoped sig g e de)
eraseTermScoped sig g (EApp f e) (TyAppR df de) = SRApp (eraseTermScoped sig g f df) (eraseTermScoped sig g e de)
eraseTermScoped sig g (ETLam _ k body) (TyTLam _ _ db) = SRBox (eraseTermScoped sig (EType k : g) body db)
eraseTermScoped sig g (ETApp e _) (TyTApp de _) = SRUnbox (eraseTermScoped sig g e de)
eraseTermScoped sig g (ECoLam t1 t2 body) (TyCoLam _ _ _ db) = SRCoLam (eraseTermScoped sig (ECoer t1 t2 : g) body db)
eraseTermScoped sig g (ECoLamR t1 t2 body) (TyCoLamR _ _ _ db) = SRCoLam (eraseTermScoped sig (ECoerR t1 t2 : g) body db)
eraseTermScoped sig g (EPack _ _ e) (TyPack _ _ de) = eraseTermScoped sig g e de
eraseTermScoped sig g (EUnpack _ (TExists _ k b) p _ body) (TyUnpack _ _ _ dp db) =
    SRLet
        (eraseTermScoped sig g p dp)
        (scopedRTermSubst (Succ Zero) (Succ (lenCtx g)) RAbsurd (eraseTerm body) (LESucc LEZero) SRAbsurd (eraseTermScoped sig (ETerm b : EType k : g) body db))
eraseTermScoped sig g (EPrivateField _ _ cur) (TyPrivateField _ _ _ dq _) = eraseTermScoped sig g cur dq
eraseTermScoped sig g (EObservedCase (TExists _ k b) orig cur _ arms) (TyObservedCase _ _ _ dp dq _ _ _ _ da) =
    SRCase
        (eraseTermScoped sig g cur dq)
        ( scopedRTermsSubst
            Zero
            (lenCtx g)
            (eraseTerm orig)
            (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))
            LEZero
            (eraseTermScoped sig g orig dp)
            (scopedRTermsSubst (Succ Zero) (Succ (lenCtx g)) RAbsurd (eraseTerms arms) (LESucc LEZero) SRAbsurd (altsEraseScoped sig (ETerm b : EType k : g) arms da))
        )
eraseTermScoped sig g (EObservedField _ cur _) (TyObservedField _ dq _ _) = eraseTermScoped sig g cur dq
eraseTermScoped sig g (EUnpackNested (TExists _ k1 (TExists _ k2 _)) p _ arms) (TyUnpackNested _ _ _ dp _ _ _ da) =
    SRCase
        (eraseTermScoped sig g p dp)
        ( scopedRTermsSubst
            Zero
            (lenCtx g)
            RAbsurd
            (substRTerms (Succ Zero) RAbsurd (eraseTerms arms))
            LEZero
            SRAbsurd
            (scopedRTermsSubst (Succ Zero) (Succ (lenCtx g)) RAbsurd (eraseTerms arms) (LESucc LEZero) SRAbsurd (altsEraseScoped sig (EType k2 : EType k1 : g) arms da))
        )
eraseTermScoped sig g (EUnpackCase (TExists _ k _) p _ arms) (TyUnpackCase _ _ _ dp _ _ _ da) =
    SRCase
        (eraseTermScoped sig g p dp)
        (scopedRTermsSubst Zero (lenCtx g) RAbsurd (eraseTerms arms) LEZero SRAbsurd (altsEraseScoped sig (EType k : g) arms da))
eraseTermScoped sig g (EUnpackPack _ (TExists _ k b) _ payload body) (TyUnpackPack _ _ (TyPack _ _ de) db) =
    SRLet
        (eraseTermScoped sig g payload de)
        (scopedRTermSubst (Succ Zero) (Succ (lenCtx g)) RAbsurd (eraseTerm body) (LESucc LEZero) SRAbsurd (eraseTermScoped sig (ETerm b : EType k : g) body db))
eraseTermScoped sig g (ECoApp f _) (TyCoApp df _) = SRCoApp (eraseTermScoped sig g f df)
eraseTermScoped sig g (ECoAppR f _) (TyCoAppR df _) = SRCoApp (eraseTermScoped sig g f df)
eraseTermScoped sig g (ECast e _) (TyCastPrim de _) = eraseTermScoped sig g e de
eraseTermScoped sig g (ECast e _) (TyCast de _ _) = eraseTermScoped sig g e de
eraseTermScoped sig g (ECastR e _) (TyCastRPrim de _) = eraseTermScoped sig g e de
eraseTermScoped sig g (ECastR e _) (TyCastR de _ _) = eraseTermScoped sig g e de
eraseTermScoped sig g (ESubMult e _) (TySubMult de _) = eraseTermScoped sig g e de
eraseTermScoped sig g (ECon _ _ _ _ _ _ es) (TyCon _ _ _ ok) = SRCon (slotsEraseScoped sig g es ok)
eraseTermScoped sig g (ECaseMatch e _ m u) (TyCaseMatch de _ dm du) =
    SRCase (eraseTermScoped sig g e de) (SRsCons (eraseTermScoped sig g m dm) (SRsCons (eraseTermScoped sig g u du) SRsNil))
eraseTermScoped sig g (ECaseLit e _ _ arms def) (TyCaseLit de _ _ ds df) = case typeOfD sig g e de of
    Is (TPrim p) ->
        SRCaseLit
            (eraseTermScoped sig g e de)
            (litBranchesEraseScoped sig (ETerm (TPrim p) : g) arms ds)
            (eraseTermScoped sig (ETerm (TPrim p) : g) def df)
eraseTermScoped sig g (ECase _ e _ alts) (TyCase _ de _ _ _ ok) = SRCase (eraseTermScoped sig g e de) (altsEraseScoped sig g alts ok)
eraseTermScoped sig g (ECaseR _ _ e _ _ alts) (TyCaseR _ de _ _ _ _ _ ok) = SRCaseR (eraseTermScoped sig g e de) (altsREraseScoped sig g alts ok)
eraseTermScoped sig g (ELet _ a e b) (TyLet _ _ de db _ _) = SRLet (eraseTermScoped sig g e de) (eraseTermScoped sig (ETerm a : g) b db)
eraseTermScoped sig g (EFix a e) (TyFix _ de) = SRFix (eraseTermScoped sig (ETerm a : g) e de)
eraseTermScoped _ _ (EAbsurd _ _) (TyAbsurd _ _ _) = SRAbsurd
eraseTermScoped _ _ ESize0 TySize0 = SRCon SRsNil
eraseTermScoped sig g (ESizeUp i) (TySizeUp di) = SRCon (SRsCons (eraseTermScoped sig g i di) SRsNil)
eraseTermScoped sig g (ESizeMax i j) (TySizeMax di dj) = SRCon (SRsCons (eraseTermScoped sig g i di) (SRsCons (eraseTermScoped sig g j dj) SRsNil))
eraseTermScoped sig g (ESizeFin i) (TySizeFin di) = SRCon (SRsCons (eraseTermScoped sig g i di) SRsNil)
eraseTermScoped _ _ ESizeInfty TySizeInfty = SRCon SRsNil
eraseTermScoped sig g (ESizeOrdLam p e) (TySizeOrdLam _ _ _ _ de) = SRCoLam (eraseTermScoped sig (ESizeOrd p : g) e de)
eraseTermScoped sig g (ESizeSubLam a b e) (TySizeSubLam _ _ _ _ de) = SRCoLam (eraseTermScoped sig (ESizeSub a b : g) e de)
eraseTermScoped sig g (ESizeOrdApp f _) (TySizeOrdApp df _) = SRCoApp (eraseTermScoped sig g f df)
eraseTermScoped sig g (ESizeSubApp f _) (TySizeSubApp df _) = SRCoApp (eraseTermScoped sig g f df)
eraseTermScoped sig g (EDelay _ _ _ body) (TyDelay _ _ db) = SRBox (scopedRTermShift Zero (eraseTerm body) (eraseTermScoped sig g body db))
eraseTermScoped sig g (EForce _ _ d) (TyForce dd _ _) = SRCoApp (SRUnbox (SRUnbox (eraseTermScoped sig g d dd)))
eraseTermScoped sig g (ECoerceSize e _) (TyCoerceSize de _) = eraseTermScoped sig g e de
eraseTermScoped _ _ (ETy _) d = case d of {}

-- | Runtime-erased scoping on ordinary case alternatives.
altsEraseScoped ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsOk sig g q alts cs ts r ->
    ScopedRTerms (lenCtx g) (eraseTerms alts)
altsEraseScoped _ _ [] AltsNil = SRsNil
altsEraseScoped sig g (alt : alts) (AltsCons _ d ds) = SRsCons (eraseTermScoped sig g alt d) (altsEraseScoped sig g alts ds)

-- | Runtime-erased scoping on retained case alternatives.
altsREraseScoped ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsROk sig g q alts cs ts i d j r ->
    ScopedRTerms (lenCtx g) (eraseTerms alts)
altsREraseScoped _ _ [] AltsRNil = SRsNil
altsREraseScoped sig g (alt : alts) (AltsRCons _ _ d ds) = SRsCons (eraseTermScoped sig g alt d) (altsREraseScoped sig g alts ds)

-- | Runtime-erased scoping on constructor field expressions.
slotsEraseScoped ::
    foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    ScopedRTerms (lenCtx g) (eraseTerms es)
slotsEraseScoped _ _ [] SlotsNil = SRsNil
slotsEraseScoped sig g es (SlotsEx _ rest) = slotsEraseScoped sig g es rest
slotsEraseScoped sig g es (SlotsEq _ rest) = slotsEraseScoped sig g es rest
slotsEraseScoped sig g es (SlotsEqR _ rest) = slotsEraseScoped sig g es rest
slotsEraseScoped sig g es (SlotsSizeOrd _ rest) = slotsEraseScoped sig g es rest
slotsEraseScoped sig g (e : es) (SlotsPrim de rest) = SRsCons (eraseTermScoped sig g e de) (slotsEraseScoped sig g es rest)
slotsEraseScoped sig g (e : es) (SlotsField de rest) = SRsCons (eraseTermScoped sig g e de) (slotsEraseScoped sig g es rest)

-- | Runtime-erased scoping on literal case branches.
litBranchesEraseScoped ::
    foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) ->
    LitBranches sig g ks es t ->
    ScopedRTerms (lenCtx g) (eraseTerms es)
litBranchesEraseScoped _ _ [] LBNil = SRsNil
litBranchesEraseScoped sig g (e : es) (LBCons de ds) = SRsCons (eraseTermScoped sig g e de) (litBranchesEraseScoped sig g es ds)

-- | Runtime-erased scoping on a list of typed literal branches.
eraseTermsScoped ::
    foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) ->
    LitBranches sig g ks es t ->
    ScopedRTerms (lenCtx g) (eraseTerms es)
eraseTermsScoped = litBranchesEraseScoped

-- | Every free variable of an erased term 'U' is strictly below @n@.
type ScopedU :: Nat -> U -> Type
data ScopedU n u where
    SUVar :: LTNat x n -> ScopedU n (UVar x)
    SULit :: ScopedU n (ULit l)
    SUVis :: ScopedU n (UVisibility v)
    SULam :: ScopedU (Succ n) b -> ScopedU n (ULam b)
    SUApp :: ScopedU n f -> ScopedU n a -> ScopedU n (UApp f a)
    SUPack :: ScopedU n w -> ScopedU n x -> ScopedU n (UPack w x)
    SUOpen :: ScopedU n p -> ScopedU (Succ (Succ n)) b -> ScopedU n (UOpen p b)
    SUCon :: ScopedUs n as -> ScopedU n (UCon d i as)
    SUNode :: ScopedUs n as -> ScopedU n (UNode tag d as)
    SUTyApp :: ScopedU n f -> ScopedU n a -> ScopedU n (UTyApp f a)
    SUBind :: ScopedU (Succ n) b -> ScopedU n (UBind b)
    SUNom :: ScopedU n u -> ScopedU n (UNom u)
    SUCase :: ScopedU n s -> ScopedUs n alts -> ScopedU n (UCase s alts)
    SUCaseLit :: ScopedU n e -> ScopedUs (Succ n) arms -> ScopedU (Succ n) def -> ScopedU n (UCaseLit e keys arms def)
    SUCaseR :: ScopedU n s -> ScopedUs n alts -> ScopedU n (UCaseR s alts)
    SUFam :: ScopedUs n args -> ScopedU n (UFam f args)
    SUFix :: ScopedU (Succ n) b -> ScopedU n (UFix b)

-- | Every 'U' in a list is scoped below @n@.
type ScopedUs :: Nat -> List U -> Type
data ScopedUs n us where
    SUsNil :: ScopedUs n []
    SUsCons :: ScopedU n u -> ScopedUs n us -> ScopedUs n (u : us)

-- | The erased coercion marker is closed (scoped in every bound @n@).
scopedUBullet :: ScopedU n (eraseTy unitBody)
scopedUBullet =
    SUNode
        ( SUsCons
            (SUNom (SUCon SUsNil))
            ( SUsCons
                (SUNode SUsNil)
                ( SUsCons
                    (SUBind (SUNode (SUsCons SUVis (SUsCons (SUNom (SUCon SUsNil)) (SUsCons (SUNom (SUNode SUsNil)) (SUsCons (SUVar ltZeroSucc) (SUsCons (SUBind (SUVar (LESucc ltZeroSucc))) SUsNil)))))))
                    SUsNil
                )
            )
        )

-- | Shifting preserves 'ScopedU' into @Succ n@.
scopedUShift :: foreach (c :: Nat) (u :: U) -> ScopedU n u -> ScopedU (Succ n) (shiftU c u)
scopedUShift c (UVar x) (SUVar lt) = SUVar (shiftVarBound c x lt)
scopedUShift _ (ULit _) SULit = SULit
scopedUShift _ (UVisibility _) SUVis = SUVis
scopedUShift c (ULam b) (SULam sb) = SULam (scopedUShift (Succ c) b sb)
scopedUShift c (UApp f a) (SUApp sf sa) = SUApp (scopedUShift c f sf) (scopedUShift c a sa)
scopedUShift c (UPack w x) (SUPack sw sx) = SUPack (scopedUShift c w sw) (scopedUShift c x sx)
scopedUShift c (UOpen p b) (SUOpen sp sb) = SUOpen (scopedUShift c p sp) (scopedUShift (Succ (Succ c)) b sb)
scopedUShift c (UCon _ _ as) (SUCon sas) = SUCon (scopedUsShift c as sas)
scopedUShift c (UNode _ _ as) (SUNode sas) = SUNode (scopedUsShift c as sas)
scopedUShift c (UTyApp f a) (SUTyApp sf sa) = SUTyApp (scopedUShift c f sf) (scopedUShift c a sa)
scopedUShift c (UBind b) (SUBind sb) = SUBind (scopedUShift (Succ c) b sb)
scopedUShift c (UNom u) (SUNom su) = SUNom (scopedUShift c u su)
scopedUShift c (UCase s alts) (SUCase ss sal) = SUCase (scopedUShift c s ss) (scopedUsShift c alts sal)
scopedUShift c (UCaseLit e _ arms def) (SUCaseLit se sa sd) =
    SUCaseLit (scopedUShift c e se) (scopedUsShift (Succ c) arms sa) (scopedUShift (Succ c) def sd)
scopedUShift c (UCaseR s alts) (SUCaseR ss sal) = SUCaseR (scopedUShift c s ss) (scopedUsShift c alts sal)
scopedUShift c (UFam _ args) (SUFam sargs) = SUFam (scopedUsShift c args sargs)
scopedUShift c (UFix b) (SUFix sb) = SUFix (scopedUShift (Succ c) b sb)

-- | Shifting preserves 'ScopedUs' into @Succ n@.
scopedUsShift :: foreach (c :: Nat) (us :: List U) -> ScopedUs n us -> ScopedUs (Succ n) (shiftUs c us)
scopedUsShift _ [] SUsNil = SUsNil
scopedUsShift c (u : us) (SUsCons su sus) = SUsCons (scopedUShift c u su) (scopedUsShift c us sus)

-- | Variable case of 'scopedUSubst'.
scopedUVarSubst ::
    foreach (c :: Nat) (n :: Nat) (x :: Nat) (s :: U) ->
    LE c n ->
    ScopedU n s ->
    LTNat x (Succ n) ->
    ScopedU n (substU c s (UVar x))
scopedUVarSubst c n x _ le ss lt = case thick c x of
    Nothing -> ss
    Just _ -> SUVar (thickBound c n x le lt Refl)

-- | Substitution at @c <= n@ lowers 'ScopedU' from @Succ n@ to @n@.
scopedUSubst ::
    foreach (c :: Nat) (n :: Nat) (s :: U) (u :: U) ->
    LE c n ->
    ScopedU n s ->
    ScopedU (Succ n) u ->
    ScopedU n (substU c s u)
scopedUSubst c n s (UVar x) le ss (SUVar lt) = scopedUVarSubst c n x s le ss lt
scopedUSubst _ _ _ (ULit _) _ _ SULit = SULit
scopedUSubst _ _ _ (UVisibility _) _ _ SUVis = SUVis
scopedUSubst c n s (ULam b) le ss (SULam sb) =
    SULam (scopedUSubst (Succ c) (Succ n) (shiftU Zero s) b (LESucc le) (scopedUShift Zero s ss) sb)
scopedUSubst c n s (UApp f a) le ss (SUApp sf sa) =
    SUApp (scopedUSubst c n s f le ss sf) (scopedUSubst c n s a le ss sa)
scopedUSubst c n s (UPack w x) le ss (SUPack sw sx) =
    SUPack (scopedUSubst c n s w le ss sw) (scopedUSubst c n s x le ss sx)
scopedUSubst c n s (UOpen p b) le ss (SUOpen sp sb) =
    SUOpen
        (scopedUSubst c n s p le ss sp)
        (scopedUSubst (Succ (Succ c)) (Succ (Succ n)) (shiftU Zero (shiftU Zero s)) b (LESucc (LESucc le)) (scopedUShift Zero (shiftU Zero s) (scopedUShift Zero s ss)) sb)
scopedUSubst c n s (UCon _ _ as) le ss (SUCon sas) = SUCon (scopedUsSubst c n s as le ss sas)
scopedUSubst c n s (UNode _ _ as) le ss (SUNode sas) = SUNode (scopedUsSubst c n s as le ss sas)
scopedUSubst c n s (UTyApp f a) le ss (SUTyApp sf sa) =
    SUTyApp (scopedUSubst c n s f le ss sf) (scopedUSubst c n s a le ss sa)
scopedUSubst c n s (UBind b) le ss (SUBind sb) =
    SUBind (scopedUSubst (Succ c) (Succ n) (shiftU Zero s) b (LESucc le) (scopedUShift Zero s ss) sb)
scopedUSubst c n s (UNom u) le ss (SUNom su) = SUNom (scopedUSubst c n s u le ss su)
scopedUSubst c n s (UCase scr alts) le ss (SUCase sscr sal) =
    SUCase (scopedUSubst c n s scr le ss sscr) (scopedUsSubst c n s alts le ss sal)
scopedUSubst c n s (UCaseLit e _ arms def) le ss (SUCaseLit se sa sd) =
    SUCaseLit
        (scopedUSubst c n s e le ss se)
        (scopedUsSubst (Succ c) (Succ n) (shiftU Zero s) arms (LESucc le) (scopedUShift Zero s ss) sa)
        (scopedUSubst (Succ c) (Succ n) (shiftU Zero s) def (LESucc le) (scopedUShift Zero s ss) sd)
scopedUSubst c n s (UCaseR scr alts) le ss (SUCaseR sscr sal) =
    SUCaseR (scopedUSubst c n s scr le ss sscr) (scopedUsSubst c n s alts le ss sal)
scopedUSubst c n s (UFam _ args) le ss (SUFam sargs) = SUFam (scopedUsSubst c n s args le ss sargs)
scopedUSubst c n s (UFix b) le ss (SUFix sb) =
    SUFix (scopedUSubst (Succ c) (Succ n) (shiftU Zero s) b (LESucc le) (scopedUShift Zero s ss) sb)

-- | Substitution at @c <= n@ lowers 'ScopedUs' from @Succ n@ to @n@.
scopedUsSubst ::
    foreach (c :: Nat) (n :: Nat) (s :: U) (us :: List U) ->
    LE c n ->
    ScopedU n s ->
    ScopedUs (Succ n) us ->
    ScopedUs n (substUs c s us)
scopedUsSubst _ _ _ [] _ _ SUsNil = SUsNil
scopedUsSubst c n s (u : us) le ss (SUsCons su sus) =
    SUsCons (scopedUSubst c n s u le ss su) (scopedUsSubst c n s us le ss sus)

-- | Lower a shifted erased term from @Succ n@ back to @n@.
scopedUUnshiftZero :: foreach (n :: Nat) (u :: U) -> ScopedU (Succ n) (shiftU Zero u) -> ScopedU n u
scopedUUnshiftZero n u su = case substShiftU Zero (eraseTy unitBody) u of
    Refl -> scopedUSubst Zero n (eraseTy unitBody) (shiftU Zero u) LEZero scopedUBullet su

-- | Curried 'applyTyArgs' preserves 'ScopedU'.
scopedUApplyTyArgs ::
    foreach (f :: Ty) (ts :: List Ty) ->
    ScopedU n (eraseTy f) ->
    ScopedUs n (eraseTys ts) ->
    ScopedU n (eraseTy (applyTyArgs f ts))
scopedUApplyTyArgs _ [] sf SUsNil = sf
scopedUApplyTyArgs f (t : ts) sf (SUsCons st sts) =
    scopedUApplyTyArgs (TApp f t) ts (SUTyApp sf st) sts

-- | Coercion-erased scoping of one context entry against bound @n@.
type WfEntryScopedU :: Nat -> Entry -> Type
data WfEntryScopedU n en where
    SEType :: ScopedU n (eraseKind k) -> WfEntryScopedU n (EType k)
    SETerm :: ScopedU n (eraseTy a) -> WfEntryScopedU n (ETerm a)
    SERet :: ScopedU n (eraseTy a) -> WfEntryScopedU n (ERet a)
    SETypeR :: ScopedU n (eraseTy a) -> WfEntryScopedU n (ETypeR a)
    SECoer :: ScopedU n (eraseTy a) -> ScopedU n (eraseTy b) -> WfEntryScopedU n (ECoer a b)
    SECoerR :: ScopedU n (eraseTy a) -> ScopedU n (eraseTy b) -> WfEntryScopedU n (ECoerR a b)
    SESizeOrd :: ScopedU n (eraseTy p) -> WfEntryScopedU n (ESizeOrd p)
    SESizeSub :: ScopedU n (eraseTy a) -> ScopedU n (eraseTy b) -> WfEntryScopedU n (ESizeSub a b)

-- | Coercion-erased scoping of a whole context telescope (Lemma C.12 part 6).
type WfCtxScopedU :: List Entry -> Type
data WfCtxScopedU g where
    CtxScopedNil :: WfCtxScopedU []
    CtxScopedCons :: WfEntryScopedU (lenCtx g) en -> WfCtxScopedU g -> WfCtxScopedU (en : g)

-- | Coercion-erased scoping extracted from @HasType sig g e a@.
type TyScopedU :: List Entry -> Expr -> Ty -> Type
data TyScopedU g e a where
    TyScopedU :: ScopedU (lenCtx g) (eraseE e) -> ScopedU (lenCtx g) (eraseTy a) -> TyScopedU g e a

-- | Coercion-erased scoping of a runtime result sort.
runtimeScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    RuntimeType sig g t ->
    ScopedU (lenCtx g) (eraseTy t)
runtimeScopedU sig g t (LiftedResult hk) = kindTyScopedU sig g t hk
runtimeScopedU _ _ (TPrim _) PrimitiveResult = SUNode SUsNil

-- | Coercion-erased scoping of a 'WfEntry' in @g@.
wfEntryScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (en :: Entry) ->
    WfEntry sig g en ->
    WfEntryScopedU (lenCtx g) en
wfEntryScopedU sig g (EType k) (TypeEntry wk) = SEType (wfKindScopedU sig g k wk)
wfEntryScopedU sig g (ETerm a) (TermEntry r) = SETerm (runtimeScopedU sig g a r)
wfEntryScopedU sig g (ERet a) (RetEntry r) = SERet (runtimeScopedU sig g a r)
wfEntryScopedU sig g (ETypeR a) (RelevantEntry r) = SETypeR (runtimeScopedU sig g a r)
wfEntryScopedU sig g (ECoer a b) (NomEntry ka kb) = SECoer (kindTyScopedU sig g a ka) (kindTyScopedU sig g b kb)
wfEntryScopedU sig g (ECoerR a b) (RepEntry ka kb) = SECoerR (kindTyScopedU sig g a ka) (kindTyScopedU sig g b kb)
wfEntryScopedU _ _ (ECoerR (TPrim _) (TPrim _)) (RepPrimEntry _) = SECoerR (SUNode SUsNil) (SUNode SUsNil)
wfEntryScopedU sig g (ESizeOrd p) (SizeOrdEntry _ kp) = SESizeOrd (kindTyScopedU sig g p kp)
wfEntryScopedU sig g (ESizeSub a b) (SizeSubEntry ka kb) = SESizeSub (kindTyScopedU sig g a ka) (kindTyScopedU sig g b kb)

-- | Lemma C.12 part 6 (erased form): every entry of 'WfCtx' has scoped erased types/kinds.
wfCtxScopedU ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    WfCtxScopedU g
wfCtxScopedU _ [] EmptyCtx = CtxScopedNil
wfCtxScopedU sig (en : g) (ExtendCtx we wg) = CtxScopedCons (wfEntryScopedU sig g en we) (wfCtxScopedU sig g wg)

-- | Lemma C.12 (erased kind well-formedness): @eraseKind k@ is scoped in @lenCtx g@.
wfKindScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    WfKind sig g k ->
    ScopedU (lenCtx g) (eraseKind k)
wfKindScopedU _ _ KType WfKType = SUNode SUsNil
wfKindScopedU _ _ (KTy (TPrim _)) WfKPrimIndex = SUNode (SUsCons (SUNom (SUNode SUsNil)) SUsNil)
wfKindScopedU sig g (KTy a) (WfKTy ka) = SUNode (SUsCons (SUNom (kindTyScopedU sig g a ka)) SUsNil)
wfKindScopedU sig g (KFun m k1 k2) (WfKFun km wk1 wk2 _) =
    SUNode
        ( SUsCons
            (SUNom (kindTyScopedU sig g m km))
            (SUsCons (wfKindScopedU sig g k1 wk1) (SUsCons (SUBind (wfKindScopedU sig (EType k1 : g) k2 wk2)) SUsNil))
        )
wfKindScopedU sig g (KCoFun t1 t2 k) (WfKCoFun k1 k2 wk _) =
    SUNode
        ( SUsCons
            (SUNom (kindTyScopedU sig g t1 k1))
            (SUsCons (SUNom (kindTyScopedU sig g t2 k2)) (SUsCons (SUBind (wfKindScopedU sig (ECoer t1 t2 : g) k wk)) SUsNil))
        )

-- | Lemma C.12 part 1 (kinding subject, coercion-erased): @eraseTy t@ is scoped in @lenCtx g@.
kindTyScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t k ->
    ScopedU (lenCtx g) (eraseTy t)
kindTyScopedU _ _ (TVar _) (KVarT l) = SUVar (lookupEntryLtLen l)
kindTyScopedU _ _ (TVar _) (KVarTR l) = SUVar (lookupEntryLtLen l)
kindTyScopedU _ _ (TVar _) (KVarR l) = SUVar (lookupEntryLtLen l)
kindTyScopedU _ _ (TVar _) (KVarO l) = SUVar (lookupEntryLtLen l)
kindTyScopedU sig g (THidden p) (KHidden _ dp) = case lenRelCtx g of
    Refl -> SUOpen (tyExprScopedU sig (relCtx g) p dp) (SUVar (LESucc ltZeroSucc))
kindTyScopedU sig g (TFam _ args) (KFamily _ ka) = SUFam (kargsScopedU sig g args ka)
kindTyScopedU _ _ (TPrim _) KPrim = SUNode SUsNil
kindTyScopedU sig g (TArr _ m mp a (TPrim _)) (KArrPrim km kmp ka) =
    SUNode
        ( SUsCons
            SUVis
            ( SUsCons
                (SUNom (kindTyScopedU sig g m km))
                (SUsCons (SUNom (kindTyScopedU sig g mp kmp)) (SUsCons (kindTyScopedU sig g a ka) (SUsCons (SUBind (SUNode SUsNil)) SUsNil)))
            )
        )
kindTyScopedU _ _ TMatchability KMatchability = SUNode SUsNil
kindTyScopedU _ _ TMultiplicity KMultiplicity = SUNode SUsNil
kindTyScopedU _ _ TMultOne KMultOne = SUNode SUsNil
kindTyScopedU _ _ TMultMany KMultMany = SUNode SUsNil
kindTyScopedU sig g (TMultMul p q) (KMultMul kp kq) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g p kp)) (SUsCons (SUNom (kindTyScopedU sig g q kq)) SUsNil))
kindTyScopedU _ _ TSize KSize = SUNode SUsNil
kindTyScopedU _ _ TExtSize KExtSize = SUNode SUsNil
kindTyScopedU _ _ TSize0 KSize0 = SUNode SUsNil
kindTyScopedU sig g (TSizeUp i) (KSizeUp ki) = SUNode (SUsCons (SUNom (kindTyScopedU sig g i ki)) SUsNil)
kindTyScopedU sig g (TSizeMax i j) (KSizeMax ki kj) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g i ki)) (SUsCons (SUNom (kindTyScopedU sig g j kj)) SUsNil))
kindTyScopedU sig g (TSizeFin i) (KSizeFin ki) = SUNode (SUsCons (SUNom (kindTyScopedU sig g i ki)) SUsNil)
kindTyScopedU _ _ TSizeInfty KSizeInfty = SUNode SUsNil
kindTyScopedU sig g (TSizeLt _ i j) (KSizeLt ki kj) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g i ki)) (SUsCons (SUNom (kindTyScopedU sig g j kj)) SUsNil))
kindTyScopedU sig g (TSizeLe _ i j) (KSizeLe ki kj) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g i ki)) (SUsCons (SUNom (kindTyScopedU sig g j kj)) SUsNil))
kindTyScopedU sig g (TSizeSub a b) (KSizeSub ka kb) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g a ka)) (SUsCons (SUNom (kindTyScopedU sig g b kb)) SUsNil))
kindTyScopedU sig g (TDelayed _ i f) (KDelayed ki kf) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g i ki)) (SUsCons (SUNom (kindTyScopedU sig g f kf)) SUsNil))
kindTyScopedU sig g (TSizeArr p b) (KSizeArr kp kb) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g p kp)) (SUsCons (kindTyScopedU sig g b kb) SUsNil))
kindTyScopedU sig g (TArr _ m mp a b) (KArr km kmp ka kb) =
    SUNode
        ( SUsCons
            SUVis
            ( SUsCons
                (SUNom (kindTyScopedU sig g m km))
                ( SUsCons
                    (SUNom (kindTyScopedU sig g mp kmp))
                    (SUsCons (kindTyScopedU sig g a ka) (SUsCons (SUBind (scopedUShift Zero (eraseTy b) (kindTyScopedU sig g b kb))) SUsNil))
                )
            )
        )
kindTyScopedU sig g (TAll _ m k b) (KAll km wk kb) =
    SUNode
        ( SUsCons
            (SUNom (kindTyScopedU sig g m km))
            (SUsCons (wfKindScopedU sig g k wk) (SUsCons (SUBind (kindTyScopedU sig (EType k : g) b kb)) SUsNil))
        )
kindTyScopedU sig g (TExists _ k b) (KExists wk kb) =
    SUNode (SUsCons (wfKindScopedU sig g k wk) (SUsCons (SUBind (kindTyScopedU sig (EType k : g) b kb)) SUsNil))
kindTyScopedU sig g (TPi _ _ mp a b) (KPi _ kmp ka kb) =
    SUNode
        ( SUsCons
            SUVis
            ( SUsCons
                (SUNom (SUCon SUsNil))
                (SUsCons (SUNom (kindTyScopedU sig g mp kmp)) (SUsCons (kindTyScopedU sig g a ka) (SUsCons (SUBind (kindTyScopedU sig (ERet a : g) b kb)) SUsNil)))
            )
        )
kindTyScopedU sig g (TCoArr t1 t2 b) (KCoArr k1 k2 kb) =
    SUNode
        ( SUsCons
            (SUNom (kindTyScopedU sig g t1 k1))
            (SUsCons (SUNom (kindTyScopedU sig g t2 k2)) (SUsCons (SUBind (kindTyScopedU sig (ECoer t1 t2 : g) b kb)) SUsNil))
        )
kindTyScopedU sig g (TCoArrR t1 t2 b) (KCoArrR k1 k2 kb) =
    SUNode
        ( SUsCons
            (kindTyScopedU sig g t1 k1)
            (SUsCons (kindTyScopedU sig g t2 k2) (SUsCons (SUBind (kindTyScopedU sig (ECoerR t1 t2 : g) b kb)) SUsNil))
        )
kindTyScopedU _ _ (TCon _) (KCon _) = SUNode SUsNil
kindTyScopedU sig g (TApp f a) (KApp hf ha _) = SUTyApp (kindTyScopedU sig g f hf) (kindTyScopedU sig g a ha)
kindTyScopedU sig g (TCApp f _) (KCApp hf _ _) = SUTyApp (kindTyScopedU sig g f hf) scopedUBullet
kindTyScopedU sig g (TCast t _) (KCast _ ht _) = kindTyScopedU sig g t ht
kindTyScopedU sig g (TPro _ _ _ fs) (KPro _ _ _ _ kf) = SUCon (kfieldsScopedU sig g fs kf)
kindTyScopedU sig g (TTm e) (KTm de _) = case lenRelCtx g of
    Refl -> tyExprScopedU sig (relCtx g) e de

-- | Coercion-erased scoping on 'KArgs'.
kargsScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) ->
    KArgs sig g ts ks env ->
    ScopedUs (lenCtx g) (eraseTys ts)
kargsScopedU _ _ [] KArgsNil = SUsNil
kargsScopedU sig g (t : ts) (KArgsCons hk ka) = SUsCons (kindTyScopedU sig g t hk) (kargsScopedU sig g ts ka)

-- | Coercion-erased scoping on 'KFields'.
kfieldsScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (fs :: List Ty) ->
    KFields sig g fs fts env ->
    ScopedUs (lenCtx g) (eraseTys fs)
kfieldsScopedU _ _ [] KFieldsNil = SUsNil
kfieldsScopedU sig g (f : fs) (KFieldsCons hk kf) = SUsCons (kindTyScopedU sig g f hk) (kfieldsScopedU sig g fs kf)

-- | Coercion-erased scoping on constructor telescope arguments ('conArgsUOrd').
slotsScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    ScopedUs (lenCtx g) (conArgsUOrd (slotOrder slots) xs kos es)
slotsScopedU _ _ [] [] [] [] SlotsNil = SUsNil
slotsScopedU sig g (SEx k : slots) (x : xs) kos es (SlotsEx kx rest) = case k of
    KType -> SUsCons (kindTyScopedU sig g x kx) (slotsScopedU sig g slots xs kos es rest)
    KUnboxed _ -> SUsCons (kindTyScopedU sig g x kx) (slotsScopedU sig g slots xs kos es rest)
    KTy _ -> SUsCons (kindTyScopedU sig g x kx) (slotsScopedU sig g slots xs kos es rest)
    KFun _ _ _ -> SUsCons (kindTyScopedU sig g x kx) (slotsScopedU sig g slots xs kos es rest)
    KCoFun _ _ _ -> SUsCons (kindTyScopedU sig g x kx) (slotsScopedU sig g slots xs kos es rest)
slotsScopedU sig g (SEq _ : slots) xs (_ : kos) es (SlotsEq _ rest) =
    SUsCons scopedUBullet (slotsScopedU sig g slots xs kos es rest)
slotsScopedU sig g (SEqR _ : slots) xs (_ : kos) es (SlotsEqR _ rest) =
    SUsCons scopedUBullet (slotsScopedU sig g slots xs kos es rest)
slotsScopedU sig g (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es (SlotsSizeOrd _ rest) =
    SUsCons scopedUBullet (slotsScopedU sig g slots xs kos es rest)
slotsScopedU sig g (SPrimField _ : slots) xs kos (e : es) (SlotsPrim de rest) =
    SUsCons (SULam (scopedUShift Zero (eraseE e) (tyExprScopedU sig g e de))) (slotsScopedU sig g slots xs kos es rest)
slotsScopedU sig g (SField _ _ : slots) xs kos (e : es) (SlotsField de rest) =
    SUsCons (tyExprScopedU sig g e de) (slotsScopedU sig g slots xs kos es rest)

-- | Coercion-erased scoping on ordinary case alternatives.
altsExprScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsOk sig g q alts cs ts r ->
    ScopedUs (lenCtx g) (eraseEs alts)
altsExprScopedU _ _ [] AltsNil = SUsNil
altsExprScopedU sig g (alt : alts) (AltsCons _ d ds) = SUsCons (tyExprScopedU sig g alt d) (altsExprScopedU sig g alts ds)

-- | Coercion-erased scoping on retained case alternatives.
altsRExprScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsROk sig g q alts cs ts i d j r ->
    ScopedUs (lenCtx g) (eraseEs alts)
altsRExprScopedU _ _ [] AltsRNil = SUsNil
altsRExprScopedU sig g (alt : alts) (AltsRCons _ _ d ds) = SUsCons (tyExprScopedU sig g alt d) (altsRExprScopedU sig g alts ds)

-- | Coercion-erased scoping on literal case branches.
litBranchesExprScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) ->
    LitBranches sig g ks es t ->
    ScopedUs (lenCtx g) (eraseEs es)
litBranchesExprScopedU _ _ [] LBNil = SUsNil
litBranchesExprScopedU sig g (e : es) (LBCons de ds) = SUsCons (tyExprScopedU sig g e de) (litBranchesExprScopedU sig g es ds)

-- | Lemma C.12 part 1 (typing subject, coercion-erased): @eraseE e@ is scoped in @lenCtx g@.
tyExprScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e a ->
    ScopedU (lenCtx g) (eraseE e)
tyExprScopedU _ _ (EVar _) (TyVar l) = SUVar (lookupEntryLtLen l)
tyExprScopedU _ _ (EVar _) (TyVarR l) = SUVar (lookupEntryLtLen l)
tyExprScopedU _ _ (EVar _) (TyVarTR l) = SUVar (lookupEntryLtLen l)
tyExprScopedU _ _ (EMatch _) TyMatch = SUCon SUsNil
tyExprScopedU _ _ EMultOne TyMultOne = SUNode SUsNil
tyExprScopedU _ _ EMultMany TyMultMany = SUNode SUsNil
tyExprScopedU sig g (EMultMul p q) (TyMultMul dp dq) =
    SUNode (SUsCons (SUNom (tyExprScopedU sig g p dp)) (SUsCons (SUNom (tyExprScopedU sig g q dq)) SUsNil))
tyExprScopedU _ _ (ELit _) TyLit = SULit
tyExprScopedU sig g (ELam _ _ a body) (TyLam _ _ db _) = SULam (tyExprScopedU sig (ETerm a : g) body db)
tyExprScopedU sig g (ELamR _ _ _ a body) (TyLamR _ _ _ db) = SULam (tyExprScopedU sig (ERet a : g) body db)
tyExprScopedU sig g (EApp f e) (TyApp df de) = SUApp (tyExprScopedU sig g f df) (tyExprScopedU sig g e de)
tyExprScopedU sig g (EApp f e) (TyAppR df de) = SUApp (tyExprScopedU sig g f df) (tyExprScopedU sig g e de)
tyExprScopedU sig g (ETLam _ k body) (TyTLam _ _ db) = SULam (tyExprScopedU sig (EType k : g) body db)
tyExprScopedU sig g (ETApp e t) (TyTApp de kt) = SUApp (tyExprScopedU sig g e de) (kindTyScopedU sig g t kt)
tyExprScopedU sig g (ECoLam t1 t2 body) (TyCoLam _ _ _ db) = SULam (tyExprScopedU sig (ECoer t1 t2 : g) body db)
tyExprScopedU sig g (ECoLamR t1 t2 body) (TyCoLamR _ _ _ db) = SULam (tyExprScopedU sig (ECoerR t1 t2 : g) body db)
tyExprScopedU sig g (EPack _ w e) (TyPack _ kw de) = SUPack (kindTyScopedU sig g w kw) (tyExprScopedU sig g e de)
tyExprScopedU sig g (EUnpack _ (TExists _ k b) p _ body) (TyUnpack _ _ _ dp db) =
    let sp = tyExprScopedU sig g p dp
        sw = SUOpen sp (SUVar (LESucc ltZeroSucc))
        sb = tyExprScopedU sig (ETerm b : EType k : g) body db
     in SUApp
            (SULam (scopedUSubst (Succ Zero) (Succ (lenCtx g)) (shiftU Zero (UOpen (eraseE p) (UVar (Succ Zero)))) (eraseE body) (LESucc LEZero) (scopedUShift Zero (UOpen (eraseE p) (UVar (Succ Zero))) sw) sb))
            (SUOpen sp (SUVar ltZeroSucc))
tyExprScopedU sig g (EPrivateField _ _ cur) (TyPrivateField _ _ _ dq _) = SUOpen (tyExprScopedU sig g cur dq) (SUVar ltZeroSucc)
tyExprScopedU sig g (EObservedCase (TExists _ k b) orig cur _ arms) (TyObservedCase _ _ _ dp dq _ _ _ _ da) =
    let sp = tyExprScopedU sig g orig dp
        sq = tyExprScopedU sig g cur dq
        sarms = altsExprScopedU sig (ETerm b : EType k : g) arms da
        sw = SUOpen sq (SUVar (LESucc ltZeroSucc))
        sarms1 =
            scopedUsSubst
                (Succ Zero)
                (Succ (lenCtx g))
                (shiftU Zero (UOpen (eraseE cur) (UVar (Succ Zero))))
                (eraseEs arms)
                (LESucc LEZero)
                (scopedUShift Zero (UOpen (eraseE cur) (UVar (Succ Zero))) sw)
                sarms
     in SUCase
            (SUOpen sq (SUVar ltZeroSucc))
            (scopedUsSubst Zero (lenCtx g) (UOpen (eraseE orig) (UVar Zero)) (substUs (Succ Zero) (shiftU Zero (UOpen (eraseE cur) (UVar (Succ Zero)))) (eraseEs arms)) LEZero (SUOpen sp (SUVar ltZeroSucc)) sarms1)
tyExprScopedU sig g (EObservedField _ cur _) (TyObservedField _ dq _ _) = SUOpen (tyExprScopedU sig g cur dq) (SUVar ltZeroSucc)
tyExprScopedU sig g (EUnpackNested (TExists _ k1 (TExists _ k2 _)) p _ arms) (TyUnpackNested _ _ _ dp _ _ _ da) =
    let sarms = altsExprScopedU sig (EType k2 : EType k1 : g) arms da
     in SUOpen
            (tyExprScopedU sig g p dp)
            (SUOpen (SUVar ltZeroSucc) (SUCase (SUVar ltZeroSucc) (scopedUsShift Zero (shiftUs (Succ Zero) (eraseEs arms)) (scopedUsShift (Succ Zero) (eraseEs arms) sarms))))
tyExprScopedU sig g (EUnpackCase (TExists _ k _) p _ arms) (TyUnpackCase _ _ _ dp _ _ _ da) =
    SUOpen (tyExprScopedU sig g p dp) (SUCase (SUVar ltZeroSucc) (scopedUsShift Zero (eraseEs arms) (altsExprScopedU sig (EType k : g) arms da)))
tyExprScopedU sig g (EUnpackPack _ (TExists _ k b) w payload body) (TyUnpackPack _ _ (TyPack _ kw de) db) =
    SUApp
        (SULam (scopedUSubst (Succ Zero) (Succ (lenCtx g)) (shiftU Zero (eraseTy w)) (eraseE body) (LESucc LEZero) (scopedUShift Zero (eraseTy w) (kindTyScopedU sig g w kw)) (tyExprScopedU sig (ETerm b : EType k : g) body db)))
        (tyExprScopedU sig g payload de)
tyExprScopedU sig g (ECoApp f _) (TyCoApp df _) = SUApp (tyExprScopedU sig g f df) scopedUBullet
tyExprScopedU sig g (ECoAppR f _) (TyCoAppR df _) = SUApp (tyExprScopedU sig g f df) scopedUBullet
tyExprScopedU sig g (ECast e _) (TyCastPrim de _) = tyExprScopedU sig g e de
tyExprScopedU sig g (ECast e _) (TyCast de _ _) = tyExprScopedU sig g e de
tyExprScopedU sig g (ECastR e _) (TyCastRPrim de _) = tyExprScopedU sig g e de
tyExprScopedU sig g (ECastR e _) (TyCastR de _ _) = tyExprScopedU sig g e de
tyExprScopedU sig g (ESubMult e _) (TySubMult de _) = tyExprScopedU sig g e de
tyExprScopedU sig g (ECon _ _ _ _ xs kos es) (TyCon (LookupAlg ld alg) lc _ ok) = case alg of
    AlgInd -> case lookupVal sig ld of
        Is (MkDecl _ cs) -> case lookupVal cs lc of
            Is (MkCon slots) -> SUCon (slotsScopedU sig g slots xs kos es ok)
    AlgCo -> case lookupVal sig ld of
        Is (MkCoDecl _ cs) -> case lookupVal cs lc of
            Is (MkCon slots) -> SUCon (slotsScopedU sig g slots xs kos es ok)
tyExprScopedU sig g (ECaseMatch e _ m u) (TyCaseMatch de _ dm du) =
    SUCase (tyExprScopedU sig g e de) (SUsCons (tyExprScopedU sig g m dm) (SUsCons (tyExprScopedU sig g u du) SUsNil))
tyExprScopedU sig g (ECaseLit e _ _ arms def) (TyCaseLit de _ _ ds df) = case typeOfD sig g e de of
    Is (TPrim p) ->
        SUCaseLit
            (tyExprScopedU sig g e de)
            (litBranchesExprScopedU sig (ETerm (TPrim p) : g) arms ds)
            (tyExprScopedU sig (ETerm (TPrim p) : g) def df)
tyExprScopedU sig g (ECase _ e _ alts) (TyCase _ de _ _ _ ok) = SUCase (tyExprScopedU sig g e de) (altsExprScopedU sig g alts ok)
tyExprScopedU sig g (ECaseR _ _ e _ _ alts) (TyCaseR _ de _ _ _ _ _ ok) = SUCaseR (tyExprScopedU sig g e de) (altsRExprScopedU sig g alts ok)
tyExprScopedU sig g (ELet _ a e b) (TyLet _ _ de db _ _) = SUApp (SULam (tyExprScopedU sig (ETerm a : g) b db)) (tyExprScopedU sig g e de)
tyExprScopedU sig g (EFix a e) (TyFix _ de) = SUFix (tyExprScopedU sig (ETerm a : g) e de)
tyExprScopedU _ _ (EAbsurd _ _) (TyAbsurd _ _ _) = SUNode SUsNil
tyExprScopedU _ _ ESize0 TySize0 = SUNode SUsNil
tyExprScopedU sig g (ESizeUp i) (TySizeUp di) = SUNode (SUsCons (SUNom (tyExprScopedU sig g i di)) SUsNil)
tyExprScopedU sig g (ESizeMax i j) (TySizeMax di dj) =
    SUNode (SUsCons (SUNom (tyExprScopedU sig g i di)) (SUsCons (SUNom (tyExprScopedU sig g j dj)) SUsNil))
tyExprScopedU sig g (ESizeFin i) (TySizeFin di) = SUNode (SUsCons (SUNom (tyExprScopedU sig g i di)) SUsNil)
tyExprScopedU _ _ ESizeInfty TySizeInfty = SUNode SUsNil
tyExprScopedU sig g (ESizeOrdLam p e) (TySizeOrdLam _ _ _ _ de) = SULam (tyExprScopedU sig (ESizeOrd p : g) e de)
tyExprScopedU sig g (ESizeSubLam a b e) (TySizeSubLam _ _ _ _ de) = SULam (tyExprScopedU sig (ESizeSub a b : g) e de)
tyExprScopedU sig g (ESizeOrdApp f _) (TySizeOrdApp df _) = SUApp (tyExprScopedU sig g f df) scopedUBullet
tyExprScopedU sig g (ESizeSubApp f _) (TySizeSubApp df _) = SUApp (tyExprScopedU sig g f df) scopedUBullet
tyExprScopedU sig g (EDelay _ _ _ body) (TyDelay _ _ db) = tyExprScopedU sig g body db
tyExprScopedU sig g (EForce j _ d) (TyForce dd kj _) = SUApp (SUApp (tyExprScopedU sig g d dd) (kindTyScopedU sig g j kj)) scopedUBullet
tyExprScopedU sig g (ECoerceSize e _) (TyCoerceSize de _) = tyExprScopedU sig g e de
tyExprScopedU _ _ (ETy _) d = case d of {}

-- | Coercion-erased scoping of the target type of a directional sub-multiplicity coercion.
subMultTargetScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (sc :: SubMultCo) ->
    SubMultHas sig g sc t1 t2 ->
    ScopedU (lenCtx g) (eraseTy t1) ->
    ScopedU (lenCtx g) (eraseTy t2)
subMultTargetScopedU _ _ (SMCoRefl _) SMRefl st1 = st1
subMultTargetScopedU sig g (SMCoOne _ mf w a b) (SMOne kmf kw ka rb) _ =
    SUNode
        ( SUsCons
            SUVis
            ( SUsCons
                (SUNom (kindTyScopedU sig g mf kmf))
                ( SUsCons
                    (SUNom (kindTyScopedU sig g w kw))
                    (SUsCons (kindTyScopedU sig g a ka) (SUsCons (SUBind (scopedUShift Zero (eraseTy b) (runtimeScopedU sig g b rb))) SUsNil))
                )
            )
        )
subMultTargetScopedU sig g (SMCoArr _ mf mp sc1 sc2) (SMArr kmf kmp _ ka2 _ rb2 d1 d2) _ = case subMultEnds sig g sc1 d1 of
    Is2 a2 _ -> case subMultEnds sig g sc2 d2 of
        Is2 _ b2 ->
            SUNode
                ( SUsCons
                    SUVis
                    ( SUsCons
                        (SUNom (kindTyScopedU sig g mf kmf))
                        ( SUsCons
                            (SUNom (kindTyScopedU sig g mp kmp))
                            (SUsCons (kindTyScopedU sig g a2 ka2) (SUsCons (SUBind (scopedUShift Zero (eraseTy b2) (runtimeScopedU sig g b2 rb2))) SUsNil))
                        )
                    )
                )
subMultTargetScopedU sig g (SMCoAll _ mf k sc) (SMAll kmf wk _ kb2 d) _ = case subMultEnds sig (EType k : g) sc d of
    Is2 _ b2 ->
        SUNode
            ( SUsCons
                (SUNom (kindTyScopedU sig g mf kmf))
                (SUsCons (wfKindScopedU sig g k wk) (SUsCons (SUBind (kindTyScopedU sig (EType k : g) b2 kb2)) SUsNil))
            )
subMultTargetScopedU sig g (SMCoPi _ _ mp a sc) (SMPi _ _ kmp ka _ kb2 d) _ = case subMultEnds sig (ERet a : g) sc d of
    Is2 _ b2 ->
        SUNode
            ( SUsCons
                SUVis
                ( SUsCons
                    (SUNom (SUCon SUsNil))
                    ( SUsCons
                        (SUNom (kindTyScopedU sig g mp kmp))
                        (SUsCons (kindTyScopedU sig g a ka) (SUsCons (SUBind (kindTyScopedU sig (ERet a : g) b2 kb2)) SUsNil))
                    )
                )
            )
subMultTargetScopedU sig g (SMCoTrans c1 c2) (SMTrans d1 d2) st1 =
    subMultTargetScopedU sig g c2 d2 (subMultTargetScopedU sig g c1 d1 st1)

-- | Extract 'ScopedU' of the witness of an observed package.
witnessScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (terminal :: Expr) (schema :: Ty) ->
    PackedWitness sig g terminal schema w ->
    HasType sig g terminal schema ->
    ScopedU (lenCtx g) (eraseTy w)
witnessScopedU sig g (EPack _ w _) _ (BareWitness _) (TyPack _ kw _) = kindTyScopedU sig g w kw
witnessScopedU sig g (ECastR (EPack (TExists f k1 b1) w e) co) (TExists _ k2 _) (CastWitness _ _) (TyCastR (TyPack _ kw _) _ _) =
    case erasedPackWitness k2 w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co) of
        Refl -> kindTyScopedU sig g w kw

-- | Lemma C.12 part 1 (typing result, coercion-erased): @eraseTy a@ is scoped in @lenCtx g@ under 'WfCtx'.
tyTypeScopedU ::
    forall a.
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    ScopedU (lenCtx g) (eraseTy a)
tyTypeScopedU sig g (EVar _) wg (TyVar l) = case lookupEntryWfWith sig g wg l of
    LookedUpWf (Is (ETerm a)) (TermEntry r) -> runtimeScopedU sig g a r
tyTypeScopedU sig g (EVar _) wg (TyVarR l) = case lookupEntryWfWith sig g wg l of
    LookedUpWf (Is (ERet a)) (RetEntry r) -> runtimeScopedU sig g a r
tyTypeScopedU sig g (EVar _) wg (TyVarTR l) = case lookupEntryWfWith sig g wg l of
    LookedUpWf (Is (ETypeR a)) (RelevantEntry r) -> runtimeScopedU sig g a r
tyTypeScopedU _ _ (EMatch _) _ TyMatch = SUNode SUsNil
tyTypeScopedU _ _ EMultOne _ TyMultOne = SUNode SUsNil
tyTypeScopedU _ _ EMultMany _ TyMultMany = SUNode SUsNil
tyTypeScopedU _ _ (EMultMul _ _) _ (TyMultMul _ _) = SUNode SUsNil
tyTypeScopedU _ _ (ELit _) _ TyLit = SUNode SUsNil
tyTypeScopedU sig g (ELam _ mp a body) wg (TyLam kmp ka db _) =
    let smp = kindTyScopedU sig g mp kmp
        sa = kindTyScopedU sig g a ka
        sb = tyTypeScopedU sig (ETerm a : g) body (ExtendCtx (TermEntry (LiftedResult ka)) wg) db
     in case typeOfD sig (ETerm a : g) body db of
            Is b -> case eraseSubstTy Zero (RANom (CoRefl unitBody)) (ETy unitBody) b of
                Refl ->
                    let sl = scopedUSubst Zero (lenCtx g) (eraseTy unitBody) (eraseTy b) LEZero scopedUBullet sb
                     in SUNode (SUsCons SUVis (SUsCons (SUNom (SUCon SUsNil)) (SUsCons (SUNom smp) (SUsCons sa (SUsCons (SUBind (scopedUShift Zero (eraseTy (lowerTy b)) sl)) SUsNil)))))
tyTypeScopedU sig g (ELamR tm vis mp a body) _ (TyLamR kmp ka kb db) = case typeOfD sig (ERet a : g) body db of
    Is b -> case retFunView tm vis mp a b of
        KeptRetained ->
            SUNode (SUsCons SUVis (SUsCons (SUNom (SUCon SUsNil)) (SUsCons (SUNom (kindTyScopedU sig g mp kmp)) (SUsCons (kindTyScopedU sig g a ka) (SUsCons (SUBind (kindTyScopedU sig (ERet a : g) b kb)) SUsNil)))))
        RequiredUnused _ -> case eraseSubstTy Zero (RANom (CoRefl unitBody)) (ETy unitBody) b of
            Refl ->
                let sl = scopedUSubst Zero (lenCtx g) (eraseTy unitBody) (eraseTy b) LEZero scopedUBullet (kindTyScopedU sig (ERet a : g) b kb)
                 in SUNode (SUsCons SUVis (SUsCons (SUNom (SUCon SUsNil)) (SUsCons (SUNom (kindTyScopedU sig g mp kmp)) (SUsCons (kindTyScopedU sig g a ka) (SUsCons (SUBind (scopedUShift Zero (eraseTy (lowerTy b)) sl)) SUsNil)))))
tyTypeScopedU sig g (EApp f _) wg (TyApp df _) = case typeOfD sig g f df of
    Is (TArr _ _ _ _ b) -> case tyTypeScopedU sig g f wg df of
        SUNode (SUsCons _ (SUsCons _ (SUsCons _ (SUsCons _ (SUsCons (SUBind sb) SUsNil))))) -> scopedUUnshiftZero (lenCtx g) (eraseTy b) sb
tyTypeScopedU sig g (EApp f e) wg (TyAppR df de) = case typeOfD sig g f df of
    Is (TPi _ _ _ _ b) -> case tyTypeScopedU sig g f wg df of
        SUNode (SUsCons _ (SUsCons _ (SUsCons _ (SUsCons _ (SUsCons (SUBind sb) SUsNil))))) -> case eraseInstTm b e of
            Refl -> scopedUSubst Zero (lenCtx g) (eraseE e) (eraseTy b) LEZero (tyExprScopedU sig g e de) sb
tyTypeScopedU sig g (ETLam _ k body) _ (TyTLam wk kb db) = case typeOfD sig (EType k : g) body db of
    Is b -> SUNode (SUsCons (SUNom (SUCon SUsNil)) (SUsCons (wfKindScopedU sig g k wk) (SUsCons (SUBind (kindTyScopedU sig (EType k : g) b kb)) SUsNil)))
tyTypeScopedU sig g (ETApp e t) wg (TyTApp de kt) = case typeOfD sig g e de of
    Is (TAll _ _ _ b) -> case tyTypeScopedU sig g e wg de of
        SUNode (SUsCons _ (SUsCons _ (SUsCons (SUBind sb) SUsNil))) -> case eraseInstTy b t of
            Refl -> scopedUSubst Zero (lenCtx g) (eraseTy t) (eraseTy b) LEZero (kindTyScopedU sig g t kt) sb
tyTypeScopedU sig g (ECoLam t1 t2 body) _ (TyCoLam k1 k2 kb db) = case typeOfD sig (ECoer t1 t2 : g) body db of
    Is b ->
        SUNode
            ( SUsCons
                (SUNom (kindTyScopedU sig g t1 k1))
                (SUsCons (SUNom (kindTyScopedU sig g t2 k2)) (SUsCons (SUBind (kindTyScopedU sig (ECoer t1 t2 : g) b kb)) SUsNil))
            )
tyTypeScopedU sig g (ECoLamR t1 t2 body) _ (TyCoLamR k1 k2 kb db) = case typeOfD sig (ECoerR t1 t2 : g) body db of
    Is b ->
        SUNode
            ( SUsCons
                (kindTyScopedU sig g t1 k1)
                (SUsCons (kindTyScopedU sig g t2 k2) (SUsCons (SUBind (kindTyScopedU sig (ECoerR t1 t2 : g) b kb)) SUsNil))
            )
tyTypeScopedU sig g (EPack schema _ _) _ (TyPack ks _ _) = kindTyScopedU sig g schema ks
tyTypeScopedU sig g (EUnpack _ (TExists _ k b) _ r body) wg (TyUnpack _ _ (KExists wk kb) _ db) =
    let srr = tyTypeScopedU sig (ETerm b : EType k : g) body (ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)) db
     in case eraseShiftTy Zero (shiftTy Zero r) of
            Refl -> case eraseShiftTy Zero r of
                Refl -> scopedUUnshiftZero (lenCtx g) (eraseTy r) (scopedUUnshiftZero (Succ (lenCtx g)) (shiftU Zero (eraseTy r)) srr)
tyTypeScopedU sig g (EPrivateField (TExists _ k b) orig _) _ (TyPrivateField _ (KExists _ kb) dp _ _) =
    case eraseInstTy b (THidden orig) of
        Refl ->
            scopedUSubst
                Zero
                (lenCtx g)
                (UOpen (eraseE orig) (UVar (Succ Zero)))
                (eraseTy b)
                LEZero
                (SUOpen (tyExprScopedU sig g orig dp) (SUVar (LESucc ltZeroSucc)))
                (kindTyScopedU sig (EType k : g) b kb)
tyTypeScopedU sig g (EObservedCase _ _ _ r _) _ (TyObservedCase _ _ _ _ _ _ _ _ kr _) = runtimeScopedU sig g r kr
tyTypeScopedU sig g (EObservedField schema@(TExists _ _ b) _ terminal) wg (TyObservedField obs _ dz _) =
    case tyTypeScopedU sig g terminal wg dz of
        SUNode (SUsCons _ (SUsCons (SUBind sb) SUsNil)) -> case witnessOfPack terminal schema obs of
            Is w -> case eraseInstTy b w of
                Refl -> scopedUSubst Zero (lenCtx g) (eraseTy w) (eraseTy b) LEZero (witnessScopedU sig g terminal schema obs dz) sb
tyTypeScopedU sig g (EUnpackNested _ _ r _) _ (TyUnpackNested _ _ _ _ _ _ kr _) = runtimeScopedU sig g r kr
tyTypeScopedU sig g (EUnpackCase _ _ r _) _ (TyUnpackCase _ _ _ _ _ _ kr _) = runtimeScopedU sig g r kr
tyTypeScopedU sig g (EUnpackPack _ (TExists _ k b) _ _ body) wg (TyUnpackPack _ (Is r) (TyPack (KExists wk kb) _ _) db) =
    let srr = tyTypeScopedU sig (ETerm b : EType k : g) body (ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)) db
     in case eraseShiftTy Zero (shiftTy Zero r) of
            Refl -> case eraseShiftTy Zero r of
                Refl -> scopedUUnshiftZero (lenCtx g) (eraseTy r) (scopedUUnshiftZero (Succ (lenCtx g)) (shiftU Zero (eraseTy r)) srr)
tyTypeScopedU sig g (ECoApp f co) wg (TyCoApp df _) = case typeOfD sig g f df of
    Is (TCoArr _ _ b) -> case tyTypeScopedU sig g f wg df of
        SUNode (SUsCons _ (SUsCons _ (SUsCons (SUBind sb) SUsNil))) -> case eraseInstCo b co of
            Refl -> scopedUSubst Zero (lenCtx g) (eraseTy unitBody) (eraseTy b) LEZero scopedUBullet sb
tyTypeScopedU sig g (ECoAppR f co) wg (TyCoAppR df _) = case typeOfD sig g f df of
    Is (TCoArrR _ _ b) -> case tyTypeScopedU sig g f wg df of
        SUNode (SUsCons _ (SUsCons _ (SUsCons (SUBind sb) SUsNil))) -> case eraseInstRCo b co of
            Refl -> scopedUSubst Zero (lenCtx g) (eraseTy unitBody) (eraseTy b) LEZero scopedUBullet sb
tyTypeScopedU _ _ (ECast _ _) _ (TyCastPrim _ _) = SUNode SUsNil
tyTypeScopedU sig g (ECast _ co) _ (TyCast _ dco kt) = case coEnds sig g co dco of
    Is2 _ t2 -> kindTyScopedU sig g t2 kt
tyTypeScopedU _ _ (ECastR _ _) _ (TyCastRPrim _ _) = SUNode SUsNil
tyTypeScopedU sig g (ECastR _ rco) _ (TyCastR _ drco kt) = case rcoEnds sig g rco drco of
    Is2 _ t2 -> kindTyScopedU sig g t2 kt
tyTypeScopedU sig g (ESubMult e sc) wg (TySubMult de dsc) =
    subMultTargetScopedU sig g sc dsc (tyTypeScopedU sig g e wg de)
tyTypeScopedU sig g (ECon d _ ts _ _ _ _) _ (TyCon _ _ ka _) = scopedUApplyTyArgs (TCon d) ts (SUNode SUsNil) (kargsScopedU sig g ts ka)
tyTypeScopedU sig g (ECaseMatch _ r _ _) _ (TyCaseMatch _ kr _ _) = runtimeScopedU sig g r kr
tyTypeScopedU sig g (ECaseLit _ r _ _ _) _ (TyCaseLit _ kr _ _ _) = runtimeScopedU sig g r kr
tyTypeScopedU sig g (ECase _ _ r _) _ (TyCase _ _ _ _ kr _) = runtimeScopedU sig g r kr
tyTypeScopedU sig g (ECaseR _ _ _ _ r _) _ (TyCaseR _ _ _ _ _ _ kr _) = kindTyScopedU sig g r kr
tyTypeScopedU sig g (ELet _ a _ b) wg (TyLet _ ka _ db _ _) = case typeOfD sig (ETerm a : g) b db of
    Is r -> case eraseSubstTy Zero (RANom (CoRefl unitBody)) (ETy unitBody) r of
        Refl ->
            scopedUSubst
                Zero
                (lenCtx g)
                (eraseTy unitBody)
                (eraseTy r)
                LEZero
                scopedUBullet
                (tyTypeScopedU sig (ETerm a : g) b (ExtendCtx (TermEntry (LiftedResult ka)) wg) db)
tyTypeScopedU sig g (EFix a _) _ (TyFix ka _) = kindTyScopedU sig g a ka
tyTypeScopedU sig g (EAbsurd r _) _ (TyAbsurd _ _ kr) = kindTyScopedU sig g r kr
tyTypeScopedU _ _ ESize0 _ TySize0 = SUNode SUsNil
tyTypeScopedU _ _ (ESizeUp _) _ (TySizeUp _) = SUNode SUsNil
tyTypeScopedU _ _ (ESizeMax _ _) _ (TySizeMax _ _) = SUNode SUsNil
tyTypeScopedU _ _ (ESizeFin _) _ (TySizeFin _) = SUNode SUsNil
tyTypeScopedU _ _ ESizeInfty _ TySizeInfty = SUNode SUsNil
tyTypeScopedU sig g (ESizeOrdLam p _) _ (TySizeOrdLam _ kp (Is r) kr _) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g p kp)) (SUsCons (kindTyScopedU sig g r kr) SUsNil))
tyTypeScopedU sig g (ESizeSubLam a b _) _ (TySizeSubLam ka kb (Is r) kr _) =
    SUNode (SUsCons (SUNom (SUNode (SUsCons (SUNom (kindTyScopedU sig g a ka)) (SUsCons (SUNom (kindTyScopedU sig g b kb)) SUsNil)))) (SUsCons (kindTyScopedU sig g r kr) SUsNil))
tyTypeScopedU sig g (ESizeOrdApp f _) wg (TySizeOrdApp df _) = case tyTypeScopedU sig g f wg df of
    SUNode (SUsCons _ (SUsCons sb SUsNil)) -> sb
tyTypeScopedU sig g (ESizeSubApp f _) wg (TySizeSubApp df _) = case tyTypeScopedU sig g f wg df of
    SUNode (SUsCons _ (SUsCons sb SUsNil)) -> sb
tyTypeScopedU sig g (EDelay _ i f _) _ (TyDelay ki kf _) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g i ki)) (SUsCons (SUNom (kindTyScopedU sig g f kf)) SUsNil))
tyTypeScopedU sig g (EForce j _ d) wg (TyForce dd kj _) = case tyTypeScopedU sig g d wg dd of
    SUNode (SUsCons _ (SUsCons (SUNom sf) SUsNil)) -> SUTyApp sf (kindTyScopedU sig g j kj)
tyTypeScopedU sig g (ECoerceSize _ sc) wg (TyCoerceSize _ dsc) = sizeSubTargetScopedU sig g sc wg dsc
tyTypeScopedU _ _ (ETy _) _ d = case d of {}

sizeSubTargetScopedU ::
    foreach (sig :: Sig) (g :: List Entry) (sc :: SizeSubEv) ->
    WfCtx sig g ->
    SizeSubHas sig g sc a b ->
    ScopedU (lenCtx g) (eraseTy b)
sizeSubTargetScopedU sig g (SSubVar x) wg d@(SSubVarEv l) = case sizeSubEnds sig g (SSubVar x) d of
    Is2 _ b -> case lookupEntryWfWith sig g wg l of
        LookedUpWf _ (SizeSubEntry _ kb) -> kindTyScopedU sig g b kb
sizeSubTargetScopedU sig g (SubCast _ co) _ (SSubCast _ dco _ _ kb2) = case coEnds sig g co dco of
    Is2 _ (TSizeSub _ b2) -> kindTyScopedU sig g b2 kb2
sizeSubTargetScopedU sig g (SubRefl t) _ (SSubRefl kt) = kindTyScopedU sig g t kt
sizeSubTargetScopedU sig g (SubTrans _ s2) wg (SSubTrans _ d2) = sizeSubTargetScopedU sig g s2 wg d2
sizeSubTargetScopedU sig g (SubFun _ mf mp s1 s2) wg (SSubFun km kmp _ ka2 _ _ d1 d2) = case sizeSubEnds sig g s1 d1 of
    Is2 a2 _ -> case sizeSubEnds sig g s2 d2 of
        Is2 _ b2 ->
            SUNode
                ( SUsCons
                    SUVis
                    ( SUsCons
                        (SUNom (kindTyScopedU sig g mf km))
                        ( SUsCons
                            (SUNom (kindTyScopedU sig g mp kmp))
                            (SUsCons (kindTyScopedU sig g a2 ka2) (SUsCons (SUBind (scopedUShift Zero (eraseTy b2) (sizeSubTargetScopedU sig g s2 wg d2))) SUsNil))
                        )
                    )
                )
sizeSubTargetScopedU sig g (SubDelay _ _ k _ h _ _) _ (SSubDelay _ kk _ kh _ _) =
    SUNode (SUsCons (SUNom (kindTyScopedU sig g k kk)) (SUsCons (SUNom (kindTyScopedU sig g h kh)) SUsNil))

-- | Lemma C.12 part 1 (combined coercion-erased scoping for 'HasType').
tyScopedU ::
    forall a.
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    TyScopedU g e a
tyScopedU sig g e wg d = TyScopedU (tyExprScopedU sig g e d) (tyTypeScopedU sig g e wg d)

-- | Raw 'I.ImageK' scoping extracted for every kind of a parameter telescope.
type KindsImage :: List Entry -> List Kind -> Type
data KindsImage ps ks where
    KINil :: KindsImage ps []
    KICons ::
        I.ImageK (I.Bounds Zero (lenCtx ps)) k ->
        KindsImage (EType k : ps) ks ->
        KindsImage ps (k : ks)

-- | Raw 'I.ImageK' / 'I.ImageTy' scoping extracted for every slot of a constructor telescope.
type SlotsImage :: List Entry -> List Slot -> Type
data SlotsImage ps slots where
    SINil :: SlotsImage ps []
    SIEx ::
        I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k ->
        SlotsImage (EType k : ps) slots ->
        SlotsImage ps (SEx k : slots)
    SIEq ::
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) l ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) rt ->
        SlotsImage (ECoer l rt : ps) slots ->
        SlotsImage ps (SEq (MkEqn l rt) : slots)
    SIEqR ::
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) l ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) rt ->
        SlotsImage ps slots ->
        SlotsImage ps (SEqR (MkEqn l rt) : slots)
    SISizeOrd ::
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) l ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) rt ->
        SlotsImage ps slots ->
        SlotsImage ps (SSizeOrd rel s l rt : slots)
    SIPrim :: SlotsImage ps slots -> SlotsImage ps (SPrimField p : slots)
    SIField ::
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) mp ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
        SlotsImage (ERet f : ps) slots ->
        SlotsImage ps (SField mp f : slots)

-- | Raw scoping extracted for every constructor of a datatype.
type ConsImage :: List Kind -> List Con -> Type
data ConsImage ks cs where
    CINil :: ConsImage ks []
    CICons :: SlotsImage (paramCtx ks) slots -> ConsImage ks cs -> ConsImage ks (MkCon slots : cs)

-- | Raw scoping extracted for every rule of a type family declaration.
type FamilyRulesImage :: List FamilyRule -> Type
data FamilyRulesImage rules where
    FRINil :: FamilyRulesImage []
    FRICons ::
        KindsImage [] binds ->
        I.ImageTy (I.Bounds Zero (lenCtx (paramCtx binds))) rhs ->
        FamilyRulesImage rs ->
        FamilyRulesImage (MkFamilyRule binds ps rhs : rs)

-- | Lemma C.12 part 7: raw scoping witnesses for a declaration in a well-formed signature.
type DeclScoped :: Decl -> Type
data DeclScoped decl where
    DeclScopedData :: KindsImage [] ks -> ConsImage ks cs -> DeclScoped (MkDecl ks cs)
    DeclScopedCoData :: KindsImage [] ks -> ConsImage ks cs -> DeclScoped (MkCoDecl ks cs)
    DeclScopedNew :: KindsImage [] ks -> I.ImageTy (I.Bounds Zero (lenCtx (paramCtx ks))) rep -> DeclScoped (MkNewDecl ks rep)
    DeclScopedFamily :: KindsImage [] ks -> FamilyRulesImage rules -> DeclScoped (MkFamilyDecl ks mode rules)

extractKindsImage :: WfKinds sig ps ks -> KindsImage ps ks
extractKindsImage WfKindsNil = KINil
extractKindsImage (WfKindsCons _ img rest) = KICons img (extractKindsImage rest)

extractSlotsImage :: WfSlots sig ps slots -> SlotsImage ps slots
extractSlotsImage WfSlotsNil = SINil
extractSlotsImage (WfSlotsEx _ img rest) = SIEx img (extractSlotsImage rest)
extractSlotsImage (WfSlotsEq _ _ imgl imgr rest) = SIEq imgl imgr (extractSlotsImage rest)
extractSlotsImage (WfSlotsEqR _ _ imgl imgr rest) = SIEqR imgl imgr (extractSlotsImage rest)
extractSlotsImage (WfSlotsSizeOrd _ _ imgl imgr rest) = SISizeOrd imgl imgr (extractSlotsImage rest)
extractSlotsImage (WfSlotsPrim rest) = SIPrim (extractSlotsImage rest)
extractSlotsImage (WfSlotsField _ imgMp _ imgF rest) = SIField imgMp imgF (extractSlotsImage rest)

extractConsImage :: WfCons sig ks cs -> ConsImage ks cs
extractConsImage WfConsNil = CINil
extractConsImage (WfConsCons (WfCon ws) rest) = CICons (extractSlotsImage ws) (extractConsImage rest)

extractFamilyRulesImage :: WfFamilyRules sig ks rules -> FamilyRulesImage rules
extractFamilyRulesImage WfRulesNil = FRINil
extractFamilyRulesImage (WfRulesCons wk _ _ _ img rest) = FRICons (extractKindsImage wk) img (extractFamilyRulesImage rest)

declsScoped :: WfDecls sig ds -> Lookup ds d decl -> DeclScoped decl
declsScoped WfDeclsNil l = case l of {}
declsScoped (WfDeclsCons wk wcs _) LHere = DeclScopedData (extractKindsImage wk) (extractConsImage wcs)
declsScoped (WfDeclsCons _ _ rest) (LThere l) = declsScoped rest l
declsScoped (WfDeclsCoCons wk wcs _) LHere = DeclScopedCoData (extractKindsImage wk) (extractConsImage wcs)
declsScoped (WfDeclsCoCons _ _ rest) (LThere l) = declsScoped rest l
declsScoped (WfDeclsNew (WfNew wk _ img) _) LHere = DeclScopedNew (extractKindsImage wk) img
declsScoped (WfDeclsNew _ rest) (LThere l) = declsScoped rest l
declsScoped (WfDeclsFamily wk _ wr _) LHere = DeclScopedFamily (extractKindsImage wk) (extractFamilyRulesImage wr)
declsScoped (WfDeclsFamily _ _ _ rest) (LThere l) = declsScoped rest l

-- | Lemma C.12 part 7: every declaration in a well-formed signature is strictly scoped.
sigDeclScoped :: WfSig sig -> Lookup sig d decl -> DeclScoped decl
sigDeclScoped = declsScoped
